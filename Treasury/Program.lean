import Kit

/-!
# Lean Proofs: the treasury program

The market's fee vault, and the project's $LEAN treasury (DESIGN.md §2.5, §4). Its config account is the fee vault:
the market credits fees to it, and they are its lamports above `base`. They leave only through `Buyback`, which a
buyback authority signs, capped at `max_in` lamports once per `interval`, with a `min_out` the program checks
itself: the fees are wrapped and swapped for $LEAN through the Lean AMM's SOL/$LEAN pool, into the treasury's
$LEAN account. That $LEAN leaves only through `Fund`, into the vault of an open $LEAN bounty of the official
market config whose sponsor's refund goes to an account of the treasury's authority; `Sweep` brings the balance of
any such account back into the treasury's $LEAN account.

## Account

Treasury config (owned by this program, 336 bytes):

    [0..8]     magic "LPMTRSY1"     [8..40]    admin              [40..72]   buyback_authority
    [72..104]  market_program       [104..136] amm_program        [136..168] pool
    [168..200] wsol                 [200..232] lean_acct          [232..264] lean_mint
    [264]      auth_bump            [265]      lean_decimals
    [272..280] base                 [280..288] max_in             [288..296] interval
    [296..304] last_buyback         [304..336] market_config

`auth` = the address of the seeds `["trs1", treasury config, auth_bump]`: the owner of `wsol` and `lean_acct`.

## Instructions (tag = first byte)

    0 Init      [0, bump, max_in u64, interval u64]
                admin (S), tconfig (S, W), auth (W), wsol, lean_acct, lean_mint, market_program, market_config,
                amm_program, pool, buyback_authority, system_program
    1 Set       [1, max_in u64, interval u64]   admin (S), tconfig (W), new_admin, buyback_authority
    2 Buyback   [2, amount u64, min_out u64]
                buyback_authority (S), tconfig (W), auth (W), wsol (W), lean_acct (W), amm_program, pool (W),
                amm_auth, native_mint, lean_mint, amm_vault_in (W), amm_vault_out (W), token_program, token_2022,
                system_program
    3 Fund      [3, amount u64]
                admin (S), tconfig, auth, lean_acct (W), bounty, vault (W), lean_mint, token_2022
    4 Sweep     [4]             (anyone)
                tconfig, auth, from (W), lean_acct (W), lean_mint, token_2022

Every account is a distinct, full account, except Set's `new_admin`, which may repeat account 0.
-/

open LeanSVM Kit LeanSVM.CPI

namespace Treasury

abbrev magic       : UInt64 := 0x31595352544d504c  -- "LPMTRSY1"
abbrev tagAuth     : UInt32 := 0x31737274          -- "trs1"
abbrev configMagic : UInt64 := 0x33464e4f434d504c  -- the market's "LPMCONF3"
abbrev bountyMagic : UInt64 := 0x3259544e424d504c  -- the market's "LPMBNTY2"
abbrev bountySize  : UInt64 := 464                 -- and its bounty's size
abbrev ammMagic    : UInt64 := 0x314d4d414e41454c  -- the Lean AMM's "LEANAMM1"
abbrev size        : UInt64 := 336

abbrev tAdmin    : UInt64 := 8
abbrev tBuyback  : UInt64 := 40
abbrev tMarket   : UInt64 := 72
abbrev tAmm      : UInt64 := 104
abbrev tPool     : UInt64 := 136
abbrev tWsol     : UInt64 := 168
abbrev tLeanAcct : UInt64 := 200
abbrev tLeanMint : UInt64 := 232
abbrev tBump     : UInt64 := 264
abbrev tDecimals : UInt64 := 265
abbrev tBase     : UInt64 := 272
abbrev tMaxIn    : UInt64 := 280
abbrev tInterval : UInt64 := 288
abbrev tLast     : UInt64 := 296
abbrev tMarketCfg : UInt64 := 304

-- Errors (`Err.custom n`): the market's codes where they mean the same (DESIGN.md §2.4), and three of its own
namespace E
abbrev notOpen      : UInt64 := 1
abbrev tooEarly     : UInt64 := 4
abbrev wrongAdmin   : UInt64 := 6
abbrev wrongAccount : UInt64 := 7
abbrev badVault     : UInt64 := 8
abbrev badKind      : UInt64 := 9
abbrev badConfig    : UInt64 := 14
abbrev badAmount    : UInt64 := 15
abbrev minOut       : UInt64 := 16
abbrev belowBase    : UInt64 := 17
end E

/-- Is the key at `p` the 32 bytes `w0 w1 w2 w3`? -/
@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a0 ← loadU64 p 0
  let a1 ← loadU64 p 8
  let a2 ← loadU64 p 16
  let a3 ← loadU64 p 24
  return (a0 == w0 && a1 == w1 && a2 == w2 && a3 == w3)

@[inline] def isToken2022 (p : Ptr) : SolanaM Bool := keyIs p TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3
@[inline] def isToken (p : Ptr) : SolanaM Bool := keyIs p TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3
/-- The native mint, `So11111111111111111111111111111111111111112`. -/
@[inline] def isNativeMint (p : Ptr) : SolanaM Bool :=
  keyIs p 0x8481abfe57889b06 0x35c01846637f68fb 0x553beb1adc39c4da 0x0100000000f0a098

@[noinline] def nextDistinct (acc : AccountView) : SolanaM AccountView := do
  let next ← AccountView.nextCursor acc
  AccountView.requireNonDup next
  return next

/-- A token account belonging to `auth`, of the mint whose key is at `mint`, with no delegate and no close
authority, initialized. (Its token program is checked by the caller.) -/
@[noinline] def checkOwnAccount (acc auth : AccountView) (mint : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen acc) >= 165) E.badVault
  let d := acc.dataPtr
  SolanaM.require (← pubkeyEq d mint) E.badVault
  SolanaM.require (← pubkeyEq (d + 32) auth.keyPtr) E.badVault
  SolanaM.require ((← loadU32 d 72) == 0 && (← loadU8 d 108) == 1 && (← loadU32 d 129) == 0) E.badVault

/-- An initialized treasury config of this program. -/
@[noinline] def checkConfig (tconfig : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireOwner tconfig progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen tconfig) == size) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 tconfig 0) == magic) E.badConfig

/-! ## Init, Set -/

/-- The accounts of Init, after the walk. -/
structure InitAccounts where
  admin : AccountView
  tconfig : AccountView
  auth : AccountView
  wsol : AccountView
  leanAcct : AccountView
  leanMint : AccountView
  market : AccountView
  marketConfig : AccountView
  amm : AccountView
  pool : AccountView
  buyback : AccountView
  sysProg : AccountView

@[inline] def init (a : InitAccounts) (progId ixPtr : Ptr) : SolanaM Unit := do
  requireSigner a.admin
  requireSigner a.tconfig
  requireWritable a.tconfig
  requireOwner a.tconfig progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen a.tconfig) == size) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 a.tconfig 0) == 0) Err.accountAlreadyInitialized
  -- the official market config: the market program's, initialized, for the same $LEAN mint
  requireOwner a.marketConfig a.market.keyPtr E.badConfig
  SolanaM.require ((← AccountView.dataLen a.marketConfig) >= 136) E.badConfig
  SolanaM.require ((← AccountView.readDataU64 a.marketConfig 0) == configMagic) E.badConfig
  requireKey a.leanMint (a.marketConfig.dataPtr + 104) E.badConfig
  -- the authority is the treasury's: this program can sign for it, which a zero-byte allocation proves
  SolanaM.require (!(← AccountView.isSigner a.auth)) E.badVault
  checkSystemProg a.sysProg
  let bump ← loadU8 ixPtr 1
  systemAllocateSigned a.sysProg a.auth 0 tagAuth a.tconfig.keyPtr bump
  -- wSOL: an SPL Token native account of the authority's, 165 bytes
  SolanaM.require (← isToken a.wsol.ownerPtr) E.badVault
  SolanaM.require ((← AccountView.dataLen a.wsol) == 165) E.badVault
  SolanaM.require (← isNativeMint a.wsol.dataPtr) E.badVault
  checkOwnAccount a.wsol a.auth a.wsol.dataPtr
  SolanaM.require ((← AccountView.readDataU32 a.wsol 109) == 1) E.badVault
  -- $LEAN: a Token-2022 account of the authority's, of the mint, which is Token-2022's
  SolanaM.require (← isToken2022 a.leanMint.ownerPtr) E.badVault
  SolanaM.require (← isToken2022 a.leanAcct.ownerPtr) E.badVault
  checkOwnAccount a.leanAcct a.auth a.leanMint.keyPtr
  -- the pool: the AMM's, native SOL as its A side, $LEAN as its B side
  requireOwner a.pool a.amm.keyPtr E.wrongAccount
  SolanaM.require ((← AccountView.dataLen a.pool) == 256) E.wrongAccount
  let p := a.pool.dataPtr
  SolanaM.require ((← loadU64 p 0) == ammMagic) E.wrongAccount
  SolanaM.require (← isNativeMint (p + 16)) E.wrongAccount
  requireKey a.leanMint (p + 48) E.wrongAccount
  let maxIn ← loadU64 ixPtr 2
  let interval ← loadU64 ixPtr 10
  let d := a.tconfig.dataPtr
  zeroWords d 0 42
  storeU64 d 0 magic
  copyKey (d + tAdmin) a.admin.keyPtr
  copyKey (d + tBuyback) a.buyback.keyPtr
  copyKey (d + tMarket) a.market.keyPtr
  copyKey (d + tAmm) a.amm.keyPtr
  copyKey (d + tPool) a.pool.keyPtr
  copyKey (d + tWsol) a.wsol.keyPtr
  copyKey (d + tLeanAcct) a.leanAcct.keyPtr
  copyKey (d + tLeanMint) a.leanMint.keyPtr
  storeU8 d tBump bump
  storeU8 d tDecimals (← AccountView.readDataU8 a.leanMint 44)
  storeU64 d tBase (← AccountView.lamports a.tconfig)
  storeU64 d tMaxIn maxIn
  storeU64 d tInterval interval
  copyKey (d + tMarketCfg) a.marketConfig.keyPtr

@[noinline] def set (admin tconfig newAdmin buyback : AccountView) (progId ixPtr : Ptr) : SolanaM Unit := do
  checkConfig tconfig progId
  requireWritable tconfig
  let d := tconfig.dataPtr
  requireSigner admin
  requireKey admin (d + tAdmin) E.wrongAdmin
  copyKey (d + tAdmin) newAdmin.keyPtr
  copyKey (d + tBuyback) buyback.keyPtr
  storeU64 d tMaxIn (← loadU64 ixPtr 1)
  storeU64 d tInterval (← loadU64 ixPtr 9)

/-! ## Buyback -/

/-- The accounts of Buyback, after the walk. -/
structure BuybackAccounts where
  authority : AccountView
  tconfig : AccountView
  auth : AccountView
  wsol : AccountView
  leanAcct : AccountView
  amm : AccountView
  pool : AccountView
  ammAuth : AccountView
  nativeMint : AccountView
  leanMint : AccountView
  vaultIn : AccountView
  vaultOut : AccountView
  tokenProg : AccountView
  token2022 : AccountView
  sysProg : AccountView

/-- Everything Buyback checks before it moves anything: the buyback authority signed; the accounts are the
recorded ones; `0 < amount ≤ max_in`, `min_out > 0`; `interval` has passed since the last buyback; and the fee
vault keeps at least `base` after giving `amount`. -/
@[inline] def buybackChecks (a : BuybackAccounts) (progId : Ptr) (amount minOut now : UInt64) : SolanaM Unit := do
  checkConfig a.tconfig progId
  requireWritable a.tconfig
  let d := a.tconfig.dataPtr
  requireSigner a.authority
  requireKey a.authority (d + tBuyback) E.wrongAdmin
  requireKey a.wsol (d + tWsol) E.wrongAccount
  requireKey a.leanAcct (d + tLeanAcct) E.wrongAccount
  requireKey a.amm (d + tAmm) E.wrongAccount
  requireKey a.pool (d + tPool) E.wrongAccount
  requireKey a.leanMint (d + tLeanMint) E.wrongAccount
  SolanaM.require (← isNativeMint a.nativeMint.keyPtr) E.wrongAccount
  SolanaM.require (← isToken a.tokenProg.keyPtr) Err.incorrectProgramId
  SolanaM.require (← isToken2022 a.token2022.keyPtr) Err.incorrectProgramId
  checkSystemProg a.sysProg
  SolanaM.require (amount > 0 && amount <= (← loadU64 d tMaxIn) && minOut > 0) E.badAmount
  let next ← checkedAdd64 (← loadU64 d tLast) (← loadU64 d tInterval)
  SolanaM.require (now >= next) E.tooEarly
  let left ← checkedSub64 (← AccountView.lamports a.tconfig) amount E.belowBase
  SolanaM.require (left >= (← loadU64 d tBase)) E.belowBase

/-- One account meta and its account info, for the call's `i`-th account. -/
@[inline] def put (metas infos : Ptr) (i : UInt64) (acc : AccountView) (writable signer : UInt8) : SolanaM Unit := do
  writeMeta (metas + 16 * i) acc writable signer
  writeAccountInfo (infos + 56 * i) acc

/-- Writes the signer seeds `["trs1", key at keySeed, bump]` into the 72 bytes at `buf` and returns the address of
the one-element signer list. -/
@[inline] def seeds (buf : Ptr) (keySeed : Ptr) (bump : UInt8) : SolanaM Ptr := do
  storeU32 buf 0 tagAuth
  storeU8 buf 4 bump
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 keySeed
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 1
  storeU64 buf 56 (buf + 8)
  storeU64 buf 64 3
  return buf + 56

/-- A System `Transfer` of `amount` lamports from `auth` to `wsol`, signed for `auth` with its seeds. The treasury
config is named as a third, writable account (the System program reads only the first two): the runtime brings
the caller's own lamport moves into a call only for the accounts the call names, and refuses the call if the
caller's instruction then looks unbalanced, so the fees just moved from the config to `auth` must be seen leaving
the config as well as arriving. -/
@[noinline] def wrap (sysProg auth wsol tconfig : AccountView) (amount : UInt64) (bump : UInt8) : SolanaM Unit := do
  -- 40 instruction + 48 metas + 168 infos + 16 data + 72 seeds = 344
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU32 data 0 2
  storeU64 data 4 amount
  put metas infos 0 auth 1 1
  put metas infos 1 wsol 1 0
  put metas infos 2 tconfig 1 0
  writeInstruction buf sysProg.keyPtr metas 3 data 12
  let signer ← seeds (buf + 272) tconfig.keyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signer 1
  SolanaM.require (rc == 0) rc

/-- SPL Token `SyncNative` of `wsol`: its token amount becomes its lamports above rent. -/
@[noinline] def syncNative (tokenProg wsol : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 120
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  storeU8 data 0 17
  put metas infos 0 wsol 1 0
  writeInstruction buf tokenProg.keyPtr metas 1 data 1
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- The Lean AMM's `Swap` of `amount` wSOL for at least `min_out` $LEAN (direction 0: A for B), the treasury's
authority signing with its seeds. The AMM checks its pool, vaults, mints and authority against the pool's record. -/
@[inline] def swap (a : BuybackAccounts) (amount minOut : UInt64) (bump : UInt8) : SolanaM Unit := do
  -- 40 instruction + 176 metas + 616 infos + 24 data + 72 seeds = 928
  let buf ← stackAlloc 928
  let metas := buf + 40
  let infos := buf + 216
  let data := buf + 832
  storeU8 data 0 2
  storeU8 data 1 0
  storeU64 data 2 amount
  storeU64 data 10 minOut
  put metas infos 0 a.auth 0 1
  put metas infos 1 a.pool 1 0
  put metas infos 2 a.ammAuth 0 0
  put metas infos 3 a.nativeMint 0 0
  put metas infos 4 a.leanMint 0 0
  put metas infos 5 a.vaultIn 1 0
  put metas infos 6 a.vaultOut 1 0
  put metas infos 7 a.wsol 1 0
  put metas infos 8 a.leanAcct 1 0
  put metas infos 9 a.tokenProg 0 0
  put metas infos 10 a.token2022 0 0
  writeInstruction buf a.amm.keyPtr metas 11 data 18
  let signer ← seeds (buf + 856) a.tconfig.keyPtr bump
  let rc ← sysInvokeSignedC buf infos 11 signer 1
  SolanaM.require (rc == 0) rc

/-- The program's own check after the swap: the treasury's $LEAN rose by at least `min_out` from `before`. -/
@[noinline] def requireGain (leanAcct : AccountView) (before minOut : UInt64) : SolanaM Unit := do
  let after ← AccountView.readDataU64 leanAcct 64
  let want ← checkedAdd64 before minOut
  SolanaM.require (after >= want) E.minOut

@[inline] def buyback (a : BuybackAccounts) (progId ixPtr : Ptr) (now : UInt64) : SolanaM Unit := do
  let amount ← loadU64 ixPtr 1
  let minOut ← loadU64 ixPtr 9
  buybackChecks a progId amount minOut now
  let before ← AccountView.readDataU64 a.leanAcct 64
  let d := a.tconfig.dataPtr
  storeU64 d tLast now
  let bump ← loadU8 d tBump
  -- the fees to the authority, and on to wSOL by a System transfer it signs; wrapped; swapped
  moveLamports a.tconfig a.auth amount
  wrap a.sysProg a.auth a.wsol a.tconfig amount bump
  syncNative a.tokenProg a.wsol
  swap a amount minOut bump
  requireGain a.leanAcct before minOut

/-! ## Fund -/

/-- Everything Fund checks: the admin signed; the bounty is an open $LEAN bounty of the official market config
(owned by the market program, initialized, 464 bytes) whose sponsor's refund goes to accounts of the treasury's
authority and whose vault is `vault`; `lean_acct`, `lean_mint` and the token program are the recorded ones. -/
@[noinline] def fundChecks (admin tconfig auth leanAcct bounty vault leanMint token2022 : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  checkConfig tconfig progId
  let d := tconfig.dataPtr
  requireSigner admin
  requireKey admin (d + tAdmin) E.wrongAdmin
  requireKey leanAcct (d + tLeanAcct) E.wrongAccount
  requireKey leanMint (d + tLeanMint) E.wrongAccount
  SolanaM.require (← isToken2022 token2022.keyPtr) Err.incorrectProgramId
  requireOwner bounty (d + tMarket) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen bounty) == bountySize) Err.invalidAccountData
  let b := bounty.dataPtr
  SolanaM.require ((← loadU64 b 0) == bountyMagic) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (b + 16) (d + tMarketCfg)) E.wrongAccount
  SolanaM.require ((← loadU8 b 8) == 1) E.notOpen
  SolanaM.require ((← loadU8 b 9) == 1) E.badKind
  requireKey auth (b + 80) E.wrongAccount
  requireKey vault (b + 112) E.wrongAccount

@[noinline] def fund (admin tconfig auth leanAcct bounty vault leanMint token2022 : AccountView) (progId ixPtr : Ptr) :
    SolanaM Unit := do
  fundChecks admin tconfig auth leanAcct bounty vault leanMint token2022 progId
  let d := tconfig.dataPtr
  let amount ← loadU64 ixPtr 1
  tokenTransferCheckedSigned token2022 leanAcct leanMint vault auth amount (← loadU8 d tDecimals) tagAuth
    tconfig.keyPtr (← loadU8 d tBump)

/-! ## Sweep -/

/-- Anyone: the whole balance of `from`, a Token-2022 account of the treasury's authority, into the treasury's
$LEAN account (the authority signs with its seeds; Token-2022 checks that it owns `from` and that the mint is
`from`'s). A refund of a treasury-funded bounty may arrive in any account of the authority: this brings it home. -/
@[noinline] def sweep (tconfig auth src leanAcct leanMint token2022 : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkConfig tconfig progId
  let d := tconfig.dataPtr
  requireKey leanAcct (d + tLeanAcct) E.wrongAccount
  requireKey leanMint (d + tLeanMint) E.wrongAccount
  SolanaM.require (← isToken2022 token2022.keyPtr) Err.incorrectProgramId
  SolanaM.require (← isToken2022 src.ownerPtr) E.badVault
  SolanaM.require ((← AccountView.dataLen src) >= 165) E.badVault
  tokenTransferCheckedSigned token2022 src leanMint leanAcct auth (← AccountView.readDataU64 src 64)
    (← loadU8 d tDecimals) tagAuth tconfig.keyPtr (← loadU8 d tBump)

/-! ## Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n == 12) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 18) Err.invalidInstructionData
    AccountView.requireNonDup a0
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    let a5 ← nextDistinct a4
    let a6 ← nextDistinct a5
    let a7 ← nextDistinct a6
    let a8 ← nextDistinct a7
    let a9 ← nextDistinct a8
    let a10 ← nextDistinct a9
    let a11 ← nextDistinct a10
    init ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ progId ix.ptr
  else if op == 1 then
    SolanaM.require (n == 4) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 17) Err.invalidInstructionData
    AccountView.requireNonDup a0
    let a1 ← nextDistinct a0
    let a2c ← AccountView.nextCursor a1
    let a2 ← AccountView.resolveDup a2c 0 a0
    let a3 ← nextDistinct a2c
    set a0 a1 a2 a3 progId ix.ptr
  else if op == 2 then
    SolanaM.require (n == 15) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 17) Err.invalidInstructionData
    let buf ← stackAlloc 40
    let _ ← getClock buf
    let now ← loadU64 buf 32
    AccountView.requireNonDup a0
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    let a5 ← nextDistinct a4
    let a6 ← nextDistinct a5
    let a7 ← nextDistinct a6
    let a8 ← nextDistinct a7
    let a9 ← nextDistinct a8
    let a10 ← nextDistinct a9
    let a11 ← nextDistinct a10
    let a12 ← nextDistinct a11
    let a13 ← nextDistinct a12
    let a14 ← nextDistinct a13
    buyback ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ progId ix.ptr now
  else if op == 3 then
    SolanaM.require (n == 8) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 9) Err.invalidInstructionData
    AccountView.requireNonDup a0
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    let a5 ← nextDistinct a4
    let a6 ← nextDistinct a5
    let a7 ← nextDistinct a6
    fund a0 a1 a2 a3 a4 a5 a6 a7 progId ix.ptr
  else if op == 4 then
    SolanaM.require (n == 6) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    AccountView.requireNonDup a0
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    let a5 ← nextDistinct a4
    sweep a0 a1 a2 a3 a4 a5 progId
  else
    SolanaM.fail Err.invalidInstructionData

end Treasury
