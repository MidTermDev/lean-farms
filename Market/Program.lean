import Kit

/-!
# Lean Proof Market: the market program

Bounties for proofs (DESIGN.md §2.3, §2.4). A sponsor posts a bounty (a fresh account of this program) about a
frozen Lean statement and escrows SOL in it, or $LEAN in a Token-2022 vault its PDA owns; provers commit
submissions; the checker key awards the first passing one; after a veto window anyone releases the escrow to
the winner (SOL: 5% to the fee vault). Before any submission the sponsor may cancel; after `expiry + grace` an
unawarded bounty is refunded to the sponsor.

Every account of an instruction is a distinct, full account (a repeat is refused), except where noted:
SetConfig's `new_admin` and Submit's `payee` may repeat account 0 (DESIGN.md §2.1).

## Accounts

Config (owned by this program, 200 bytes):

    [0..8]     magic "LPMCONF1"        [8..40]    admin            [40..72]   checker
    [72..104]  fee_vault               [104..136] lean_mint        [136]      lean_decimals
    [144..152] delay                   [152..160] grace
    [160..192] next_checker            [192..200] next_from: from this time on, next_checker is the checker
                                                  (0: no change pending)

Bounty (owned by this program, 448 bytes):

    [0..8] magic "LPMBNTY1"  [8] state 1 OPEN 2 AWARDED  [9] kind 0 SOL 1 $LEAN  [10] vault_bump
    [12..16] submissions     [16] config  [48] sponsor  [80] refund_to  [112] vault  [144] fee_vault
    [176] base  [184] expiry  [192] grace  [200] delay  [208] program_id  [240] build_hash
    [272] statement_hash  [304] env_hash  [336] winner  [368] commitment  [400] verdict_hash
    [432] award_time  [440..444] award_index

## Instructions (tag = first byte)

    0 InitConfig  [0, delay u64, grace u64]   admin (S), config (S, W), checker, fee_vault, lean_mint
    1 SetConfig   [1, delay u64, grace u64]   admin (S), config (W), new_admin, checker, fee_vault
    2 Post        [2, kind, bump, expiry u64, program_id, build_hash, statement_hash, env_hash]
                  SOL: sponsor (S), bounty (S, W), config
                  $LEAN: + refund_to, vault, vault_auth (W), system_program
    3 Submit      [3, commitment 32]          prover (S), bounty (W), payee
    4 Award       [4, index u32, commitment 32, verdict_hash 32]   checker (S), config, bounty (W), payee
    5 Veto        [5]                         admin (S), config, bounty (W)
    6 Release     [6]   SOL: bounty (W), winner (W), fee_vault (W), sponsor (W)
                        $LEAN: bounty (W), winner (W), sponsor (W), vault (W), vault_auth, mint, token_program
    7 Refund      [7]   SOL: bounty (W), sponsor (W)
                        $LEAN: bounty (W), sponsor (W), refund_to (W), vault (W), vault_auth, mint, token_program

$LEAN payouts and refunds empty the vault with a signed `TransferChecked` and then close it to the sponsor
(Token-2022 `CloseAccount`), the owner's default of DESIGN.md §6.7.
-/

open LeanSVM Kit LeanSVM.CPI

namespace Market

/-! ## Constants -/

abbrev configMagic : UInt64 := 0x31464e4f434d504c  -- "LPMCONF1"
abbrev bountyMagic : UInt64 := 0x3159544e424d504c  -- "LPMBNTY1"
abbrev tagVault    : UInt32 := 0x31746c76          -- "vlt1"
abbrev submitLog   : UInt64 := 0x4c504d53          -- "SMPL": the indexer's tag for a Submit's log line

abbrev configSize : UInt64 := 200
abbrev bountySize : UInt64 := 448

abbrev cAdmin       : UInt64 := 8
abbrev cChecker     : UInt64 := 40
abbrev cFeeVault    : UInt64 := 72
abbrev cLeanMint    : UInt64 := 104
abbrev cDecimals    : UInt64 := 136
abbrev cDelay       : UInt64 := 144
abbrev cGrace       : UInt64 := 152
abbrev cNextChecker : UInt64 := 160
abbrev cNextFrom    : UInt64 := 192

abbrev bState      : UInt64 := 8
abbrev bKind       : UInt64 := 9
abbrev bBump       : UInt64 := 10
abbrev bSubs       : UInt64 := 12
abbrev bConfig     : UInt64 := 16
abbrev bSponsor    : UInt64 := 48
abbrev bRefundTo   : UInt64 := 80
abbrev bVault      : UInt64 := 112
abbrev bFeeVault   : UInt64 := 144
abbrev bBase       : UInt64 := 176
abbrev bExpiry     : UInt64 := 184
abbrev bGrace      : UInt64 := 192
abbrev bDelay      : UInt64 := 200
abbrev bHashes     : UInt64 := 208
abbrev bWinner     : UInt64 := 336
abbrev bCommitment : UInt64 := 368
abbrev bVerdict    : UInt64 := 400
abbrev bAwardTime  : UInt64 := 432
abbrev bAwardIndex : UInt64 := 440

abbrev stOpen    : UInt8 := 1
abbrev stAwarded : UInt8 := 2

abbrev maxDelay  : UInt64 := 2592000    -- 30 days
abbrev maxGrace  : UInt64 := 7776000    -- 90 days
abbrev maxExpiry : UInt64 := 63158400   -- two years

-- The program's errors (`Err.custom n`, DESIGN.md §2.4)
namespace E
abbrev notOpen        : UInt64 := 1
abbrev notAwarded     : UInt64 := 2
abbrev tooLate        : UInt64 := 3
abbrev tooEarly       : UInt64 := 4
abbrev wrongChecker   : UInt64 := 5
abbrev wrongAdmin     : UInt64 := 6
abbrev wrongAccount   : UInt64 := 7
abbrev badVault       : UInt64 := 8
abbrev badKind        : UInt64 := 9
abbrev badExpiry      : UInt64 := 10
abbrev badPayee       : UInt64 := 11
abbrev badIndex       : UInt64 := 12
abbrev hasSubmissions : UInt64 := 13
abbrev badConfig      : UInt64 := 14
end E

/-! ## Checks -/

/-- Is the key at `p` Token-2022's? -/
@[noinline] def isToken2022 (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 && w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3)

/-- The next account, which must be a full, distinct one. -/
@[noinline] def nextDistinct (acc : AccountView) : SolanaM AccountView := do
  let next ← AccountView.nextCursor acc
  AccountView.requireNonDup next
  return next

/-- Fails with `e` when the account's key is the key at `k`. -/
@[inline] def requireNotKey (acc : AccountView) (k : Ptr) (e : UInt64) : SolanaM Unit := do
  SolanaM.require (!(← pubkeyEq acc.keyPtr k)) e

/-- A Token-2022 token account of the mint whose key is at `mint`, initialized. -/
@[noinline] def checkLeanAccount (acc : AccountView) (mint : Ptr) (e : UInt64) : SolanaM Unit := do
  SolanaM.require (← isToken2022 acc.ownerPtr) e
  SolanaM.require ((← AccountView.dataLen acc) >= 165) e
  SolanaM.require (← pubkeyEq acc.dataPtr mint) e
  SolanaM.require ((← AccountView.readDataU8 acc 108) == 1) e

/-- An initialized config of this program. -/
@[noinline] def checkConfig (config : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireOwner config progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen config) == configSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 config 0) == configMagic) E.badConfig

/-- A writable, initialized bounty of this program. -/
@[noinline] def checkBounty (bounty : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable bounty
  requireOwner bounty progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen bounty) == bountySize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 bounty 0) == bountyMagic) Err.uninitializedAccount

/-- `delay` and `grace` within their bounds. -/
@[inline] def checkTimes (delay grace : UInt64) : SolanaM Unit :=
  SolanaM.require (delay <= maxDelay && grace <= maxGrace) E.badConfig

/-- Where the checker's key is in a config's data `d` at time `now`: a pending change counts from `next_from`. -/
@[inline] def checkerAt (d : Ptr) (now : UInt64) : SolanaM Ptr := do
  let t ← loadU64 d cNextFrom
  return (if t != 0 && now >= t then d + cNextChecker else d + cChecker)

/-! ## Config -/

@[noinline] def initConfig (admin config checker feeVault leanMint : AccountView) (progId ixPtr : Ptr) :
    SolanaM Unit := do
  requireSigner admin
  requireSigner config
  requireWritable config
  requireOwner config progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen config) == configSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 config 0) == 0) Err.accountAlreadyInitialized
  -- the $LEAN mint: a Token-2022 mint (82 bytes, or more with its account type 1 at 165), initialized
  SolanaM.require (← isToken2022 leanMint.ownerPtr) Err.illegalOwner
  let ml ← AccountView.dataLen leanMint
  SolanaM.require (ml == 82 || (ml > 165 && (← AccountView.readDataU8 leanMint 165) == 1)) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 leanMint 45) == 1) Err.uninitializedAccount
  let delay ← loadU64 ixPtr 1
  let grace ← loadU64 ixPtr 9
  checkTimes delay grace
  let d := config.dataPtr
  zeroWords d 0 25
  storeU64 d 0 configMagic
  copyKey (d + cAdmin) admin.keyPtr
  copyKey (d + cChecker) checker.keyPtr
  copyKey (d + cFeeVault) feeVault.keyPtr
  copyKey (d + cLeanMint) leanMint.keyPtr
  storeU8 d cDecimals (← AccountView.readDataU8 leanMint 44)
  storeU64 d cDelay delay
  storeU64 d cGrace grace

/-- A new checker key takes effect `delay` seconds after the change (the config's delay before it), so that a
watcher can veto what a stolen admin key installs: until then the current checker stays. -/
@[noinline] def setConfig (admin config newAdmin checker feeVault : AccountView) (progId ixPtr : Ptr) (now : UInt64) :
    SolanaM Unit := do
  checkConfig config progId
  requireWritable config
  let d := config.dataPtr
  requireSigner admin
  requireKey admin (d + cAdmin) E.wrongAdmin
  let delay ← loadU64 ixPtr 1
  let grace ← loadU64 ixPtr 9
  checkTimes delay grace
  -- a change that has come due becomes the checker
  let cur ← checkerAt d now
  copyKey (d + cChecker) cur
  if (← pubkeyEq checker.keyPtr (d + cChecker)) then
    -- the checker stays: nothing pending
    zeroWords d cNextChecker 5
  else
    let t ← loadU64 d cNextFrom
    let same ← pubkeyEq checker.keyPtr (d + cNextChecker)
    -- (the same change sent again keeps its time)
    if !(same && t != 0) then
      copyKey (d + cNextChecker) checker.keyPtr
      storeU64 d cNextFrom (← checkedAdd64 now (← loadU64 d cDelay))
  copyKey (d + cAdmin) newAdmin.keyPtr
  copyKey (d + cFeeVault) feeVault.keyPtr
  storeU64 d cDelay delay
  storeU64 d cGrace grace

/-! ## Post -/

/-- The common part of Post: the sponsor signed; the bounty is a signed, writable, uninitialized account of this
program of 448 bytes; the config is this program's; `now < expiry ≤ now + 2 years`. Writes the bounty's record
(the $LEAN fields are written by `postLean`). -/
@[noinline] def postCommon (sponsor bounty config : AccountView) (progId ixPtr : Ptr) (now : UInt64) :
    SolanaM Unit := do
  requireSigner sponsor
  requireSigner bounty
  requireWritable bounty
  requireOwner bounty progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen bounty) == bountySize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 bounty 0) == 0) Err.accountAlreadyInitialized
  checkConfig config progId
  let kind ← loadU8 ixPtr 1
  SolanaM.require (kind <= 1) E.badKind
  let expiry ← loadU64 ixPtr 3
  let last ← checkedAdd64 now maxExpiry
  SolanaM.require (now < expiry && expiry <= last) E.badExpiry
  let c := config.dataPtr
  let d := bounty.dataPtr
  zeroWords d 0 56
  storeU64 d 0 bountyMagic
  storeU8 d bState stOpen
  storeU8 d bKind kind
  copyKey (d + bConfig) config.keyPtr
  copyKey (d + bSponsor) sponsor.keyPtr
  copyKey (d + bRefundTo) sponsor.keyPtr
  if kind == 0 then
    copyKey (d + bFeeVault) (c + cFeeVault)
  storeU64 d bBase (← AccountView.lamports bounty)
  storeU64 d bExpiry expiry
  storeU64 d bGrace (← loadU64 c cGrace)
  storeU64 d bDelay (← loadU64 c cDelay)
  copyKey (d + bHashes) (ixPtr + 11)
  copyKey (d + bHashes + 32) (ixPtr + 43)
  copyKey (d + bHashes + 64) (ixPtr + 75)
  copyKey (d + bHashes + 96) (ixPtr + 107)

/-- The $LEAN part of Post: the vault is a Token-2022 account of the config's mint owned by `vault_auth`, with no
delegate and no close authority; the refund account is a $LEAN account; and this program can sign for
`vault_auth` with the seeds `["vlt1", bounty, bump]`, which a zero-byte allocation proves. Records the vault, its
bump and the refund account. -/
@[noinline] def postLean (bounty config refundTo vault vaultAuth sysProg : AccountView) (ixPtr : Ptr) :
    SolanaM Unit := do
  let mint := config.dataPtr + cLeanMint
  checkLeanAccount vault mint E.badVault
  let v := vault.dataPtr
  SolanaM.require (← pubkeyEq (v + 32) vaultAuth.keyPtr) E.badVault
  SolanaM.require ((← loadU32 v 72) == 0 && (← loadU32 v 129) == 0) E.badVault
  checkLeanAccount refundTo mint E.badVault
  -- an authority that signed the transaction would pass the allocation whatever its address
  SolanaM.require (!(← AccountView.isSigner vaultAuth)) E.badVault
  checkSystemProg sysProg
  let bump ← loadU8 ixPtr 2
  systemAllocateSigned sysProg vaultAuth 0 tagVault bounty.keyPtr bump
  let d := bounty.dataPtr
  storeU8 d bBump bump
  copyKey (d + bRefundTo) refundTo.keyPtr
  copyKey (d + bVault) vault.keyPtr

/-! ## Submit, Award, Veto -/

/-- Counts a submission: the bounty is open and not expired. The commitment stays in the transaction; the index
(the count before) is logged. -/
@[noinline] def submit (prover bounty : AccountView) (progId : Ptr) (now : UInt64) : SolanaM Unit := do
  requireSigner prover
  checkBounty bounty progId
  let d := bounty.dataPtr
  SolanaM.require ((← loadU8 d bState) == stOpen) E.notOpen
  SolanaM.require (now < (← loadU64 d bExpiry)) E.tooLate
  let k ← loadU32 d bSubs
  SolanaM.require (k < 0xFFFFFFFF) Err.arithmeticOverflow
  storeU32 d bSubs (k + 1)
  log64 submitLog k.toUInt64 0 0 0

/-- The checker awards submission `index` to `payee`. -/
@[noinline] def award (checker config bounty payee : AccountView) (progId ixPtr : Ptr) (now : UInt64) :
    SolanaM Unit := do
  checkConfig config progId
  checkBounty bounty progId
  let c := config.dataPtr
  let d := bounty.dataPtr
  requireKey config (d + bConfig) E.wrongAccount
  requireSigner checker
  requireKey checker (← checkerAt c now) E.wrongChecker
  SolanaM.require ((← loadU8 d bState) == stOpen) E.notOpen
  let index ← loadU32 ixPtr 1
  SolanaM.require (index < (← loadU32 d bSubs)) E.badIndex
  let last ← checkedAdd64 (← loadU64 d bExpiry) (← loadU64 d bGrace)
  SolanaM.require (now < last) E.tooLate
  -- (so that Release never sees one account twice)
  requireNotKey payee bounty.keyPtr E.badPayee
  requireNotKey payee (d + bSponsor) E.badPayee
  requireNotKey payee (d + bRefundTo) E.badPayee
  requireNotKey payee (d + bFeeVault) E.badPayee
  requireNotKey payee (d + bVault) E.badPayee
  if (← loadU8 d bKind) == 1 then
    checkLeanAccount payee (c + cLeanMint) E.badPayee
  storeU8 d bState stAwarded
  copyKey (d + bWinner) payee.keyPtr
  copyKey (d + bCommitment) (ixPtr + 5)
  copyKey (d + bVerdict) (ixPtr + 37)
  storeU64 d bAwardTime now
  storeU32 d bAwardIndex index

/-- The admin sends an award back during its veto window: the bounty is open again, the award forgotten. -/
@[noinline] def veto (admin config bounty : AccountView) (progId : Ptr) (now : UInt64) : SolanaM Unit := do
  checkConfig config progId
  checkBounty bounty progId
  let d := bounty.dataPtr
  requireSigner admin
  requireKey admin (config.dataPtr + cAdmin) E.wrongAdmin
  requireKey config (d + bConfig) E.wrongAccount
  SolanaM.require ((← loadU8 d bState) == stAwarded) E.notAwarded
  let last ← checkedAdd64 (← loadU64 d bAwardTime) (← loadU64 d bDelay)
  SolanaM.require (now < last) E.tooLate
  storeU8 d bState stOpen
  zeroWords d bWinner 14

/-! ## Release and Refund -/

/-- The bounty is awarded, its veto window over (`now ≥ award_time + delay`), and of the kind `kind`. -/
@[noinline] def checkDue (bounty : AccountView) (progId : Ptr) (now : UInt64) (kind : UInt8) : SolanaM Unit := do
  checkBounty bounty progId
  let d := bounty.dataPtr
  SolanaM.require ((← loadU8 d bState) == stAwarded) E.notAwarded
  SolanaM.require ((← loadU8 d bKind) == kind) Err.notEnoughAccountKeys
  let due ← checkedAdd64 (← loadU64 d bAwardTime) (← loadU64 d bDelay)
  SolanaM.require (now >= due) E.tooEarly

/-- The bounty is open and of the kind `kind`, `sponsor` is its sponsor, and it may be refunded now: it has
expired (`now ≥ expiry + grace`), or the sponsor signed and there is no submission (a cancel). -/
@[noinline] def checkRefund (bounty sponsor : AccountView) (progId : Ptr) (now : UInt64) (kind : UInt8) :
    SolanaM Unit := do
  checkBounty bounty progId
  let d := bounty.dataPtr
  SolanaM.require ((← loadU8 d bState) == stOpen) E.notOpen
  SolanaM.require ((← loadU8 d bKind) == kind) Err.notEnoughAccountKeys
  requireKey sponsor (d + bSponsor) E.wrongAccount
  let last ← checkedAdd64 (← loadU64 d bExpiry) (← loadU64 d bGrace)
  if now < last then
    SolanaM.require (← AccountView.isSigner sponsor) E.tooEarly
    SolanaM.require ((← loadU32 d bSubs) == 0) E.hasSubmissions

/-- Pays a SOL bounty: `a = lamports − base`, `⌊a/20⌋` to the fee vault, the rest to the winner, `base` (the
rent) to the sponsor; the bounty is left empty. -/
@[noinline] def releaseSol (bounty winner feeVault sponsor : AccountView) (progId : Ptr) (now : UInt64) :
    SolanaM Unit := do
  checkDue bounty progId now 0
  let d := bounty.dataPtr
  requireKey winner (d + bWinner) E.wrongAccount
  requireKey feeVault (d + bFeeVault) E.wrongAccount
  requireKey sponsor (d + bSponsor) E.wrongAccount
  let base ← loadU64 d bBase
  let a ← checkedSub64 (← AccountView.lamports bounty) base Err.insufficientFunds
  let f := a / 20
  moveLamports bounty winner (a - f)
  moveLamports bounty feeVault f
  moveLamports bounty sponsor base
  zeroWords d 0 56

/-- Refunds a SOL bounty: all its lamports (escrow and rent) to the sponsor; the bounty is left empty. -/
@[noinline] def refundSol (bounty sponsor : AccountView) (progId : Ptr) (now : UInt64) : SolanaM Unit := do
  checkRefund bounty sponsor progId now 0
  moveLamports bounty sponsor (← AccountView.lamports bounty)
  zeroWords bounty.dataPtr 0 56

/-- Token-2022 `CloseAccount` of `vault`, its lamports to `dest`, signed for `auth` with the seeds
`[tag, key at keySeed, bump]`. -/
@[noinline] def closeSigned (tokProg vault dest auth : AccountView) (keySeed : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  -- 40 instruction + 48 metas + 168 infos + 8 data + 8 seed bytes + 48 seeds + 16 signer = 336
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let seed := buf + 264
  let seeds := buf + 272
  let signer := buf + 320
  storeU8 data 0 9
  writeMeta metas vault 1 0
  writeMeta (metas + 16) dest 1 0
  writeMeta (metas + 32) auth 0 1
  writeAccountInfo infos vault
  writeAccountInfo (infos + 56) dest
  writeAccountInfo (infos + 112) auth
  writeInstruction buf tokProg.keyPtr metas 3 data 1
  storeU32 seed 0 tagVault
  storeU8 seed 4 bump
  storeU64 seeds 0 seed
  storeU64 seeds 8 4
  storeU64 seeds 16 keySeed
  storeU64 seeds 24 32
  storeU64 seeds 32 (seed + 4)
  storeU64 seeds 40 1
  storeU64 signer 0 seeds
  storeU64 signer 8 3
  let rc ← sysInvokeSignedC buf infos 3 signer 1
  SolanaM.require (rc == 0) rc

/-- Empties a $LEAN bounty's vault into `dest` (a signed `TransferChecked` of its whole balance), closes it to the
sponsor, then gives the bounty's lamports to the sponsor and leaves it empty. `vault`, `mint`, `token_program` are
checked here; `dest` and `sponsor` by the caller. -/
@[noinline] def payOutLean (bounty sponsor dest vault vaultAuth mint tokProg : AccountView) : SolanaM Unit := do
  let d := bounty.dataPtr
  requireKey vault (d + bVault) E.wrongAccount
  SolanaM.require (← isToken2022 tokProg.keyPtr) Err.incorrectProgramId
  requireKey mint vault.dataPtr E.wrongAccount
  let bump ← loadU8 d bBump
  let t ← AccountView.readDataU64 vault 64
  if t > 0 then
    let dec ← AccountView.readDataU8 mint 44
    tokenTransferCheckedSigned tokProg vault mint dest vaultAuth t dec tagVault bounty.keyPtr bump
  closeSigned tokProg vault sponsor vaultAuth bounty.keyPtr bump
  moveLamports bounty sponsor (← AccountView.lamports bounty)
  zeroWords d 0 56

@[noinline] def releaseLean (bounty winner sponsor vault vaultAuth mint tokProg : AccountView) (progId : Ptr)
    (now : UInt64) : SolanaM Unit := do
  checkDue bounty progId now 1
  let d := bounty.dataPtr
  requireKey winner (d + bWinner) E.wrongAccount
  requireKey sponsor (d + bSponsor) E.wrongAccount
  payOutLean bounty sponsor winner vault vaultAuth mint tokProg

@[noinline] def refundLean (bounty sponsor refundTo vault vaultAuth mint tokProg : AccountView) (progId : Ptr)
    (now : UInt64) : SolanaM Unit := do
  checkRefund bounty sponsor progId now 1
  requireKey refundTo (bounty.dataPtr + bRefundTo) E.wrongAccount
  payOutLean bounty sponsor refundTo vault vaultAuth mint tokProg

/-! ## Entrypoint -/

/-- The Clock sysvar's `unix_timestamp`, as unsigned seconds. -/
@[inline] def clockNow : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let _ ← getClock buf
  loadU64 buf 32

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let now ← clockNow
  AccountView.requireNonDup a0
  if op == 0 then
    SolanaM.require (n == 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 17) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    initConfig a0 a1 a2 a3 a4 progId ix.ptr
  else if op == 1 then
    SolanaM.require (n == 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 17) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2c ← AccountView.nextCursor a1
    let a2 ← AccountView.resolveDup a2c 0 a0
    let a3 ← nextDistinct a2c
    let a4 ← nextDistinct a3
    setConfig a0 a1 a2 a3 a4 progId ix.ptr now
  else if op == 2 then
    SolanaM.require (ix.len == 139) Err.invalidInstructionData
    let lean := (← loadU8 ix.ptr 1) == 1
    SolanaM.require (n == (if lean then 7 else 3)) Err.notEnoughAccountKeys
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    postCommon a0 a1 a2 progId ix.ptr now
    if lean then
      let a3 ← nextDistinct a2
      let a4 ← nextDistinct a3
      let a5 ← nextDistinct a4
      let a6 ← nextDistinct a5
      postLean a1 a2 a3 a4 a5 a6 ix.ptr
  else if op == 3 then
    SolanaM.require (n == 3) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 33) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2c ← AccountView.nextCursor a1
    let _ ← AccountView.resolveDup a2c 0 a0
    submit a0 a1 progId now
  else if op == 4 then
    SolanaM.require (n == 4) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 69) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    award a0 a1 a2 a3 progId ix.ptr now
  else if op == 5 then
    SolanaM.require (n == 3) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    veto a0 a1 a2 progId now
  else if op == 6 || op == 7 then
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    if op == 6 && n == 4 then
      let a2 ← nextDistinct a1
      let a3 ← nextDistinct a2
      releaseSol a0 a1 a2 a3 progId now
    else if op == 7 && n == 2 then
      refundSol a0 a1 progId now
    else
      SolanaM.require (n == 7) Err.notEnoughAccountKeys
      let a2 ← nextDistinct a1
      let a3 ← nextDistinct a2
      let a4 ← nextDistinct a3
      let a5 ← nextDistinct a4
      let a6 ← nextDistinct a5
      if op == 6 then
        releaseLean a0 a1 a2 a3 a4 a5 a6 progId now
      else
        refundLean a0 a1 a2 a3 a4 a5 a6 progId now
  else
    SolanaM.fail Err.invalidInstructionData

end Market
