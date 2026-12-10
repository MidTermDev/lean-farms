import Kit

/-!
# Lean Proofs: the market program

Bounties for proofs, each an open vault (DESIGN.md §2.3, §2.4, §10). A sponsor posts a bounty about a frozen Lean
statement; the escrow is SOL in the bounty account itself, or $LEAN in a Token-2022 vault its PDA owns. Anyone
adds to an open bounty with `Contribute`, which records the amount in a receipt account of (bounty, contributor).
Provers commit submissions; the checker key awards the first passing one; after a veto window anyone releases the
whole escrow to the winner (SOL: 5% to the fee vault). An unawarded bounty is refunded after `expiry + grace`
(or cancelled by its sponsor while it has no submission and no contributor): every receipt pays its contributor
back exactly its amount, and the rest of the escrow goes to the sponsor. Nothing else moves escrow.

A bounty account is a fresh keypair's (the sponsor chooses the expiry), or the **canonical** account of its
statement: the address of the seeds `["cbt1", sha256(config ‖ kind ‖ program_id ‖ build_hash ‖ statement_hash ‖
env_hash), bump]`, which this program allocates itself and whose expiry is `now + term` of the config. There is
one canonical bounty per config, kind and statement at a time.

Every account of an instruction is a distinct, full account (a repeat is refused), except where noted:
SetConfig's `new_admin`, Submit's `payee` and a $LEAN Post's `refund_owner` may repeat account 0.

## Accounts

Config (owned by this program, 224 bytes):

    [0..8]     magic "LPMCONF2"        [8..40]    admin            [40..72]   checker
    [72..104]  fee_vault               [104..136] lean_mint        [136]      lean_decimals
    [144..152] delay                   [152..160] grace
    [160..192] next_checker            [192..200] next_from: from this time on, next_checker is the checker
                                                  (0: no change pending)
    [200..208] min_sol                 [208..216] min_lean: the least amount of one Contribute
    [216..224] term: a canonical bounty expires this long after it is posted

Bounty (owned by this program, 464 bytes):

    [0..8] magic "LPMBNTY2"  [8] state 1 OPEN 2 AWARDED 3 REFUNDING 4 PAID  [9] kind 0 SOL 1 $LEAN  [10] vault_bump
    [12..16] submissions     [16] config  [48] sponsor  [80] refund_owner  [112] vault  [144] fee_vault
    [176] base  [184] expiry  [192] grace  [200] delay  [208] program_id  [240] build_hash
    [272] statement_hash  [304] env_hash  [336] winner (SOL: the account paid; $LEAN: the wallet whose $LEAN
    accounts may be paid)  [368] commitment  [400] verdict_hash
    [432] award_time  [440..444] award_index
    [448..456] receipts: the receipts not yet settled
    [456..464] contributed: the sum of their amounts (0 once paid out)

Receipt (owned by this program, 80 bytes):

    [0..8] magic "LPMRCPT1"  [8..40] bounty  [40..72] contributor  [72..80] amount

While a bounty is OPEN, AWARDED or REFUNDING its escrow holds at least `contributed` (SOL: above `base`): a
Contribute adds the same amount to both, a settled receipt takes the same amount from both, and the sponsor's
refund takes only what is above.

## Instructions (tag = first byte)

    0 InitConfig  [0, delay u64, grace u64, min_sol u64, min_lean u64, term u64]
                  admin (S), config (S, W), checker, fee_vault (W), lean_mint
    1 SetConfig   [1, delay u64, grace u64, min_sol u64, min_lean u64, term u64]
                  admin (S), config (W), new_admin, checker, fee_vault (W)
    2 Post        [2, kind, vault_bump, expiry u64, program_id, build_hash, statement_hash, env_hash, bounty_bump]
                  SOL: sponsor (S), bounty (W; S unless canonical), config, system_program
                  $LEAN: + refund_owner, vault, vault_auth (W)
                  canonical (the bounty did not sign): expiry is 0 in the data
    3 Submit      [3, commitment 32]          prover (S), bounty (W), payee
    4 Award       [4, index u32, commitment 32, verdict_hash 32]   checker (S), config, bounty (W), payee (SOL: W)
    5 Veto        [5]                         admin (S), config, bounty (W)
    6 Release     [6]   SOL: bounty (W), winner (W), fee_vault (W), sponsor (W)
                        $LEAN: bounty (W), to (W), sponsor (W), vault (W), vault_auth, mint, token_program
    7 Refund      [7]   SOL: bounty (W), sponsor (W)
                        $LEAN: bounty (W), sponsor (W), to (W), vault (W), vault_auth, mint, token_program
    8 Contribute  [8, amount u64]
                  SOL: contributor (S, W), bounty (W), receipt (W), config, system_program
                  $LEAN: contributor (S), bounty (W), receipt (W), config, from (W), vault (W), mint, token_program
    9 RefundContribution [9]
                  SOL (or any paid bounty): bounty (W), receipt (W), contributor (W)
                  $LEAN: bounty (W), receipt (W), contributor (W), to (W), vault (W), vault_auth, mint, token_program

Release pays the whole escrow (a $LEAN bounty: into any $LEAN account the winner's wallet owns, so that a
payout can always be made); with receipts outstanding the bounty stays as PAID until each is settled (its rent
to its contributor), else it is closed at once. Refund pays the sponsor what the escrow holds above `contributed`
(a $LEAN bounty: into any $LEAN account that `refund_owner` owns), marks an OPEN bounty REFUNDING, and closes the
bounty (and its emptied $LEAN vault) to the sponsor once no receipt is left: it is called again for that after
the last RefundContribution. RefundContribution pays a receipt's amount and rent to its contributor (a $LEAN
amount: into any $LEAN account the contributor owns) when the bounty is REFUNDING, or OPEN past `expiry + grace`;
on a PAID bounty it returns the rent alone.
-/

open LeanSVM Kit LeanSVM.CPI

namespace Market

/-! ## Constants -/

abbrev configMagic  : UInt64 := 0x32464e4f434d504c  -- "LPMCONF2"
abbrev bountyMagic  : UInt64 := 0x3259544e424d504c  -- "LPMBNTY2"
abbrev receiptMagic : UInt64 := 0x31545043524d504c  -- "LPMRCPT1"
abbrev tagVault     : UInt32 := 0x31746c76          -- "vlt1"
abbrev tagBounty    : UInt32 := 0x31746263          -- "cbt1"
abbrev submitLog   : UInt64 := 0x4c504d53          -- "SMPL": the indexer's tag for a Submit's log line

abbrev configSize  : UInt64 := 224
abbrev bountySize  : UInt64 := 464
abbrev receiptSize : UInt64 := 80

abbrev cAdmin       : UInt64 := 8
abbrev cChecker     : UInt64 := 40
abbrev cFeeVault    : UInt64 := 72
abbrev cLeanMint    : UInt64 := 104
abbrev cDecimals    : UInt64 := 136
abbrev cDelay       : UInt64 := 144
abbrev cGrace       : UInt64 := 152
abbrev cNextChecker : UInt64 := 160
abbrev cNextFrom    : UInt64 := 192
abbrev cMinSol      : UInt64 := 200
abbrev cMinLean     : UInt64 := 208
abbrev cTerm        : UInt64 := 216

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
abbrev bReceipts   : UInt64 := 448
abbrev bContributed : UInt64 := 456

abbrev rBounty      : UInt64 := 8
abbrev rContributor : UInt64 := 40
abbrev rAmount      : UInt64 := 72

abbrev stOpen    : UInt8 := 1
abbrev stAwarded : UInt8 := 2
abbrev stRefunding : UInt8 := 3
abbrev stPaid    : UInt8 := 4

abbrev maxDelay  : UInt64 := 2592000    -- 30 days
abbrev maxGrace  : UInt64 := 7776000    -- 90 days
abbrev maxExpiry : UInt64 := 63158400   -- two years
/-- The rent-exempt minimum of a bounty account (464 bytes): what a bounty must hold when it is posted, so that
it stays on chain for as long as a receipt names it. -/
abbrev bountyRent : UInt64 := 4120320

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
abbrev belowMin       : UInt64 := 18
abbrev badReceipt     : UInt64 := 19
abbrev badMint        : UInt64 := 20
abbrev hasContributors : UInt64 := 21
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

/-- A $LEAN account (as `checkLeanAccount`) that the key at `owner` owns: where a refund may go. Anyone can make
such an account for any owner, so a refund cannot be blocked by what its receiver did to an account. -/
@[noinline] def checkOwnedLean (acc : AccountView) (mint owner : Ptr) : SolanaM Unit := do
  checkLeanAccount acc mint E.wrongAccount
  SolanaM.require (← pubkeyEq (acc.dataPtr + 32) owner) E.wrongAccount

/-- The extension entries of a Token-2022 mint, read as Token-2022 reads them (type u16, length u16, value), from
data offset `off` to the end or to the first unused entry (type 0): every type is one of 18 to 23 (metadata
pointer, token metadata, group pointer, token group, group member pointer, token group member), which have no
part in a transfer. At most `fuel` entries. (The farm program's check, `farm/LeanFarms/Program.lean`.) -/
def mintExts (d : Ptr) (len off fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    SolanaM.fail E.badMint
  else if len < off + 4 then
    return ()
  else
    let t ← loadU16 d off
    if t == 0 then
      return ()
    else
      SolanaM.require (18 <= t && t <= 23) E.badMint
      let l ← loadU16 d (off + 2)
      mintExts d len (off + 4 + l.toUInt64) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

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

/-- A writable receipt account of this program (initialized or not). -/
@[noinline] def checkReceipt (receipt : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable receipt
  requireOwner receipt progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == receiptSize) Err.invalidAccountData

/-- `delay`, `grace` and `term` within their bounds. -/
@[inline] def checkTimes (delay grace term : UInt64) : SolanaM Unit :=
  SolanaM.require (delay <= maxDelay && grace <= maxGrace && term > 0 && term <= maxExpiry) E.badConfig

/-- Where the checker's key is in a config's data `d` at time `now`: a pending change counts from `next_from`. -/
@[inline] def checkerAt (d : Ptr) (now : UInt64) : SolanaM Ptr := do
  let t ← loadU64 d cNextFrom
  return (if t != 0 && now >= t then d + cNextChecker else d + cChecker)

/-! ## Config -/

/-- Writes the five terms of the instruction data (`delay`, `grace`, `min_sol`, `min_lean`, `term`), checked. -/
@[noinline] def storeTerms (d ixPtr : Ptr) : SolanaM Unit := do
  let delay ← loadU64 ixPtr 1
  let grace ← loadU64 ixPtr 9
  let term ← loadU64 ixPtr 33
  checkTimes delay grace term
  storeU64 d cDelay delay
  storeU64 d cGrace grace
  storeU64 d cMinSol (← loadU64 ixPtr 17)
  storeU64 d cMinLean (← loadU64 ixPtr 25)
  storeU64 d cTerm term

@[noinline] def initConfig (admin config checker feeVault leanMint : AccountView) (progId ixPtr : Ptr) :
    SolanaM Unit := do
  requireSigner admin
  requireSigner config
  requireWritable config
  requireOwner config progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen config) == configSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 config 0) == 0) Err.accountAlreadyInitialized
  -- the $LEAN mint: a Token-2022 mint (82 bytes, or more with its account type 1 at 165), initialized, that
  -- nobody can freeze an account of, and whose extensions are all of the six that have no part in a transfer
  SolanaM.require (← isToken2022 leanMint.ownerPtr) Err.illegalOwner
  let ml ← AccountView.dataLen leanMint
  SolanaM.require (ml == 82 || (ml > 165 && (← AccountView.readDataU8 leanMint 165) == 1)) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 leanMint 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.readDataU32 leanMint 46) == 0) E.badMint
  mintExts leanMint.dataPtr ml 166 8
  -- (the fee vault was passed writable: the runtime allows that of no reserved address, so Release can credit it)
  SolanaM.require (← AccountView.isWritable feeVault) E.badConfig
  let d := config.dataPtr
  zeroWords d 0 28
  storeU64 d 0 configMagic
  copyKey (d + cAdmin) admin.keyPtr
  copyKey (d + cChecker) checker.keyPtr
  copyKey (d + cFeeVault) feeVault.keyPtr
  copyKey (d + cLeanMint) leanMint.keyPtr
  storeU8 d cDecimals (← AccountView.readDataU8 leanMint 44)
  storeTerms d ixPtr

/-- A new checker key takes effect `delay` seconds after the change (the config's delay before it), so that a
watcher can veto what a stolen admin key installs: until then the current checker stays. -/
@[noinline] def setConfig (admin config newAdmin checker feeVault : AccountView) (progId ixPtr : Ptr) (now : UInt64) :
    SolanaM Unit := do
  checkConfig config progId
  requireWritable config
  let d := config.dataPtr
  requireSigner admin
  requireKey admin (d + cAdmin) E.wrongAdmin
  SolanaM.require (← AccountView.isWritable feeVault) E.badConfig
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
  storeTerms d ixPtr

/-! ## Post -/

/-- Makes the canonical bounty account of the statement in the instruction data: allocates it and assigns it to
this program, signing for the address of the seeds `["cbt1", h, bump]`, `h = sha256(config ‖ kind ‖ the four
hashes)`. The runtime refuses either call unless `bounty` is that address. Lamports sent to the address
beforehand do not matter. An account that has data already is not allocated again: it is this program's (only
this program signs for the address), either a bounty that is still there, which the caller refuses by its magic,
or the emptied account of a closed one that was sent lamports in the transaction that closed it and so was not
deleted; the assignment, which then changes nothing, still proves the address. -/
@[noinline] def createCanonical (bounty config sysProg : AccountView) (progId ixPtr : Ptr) : SolanaM Unit := do
  checkSystemProg sysProg
  -- 48 bytes of slices, 32 of digest
  let buf ← stackAlloc 80
  storeU64 buf 0 config.keyPtr
  storeU64 buf 8 32
  storeU64 buf 16 (ixPtr + 1)
  storeU64 buf 24 1
  storeU64 buf 32 (ixPtr + 11)
  storeU64 buf 40 128
  let rc ← sha256 buf 3 (buf + 48)
  SolanaM.require (rc == 0) rc
  let bump ← loadU8 ixPtr 139
  if (← AccountView.dataLen bounty) == 0 then
    systemAllocateSigned sysProg bounty bountySize tagBounty (buf + 48) bump
  systemAssignSigned sysProg bounty progId tagBounty (buf + 48) bump

/-- The common part of Post: the sponsor signed; the config is this program's; the bounty is a writable,
uninitialized account of this program of 464 bytes holding its rent, which signed, or else is the canonical
account of the statement and is made here; neither the sponsor nor the bounty is the config's fee vault, and the sponsor is not
the $LEAN mint; `now < expiry ≤ now + 2 years`, or for a canonical bounty `expiry = now + term`.
Writes the bounty's record (the $LEAN fields are written by `postLean`). -/
@[noinline] def postCommon (sponsor bounty config sysProg : AccountView) (progId ixPtr : Ptr) (now : UInt64) :
    SolanaM Unit := do
  requireSigner sponsor
  checkConfig config progId
  let c := config.dataPtr
  let given ← loadU64 ixPtr 3
  let canonical := !(← AccountView.isSigner bounty)
  if canonical then
    SolanaM.require (given == 0) E.badExpiry
    createCanonical bounty config sysProg progId ixPtr
  requireWritable bounty
  requireOwner bounty progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen bounty) == bountySize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 bounty 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.lamports bounty) >= bountyRent) Err.insufficientFunds
  -- (so that Release and Refund never see one account twice: they name the sponsor beside the fee vault or the mint)
  requireNotKey sponsor (c + cFeeVault) E.wrongAccount
  requireNotKey sponsor (c + cLeanMint) E.wrongAccount
  requireNotKey bounty (c + cFeeVault) E.wrongAccount
  let kind ← loadU8 ixPtr 1
  SolanaM.require (kind <= 1) E.badKind
  let term ← loadU64 c cTerm
  let last ← checkedAdd64 now (if canonical then term else maxExpiry)
  let expiry := if canonical then last else given
  SolanaM.require (now < expiry && expiry <= last) E.badExpiry
  let d := bounty.dataPtr
  zeroWords d 0 58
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
extension or the immutable-owner one alone (165 or 170 bytes), no delegate and no close authority; and this
program can sign for `vault_auth` with the seeds `["vlt1", bounty, bump]`, which a zero-byte allocation proves.
Records the vault, its bump and the owner of the accounts the sponsor's refund may go to. -/
@[noinline] def postLean (bounty config refundOwner vault vaultAuth sysProg : AccountView) (ixPtr : Ptr) :
    SolanaM Unit := do
  let mint := config.dataPtr + cLeanMint
  checkLeanAccount vault mint E.badVault
  if (← AccountView.dataLen vault) != 165 then
    SolanaM.require ((← AccountView.dataLen vault) == 170) E.badVault
    SolanaM.require ((← AccountView.readDataU8 vault 165) == 2) E.badVault
    SolanaM.require ((← AccountView.readDataU32 vault 166) == 7) E.badVault
  let v := vault.dataPtr
  SolanaM.require (← pubkeyEq (v + 32) vaultAuth.keyPtr) E.badVault
  SolanaM.require ((← loadU32 v 72) == 0 && (← loadU32 v 129) == 0) E.badVault
  -- an authority that signed the transaction would pass the allocation whatever its address
  SolanaM.require (!(← AccountView.isSigner vaultAuth)) E.badVault
  checkSystemProg sysProg
  let bump ← loadU8 ixPtr 2
  systemAllocateSigned sysProg vaultAuth 0 tagVault bounty.keyPtr bump
  let d := bounty.dataPtr
  storeU8 d bBump bump
  copyKey (d + bRefundTo) refundOwner.keyPtr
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
  -- SOL: the payee is the account Release pays. It is none of the accounts Release names beside it (an account
  -- given twice is refused), and it was passed writable, which the runtime allows of no reserved address: so a
  -- Release can always name it and credit it. $LEAN: the payee is only a key, the winner's wallet; Release pays
  -- any $LEAN account that key owns, so nothing done to one token account can keep the payout from it.
  if (← loadU8 d bKind) == 0 then
    requireNotKey payee bounty.keyPtr E.badPayee
    requireNotKey payee (d + bSponsor) E.badPayee
    requireNotKey payee (d + bFeeVault) E.badPayee
    SolanaM.require (← AccountView.isWritable payee) E.badPayee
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

/-! ## Contribute -/

/-- The common part of Contribute: the contributor signed; the bounty is an open one of the kind `kind` under
`config`, not expired; `amount` is at least the config's minimum for the kind, and not 0; the receipt is this
program's, funded, and either new (then it is written for this bounty and contributor, and counted) or this
bounty's and this contributor's. Adds `amount` to the receipt and to the bounty's `contributed`. The caller
moves the amount into the escrow. -/
@[noinline] def contribute (contributor bounty receipt config : AccountView) (progId : Ptr)
    (now amount : UInt64) (kind : UInt8) : SolanaM Unit := do
  requireSigner contributor
  checkBounty bounty progId
  checkConfig config progId
  let d := bounty.dataPtr
  requireKey config (d + bConfig) E.wrongAccount
  SolanaM.require ((← loadU8 d bState) == stOpen) E.notOpen
  SolanaM.require ((← loadU8 d bKind) == kind) Err.notEnoughAccountKeys
  SolanaM.require (now < (← loadU64 d bExpiry)) E.tooLate
  let least ← loadU64 config.dataPtr (if kind == 0 then cMinSol else cMinLean)
  SolanaM.require (amount > 0 && amount >= least) E.belowMin
  checkReceipt receipt progId
  -- (an account closed earlier in the same transaction has no lamports and would vanish with its record)
  SolanaM.require ((← AccountView.lamports receipt) > 0) E.badReceipt
  let r := receipt.dataPtr
  let magic ← loadU64 r 0
  if magic == 0 then
    storeU64 d bReceipts (← checkedAdd64 (← loadU64 d bReceipts) 1)
    storeU64 r 0 receiptMagic
    copyKey (r + rBounty) bounty.keyPtr
    copyKey (r + rContributor) contributor.keyPtr
    storeU64 r rAmount 0
  else
    SolanaM.require (magic == receiptMagic) E.badReceipt
    SolanaM.require (← pubkeyEq (r + rBounty) bounty.keyPtr) E.badReceipt
    SolanaM.require (← pubkeyEq (r + rContributor) contributor.keyPtr) E.badReceipt
  storeU64 r rAmount (← checkedAdd64 (← loadU64 r rAmount) amount)
  storeU64 d bContributed (← checkedAdd64 (← loadU64 d bContributed) amount)

@[noinline] def contributeSol (contributor bounty receipt config sysProg : AccountView) (progId ixPtr : Ptr)
    (now : UInt64) : SolanaM Unit := do
  let amount ← loadU64 ixPtr 1
  contribute contributor bounty receipt config progId now amount 0
  checkSystemProg sysProg
  systemTransfer sysProg contributor bounty amount

/-- `from` is the contributor's own token account (a delegate cannot contribute another's tokens); the vault,
the mint and the token program are the recorded ones. -/
@[noinline] def contributeLean (contributor bounty receipt config src vault mint tokProg : AccountView)
    (progId ixPtr : Ptr) (now : UInt64) : SolanaM Unit := do
  let amount ← loadU64 ixPtr 1
  contribute contributor bounty receipt config progId now amount 1
  let c := config.dataPtr
  requireKey vault (bounty.dataPtr + bVault) E.wrongAccount
  requireKey mint (c + cLeanMint) E.wrongAccount
  SolanaM.require (← isToken2022 tokProg.keyPtr) Err.incorrectProgramId
  checkOwnedLean src (c + cLeanMint) contributor.keyPtr
  tokenTransferChecked tokProg src mint vault contributor amount (← loadU8 c cDecimals)

/-! ## Release, Refund, RefundContribution -/

/-- The bounty is awarded, its veto window over (`now ≥ award_time + delay`), and of the kind `kind`. -/
@[noinline] def checkDue (bounty : AccountView) (progId : Ptr) (now : UInt64) (kind : UInt8) : SolanaM Unit := do
  checkBounty bounty progId
  let d := bounty.dataPtr
  SolanaM.require ((← loadU8 d bState) == stAwarded) E.notAwarded
  SolanaM.require ((← loadU8 d bKind) == kind) Err.notEnoughAccountKeys
  let due ← checkedAdd64 (← loadU64 d bAwardTime) (← loadU64 d bDelay)
  SolanaM.require (now >= due) E.tooEarly

/-- The bounty is of the kind `kind`, `sponsor` is its sponsor, and the sponsor's part may be refunded now: the
bounty is REFUNDING or PAID already; or it is OPEN and has expired (`now ≥ expiry + grace`), or the sponsor
signed and there is no submission and no receipt (a cancel). An OPEN bounty becomes REFUNDING. -/
@[noinline] def checkRefund (bounty sponsor : AccountView) (progId : Ptr) (now : UInt64) (kind : UInt8) :
    SolanaM Unit := do
  checkBounty bounty progId
  let d := bounty.dataPtr
  SolanaM.require ((← loadU8 d bKind) == kind) Err.notEnoughAccountKeys
  requireKey sponsor (d + bSponsor) E.wrongAccount
  let st ← loadU8 d bState
  if st == stOpen then
    let last ← checkedAdd64 (← loadU64 d bExpiry) (← loadU64 d bGrace)
    if now < last then
      SolanaM.require (← AccountView.isSigner sponsor) E.tooEarly
      SolanaM.require ((← loadU32 d bSubs) == 0) E.hasSubmissions
      SolanaM.require ((← loadU64 d bReceipts) == 0) E.hasContributors
    storeU8 d bState stRefunding
  else
    SolanaM.require (st == stRefunding || st == stPaid) E.notOpen

/-- Pays a SOL bounty: `a = lamports − base`, `⌊a/20⌋` to the fee vault, the rest to the winner. With no receipt
left the rent goes to the sponsor and the bounty is left empty; else it stays, PAID, until its receipts are
settled. -/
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
  if (← loadU64 d bReceipts) == 0 then
    moveLamports bounty sponsor base
    zeroWords d 0 58
  else
    storeU8 d bState stPaid
    storeU64 d bContributed 0

/-- The sponsor's refund of a SOL bounty: what it holds above its rent and `contributed`; with no receipt left,
all its lamports, and the bounty is left empty. -/
@[noinline] def refundSol (bounty sponsor : AccountView) (progId : Ptr) (now : UInt64) : SolanaM Unit := do
  checkRefund bounty sponsor progId now 0
  let d := bounty.dataPtr
  let all ← AccountView.lamports bounty
  if (← loadU64 d bReceipts) == 0 then
    moveLamports bounty sponsor all
    zeroWords d 0 58
  else
    let keep ← checkedAdd64 (← loadU64 d bBase) (← loadU64 d bContributed)
    moveLamports bounty sponsor (← checkedSub64 all keep Err.insufficientFunds)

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

/-- The vault, the mint and the token program of a $LEAN bounty's payment are the recorded vault, its mint, and
Token-2022. -/
@[noinline] def checkVaultCall (bounty vault mint tokProg : AccountView) : SolanaM Unit := do
  requireKey vault (bounty.dataPtr + bVault) E.wrongAccount
  SolanaM.require (← isToken2022 tokProg.keyPtr) Err.incorrectProgramId
  requireKey mint vault.dataPtr E.wrongAccount

/-- A signed `TransferChecked` of `amount` from a $LEAN bounty's vault to `dest`. -/
@[noinline] def payLean (bounty dest vault vaultAuth mint tokProg : AccountView) (amount : UInt64) : SolanaM Unit := do
  tokenTransferCheckedSigned tokProg vault mint dest vaultAuth amount (← AccountView.readDataU8 mint 44) tagVault
    bounty.keyPtr (← loadU8 bounty.dataPtr bBump)

/-- Pays `dest` what a $LEAN bounty's vault holds above `contributed`; then, with no receipt left, closes the
vault to the sponsor, gives the bounty's lamports to the sponsor and leaves it empty. `dest` and `sponsor` are
checked by the caller. -/
@[noinline] def payOutLean (bounty sponsor dest vault vaultAuth mint tokProg : AccountView) : SolanaM Unit := do
  let d := bounty.dataPtr
  checkVaultCall bounty vault mint tokProg
  let t ← checkedSub64 (← AccountView.readDataU64 vault 64) (← loadU64 d bContributed) Err.insufficientFunds
  if t > 0 then
    payLean bounty dest vault vaultAuth mint tokProg t
  if (← loadU64 d bReceipts) == 0 then
    closeSigned tokProg vault sponsor vaultAuth bounty.keyPtr (← loadU8 d bBump)
    moveLamports bounty sponsor (← AccountView.lamports bounty)
    zeroWords d 0 58

/-- Pays a $LEAN bounty: the whole vault into `dest`, any $LEAN account that the recorded winner (a wallet's key)
owns: whoever sends Release chooses which, but only among the winner's own. With receipts left it stays, PAID. -/
@[noinline] def releaseLean (bounty dest sponsor vault vaultAuth mint tokProg : AccountView) (progId : Ptr)
    (now : UInt64) : SolanaM Unit := do
  checkDue bounty progId now 1
  let d := bounty.dataPtr
  checkOwnedLean dest mint.keyPtr (d + bWinner)
  requireKey sponsor (d + bSponsor) E.wrongAccount
  storeU8 d bState stPaid
  storeU64 d bContributed 0
  payOutLean bounty sponsor dest vault vaultAuth mint tokProg

/-- The sponsor's refund of a $LEAN bounty, into a $LEAN account that `refund_owner` owns. -/
@[noinline] def refundLean (bounty sponsor dest vault vaultAuth mint tokProg : AccountView) (progId : Ptr)
    (now : UInt64) : SolanaM Unit := do
  checkRefund bounty sponsor progId now 1
  checkOwnedLean dest mint.keyPtr (bounty.dataPtr + bRefundTo)
  payOutLean bounty sponsor dest vault vaultAuth mint tokProg

/-- Settles a receipt: it is this bounty's and `contributor` is its contributor. On a PAID bounty nothing is
owed. Else the bounty is REFUNDING, or OPEN past `expiry + grace`, and the receipt's amount is owed: it is
taken from `contributed`. The receipt is no longer counted; its lamports go to the contributor and it is left
empty. Answers what is owed. -/
@[noinline] def settle (bounty receipt contributor : AccountView) (progId : Ptr) (now : UInt64) : SolanaM UInt64 := do
  checkBounty bounty progId
  checkReceipt receipt progId
  let d := bounty.dataPtr
  let r := receipt.dataPtr
  SolanaM.require ((← loadU64 r 0) == receiptMagic) E.badReceipt
  SolanaM.require (← pubkeyEq (r + rBounty) bounty.keyPtr) E.badReceipt
  requireKey contributor (r + rContributor) E.wrongAccount
  let st ← loadU8 d bState
  let mut owed : UInt64 := 0
  if st != stPaid then
    if st == stOpen then
      let last ← checkedAdd64 (← loadU64 d bExpiry) (← loadU64 d bGrace)
      SolanaM.require (now >= last) E.tooEarly
    else
      SolanaM.require (st == stRefunding) E.tooEarly
    owed ← loadU64 r rAmount
    storeU64 d bContributed (← checkedSub64 (← loadU64 d bContributed) owed Err.insufficientFunds)
  storeU64 d bReceipts (← checkedSub64 (← loadU64 d bReceipts) 1 Err.insufficientFunds)
  moveLamports receipt contributor (← AccountView.lamports receipt)
  zeroWords r 0 10
  return owed

/-- RefundContribution with three accounts: a SOL bounty's receipt (its amount, from the bounty's lamports), or
the receipt of a PAID bounty of either kind (nothing owed). -/
@[noinline] def refundContributionSol (bounty receipt contributor : AccountView) (progId : Ptr) (now : UInt64) :
    SolanaM Unit := do
  let owed ← settle bounty receipt contributor progId now
  if owed > 0 then
    SolanaM.require ((← loadU8 bounty.dataPtr bKind) == 0) Err.notEnoughAccountKeys
    moveLamports bounty contributor owed

/-- RefundContribution of a $LEAN bounty's receipt: its amount from the vault into a $LEAN account the
contributor owns. -/
@[noinline] def refundContributionLean (bounty receipt contributor dest vault vaultAuth mint tokProg : AccountView)
    (progId : Ptr) (now : UInt64) : SolanaM Unit := do
  let owed ← settle bounty receipt contributor progId now
  SolanaM.require ((← loadU8 bounty.dataPtr bKind) == 1) Err.notEnoughAccountKeys
  if owed > 0 then
    checkVaultCall bounty vault mint tokProg
    checkOwnedLean dest mint.keyPtr contributor.keyPtr
    payLean bounty dest vault vaultAuth mint tokProg owed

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
    SolanaM.require (ix.len == 41) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    initConfig a0 a1 a2 a3 a4 progId ix.ptr
  else if op == 1 then
    SolanaM.require (n == 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 41) Err.invalidInstructionData
    let a1 ← nextDistinct a0
    let a2c ← AccountView.nextCursor a1
    let a2 ← AccountView.resolveDup a2c 0 a0
    let a3 ← nextDistinct a2c
    let a4 ← nextDistinct a3
    setConfig a0 a1 a2 a3 a4 progId ix.ptr now
  else if op == 2 then
    SolanaM.require (ix.len == 140) Err.invalidInstructionData
    let lean := (← loadU8 ix.ptr 1) == 1
    SolanaM.require (n == (if lean then 7 else 4)) Err.notEnoughAccountKeys
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    if lean then
      -- (the accounts are found before the bounty's data can grow)
      let a4c ← AccountView.nextCursor a3
      let a4 ← AccountView.resolveDup a4c 0 a0
      let a5 ← nextDistinct a4c
      let a6 ← nextDistinct a5
      postCommon a0 a1 a2 a3 progId ix.ptr now
      postLean a1 a2 a4 a5 a6 a3 ix.ptr
    else
      postCommon a0 a1 a2 a3 progId ix.ptr now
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
  else if op == 8 then
    SolanaM.require (ix.len == 9) Err.invalidInstructionData
    SolanaM.require (n == 5 || n == 8) Err.notEnoughAccountKeys
    let a1 ← nextDistinct a0
    let a2 ← nextDistinct a1
    let a3 ← nextDistinct a2
    let a4 ← nextDistinct a3
    if n == 5 then
      contributeSol a0 a1 a2 a3 a4 progId ix.ptr now
    else
      let a5 ← nextDistinct a4
      let a6 ← nextDistinct a5
      let a7 ← nextDistinct a6
      contributeLean a0 a1 a2 a3 a4 a5 a6 a7 progId ix.ptr now
  else if op == 6 || op == 7 || op == 9 then
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    -- Release 4 or 7 accounts, Refund 2 or 7, RefundContribution 3 or 8
    SolanaM.require (n == (if op == 6 then 4 else if op == 7 then 2 else 3) || n == (if op == 9 then 8 else 7))
      Err.notEnoughAccountKeys
    let a1 ← nextDistinct a0
    if n == 2 then
      refundSol a0 a1 progId now
    else
      let a2 ← nextDistinct a1
      if n == 3 then
        refundContributionSol a0 a1 a2 progId now
      else
        let a3 ← nextDistinct a2
        if n == 4 then
          releaseSol a0 a1 a2 a3 progId now
        else
          let a4 ← nextDistinct a3
          let a5 ← nextDistinct a4
          let a6 ← nextDistinct a5
          if op == 9 then
            let a7 ← nextDistinct a6
            refundContributionLean a0 a1 a2 a3 a4 a5 a6 a7 progId now
          else
            if op == 6 then
              releaseLean a0 a1 a2 a3 a4 a5 a6 progId now
            else
              refundLean a0 a1 a2 a3 a4 a5 a6 progId now
  else
    SolanaM.fail Err.invalidInstructionData

end Market
