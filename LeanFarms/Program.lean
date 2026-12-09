import Kit

/-!
# Lean Farms: the farm program

A farm pays a fixed budget of a reward token, at a fixed rate per slot between two slots, to whoever stakes a
stake token in it, in proportion to stake and time. Anyone opens a farm by depositing the whole budget; after that
nobody has any power over it: there is no owner, no parameter can change, nothing can be paused, there is no fee.

A farm has two token accounts, the stake vault and the reward vault, both owned by the farm's authority, the
address `["farm", farm key, bump]` derives with this program's id: only this program can sign for it.

## Tokens

Each of a farm's two tokens is a token of SPL Token or of Token-2022; the two need not be of the same program.
A Token-2022 mint is accepted only if every extension it carries is one of six that say what a token is called
and what it is grouped with and have no part in a transfer: metadata pointer (18), token metadata (19), group
pointer (20), token group (21), group member pointer (22), token group member (23). Every other extension, known
or not, is refused: transfer fee, transfer hook, permanent delegate, non-transferable, confidential transfers,
default account state, pausable, interest-bearing and scaled amounts, mint close authority, permissioned burn.

The check is made in every instruction, on the mint account of the transfer that instruction makes (`checkToken`),
and nothing is remembered of it: there is no instruction that moves a token of a mint it has not just looked at.
The six allowed extensions are also all that Token-2022 lets anyone add to a mint after it is made, and a mint
without a close authority can never be closed and made again: so a mint that was accepted once is accepted for
ever, and an Exit cannot come to be refused for its mint.

A vault is a token account of either program with no extension, or with the one extension an associated token
account has (immutable owner): 165 or 170 bytes. Nobody but its token owner can add an extension to a token
account, and the vaults' token owner is the authority, which signs nothing but this program's transfers. A user's
token account may carry any extension; if one makes the token program refuse a transfer (required memos, a
CPI guard), that user's instruction fails and nothing else does.

## Accounts

Farm (owned by this program, 152 bytes, created by whoever opens it):

    [0..8]    magic "LFARM001"      [8]        bump of the authority
    [16..48]  stake vault           [48..80]   reward vault
    [80..88]  rate (reward units per slot)     [88..96] start slot     [96..104] end slot
    [104..112] not used (Open writes 0)
    [112..120] last (the slot the schedule is accounted up to, start ≤ last ≤ end)
    [120..136] acc, the reward per staked unit so far, as two words: [120..128] its fraction, in units of
               1/(2^64 - 1) of a reward unit, and [128..136] its whole reward units
    [136..144] total (staked units)            [144..152] paid (reward units paid out so far)

Position (owned by this program, 104 bytes, created by the staker):

    [0..8]    magic "LFPOS001"      [8..40]    farm            [40..72]   owner
    [72..80]  amount (staked units)            [80..96] mark (acc when the position was last settled: fraction,
              then whole, as in the farm)      [96..104] rewards (settled, not yet paid)

## Instructions (tag = first byte of the data; eight accounts each, none repeated)

    0 Open   [0, bump u8, rate u64, start u64, end u64]                       (26 bytes)
             farm (S, W), funder (S), funder's reward token account (W), reward vault (W), reward mint,
             authority, the reward token's program, stake vault
    1 Stake  [1, amount u64]                                                  (9 bytes)
             farm (W), position (W; S when new), user (S), user's stake token account (W), stake vault (W),
             stake mint, authority (unused), the stake token's program
    2 Claim  [2]
             farm (W), position (W), user (S), user's reward token account (W), reward vault (W), reward mint,
             authority, the reward token's program
    3 Exit   [3]
             farm (W), position (W), user (S), user's stake token account (W), stake vault (W), stake mint,
             authority, the stake token's program

Open fixes everything: the two vaults, the rate and the two slots. The budget is `rate * (end - start)`, not zero,
and is moved from the funder into the reward vault by the same instruction.

The reward per staked unit, `acc`, is kept to 1/(2^64 - 1) of a reward unit, whatever the budget, the stake and
the length of the schedule: with `S = 2^64 - 1`, bringing the schedule up to a slot adds `⌊r * S / total⌋ / S` to
it, where `r` is what the schedule released since it was last brought up, and a position's rewards rise by
`⌊amount * (acc - mark) / S⌋`. So every slot's release reaches every position at once, in proportion to its stake,
each update rounding down by less than one reward unit per position. `acc` is at most the budget (it fits its two
words for ever) and no settlement of a real position can overflow. Stake settles the position's rewards, takes `amount`
from the user and adds it to the position. Claim settles and pays the position's rewards. Exit returns the whole
stake and reads nothing of the reward state but the staked total: rewards not settled before are forfeited (a
Claim before the Exit, in the same transaction, pays them). There is no instruction to withdraw part of a stake:
Exit and Stake again.

Rewards released while nobody is staked belong to nobody and stay in the reward vault for ever, as does anything
sent to a vault from outside and what rounding leaves: every rounding is in the vault's favour.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

namespace LeanFarms

/-! ## Constants -/

abbrev farmMagic : UInt64 := 0x3130304d5241464c  -- "LFARM001"
abbrev posMagic  : UInt64 := 0x313030534f50464c  -- "LFPOS001"
abbrev tagAuth   : UInt32 := 0x6d726166          -- "farm"

abbrev farmSize : UInt64 := 152
abbrev posSize  : UInt64 := 104

/-- The accumulator's fixed point: its fraction counts units of `1 / accScale`. -/
abbrev accScale : UInt64 := 0xFFFFFFFFFFFFFFFF

abbrev fBump        : UInt64 := 8
abbrev fStakeVault  : UInt64 := 16
abbrev fRewardVault : UInt64 := 48
abbrev fRate        : UInt64 := 80
abbrev fStart       : UInt64 := 88
abbrev fEnd         : UInt64 := 96
abbrev fSpare       : UInt64 := 104
abbrev fLast        : UInt64 := 112
abbrev fAcc         : UInt64 := 120
abbrev fAccW        : UInt64 := 128
abbrev fTotal       : UInt64 := 136
abbrev fPaid        : UInt64 := 144

abbrev pFarm    : UInt64 := 8
abbrev pOwner   : UInt64 := 40
abbrev pAmount  : UInt64 := 72
abbrev pMark    : UInt64 := 80
abbrev pMarkW   : UInt64 := 88
abbrev pRewards : UInt64 := 96

-- The program's own errors
namespace E
abbrev wrongVault  : UInt64 := 1   -- the vault passed is not the farm's
abbrev wrongFarm   : UInt64 := 2   -- the position is another farm's
abbrev wrongOwner  : UInt64 := 3   -- the position is another user's
abbrev badSchedule : UInt64 := 4   -- Open: start before now, end not after start, or a budget of 0
abbrev badVault    : UInt64 := 5   -- Open: a vault is not a plain token account of the authority
abbrev authSigned  : UInt64 := 6   -- Open: the authority signed the transaction
abbrev badMint     : UInt64 := 7   -- a Token-2022 mint with an extension that is not metadata or a group
abbrev notOwner    : UInt64 := 8   -- Stake, Open: the token account to take from is not the signer's own
end E

/-! ## Checks -/

/-- A writable, opened farm of this program. -/
@[noinline] def checkFarm (farm : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable farm
  requireOwner farm progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen farm) == farmSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 farm 0) == farmMagic) Err.uninitializedAccount

/-- A writable account of this program of a position's size. -/
@[inline] def checkPosAccount (pos : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable pos
  requireOwner pos progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pos) == posSize) Err.invalidAccountData

/-- A position of this farm that belongs to the user, who signed. -/
@[noinline] def checkPos (pos farm user : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkPosAccount pos progId
  SolanaM.require ((← AccountView.readDataU64 pos 0) == posMagic) Err.uninitializedAccount
  requireKey farm (pos.dataPtr + pFarm) E.wrongFarm
  requireKey user (pos.dataPtr + pOwner) E.wrongOwner
  requireSigner user

/-- Which token program the 32 bytes at `p` name: 1 for SPL Token, 2 for Token-2022, 0 for neither. -/
@[noinline] def tokenKind (p : Ptr) : SolanaM UInt64 := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  if w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 && w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3 then return 1
  else if w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 && w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3 then return 2
  else return 0

/-- The extension entries of a Token-2022 mint, read as Token-2022 reads them (type u16, length u16, value), from
data offset `off` to the end or to the first unused entry (type 0): every type is one of 18 to 23. At most `fuel`
entries (a mint has each extension once, so six). -/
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

/-- The token program of a transfer and the mint it moves: SPL Token or Token-2022, and a mint whose extensions
(its data from byte 166 on) are all of the six allowed. An SPL Token mint is 82 bytes and lists none, so the
list is read whichever the program is. Every instruction calls this on the accounts of the transfer it makes. -/
@[noinline] def checkToken (tokProg mint : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKind tokProg.keyPtr) != 0) Err.incorrectProgramId
  mintExts mint.dataPtr (← AccountView.dataLen mint) 166 8

/-- A vault at Open: a token account of SPL Token or of Token-2022, with no extension (165 bytes) or with the
immutable-owner extension alone (170 bytes: the account type 2, then the entry of type 7 and length 0),
initialized and not frozen, owned by the authority, with no delegate and no close authority, and not a native
(wrapped SOL) account. Nobody but the authority can then ever take from it, close it, give it away or add an
extension to it. -/
@[noinline] def checkVault (vault auth : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKind vault.ownerPtr) != 0) E.badVault
  if (← AccountView.dataLen vault) != 165 then
    SolanaM.require ((← AccountView.dataLen vault) == 170) E.badVault
    SolanaM.require ((← AccountView.readDataU8 vault 165) == 2) E.badVault
    SolanaM.require ((← AccountView.readDataU32 vault 166) == 7) E.badVault
  requireKey auth (vault.dataPtr + 32) E.badVault
  SolanaM.require ((← AccountView.readDataU32 vault 72) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1) E.badVault
  SolanaM.require ((← AccountView.readDataU32 vault 109) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU32 vault 129) == 0) E.badVault

/-- The account tokens are paid to or taken from is at least as long as a token account, 165 bytes: so it is
none of this program's own records, whatever the token program would do with one. -/
@[inline] def checkTokenAccount (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen acc) >= 165) Err.invalidAccountData

/-! ## The reward schedule -/

/-- The Clock sysvar's slot. -/
@[inline] def clockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let _ ← getClock buf
  loadU64 buf 0

/-- The schedule of the farm whose record is at `d`, brought up to slot `now`: the new `last` and `acc` (its
fraction and its whole units).

Up to `t = min now end`. With nobody staked the time passes and its reward is released to nobody. Otherwise the
schedule released `r = rate * (t - last)` and `acc` rises by `⌊r * S / total⌋ / S`: its whole part by
`⌊r / total⌋`, its fraction by `⌊(r mod total) * S / total⌋`, with a carry into the whole part. That hands out
`⌊r * S / total⌋ * total / S ≤ r` to the stakers together. -/
@[noinline] def accrue (d : Ptr) (now : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let rate ← loadU64 d fRate
  let endSlot ← loadU64 d fEnd
  let last ← loadU64 d fLast
  let accF ← loadU64 d fAcc
  let accW ← loadU64 d fAccW
  let total ← loadU64 d fTotal
  let t := if now < endSlot then now else endSlot
  if t <= last then
    return (last, accF, accW)
  else if total == 0 then
    return (t, accF, accW)
  else
    let r ← checkedMul64 rate (t - last)
    let f ← mulDiv64 (r % total) accScale total
    let w ← checkedAdd64 accW (r / total)
    if f >= accScale - accF then
      let w' ← checkedAdd64 w 1
      return (t, f - (accScale - accF), w')
    else
      return (t, accF + f, w)

/-- The settled rewards of the position whose record is at `p` when `acc` has risen from its mark:
`rewards + ⌊amount * (acc - mark) / S⌋`, the difference taken in whole units and fraction. -/
@[noinline] def settle (p : Ptr) (accF accW : UInt64) : SolanaM UInt64 := do
  let amount ← loadU64 p pAmount
  let markF ← loadU64 p pMark
  let markW ← loadU64 p pMarkW
  let rewards ← loadU64 p pRewards
  let d ← checkedSub64 accW markW
  let d' ← checkedSub64 d (if accF >= markF then 0 else 1)
  let whole ← checkedMul64 amount d'
  let frac ← mulDiv64 amount (if accF >= markF then accF - markF else accScale - (markF - accF)) accScale
  checkedAdd64 rewards (← checkedAdd64 whole frac)

/-! ## Instructions -/

/-- Open a farm and fund it. -/
@[noinline] def openFarm (farm funder funderTok rewardVault rewardMint auth tokProg stakeVault : AccountView)
    (progId ixPtr : Ptr) : SolanaM Unit := do
  requireSigner farm
  requireWritable farm
  requireOwner farm progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen farm) == farmSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 farm 0) == 0) Err.accountAlreadyInitialized
  requireSigner funder
  checkTokenAccount funderTok
  requireKey funder (funderTok.dataPtr + 32) E.notOwner
  -- only this program may ever sign for the authority: it did not sign the transaction, and the signed
  -- transfer of nothing below succeeds only if the seeds derive it
  SolanaM.require (!(← AccountView.isSigner auth)) E.authSigned
  checkToken tokProg rewardMint
  checkVault stakeVault auth
  checkVault rewardVault auth
  requireDistinct stakeVault rewardVault E.badVault
  let bump ← loadU8 ixPtr 1
  let rate ← loadU64 ixPtr 2
  let start ← loadU64 ixPtr 10
  let endSlot ← loadU64 ixPtr 18
  let dec ← AccountView.readDataU8 rewardMint 44
  let now ← clockSlot
  SolanaM.require (now <= start && start < endSlot) E.badSchedule
  let budget ← checkedMul64 rate (endSlot - start)
  SolanaM.require (budget != 0) E.badSchedule
  let d := farm.dataPtr
  storeU64 d 0 farmMagic
  storeU64 d fBump bump.toUInt64
  copyKey (d + fStakeVault) stakeVault.keyPtr
  copyKey (d + fRewardVault) rewardVault.keyPtr
  storeU64 d fRate rate
  storeU64 d fStart start
  storeU64 d fEnd endSlot
  storeU64 d fSpare 0
  storeU64 d fLast start
  storeU64 d fAcc 0
  storeU64 d fAccW 0
  storeU64 d fTotal 0
  storeU64 d fPaid 0
  tokenTransferChecked tokProg funderTok rewardMint rewardVault funder budget dec
  tokenTransferCheckedSigned tokProg rewardVault rewardMint funderTok auth 0 dec tagAuth farm.keyPtr bump

/-- The position of a Stake: a new one (magic 0) must sign; an existing one must be this farm's and the user's.
Answers 1 for a new one, 0 otherwise. -/
@[noinline] def stakePos (pos farm user : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  checkPosAccount pos progId
  if (← AccountView.readDataU64 pos 0) == 0 then
    requireSigner pos
    requireSigner user
    return 1
  else
    checkPos pos farm user progId
    return 0

/-- The amount of the position at `p` before a Stake: nothing if it is new. -/
@[inline] def priorAmount (isNew : UInt64) (p : Ptr) : SolanaM UInt64 :=
  if isNew != 0 then pure 0 else loadU64 p pAmount

/-- Its settled rewards: nothing if it is new. -/
@[inline] def priorRewards (isNew : UInt64) (p : Ptr) (accF accW : UInt64) : SolanaM UInt64 :=
  if isNew != 0 then pure 0 else settle p accF accW

@[noinline] def stake (farm pos user userTok vault mint tokProg : AccountView) (progId : Ptr) (amount : UInt64) :
    SolanaM Unit := do
  checkFarm farm progId
  let d := farm.dataPtr
  requireKey vault (d + fStakeVault) E.wrongVault
  checkTokenAccount userTok
  requireKey user (userTok.dataPtr + 32) E.notOwner
  checkToken tokProg mint
  let isNew ← stakePos pos farm user progId
  let total ← loadU64 d fTotal
  let dec ← AccountView.readDataU8 mint 44
  let now ← clockSlot
  let (last', accF', accW') ← accrue d now
  let a ← priorAmount isNew pos.dataPtr
  let rewards' ← priorRewards isNew pos.dataPtr accF' accW'
  let a' ← checkedAdd64 a amount
  let total' ← checkedAdd64 total amount
  storeU64 d fLast last'
  storeU64 d fAcc accF'
  storeU64 d fAccW accW'
  storeU64 d fTotal total'
  let p := pos.dataPtr
  storeU64 p 0 posMagic
  copyKey (p + pFarm) farm.keyPtr
  copyKey (p + pOwner) user.keyPtr
  storeU64 p pAmount a'
  storeU64 p pMark accF'
  storeU64 p pMarkW accW'
  storeU64 p pRewards rewards'
  tokenTransferChecked tokProg userTok mint vault user amount dec

@[noinline] def claim (farm pos user userTok vault mint auth tokProg : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  checkFarm farm progId
  let d := farm.dataPtr
  requireKey vault (d + fRewardVault) E.wrongVault
  checkTokenAccount userTok
  checkToken tokProg mint
  checkPos pos farm user progId
  let p := pos.dataPtr
  let bump ← loadU8 d fBump
  let paid ← loadU64 d fPaid
  let dec ← AccountView.readDataU8 mint 44
  let now ← clockSlot
  let (last', accF', accW') ← accrue d now
  let due ← settle p accF' accW'
  let paid' ← checkedAdd64 paid due
  storeU64 d fLast last'
  storeU64 d fAcc accF'
  storeU64 d fAccW accW'
  storeU64 d fPaid paid'
  storeU64 p pMark accF'
  storeU64 p pMarkW accW'
  storeU64 p pRewards 0
  tokenTransferCheckedSigned tokProg vault mint userTok auth due dec tagAuth farm.keyPtr bump

/-- Return the whole stake. Reads nothing of the reward state but the staked total, and computes nothing but
`total - amount`. -/
@[noinline] def exit (farm pos user userTok vault mint auth tokProg : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  checkFarm farm progId
  let d := farm.dataPtr
  requireKey vault (d + fStakeVault) E.wrongVault
  checkTokenAccount userTok
  checkToken tokProg mint
  checkPos pos farm user progId
  let p := pos.dataPtr
  let a ← loadU64 p pAmount
  let bump ← loadU8 d fBump
  let total ← loadU64 d fTotal
  let dec ← AccountView.readDataU8 mint 44
  let total' ← checkedSub64 total a
  storeU64 d fTotal total'
  storeU64 p pAmount 0
  tokenTransferCheckedSigned tokProg vault mint userTok auth a dec tagAuth farm.keyPtr bump

/-! ## Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) ← Input.parseStrict8 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (ix.len == 26) Err.invalidInstructionData
    openFarm a0 a1 a2 a3 a4 a5 a6 a7 progId ix.ptr
  else if op == 1 then
    SolanaM.require (ix.len == 9) Err.invalidInstructionData
    stake a0 a1 a2 a3 a4 a5 a7 progId (← loadU64 ix.ptr 1)
  else if op == 2 then
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    claim a0 a1 a2 a3 a4 a5 a6 a7 progId
  else if op == 3 then
    SolanaM.require (ix.len == 1) Err.invalidInstructionData
    exit a0 a1 a2 a3 a4 a5 a6 a7 progId
  else
    SolanaM.fail Err.invalidInstructionData

end LeanFarms
