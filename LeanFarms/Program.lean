import Kit

/-!
# Lean Farms: the farm program

A farm pays a fixed budget of a reward token, at a fixed rate per slot between two slots, to whoever stakes a
stake token in it, in proportion to stake and time. Anyone opens a farm by depositing the whole budget; after that
nobody has any power over it: there is no owner, no parameter can change, nothing can be paused, there is no fee.

A farm has two SPL Token accounts, the stake vault and the reward vault, both owned by the farm's authority, the
address `["farm", farm key, bump]` derives with this program's id: only this program can sign for it.

## Accounts

Farm (owned by this program, 152 bytes, created by whoever opens it):

    [0..8]    magic "LFARM001"      [8]        bump of the authority
    [16..48]  stake vault           [48..80]   reward vault
    [80..88]  rate (reward units per slot)     [88..96] start slot     [96..104] end slot
    [104..112] scale (the accumulator's fixed point: ⌊(2^64 - 1) / budget⌋)
    [112..120] last (the slot the schedule is accounted up to, start ≤ last ≤ end)
    [120..128] acc (reward per staked unit so far, times scale, rounded down)
    [128..136] carry (reward released by the schedule but not yet in acc)
    [136..144] total (staked units)            [144..152] paid (reward units paid out so far)

Position (owned by this program, 96 bytes, created by the staker):

    [0..8]    magic "LFPOS001"      [8..40]    farm            [40..72]   owner
    [72..80]  amount (staked units)            [80..88] mark (acc when the position was last settled)
    [88..96]  rewards (settled, not yet paid)

## Instructions (tag = first byte of the data; eight accounts each, none repeated)

    0 Open   [0, bump u8, rate u64, start u64, end u64]                       (26 bytes)
             farm (S, W), funder (S), funder's reward token account (W), reward vault (W), reward mint,
             authority, token program, stake vault
    1 Stake  [1, amount u64]                                                  (9 bytes)
             farm (W), position (W; S when new), user (S), user's stake token account (W), stake vault (W),
             stake mint, authority (unused), token program
    2 Claim  [2]
             farm (W), position (W), user (S), user's reward token account (W), reward vault (W), reward mint,
             authority, token program
    3 Exit   [3]
             farm (W), position (W), user (S), user's stake token account (W), stake vault (W), stake mint,
             authority, token program

Open fixes everything: the two vaults, the rate and the two slots. The budget is `rate * (end - start)`, not zero,
and is moved from the funder into the reward vault by the same instruction. The scale is the largest with
`budget * scale < 2^64`: with that, no reward computation of a farm can overflow, and rewards are handed out in
steps of `total / scale` units, a fraction `total / 2^64` of the budget. Stake settles the position's rewards, takes `amount`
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
abbrev posSize  : UInt64 := 96

abbrev fBump        : UInt64 := 8
abbrev fStakeVault  : UInt64 := 16
abbrev fRewardVault : UInt64 := 48
abbrev fRate        : UInt64 := 80
abbrev fStart       : UInt64 := 88
abbrev fEnd         : UInt64 := 96
abbrev fScale       : UInt64 := 104
abbrev fLast        : UInt64 := 112
abbrev fAcc         : UInt64 := 120
abbrev fCarry       : UInt64 := 128
abbrev fTotal       : UInt64 := 136
abbrev fPaid        : UInt64 := 144

abbrev pFarm    : UInt64 := 8
abbrev pOwner   : UInt64 := 40
abbrev pAmount  : UInt64 := 72
abbrev pMark    : UInt64 := 80
abbrev pRewards : UInt64 := 88

-- The program's own errors
namespace E
abbrev wrongVault  : UInt64 := 1   -- the vault passed is not the farm's
abbrev wrongFarm   : UInt64 := 2   -- the position is another farm's
abbrev wrongOwner  : UInt64 := 3   -- the position is another user's
abbrev badSchedule : UInt64 := 4   -- Open: start before now, end not after start, or a budget of 0
abbrev badVault    : UInt64 := 5   -- Open: a vault is not a plain SPL Token account of the authority
abbrev authSigned  : UInt64 := 6   -- Open: the authority signed the transaction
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

/-- A vault at Open: an SPL Token account (165 bytes, owned by the token program whose key is at `tokKey`),
initialized and not frozen, owned by the authority, with no delegate and no close authority, and not a native
(wrapped SOL) account. Nobody but the authority can then ever take from it, close it or give it away. -/
@[noinline] def checkVault (vault auth : AccountView) (tokKey : Ptr) : SolanaM Unit := do
  requireOwner vault tokKey E.badVault
  SolanaM.require ((← AccountView.dataLen vault) == 165) E.badVault
  requireKey auth (vault.dataPtr + 32) E.badVault
  SolanaM.require ((← AccountView.readDataU32 vault 72) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1) E.badVault
  SolanaM.require ((← AccountView.readDataU32 vault 109) == 0) E.badVault
  SolanaM.require ((← AccountView.readDataU32 vault 129) == 0) E.badVault

/-- The account tokens are paid to or taken from has a token account's size, 165 bytes: so it is none of this
program's own records, whatever the token program would do with one. -/
@[inline] def checkTokenAccount (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen acc) == 165) Err.invalidAccountData

/-! ## The reward schedule -/

/-- The Clock sysvar's slot. -/
@[inline] def clockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let _ ← getClock buf
  loadU64 buf 0

/-- The schedule brought up to slot `now`: the new `last`, `acc` and `carry`.

Up to `t = min now end`. With nobody staked the time passes and its reward is released to nobody. Otherwise the
reward to share is `r = carry + rate * (t - last)`; `acc` rises by `inc = ⌊r * scale / total⌋`, which hands out
`inc * total / scale ≤ used = ⌈inc * total / scale⌉ ≤ r` to the stakers together, and `r - used` is carried to the
next time. -/
@[noinline] def accrue (rate endSlot scale last acc carry total now : UInt64) :
    SolanaM (UInt64 × UInt64 × UInt64) := do
  let t := if now < endSlot then now else endSlot
  if t <= last then
    return (last, acc, carry)
  else if total == 0 then
    return (t, acc, carry)
  else
    let fresh ← checkedMul64 rate (t - last)
    let r ← checkedAdd64 carry fresh
    let inc ← mulDiv64 r scale total
    let used ← mulDiv64Ceil inc total scale
    let acc' ← checkedAdd64 acc inc
    let carry' ← checkedSub64 r used
    return (t, acc', carry')

/-- A position's settled rewards when `acc` has risen from its `mark`: `rewards + ⌊amount * (acc - mark) / scale⌋`. -/
@[noinline] def settle (amount mark rewards acc scale : UInt64) : SolanaM UInt64 := do
  let d ← checkedSub64 acc mark
  let earned ← mulDiv64 amount d scale
  checkedAdd64 rewards earned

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
  -- only this program may ever sign for the authority: it did not sign the transaction, and the signed
  -- transfer of nothing below succeeds only if the seeds derive it
  SolanaM.require (!(← AccountView.isSigner auth)) E.authSigned
  checkTokenProg tokProg
  checkVault stakeVault auth tokProg.keyPtr
  checkVault rewardVault auth tokProg.keyPtr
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
  let scale := 0xFFFFFFFFFFFFFFFF / budget
  let d := farm.dataPtr
  storeU64 d 0 farmMagic
  storeU64 d fBump bump.toUInt64
  copyKey (d + fStakeVault) stakeVault.keyPtr
  copyKey (d + fRewardVault) rewardVault.keyPtr
  storeU64 d fRate rate
  storeU64 d fStart start
  storeU64 d fEnd endSlot
  storeU64 d fScale scale
  storeU64 d fLast start
  storeU64 d fAcc 0
  storeU64 d fCarry 0
  storeU64 d fTotal 0
  storeU64 d fPaid 0
  transferTokens tokProg funderTok rewardMint rewardVault funder budget dec
  transferTokensSigned tokProg rewardVault rewardMint funderTok auth 0 dec tagAuth farm.keyPtr bump

/-- The position's amount, mark and rewards for a Stake: a new position (magic 0) must sign and starts from
nothing; an existing one must be this farm's and the user's. -/
@[noinline] def stakePos (pos farm user : AccountView) (progId : Ptr) : SolanaM (UInt64 × UInt64 × UInt64) := do
  checkPosAccount pos progId
  if (← AccountView.readDataU64 pos 0) == 0 then
    requireSigner pos
    requireSigner user
    return (0, 0, 0)
  else
    checkPos pos farm user progId
    return (← AccountView.readDataU64 pos pAmount, ← AccountView.readDataU64 pos pMark,
      ← AccountView.readDataU64 pos pRewards)

@[noinline] def stake (farm pos user userTok vault mint tokProg : AccountView) (progId : Ptr) (amount : UInt64) :
    SolanaM Unit := do
  checkFarm farm progId
  let d := farm.dataPtr
  requireKey vault (d + fStakeVault) E.wrongVault
  checkTokenAccount userTok
  let (a, mark, rewards) ← stakePos pos farm user progId
  let rate ← loadU64 d fRate
  let endSlot ← loadU64 d fEnd
  let scale ← loadU64 d fScale
  let last ← loadU64 d fLast
  let acc ← loadU64 d fAcc
  let carry ← loadU64 d fCarry
  let total ← loadU64 d fTotal
  let dec ← AccountView.readDataU8 mint 44
  let now ← clockSlot
  let (last', acc', carry') ← accrue rate endSlot scale last acc carry total now
  let rewards' ← settle a mark rewards acc' scale
  let a' ← checkedAdd64 a amount
  let total' ← checkedAdd64 total amount
  storeU64 d fLast last'
  storeU64 d fAcc acc'
  storeU64 d fCarry carry'
  storeU64 d fTotal total'
  let p := pos.dataPtr
  storeU64 p 0 posMagic
  copyKey (p + pFarm) farm.keyPtr
  copyKey (p + pOwner) user.keyPtr
  storeU64 p pAmount a'
  storeU64 p pMark acc'
  storeU64 p pRewards rewards'
  transferTokens tokProg userTok mint vault user amount dec

@[noinline] def claim (farm pos user userTok vault mint auth tokProg : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  checkFarm farm progId
  let d := farm.dataPtr
  requireKey vault (d + fRewardVault) E.wrongVault
  checkTokenAccount userTok
  checkPos pos farm user progId
  let p := pos.dataPtr
  let a ← loadU64 p pAmount
  let mark ← loadU64 p pMark
  let rewards ← loadU64 p pRewards
  let bump ← loadU8 d fBump
  let rate ← loadU64 d fRate
  let endSlot ← loadU64 d fEnd
  let scale ← loadU64 d fScale
  let last ← loadU64 d fLast
  let acc ← loadU64 d fAcc
  let carry ← loadU64 d fCarry
  let total ← loadU64 d fTotal
  let paid ← loadU64 d fPaid
  let dec ← AccountView.readDataU8 mint 44
  let now ← clockSlot
  let (last', acc', carry') ← accrue rate endSlot scale last acc carry total now
  let due ← settle a mark rewards acc' scale
  let paid' ← checkedAdd64 paid due
  storeU64 d fLast last'
  storeU64 d fAcc acc'
  storeU64 d fCarry carry'
  storeU64 d fPaid paid'
  storeU64 p pMark acc'
  storeU64 p pRewards 0
  transferTokensSigned tokProg vault mint userTok auth due dec tagAuth farm.keyPtr bump

/-- Return the whole stake. Reads nothing of the reward state but the staked total, and computes nothing but
`total - amount`. -/
@[noinline] def exit (farm pos user userTok vault mint auth tokProg : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  checkFarm farm progId
  let d := farm.dataPtr
  requireKey vault (d + fStakeVault) E.wrongVault
  checkTokenAccount userTok
  checkPos pos farm user progId
  let p := pos.dataPtr
  let a ← loadU64 p pAmount
  let bump ← loadU8 d fBump
  let total ← loadU64 d fTotal
  let dec ← AccountView.readDataU8 mint 44
  let total' ← checkedSub64 total a
  storeU64 d fTotal total'
  storeU64 p pAmount 0
  transferTokensSigned tokProg vault mint userTok auth a dec tagAuth farm.keyPtr bump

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
