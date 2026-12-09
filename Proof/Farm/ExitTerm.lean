import Proof.Farm.Facts
import Proof.Farm.Term

/-!
# An Exit always reaches an exit

`exit_exits`: on every input laid out as the runtime lays it out whose instruction data begins with 3 (Exit), the
build's run from its entry reaches an `exit` instruction with an empty call stack: it does not fault (no undecodable
instruction, no call deeper than 64 frames, no failing system call) and does not run for ever. Proven by stepping
the build forward through every path an Exit can take, whatever the called token program answers.
-/

namespace Spec.Farm
open LeanSVM Spec.Built

/-- The first byte of the instruction data (where the account walk ends, 8 bytes past the data's length). -/
def ixTag (env : SvmState) : UInt8 :=
  env.readU8 (skipV env 0x400000008 (env.readU64 0x400000000).toNat + 8)

set_option hygiene false in
/-- At the dispatch, a handler the tag rules out. -/
macro "wrong_tag" : tactic => `(tactic| (
  have hw := tag_at (by assumption) hs (by assumption)
  rw [ixTag, hw] at hT
  simp only [hT] at hc
  exact absurd hc (by decide)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem exit_exits (env : SvmState) (hP : InputLaidOut env) (hT : ixTag env = 3) :
    Exits is (start lean_farms env) := by
  simp only [start, lean_farms_entry, start_R]
  farm_fwd [walk_35, ncall_8, ncall_11, ncall_14, ncall_17, ncall_20, ncall_23, ncall_26, ncall_29, inv_438,
      key_243, key_276, key_292, key_301, key_467]
    hooks [42 => farm_regions, 169 => wrong_tag, 148 => wrong_tag, 127 => wrong_tag] until []

end Spec.Farm
