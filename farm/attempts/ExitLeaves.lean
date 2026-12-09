import Proof.Farm.Facts
import Proof.Farm.Tactic
import LeanFarms.Program

namespace Spec.Farm
open LeanSVM Spec.Built

macro "fs " "[" us:num,* "]" : tactic => `(tactic| farm_sym [walk_35, ncall_8, ncall_11, ncall_14, ncall_17, ncall_20, ncall_23, ncall_26, ncall_29, inv_438, key_243, key_276, key_292, key_301, key_467, key_760, key_1096, key_1110, key_1754, key_1767, key_1818, key_1864]
    [429 => 433, 551 => 540, 552 => 540, 609 => 613, 640 => 644, 804 => 806, 817 => 823, 1156 => 1158, 1169 => 1175, 1475 => 1479, 1490 => 1496, 1899 => 1905, 1944 => 1950] calls [slow_563 div_540] until [$us,*])
set_option hygiene false in
macro "fail_leaves" : tactic => `(tactic| all_goals (first | (exact absurd (hc.trans hz) (by decide)) | skip))

set_option debug.skipKernelTC true in
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- NOT a theorem: the exits of an Exit one at a time, the other handlers and whatever is left closed by `sorry`.
Run with FARM_LOG set to see which exits close (PROVING.md). -/
theorem exit_leaves : RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler) lean_farms LeanFarms.entrypoint := by
  apply refinesOn_of_halts; intro env env' r0 hl hP h; obtain ⟨hP, hH⟩ := hP
  have hsp := hl.2; clear hl
  simp only [start, lean_farms_entry, start_R] at h
  timed "to 42" => fs [42]
  at_pc 42 => farm_regions
  timed "to dispatch" => fs [169, 148, 127, 106]
  timed "gaps" => at_pc 106 => farm_gaps
  at_pc 169 => sorry
  at_pc 148 => sorry
  at_pc 127 => sorry
  timed "exit" => fs []
  each_goal "leaf" only [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] => (subst hc; subst h; src_leaf LeanFarms)
  all_goals sorry

end Spec.Farm
