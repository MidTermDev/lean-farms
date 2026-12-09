import Spec.Auto

/-! Small tactics for driving the kit's stepping (`auto_sym`) over a large build one part at a time. -/

namespace Spec.Farm
open Lean Meta Elab Tactic Spec

/-- The `pc` of `h : Halts is ⟨_, pc, _, _⟩ o` in the goal `g`, when it is a numeral. -/
def pcOf (g : MVarId) : MetaM (Option Nat) := g.withContext do
  let some d := (← getLCtx).findFromUserName? `h | return none
  let ty ← instantiateMVars d.type
  unless ty.isAppOfArity ``Halts 3 do return none
  let m := ty.getArg! 1
  unless m.isAppOfArity ``Mach.mk 4 do return none
  return (m.getArg! 1).nat?

/-- `at_pc n => tac`: run `tac` on each goal whose run stands at instruction `n`; the others are left as they are. -/
syntax "at_pc " num " => " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| at_pc $n => $t) => do
    let mut out := #[]
    for g in ← getUnsolvedGoals do
      if (← pcOf g) == some n.getNat then
        setGoals [g]; evalTactic t; out := out ++ (← getUnsolvedGoals)
      else out := out.push g
    setGoals out.toList

/-- `timed "label" => tac`: `tac`, with the time it took and the goals left traced. -/
syntax "timed " str " => " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| timed $s => $t) => do
    let t0 ← IO.monoMsNow
    evalTactic t
    let t1 ← IO.monoMsNow
    let gs ← getUnsolvedGoals
    let pcs ← gs.mapM fun g => do return (← pcOf g).map toString |>.getD "-"
    logInfo m!"{s.getString}: {t1 - t0} ms, {gs.length} goals at {pcs}"

end Spec.Farm

namespace Spec.Farm
open Lean Meta Elab Tactic Spec LeanSVM

set_option hygiene false in
/-- After a step: every read in `h` past a store the numbers keep apart (a spilled register's stack slot read back,
an account's field read past stack stores) becomes a read of the memory before the store, so that a long run's
registers stay small terms about the input (the kit's stepping leaves them until the exit, where a run of several
hundred instructions has grown terms of gigabytes). -/
def normH : TacticM Unit :=
  runT `(tactic| try simp (disch := cpi_far) only [r8_w8_far, r8_w16_far, r8_w32_far, r8_w64_far, r16_w8_far,
    r16_w16_far, r16_w32_far, r16_w64_far, r32_w8_far, r32_w16_far, r32_w32_far, r32_w64_far, r64_w8_far, r64_w16_far,
    r64_w32_far, r64_w64_far, Kit.readU64_writeU64_same, UInt64.add_assoc, UInt64.reduceAdd] at h)

set_option hygiene false in
/-- The kit's `symGoals` (Spec/Auto.lean), with `normH` after each instruction, and stopping at any of `stops`. -/
partial def fsym (loops : Array (Nat × Term × Name)) (slows : Array (Nat × Term × Term)) (joins : Array (Nat × Nat))
    (stops : Array Nat) : TacticM Unit := do
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    symOne
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList
where
  symOne : TacticM Unit := do
    match ← haltsPc with
    | none => return
    | some none => splitTac; fsym loops slows joins stops
    | some (some pc) =>
      if stops.contains pc then return
      if let some (_, sl, dl) := slows.find? (·.1 == pc) then
        runT `(tactic| have h' := slow_call $sl $dl (by simp) h)
        runT `(tactic| clear h)
        withMainContext do
          let some d := (← getLCtx).findFromUserName? `h' | throwError "slow_call"
          let x := (← instantiateMVars d.type).getAppArgs.back!
          let (_, _, g) ← (← getMainGoal).generalizeHyp #[{ expr := x, xName? := `res, hName? := `hm }] #[d.fvarId]
          replaceMainGoal [g]
        runT `(tactic| cases res <;> simp only [Returns.of] at h' <;> obtain ⟨_, _, _, _, _, _, h⟩ := returns_R h')
        runT `(tactic| all_goals try obtain rfl := slow_err hm)
        runT `(tactic| all_goals try simp only at h)
        fsym loops slows joins stops
      else if let some (_, l, ``NextCallAt) := loops.find? (·.1 == pc) then
        runT `(tactic| have h' := next_call $l (by decide) _ _ _ (by simp) h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, h⟩ := h')
        runT `(tactic| simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10, set_R_0, set_R_1, set_R_2,
          set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8, set_R_9, set_R_10, nextAcc, Nat.reduceAdd] at h)
        normH
        genIte
        symOne
      else if let some (_, l, ``SkipCallFact) := loops.find? (·.1 == pc) then
        runT `(tactic| have h' := skip_call ($l).1 ($l).2 (by decide) _ _ _ (by simp) h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, _, _, hs, h⟩ := h')
        runT `(tactic| try simp only [R_0, R_1, R_2, R_3, R_4, R_5, R_6, R_7, R_8, R_9, R_10] at hs)
        runT `(tactic| try simp only [set_R_0, set_R_1, set_R_2, set_R_3, set_R_4, set_R_5, set_R_6, set_R_7, set_R_8,
          set_R_9, set_R_10] at h)
        symOne
      else if let some (_, l, ``InvokeAt) := loops.find? (·.1 == pc) then
        runT `(tactic| have h' := invoke_step $l h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, hI, h⟩ := h')
        runT `(tactic| simp only [set_R_0, Nat.reduceAdd] at h)
        runT `(tactic| simp only [R_1, R_2, R_3, R_4, R_5] at hI)
        runT `(tactic| cpi_reads at hI)
        symOne
      else if let some (_, j) := joins.find? (·.1 == pc) then
        stepTac
        let s ← saveState
        try join j catch _ => s.restore; normH; fsym loops slows joins stops; return
        symOne
      else
        stepTac; normH; fsym loops slows joins stops
  join (j : Nat) : TacticM Unit := do
    let J := Syntax.mkNumLit (toString j)
    let n ← mkFreshUserName `j
    let hole (s : String) : TacticM Term := do `(?$(mkIdent (n.appendAfter s)))
    runT `(tactic| have h' := halts_join (J := $J) (r1 := $(← hole "r1")) (f1 := $(← hole "f1"))
      (e1 := $(← hole "e1")) (r2 := $(← hole "r2")) (f2 := $(← hole "f2")) (e2 := $(← hole "e2")) h
      (fun _ h => $(← hole "g1")) (fun _ h => $(← hole "g2")))
    let mut rest := #[]
    for g in ← getGoals do
      let tag ← g.getTag
      if tag == n.appendAfter "g1" || tag == n.appendAfter "g2" then
        setGoals [g]
        fsym loops slows joins #[j]
        let [g'] ← getUnsolvedGoals | throwError "the paths from a branch do not meet at {j}"
        setGoals [g']
        runT `(tactic| exact h)
      else rest := rest.push g
    setGoals (← rest.filterM fun g => not <$> g.isAssigned).toList
    runT `(tactic| (clear h; have h := h'; clear h'))
    runT `(tactic| try simp only [Rite_R, ite_self] at h)
    genIte

/-- `farm_sym [facts] [branch => meeting point, …] calls [slow div] until [pcs]`: step every goal's run until it exits
or stands at one of `pcs`. -/
syntax "farm_sym " "[" term,* "]" "[" (num " => " num),* "]" " calls " "[" (term:max term:max),* "]"
  " until " "[" num,* "]" : tactic
elab_rules : tactic
  | `(tactic| farm_sym [$ls,*] [$[$bs => $js],*] calls [$[$ss $ds],*] until [$us,*]) => do
    let cs ← (ss.zip ds).mapM fun (sl, dl) => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm sl none))
      let some q := (ty.getArg! 1).nat? | throwError "not a SlowAt fact: {sl}"
      return (q, (⟨sl⟩ : Term), (⟨dl⟩ : Term))
    let loops ← ls.getElems.mapM fun l => do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm l none))
      let some pc := (ty.getArg! 1).nat? | throwError "not a fact about an instruction: {l}"
      return (pc, (⟨l⟩ : Term), ty.getAppFn.constName?.getD .anonymous)
    fsym loops cs (bs.zip js |>.map fun (b, j) => (b.getNat, j.getNat)) (us.getElems.map (·.getNat))

/-- The cursors' places in the input region (the kit's `cursorRegions` and `layoutFacts`), before the exit. -/
elab "farm_regions" : tactic => do cursorRegions; layoutFacts true

end Spec.Farm

namespace Spec.Farm
open Lean Meta Elab Tactic Spec

/-- `each_goal "label" => tac`: `tac` on every goal in turn; a goal on which it fails is kept as it was. Traces the
time each took and whether it closed. -/
syntax "each_goal " str " => " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| each_goal $s => $t) => do
    let mut out := #[]
    let mut i : Nat := 0
    for g in ← getUnsolvedGoals do
      let t0 ← IO.monoMsNow
      let st ← saveState
      setGoals [g]
      let r ← try evalTactic t; pure (← getUnsolvedGoals) catch e => do
        st.restore
        logInfo m!"{s.getString} {i}: failed: {(← e.toMessageData.toString).take 600}"
        pure [g]
      let t1 ← IO.monoMsNow
      logInfo m!"{s.getString} {i}: {t1 - t0} ms, {r.length} left"
      out := out ++ r.toArray
      i := i + 1
    setGoals out.toList

end Spec.Farm
