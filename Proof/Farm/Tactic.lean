import Spec.Auto
import Proof.Farm.KeyFn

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

/-- A line of progress, appended at once to the file FARM_LOG names (Lean shows a command's messages only when the
command ends, which for these proofs is too late to watch). -/
def note (s : String) : IO Unit := do
  if let some p ← IO.getEnv "FARM_LOG" then
    let h ← IO.FS.Handle.mk p .append
    h.putStrLn s
    h.flush

/-- A longer text (a goal left, an error), written to the file FARM_LOG names with `.name` added. -/
def dump (name txt : String) : IO Unit := do
  if let some p ← IO.getEnv "FARM_LOG" then IO.FS.writeFile (p ++ "." ++ name) txt

/-- `timed "label" => tac`: `tac`, with the time it took and the goals left traced. -/
syntax "timed " str " => " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| timed $s => $t) => do
    let t0 ← IO.monoMsNow
    evalTactic t
    let t1 ← IO.monoMsNow
    let gs ← getUnsolvedGoals
    let pcs ← gs.mapM fun g => do return (← pcOf g).map toString |>.getD "-"
    note s!"{s.getString}: {t1 - t0} ms, {gs.length} goals at {pcs}"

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
    r64_w32_far, r64_w64_far, Kit.readU64_writeU64_same, keyEqB_w8, keyEqB_w16, keyEqB_w32, keyEqB_w64,
    UInt64.add_assoc, UInt64.reduceAdd] at h)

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
      else if let some (_, l, ``KeyCallAt) := loops.find? (·.1 == pc) then
        -- a call of the compiled key comparison: its flag, `keyEqB`, in one step
        runT `(tactic| have h' := keyfn_R $l (by simp) h)
        runT `(tactic| clear h)
        runT `(tactic| obtain ⟨_, _, _, _, _, _, h⟩ := h')
        runT `(tactic| simp only [Nat.reduceAdd] at h)
        normH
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
syntax "each_goal " str (" only " "[" num,* "]")? " => " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| each_goal $s $[only [$ns,*]]? => $t) => do
    let sel := ns.map fun ns => ns.getElems.map (·.getNat)
    let mut out := #[]
    let mut i : Nat := 0
    for g in ← getUnsolvedGoals do
      if let some o := sel then
        unless o.contains i do
          out := out.push g; i := i + 1; continue
      let t0 ← IO.monoMsNow
      let st ← saveState
      setGoals [g]
      let r ← try evalTactic t; pure (← getUnsolvedGoals) catch e => do
        st.restore
        note s!"{s.getString} {i}: failed"
        dump s!"{s.getString}-{i}-error" (← e.toMessageData.toString)
        pure [g]
      let t1 ← IO.monoMsNow
      note s!"{s.getString} {i}: {t1 - t0} ms, {r.length} left"
      unless r.isEmpty || r == [g] do
        let mut txt := ""
        for g' in r do txt := txt ++ (← Meta.ppGoal g').pretty ++ "\n\n"
        dump s!"{s.getString}-{i}-left" txt
      out := out ++ r.toArray
      i := i + 1
    setGoals out.toList

end Spec.Farm

namespace Spec.Farm
open Lean Meta Elab Tactic Spec LeanSVM

set_option hygiene false in
/-- The kit's `srcCpi` (the source's call of another program answered as the build's was), for a program that
stores into accounts before it calls: the values stored reach the two calls in two spellings of the same read
(`s.readU64 p` in the source's run, `memReadU64 s.mem p` in the build's call), so what the kit's `cpi_agree` and
`cpi_view` leave is closed by spelling both the same way. -/
def farmSrcCpi : TacticM Bool := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := t.find? fun e => e.isAppOfArity ``sysInvokeSignedC 6 && !e.hasLooseBVars | return false
  let some hI := ((← getLCtx).decls.toArray.filterMap id).find? (·.userName == `hI) | return false
  let a ← e.getAppArgs.mapM fun x => Term.exprToSyntax x
  let (x1, x2, x3, x4, x5, x6) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
  let hIS := mkIdent hI.userName
  let some hH := (← getLCtx).findDecl? fun d => if d.type.isAppOf ``CpiSeesContents then some d else none
    | return false
  let hHS ← Term.exprToSyntax hH.toExpr
  let eS ← Term.exprToSyntax ((← instantiateMVars hI.type).getArg! 1 |>.getArg! 5)
  runT `(tactic| have hH1 : CpiSeesContents ($x6).cpiHandler := by
    simp only [writeU8_cpiHandler, writeU32_cpiHandler, writeU64_cpiHandler]; exact $hHS)
  runT `(tactic| have hH2 : ($x6).cpiHandler = ($eS).cpiHandler := by
    simp only [writeU8_cpiHandler, writeU32_cpiHandler, writeU64_cpiHandler])
  runT `(tactic| obtain ⟨M', hM, hA⟩ := src_invoke (ix1 := $x1) (ip1 := $x2) (il1 := $x3) (sp1 := $x4) (sl1 := $x5)
    (sv := $x6) $hIS hH1 hH2
    (by cpi_agree <;> first | rfl | (simp only [rd64_mem, rd8_mem]; done))
    (by cpi_norm; try decide)
    (by cpi_view; all_goals first | rfl | (simp only [rd64_mem, rd8_mem]; done))
    (by cpi_serial)
    (by simp [decodeCpiInvocation, decodeCpiInfos, inputStart]))
  runT `(tactic| (rw [hM]; clear $hIS hH1 hH2))
  return true

set_option hygiene false in
/-- The kit's leaf (`srcLeafWith`, for a build that calls other programs), with `farmSrcCpi`. -/
def farmLeaf (ns : Ident) : TacticM Unit := do
  cursorRegions
  layoutFacts true
  replaceMainGoal [← normCursors (← substLits (← getMainGoal))]
  runT `(tactic| try simp (config := { decide := true }) only [UInt64.add_assoc, UInt64.add_comm, add_left_comm',
    fold_lits, sub_lit, UInt64.toNat_add, ite_eq_left_iff, ite_eq_right_iff, imp_false, nextAcc, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, UInt64.reduceOfNat, UInt64.reduceAdd,
    UInt64.reduceToNat] at *)
  if (← getUnsolvedGoals).isEmpty then return
  let rec go : Nat → MVarId → TacticM (List MVarId)
    | 0, g => return [g]
    | fuel + 1, g => do
      let some g ← (try evalSrc ns.getId g catch _ => pure (some g)) | return []
      setGoals [g]
      let [_] ← getUnsolvedGoals | return ← getUnsolvedGoals
      runT `(tactic| agree_reads)
      let [g] ← getUnsolvedGoals | return ← getUnsolvedGoals
      if ← farmSrcCpi then
        let [g] ← getUnsolvedGoals | return ← getUnsolvedGoals
        return ← go fuel g
      let some c ← headIte | return [g]
      let (g1, g2) ← g.byCases c `hc
      return (← go fuel g1.mvarId) ++ (← go fuel g2.mvarId)
  let gs ← go 64 (← getMainGoal)
  let mut left := #[]
  for g in gs do
    setGoals [← substLits g]
    runT `(tactic| try subst_vars)
    runT `(tactic| try (simp (config := { implicitDefEqProofs := false }) [*, andThen_ok, andThen_err, rawStoreU64,
      rawLoadU64, SolanaM.pure, SolanaM.fail, UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits,
      writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, writeBytes_mem]; done))
    runT `(tactic| try simp_all (config := { implicitDefEqProofs := false }) [andThen_ok, andThen_err, rawStoreU64, rawLoadU64, SolanaM.pure, SolanaM.fail, UInt64.not_lt, UInt64.not_le,
      UInt64.add_assoc, UInt64.add_comm, add_left_comm', fold_lits, sub_lit, UInt64.toNat_add, nextAcc, writeU8_mem, writeU16_mem, writeU32_mem, writeU64_mem, writeBytes_mem,
      readU64_mem, readSliceVec_mem, readBytes_mem, r64_w64_same, r64_w64_disjoint])
    runT `(tactic| all_goals try ((try refine ⟨?_, ?_⟩) <;> first | (simp_all; done) | (agree_tac <;>
      simp_all [UInt64.add_assoc, UInt64.add_comm, add_left_comm'])))
    runT `(tactic| all_goals try (simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add,
      UInt64.toNat_ofNat, ← UInt64.toNat_inj] at *; omega))
    left := left ++ (← getUnsolvedGoals)
  setGoals left.toList

elab "farm_leaf " ns:ident : tactic => farmLeaf ns

end Spec.Farm
