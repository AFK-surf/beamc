import BeamcProofs.Opt.FullPassSound.All12.DecodePipeline
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.FullPassSound.All12.WitnessInputs
import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode.Identity

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open WitnessInputs

section MultiPassEval

open BeamcCore.Opt

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

theorem multiPass_escape_run :
    opt.escape.apply (mkCoreProg multiPassCoreFn) emptyFacts
      (Slice.from [] (by scalar_tac)) (Slice.from [] (by scalar_tac)) =
    ok (zeroEscapeStats, mkCoreProg multiPassCoreFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem multiPass_canon_cmps_run :
    opt.fold.canon_cmps (mkCoreProg afterMergeBlocksFn) 0#usize emptyFacts =
      ok (0#u32, mkCoreProg afterMergeBlocksFn, emptyFacts) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end MultiPassEval

/-! ## Part 2 (continued): 5-family cross-pass real extracted chain dual-ISA witnesses -/

/-- Strict non-identity proof for Stage 2 (`opt.rewrite.remove_unreachable`: 3 blocks → 2 blocks). -/
theorem multiPassCoreFn_ne_afterRemoveUnreachable :
    multiPassCoreFn ≠ afterRemoveUnreachableFn := by
  intro h
  have hlen : multiPassCoreFn.blocks.val.length = afterRemoveUnreachableFn.blocks.val.length :=
    congrArg (fun f => f.blocks.val.length) h
  change 3 = 2 at hlen
  omega

/-- Strict non-identity proof for Stage 3 (`opt.rewrite.forward_single_pred_params`:
forwards block parameter `1 → 0` and clears edge arguments). -/
theorem afterRemoveUnreachable_ne_afterForwardParams :
    afterRemoveUnreachableFn ≠ afterForwardParamsFn := by
  intro h
  have hb1 : (afterRemoveUnreachableFn.blocks.val[1]?).map (fun b => b.params.val.length) =
      (afterForwardParamsFn.blocks.val[1]?).map (fun b => b.params.val.length) :=
    congrArg (fun f => (f.blocks.val[1]?).map (fun b => b.params.val.length)) h
  change some 1 = some 0 at hb1
  cases hb1

/-- Strict non-identity proof for Stage 4 (`opt.rewrite.merge_blocks`: merges block 1's
`Return [0]` into block 0 and replaces block 1's terminator with `Unreachable`). -/
theorem afterForwardParams_ne_afterMergeBlocks :
    afterForwardParamsFn ≠ afterMergeBlocksFn := by
  intro h
  have ht0 : (afterForwardParamsFn.blocks.val[0]?).map (fun b => b.term) =
      (afterMergeBlocksFn.blocks.val[0]?).map (fun b => b.term) :=
    congrArg (fun f => (f.blocks.val[0]?).map (fun b => b.term)) h
  change some (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 _) = some (BeamcCore.Opt.ssa.SsaTerm.Return _) at ht0
  cases ht0

/-- `FullBeam.Program` projected from `concreteIdentityBeamModule` (`identityBeamBytes`). -/
def concreteIdentityFullBeam : FullBeam.Program :=
  (projectModule identityLinkage concreteIdentityBeamModule []).get (by rfl)

theorem concreteIdentityBeamModule_representable :
    DecodedModuleRefines identityLinkage concreteIdentityBeamModule concreteIdentityFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule identityLinkage concreteIdentityBeamModule [] =
      some concreteIdentityFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule identityLinkage concreteIdentityBeamModule literals)) =
      ok (some concreteIdentityFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def concreteIdentityFullSsa : FullSsa.Program :=
  compile concreteIdentityFullBeam

theorem identityBeamBytes_decodeToFullSsa_concrete :
    decodeToFullSsa identityLinkage identityBeamBytes = ok (.Ok (some concreteIdentityFullSsa)) := by
  have hmod : moduleToFullBeam identityLinkage concreteIdentityBeamModule =
      ok (some concreteIdentityFullBeam) := concreteIdentityBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [identityBeamBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

/-- Lowerings of all 4 IR snapshots along the 5-family chain via `CoreToFullSsa.program`. -/
def multiPassFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg multiPassCoreFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem multiPassCoreSsa_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg multiPassCoreFn) (fun _ _ _ => .undefined) =
      some multiPassFullSsa := (Option.some_get _).symm

def afterRemoveUnreachableFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterRemoveUnreachableFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem afterRemoveUnreachable_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterRemoveUnreachableFn) (fun _ _ _ => .undefined) =
      some afterRemoveUnreachableFullSsa := (Option.some_get _).symm

def afterForwardParamsFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterForwardParamsFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem afterForwardParams_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterForwardParamsFn) (fun _ _ _ => .undefined) =
      some afterForwardParamsFullSsa := (Option.some_get _).symm

def afterMergeBlocksFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterMergeBlocksFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem afterMergeBlocks_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterMergeBlocksFn) (fun _ _ _ => .undefined) =
      some afterMergeBlocksFullSsa := (Option.some_get _).symm

private theorem concreteIdentityFullSsa_exports_eq :
    concreteIdentityFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 2 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (if m = 0 then
      match #[((1, 1), 2)].findSome? (fun (key, pc) =>
        if key = (n, a) then some pc else none) with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
    simp [hm, hn, ha]

private theorem concreteIdentityFullSsa_funs_eq :
    concreteIdentityFullSsa.funs = fun _ _ => none := by
  funext m i
  by_cases hm : m = 0
  · subst hm; rfl
  · change (if m = 0 then [].lookup i else none) = none
    simp [hm]

theorem multiPassFullSsa_exports_eq :
    multiPassFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

theorem afterRemoveUnreachableFullSsa_exports_eq :
    afterRemoveUnreachableFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

theorem afterForwardParamsFullSsa_exports_eq :
    afterForwardParamsFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

theorem afterMergeBlocksFullSsa_exports_eq :
    afterMergeBlocksFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

theorem multiPassFullSsa_funs_eq : multiPassFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [multiPassCoreFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [multiPassCoreFn, hm]
  | succ _ => rfl

theorem afterRemoveUnreachableFullSsa_funs_eq :
    afterRemoveUnreachableFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [afterRemoveUnreachableFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [afterRemoveUnreachableFn, hm]
  | succ _ => rfl

theorem afterForwardParamsFullSsa_funs_eq :
    afterForwardParamsFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [afterForwardParamsFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [afterForwardParamsFn, hm]
  | succ _ => rfl

theorem afterMergeBlocksFullSsa_funs_eq :
    afterMergeBlocksFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [afterMergeBlocksFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [afterMergeBlocksFn, hm]
  | succ _ => rfl

theorem afterRemoveUnreachableFullSsa_blocks_ne {m : Nat} (hm : m ≠ 0) :
    afterRemoveUnreachableFullSsa.blocks m = #[] := by
  have h : afterRemoveUnreachableFullSsa.blocks m =
      ([(0, afterRemoveUnreachableFullSsa.blocks 0)].lookup m).getD #[] := rfl
  have hbeq : (m == 0) = false := beq_eq_false_iff_ne.mpr hm
  rw [h]
  simp [List.lookup, hbeq]

private theorem concreteIdentityFullSsa_entry_eq {call : ExportedCall} {pt : Point}
    (h : call.entry concreteIdentityFullSsa = some pt) :
    pt = ⟨0, 2⟩ ∧ call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1 := by
  unfold ExportedCall.entry at h
  by_cases ha : call.args.all CallRep.term.accepts = true
  · simp only [ha, ↓reduceIte, concreteIdentityFullSsa_exports_eq] at h
    by_cases hc : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
    · simp only [hc] at h
      cases h
      exact ⟨rfl, hc⟩
    · simp only [hc] at h
      cases h
  · simp [ha] at h

theorem mpEntry_eq {p : FullSsa.Program}
    (hexp : p.exports = fun m n a => if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined)
    {call : ExportedCall} {pt : Point} (h : call.entry p = some pt) :
    pt = ⟨0, 0⟩ ∧ call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1 := by
  unfold ExportedCall.entry at h
  by_cases ha : call.args.all CallRep.term.accepts = true
  · simp only [ha, ↓reduceIte, hexp] at h
    by_cases hc : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
    · simp only [hc] at h
      cases h
      exact ⟨rfl, hc⟩
    · simp only [hc] at h
      cases h
  · simp [ha] at h

private theorem concreteIdentityFullSsa_step2 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime concreteIdentityFullSsa (State.initial ⟨0, 2⟩ process [x]) =
      .next [] ((State.initial ⟨0, 2⟩ process [x]).atPc 3) := by
  have h2 : (concreteIdentityFullSsa.blocks 0)[2]? = some (.control (.branch 3)) := by
    simp only [concreteIdentityFullSsa, compile, Array.getElem?_map]; rfl
  unfold FullSsa.step
  change (match (concreteIdentityFullSsa.blocks 0)[2]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime concreteIdentityFullSsa (State.initial ⟨0, 2⟩ process [x]) b) = _
  rw [h2]
  simp [FullSsa.exec, FullSsa.execTerm, jump, State.initial]

private theorem concreteIdentityFullSsa_step3 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime concreteIdentityFullSsa ((State.initial ⟨0, 2⟩ process [x]).atPc 3) =
      .done [.evReturn x] (.returned x) := by
  have h3 : (concreteIdentityFullSsa.blocks 0)[3]? = some (.control (.ret (.param 1))) := by
    simp only [concreteIdentityFullSsa, compile, Array.getElem?_map]; rfl
  unfold FullSsa.step
  change (match (concreteIdentityFullSsa.blocks 0)[3]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime concreteIdentityFullSsa ((State.initial ⟨0, 2⟩ process [x]).atPc 3) b) = _
  rw [h3]
  simp [FullSsa.exec, FullSsa.execTerm, State.atPc, State.initial, FullSsa.Operand.read,
    returnValue, returnValues]

def mpMidState {World : Type} (process : Process World) (x : FullVal) : State World :=
  ((State.initial ⟨0, 0⟩ process [x]).withRegs
    ((State.initial ⟨0, 0⟩ process [x]).frame.regs.write 2 x)).atPc 1

private theorem multiPassFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime multiPassFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .next [] (mpMidState process x) := by
  have h0 : (multiPassFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := rfl
  unfold FullSsa.step
  change (match (multiPassFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime multiPassFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs, mpMidState,
    FullSsa.Operand.read, jump]

private theorem multiPassFullSsa_step1 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime multiPassFullSsa (mpMidState process x) =
      .done [.evReturn x] (.returned x) := by
  have h1 : (multiPassFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 3])) := rfl
  unfold FullSsa.step
  change (match (multiPassFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime multiPassFullSsa (mpMidState process x) b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, mpMidState, State.atPc, State.withRegs, State.initial,
    FullSsa.Operand.read, RegFile.write, returnValues]

theorem afterRemoveUnreachableFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterRemoveUnreachableFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .next [] (mpMidState process x) := by
  have h0 : (afterRemoveUnreachableFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := rfl
  unfold FullSsa.step
  change (match (afterRemoveUnreachableFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterRemoveUnreachableFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs, mpMidState,
    FullSsa.Operand.read, jump]

theorem afterRemoveUnreachableFullSsa_step1 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterRemoveUnreachableFullSsa (mpMidState process x) =
      .done [.evReturn x] (.returned x) := by
  have h1 : (afterRemoveUnreachableFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 3])) := rfl
  unfold FullSsa.step
  change (match (afterRemoveUnreachableFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterRemoveUnreachableFullSsa (mpMidState process x) b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, mpMidState, State.atPc, State.withRegs, State.initial,
    FullSsa.Operand.read, RegFile.write, returnValues]

theorem afterForwardParamsFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterForwardParamsFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .next [] ((State.initial ⟨0, 0⟩ process [x]).atPc 1) := by
  have h0 : (afterForwardParamsFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := rfl
  unfold FullSsa.step
  change (match (afterForwardParamsFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterForwardParamsFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs,
    FullSsa.Operand.read, jump]

theorem afterForwardParamsFullSsa_step1 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterForwardParamsFullSsa ((State.initial ⟨0, 0⟩ process [x]).atPc 1) =
      .done [.evReturn x] (.returned x) := by
  have h1 : (afterForwardParamsFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 1])) := rfl
  unfold FullSsa.step
  change (match (afterForwardParamsFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterForwardParamsFullSsa ((State.initial ⟨0, 0⟩ process [x]).atPc 1) b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, State.atPc, State.initial, FullSsa.Operand.read, returnValues]

theorem afterMergeBlocksFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterMergeBlocksFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .done [.evReturn x] (.returned x) := by
  have h0 : (afterMergeBlocksFullSsa.blocks 0)[0]? = some (.control (.retMany [.param 1])) := rfl
  unfold FullSsa.step
  change (match (afterMergeBlocksFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterMergeBlocksFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, State.initial, FullSsa.Operand.read, returnValues]

/-- Helper: `ForwardRewrite.Refines` between two 1-or-2-step returning programs
that both return `x` with trace `[.evReturn x]`. -/
theorem refines_of_returns {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal}
    (hp : (FullSsa.step runtime p s = .done [.evReturn x] (.returned x)) ∨
          (∃ s₁, FullSsa.step runtime p s = .next [] s₁ ∧
            FullSsa.step runtime p s₁ = .done [.evReturn x] (.returned x)))
    (hq : (FullSsa.step runtime q t = .done [.evReturn x] (.returned x)) ∨
          (∃ t₁, FullSsa.step runtime q t = .next [] t₁ ∧
            FullSsa.step runtime q t₁ = .done [.evReturn x] (.returned x))) :
    Opt.Extracted.ForwardRewrite.Refines runtime p q s t := by
  have hPdone : ∀ k, (TracedStep.run (FullSsa.step runtime p) (k + 2) s) =
      ([.evReturn x], some (.inl (.returned x))) := by
    intro k
    rcases hp with h1 | ⟨s₁, h1, h2⟩
    · simp [TracedStep.run, h1]
    · simp [TracedStep.run, h1, h2]
  have hQcases : ∀ fuel,
      (TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr t))) ∨
      (∃ t₁, TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr t₁))) ∨
      (TracedStep.run (FullSsa.step runtime q) fuel t = ([.evReturn x], some (.inl (.returned x)))) := by
    intro fuel
    rcases hq with h1 | ⟨t₁, h1, h2⟩
    · cases fuel with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (Or.inr (by simp [TracedStep.run, h1]))
    · cases fuel with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr (Or.inl ⟨t₁, by simp [TracedStep.run, h1]⟩)
        | succ m => exact Or.inr (Or.inr (by simp [TracedStep.run, h1, h2]))
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hQcases fuel with h | ⟨t₁, h⟩ | h
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[.evReturn x], ⟨2, by simpa using congrArg Prod.fst (hPdone 0)⟩, rfl⟩
  · intro fuel trace final hfin
    rcases hQcases fuel with h | ⟨t₁, h⟩ | h
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨2, [.evReturn x], hPdone 0, rfl⟩

/-- Helper: `InfiniteTraceRefinesAt` vacuously holds when the target always
terminates in ≤ 2 steps. -/
theorem infinite_of_terminates {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal}
    (hq : (FullSsa.step runtime q t = .done [.evReturn x] (.returned x)) ∨
          (∃ t₁, FullSsa.step runtime q t = .next [] t₁ ∧
            FullSsa.step runtime q t₁ = .done [.evReturn x] (.returned x))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime q) (FullSsa.step runtime p) t s := by
  intro states events ⟨h0, hsteps⟩
  rcases hq with h1 | ⟨t₁, h1, h2⟩
  · have h := hsteps 0; rw [h0, h1] at h; cases h
  · have h := hsteps 0; rw [h0, h1] at h; injection h with _ hs1
    have h' := hsteps 1; rw [← hs1, h2] at h'; cases h'

/-- Stage 0 (bridge): `concreteIdentityFullSsa` (decoded from 104-byte `identityBeamBytes`)
→ `multiPassFullSsa` (3-block CoreSSA input to the 5-family pass chain). -/
theorem bridgeToMultiPassStage :
    ProductionOptStage (fun _ => True) concreteIdentityFullSsa multiPassFullSsa :=
  ProductionOptStage.ofRefines
    { exports := fun call => by
        unfold ExportedCall.entry
        by_cases ha : call.args.all CallRep.term.accepts = true
        · simp only [ha, ↓reduceIte, concreteIdentityFullSsa_exports_eq, multiPassFullSsa_exports_eq]
          by_cases hc : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1 <;> simp [hc]
        · simp [ha]
      signatures := congrArg funSignatures (multiPassFullSsa_funs_eq.trans concreteIdentityFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq multiPassFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := concreteIdentityFullSsa_entry_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact refines_of_returns runtime
            (Or.inr ⟨_, concreteIdentityFullSsa_step2 runtime process x,
              concreteIdentityFullSsa_step3 runtime process x⟩)
            (Or.inr ⟨_, multiPassFullSsa_step0 runtime process x,
              multiPassFullSsa_step1 runtime process x⟩))
    (StageProgress.ofCoreLowering multiPassCoreSsa_lower (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq multiPassFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := concreteIdentityFullSsa_entry_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact infinite_of_terminates runtime
            (Or.inr ⟨_, multiPassFullSsa_step0 runtime process x,
              multiPassFullSsa_step1 runtime process x⟩)))

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
