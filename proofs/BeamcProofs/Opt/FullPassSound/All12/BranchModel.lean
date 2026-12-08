import BeamcProofs.Opt.FullPassSound.All12.DecodePipeline
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.FullPassSound.All12.WitnessInputs
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode.Branch
import BeamcProofs.Opt.FullPassSound.All12.BranchRewriteFixture
import BeamcProofs.Opt.FullPassSound.All12.MultiPassRewriteFixture

set_option Elab.async false

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Opt.Extracted
open WitnessInputs
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass (mkCoreProg)

/-! ## Part 1: Concrete Conditional Branch `.beam` Bytes (`is_eq_exact`) + Real `remove_unreachable` + Dual-ISA `taken` & `fallthrough` Witnesses -/

theorem branchAfterFn_ne_before : branchAfterFn ≠ branchBeforeFn := by
  intro h
  have hlen : branchAfterFn.blocks.val.length = branchBeforeFn.blocks.val.length :=
    congrArg (fun f => f.blocks.val.length) h
  simp [branchAfterFn, branchBeforeFn] at hlen

/-! ### Part 1 continued: `ProductionPipeline` & Dual-ISA `taken` + `fallthrough` Witnesses -/

def branchFullBeam : FullBeam.Program :=
  (projectModule identityLinkage branchBeamModule []).get (by rfl)

theorem branchBeamModule_representable :
    DecodedModuleRefines identityLinkage branchBeamModule branchFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule identityLinkage branchBeamModule [] = some branchFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule identityLinkage branchBeamModule literals)) = ok (some branchFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def branchFullSsa : FullSsa.Program :=
  compile branchFullBeam

theorem branchBeamBytes_decodeToFullSsa :
    decodeToFullSsa identityLinkage branchBeamBytes = ok (.Ok (some branchFullSsa)) := by
  have hmod : moduleToFullBeam identityLinkage branchBeamModule = ok (some branchFullBeam) :=
    branchBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [branchBeamBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

def branchBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program (mkCoreProg branchBeforeFn) (fun _ _ _ => .undefined)).get (by rfl)

theorem branchBefore_lower :
    CoreToFullSsa.program (mkCoreProg branchBeforeFn) (fun _ _ _ => .undefined) =
      some branchBeforeFullSsa := (Option.some_get _).symm

def branchAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program (mkCoreProg branchAfterFn) (fun _ _ _ => .undefined)).get (by rfl)

theorem branchAfter_lower :
    CoreToFullSsa.program (mkCoreProg branchAfterFn) (fun _ _ _ => .undefined) =
      some branchAfterFullSsa := (Option.some_get _).symm

theorem branchFullSsa_exports_eq :
    branchFullSsa.exports = fun m n a =>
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

theorem branchFullSsa_funs_eq : branchFullSsa.funs = fun _ _ => none := by
  funext m i
  by_cases hm : m = 0
  · subst hm; rfl
  · change (if m = 0 then [].lookup i else none) = none
    simp [hm]

theorem branchBeforeFullSsa_exports_eq :
    branchBeforeFullSsa.exports = fun m n a =>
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

theorem branchAfterFullSsa_exports_eq :
    branchAfterFullSsa.exports = fun m n a =>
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

theorem branchBeforeFullSsa_funs_eq :
    branchBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [branchBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [branchBeforeFn, hm]
  | succ _ => rfl

theorem branchAfterFullSsa_funs_eq :
    branchAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [branchAfterFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [branchAfterFn, branchBeforeFn, hm]
  | succ _ => rfl

def branchReturnVal (v : FullVal) : FullVal :=
  if v.exactEq (.int 0) then .int 10 else .int 15

theorem exactEq_int_zero_iff (v : FullVal) :
    v.exactEq (.int 0) = true ↔ v = .int 0 := by
  cases v with
  | int n => simp [FullVal.exactEq]
  | _ => simp [FullVal.exactEq]

theorem branchFullSsa_runs {World : Type} (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    ∃ k, TracedStep.run (FullSsa.step runtime branchFullSsa) k
      (State.initial ⟨0, 2⟩ process [v]) =
      ([.evReturn (branchReturnVal v)], some (.inl (.returned (branchReturnVal v)))) := by
  have hb2 : (branchFullSsa.blocks 0)[2]? = some (.control (.branch 3)) := by cbv
  have hb3 : (branchFullSsa.blocks 0)[3]? =
      some (.prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                    replacements := [], failBlock := some 6 }) := by cbv
  have hb4 : (branchFullSsa.blocks 0)[4]? =
      some (.prim { op := .move, args := [.constant (.int 10)],
                    replacements := [0], failBlock := none }) := by cbv
  have hb5 : (branchFullSsa.blocks 0)[5]? = some (.control (.ret (.param 1))) := by cbv
  have hb6 : (branchFullSsa.blocks 0)[6]? = some (.control (.branch 7)) := by cbv
  have hb7 : (branchFullSsa.blocks 0)[7]? =
      some (.prim { op := .move, args := [.constant (.int 15)],
                    replacements := [0], failBlock := none }) := by cbv
  have hb8 : (branchFullSsa.blocks 0)[8]? = some (.control (.ret (.param 1))) := by cbv
  let s0 := State.initial ⟨0, 2⟩ process [v]
  let s1 := s0.atPc 3
  have hstep0 : FullSsa.step runtime branchFullSsa s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (branchFullSsa.blocks 0)[2]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s0 b) = _
    rw [hb2]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  cases hv : v.exactEq (.int 0) with
  | true =>
    let s2 := s1.atPc 4
    let s3 := (s2.withRegs (s2.frame.regs.write 0 (.int 10))).atPc 5
    have hstep1 : FullSsa.step runtime branchFullSsa s1 = .next [] s2 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s1 b) = _
      rw [hb3]
      have hreq : Prim.eval runtime 0 process .requireExact [v, .int 0] =
          .values [] process [] := by
        simp [Prim.eval, hv]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s0, s1, s2, State.initial, State.withRegs, State.atPc, hreq, FullSsa.bindResults, State.advance]
    have hstep2 : FullSsa.step runtime branchFullSsa s2 = .next [] s3 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[4]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s2 b) = _
      rw [hb4]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, s0, s1, s2, s3, State.initial, State.withRegs, State.atPc]
    have hstep3 : FullSsa.step runtime branchFullSsa s3 = .done [.evReturn (.int 10)] (.returned (.int 10)) := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[5]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s3 b) = _
      rw [hb5]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
        s0, s1, s2, s3, State.initial, State.withRegs, State.atPc, RegFile.write, returnValue, returnValues]
    exact ⟨4, by simp [branchReturnVal, hv, TracedStep.run, s0, hstep0, hstep1, hstep2, hstep3]⟩
  | false =>
    let s2 := s1.atPc 6
    let s3 := s2.atPc 7
    let s4 := (s3.withRegs (s3.frame.regs.write 0 (.int 15))).atPc 8
    have hstep1 : FullSsa.step runtime branchFullSsa s1 = .next [] s2 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s1 b) = _
      rw [hb3]
      obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime 0 process .requireExact [v, .int 0] =
          .failed exc process [] := by
        simp [Prim.eval, hv]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s0, s1, s2, State.initial, State.atPc, hreq, jump, TracedStep.prepend]
    have hstep2 : FullSsa.step runtime branchFullSsa s2 = .next [] s3 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s2 b) = _
      rw [hb6]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, s2, s3, State.initial, State.atPc]
    have hstep3 : FullSsa.step runtime branchFullSsa s3 = .next [] s4 := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[7]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s3 b) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, s0, s1, s2, s3, s4, State.initial, State.withRegs, State.atPc]
    have hstep4 : FullSsa.step runtime branchFullSsa s4 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
      unfold FullSsa.step
      change (match (branchFullSsa.blocks 0)[8]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime branchFullSsa s4 b) = _
      rw [hb8]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
        s0, s1, s2, s3, s4, State.initial, State.withRegs, State.atPc, RegFile.write, returnValue, returnValues]
    exact ⟨5, by simp [branchReturnVal, hv, TracedStep.run, s0, hstep0, hstep1, hstep2, hstep3, hstep4]⟩

theorem branchCoreFullSsa_steps {World : Type} (runtime : Runtime World)
    (prog : FullSsa.Program)
    (hb0 : (prog.blocks 0)[0]? = some (.prim { op := .unboxI64, args := [.param 1], replacements := [6], failBlock := some 6 }))
    (hb1 : (prog.blocks 0)[1]? = some (.prim { op := .move, args := [.constant (.i64 0)], replacements := [2], failBlock := none }))
    (hb2 : (prog.blocks 0)[2]? = some (.prim { op := .cmpI64Eq, args := [.param 7, .param 3], replacements := [3], failBlock := none }))
    (hb3 : (prog.blocks 0)[3]? = some (.control (.condBr (.param 4) { target := 4, arguments := [] } { target := 6, arguments := [] })))
    (hb4 : (prog.blocks 0)[4]? = some (.prim { op := .move, args := [.constant (.int 10)], replacements := [4], failBlock := none }))
    (hb5 : (prog.blocks 0)[5]? = some (.control (.retMany [.param 5])))
    (hb6 : (prog.blocks 0)[6]? = some (.prim { op := .move, args := [.constant (.int 15)], replacements := [5], failBlock := none }))
    (hb7 : (prog.blocks 0)[7]? = some (.control (.retMany [.param 6])))
    (process : Process World) (v : FullVal) :
    (∀ fuel,
      (∃ u, TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [v]) = ([], some (.inr u))) ∨
      TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [v]) =
        ([.evReturn (branchReturnVal v)], some (.inl (.returned (branchReturnVal v))))) ∧
    (∃ k, TracedStep.run (FullSsa.step runtime prog) k (State.initial ⟨0, 0⟩ process [v]) =
      ([.evReturn (branchReturnVal v)], some (.inl (.returned (branchReturnVal v))))) ∧
    (∀ states events, ¬ InfiniteRun (FullSsa.step runtime prog) (State.initial ⟨0, 0⟩ process [v]) states events) := by
  have stepMove15 : ∀ (w : FullVal) (r : RegFile),
      let sa := ((State.initial ⟨0, 0⟩ process [w]).withRegs r).atPc 6
      let sb := (sa.withRegs (sa.frame.regs.write 5 (.int 15))).atPc 7
      FullSsa.step runtime prog sa = .next [] sb ∧
      FullSsa.step runtime prog sb = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
    intro w r
    refine ⟨?_, ?_⟩
    · unfold FullSsa.step
      change (match (prog.blocks 0)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime prog _ b) = _
      rw [hb6]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, State.initial, State.withRegs, State.atPc]
    · unfold FullSsa.step
      change (match (prog.blocks 0)[7]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime prog _ b) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
        State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]
  have failCase : ∀ (w : FullVal)
      (hfail : ∃ exc, Prim.eval runtime 0 process .unboxI64 [w] = .failed exc process [])
      (hvfalse : w.exactEq (.int 0) = false),
      (∀ fuel,
        (∃ u, TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [w]) = ([], some (.inr u))) ∨
        TracedStep.run (FullSsa.step runtime prog) fuel (State.initial ⟨0, 0⟩ process [w]) =
          ([.evReturn (branchReturnVal w)], some (.inl (.returned (branchReturnVal w))))) ∧
      (∃ k, TracedStep.run (FullSsa.step runtime prog) k (State.initial ⟨0, 0⟩ process [w]) =
        ([.evReturn (branchReturnVal w)], some (.inl (.returned (branchReturnVal w))))) ∧
      (∀ states events, ¬ InfiniteRun (FullSsa.step runtime prog) (State.initial ⟨0, 0⟩ process [w]) states events) := by
    intro w ⟨exc, hfail⟩ hvfalse
    let s0 := State.initial ⟨0, 0⟩ process [w]
    let s1 := (s0.withRegs s0.frame.regs).atPc 6
    let s2 := (s1.withRegs (s1.frame.regs.write 5 (.int 15))).atPc 7
    have hst0 : FullSsa.step runtime prog s0 = .next [] s1 := by
      unfold FullSsa.step
      change (match (prog.blocks 0)[0]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s0 b) = _
      rw [hb0]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s0, s1, State.initial, State.withRegs, State.atPc, hfail, jump, TracedStep.prepend]
    have hst1 : FullSsa.step runtime prog s1 = .next [] s2 := (stepMove15 w s0.frame.regs).1
    have hst2 : FullSsa.step runtime prog s2 = .done [.evReturn (.int 15)] (.returned (.int 15)) :=
      (stepMove15 w s0.frame.regs).2
    have hrun3 : ∀ k, k ≥ 3 →
        TracedStep.run (FullSsa.step runtime prog) k s0 =
          ([.evReturn (branchReturnVal w)], some (.inl (.returned (branchReturnVal w)))) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm]
      simp only [branchReturnVal, hvfalse, TracedStep.run, hst0, hst1, hst2, List.nil_append]
      rfl
    refine ⟨?_, ⟨3, hrun3 3 (Nat.le_refl _)⟩, ?_⟩
    · intro fuel
      cases fuel with
      | zero => exact Or.inl ⟨_, rfl⟩
      | succ n => cases n with
        | zero => exact Or.inl ⟨s1, by change TracedStep.run (FullSsa.step runtime prog) 1 s0 = _; simp only [TracedStep.run, hst0, List.nil_append]⟩
        | succ n => cases n with
          | zero => exact Or.inl ⟨s2, by change TracedStep.run (FullSsa.step runtime prog) 2 s0 = _; simp only [TracedStep.run, hst0, hst1, List.nil_append]⟩
          | succ n => exact Or.inr (hrun3 (n + 3) (by omega))
    · intro states events ⟨h0, hstep⟩
      have h1 := hstep 0; rw [h0, hst0] at h1; injection h1 with _ h1s
      have h2 := hstep 1; rw [← h1s, hst1] at h2; injection h2 with _ h2s
      have h3 := hstep 2; rw [← h2s, hst2] at h3; cases h3
  cases v with
  | int n =>
    by_cases hrange : fixMin ≤ n ∧ n ≤ fixMax
    · have hunbox : Prim.eval runtime 0 process .unboxI64 [.int n] =
          .values [.i64 (Int64.ofInt n)] process [] := by
        simp [Prim.eval, hrange]
      let s0 := State.initial ⟨0, 0⟩ process [.int n]
      let s1 := (s0.withRegs (s0.frame.regs.write 6 (.i64 (Int64.ofInt n)))).atPc 1
      let s2 := (s1.withRegs (s1.frame.regs.write 2 (.i64 0))).atPc 2
      let bval := (Int64.ofInt n == (0 : Int64))
      let s3 := (s2.withRegs (s2.frame.regs.write 3 (.bool bval))).atPc 3
      have hst0 : FullSsa.step runtime prog s0 = .next [] s1 := by
        unfold FullSsa.step
        change (match (prog.blocks 0)[0]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s0 b) = _
        rw [hb0]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
          s0, s1, State.initial, State.withRegs, State.atPc, hunbox, FullSsa.bindResults, State.advance]
      have hst1 : FullSsa.step runtime prog s1 = .next [] s2 := by
        unfold FullSsa.step
        change (match (prog.blocks 0)[1]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s1 b) = _
        rw [hb1]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
          FullSsa.bindResults, State.advance, s0, s1, s2, State.initial, State.withRegs, State.atPc]
      have hst2 : FullSsa.step runtime prog s2 = .next [] s3 := by
        unfold FullSsa.step
        change (match (prog.blocks 0)[2]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s2 b) = _
        rw [hb2]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
          FullSsa.bindResults, State.advance, s0, s1, s2, s3, bval,
          State.initial, State.withRegs, State.atPc, RegFile.write]
      by_cases hn0 : n = 0
      · subst hn0
        have hbtrue : bval = true := by decide
        have hvtrue : (FullVal.int 0).exactEq (.int 0) = true := by simp [FullVal.exactEq]
        let s4 := s3.atPc 4
        let s5 := (s4.withRegs (s4.frame.regs.write 4 (.int 10))).atPc 5
        have hst3 : FullSsa.step runtime prog s3 = .next [] s4 := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[3]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s3 b) = _
          rw [hb3]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, FullSsa.Operand.read,
            s0, s1, s2, s3, s4, hbtrue, State.initial, State.withRegs, State.atPc, RegFile.write, jump]
        have hst4 : FullSsa.step runtime prog s4 = .next [] s5 := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[4]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s4 b) = _
          rw [hb4]
          simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
            FullSsa.bindResults, State.advance, s0, s1, s2, s3, s4, s5, State.initial, State.withRegs, State.atPc]
        have hst5 : FullSsa.step runtime prog s5 = .done [.evReturn (.int 10)] (.returned (.int 10)) := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[5]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s5 b) = _
          rw [hb5]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
            s0, s1, s2, s3, s4, s5, State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]
        have hrun6 : ∀ k, k ≥ 6 →
            TracedStep.run (FullSsa.step runtime prog) k s0 =
              ([.evReturn (branchReturnVal (.int 0))], some (.inl (.returned (branchReturnVal (.int 0))))) := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [Nat.add_comm]
          simp only [branchReturnVal, hvtrue, TracedStep.run, hst0, hst1, hst2, hst3, hst4, hst5, List.nil_append]
          rfl
        refine ⟨?_, ⟨6, hrun6 6 (Nat.le_refl _)⟩, ?_⟩
        · intro fuel
          cases fuel with
          | zero => exact Or.inl ⟨_, rfl⟩
          | succ m => cases m with
            | zero => exact Or.inl ⟨s1, by change TracedStep.run (FullSsa.step runtime prog) 1 s0 = _; simp only [TracedStep.run, hst0, List.nil_append]⟩
            | succ m => cases m with
              | zero => exact Or.inl ⟨s2, by change TracedStep.run (FullSsa.step runtime prog) 2 s0 = _; simp only [TracedStep.run, hst0, hst1, List.nil_append]⟩
              | succ m => cases m with
                | zero => exact Or.inl ⟨s3, by change TracedStep.run (FullSsa.step runtime prog) 3 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, List.nil_append]⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨s4, by change TracedStep.run (FullSsa.step runtime prog) 4 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, List.nil_append]⟩
                  | succ m => cases m with
                    | zero => exact Or.inl ⟨s5, by change TracedStep.run (FullSsa.step runtime prog) 5 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, hst4, List.nil_append]⟩
                    | succ m => exact Or.inr (hrun6 (m + 6) (by omega))
        · intro states events ⟨h0, hstep⟩
          have h1 := hstep 0; rw [h0, hst0] at h1; injection h1 with _ h1s
          have h2 := hstep 1; rw [← h1s, hst1] at h2; injection h2 with _ h2s
          have h3 := hstep 2; rw [← h2s, hst2] at h3; injection h3 with _ h3s
          have h4 := hstep 3; rw [← h3s, hst3] at h4; injection h4 with _ h4s
          have h5 := hstep 4; rw [← h4s, hst4] at h5; injection h5 with _ h5s
          have h6 := hstep 5; rw [← h5s, hst5] at h6; cases h6
      · have hbfalse : bval = false := by
          simp only [bval, beq_eq_false_iff_ne, ne_eq]
          intro heq
          have hto : (Int64.ofInt n).toInt = (0 : Int64).toInt := congrArg Int64.toInt heq
          have hto0 : (0 : Int64).toInt = 0 := rfl
          rw [hto0] at hto
          simp only [fixMin, fixMax] at hrange
          have hof : (Int64.ofInt n).toInt = n := by
            rw [Int64.toInt_ofInt]
            rw [Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)]
          omega
        have hvfalse : (FullVal.int n).exactEq (.int 0) = false := by
          simp [FullVal.exactEq, hn0]
        let s4 := (s0.withRegs s3.frame.regs).atPc 6
        have hst3 : FullSsa.step runtime prog s3 = .next [] s4 := by
          unfold FullSsa.step
          change (match (prog.blocks 0)[3]? with
            | none => TracedStep.stuck | some b => FullSsa.exec runtime prog s3 b) = _
          rw [hb3]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, FullSsa.Operand.read,
            s0, s1, s2, s3, s4, hbfalse, State.initial, State.withRegs, State.atPc, RegFile.write, jump]
        let s5 := (s4.withRegs (s4.frame.regs.write 5 (.int 15))).atPc 7
        have hst4 : FullSsa.step runtime prog s4 = .next [] s5 := (stepMove15 (.int n) s3.frame.regs).1
        have hst5 : FullSsa.step runtime prog s5 = .done [.evReturn (.int 15)] (.returned (.int 15)) :=
          (stepMove15 (.int n) s3.frame.regs).2
        have hrun6 : ∀ k, k ≥ 6 →
            TracedStep.run (FullSsa.step runtime prog) k s0 =
              ([.evReturn (branchReturnVal (.int n))], some (.inl (.returned (branchReturnVal (.int n))))) := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [Nat.add_comm]
          simp only [branchReturnVal, hvfalse, TracedStep.run, hst0, hst1, hst2, hst3, hst4, hst5, List.nil_append]
          rfl
        refine ⟨?_, ⟨6, hrun6 6 (Nat.le_refl _)⟩, ?_⟩
        · intro fuel
          cases fuel with
          | zero => exact Or.inl ⟨_, rfl⟩
          | succ m => cases m with
            | zero => exact Or.inl ⟨s1, by change TracedStep.run (FullSsa.step runtime prog) 1 s0 = _; simp only [TracedStep.run, hst0, List.nil_append]⟩
            | succ m => cases m with
              | zero => exact Or.inl ⟨s2, by change TracedStep.run (FullSsa.step runtime prog) 2 s0 = _; simp only [TracedStep.run, hst0, hst1, List.nil_append]⟩
              | succ m => cases m with
                | zero => exact Or.inl ⟨s3, by change TracedStep.run (FullSsa.step runtime prog) 3 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, List.nil_append]⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨s4, by change TracedStep.run (FullSsa.step runtime prog) 4 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, List.nil_append]⟩
                  | succ m => cases m with
                    | zero => exact Or.inl ⟨s5, by change TracedStep.run (FullSsa.step runtime prog) 5 s0 = _; simp only [TracedStep.run, hst0, hst1, hst2, hst3, hst4, List.nil_append]⟩
                    | succ m => exact Or.inr (hrun6 (m + 6) (by omega))
        · intro states events ⟨h0, hstep⟩
          have h1 := hstep 0; rw [h0, hst0] at h1; injection h1 with _ h1s
          have h2 := hstep 1; rw [← h1s, hst1] at h2; injection h2 with _ h2s
          have h3 := hstep 2; rw [← h2s, hst2] at h3; injection h3 with _ h3s
          have h4 := hstep 3; rw [← h3s, hst3] at h4; injection h4 with _ h4s
          have h5 := hstep 4; rw [← h4s, hst4] at h5; injection h5 with _ h5s
          have h6 := hstep 5; rw [← h5s, hst5] at h6; cases h6
    · have hvfalse : (FullVal.int n).exactEq (.int 0) = false := by
        have hn0 : n ≠ 0 := fun h => hrange (h ▸ by simp [fixMin, fixMax])
        simp [FullVal.exactEq, hn0]
      exact failCase (.int n) (by simp [Prim.eval, hrange]) hvfalse
  | _ =>
    exact failCase _ (by simp [Prim.eval]) (by simp [FullVal.exactEq])

theorem branch_refines_of_quiet_return {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal} {kp : Nat}
    (hPdone : TracedStep.run (FullSsa.step runtime p) kp s = ([.evReturn x], some (.inl (.returned x))))
    (hQcases : ∀ fuel,
      (∃ u, TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr u))) ∨
      TracedStep.run (FullSsa.step runtime q) fuel t = ([.evReturn x], some (.inl (.returned x)))) :
    ForwardRewrite.Refines runtime p q s t := by
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hQcases fuel with ⟨u, h⟩ | h
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[.evReturn x], ⟨kp, by simpa using congrArg Prod.fst hPdone⟩, rfl⟩
  · intro fuel trace final hfin
    rcases hQcases fuel with ⟨u, h⟩ | h
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨kp, [.evReturn x], hPdone, rfl⟩

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
