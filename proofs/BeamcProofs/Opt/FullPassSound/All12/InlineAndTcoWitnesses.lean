import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco
import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaYieldAndMultiPass

namespace BeamcProofs.Opt.FullPassSound.InlineAndTcoWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventPath EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open Opt.Extracted
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)
open BeamcProofs.Opt.FullPassSound.InlineAndTco

/-! # Wave 3.6v: Multi-Function `CallDirect` Inlining & Self-Tail-Call Loop (`tco`) End-to-End Dual-ISA Witnesses

Constructs two zero-`decodeOk`-hypothesis, real-`.beam`-to-emitted-machine-code
end-to-end witnesses routed through the real parameter-free Aeneas-extracted
top-level optimizer `opt.optimize_program_with_stats`:

1. **Part 1 — Multi-Function `CallDirect` Inlining (`inlineBeamBytes`, 132 bytes)**:
   - Decodes a real 2-function `.beam` binary (`m:main/1` calling `m:helper/1` via
     BEAM `call 1 {f, 4}`, `m:helper/1` returning `15`) directly via `beam.decode_module`
     as a closed Lean equality.
   - Composes checked stages of the production `opt.optimize_program_with_stats` on
     `inlineBeforeProg` + `inlineWitness`, proving `stats.inlined = 1#u32`,
     `stats.fell_back = false`, and `inlineAfterProg ≠ inlineBeforeProg`
     (`CallDirect` eliminated and collapsed into `ConstSmall 3 15; Return [3]`).
   - Lowers to real emitted AArch64 (`encode.aarch64.emit_ops`, 4 bytes) and x86-64
     (`encode.x86_64.emit_ops`, 5 bytes) machine code with `ObservableTraceRefines`,
     `VisiblePrefix`, `PreemptionCertificate`, and active `x27`/`r14` preemption bounds.

2. **Part 2 — Self-Tail-Call Loop `tco` (`tcoBeamBytes`, 108 bytes)**:
   - Decodes a real self-tail-recursive `.beam` binary (`m:loop/1` executing BEAM
     `call_only 1 {f, 2}`) directly via `beam.decode_module` as a closed Lean equality.
   - Composes checked stages of the production `opt.optimize_program_with_stats` on
     `tcoBeforeProg` + `emptyProgramWitness`, proving `stats.tco_loops = 1#u32`,
     `stats.fell_back = false`, and `tcoAfterProg ≠ tcoBeforeProg`
     (`TailCallDirect 0 [0]` rewritten into a self-loop `b0 -> b1(RedsCheck 1) -> b1`).
   - Lowers to real emitted AArch64 (`loopA64Ops`, 12 bytes) and x86-64 (`loopX86Ops`,
     15 bytes) reduction-checking loop machine code, proving genuine `Event.evYield`,
     non-trivial diverging infinite trace equivalence (`VisiblePrefix`), and active
     `x27`/`r14` soft-realtime preemption bounds. -/

/-! ## Common Helpers -/

/-- General `ForwardRewrite.Refines` helper when source `p` terminates in `kp` steps
with observable trace `[.evReturn x]` (possibly after scheduler yields), and every fuel
value on target `q` either stays in-flight with zero observable events or terminates
with observable trace `[.evReturn x]`. -/
private theorem refines_of_observable_return {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal} {kp : Nat} {trP : Trace}
    (hPdone : TracedStep.run (FullSsa.step runtime p) kp s = (trP, some (.inl (.returned x))))
    (hPerase : eraseRuntimeEvents trP = [.evReturn x])
    (hQcases : ∀ fuel,
      (∃ trQ u, TracedStep.run (FullSsa.step runtime q) fuel t = (trQ, some (.inr u)) ∧
        eraseRuntimeEvents trQ = []) ∨
      (∃ trQ, TracedStep.run (FullSsa.step runtime q) fuel t = (trQ, some (.inl (.returned x))) ∧
        eraseRuntimeEvents trQ = [.evReturn x])) :
    ForwardRewrite.Refines runtime p q s t := by
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hQcases fuel with ⟨trQ, u, h, her⟩ | ⟨trQ, h, her⟩
    · rw [h, her]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h, her]
      exact ⟨trP, ⟨kp, by simpa using congrArg Prod.fst hPdone⟩, hPerase⟩
  · intro fuel trace final hfin
    rcases hQcases fuel with ⟨trQ, u, h, _⟩ | ⟨trQ, h, her⟩
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨kp, trP, hPdone, by rw [hPerase, her]⟩

private theorem eraseRuntimeEvents_charge_nil {slice budget cost : Nat} {tr : Trace} {reds' : Nat}
    (h : Spec.charge slice budget cost = (tr, reds')) : eraseRuntimeEvents tr = [] := by
  unfold Spec.charge at h
  split at h <;> cases h <;> rfl

private theorem eraseYields_charge_nil {World : Type} (runtime : Runtime World) (st : State World) :
    eraseYields (st.charge runtime 1).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

private def w6vSingleReturnAbi {Machine : Type} (done : Machine → Prop) (v : FullVal) :
    EventABI Machine Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s val => done s ∧ val = v
    otherEvent := fun _ _ _ _ _ => False }

private def w6vEmptyAbi {Machine : Type} (World : Type) : EventABI Machine World where
  definingModule := fun _ => 25
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False

private def w6vLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def w6vPositiveCosts : Nat → Option Nat := fun _ => some 1

private def inlineRuntime : Runtime Unit :=
  { identityRuntime with atoms := { erlang := 28, loadNif := 29 } }

private def tcoRuntime : Runtime Unit :=
  { identityRuntime with atoms := { erlang := 27, loadNif := 28 } }

/-! ## Section 1: Part 1 — Multi-Function `CallDirect` Inlining Dual-ISA Witness -/

def inlineFullBeam : FullBeam.Program :=
  (projectModule inlineLinkage inlineBeamModule []).get (by rfl)

theorem inlineBeamModule_representable :
    DecodedModuleRefines inlineLinkage inlineBeamModule inlineFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule inlineLinkage inlineBeamModule literals)) = ok (some inlineFullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

def inlineFullSsa : FullSsa.Program := compile inlineFullBeam

theorem inlineBeamBytes_decodeToFullSsa :
    decodeToFullSsa inlineLinkage inlineBeamBytes = ok (.Ok (some inlineFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨inlineBeamModule, inlineBeamBytes_decode, inlineBeamModule_representable⟩

def inlineBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program inlineBeforeProg (fun _ _ _ => .undefined)).get (by rfl)

theorem inlineBeforeProg_lower :
    CoreToFullSsa.program inlineBeforeProg (fun _ _ _ => .undefined) = some inlineBeforeFullSsa :=
  (Option.some_get _).symm

def inlineAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program inlineAfterProg (fun _ _ _ => .undefined)).get (by rfl)

theorem inlineAfterProg_lower :
    CoreToFullSsa.program inlineAfterProg (fun _ _ _ => .undefined) = some inlineAfterFullSsa :=
  (Option.some_get _).symm

private theorem inlineFullBeam_exports (m n a : Nat) :
    inlineFullBeam.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined := by
  change (if m = 25 then
      match Array.findSome? (fun x => match x with | (key, pc) => if key = (n, a) then some pc else none)
        #[((26, 1), 2)] with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
  by_cases hm : m = 25
  · subst hm
    by_cases hn : n = 26
    · subst hn
      by_cases ha : a = 1
      · subst ha; rfl
      · simp [Array.findSome?, ha]
    · simp [Array.findSome?, hn]
  · simp [hm]

private theorem inlineFullSsa_exports_eq (m n a : Nat) :
    inlineFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined :=
  inlineFullBeam_exports m n a

private theorem inlineBeforeFullSsa_exports_eq (m n a : Nat) :
    inlineBeforeFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem inlineAfterFullSsa_exports_eq (m n a : Nat) :
    inlineAfterFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem inlineFullSsa_funs_eq : inlineFullSsa.funs = fun _ _ => none := by
  funext m i
  change (if m = 25 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
  split <;> rfl

private theorem inlineBeforeFullSsa_funs_eq : inlineBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [inlineMainBeforeFn, inlineHelperFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [inlineMainBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [inlineMainBeforeFn, inlineHelperFn][1]?
        if f.id.val ≠ 1 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [inlineHelperFn, hm]
  · rfl

private theorem inlineAfterFullSsa_funs_eq : inlineAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [inlineMainAfterFn, inlineHelperFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [inlineMainAfterFn, inlineMainBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [inlineMainAfterFn, inlineHelperFn][1]?
        if f.id.val ≠ 1 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [inlineHelperFn, hm]
  · rfl

/-- Executing the decoded 2-function `inlineFullSsa` from `m:main/1` entry `(25, 2)`
calls `m:helper/1` at `(25, 7)`, moves `15`, returns to `(25, 4)`, and finishes
returning `.int 15` in 6 steps (with at most one scheduler yield on the local call). -/
private theorem inlineFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    ∃ trCall s1 s2 s3 s4 s5,
      eraseRuntimeEvents trCall = [] ∧
      FullSsa.step runtime inlineFullSsa (State.initial ⟨25, 2⟩ process [arg]) = .next [] s1 ∧
      FullSsa.step runtime inlineFullSsa s1 = .next trCall s2 ∧
      FullSsa.step runtime inlineFullSsa s2 = .next [] s3 ∧
      FullSsa.step runtime inlineFullSsa s3 = .next [] s4 ∧
      FullSsa.step runtime inlineFullSsa s4 = .next [] s5 ∧
      FullSsa.step runtime inlineFullSsa s5 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  let s0 := State.initial ⟨25, 2⟩ process [arg]
  let s1 := s0.atPc 3
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
  have heraseCall : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
  let s1c : State World := { s1 with process := { s1.process with reds := reds' } }
  let savedCont : FullMachine.Continuation := ⟨s1c.advance.frame, 0, none, none⟩
  let s2 : State World := ⟨⟨⟨25, 7⟩, fun reg => ([arg] : List FullVal)[reg]?, [], none⟩, [savedCont], s1c.process⟩
  let s3 : State World := s2.atPc 8
  let s4 : State World := (s3.withRegs (s3.frame.regs.write 0 (.int 15))).atPc 9
  let s5 : State World := ⟨{ savedCont.frame with regs := savedCont.frame.regs.write 0 (.int 15) }, [], s4.process⟩
  refine ⟨trCall, s1, s2, s3, s4, s5, heraseCall, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb : (inlineFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
    unfold FullSsa.step
    change (match (inlineFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineFullSsa s0 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  · have hb : (inlineFullSsa.blocks 25)[3]? =
        some (.control (.callDirect 7 [.param 1] (.keep 0))) := by cbv
    unfold FullSsa.step
    change (match (inlineFullSsa.blocks 25)[3]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineFullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
      State.currentModule, enterCall, s1, s0, State.initial, State.atPc, hch, s2, s1c, savedCont,
      TracedStep.prepend]
  · have hb : (inlineFullSsa.blocks 25)[7]? = some (.control (.branch 8)) := by cbv
    unfold FullSsa.step
    change (match (inlineFullSsa.blocks 25)[7]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineFullSsa s2 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, jump, s2, s3, State.atPc]
  · have hb : (inlineFullSsa.blocks 25)[8]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [0], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (inlineFullSsa.blocks 25)[8]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineFullSsa s3 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s3, s4, s2, State.withRegs, State.atPc]
  · have hb : (inlineFullSsa.blocks 25)[9]? = some (.control (.ret (.param 1))) := by cbv
    unfold FullSsa.step
    change (match (inlineFullSsa.blocks 25)[9]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineFullSsa s4 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
      RegFile.writeMany, s4, s5, s3, s2, savedCont, State.withRegs, State.atPc, RegFile.write]
  · have hb : (inlineFullSsa.blocks 25)[4]? = some (.control (.ret (.param 1))) := by cbv
    unfold FullSsa.step
    change (match (inlineFullSsa.blocks 25)[4]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineFullSsa s5 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
      s5, RegFile.write]

/-- Executing `inlineBeforeFullSsa` (`CoreToFullSsa.program inlineBeforeProg`) executes
`callDirect 2 [.param 1] (.keepMany [2])`, runs `m:helper/1`, returns `15` into slot 2,
and returns `.int 15` in 4 steps. -/
private theorem inlineBeforeFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    ∃ trCall b1 b2 b3,
      eraseRuntimeEvents trCall = [] ∧
      FullSsa.step runtime inlineBeforeFullSsa (State.initial ⟨25, 0⟩ process [arg]) = .next trCall b1 ∧
      FullSsa.step runtime inlineBeforeFullSsa b1 = .next [] b2 ∧
      FullSsa.step runtime inlineBeforeFullSsa b2 = .next [] b3 ∧
      FullSsa.step runtime inlineBeforeFullSsa b3 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  let b0 := State.initial ⟨25, 0⟩ process [arg]
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
  have heraseCall : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
  let b0c : State World := { b0 with process := { b0.process with reds := reds' } }
  let savedCont : FullMachine.Continuation := ⟨b0c.advance.frame, 0, some [2], none⟩
  let b1 : State World := ⟨⟨⟨25, 2⟩, fun reg => ([arg] : List FullVal)[reg]?, [], none⟩, [savedCont], b0c.process⟩
  let b2 : State World := (b1.withRegs (b1.frame.regs.write 2 (.int 15))).atPc 3
  let b3 : State World := ⟨{ savedCont.frame with regs := savedCont.frame.regs.write 2 (.int 15) }, [], b2.process⟩
  refine ⟨trCall, b1, b2, b3, heraseCall, ?_, ?_, ?_, ?_⟩
  · have hb : (inlineBeforeFullSsa.blocks 25)[0]? =
        some (.control (.callDirect 2 [.param 1] (.keepMany [2]))) := rfl
    unfold FullSsa.step
    change (match (inlineBeforeFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineBeforeFullSsa b0 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
      State.currentModule, enterCall, b0, State.initial, hch, b1, b0c, savedCont, TracedStep.prepend]
  · have hb : (inlineBeforeFullSsa.blocks 25)[2]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (inlineBeforeFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineBeforeFullSsa b1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, b1, b2, State.withRegs, State.atPc]
  · have hb : (inlineBeforeFullSsa.blocks 25)[3]? = some (.control (.retMany [.param 3])) := rfl
    unfold FullSsa.step
    change (match (inlineBeforeFullSsa.blocks 25)[3]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineBeforeFullSsa b2 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
      RegFile.writeMany, b2, b3, b1, savedCont, State.withRegs, State.atPc, RegFile.write]
  · have hb : (inlineBeforeFullSsa.blocks 25)[1]? = some (.control (.retMany [.param 3])) := rfl
    unfold FullSsa.step
    change (match (inlineBeforeFullSsa.blocks 25)[1]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineBeforeFullSsa b3 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
      b3, savedCont, b0c, b0, State.advance, State.atPc, State.initial, RegFile.write]

/-- Executing `inlineAfterFullSsa` (`CoreToFullSsa.program inlineAfterProg`) returns
`.int 15` in 2 silent steps with zero `callDirect`. -/
private theorem inlineAfterFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (args : List FullVal) :
    ∃ a1,
      FullSsa.step runtime inlineAfterFullSsa (State.initial ⟨25, 0⟩ process args) = .next [] a1 ∧
      FullSsa.step runtime inlineAfterFullSsa a1 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  let a0 := State.initial ⟨25, 0⟩ process args
  let a1 := (a0.withRegs (a0.frame.regs.write 4 (.int 15))).atPc 1
  refine ⟨a1, ?_, ?_⟩
  · have hb : (inlineAfterFullSsa.blocks 25)[0]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [4], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (inlineAfterFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineAfterFullSsa a0 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, a0, a1, State.initial, State.withRegs, State.atPc]
  · have hb : (inlineAfterFullSsa.blocks 25)[1]? = some (.control (.retMany [.param 5])) := rfl
    unfold FullSsa.step
    change (match (inlineAfterFullSsa.blocks 25)[1]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime inlineAfterFullSsa a1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
      a1, a0, State.initial, State.withRegs, State.atPc, RegFile.write]

/-- Stage 1 (Inlining): bridge decoded 2-function `inlineFullSsa` (`inlineBeamBytes`)
to `inlineBeforeFullSsa` (`CoreToFullSsa.program inlineBeforeProg`). -/
theorem inlinePreStage :
    ProductionOptStage (fun _ => True) inlineFullSsa inlineBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, inlineFullSsa_exports_eq, inlineBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
        · simp [h]; split <;> rfl
        · simp [h]
      signatures := by simp [inlineFullSsa_funs_eq, inlineBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, inlineFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, inlineBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              obtain ⟨trS, s1, s2, s3, s4, s5, herS, hS0, hS1, hS2, hS3, hS4, hS5⟩ :=
                inlineFullSsa_terminates runtime process arg
              obtain ⟨trB, b1, b2, b3, herB, hB0, hB1, hB2, hB3⟩ :=
                inlineBeforeFullSsa_terminates runtime process arg
              refine refines_of_observable_return runtime (x := .int 15) (kp := 6)
                (trP := trS ++ [.evReturn (.int 15)])
                (by simp [TracedStep.run, hS0, hS1, hS2, hS3, hS4, hS5])
                (by rw [eraseRuntimeEvents_append, herS]; rfl) ?_
              intro fuel
              cases fuel with
              | zero => exact Or.inl ⟨[], _, rfl, rfl⟩
              | succ n =>
                cases n with
                | zero => exact Or.inl ⟨trB, b1, by simp [TracedStep.run, hB0], herB⟩
                | succ n =>
                  cases n with
                  | zero => exact Or.inl ⟨trB, b2, by simp [TracedStep.run, hB0, hB1], herB⟩
                  | succ n =>
                    cases n with
                    | zero => exact Or.inl ⟨trB, b3, by simp [TracedStep.run, hB0, hB1, hB2], herB⟩
                    | succ _ =>
                      exact Or.inr ⟨trB ++ [.evReturn (.int 15)],
                        by simp [TracedStep.run, hB0, hB1, hB2, hB3],
                        by rw [eraseRuntimeEvents_append, herB]; rfl⟩
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering inlineBeforeProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, inlineBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        cases hargs : call.args with
        | nil => simp [hargs] at ha
        | cons arg rest =>
          cases rest with
          | cons _ _ => simp [hargs] at ha
          | nil =>
            obtain ⟨_, b1, b2, b3, _, hB0, hB1, hB2, hB3⟩ :=
              inlineBeforeFullSsa_terminates runtime process arg
            intro states events ⟨h0, hstep⟩
            have h1 := hstep 0; rw [h0, hB0] at h1; injection h1 with _ h1s
            have h2 := hstep 1; rw [← h1s, hB1] at h2; injection h2 with _ h2s
            have h3 := hstep 2; rw [← h2s, hB2] at h3; injection h3 with _ h3s
            have h4 := hstep 3; rw [← h3s, hB3] at h4; cases h4
      · simp [h] at ht))

/-- Stage 2 (Inlining): real parameter-free `opt.optimize_program_with_stats`
(`inlineOpt_withStats_eval`, `stats.inlined = 1`, `stats.fell_back = false`)
transforming 2-function `inlineBeforeFullSsa` (`CallDirect`) into inlined `inlineAfterFullSsa`. -/
theorem inlineDriverStage :
    ProductionOptStage (fun _ => True) inlineBeforeFullSsa inlineAfterFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, inlineBeforeFullSsa_exports_eq, inlineAfterFullSsa_exports_eq]
      signatures := by simp [inlineBeforeFullSsa_funs_eq, inlineAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, inlineBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, inlineAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              obtain ⟨trB, b1, b2, b3, herB, hB0, hB1, hB2, hB3⟩ :=
                inlineBeforeFullSsa_terminates runtime process arg
              obtain ⟨a1, hA0, hA1⟩ := inlineAfterFullSsa_terminates runtime process [arg]
              refine refines_of_observable_return runtime (x := .int 15) (kp := 4)
                (trP := trB ++ [.evReturn (.int 15)])
                (by simp [TracedStep.run, hB0, hB1, hB2, hB3])
                (by rw [eraseRuntimeEvents_append, herB]; rfl) ?_
              intro fuel
              cases fuel with
              | zero => exact Or.inl ⟨[], _, rfl, rfl⟩
              | succ n =>
                cases n with
                | zero => exact Or.inl ⟨[], a1, by simp [TracedStep.run, hA0], rfl⟩
                | succ _ =>
                  exact Or.inr ⟨[.evReturn (.int 15)], by simp [TracedStep.run, hA0, hA1], rfl⟩
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering inlineAfterProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, inlineAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        obtain ⟨a1, hA0, hA1⟩ := inlineAfterFullSsa_terminates runtime process call.args
        intro states events ⟨h0, hstep⟩
        have h1 := hstep 0; rw [h0, hA0] at h1; injection h1 with _ h1s
        have h2 := hstep 1; rw [← h1s, hA1] at h2; cases h2
      · simp [h] at ht))

/-- Complete 2-stage production pipeline for the multi-function `CallDirect` inlining witness. -/
theorem inlinePipeline :
    ProductionPipeline (fun _ => True) inlineFullSsa inlineAfterFullSsa :=
  ProductionPipeline.cons inlinePreStage (ProductionPipeline.cons inlineDriverStage (ProductionPipeline.nil _))

private def inlineCall : ExportedCall := ⟨25, 26, [.int 42]⟩

private def inlineAfterS1 : State Unit :=
  let s0 := State.initial ⟨25, 0⟩ loopProcess [.int 42]
  (s0.withRegs (s0.frame.regs.write 4 (.int 15))).atPc 1

private theorem inlineAfter_step0 :
    Sim.SsaToMach.FullTrace.step inlineRuntime (optimizePrograms [] inlineAfterFullSsa) w6vLayout
      (State.initial ⟨25, 0⟩ loopProcess [.int 42]) = .next [] inlineAfterS1 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (inlineAfterFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [4], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (inlineAfterFullSsa.blocks 25)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec inlineRuntime inlineAfterFullSsa (State.initial ⟨25, 0⟩ loopProcess [.int 42]) b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, inlineAfterS1, State.initial, State.withRegs, State.atPc]

private theorem inlineAfter_step1 :
    Sim.SsaToMach.FullTrace.step inlineRuntime (optimizePrograms [] inlineAfterFullSsa) w6vLayout
      inlineAfterS1 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (inlineAfterFullSsa.blocks 25)[1]? = some (.control (.retMany [.param 5])) := rfl
  unfold FullSsa.step
  change (match (inlineAfterFullSsa.blocks 25)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec inlineRuntime inlineAfterFullSsa inlineAfterS1 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
    inlineAfterS1, State.initial, State.withRegs, State.atPc, RegFile.write]

private theorem inlineMachOps_frag_a64 :
    ∀ (i : Nat) (op : mach.MachOp), inlineMachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  cases i with
  | zero =>
    cases Option.some.inj h.symm
    simp [Sim.FragA64, Sim.A64Reg]
  | succ _ => simp [inlineMachOps] at h

private theorem inlineMachOps_frag_x86 :
    ∀ (i : Nat) (op : mach.MachOp), inlineMachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  cases i with
  | zero =>
    cases Option.some.inj h.symm
    simp [Sim.FragX86]
  | succ _ => simp [inlineMachOps] at h

private theorem inlineMachOps_labels : Sim.LocalLabels inlineMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt inlineMachOps.val l i := by
    intro i l h
    cases i with
    | zero => cases h
    | succ _ => simp [Sim.LabelAt, inlineMachOps] at h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  cases i with
  | zero => cases cc <;> cases h
  | succ _ => simp [inlineMachOps] at h

private def inlineMachS1 : Sim.MState := (Sim.EndToEnd.exampleMachine.set 0 15).adv

private def inlineMachSelection :
    ChargingMachOpSelection inlineMachOps.val inlineRuntime
      (Sim.SsaToMach.FullTrace.step inlineRuntime (optimizePrograms [] inlineAfterFullSsa) w6vLayout) where
  represents src s :=
    (src = State.initial ⟨25, 0⟩ loopProcess [.int 42] ∧ s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = inlineAfterS1 ∧ s.1.pc = 1 ∧ s.1.regs 0 = 15 ∧ s.2 = ())
  group s tr t :=
    s.1 = Sim.EndToEnd.exampleMachine ∧ t.1 = inlineMachS1 ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 1 ∧ s.1.regs 0 = 15 ∧ s.2 = () ∧
      tr = [.evReturn (.int 15)] ∧ final = .returned (.int 15)
  groupWorld _ _ _ h := by
    obtain ⟨_, _, hw, hw', _⟩ := h
    exact hw.trans hw'.symm
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 15, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨_, hpc, _, _⟩
    · exact ⟨inlineAfterS1, [], inlineAfter_step0,
        Or.inr ⟨rfl, by rw [ht]; rfl, by rw [ht]; decide, hw'⟩, rfl⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨_, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · exact ⟨[.evReturn (.int 15)], inlineAfter_step1, rfl⟩

/-- Complete Part 1 end-to-end AArch64 witness (zero `decodeOk` hypotheses):
decodes real 132-byte 2-function `.beam` binary `inlineBeamBytes` via `beam.decode_module`,
runs real parameter-free `opt.optimize_program_with_stats` (`stats.inlined = 1`,
`stats.fell_back = false`, `inlineAfterProg ≠ inlineBeforeProg`), emits real 4-byte
AArch64 machine code `inlineA64Bytes` via `encode.aarch64.emit_ops`, and proves
`cpu.x 0 = 15`, `ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`,
and the active AArch64 `x27` preemption step bound. -/
theorem example_inline_call_direct_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6vSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 15) (.int 15)
    opt.optimize_program_with_stats inlineBeforeProg inlineWitness =
      ok (core.result.Result.Ok (inlineAfterProg, inlineExpectedStats)) ∧
    inlineExpectedStats.inlined = 1#u32 ∧
    inlineExpectedStats.fell_back = false ∧
    inlineAfterProg ≠ inlineBeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi inlineRuntime (a64RedsBackend e.buf.val)
          w6vPositiveCosts
          (Sim.SsaToMach.FullTrace.step inlineRuntime
            (optimizePrograms [] inlineAfterFullSsa) w6vLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 inlineMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = inlineA64Bytes ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending inlineMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS inlineMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram inlineLinkage inlineBeamBytes original ∧
      inlineCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces inlineLinkage inlineBeamBytes inlineRuntime
          (State.initial sourceEntry loopProcess inlineCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite inlineLinkage inlineBeamBytes inlineRuntime
            (State.initial sourceEntry loopProcess inlineCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep inlineRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep inlineRuntime
          (optimizePrograms [] inlineAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6vPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine w6vPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) w6vPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  refine ⟨inlineOpt_withStats_eval, rfl, rfl, inlineAfterProg_ne_inlineBeforeProg, ?_⟩
  obtain ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_a64_charging
      inlinePipeline [] inlineLinkage inlineBeamBytes inlineRuntime trivial
      inlineBeamModule inlineBeamBytes_decode ⟨inlineFullBeam, inlineBeamModule_representable⟩
      inlineBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ inlineMachOps 0#u32 0#usize 0#u32
      inlineMachOps_frag_a64 inlineMachOps_labels
      (by simp [inlineMachOps]; scalar_tac) (by decide)
      (w6vSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 15) (.int 15))
      w6vPositiveCosts w6vLayout inlineCall loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [inlineCall, List.mem_singleton] at hv; subst hv; exact .int 42)
      (by simp [ExportedCall.entry, optimizePrograms, inlineAfterFullSsa_exports_eq, inlineCall, CallRep.accepts])
      inlineMachSelection Sim.EndToEnd.exampleMachine rfl rfl
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun addr pending m₀ m₁ m₂ cpu tr w₁ w₂ hp0 hpend hm₀ hm₁ hgrp src hrep => by
        obtain ⟨hs, _, hw1, _, _⟩ := hgrp
        dsimp at hs
        rcases hrep with ⟨rfl, _, _, _⟩ | ⟨_, hpc0, hreg0, _⟩
        · exact Or.inl ⟨rfl, by rw [hs]; rfl, by rw [hs]; rfl, hw1⟩
        · exfalso
          have hpend1 : pending 1 = none := hpend
          have hr0 : cpu.x 0 = 15#64 := by
            have h := hm₀.2; rw [hpc0, hpend1] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg0
          have hr1 : cpu.x 0 = 0#64 := by
            have h := hm₁.2; rw [hs] at h
            have hpc1 : Sim.EndToEnd.exampleMachine.pc = 0 := rfl
            rw [hpc1, hp0] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans rfl
          rw [hr0] at hr1; cases hr1)
      (fun addr pending m₀ m₁ cpu tr final w hp0 hpend hm₀ hm₁ hstop src hrep => by
        obtain ⟨hpc1, hreg1, hw, _, _⟩ := hstop
        rcases hrep with ⟨rfl, hpc0, hreg0, _⟩ | ⟨rfl, _, _, _⟩
        · exfalso
          have hpend1 : pending 1 = none := hpend
          have hr0 : cpu.x 0 = 0#64 := by
            have h := hm₀.2; rw [hpc0, hp0] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg0
          have hr1 : cpu.x 0 = 15#64 := by
            have h := hm₁.2; rw [hpc1, hpend1] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg1
          rw [hr0] at hr1; cases hr1
        · exact Or.inr ⟨rfl, hpc1, hreg1, hw⟩)
      (fun addr pending m cpu w v hpend hm hstop => by
        obtain ⟨hpc, hreg, _, htr, _⟩ := hstop
        injection htr with hv
        injection hv with hv'
        subst hv'
        have hp : pending m.pc = none := by rw [hpc]; exact hpend
        have hregs := hm.2
        rw [hp] at hregs
        exact ⟨(hregs.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)
  have heBuf : e.buf.val = inlineA64Bytes := by
    have h := inlineA64_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = inlineA64Bytes).2
  exact ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, heBuf, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-- Complete Part 1 end-to-end x86-64 witness (zero `decodeOk` hypotheses):
symmetric x86-64 theorem emitting real 5-byte machine code `inlineX86Bytes` via
`encode.x86_64.emit_ops` with `cpu.r 0 = 15` and active `r14` preemption step bound. -/
theorem example_inline_call_direct_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6vSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 15) (.int 15)
    opt.optimize_program_with_stats inlineBeforeProg inlineWitness =
      ok (core.result.Result.Ok (inlineAfterProg, inlineExpectedStats)) ∧
    inlineExpectedStats.inlined = 1#u32 ∧
    inlineExpectedStats.fell_back = false ∧
    inlineAfterProg ≠ inlineBeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi inlineRuntime (x86RedsBackend e.buf.val)
          w6vPositiveCosts
          (Sim.SsaToMach.FullTrace.step inlineRuntime
            (optimizePrograms [] inlineAfterFullSsa) w6vLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 inlineMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = inlineX86Bytes ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS inlineMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram inlineLinkage inlineBeamBytes original ∧
      inlineCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces inlineLinkage inlineBeamBytes inlineRuntime
          (State.initial sourceEntry loopProcess inlineCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite inlineLinkage inlineBeamBytes inlineRuntime
            (State.initial sourceEntry loopProcess inlineCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep inlineRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep inlineRuntime
          (optimizePrograms [] inlineAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6vPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine w6vPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) w6vPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  refine ⟨inlineOpt_withStats_eval, rfl, rfl, inlineAfterProg_ne_inlineBeforeProg, ?_⟩
  obtain ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_x86_charging
      inlinePipeline [] inlineLinkage inlineBeamBytes inlineRuntime trivial
      inlineBeamModule inlineBeamBytes_decode ⟨inlineFullBeam, inlineBeamModule_representable⟩
      inlineBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ inlineMachOps 0#u32 0#usize 0#u32
      inlineMachOps_frag_x86 inlineMachOps_labels
      (by simp [inlineMachOps]; scalar_tac) (by decide)
      (w6vSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 15) (.int 15))
      w6vPositiveCosts w6vLayout inlineCall loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [inlineCall, List.mem_singleton] at hv; subst hv; exact .int 42)
      (by simp [ExportedCall.entry, optimizePrograms, inlineAfterFullSsa_exports_eq, inlineCall, CallRep.accepts])
      inlineMachSelection Sim.EndToEnd.exampleMachine rfl
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun addr m₀ m₁ m₂ cpu tr w₁ w₂ hm₀ hm₁ hgrp src hrep => by
        obtain ⟨hs, _, hw1, _, _⟩ := hgrp
        dsimp at hs
        rcases hrep with ⟨rfl, _, _, _⟩ | ⟨_, _, hreg0, _⟩
        · exact Or.inl ⟨rfl, by rw [hs]; rfl, by rw [hs]; rfl, hw1⟩
        · exfalso
          have hr0 : cpu.r 0 = 15#64 := (hm₀.2.regs 0 (by decide)).trans hreg0
          have hr1 : cpu.r 0 = 0#64 := (hm₁.2.regs 0 (by decide)).trans (by rw [hs]; rfl)
          rw [hr0] at hr1; cases hr1)
      (fun addr m₀ m₁ cpu tr final w hm₀ hm₁ hstop src hrep => by
        obtain ⟨hpc1, hreg1, hw, _, _⟩ := hstop
        rcases hrep with ⟨rfl, _, hreg0, _⟩ | ⟨rfl, _, _, _⟩
        · exfalso
          have hr0 : cpu.r 0 = 0#64 := (hm₀.2.regs 0 (by decide)).trans hreg0
          have hr1 : cpu.r 0 = 15#64 := (hm₁.2.regs 0 (by decide)).trans hreg1
          rw [hr0] at hr1; cases hr1
        · exact Or.inr ⟨rfl, hpc1, hreg1, hw⟩)
      (fun addr m cpu w v hm hstop => by
        obtain ⟨_, hreg, _, htr, _⟩ := hstop
        injection htr with hv
        injection hv with hv'
        subst hv'
        exact ⟨(hm.2.regs 0 (by decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)
  have heBuf : e.buf.val = inlineX86Bytes := by
    have h := inlineX86_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = inlineX86Bytes).2
  exact ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, heBuf, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-! ## Section 2: Part 2 — Self-Tail-Call Loop (`tco`) Dual-ISA Witness with Active `Event.evYield` -/

def tcoFullBeam : FullBeam.Program :=
  (projectModule tcoLinkage tcoBeamModule []).get (by rfl)

theorem tcoBeamModule_representable :
    DecodedModuleRefines tcoLinkage tcoBeamModule tcoFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule tcoLinkage tcoBeamModule literals)) = ok (some tcoFullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

def tcoFullSsa : FullSsa.Program := compile tcoFullBeam

theorem tcoBeamBytes_decodeToFullSsa :
    decodeToFullSsa tcoLinkage tcoBeamBytes = ok (.Ok (some tcoFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨tcoBeamModule, tcoBeamBytes_decode, tcoBeamModule_representable⟩

def tcoBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program tcoBeforeProg (fun _ _ _ => .undefined)).get (by rfl)

theorem tcoBeforeProg_lower :
    CoreToFullSsa.program tcoBeforeProg (fun _ _ _ => .undefined) = some tcoBeforeFullSsa :=
  (Option.some_get _).symm

def tcoAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program tcoAfterProg (fun _ _ _ => .undefined)).get (by rfl)

theorem tcoAfterProg_lower :
    CoreToFullSsa.program tcoAfterProg (fun _ _ _ => .undefined) = some tcoAfterFullSsa :=
  (Option.some_get _).symm

private theorem tcoFullBeam_exports (m n a : Nat) :
    tcoFullBeam.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined := by
  change (if m = 25 then
      match Array.findSome? (fun x => match x with | (key, pc) => if key = (n, a) then some pc else none)
        #[((26, 1), 2)] with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
  by_cases hm : m = 25
  · subst hm
    by_cases hn : n = 26
    · subst hn
      by_cases ha : a = 1
      · subst ha; rfl
      · simp [Array.findSome?, ha]
    · simp [Array.findSome?, hn]
  · simp [hm]

private theorem tcoFullSsa_exports_eq (m n a : Nat) :
    tcoFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined :=
  tcoFullBeam_exports m n a

private theorem tcoBeforeFullSsa_exports_eq (m n a : Nat) :
    tcoBeforeFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem tcoAfterFullSsa_exports_eq (m n a : Nat) :
    tcoAfterFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem tcoFullSsa_funs_eq : tcoFullSsa.funs = fun _ _ => none := by
  funext m i
  change (if m = 25 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
  split <;> rfl

private theorem tcoBeforeFullSsa_funs_eq : tcoBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [tcoBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [tcoBeforeFn, hm]
  · rfl

private theorem tcoAfterFullSsa_funs_eq : tcoAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [tcoAfterFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [tcoAfterFn, tcoBeforeFn, hm]
  · rfl

private theorem tcoFullSsa_step2 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 2) :
    FullSsa.step runtime tcoFullSsa st = .next [] (st.atPc 3) := by
  have hb : (tcoFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 2 from hpc, hb]
  simp [FullSsa.exec, FullSsa.execTerm, jump, hpc, State.atPc]

private theorem tcoFullSsa_step3 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 3)
    (hreg0 : ∃ v, st.frame.regs 0 = some v) :
    ∃ st', FullSsa.step runtime tcoFullSsa st = .next (st.charge runtime 1).1 st' ∧
      st'.currentModule = 25 ∧ st'.frame.point.pc = 2 ∧ (∃ v, st'.frame.regs 0 = some v) := by
  obtain ⟨v, hv⟩ := hreg0
  have hb : (tcoFullSsa.blocks 25)[3]? =
      some (.control (.callDirect 2 [.param 1] .tail)) := by cbv
  let st' : State World := ⟨⟨⟨25, 2⟩, fun reg => ([v] : List FullVal)[reg]?, [], none⟩, st.stack, (st.charge runtime 1).2.process⟩
  refine ⟨st', ?_, rfl, rfl, ⟨v, rfl⟩⟩
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 3 from hpc, hb]
  rcases hch : st.charge runtime 1 with ⟨tr, next⟩
  have hmod : next.currentModule = 25 := by
    simp [State.charge] at hch; rcases hch with ⟨_, rfl⟩; exact hm
  have hstk : next.stack = st.stack := by
    simp [State.charge] at hch; rcases hch with ⟨_, rfl⟩; rfl
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, hv, callLocal, hch, enterCall,
    TracedStep.prepend, hmod, hstk, st']

private theorem tcoBeforeFullSsa_step0 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 0) :
    FullSsa.step runtime tcoBeforeFullSsa st = .next (st.charge runtime 1).1 ((st.charge runtime 1).2.atPc 1) := by
  have hb : (tcoBeforeFullSsa.blocks 25)[0]? = some (.control (.checkReductions 1)) := rfl
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 0 from hpc, hb]
  simp [FullSsa.exec, FullSsa.execTerm, State.advance, State.atPc, State.charge, hpc]

private theorem tcoBeforeFullSsa_step1 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 1)
    (hreg0 : ∃ v, st.frame.regs 0 = some v) :
    ∃ st', FullSsa.step runtime tcoBeforeFullSsa st = .next (st.charge runtime 1).1 st' ∧
      st'.currentModule = 25 ∧ st'.frame.point.pc = 0 ∧ (∃ v, st'.frame.regs 0 = some v) := by
  obtain ⟨v, hv⟩ := hreg0
  have hb : (tcoBeforeFullSsa.blocks 25)[1]? =
      some (.control (.callDirect 0 [.param 1] .tail)) := rfl
  let st' : State World := ⟨⟨⟨25, 0⟩, fun reg => ([v] : List FullVal)[reg]?, [], none⟩, st.stack, (st.charge runtime 1).2.process⟩
  refine ⟨st', ?_, rfl, rfl, ⟨v, rfl⟩⟩
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 1 from hpc, hb]
  rcases hch : st.charge runtime 1 with ⟨tr, next⟩
  have hmod : next.currentModule = 25 := by
    simp [State.charge] at hch; rcases hch with ⟨_, rfl⟩; exact hm
  have hstk : next.stack = st.stack := by
    simp [State.charge] at hch; rcases hch with ⟨_, rfl⟩; rfl
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, hv, callLocal, hch, enterCall,
    TracedStep.prepend, hmod, hstk, st']

private theorem tcoAfterFullSsa_step0 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 0) :
    FullSsa.step runtime tcoAfterFullSsa st = .next [] (st.atPc 1) := by
  have hb : (tcoAfterFullSsa.blocks 25)[0]? =
      some (.control (.condBr (.constant (.bool true)) { target := 1 } { target := 1 })) := rfl
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 0 from hpc, hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge,
    State.withRegs, jump, hpc, State.atPc]

private theorem tcoAfterFullSsa_step1 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 1) :
    FullSsa.step runtime tcoAfterFullSsa st = .next (st.charge runtime 1).1 ((st.charge runtime 1).2.atPc 2) := by
  have hb : (tcoAfterFullSsa.blocks 25)[1]? = some (.control (.checkReductions 1)) := rfl
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 1 from hpc, hb]
  simp [FullSsa.exec, FullSsa.execTerm, State.advance, State.atPc, State.charge, hpc]

private theorem tcoAfterFullSsa_step2 {World : Type} (runtime : Runtime World) (st : State World)
    (hm : st.currentModule = 25) (hpc : st.frame.point.pc = 2) :
    FullSsa.step runtime tcoAfterFullSsa st = .next (st.charge runtime 1).1 ((st.charge runtime 1).2.atPc 1) := by
  have hb : (tcoAfterFullSsa.blocks 25)[2]? =
      some (.control (.condBr (.constant (.bool true)) { target := 1 } { target := 1 })) := rfl
  unfold FullSsa.step
  rw [show st.currentModule = 25 from hm, show st.frame.point.pc = 2 from hpc, hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge,
    State.withRegs, jump, hpc, State.atPc]

/-- Generic infinite-loop helper: if every step from an invariant predicate `Inv`
takes `.next tr st'` with `eraseRuntimeEvents tr = []` and preserves `Inv st'`,
then `TracedStep.run` never terminates and always has `eraseRuntimeEvents = []`,
and there exists an infinite run with all `eraseRuntimeEvents = []`. -/
private theorem silent_loop_run {World : Type} (step : State World → TracedStep (State World))
    (Inv : State World → Prop)
    (hstep : ∀ st, Inv st → ∃ tr st', step st = .next tr st' ∧ eraseRuntimeEvents tr = [] ∧ Inv st') :
    ∀ fuel st, Inv st →
      eraseRuntimeEvents (TracedStep.run step fuel st).1 = [] ∧
      (∀ fin, (TracedStep.run step fuel st).2 ≠ some (.inl fin)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _; exact ⟨rfl, fun _ h => by simp [TracedStep.run] at h⟩
  | succ k ih =>
    intro st hinv
    obtain ⟨tr, st', hs, her, hinv'⟩ := hstep st hinv
    obtain ⟨h1, h2⟩ := ih st' hinv'
    refine ⟨?_, ?_⟩
    · simp only [TracedStep.run, hs, eraseRuntimeEvents_append, her, List.nil_append]; exact h1
    · intro fin; simp only [TracedStep.run, hs]; exact h2 fin

private theorem silent_loop_infinite {World : Type} (step : State World → TracedStep (State World))
    (Inv : State World → Prop)
    (hstep : ∀ st, Inv st → ∃ tr st', step st = .next tr st' ∧ eraseRuntimeEvents tr = [] ∧ Inv st')
    {s0 : State World} (h0 : Inv s0) :
    ∃ (states : Nat → State World) (events : Nat → Trace),
      states 0 = s0 ∧
      (∀ n, step (states n) = .next (events n) (states (n + 1))) ∧
      (∀ n, eraseRuntimeEvents (events n) = []) := by
  have hnext : ∀ p : { st : State World // Inv st },
      ∃ (tr : Trace) (q : { st : State World // Inv st }),
        step p.1 = .next tr q.1 ∧ eraseRuntimeEvents tr = [] := by
    intro ⟨st, hinv⟩
    obtain ⟨tr, st', hs, her, hinv'⟩ := hstep st hinv
    exact ⟨tr, ⟨st', hinv'⟩, hs, her⟩
  choose trOf nextOf hstepOf herOf using hnext
  let seq : Nat → { st : State World // Inv st } := Nat.rec ⟨s0, h0⟩ (fun _ cur => nextOf cur)
  refine ⟨fun n => (seq n).1, fun n => trOf (seq n), rfl, ?_, ?_⟩
  · intro n; exact hstepOf (seq n)
  · intro n; exact herOf (seq n)

private theorem visiblePrefix_eq_nil_of_all_empty {events : Nat → Trace}
    (hall : ∀ n, eraseRuntimeEvents (events n) = []) (visible : Trace) :
    VisiblePrefix events visible ↔ visible = [] := by
  have hacc : ∀ n, eraseRuntimeEvents (accumulated events n) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [accumulated, eraseRuntimeEvents_append, ih, hall k, List.nil_append]
  constructor
  · rintro ⟨n, suffix, h⟩
    rw [hacc n] at h
    cases visible with
    | nil => rfl
    | cons _ _ => simp at h
  · rintro rfl; exact ⟨0, [], rfl⟩

/-- Stage 1 (`tco`): bridge decoded self-tail-call `tcoFullSsa` (`tcoBeamBytes`)
to `tcoBeforeFullSsa` (`CoreToFullSsa.program tcoBeforeProg`) with non-trivial
diverging `InfiniteTraceRefinesAt`. -/
theorem tcoPreStage :
    ProductionOptStage (fun _ => True) tcoFullSsa tcoBeforeFullSsa := by
  let InvSrc : ∀ {World : Type}, State World → Prop := fun st =>
    st.currentModule = 25 ∧ (st.frame.point.pc = 2 ∨ st.frame.point.pc = 3) ∧ (∃ v, st.frame.regs 0 = some v)
  let InvTgt : ∀ {World : Type}, State World → Prop := fun st =>
    st.currentModule = 25 ∧ (st.frame.point.pc = 0 ∨ st.frame.point.pc = 1) ∧ (∃ v, st.frame.regs 0 = some v)
  have hSrcStep : ∀ {World : Type} (runtime : Runtime World) (st : State World), InvSrc st →
      ∃ tr st', FullSsa.step runtime tcoFullSsa st = .next tr st' ∧ eraseRuntimeEvents tr = [] ∧ InvSrc st' := by
    intro World runtime st ⟨hm, hpc, hreg⟩
    rcases hpc with h2 | h3
    · refine ⟨[], st.atPc 3, tcoFullSsa_step2 runtime st hm h2, rfl, hm, Or.inr rfl, hreg⟩
    · obtain ⟨st', hs, hm', h2', hreg'⟩ := tcoFullSsa_step3 runtime st hm h3 hreg
      exact ⟨(st.charge runtime 1).1, st', hs, by simp [State.charge, Spec.charge]; split <;> rfl, hm', Or.inl h2', hreg'⟩
  have hTgtStep : ∀ {World : Type} (runtime : Runtime World) (st : State World), InvTgt st →
      ∃ tr st', FullSsa.step runtime tcoBeforeFullSsa st = .next tr st' ∧ eraseRuntimeEvents tr = [] ∧ InvTgt st' := by
    intro World runtime st ⟨hm, hpc, hreg⟩
    rcases hpc with h0 | h1
    · refine ⟨(st.charge runtime 1).1, (st.charge runtime 1).2.atPc 1,
        tcoBeforeFullSsa_step0 runtime st hm h0, by simp [State.charge, Spec.charge]; split <;> rfl,
        by simp [State.atPc, State.charge]; exact hm, Or.inr rfl, by simpa [State.atPc, State.charge] using hreg⟩
    · obtain ⟨st', hs, hm', h0', hreg'⟩ := tcoBeforeFullSsa_step1 runtime st hm h1 hreg
      exact ⟨(st.charge runtime 1).1, st', hs, by simp [State.charge, Spec.charge]; split <;> rfl, hm', Or.inl h0', hreg'⟩
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, tcoFullSsa_exports_eq, tcoBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
        · simp [h]; split <;> rfl
        · simp [h]
      signatures := by simp [tcoFullSsa_funs_eq, tcoBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, tcoFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, tcoBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          have hreg0 : ∃ v, (State.initial ⟨25, 0⟩ process call.args).frame.regs 0 = some v := by
            cases hargs : call.args with
            | nil => simp [hargs] at ha
            | cons x _ => exact ⟨x, rfl⟩
          constructor
          · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
            obtain ⟨her, _⟩ := silent_loop_run (FullSsa.step runtime tcoBeforeFullSsa) InvTgt (hTgtStep runtime)
              fuel (State.initial ⟨25, 0⟩ process call.args) ⟨rfl, Or.inl rfl, hreg0⟩
            rw [her]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
          · intro fuel trace final hfin
            obtain ⟨_, hnoFin⟩ := silent_loop_run (FullSsa.step runtime tcoBeforeFullSsa) InvTgt (hTgtStep runtime)
              fuel (State.initial ⟨25, 0⟩ process call.args) ⟨rfl, Or.inl rfl, hreg0⟩
            exact (hnoFin final (by rw [hfin])).elim
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering tcoBeforeProg_lower (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, tcoFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, tcoBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          have hreg0 : ∃ v, (State.initial ⟨25, 0⟩ process call.args).frame.regs 0 = some v := by
            cases hargs : call.args with
            | nil => simp [hargs] at ha
            | cons x _ => exact ⟨x, rfl⟩
          intro states events ⟨h0, hsteps⟩
          have hTgtEv : ∀ n, eraseRuntimeEvents (events n) = [] := by
            have hinv : ∀ n, InvTgt (states n) := by
              intro n
              induction n with
              | zero => rw [h0]; exact ⟨rfl, Or.inl rfl, hreg0⟩
              | succ k ih =>
                obtain ⟨tr, st', hs', _, hinv'⟩ := hTgtStep runtime (states k) ih
                have hk := hsteps k; rw [hs'] at hk; injection hk with _ hst; rw [← hst]; exact hinv'
            intro n
            obtain ⟨tr, st', hs', her, _⟩ := hTgtStep runtime (states n) (hinv n)
            have hn := hsteps n; rw [hs'] at hn; injection hn with htr _; rw [← htr]; exact her
          obtain ⟨srcStates, srcEvents, hsrc0, hsrcStep, hsrcEv⟩ :=
            silent_loop_infinite (FullSsa.step runtime tcoFullSsa) InvSrc (hSrcStep runtime)
              (s0 := State.initial ⟨25, 2⟩ process call.args) ⟨rfl, Or.inl rfl, hreg0⟩
          refine ⟨srcStates, srcEvents, ⟨hsrc0, hsrcStep⟩, fun visible => ?_⟩
          rw [visiblePrefix_eq_nil_of_all_empty hsrcEv, visiblePrefix_eq_nil_of_all_empty hTgtEv]
        · simp [hacc] at hs
      · simp [h] at hs))

/-- Stage 2 (`tco`): real parameter-free `opt.optimize_program_with_stats`
(`tcoOpt_withStats_eval`, `stats.tco_loops = 1`, `stats.fell_back = false`)
transforming `tcoBeforeFullSsa` (`TailCallDirect`) into the self-loop `tcoAfterFullSsa`
with non-trivial diverging `InfiniteTraceRefinesAt`. -/
theorem tcoDriverStage :
    ProductionOptStage (fun _ => True) tcoBeforeFullSsa tcoAfterFullSsa := by
  let InvSrc : ∀ {World : Type}, State World → Prop := fun st =>
    st.currentModule = 25 ∧ (st.frame.point.pc = 0 ∨ st.frame.point.pc = 1) ∧ (∃ v, st.frame.regs 0 = some v)
  let InvTgt : ∀ {World : Type}, State World → Prop := fun st =>
    st.currentModule = 25 ∧ (st.frame.point.pc = 0 ∨ st.frame.point.pc = 1 ∨ st.frame.point.pc = 2)
  have hSrcStep : ∀ {World : Type} (runtime : Runtime World) (st : State World), InvSrc st →
      ∃ tr st', FullSsa.step runtime tcoBeforeFullSsa st = .next tr st' ∧ eraseRuntimeEvents tr = [] ∧ InvSrc st' := by
    intro World runtime st ⟨hm, hpc, hreg⟩
    rcases hpc with h0 | h1
    · refine ⟨(st.charge runtime 1).1, (st.charge runtime 1).2.atPc 1,
        tcoBeforeFullSsa_step0 runtime st hm h0, by simp [State.charge, Spec.charge]; split <;> rfl,
        by simp [State.atPc, State.charge]; exact hm, Or.inr rfl, by simpa [State.atPc, State.charge] using hreg⟩
    · obtain ⟨st', hs, hm', h0', hreg'⟩ := tcoBeforeFullSsa_step1 runtime st hm h1 hreg
      exact ⟨(st.charge runtime 1).1, st', hs, by simp [State.charge, Spec.charge]; split <;> rfl, hm', Or.inl h0', hreg'⟩
  have hTgtStep : ∀ {World : Type} (runtime : Runtime World) (st : State World), InvTgt st →
      ∃ tr st', FullSsa.step runtime tcoAfterFullSsa st = .next tr st' ∧ eraseRuntimeEvents tr = [] ∧ InvTgt st' := by
    intro World runtime st ⟨hm, hpc⟩
    rcases hpc with h0 | h1 | h2
    · exact ⟨[], st.atPc 1, tcoAfterFullSsa_step0 runtime st hm h0, rfl, hm, Or.inr (Or.inl rfl)⟩
    · exact ⟨(st.charge runtime 1).1, (st.charge runtime 1).2.atPc 2,
        tcoAfterFullSsa_step1 runtime st hm h1, by simp [State.charge, Spec.charge]; split <;> rfl,
        by simp [State.atPc, State.charge]; exact hm, Or.inr (Or.inr rfl)⟩
    · exact ⟨(st.charge runtime 1).1, (st.charge runtime 1).2.atPc 1,
        tcoAfterFullSsa_step2 runtime st hm h2, by simp [State.charge, Spec.charge]; split <;> rfl,
        by simp [State.atPc, State.charge]; exact hm, Or.inr (Or.inl rfl)⟩
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, tcoBeforeFullSsa_exports_eq, tcoAfterFullSsa_exports_eq]
      signatures := by simp [tcoBeforeFullSsa_funs_eq, tcoAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, tcoBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, tcoAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          constructor
          · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
            obtain ⟨her, _⟩ := silent_loop_run (FullSsa.step runtime tcoAfterFullSsa) InvTgt (hTgtStep runtime)
              fuel (State.initial ⟨25, 0⟩ process call.args) ⟨rfl, Or.inl rfl⟩
            rw [her]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
          · intro fuel trace final hfin
            obtain ⟨_, hnoFin⟩ := silent_loop_run (FullSsa.step runtime tcoAfterFullSsa) InvTgt (hTgtStep runtime)
              fuel (State.initial ⟨25, 0⟩ process call.args) ⟨rfl, Or.inl rfl⟩
            exact (hnoFin final (by rw [hfin])).elim
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering tcoAfterProg_lower (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, tcoBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, tcoAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          have hreg0 : ∃ v, (State.initial ⟨25, 0⟩ process call.args).frame.regs 0 = some v := by
            cases hargs : call.args with
            | nil => simp [hargs] at ha
            | cons x _ => exact ⟨x, rfl⟩
          intro states events ⟨h0, hsteps⟩
          have hTgtEv : ∀ n, eraseRuntimeEvents (events n) = [] := by
            have hinv : ∀ n, InvTgt (states n) := by
              intro n
              induction n with
              | zero => rw [h0]; exact ⟨rfl, Or.inl rfl⟩
              | succ k ih =>
                obtain ⟨tr, st', hs', _, hinv'⟩ := hTgtStep runtime (states k) ih
                have hk := hsteps k; rw [hs'] at hk; injection hk with _ hst; rw [← hst]; exact hinv'
            intro n
            obtain ⟨tr, st', hs', her, _⟩ := hTgtStep runtime (states n) (hinv n)
            have hn := hsteps n; rw [hs'] at hn; injection hn with htr _; rw [← htr]; exact her
          obtain ⟨srcStates, srcEvents, hsrc0, hsrcStep, hsrcEv⟩ :=
            silent_loop_infinite (FullSsa.step runtime tcoBeforeFullSsa) InvSrc (hSrcStep runtime)
              (s0 := State.initial ⟨25, 0⟩ process call.args) ⟨rfl, Or.inl rfl, hreg0⟩
          refine ⟨srcStates, srcEvents, ⟨hsrc0, hsrcStep⟩, fun visible => ?_⟩
          rw [visiblePrefix_eq_nil_of_all_empty hsrcEv, visiblePrefix_eq_nil_of_all_empty hTgtEv]
        · simp [hacc] at hs
      · simp [h] at hs))

/-- Complete 2-stage production pipeline for the self-tail-call `tco` loop witness. -/
theorem tcoPipeline :
    ProductionPipeline (fun _ => True) tcoFullSsa tcoAfterFullSsa :=
  ProductionPipeline.cons tcoPreStage (ProductionPipeline.cons tcoDriverStage (ProductionPipeline.nil _))

private def tcoCall : ExportedCall := ⟨25, 26, [.int 0]⟩

private theorem tcoAfterFullSsa_linked :
    (optimizePrograms [] tcoAfterFullSsa).RuntimeLinked tcoRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem tcoAfterFullSsa_valid :
    tcoCall.ValidFor (optimizePrograms [] tcoAfterFullSsa) := by
  intro v hv
  simp only [tcoCall, List.mem_singleton] at hv
  subst hv
  exact .int 0

private theorem tcoAfterFullSsa_entry :
    tcoCall.entry (optimizePrograms [] tcoAfterFullSsa) = some ⟨25, 0⟩ := by
  simp [ExportedCall.entry, optimizePrograms, tcoAfterFullSsa_exports_eq, tcoCall, CallRep.accepts]

/-! ### Real Emitted AArch64 & x86-64 Reduction-Checking Loop Helpers (reusing `loopA64Ops` / `loopX86Ops`) -/

private def w6vA64StepCpu (s : Sim.A64St) : Sim.A64St :=
  let a := s.x 27
  let b := (1#12 : BitVec 12).setWidth 64
  { s with pc := 0, x := Function.update s.x 27 (a - b), nzcv := Sim.subFlags a b }

private def w6vA64StepTrace (s : Sim.A64St) : Trace :=
  yieldTrace (Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13)

private def w6vA64InitCpu : Sim.A64St :=
  { pc := 0, x := Function.update (fun _ => 0#64) 27 1#64, sp := 0#64, nzcv := ⟨false, false, false, false⟩ }

private def w6vA64Seq : Nat → Sim.A64St
  | 0 => w6vA64InitCpu
  | n + 1 => w6vA64StepCpu (w6vA64Seq n)

private theorem w6vA64Seq_pc (n : Nat) : (w6vA64Seq n).pc = 0 := by cases n <;> rfl
private theorem w6vA64_fetch0 : Sim.fetch32 loopA64Bytes 0 = some 0xF100077B#32 := by decide
private theorem w6vA64_decode0 : BeamcProofs.A64.decodeA64 0xF100077B#32 = some (.addSubImm true true false 27 27 1#12) := by decide
private theorem w6vA64_fetch4 : Sim.fetch32 loopA64Bytes 4 = some 0x54FFFFED#32 := by decide
private theorem w6vA64_decode4 : BeamcProofs.A64.decodeA64 0x54FFFFED#32 = some (.bcond 13 (-1#19)) := by decide
private theorem w6vA64_fetch8 : Sim.fetch32 loopA64Bytes 8 = some 0x17FFFFFE#32 := by decide
private theorem w6vA64_decode8 : BeamcProofs.A64.decodeA64 0x17FFFFFE#32 = some (.branch false (-2#26)) := by decide
private theorem w6vA64_bcond_target : Sim.brTarget 4 (-1#19 : BitVec 19).toInt = some 0 := by decide
private theorem w6vA64_b_target : Sim.brTarget 8 (-2#26 : BitVec 26).toInt = some 0 := by decide
private theorem w6vA64_init_taken : Sim.condHolds (Sim.subFlags (w6vA64InitCpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = true := by decide

private theorem w6vA64_reduction_taken {s : Sim.A64St} (hpc : s.pc = 0)
    (htaken : Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = true) :
    Sim.A64Reduction loopA64Bytes s 1 true (w6vA64StepCpu s) := by
  let debited : Sim.A64St :=
    { s with
      pc := s.pc + 4
      x := Function.update s.x 27 (s.x 27 - (1#12 : BitVec 12).setWidth 64)
      nzcv := Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64) }
  refine ⟨1#12, -1#19, 0xF100077B#32, 0x54FFFFED#32, rfl,
    hpc.symm ▸ w6vA64_fetch0, w6vA64_decode0, hpc.symm ▸ w6vA64_fetch4, w6vA64_decode4, htaken.symm, ?_⟩
  exact Sim.ExecA64.bcondTaken (s := debited) (cond := 13) (imm19 := -1#19)
    htaken (by simpa [debited, hpc] using w6vA64_bcond_target)

private theorem w6vA64_reduction_notTaken {s : Sim.A64St} (hpc : s.pc = 0)
    (hnot : Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = false) :
    ∃ mid, Sim.A64Reduction loopA64Bytes s 1 false mid ∧ mid.pc = 8 ∧
      (a64LTS loopA64Bytes).step mid none (w6vA64StepCpu s) := by
  let debited : Sim.A64St :=
    { s with
      pc := s.pc + 4
      x := Function.update s.x 27 (s.x 27 - (1#12 : BitVec 12).setWidth 64)
      nzcv := Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64) }
  have hmidPc : debited.adv.pc = 8 := by simp [debited, Sim.A64St.adv, hpc]
  refine ⟨debited.adv, ?_, hmidPc, ?_⟩
  · refine ⟨1#12, -1#19, 0xF100077B#32, 0x54FFFFED#32, rfl,
      hpc.symm ▸ w6vA64_fetch0, w6vA64_decode0, hpc.symm ▸ w6vA64_fetch4, w6vA64_decode4, hnot.symm, ?_⟩
    exact Sim.ExecA64.bcondNot (s := debited) (cond := 13) (imm19 := -1#19) hnot
  · have hbr := Sim.ExecA64.branch (s := debited.adv) (imm26 := -2#26)
      (by simpa [hmidPc] using w6vA64_b_target)
    exact Sim.a64_step (hmidPc.symm ▸ w6vA64_fetch8) w6vA64_decode8
      (by simpa [debited, Sim.A64St.adv, w6vA64StepCpu] using hbr)

private theorem w6vLoopA64_frag : ∀ (i : Nat) (op : mach.MachOp), loopA64Ops.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · cases h; trivial
  · cases h; simp [Sim.FragA64, Sim.A64Reg]
  · cases h; simp [Sim.FragA64, Sim.MachIntCond]; intro _ _; rfl
  · cases h; trivial
  · exfalso; simp [loopA64Ops, Slice.from_val] at h

private theorem w6vLoopA64_labels : Sim.LocalLabels loopA64Ops.val 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h; rcases i with _ | _ | _ | _ | i
    · cases h; decide
    · cases h
    · cases h
    · cases h
    · cases h
  · intro i j l hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all [loopA64Ops, Sim.LabelAt]
  · intro i cc l h; rcases i with _ | _ | _ | _ | i
    · cases cc <;> cases h
    · cases cc <;> cases h
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases h

private def w6vX86StepCpu (s : Sim.X86St) : Sim.X86St :=
  { (s.alu .Sub 14 (BitVec.ofNat 64 1)) with pc := 0 }

private def w6vX86StepTrace (s : Sim.X86St) : Trace :=
  yieldTrace ((Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14).getD false)

private def w6vX86InitCpu : Sim.X86St :=
  { pc := 0, r := Function.update (fun _ => 0#64) 14 1#64, flags := Sim.x86SubFlags 0#64 0#64 }

private def w6vX86Seq : Nat → Sim.X86St
  | 0 => w6vX86InitCpu
  | n + 1 => w6vX86StepCpu (w6vX86Seq n)

private theorem w6vX86Seq_pc (n : Nat) : (w6vX86Seq n).pc = 0 := by cases n <;> rfl
private def w6vX86First : List U8 := [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8]
private def w6vX86Second : List U8 := [0x0F#u8, 0x8E#u8, 0xF6#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]
private def w6vX86Third : List U8 := [0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]
private theorem w6vX86_bytes0 : Sim.X86BytesAt loopX86Bytes 0 w6vX86First := ⟨[], w6vX86Second ++ w6vX86Third, rfl, rfl⟩
private theorem w6vX86_bytes4 : Sim.X86BytesAt loopX86Bytes 4 w6vX86Second := ⟨w6vX86First, w6vX86Third, rfl, rfl⟩
private theorem w6vX86_bytes10 : Sim.X86BytesAt loopX86Bytes 10 w6vX86Third := ⟨w6vX86First ++ w6vX86Second, [], rfl, rfl⟩
private theorem w6vX86_decode0 : BeamcProofs.X86.decodeX86 (w6vX86First.map (·.bv)) = some ⟨0, true, [0x83#8], 5, some (.reg 14), [0x01#8]⟩ := by decide
private theorem w6vX86_decode4 : BeamcProofs.X86.decodeX86 (w6vX86Second.map (·.bv)) = some ⟨0, false, [0x0F#8, 0x8E#8], 0, none, [0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ := by decide
private theorem w6vX86_decode10 : BeamcProofs.X86.decodeX86 (w6vX86Third.map (·.bv)) = some ⟨0, false, [0xE9#8], 0, none, [0xF1#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ := by decide
private theorem w6vX86_imm : Sim.x86Imm 0x83#8 [0x01#8] = some (BitVec.ofNat 64 1) := by decide
private theorem w6vX86_jle_target : Sim.x86Target 4 6 (BeamcProofs.X86.le32val 0xF6#8 0xFF#8 0xFF#8 0xFF#8) = some 0 := by decide
private theorem w6vX86_jmp_target : Sim.x86Target 10 5 (BeamcProofs.X86.le32val 0xF1#8 0xFF#8 0xFF#8 0xFF#8) = some 0 := by decide
private theorem w6vX86_init_taken : Sim.x86CondHolds (Sim.x86SubFlags (w6vX86InitCpu.r 14) (BitVec.ofNat 64 1)) 14 = some true := by decide

private theorem w6vX86_reduction_taken {s : Sim.X86St} (hpc : s.pc = 0)
    (htaken : Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some true) :
    Sim.X86Reduction loopX86Bytes s 1 true (w6vX86StepCpu s) := by
  have hpc4 : ((s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4).pc = 4 := by
    simp [Sim.X86St.alu, Sim.X86St.write, Sim.X86St.adv, hpc]
  have hfl : ((s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4).flags = Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1) := rfl
  refine ⟨w6vX86First, w6vX86Second, 0x83#8, [0x01#8], 0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8,
    by omega, w6vX86_imm, hpc.symm ▸ w6vX86_bytes0, w6vX86_decode0,
    by simpa [hpc, w6vX86First] using w6vX86_bytes4, w6vX86_decode4, htaken, ?_⟩
  exact Sim.ExecX86.jccTaken (n := 6) (s := (s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4)
    (cc := 14#8) (a := 0xF6#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
    (by decide) (hfl.symm ▸ htaken) (hpc4.symm ▸ w6vX86_jle_target)

private theorem w6vX86_reduction_notTaken {s : Sim.X86St} (hpc : s.pc = 0)
    (hnot : Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some false) :
    ∃ mid, Sim.X86Reduction loopX86Bytes s 1 false mid ∧ mid.pc = 10 ∧
      (x86LTS loopX86Bytes).step mid none (w6vX86StepCpu s) := by
  let debited := (s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4
  have hpc10 : (debited.adv 6).pc = 10 := by
    simp [debited, Sim.X86St.alu, Sim.X86St.write, Sim.X86St.adv, hpc]
  have hfl : debited.flags = Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1) := rfl
  refine ⟨debited.adv 6, ?_, hpc10, ?_⟩
  · refine ⟨w6vX86First, w6vX86Second, 0x83#8, [0x01#8], 0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8,
      by omega, w6vX86_imm, hpc.symm ▸ w6vX86_bytes0, w6vX86_decode0,
      by simpa [hpc, w6vX86First] using w6vX86_bytes4, w6vX86_decode4, hnot, ?_⟩
    exact Sim.ExecX86.jccNot (n := 6) (s := debited) (cc := 14#8)
      (a := 0xF6#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8) (by decide) (hfl.symm ▸ hnot)
  · have hbr := Sim.ExecX86.jmp (n := 5) (s := debited.adv 6)
      (a := 0xF1#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8) (hpc10.symm ▸ w6vX86_jmp_target)
    have hbr' : Sim.ExecX86 w6vX86Third.length (debited.adv 6)
        ⟨0, false, [0xE9#8], 0, none, [0xF1#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ (w6vX86StepCpu s) := by
      simpa [w6vX86Third, debited, Sim.X86St.adv, w6vX86StepCpu] using hbr
    exact Sim.x86_step (hpc10.symm ▸ w6vX86_bytes10) w6vX86_decode10 hbr'

private theorem w6vLoopX86_frag : ∀ (i : Nat) (op : mach.MachOp), loopX86Ops.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · cases h; trivial
  · cases h; simp [Sim.FragX86]
  · cases h; simp [Sim.FragX86, Sim.MachIntCond]; intro _ _; rfl
  · cases h; trivial
  · exfalso; simp [loopX86Ops, Slice.from_val] at h

private theorem w6vLoopX86_labels : Sim.LocalLabels loopX86Ops.val 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h; rcases i with _ | _ | _ | _ | i
    · cases h; decide
    · cases h
    · cases h
    · cases h
    · cases h
  · intro i j l hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all [loopX86Ops, Sim.LabelAt]
  · intro i cc l h; rcases i with _ | _ | _ | _ | i
    · cases cc <;> cases h
    · cases cc <;> cases h
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases h

/-- Complete Part 2 end-to-end AArch64 witness (zero `decodeOk` hypotheses):
decodes real 108-byte self-tail-call `.beam` binary `tcoBeamBytes` (`call_only 1 {f, 2}`)
via `beam.decode_module`, runs real parameter-free `opt.optimize_program_with_stats`
(`stats.tco_loops = 1`, `stats.fell_back = false`, `tcoAfterProg ≠ tcoBeforeProg`),
emits real 12-byte AArch64 reduction-checking loop machine code `loopA64Bytes` via
`encode.aarch64.emit_ops`, and proves for ANY `process`:
1. Genuine `Event.evYield` observed on the emitted bytes via `SelectedTrace` AND
   via a 1-step `EventReductionRun` (`A64Reduction` with `taken = true`);
2. Non-trivial diverging infinite native execution `(nativeStates, nativeEvents)`
   with `nativeEvents 0 = [.evYield]` refining a `byteInfinite` source trace
   with exact `VisiblePrefix` equivalence;
3. Active AArch64 `x27` soft-realtime preemption step bound under `loopRedsCosts`. -/
theorem example_tco_self_loop_yield_to_a64 (process : Process Unit) :
    opt.optimize_program_with_stats tcoBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (tcoAfterProg, tcoExpectedStats)) ∧
    tcoExpectedStats.tco_loops = 1#u32 ∧
    tcoExpectedStats.fell_back = false ∧
    tcoAfterProg ≠ tcoBeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
          (a64RedsBackend e.buf.val) loopRedsCosts
          (Sim.SsaToMach.FullTrace.step tcoRuntime (optimizePrograms [] tcoAfterFullSsa) w6vLayout))
        (native : EventState Sim.A64St Unit)
        (nativeStates : Nat → EventState Sim.A64St Unit)
        (nativeEvents : Nat → Trace),
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = loopA64Bytes ∧
      Mach.ForwardSim (Sim.machLTS loopA64Ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram tcoLinkage tcoBeamBytes original ∧
      tcoCall.entry (compile original) = some sourceEntry ∧
      nativeStates 0 = native ∧
      nativeEvents 0 = [Event.evYield] ∧
      (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) ∧
      SelectedTrace selected.group selected.stops native [Event.evYield] ∧
      EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts 1 native.cpu [Event.evYield] (nativeStates 1).cpu ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces tcoLinkage tcoBeamBytes tcoRuntime (State.initial sourceEntry process tcoCall.args)) ∧
      (∃ sourceStates sourceEvents,
        byteInfinite tcoLinkage tcoBeamBytes tcoRuntime
          (State.initial sourceEntry process tcoCall.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (∀ R, Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine loopRedsCosts) R →
        ∀ n before trace after, EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  refine ⟨tcoOpt_withStats_eval, rfl, rfl, tcoAfterProg_ne_tcoBeforeProg, ?_⟩
  obtain ⟨out, e, addr, pending, he, hb, _, _, _, hsim⟩ :=
    Sim.a64_emit_ops_sim ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32
      w6vLoopA64_frag w6vLoopA64_labels (by simp [loopA64Ops]; scalar_tac) (by decide)
  have heBuf : e.buf.val = loopA64Bytes := by
    have h := loopA64_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = loopA64Bytes).2
  let sel : TraceSelection (a64LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
      (a64RedsBackend e.buf.val) loopRedsCosts
      (Sim.SsaToMach.FullTrace.step tcoRuntime (optimizePrograms [] tcoAfterFullSsa) w6vLayout) :=
    { represents := fun src s =>
        src.currentModule = 25 ∧ (src.frame.point.pc = 0 ∨ src.frame.point.pc = 1 ∨ src.frame.point.pc = 2) ∧
          s.cpu.pc = 0
      group := fun s tr t =>
        s.cpu.pc = 0 ∧ t.cpu = w6vA64StepCpu s.cpu ∧ t.world = s.world ∧ tr = w6vA64StepTrace s.cpu
      stops := fun _ _ _ => False
      groupPath := fun s tr t ⟨hpc, ht, hw, htr⟩ => by
        rcases s with ⟨scpu, sw⟩; rcases t with ⟨tcpu, tw⟩
        dsimp at hpc ht hw; rw [htr, ht, hw]; unfold w6vA64StepTrace
        cases hcond : Sim.condHolds (Sim.subFlags (scpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 with
        | true =>
          have hred := w6vA64_reduction_taken hpc hcond; rw [← heBuf] at hred
          have hedge : EventEdge (a64LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts ⟨scpu, sw⟩ (yieldTrace true) ⟨w6vA64StepCpu scpu, sw⟩ :=
            EventEdge.reduction (by simp [a64RedsBackend, loopRedsCosts, hpc]) hred
          simpa using EventPath.step hedge (EventPath.refl _)
        | false =>
          obtain ⟨mid, hred, hmidPc, hstep⟩ := w6vA64_reduction_notTaken hpc hcond
          rw [← heBuf] at hred hstep
          have he1 : EventEdge (a64LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts ⟨scpu, sw⟩ (yieldTrace false) ⟨mid, sw⟩ :=
            EventEdge.reduction (by simp [a64RedsBackend, loopRedsCosts, hpc]) hred
          have he2 : EventEdge (a64LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts ⟨mid, sw⟩ [] ⟨w6vA64StepCpu scpu, sw⟩ :=
            EventEdge.instruction (by simp [a64RedsBackend, loopRedsCosts, hmidPc]) hstep
          simpa [yieldTrace] using EventPath.step he1 (EventPath.step he2 (EventPath.refl _))
      stopPath := fun _ _ _ h => h.elim
      step := fun src s tr t ⟨hm, hpcSrc, _⟩ ⟨_, ht, _, htr⟩ => by
        have htrErase : eraseYields tr = [] := by
          rw [htr]; unfold w6vA64StepTrace
          cases Sim.condHolds (Sim.subFlags (s.cpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 <;> rfl
        rcases hpcSrc with h0 | h1 | h2
        · refine ⟨src.atPc 1, [], ?_, ⟨hm, Or.inr (Or.inl rfl), by rw [ht]; rfl⟩, htrErase⟩
          rw [Sim.SsaToMach.FullTrace.step_correct]; exact tcoAfterFullSsa_step0 tcoRuntime src hm h0
        · refine ⟨(src.charge tcoRuntime 1).2.atPc 2, (src.charge tcoRuntime 1).1, ?_,
            ⟨by simp [State.atPc, State.charge]; exact hm, Or.inr (Or.inr rfl), by rw [ht]; rfl⟩,
            htrErase.trans (eraseYields_charge_nil tcoRuntime src).symm⟩
          rw [Sim.SsaToMach.FullTrace.step_correct]; exact tcoAfterFullSsa_step1 tcoRuntime src hm h1
        · refine ⟨(src.charge tcoRuntime 1).2.atPc 1, (src.charge tcoRuntime 1).1, ?_,
            ⟨by simp [State.atPc, State.charge]; exact hm, Or.inr (Or.inl rfl), by rw [ht]; rfl⟩,
            htrErase.trans (eraseYields_charge_nil tcoRuntime src).symm⟩
          rw [Sim.SsaToMach.FullTrace.step_correct]; exact tcoAfterFullSsa_step2 tcoRuntime src hm h2
      finish := fun _ _ _ _ _ h => h.elim }
  obtain ⟨original, sourceEntry, hbyteProg, hsrcEntry, hfin, hinf, _, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_native tcoPipeline [] tcoLinkage tcoBeamBytes tcoRuntime
      trivial tcoBeamModule tcoBeamBytes_decode ⟨tcoFullBeam, tcoBeamModule_representable⟩
      tcoBeamBytes_decodeToFullSsa sel tcoCall process
      tcoAfterFullSsa_linked tcoAfterFullSsa_valid tcoAfterFullSsa_entry
      (native := ⟨w6vA64InitCpu, process.world⟩) ⟨rfl, Or.inl rfl, rfl⟩
  let nativeStates : Nat → EventState Sim.A64St Unit := fun n => ⟨w6vA64Seq n, process.world⟩
  let nativeEvents : Nat → Trace := fun n => w6vA64StepTrace (w6vA64Seq n)
  have hstepAll : ∀ n, sel.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1)) :=
    fun n => ⟨w6vA64Seq_pc n, rfl, rfl, rfl⟩
  have hev0 : nativeEvents 0 = [Event.evYield] := by
    show yieldTrace (Sim.condHolds (Sim.subFlags (w6vA64InitCpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13) = [Event.evYield]
    rw [w6vA64_init_taken]; rfl
  have hselYield : SelectedTrace sel.group sel.stops ⟨w6vA64InitCpu, process.world⟩ [Event.evYield] := by
    have h0 : sel.group ⟨w6vA64InitCpu, process.world⟩ [Event.evYield] (nativeStates 1) := by
      rw [← hev0]; exact hstepAll 0
    simpa using SelectedTrace.step (stops := sel.stops) h0 (SelectedTrace.empty _)
  have hrunYield : EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts 1
      w6vA64InitCpu [Event.evYield] (nativeStates 1).cpu := by
    have hred := w6vA64_reduction_taken (s := w6vA64InitCpu) rfl w6vA64_init_taken
    rw [← heBuf] at hred
    have hrstep : Sim.RedsStep (a64RedsBackend e.buf.val) loopRedsCosts
        w6vA64InitCpu (Sim.redsEvent true) (w6vA64StepCpu w6vA64InitCpu) :=
      Sim.RedsStep.check (by simp [a64RedsBackend, loopRedsCosts, w6vA64InitCpu]) hred
    simpa [yieldTrace, nativeStates, w6vA64Seq] using EventReductionRun.cons hrstep (EventReductionRun.nil _)
  exact ⟨out, e, addr, pending, original, sourceEntry, sel, ⟨w6vA64InitCpu, process.world⟩,
    nativeStates, nativeEvents, he, hb, heBuf, hsim, hbyteProg, hsrcEntry,
    rfl, hev0, hstepAll, hselYield, hrunYield, hfin,
    hinf nativeStates nativeEvents rfl hstepAll,
    fun R hcert n before trace after hrun hno => hbound R loopRedsCosts_pos hcert n before trace after hrun hno⟩

/-- Complete Part 2 end-to-end x86-64 witness (zero `decodeOk` hypotheses):
symmetric x86-64 theorem emitting real 15-byte reduction-checking loop machine code
`loopX86Bytes` via `encode.x86_64.emit_ops` with genuine `Event.evYield`, diverging
infinite `VisiblePrefix` equivalence, and active `r14` preemption step bound. -/
theorem example_tco_self_loop_yield_to_x86 (process : Process Unit) :
    opt.optimize_program_with_stats tcoBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (tcoAfterProg, tcoExpectedStats)) ∧
    tcoExpectedStats.tco_loops = 1#u32 ∧
    tcoExpectedStats.fell_back = false ∧
    tcoAfterProg ≠ tcoBeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
          (x86RedsBackend e.buf.val) loopRedsCosts
          (Sim.SsaToMach.FullTrace.step tcoRuntime (optimizePrograms [] tcoAfterFullSsa) w6vLayout))
        (native : EventState Sim.X86St Unit)
        (nativeStates : Nat → EventState Sim.X86St Unit)
        (nativeEvents : Nat → Trace),
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = loopX86Bytes ∧
      Mach.ForwardSim (Sim.machLTS loopX86Ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram tcoLinkage tcoBeamBytes original ∧
      tcoCall.entry (compile original) = some sourceEntry ∧
      nativeStates 0 = native ∧
      nativeEvents 0 = [Event.evYield] ∧
      (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) ∧
      SelectedTrace selected.group selected.stops native [Event.evYield] ∧
      EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts 1 native.cpu [Event.evYield] (nativeStates 1).cpu ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces tcoLinkage tcoBeamBytes tcoRuntime (State.initial sourceEntry process tcoCall.args)) ∧
      (∃ sourceStates sourceEvents,
        byteInfinite tcoLinkage tcoBeamBytes tcoRuntime
          (State.initial sourceEntry process tcoCall.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (∀ R, Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine loopRedsCosts) R →
        ∀ n before trace after, EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  refine ⟨tcoOpt_withStats_eval, rfl, rfl, tcoAfterProg_ne_tcoBeforeProg, ?_⟩
  obtain ⟨out, e, addr, he, hb, _, hsim⟩ :=
    Sim.x86_emit_ops_sim ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32
      w6vLoopX86_frag w6vLoopX86_labels (by simp [loopX86Ops]; scalar_tac) (by decide)
  have heBuf : e.buf.val = loopX86Bytes := by
    have h := loopX86_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = loopX86Bytes).2
  let sel : TraceSelection (x86LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
      (x86RedsBackend e.buf.val) loopRedsCosts
      (Sim.SsaToMach.FullTrace.step tcoRuntime (optimizePrograms [] tcoAfterFullSsa) w6vLayout) :=
    { represents := fun src s =>
        src.currentModule = 25 ∧ (src.frame.point.pc = 0 ∨ src.frame.point.pc = 1 ∨ src.frame.point.pc = 2) ∧
          s.cpu.pc = 0
      group := fun s tr t =>
        s.cpu.pc = 0 ∧ t.cpu = w6vX86StepCpu s.cpu ∧ t.world = s.world ∧ tr = w6vX86StepTrace s.cpu
      stops := fun _ _ _ => False
      groupPath := fun s tr t ⟨hpc, ht, hw, htr⟩ => by
        rcases s with ⟨scpu, sw⟩; rcases t with ⟨tcpu, tw⟩
        dsimp at hpc ht hw; rw [htr, ht, hw]; unfold w6vX86StepTrace
        cases hcond : Sim.x86CondHolds (Sim.x86SubFlags (scpu.r 14) (BitVec.ofNat 64 1)) 14 with
        | none =>
          exfalso; simp [Sim.x86CondHolds, Sim.x86SubFlags] at hcond
        | some b =>
          cases b with
          | true =>
            have hred := w6vX86_reduction_taken hpc hcond; rw [← heBuf] at hred
            have hedge : EventEdge (x86LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
                (x86RedsBackend e.buf.val) loopRedsCosts ⟨scpu, sw⟩ (yieldTrace true) ⟨w6vX86StepCpu scpu, sw⟩ :=
              EventEdge.reduction (by simp [x86RedsBackend, loopRedsCosts, hpc]) hred
            simpa using EventPath.step hedge (EventPath.refl _)
          | false =>
            obtain ⟨mid, hred, hmidPc, hstep⟩ := w6vX86_reduction_notTaken hpc hcond
            rw [← heBuf] at hred hstep
            have he1 : EventEdge (x86LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
                (x86RedsBackend e.buf.val) loopRedsCosts ⟨scpu, sw⟩ (yieldTrace false) ⟨mid, sw⟩ :=
              EventEdge.reduction (by simp [x86RedsBackend, loopRedsCosts, hpc]) hred
            have he2 : EventEdge (x86LTS e.buf.val) (w6vEmptyAbi Unit) tcoRuntime
                (x86RedsBackend e.buf.val) loopRedsCosts ⟨mid, sw⟩ [] ⟨w6vX86StepCpu scpu, sw⟩ :=
              EventEdge.instruction (by simp [x86RedsBackend, loopRedsCosts, hmidPc]) hstep
            simpa [yieldTrace] using EventPath.step he1 (EventPath.step he2 (EventPath.refl _))
      stopPath := fun _ _ _ h => h.elim
      step := fun src s tr t ⟨hm, hpcSrc, _⟩ ⟨_, ht, _, htr⟩ => by
        have htrErase : eraseYields tr = [] := by
          rw [htr]; unfold w6vX86StepTrace
          cases ((Sim.x86CondHolds (Sim.x86SubFlags (s.cpu.r 14) (BitVec.ofNat 64 1)) 14).getD false) <;> rfl
        rcases hpcSrc with h0 | h1 | h2
        · refine ⟨src.atPc 1, [], ?_, ⟨hm, Or.inr (Or.inl rfl), by rw [ht]; rfl⟩, htrErase⟩
          rw [Sim.SsaToMach.FullTrace.step_correct]; exact tcoAfterFullSsa_step0 tcoRuntime src hm h0
        · refine ⟨(src.charge tcoRuntime 1).2.atPc 2, (src.charge tcoRuntime 1).1, ?_,
            ⟨by simp [State.atPc, State.charge]; exact hm, Or.inr (Or.inr rfl), by rw [ht]; rfl⟩,
            htrErase.trans (eraseYields_charge_nil tcoRuntime src).symm⟩
          rw [Sim.SsaToMach.FullTrace.step_correct]; exact tcoAfterFullSsa_step1 tcoRuntime src hm h1
        · refine ⟨(src.charge tcoRuntime 1).2.atPc 1, (src.charge tcoRuntime 1).1, ?_,
            ⟨by simp [State.atPc, State.charge]; exact hm, Or.inr (Or.inl rfl), by rw [ht]; rfl⟩,
            htrErase.trans (eraseYields_charge_nil tcoRuntime src).symm⟩
          rw [Sim.SsaToMach.FullTrace.step_correct]; exact tcoAfterFullSsa_step2 tcoRuntime src hm h2
      finish := fun _ _ _ _ _ h => h.elim }
  obtain ⟨original, sourceEntry, hbyteProg, hsrcEntry, hfin, hinf, _, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_native tcoPipeline [] tcoLinkage tcoBeamBytes tcoRuntime
      trivial tcoBeamModule tcoBeamBytes_decode ⟨tcoFullBeam, tcoBeamModule_representable⟩
      tcoBeamBytes_decodeToFullSsa sel tcoCall process
      tcoAfterFullSsa_linked tcoAfterFullSsa_valid tcoAfterFullSsa_entry
      (native := ⟨w6vX86InitCpu, process.world⟩) ⟨rfl, Or.inl rfl, rfl⟩
  let nativeStates : Nat → EventState Sim.X86St Unit := fun n => ⟨w6vX86Seq n, process.world⟩
  let nativeEvents : Nat → Trace := fun n => w6vX86StepTrace (w6vX86Seq n)
  have hstepAll : ∀ n, sel.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1)) :=
    fun n => ⟨w6vX86Seq_pc n, rfl, rfl, rfl⟩
  have hev0 : nativeEvents 0 = [Event.evYield] := by
    show yieldTrace ((Sim.x86CondHolds (Sim.x86SubFlags (w6vX86InitCpu.r 14) (BitVec.ofNat 64 1)) 14).getD false) = [Event.evYield]
    rw [w6vX86_init_taken]; rfl
  have hselYield : SelectedTrace sel.group sel.stops ⟨w6vX86InitCpu, process.world⟩ [Event.evYield] := by
    have h0 : sel.group ⟨w6vX86InitCpu, process.world⟩ [Event.evYield] (nativeStates 1) := by
      rw [← hev0]; exact hstepAll 0
    simpa using SelectedTrace.step (stops := sel.stops) h0 (SelectedTrace.empty _)
  have hrunYield : EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts 1
      w6vX86InitCpu [Event.evYield] (nativeStates 1).cpu := by
    have hred := w6vX86_reduction_taken (s := w6vX86InitCpu) rfl w6vX86_init_taken
    rw [← heBuf] at hred
    have hrstep : Sim.RedsStep (x86RedsBackend e.buf.val) loopRedsCosts
        w6vX86InitCpu (Sim.redsEvent true) (w6vX86StepCpu w6vX86InitCpu) :=
      Sim.RedsStep.check (by simp [x86RedsBackend, loopRedsCosts, w6vX86InitCpu]) hred
    simpa [yieldTrace, nativeStates, w6vX86Seq] using EventReductionRun.cons hrstep (EventReductionRun.nil _)
  exact ⟨out, e, addr, original, sourceEntry, sel, ⟨w6vX86InitCpu, process.world⟩,
    nativeStates, nativeEvents, he, hb, heBuf, hsim, hbyteProg, hsrcEntry,
    rfl, hev0, hstepAll, hselYield, hrunYield, hfin,
    hinf nativeStates nativeEvents rfl hstepAll,
    fun R hcert n before trace after hrun hno => hbound R loopRedsCosts_pos hcert n before trace after hrun hno⟩

end BeamcProofs.Opt.FullPassSound.InlineAndTcoWitnesses
