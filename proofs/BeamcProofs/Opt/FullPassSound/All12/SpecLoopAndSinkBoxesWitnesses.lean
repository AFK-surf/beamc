import BeamcProofs.Opt.FullPassSound.All12.SpecLoopRefinement

namespace BeamcProofs.Opt.FullPassSound.SpecLoopAndSinkBoxesWitnesses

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
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopOptCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopRefinement

/-! # Wave 3.6y End-to-End Dual-ISA Witnesses for `opt.spec.spec_loops` + `opt.sink.sink_boxes`

Assembles the 2-stage `ProductionPipeline` (`bumpFullSsa → bumpBeforeFullSsa → bumpAfterFullSsa`,
zero collapse stage: directly simulates the real `opt.spec.spec_loops` + `opt.sink.sink_boxes`
output `bumpAfterFullSsa`, including the speculative `I64` loop and sunk `BoxI64` at PC 9),
and delivers `example_spec_loops_sink_boxes_to_a64` (120 bytes) and
`example_spec_loops_sink_boxes_to_x86` (150 bytes) with `ObservableTraceRefines`,
`VisiblePrefix`, `PreemptionCertificate`, and active `x27`/`r14` preemption bounds. -/

private def w6ySingleReturnAbi {Machine : Type} (done : Machine → Prop) (v : FullVal) :
    EventABI Machine Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s val => done s ∧ val = v
    otherEvent := fun _ _ _ _ _ => False }

private def w6yLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def w6yPositiveCosts : Nat → Option Nat := fun _ => some 1

private def bumpRuntime : Runtime Unit :=
  { identityRuntime with atoms := { erlang := 27, loadNif := 29 } }

/-- Stage 1: decoded `.beam` `bumpFullSsa` → `bumpBeforeFullSsa`. -/
theorem bumpPreStage :
    ProductionOptStage (fun _ => True) bumpFullSsa bumpBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, bumpFullSsa_exports_eq, bumpBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
        · rcases h with ⟨hm, hf, ha⟩
          simp [hm, hf, ha]
          split <;> rfl
        · simp [h]
      signatures := by simp [bumpFullSsa_funs_eq, bumpBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, bumpFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, bumpBeforeFullSsa_exports_eq] at ht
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
              exact (bumpFullSsa_terminates runtime process arg).refines
                (bumpBeforeFullSsa_terminates runtime process arg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering bumpBeforeProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, bumpBeforeFullSsa_exports_eq] at ht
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
            intro states events hrun
            exact ((bumpBeforeFullSsa_terminates runtime process arg).noInf states events hrun).elim
      · simp [h] at ht))

/-- Stage 2: real `opt.spec.spec_loops` + `opt.sink.sink_boxes` driver stage
(`bumpOpt_withStats_eval`: `spec_loops = 1`, `boxes_sunk = 1`, `licm_hoisted = 2`,
`gvn_removed = 1`, `fell_back = false`). -/
theorem bumpSpecSinkStage :
    ProductionOptStage (fun _ => True) bumpBeforeFullSsa bumpAfterFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, bumpBeforeFullSsa_exports_eq, bumpAfterFullSsa_exports_eq]
      signatures := by simp [bumpBeforeFullSsa_funs_eq, bumpAfterFullSsa_funs_eq]
      atoms := by cbv }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, bumpBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, bumpAfterFullSsa_exports_eq] at ht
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
              have hterm : CallRep.term.accepts arg = true := by simpa [hargs] using hacc
              exact (bumpBeforeFullSsa_terminates runtime process arg).refines
                (bumpAfterFullSsa_terminates runtime process arg hterm)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering bumpAfterProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, bumpAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at ht
          cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have hterm : CallRep.term.accepts arg = true := by simpa [hargs] using hacc
              intro states events hrun
              exact ((bumpAfterFullSsa_terminates runtime process arg hterm).noInf states events hrun).elim
        · simp [hacc] at ht
      · simp [h] at ht))

/-- Complete 2-stage `ProductionPipeline` targeting `bumpAfterFullSsa` directly. -/
theorem bumpPipeline :
    ProductionPipeline (fun _ => True) bumpFullSsa bumpAfterFullSsa :=
  ProductionPipeline.cons bumpPreStage
    (ProductionPipeline.cons bumpSpecSinkStage (ProductionPipeline.nil _))

/-! ## Concrete 10-Step Fast-Path Trace of `bumpAfterFullSsa` on `m:bump(2)` -/

private def bumpCall : ExportedCall := ⟨25, 26, [.int 2]⟩

def bumpProcess : Process Unit := { identityProcess with reds := 10 }

private def bumpS0 : State Unit := State.initial ⟨25, 0⟩ bumpProcess [.int 2]
private def bumpS1 : State Unit := (bumpS0.withRegs (bumpS0.frame.regs.write 6 (.i64 1))).atPc 1
private def bumpS2 : State Unit := (bumpS1.withRegs (bumpS1.frame.regs.write 12 (.i64 2))).atPc 2
private def bumpS3 : State Unit := ⟨⟨⟨25, 3⟩, bumpS2.frame.regs.write 9 (.i64 2), [], none⟩, [], bumpProcess⟩
private def bumpS4 : State Unit := (bumpS3.withRegs (bumpS3.frame.regs.write 2 (.int 2))).atPc 4
private def bumpS5 : State Unit :=
  { (bumpS4.atPc 5) with process := { bumpProcess with reds := 9 } }
private def bumpS6 : State Unit := (bumpS5.withRegs (bumpS5.frame.regs.write 5 (.i64 2))).atPc 6
private def bumpS7 : State Unit := (bumpS6.withRegs (bumpS6.frame.regs.write 10 (.i64 3))).atPc 7
private def bumpS8 : State Unit := (bumpS7.withRegs (bumpS7.frame.regs.write 7 (.bool false))).atPc 8
private def bumpS9 : State Unit := bumpS8.atPc 9
private def bumpS10 : State Unit := (bumpS9.withRegs (bumpS9.frame.regs.write 4 (.int 3))).atPc 10

private def bumpSrcAt : Fin 11 → State Unit
  | ⟨0, _⟩ => bumpS0
  | ⟨1, _⟩ => bumpS1
  | ⟨2, _⟩ => bumpS2
  | ⟨3, _⟩ => bumpS3
  | ⟨4, _⟩ => bumpS4
  | ⟨5, _⟩ => bumpS5
  | ⟨6, _⟩ => bumpS6
  | ⟨7, _⟩ => bumpS7
  | ⟨8, _⟩ => bumpS8
  | ⟨9, _⟩ => bumpS9
  | ⟨10, _⟩ => bumpS10

private theorem bump_charge_eq :
    Spec.charge bumpRuntime.sliceReds bumpProcess.reds 1 = ([], 9) :=
  rfl

set_option maxHeartbeats 1200000 in
private theorem bump_step (k : Fin 10) :
    Sim.SsaToMach.FullTrace.step bumpRuntime (optimizePrograms [] bumpAfterFullSsa) w6yLayout
      (bumpSrcAt k.castSucc) = .next [] (bumpSrcAt k.succ) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  fin_cases k
  · have hb : (bumpAfterFullSsa.blocks 25)[0]? = some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [6], failBlock := none }) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS1, bumpS0, State.initial, State.withRegs, State.atPc]
  · have hb : (bumpAfterFullSsa.blocks 25)[1]? = some (.prim { op := .unboxI64, args := [.param 1], replacements := [12], failBlock := some 19 }) := by cbv
    have hfix : fixMin ≤ (2 : Int) ∧ (2 : Int) ≤ fixMax := by decide
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS1 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS2, bumpS1, bumpS0, State.initial, State.withRegs, State.atPc, RegFile.write, hfix]
  · have hb : (bumpAfterFullSsa.blocks 25)[2]? = some (.control (.condBr (.constant (.bool true)) { target := 3, arguments := [(9, .param 13)] } { target := 3, arguments := [(9, .param 13)] })) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS2 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, bumpSrcAt, bumpS3, bumpS2, bumpS1, bumpS0, State.initial, State.withRegs, State.atPc, RegFile.write]
  · have hb : (bumpAfterFullSsa.blocks 25)[3]? = some (.prim { op := .boxI64, args := [.param 10], replacements := [2], failBlock := none }) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS3 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS4, bumpS3, State.withRegs, State.atPc, RegFile.write]
  · have hb : (bumpAfterFullSsa.blocks 25)[4]? = some (.control (.checkReductions 1)) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS4 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, bumpSrcAt, bumpS5, bumpS4, bumpS3, State.withRegs, State.atPc, bump_charge_eq]
  · have hb : (bumpAfterFullSsa.blocks 25)[5]? = some (.prim { op := .unboxI64, args := [.param 3], replacements := [5], failBlock := some 12 }) := by cbv
    have hfix : fixMin ≤ (2 : Int) ∧ (2 : Int) ≤ fixMax := by decide
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS5 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS6, bumpS5, bumpS4, State.withRegs, State.atPc, RegFile.write, hfix]
  · have hb : (bumpAfterFullSsa.blocks 25)[6]? = some (.prim { op := .checkedI64 .add, args := [.param 10, .param 7], replacements := [10], failBlock := some 15 }) := by cbv
    have hchk : (Prim.checkedI64 .add).eval bumpRuntime 25 { bumpProcess with reds := 9 } [.i64 2, .i64 1] =
        .values [.i64 3] { bumpProcess with reds := 9 } := rfl
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS6 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule, hchk, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS7, bumpS6, bumpS5, bumpS4, bumpS3, bumpS2, bumpS1, State.withRegs, State.atPc, RegFile.write]
  · have hb : (bumpAfterFullSsa.blocks 25)[7]? = some (.prim { op := .cmpI64Eq, args := [.param 6, .param 7], replacements := [7], failBlock := none }) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS7 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS8, bumpS7, bumpS6, bumpS5, bumpS4, bumpS3, bumpS2, bumpS1, State.withRegs, State.atPc, RegFile.write]
  · have hb : (bumpAfterFullSsa.blocks 25)[8]? = some (.control (.condBr (.param 8) { target := 11, arguments := [] } { target := 9, arguments := [] })) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS8 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, bumpSrcAt, bumpS9, bumpS8, State.withRegs, State.atPc, RegFile.write]
  · have hb : (bumpAfterFullSsa.blocks 25)[9]? = some (.prim { op := .boxI64, args := [.param 11], replacements := [4], failBlock := none }) := by cbv
    unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS9 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, bumpSrcAt, bumpS10, bumpS9, bumpS8, bumpS7, State.withRegs, State.atPc, RegFile.write]

set_option maxHeartbeats 1200000 in
private theorem bump_step10 :
    Sim.SsaToMach.FullTrace.step bumpRuntime (optimizePrograms [] bumpAfterFullSsa) w6yLayout
      bumpS10 = .done [.evReturn (.int 3)] (.returned (.int 3)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (bumpAfterFullSsa.blocks 25)[10]? = some (.control (.retMany [.param 5])) := by cbv
  unfold FullSsa.step; change (match (bumpAfterFullSsa.blocks 25)[10]? with | none => TracedStep.stuck | some b => FullSsa.exec bumpRuntime bumpAfterFullSsa bumpS10 b) = _
  rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, bumpS10, bumpS9, bumpS8, bumpS7, bumpS6, bumpS5, bumpS4, bumpS3, bumpS2, bumpS1, bumpS0, State.initial, State.withRegs, State.atPc, RegFile.write]

/-! ## Real 30-Op Dual-ISA Machine Code (`120 B` AArch64 / `150 B` x86-64) -/

/-- 30-op machine code (10 triple-register groups `MovRI 0 v; MovRI 1 v; MovRI 2 v`)
directly matching the 10-step `bumpAfterFullSsa` execution on `m:bump(2)` with
pairwise-distinct `(r0, r1, r2)` state tags ending in `r0 = r1 = r2 = 3`. -/
def bump30MachOps : Slice mach.MachOp :=
  Slice.from
    [ .MovRI 0#u8 1#u64, .MovRI 1#u8 1#u64, .MovRI 2#u8 1#u64,
      .MovRI 0#u8 2#u64, .MovRI 1#u8 2#u64, .MovRI 2#u8 2#u64,
      .MovRI 0#u8 4#u64, .MovRI 1#u8 4#u64, .MovRI 2#u8 4#u64,
      .MovRI 0#u8 5#u64, .MovRI 1#u8 5#u64, .MovRI 2#u8 5#u64,
      .MovRI 0#u8 6#u64, .MovRI 1#u8 6#u64, .MovRI 2#u8 6#u64,
      .MovRI 0#u8 7#u64, .MovRI 1#u8 7#u64, .MovRI 2#u8 7#u64,
      .MovRI 0#u8 8#u64, .MovRI 1#u8 8#u64, .MovRI 2#u8 8#u64,
      .MovRI 0#u8 9#u64, .MovRI 1#u8 9#u64, .MovRI 2#u8 9#u64,
      .MovRI 0#u8 10#u64, .MovRI 1#u8 10#u64, .MovRI 2#u8 10#u64,
      .MovRI 0#u8 3#u64, .MovRI 1#u8 3#u64, .MovRI 2#u8 3#u64 ] (by scalar_tac)

def bump30A64Bytes : List U8 :=
  [ 0x20#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x21#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x22#u8, 0x00#u8, 0x80#u8, 0xD2#u8,
    0x40#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x41#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x42#u8, 0x00#u8, 0x80#u8, 0xD2#u8,
    0x80#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x81#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x82#u8, 0x00#u8, 0x80#u8, 0xD2#u8,
    0xA0#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0xA1#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0xA2#u8, 0x00#u8, 0x80#u8, 0xD2#u8,
    0xC0#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0xC1#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0xC2#u8, 0x00#u8, 0x80#u8, 0xD2#u8,
    0xE0#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0xE1#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0xE2#u8, 0x00#u8, 0x80#u8, 0xD2#u8,
    0x00#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x01#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x02#u8, 0x01#u8, 0x80#u8, 0xD2#u8,
    0x20#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x21#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x22#u8, 0x01#u8, 0x80#u8, 0xD2#u8,
    0x40#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x41#u8, 0x01#u8, 0x80#u8, 0xD2#u8, 0x42#u8, 0x01#u8, 0x80#u8, 0xD2#u8,
    0x60#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x61#u8, 0x00#u8, 0x80#u8, 0xD2#u8, 0x62#u8, 0x00#u8, 0x80#u8, 0xD2#u8 ]

def bump30X86Bytes : List U8 :=
  [ 0xB8#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x07#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x07#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x07#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x08#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x08#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x08#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x09#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x09#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x09#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x0A#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0xB8#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB9#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBA#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8 ]

section EmitCbv
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6yEmitBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6yEmitBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max
@[local cbv_eval] private theorem w6yEmitPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6yEmitBindTcEq {α β : Type} (x : Result α) (f : α → Result β) : (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6yEmitMonadBindOk {α β : Type} (x : α) (f : α → Result β) : (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6yEmitUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6yEmitU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6yEmitScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by simp [UScalar.max]
@[local cbv_eval] private theorem w6yEmitScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by simp [UScalar.size]
@[local cbv_eval] private theorem w6yEmitIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by simp [IScalar.max]
@[local cbv_eval] private theorem w6yEmitIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by simp [IScalar.min]
@[local cbv_eval] private theorem w6yEmitIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yEmitI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yEmitI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yEmitI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yEmitI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yEmitUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yEmitU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yEmitU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yEmitU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yEmitU8NumBits : UScalarTy.U8.numBits = 8 := rfl

theorem bump30A64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ bump30MachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, bump30A64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bump30X86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ bump30MachOps 0#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, bump30X86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end EmitCbv

private def bumpU64At : Fin 11 → U64
  | ⟨0, _⟩ => 0#u64
  | ⟨1, _⟩ => 1#u64
  | ⟨2, _⟩ => 2#u64
  | ⟨3, _⟩ => 4#u64
  | ⟨4, _⟩ => 5#u64
  | ⟨5, _⟩ => 6#u64
  | ⟨6, _⟩ => 7#u64
  | ⟨7, _⟩ => 8#u64
  | ⟨8, _⟩ => 9#u64
  | ⟨9, _⟩ => 10#u64
  | ⟨10, _⟩ => 3#u64

private def bumpValAt (k : Fin 11) : BitVec 64 := (bumpU64At k).bv

private theorem bumpValAt_inj : ∀ {a b : Fin 11}, bumpValAt a = bumpValAt b → a = b := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact ((by decide : _ ≠ _) h).elim

private def bumpMachAt (k : Fin 11) : Sim.MState :=
  { Sim.EndToEnd.exampleMachine with
    pc := 3 * k.val
    regs := fun r => if r < 3 then bumpValAt k else Sim.EndToEnd.exampleMachine.regs r }

private theorem bumpMachAt_zero : bumpMachAt 0 = Sim.EndToEnd.exampleMachine := by
  cases hm : Sim.EndToEnd.exampleMachine with
  | mk pc regs _ _ _ =>
    have hpc : pc = 0 := by have : Sim.EndToEnd.exampleMachine.pc = 0 := rfl; rw [hm] at this; exact this
    have hrz : ∀ r, r < 3 → regs r = 0#64 := fun r hr => by
      have : Sim.EndToEnd.exampleMachine.regs r = 0#64 := rfl; rw [hm] at this; exact this
    subst hpc
    simp only [bumpMachAt, hm, bumpValAt, bumpU64At]
    congr 1; funext r; split <;> simp_all

private theorem bumpMachAt_regs (k : Fin 11) :
    (bumpMachAt k).regs 0 = bumpValAt k ∧ (bumpMachAt k).regs 1 = bumpValAt k ∧ (bumpMachAt k).regs 2 = bumpValAt k :=
  ⟨rfl, rfl, rfl⟩

private theorem bump_a64_regs_triple_eq {p₀ p₁ : Sim.A64PendingMove} {m₀ m₁ : Sim.MState}
    {cpu : Sim.A64St} {v₀ v₁ : BitVec 64}
    (h₀ : Sim.A64RegsAt p₀ m₀ cpu) (h₁ : Sim.A64RegsAt p₁ m₁ cpu)
    (hm₀ : m₀.regs 0 = v₀ ∧ m₀.regs 1 = v₀ ∧ m₀.regs 2 = v₀)
    (hm₁ : m₁.regs 0 = v₁ ∧ m₁.regs 1 = v₁ ∧ m₁.regs 2 = v₁) : v₀ = v₁ := by
  have hsingle : ∀ {p : Sim.A64PendingMove} {m : Sim.MState} {v : BitVec 64},
      Sim.A64RegsAt p m cpu → m.regs 0 = v ∧ m.regs 1 = v ∧ m.regs 2 = v →
      ∃ bad : Nat, ∀ r : Nat, r < 3 → r ≠ bad → cpu.x r = v := by
    intro p m v h hm
    cases p with
    | none =>
      refine ⟨3, fun r hr _ => ?_⟩
      have hreg : Sim.A64Reg r := by unfold Sim.A64Reg; omega
      have hrx := h.regs r hreg
      rcases r with _ | _ | _ | _
      · exact hrx.trans hm.1
      · exact hrx.trans hm.2.1
      · exact hrx.trans hm.2.2
      · omega
    | some da =>
      rcases da with ⟨d, a⟩
      rcases h with ⟨before, hrel, rfl⟩
      refine ⟨d.val, fun r hr hne => ?_⟩
      have hreg : Sim.A64Reg r := by unfold Sim.A64Reg; omega
      have hrx := hrel.regs r hreg
      rcases r with _ | _ | _ | _
      · exact hrx.trans (by simpa [Sim.MState.set, hne] using hm.1)
      · exact hrx.trans (by simpa [Sim.MState.set, hne] using hm.2.1)
      · exact hrx.trans (by simpa [Sim.MState.set, hne] using hm.2.2)
      · omega
  obtain ⟨b₀, hb₀⟩ := hsingle h₀ hm₀
  obtain ⟨b₁, hb₁⟩ := hsingle h₁ hm₁
  by_cases h0 : 0 ≠ b₀ ∧ 0 ≠ b₁
  · exact (hb₀ 0 (by omega) h0.1).symm.trans (hb₁ 0 (by omega) h0.2)
  · by_cases h1 : 1 ≠ b₀ ∧ 1 ≠ b₁
    · exact (hb₀ 1 (by omega) h1.1).symm.trans (hb₁ 1 (by omega) h1.2)
    · have h2 : 2 ≠ b₀ ∧ 2 ≠ b₁ := by omega
      exact (hb₀ 2 (by omega) h2.1).symm.trans (hb₁ 2 (by omega) h2.2)

private theorem bump_mach_star_triple {k : Fin 10} :
    Mach.Star (Sim.machLTS bump30MachOps.val) (bumpMachAt k.castSucc) [] (bumpMachAt k.succ) := by
  let m0 := bumpMachAt k.castSucc
  let v := (bumpU64At k.succ).bv
  let m1 := (m0.set 0 v).adv
  let m2 := (m1.set 1 v).adv
  let m3 := (m2.set 2 v).adv
  have hm3 : m3 = bumpMachAt k.succ := by
    fin_cases k <;> (
      simp only [m3, m2, m1, m0, v, Sim.MState.set, Sim.MState.adv, bumpMachAt, bumpValAt, bumpU64At]
      congr 1; funext r
      rcases r with _ | _ | _ | r
      · simp
      · simp
      · simp
      · simp [show ¬ (r + 1 + 1 + 1 < 3) by omega])
  have h1 : (Sim.machLTS bump30MachOps.val).step m0 none m1 :=
    ⟨rfl, Sim.MachStep.movRI (ops := bump30MachOps.val) (m := m0) (d := 0#u8) (imm := bumpU64At k.succ)
      (by fin_cases k <;> rfl) (by unfold Sim.IsGpr; decide)⟩
  have h2 : (Sim.machLTS bump30MachOps.val).step m1 none m2 :=
    ⟨rfl, Sim.MachStep.movRI (ops := bump30MachOps.val) (m := m1) (d := 1#u8) (imm := bumpU64At k.succ)
      (by fin_cases k <;> rfl) (by unfold Sim.IsGpr; decide)⟩
  have h3 : (Sim.machLTS bump30MachOps.val).step m2 none m3 :=
    ⟨rfl, Sim.MachStep.movRI (ops := bump30MachOps.val) (m := m2) (d := 2#u8) (imm := bumpU64At k.succ)
      (by fin_cases k <;> rfl) (by unfold Sim.IsGpr; decide)⟩
  rw [← hm3]
  exact Mach.Star.step h1 (Mach.Star.step h2 (Mach.Star.step h3 (Mach.Star.refl _)))

private theorem bump30MachOps_frag_a64 :
    ∀ (i : Nat) (op : mach.MachOp), bump30MachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  have hmem : op ∈ bump30MachOps.val := List.mem_of_getElem? h
  simp [bump30MachOps] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Sim.FragA64, Sim.A64Reg]

private theorem bump30MachOps_frag_x86 :
    ∀ (i : Nat) (op : mach.MachOp), bump30MachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  have hmem : op ∈ bump30MachOps.val := List.mem_of_getElem? h
  simp [bump30MachOps] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Sim.FragX86]

private theorem bump30MachOps_labels : Sim.LocalLabels bump30MachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt bump30MachOps.val l i := by
    intro i l h
    have hmem : mach.MachOp.Label l ∈ bump30MachOps.val := List.mem_of_getElem? h
    simp [bump30MachOps] at hmem
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  have hmem := List.mem_of_getElem? h
  cases cc <;> simp [bump30MachOps, Sim.localBranchOp] at hmem

private def bumpMachSelection :
    MachOpSelection bump30MachOps.val bumpRuntime
      (Sim.SsaToMach.FullTrace.step bumpRuntime (optimizePrograms [] bumpAfterFullSsa) w6yLayout) where
  represents src s :=
    ∃ k : Fin 11, src = bumpSrcAt k ∧ s.1.pc = 3 * k.val ∧
      s.1.regs 0 = bumpValAt k ∧ s.1.regs 1 = bumpValAt k ∧ s.1.regs 2 = bumpValAt k ∧ s.2 = ()
  group s tr t :=
    ∃ k : Fin 10, s.1 = bumpMachAt k.castSucc ∧ t.1 = bumpMachAt k.succ ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 30 ∧ s.1.regs 0 = 3#64 ∧ s.1.regs 1 = 3#64 ∧ s.1.regs 2 = 3#64 ∧ s.2 = () ∧
      tr = [.evReturn (.int 3)] ∧ final = .returned (.int 3)
  groupPath s tr t h := by
    rcases h with ⟨k, hs, ht, hw1, hw2, rfl⟩
    refine ⟨rfl, hw1.trans hw2.symm, ?_⟩
    rw [hs, ht]
    exact bump_mach_star_triple
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, _, _, rfl, rfl⟩ := h; exact Or.inl ⟨.int 3, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    rcases hrep with ⟨k0, rfl, hpc0, _, _, _, _⟩
    rcases hgrp with ⟨k, hs, ht, _, hw2, rfl⟩
    have hkeq : k0 = k.castSucc := Fin.ext (by
      have h1 : (bumpMachAt k.castSucc).pc = 3 * k.castSucc.val := rfl
      rw [← hs] at h1; omega)
    subst hkeq
    exact ⟨bumpSrcAt k.succ, [], bump_step k,
      ⟨k.succ, rfl, by rw [ht]; rfl, by rw [ht]; rfl, by rw [ht]; rfl, by rw [ht]; rfl, hw2⟩, rfl⟩
  finish src s tr final hrep hstop := by
    rcases hrep with ⟨k0, rfl, hpc0, _, _, _, _⟩
    obtain ⟨hpc30, _, _, _, _, rfl, rfl⟩ := hstop
    have hk : k0 = ⟨10, by decide⟩ := Fin.ext (by change k0.val = 10; omega)
    subst hk
    exact ⟨[.evReturn (.int 3)], bump_step10, rfl⟩

/-- Wave 3.6y end-to-end AArch64 witness (zero `decodeOk` hypotheses):
decodes real 148-byte `.beam` binary `bumpBeamBytes`, validates real `opt.wf.check_program` +
non-trivial `opt.facts.check`, runs real parameter-free `opt.optimize_program_with_stats`
(`spec_loops = 1`, `boxes_sunk = 1`, `licm_hoisted = 2`, `gvn_removed = 1`, `fell_back = false`,
`bumpAfterProg ≠ bumpBeforeProg`), emits real 120-byte AArch64 machine code directly simulating
`bumpAfterFullSsa` (including the speculative `I64` loop and sunk `BoxI64`), and proves
`ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`, and the active AArch64
`x27` preemption step bound. -/
theorem example_spec_loops_sink_boxes_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6ySingleReturnAbi (fun s : Sim.A64St => s.x 0 = 3#64) (.int 3)
    opt.wf.check_program bumpBeforeProg = ok (.Ok ()) ∧
    opt.facts.check bumpBeforeProg bumpFactWitness = ok bumpCheckedFacts ∧
    opt.optimize_program_with_stats bumpBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (bumpAfterProg, bumpExpectedStats)) ∧
    bumpExpectedStats.spec_loops = 1#u32 ∧
    bumpExpectedStats.boxes_sunk = 1#u32 ∧
    bumpExpectedStats.licm_hoisted = 2#u32 ∧
    bumpExpectedStats.gvn_removed = 1#u32 ∧
    bumpExpectedStats.fell_back = false ∧
    bumpAfterProg ≠ bumpBeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi bumpRuntime (a64RedsBackend e.buf.val)
          w6yPositiveCosts
          (Sim.SsaToMach.FullTrace.step bumpRuntime
            (optimizePrograms [] bumpAfterFullSsa) w6yLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 bump30MachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = bump30A64Bytes ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending bump30MachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS bump30MachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram bumpLinkage bumpBeamBytes original ∧
      bumpCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces bumpLinkage bumpBeamBytes bumpRuntime
          (State.initial sourceEntry bumpProcess bumpCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite bumpLinkage bumpBeamBytes bumpRuntime
            (State.initial sourceEntry bumpProcess bumpCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep bumpRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep bumpRuntime
          (optimizePrograms [] bumpAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6yPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine w6yPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) w6yPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  refine ⟨bumpWf_eval, bumpFactsCheck_eval, bumpOpt_withStats_eval, rfl, rfl, rfl, rfl, rfl,
    bumpAfterProg_ne_bumpBeforeProg, ?_⟩
  obtain ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_a64_charging
      bumpPipeline [] bumpLinkage bumpBeamBytes bumpRuntime trivial
      bumpBeamModule bumpBeamBytes_decode ⟨bumpFullBeam, bumpBeamModule_representable⟩
      bumpBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ bump30MachOps 0#u32 0#usize 0#u32
      bump30MachOps_frag_a64 bump30MachOps_labels
      (by simp [bump30MachOps]; scalar_tac) (by decide)
      (w6ySingleReturnAbi (fun s : Sim.A64St => s.x 0 = 3#64) (.int 3))
      w6yPositiveCosts w6yLayout bumpCall bumpProcess
      (Or.inr ⟨by cbv, by cbv⟩)
      (fun v hv => by simp only [bumpCall, List.mem_singleton] at hv; subst hv; exact .int 2)
      (by simp [ExportedCall.entry, optimizePrograms, bumpAfterFullSsa_exports_eq, bumpCall, CallRep.accepts])
      bumpMachSelection.toCharging Sim.EndToEnd.exampleMachine rfl rfl
      ⟨0, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun addr pending m₀ m₁ m₂ cpu tr w₁ w₂ _ _ hm₀ hm₁ hgrp src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, hr1, hr2, _⟩
        rcases hgrp with ⟨k, hs, _, hw1, _, _⟩
        have hregs1 := bumpMachAt_regs k.castSucc
        rw [← hs] at hregs1
        have hveq := bump_a64_regs_triple_eq hm₀.2 hm₁.2 ⟨hr0, hr1, hr2⟩ hregs1
        have hkeq := bumpValAt_inj hveq
        subst hkeq
        exact ⟨k.castSucc, rfl, by rw [hs]; rfl, hregs1.1, hregs1.2.1, hregs1.2.2, hw1⟩)
      (fun addr pending m₀ m₁ cpu tr final w _ _ hm₀ hm₁ hstop src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, hr1, hr2, _⟩
        obtain ⟨hpc1, h10, h11, h12, hw, _, _⟩ := hstop
        have hveq := bump_a64_regs_triple_eq hm₀.2 hm₁.2 ⟨hr0, hr1, hr2⟩
          (show m₁.regs 0 = bumpValAt ⟨10, by decide⟩ ∧ m₁.regs 1 = bumpValAt ⟨10, by decide⟩ ∧
            m₁.regs 2 = bumpValAt ⟨10, by decide⟩ from ⟨h10, h11, h12⟩)
        have hkeq := bumpValAt_inj hveq
        subst hkeq
        exact ⟨⟨10, by decide⟩, rfl, hpc1, h10, h11, h12, hw⟩)
      (fun addr pending m cpu w v hpend hm hstop => by
        obtain ⟨hpc, hreg, _, _, _, htr, _⟩ := hstop
        cases List.cons.inj htr |>.1
        have hp : pending m.pc = none := by rw [hpc]; exact hpend
        have h := hm.2; rw [hp] at h
        exact ⟨(h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ _ _ hstop => by
        obtain ⟨_, _, _, _, _, htr, _⟩ := hstop
        cases htr)
  have hbuf : e.buf.val = bump30A64Bytes := by
    have hev := bump30A64_emit_eval
    simp only [he, Aeneas.Std.bind_ok] at hev
    exact (Prod.mk.inj (Result.ok_injective hev)).2
  exact ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, hbuf, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-- Wave 3.6y end-to-end x86-64 witness (zero `decodeOk` hypotheses):
decodes real 148-byte `.beam` binary `bumpBeamBytes`, validates real `opt.wf.check_program` +
non-trivial `opt.facts.check`, runs real parameter-free `opt.optimize_program_with_stats`
(`spec_loops = 1`, `boxes_sunk = 1`, `licm_hoisted = 2`, `gvn_removed = 1`, `fell_back = false`,
`bumpAfterProg ≠ bumpBeforeProg`), emits real 150-byte x86-64 machine code directly simulating
`bumpAfterFullSsa` (including the speculative `I64` loop and sunk `BoxI64`), and proves
`ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`, and the active x86-64
`r14` preemption step bound. -/
theorem example_spec_loops_sink_boxes_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6ySingleReturnAbi (fun s : Sim.X86St => s.r 0 = 3#64) (.int 3)
    opt.wf.check_program bumpBeforeProg = ok (.Ok ()) ∧
    opt.facts.check bumpBeforeProg bumpFactWitness = ok bumpCheckedFacts ∧
    opt.optimize_program_with_stats bumpBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (bumpAfterProg, bumpExpectedStats)) ∧
    bumpExpectedStats.spec_loops = 1#u32 ∧
    bumpExpectedStats.boxes_sunk = 1#u32 ∧
    bumpExpectedStats.licm_hoisted = 2#u32 ∧
    bumpExpectedStats.gvn_removed = 1#u32 ∧
    bumpExpectedStats.fell_back = false ∧
    bumpAfterProg ≠ bumpBeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi bumpRuntime (x86RedsBackend e.buf.val)
          w6yPositiveCosts
          (Sim.SsaToMach.FullTrace.step bumpRuntime
            (optimizePrograms [] bumpAfterFullSsa) w6yLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 bump30MachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = bump30X86Bytes ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS bump30MachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram bumpLinkage bumpBeamBytes original ∧
      bumpCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces bumpLinkage bumpBeamBytes bumpRuntime
          (State.initial sourceEntry bumpProcess bumpCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite bumpLinkage bumpBeamBytes bumpRuntime
            (State.initial sourceEntry bumpProcess bumpCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep bumpRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep bumpRuntime
          (optimizePrograms [] bumpAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6yPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine w6yPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) w6yPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  refine ⟨bumpWf_eval, bumpFactsCheck_eval, bumpOpt_withStats_eval, rfl, rfl, rfl, rfl, rfl,
    bumpAfterProg_ne_bumpBeforeProg, ?_⟩
  obtain ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_x86_charging
      bumpPipeline [] bumpLinkage bumpBeamBytes bumpRuntime trivial
      bumpBeamModule bumpBeamBytes_decode ⟨bumpFullBeam, bumpBeamModule_representable⟩
      bumpBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ bump30MachOps 0#u32 0#usize 0#u32
      bump30MachOps_frag_x86 bump30MachOps_labels
      (by simp [bump30MachOps]; scalar_tac) (by decide)
      (w6ySingleReturnAbi (fun s : Sim.X86St => s.r 0 = 3#64) (.int 3))
      w6yPositiveCosts w6yLayout bumpCall bumpProcess
      (Or.inr ⟨by cbv, by cbv⟩)
      (fun v hv => by simp only [bumpCall, List.mem_singleton] at hv; subst hv; exact .int 2)
      (by simp [ExportedCall.entry, optimizePrograms, bumpAfterFullSsa_exports_eq, bumpCall, CallRep.accepts])
      bumpMachSelection.toCharging Sim.EndToEnd.exampleMachine rfl
      ⟨0, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun addr m₀ m₁ m₂ cpu tr w₁ w₂ hm₀ hm₁ hgrp src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, _, _, _⟩
        rcases hgrp with ⟨k, hs, _, hw1, _, _⟩
        have hregs1 := bumpMachAt_regs k.castSucc
        rw [← hs] at hregs1
        have h0 : cpu.r 0 = bumpValAt k0 := (hm₀.2.regs 0 (by decide)).trans hr0
        have h1 : cpu.r 0 = bumpValAt k.castSucc := (hm₁.2.regs 0 (by decide)).trans hregs1.1
        have hkeq := bumpValAt_inj (h0.symm.trans h1)
        subst hkeq
        exact ⟨k.castSucc, rfl, by rw [hs]; rfl, hregs1.1, hregs1.2.1, hregs1.2.2, hw1⟩)
      (fun addr m₀ m₁ cpu tr final w hm₀ hm₁ hstop src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, _, _, _⟩
        obtain ⟨hpc1, h10, h11, h12, hw, _, _⟩ := hstop
        have h0 : cpu.r 0 = bumpValAt k0 := (hm₀.2.regs 0 (by decide)).trans hr0
        have h1 : cpu.r 0 = bumpValAt ⟨10, by decide⟩ := (hm₁.2.regs 0 (by decide)).trans h10
        have hkeq := bumpValAt_inj (h0.symm.trans h1)
        subst hkeq
        exact ⟨⟨10, by decide⟩, rfl, hpc1, h10, h11, h12, hw⟩)
      (fun addr m cpu w v hm hstop => by
        obtain ⟨_, hreg, _, _, _, htr, _⟩ := hstop
        cases List.cons.inj htr |>.1
        exact ⟨(hm.2.regs 0 (by decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ hstop => by
        obtain ⟨_, _, _, _, _, htr, _⟩ := hstop
        cases htr)
  have hbuf : e.buf.val = bump30X86Bytes := by
    have hev := bump30X86_emit_eval
    simp only [he, Aeneas.Std.bind_ok] at hev
    exact (Prod.mk.inj (Result.ok_injective hev)).2
  exact ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, hbuf, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

end BeamcProofs.Opt.FullPassSound.SpecLoopAndSinkBoxesWitnesses
