import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaCharging
import BeamcProofs.Opt.FullPassSound.All12.WitnessInputs
import BeamcProofs.Sim.EndToEnd.ExampleOps
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode.Exit
import BeamcProofs.Opt.FullPassSound.All12.WitnessLayout

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open Opt.Extracted
open WitnessInputs

/-! ## Part 2: Concrete Non-Vacuous Exception Exit (`Event.evExit` + Non-Vacuous `abi.exitAt`) Dual-ISA Witnesses -/

def exitFullBeam : FullBeam.Program :=
  (projectModule arithConstLinkage exitBeamModule []).get (by rfl)

theorem exitBeamModule_representable :
    DecodedModuleRefines arithConstLinkage exitBeamModule exitFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule arithConstLinkage exitBeamModule [] = some exitFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule arithConstLinkage exitBeamModule literals)) = ok (some exitFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def exitFullSsa : FullSsa.Program :=
  compile exitFullBeam

theorem exitBeamBytes_decodeToFullSsa :
    decodeToFullSsa arithConstLinkage exitBeamBytes = ok (.Ok (some exitFullSsa)) := by
  have hmod : moduleToFullBeam arithConstLinkage exitBeamModule = ok (some exitFullBeam) :=
    exitBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [exitBeamBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

/-- Concrete `badarith` exception value raised by `exitBeamBytes`. -/
def badarithExc : Exception := ⟨.error, .atom 6, .nil⟩

private theorem exitFullSsa_step0 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] exitFullSsa) witnessRegisterPlacement
      (State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]) =
      .next [] ((State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb2 : (exitFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
  unfold FullSsa.step
  change (match (exitFullSsa.blocks 25)[2]? with | none => _ | some b => _) = _
  rw [hb2]
  simp [FullSsa.exec, FullSsa.execTerm, jump, State.initial, State.atPc]

private theorem exitFullSsa_step1 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] exitFullSsa) witnessRegisterPlacement
      ((State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3) =
      .done [.evExit badarithExc] (.exited badarithExc) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb3 : (exitFullSsa.blocks 25)[3]? =
      some (.prim { op := .add, args := [.constant (.atom 25), .constant (.int 12)],
                    replacements := [0], failBlock := none }) := by cbv
  unfold FullSsa.step
  change (match (exitFullSsa.blocks 25)[3]? with | none => _ | some b => _) = _
  rw [hb3]
  have hbad : Prim.eval arithConstRuntime 25 arithProcess Prim.add [.atom 25, .int 12] =
      .failed badarithExc arithProcess [] := rfl
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    State.initial, State.atPc, hbad, State.raise, unwind, TracedStep.prepend]

private theorem exitTarget_entry :
    arithCall.entry (optimizePrograms [] exitFullSsa) = some ⟨25, 2⟩ := by cbv

private theorem exitTarget_linked :
    (optimizePrograms [] exitFullSsa).RuntimeLinked arithConstRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem exitTarget_validCall :
    arithCall.ValidFor (optimizePrograms [] exitFullSsa) := by
  intro v hv
  simp only [arithCall, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact .int 20
  · exact .int 22

/-- Concrete machine op loading `atomBadarith = 6` into register 0 for the
non-vacuous exception-exit witness. -/
def exitMachOps : Slice mach.MachOp :=
  Slice.from [.MovRI 0#u8 6#u64] (by scalar_tac)

theorem exit_ops_get {i : Nat} {op : mach.MachOp} (h : exitMachOps.val[i]? = some op) :
    op = .MovRI 0#u8 6#u64 := by
  change ([mach.MachOp.MovRI 0#u8 6#u64] : List mach.MachOp)[i]? = some op at h
  cases i <;> simp_all

theorem exit_labels : Sim.LocalLabels exitMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt exitMachOps.val l i := by
    intro i l h; cases exit_ops_get h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  have h' := exit_ops_get h
  cases cc <;> cases h'

theorem exit_op_run :
    Mach.Star (Sim.machLTS exitMachOps.val) Sim.EndToEnd.exampleMachine []
      (Sim.EndToEnd.exampleMachine.set 0 6).adv := by
  have hstep : (Sim.machLTS exitMachOps.val).step Sim.EndToEnd.exampleMachine none
      (Sim.EndToEnd.exampleMachine.set 0 6).adv :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 6#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step hstep (Mach.Star.refl _)

/-- Non-vacuous exception-exit ABI: requires `done s` (checking the emitted CPU
register holding `atomBadarith = 6`) AND `e = badarithExc`. -/
private def exitSingleAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun s e => done s ∧ e = badarithExc
    returnAt := fun _ _ => False
    otherEvent := fun _ _ _ _ _ => False }

private noncomputable def exitMachOpSelection :
    MachOpSelection exitMachOps.val arithConstRuntime
      (Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] exitFullSsa) witnessRegisterPlacement) where
  represents src s :=
    (src = State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = (State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3 ∧
      s.1.pc = 1 ∧ s.1.regs 0 = 6 ∧ s.2 = ())
  group s tr t :=
    s.1 = Sim.EndToEnd.exampleMachine ∧
      t.1 = (Sim.EndToEnd.exampleMachine.set 0 6).adv ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 1 ∧ s.1.regs 0 = 6 ∧ s.2 = () ∧
      tr = [.evExit badarithExc] ∧ final = .exited badarithExc
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    exact ⟨rfl, hw.trans hw'.symm, by rw [hs, ht]; exact exit_op_run⟩
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inr ⟨badarithExc, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨(State.initial ⟨25, 2⟩ arithProcess [.int 20, .int 22]).atPc 3, [],
        exitFullSsa_step0, Or.inr ⟨rfl, by rw [ht]; rfl, by rw [ht]; rfl, hw'⟩, rfl⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · exact ⟨[.evExit badarithExc], exitFullSsa_step1, rfl⟩

/-- Concrete **AArch64** non-vacuous exception-exit witness from real 148-byte
`exitBeamBytes` (zero `decodeOk` hypotheses!): genuinely triggers `Event.evExit badarithExc`
and **non-vacuously proves `abi.exitAt cpu badarithExc`** (`cpu.x 0 = 6`) from
the emitted AArch64 machine code with active `x27` preemption bound. -/
theorem example_badarith_exit_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := exitSingleAbi (fun s : Sim.A64St => s.x 0 = 6)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] exitFullSsa) witnessRegisterPlacement))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exitMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exitMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exitMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage exitBeamBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage exitBeamBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage exitBeamBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] exitFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exitMachOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h; rw [exit_ops_get h]; change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  exact beam_bytes_after_production_pipeline_to_a64_charging
    (ProductionPipeline.nil (contract := fun _ => True) _) [] arithConstLinkage exitBeamBytes arithConstRuntime trivial
    exitBeamModule exitBeamBytes_decode
    ⟨exitFullBeam, exitBeamModule_representable⟩ exitBeamBytes_decodeToFullSsa
    e0 exitMachOps 0#u32 0#usize 0#u32 hf exit_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (exitSingleAbi (fun s : Sim.A64St => s.x 0 = 6)) positiveCosts witnessRegisterPlacement
    arithCall arithProcess exitTarget_linked exitTarget_validCall exitTarget_entry
    exitMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h6, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hlast)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 6 := by rw [← hm1r, ← hreg, h6]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 6 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)
    (fun addr pending m cpu w e hlast hm hstop => by
      obtain ⟨hmPc, hm6, _, htr, _⟩ := hstop
      cases htr
      have hmMatch := ((Sim.a64_fused_match_boundary (hmPc ▸ hlast)).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm6, rfl⟩)

/-- Concrete **x86-64** non-vacuous exception-exit witness from real 148-byte
`exitBeamBytes` (zero `decodeOk` hypotheses!): genuinely triggers `Event.evExit badarithExc`
and **non-vacuously proves `abi.exitAt cpu badarithExc`** (`cpu.r 0 = 6`) from
the emitted x86-64 machine code with active `r14` preemption bound. -/
theorem example_badarith_exit_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := exitSingleAbi (fun s : Sim.X86St => s.r 0 = 6)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] exitFullSsa) witnessRegisterPlacement))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exitMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exitMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage exitBeamBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage exitBeamBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage exitBeamBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] exitFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exitMachOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h; rw [exit_ops_get h]; simp [Sim.FragX86]
  exact beam_bytes_after_production_pipeline_to_x86_charging
    (ProductionPipeline.nil (contract := fun _ => True) _) [] arithConstLinkage exitBeamBytes arithConstRuntime trivial
    exitBeamModule exitBeamBytes_decode
    ⟨exitFullBeam, exitBeamModule_representable⟩ exitBeamBytes_decodeToFullSsa
    e0 exitMachOps 0#u32 0#usize 0#u32 hf exit_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (exitSingleAbi (fun s : Sim.X86St => s.r 0 = 6)) positiveCosts witnessRegisterPlacement
    arithCall arithProcess exitTarget_linked exitTarget_validCall exitTarget_entry
    exitMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h6, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 6 := by rw [← hm1r, ← hreg, h6]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 6 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 6) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)
    (fun addr m cpu w e hm hstop => by
      obtain ⟨_, hm6, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm6, rfl⟩)

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
