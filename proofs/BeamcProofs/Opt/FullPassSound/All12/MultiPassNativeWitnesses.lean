import BeamcProofs.Opt.FullPassSound.All12.MultiPassStages
import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaCharging
import BeamcProofs.Sim.EndToEnd.ExampleOps
import BeamcProofs.Opt.FullPassSound.All12.WitnessLayout

set_option Elab.async false

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventFinal EventPath EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace exampleOps example_ops_get example_labels
  exampleMachine a64Init a64Init_match x86Init x86Init_match)
open WitnessInputs

private theorem multiPassTarget_step0 :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassTarget)
      witnessRegisterPlacement (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
      .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  change FullSsa.step identityRuntime (eliminateSelfCopies (foldIntegers afterMergeBlocksFullSsa))
    (State.initial ⟨0, 0⟩ identityProcess [.int 42]) = _
  rw [eliminateSelfCopies_step, foldIntegers_step]
  exact afterMergeBlocksFullSsa_step0 identityRuntime identityProcess (.int 42)

private theorem multiPassTarget_entry :
    identityCall.entry (optimizePrograms [] multiPassTarget) = some ⟨0, 0⟩ := rfl

private theorem multiPassTarget_linked :
    (optimizePrograms [] multiPassTarget).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem multiPassTarget_validCall :
    identityCall.ValidFor (optimizePrograms [] multiPassTarget) := by
  intro v hv
  simp only [identityCall, List.mem_singleton] at hv
  subst hv
  exact .int 42

/-- Single ISA-independent `MachOpSelection` shared by BOTH AArch64 and x86-64
5-family multi-pass emitted-ISA witnesses. -/
private noncomputable def multiPassMachOpSelection :
    MachOpSelection exampleOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassTarget) witnessRegisterPlacement) where
  represents src s :=
    src = State.initial ⟨0, 0⟩ identityProcess [.int 42] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()
  group _ _ _ := False
  stops s tr final :=
    s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = () ∧
      tr = [.evReturn (.int 42)] ∧ final = .returned (.int 42)
  groupPath _ _ _ h := h.elim
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 42, rfl, rfl⟩
  step _ _ _ _ _ h := h.elim
  finish src s tr final hrep hstop := by
    obtain ⟨rfl, _, _, _⟩ := hrep
    obtain ⟨_, _, _, rfl, rfl⟩ := hstop
    exact ⟨[.evReturn (.int 42)], multiPassTarget_step0, rfl⟩

private def mpSingleReturnAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 0
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = .int 42
    otherEvent := fun _ _ _ _ _ => False }

/-- Complete Part 2 AArch64 witness: decodes real 104-byte `.beam` bytes
`identityBeamBytes` via `beam.decode_module` (ZERO decode hypotheses!),
runs ALL FIVE distinct families of real Aeneas-extracted passes
(`opt.escape.apply` → `opt.rewrite.remove_unreachable` →
`opt.rewrite.forward_single_pred_params` → `opt.rewrite.merge_blocks` →
`opt.fold.canon_cmps`) + `mpFoldProgramPass` + `mpSelfCopyProgramPass`, and emits
AArch64 machine code via `encode.aarch64.emit_ops` under positive `positiveCosts`. -/
theorem example_multipass_chain_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mpSingleReturnAbi (fun _ : Sim.A64St => True)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassTarget) witnessRegisterPlacement))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exampleOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassTarget)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_production_pipeline_to_a64_charging multiPassPipeline [] identityLinkage
    identityBeamBytes identityRuntime trivial concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (mpSingleReturnAbi (fun _ : Sim.A64St => True)) positiveCosts witnessRegisterPlacement
    identityCall identityProcess multiPassTarget_linked multiPassTarget_validCall
    multiPassTarget_entry multiPassMachOpSelection.toCharging exampleMachine rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hgrp _ _ => hgrp.elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hstop _ hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      obtain ⟨rfl, _, _, _⟩ := hrep
      exact ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨trivial, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Complete Part 2 x86-64 witness: decodes real 104-byte `.beam` bytes
`identityBeamBytes` via `beam.decode_module` (ZERO decode hypotheses!),
runs ALL FIVE distinct families of real Aeneas-extracted passes
(`opt.escape.apply` → `opt.rewrite.remove_unreachable` →
`opt.rewrite.forward_single_pred_params` → `opt.rewrite.merge_blocks` →
`opt.fold.canon_cmps`) + `mpFoldProgramPass` + `mpSelfCopyProgramPass`, and emits
x86-64 machine code via `encode.x86_64.emit_ops` under positive `positiveCosts`. -/
theorem example_multipass_chain_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mpSingleReturnAbi (fun _ : Sim.X86St => True)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassTarget) witnessRegisterPlacement))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassTarget)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    simp [Sim.FragX86]
  exact beam_bytes_after_production_pipeline_to_x86_charging multiPassPipeline [] identityLinkage
    identityBeamBytes identityRuntime trivial concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (mpSingleReturnAbi (fun _ : Sim.X86St => True)) positiveCosts witnessRegisterPlacement
    identityCall identityProcess multiPassTarget_linked multiPassTarget_validCall
    multiPassTarget_entry multiPassMachOpSelection.toCharging exampleMachine rfl
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ hgrp _ _ => hgrp.elim)
    (fun _ _ _ _ _ _ _ _ _ hstop _ hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      obtain ⟨rfl, _, _, _⟩ := hrep
      exact ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨trivial, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
