import BeamcProofs.Opt.FullPassSound.All12.NativeRefinement
import BeamcProofs.Sim.EndToEnd.A64
import BeamcProofs.Sim.EndToEnd.X86
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.X86Reds
import BeamcProofs.Opt.FullPassSound.All12.YieldLoopModel
import BeamcProofs.Opt.FullPassSound.All12.EmittedLoopEncoding
import BeamcProofs.Opt.FullPassSound.All12.WitnessLayout

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventFinal EventPath EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open WitnessInputs

/-! ## Part 1 (continued): Dual-ISA real `Event.evYield` preemption + diverging infinite trace witnesses -/

/-- Non-vacuous positive reduction cost map for `loopA64Bytes` and `loopX86Bytes`:
charges 1 reduction at loop header `pc = 0`, and no charge at the unconditional
back-edge jump (`pc = 8` on AArch64, `pc = 10` on x86-64). -/
def loopRedsCosts : Nat → Option Nat := fun pc => if pc = 0 then some 1 else none

theorem loopRedsCosts_pos : ∀ pc cost, loopRedsCosts pc = some cost → 1 ≤ cost := by
  intro pc cost h
  by_cases hp : pc = 0
  · simp [loopRedsCosts, hp] at h; omega
  · simp [loopRedsCosts, hp] at h

/-- AArch64 loop step state update (both taken `B.LE -4` and fallthrough `B -8`
return to `pc = 0` with `x 27` decremented by 1 and `nzcv = subFlags (s.x 27) 1`). -/
private def a64LoopStepCpu (s : Sim.A64St) : Sim.A64St :=
  let a := s.x 27
  let b := (1#12 : BitVec 12).setWidth 64
  { s with pc := 0, x := Function.update s.x 27 (a - b), nzcv := Sim.subFlags a b }

private def a64LoopStepTrace (s : Sim.A64St) : Trace :=
  yieldTrace (Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13)

private def a64LoopInitCpu : Sim.A64St :=
  { pc := 0
    x := Function.update (fun _ => 0#64) 27 1#64
    sp := 0#64
    nzcv := ⟨false, false, false, false⟩ }

private def a64LoopSeq : Nat → Sim.A64St
  | 0 => a64LoopInitCpu
  | n + 1 => a64LoopStepCpu (a64LoopSeq n)

private theorem a64LoopSeq_pc (n : Nat) : (a64LoopSeq n).pc = 0 := by
  cases n <;> rfl

private theorem a64Loop_fetch0 : Sim.fetch32 loopA64Bytes 0 = some 0xF100077B#32 := by decide
private theorem a64Loop_decode0 :
    BeamcProofs.A64.decodeA64 0xF100077B#32 = some (.addSubImm true true false 27 27 1#12) := by decide
private theorem a64Loop_fetch4 : Sim.fetch32 loopA64Bytes 4 = some 0x54FFFFED#32 := by decide
private theorem a64Loop_decode4 :
    BeamcProofs.A64.decodeA64 0x54FFFFED#32 = some (.bcond 13 (-1#19)) := by decide
private theorem a64Loop_fetch8 : Sim.fetch32 loopA64Bytes 8 = some 0x17FFFFFE#32 := by decide
private theorem a64Loop_decode8 :
    BeamcProofs.A64.decodeA64 0x17FFFFFE#32 = some (.branch false (-2#26)) := by decide
private theorem a64Loop_bcond_target : Sim.brTarget 4 (-1#19 : BitVec 19).toInt = some 0 := by decide
private theorem a64Loop_b_target : Sim.brTarget 8 (-2#26 : BitVec 26).toInt = some 0 := by decide

private theorem a64Loop_reduction_taken {s : Sim.A64St} (hpc : s.pc = 0)
    (htaken : Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = true) :
    Sim.A64Reduction loopA64Bytes s 1 true (a64LoopStepCpu s) := by
  let debited : Sim.A64St :=
    { s with
      pc := s.pc + 4
      x := Function.update s.x 27 (s.x 27 - (1#12 : BitVec 12).setWidth 64)
      nzcv := Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64) }
  refine ⟨1#12, -1#19, 0xF100077B#32, 0x54FFFFED#32, rfl,
    hpc.symm ▸ a64Loop_fetch0, a64Loop_decode0,
    hpc.symm ▸ a64Loop_fetch4, a64Loop_decode4, htaken.symm, ?_⟩
  have hbr := Sim.ExecA64.bcondTaken (s := debited) (cond := 13) (imm19 := -1#19)
    htaken (by simpa [debited, hpc] using a64Loop_bcond_target)
  exact hbr

private theorem a64Loop_reduction_notTaken {s : Sim.A64St} (hpc : s.pc = 0)
    (hnot : Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = false) :
    ∃ mid,
      Sim.A64Reduction loopA64Bytes s 1 false mid ∧
      mid.pc = 8 ∧
      (a64LTS loopA64Bytes).step mid none (a64LoopStepCpu s) := by
  let debited : Sim.A64St :=
    { s with
      pc := s.pc + 4
      x := Function.update s.x 27 (s.x 27 - (1#12 : BitVec 12).setWidth 64)
      nzcv := Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64) }
  have hmidPc : debited.adv.pc = 8 := by simp [debited, Sim.A64St.adv, hpc]
  refine ⟨debited.adv, ?_, hmidPc, ?_⟩
  · refine ⟨1#12, -1#19, 0xF100077B#32, 0x54FFFFED#32, rfl,
      hpc.symm ▸ a64Loop_fetch0, a64Loop_decode0,
      hpc.symm ▸ a64Loop_fetch4, a64Loop_decode4, hnot.symm, ?_⟩
    exact Sim.ExecA64.bcondNot (s := debited) (cond := 13) (imm19 := -1#19) hnot
  · have hbr := Sim.ExecA64.branch (s := debited.adv) (imm26 := -2#26)
      (by simpa [hmidPc] using a64Loop_b_target)
    exact Sim.a64_step (hmidPc.symm ▸ a64Loop_fetch8) a64Loop_decode8
      (by simpa [debited, Sim.A64St.adv, a64LoopStepCpu] using hbr)

private theorem a64Loop_init_taken :
    Sim.condHolds (Sim.subFlags (a64LoopInitCpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = true := by
  decide

private theorem loopA64Ops_frag : ∀ (i : Nat) (op : mach.MachOp), loopA64Ops.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · cases h; trivial
  · cases h; simp [Sim.FragA64, Sim.A64Reg]
  · cases h; simp [Sim.FragA64, Sim.MachIntCond]; intro _ _; rfl
  · cases h; trivial
  · exfalso; simp [loopA64Ops, Slice.from_val] at h

private theorem loopA64Ops_labels : Sim.LocalLabels loopA64Ops.val 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h
    rcases i with _ | _ | _ | _ | i
    · cases h; decide
    · cases h
    · cases h
    · cases h
    · cases h
  · intro i j l hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all [loopA64Ops, Sim.LabelAt]
  · intro i cc l h
    rcases i with _ | _ | _ | _ | i
    · cases cc <;> cases h
    · cases cc <;> cases h
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases h

private theorem loopX86Ops_frag : ∀ (i : Nat) (op : mach.MachOp), loopX86Ops.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · cases h; trivial
  · cases h; simp [Sim.FragX86]
  · cases h; simp [Sim.FragX86, Sim.MachIntCond]; intro _ _; rfl
  · cases h; trivial
  · exfalso; simp [loopX86Ops, Slice.from_val] at h

private theorem loopX86Ops_labels : Sim.LocalLabels loopX86Ops.val 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h
    rcases i with _ | _ | _ | _ | i
    · cases h; decide
    · cases h
    · cases h
    · cases h
    · cases h
  · intro i j l hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all [loopX86Ops, Sim.LabelAt]
  · intro i cc l h
    rcases i with _ | _ | _ | _ | i
    · cases cc <;> cases h
    · cases cc <;> cases h
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases h

private def loopCall : ExportedCall :=
  { modAtom := 0, funAtom := 1, args := [.int 0] }

private def loopA64Abi (World : Type) : EventABI Sim.A64St World where
  definingModule := fun _ => 0
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  returnAt := fun _ _ => False
  exitAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False

private def loopX86Abi (World : Type) : EventABI Sim.X86St World where
  definingModule := fun _ => 0
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  returnAt := fun _ _ => False
  exitAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False

private theorem loopTargetSsa_entry :
    loopCall.entry (optimizePrograms [] loopTargetSsa) = some ⟨0, 0⟩ := rfl

private theorem loopTargetSsa_linked :
    (optimizePrograms [] loopTargetSsa).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem loopTargetSsa_valid :
    loopCall.ValidFor (optimizePrograms [] loopTargetSsa) := by
  intro v hv
  simp only [loopCall, List.mem_singleton] at hv
  subst hv
  exact .int 0

private theorem loopTargetSsa_fullTrace_step (st : State Unit)
    (hm : st.currentModule = 0) (hpc : st.frame.point.pc = 0)
    (hreg0 : ∃ v, st.frame.regs 0 = some v) :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) witnessRegisterPlacement st =
      .next (st.charge identityRuntime 1).1 ((st.charge identityRuntime 1).2.atPc 0) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have h := loopTargetSsa_step0 identityRuntime st hm hpc hreg0
  rcases hch : st.charge identityRuntime 1 with ⟨tr, next⟩
  simpa [optimizePrograms, hch] using h

private theorem eraseYields_charge {World : Type} (runtime : Runtime World) (st : State World) :
    eraseYields (st.charge runtime 1).1 = [] := by
  unfold State.charge
  rcases h : charge runtime.sliceReds st.process.reds 1 with ⟨tr, reds⟩
  unfold charge at h
  split at h <;> cases h <;> rfl

/-- Complete dual-ISA Part 1 witness (AArch64): decodes real 104-byte `.beam`
bytes `loopBeamBytes` via `beam.decode_module` (zero decode hypotheses!),
runs `loopPipeline`, emits real 12-byte AArch64 reduction-checking loop code
`loopA64Bytes` via `encode.aarch64.emit_ops`, and proves for ANY `process`:
1. Genuine `Event.evYield` observed on the emitted bytes via `SelectedTrace`
   AND via a 1-step `EventReductionRun` (`A64Reduction` with `taken = true`);
2. Non-trivial diverging infinite native execution `(nativeStates, nativeEvents)`
   with `nativeEvents 0 = [.evYield]` refining a `byteInfinite` source trace
   with exact `VisiblePrefix` equivalence;
3. Active AArch64 `x27` soft-realtime preemption step bound under `loopRedsCosts`. -/
theorem example_yield_infinite_loop_to_a64 (process : Process Unit) :
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
          (a64RedsBackend e.buf.val) loopRedsCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) witnessRegisterPlacement))
        (native : EventState Sim.A64St Unit)
        (nativeStates : Nat → EventState Sim.A64St Unit)
        (nativeEvents : Nat → Trace),
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = loopA64Bytes ∧
      Mach.ForwardSim (Sim.machLTS loopA64Ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage loopBeamBytes original ∧
      loopCall.entry (compile original) = some sourceEntry ∧
      nativeStates 0 = native ∧
      nativeEvents 0 = [Event.evYield] ∧
      (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) ∧
      SelectedTrace selected.group selected.stops native [Event.evYield] ∧
      EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts 1 native.cpu [Event.evYield] (nativeStates 1).cpu ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage loopBeamBytes identityRuntime (State.initial sourceEntry process loopCall.args)) ∧
      (∃ sourceStates sourceEvents,
        byteInfinite identityLinkage loopBeamBytes identityRuntime
          (State.initial sourceEntry process loopCall.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (∀ R, Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine loopRedsCosts) R →
        ∀ n before trace after, EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  obtain ⟨out, e, addr, pending, he, hb, _, _, _, hsim⟩ :=
    Sim.a64_emit_ops_sim ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32
      loopA64Ops_frag loopA64Ops_labels (by simp [loopA64Ops]; scalar_tac) (by decide)
  have heBuf : e.buf.val = loopA64Bytes := by
    have h := loopA64_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = loopA64Bytes).2
  let sel : TraceSelection (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
      (a64RedsBackend e.buf.val) loopRedsCosts
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) witnessRegisterPlacement) :=
    { represents := fun src s =>
        src.currentModule = 0 ∧ src.frame.point.pc = 0 ∧
          (∃ v, src.frame.regs 0 = some v) ∧ s.cpu.pc = 0
      group := fun s tr t =>
        s.cpu.pc = 0 ∧ t.cpu = a64LoopStepCpu s.cpu ∧ t.world = s.world ∧
          tr = a64LoopStepTrace s.cpu
      stops := fun _ _ _ => False
      groupPath := fun s tr t ⟨hpc, ht, hw, htr⟩ => by
        rcases s with ⟨scpu, sw⟩
        rcases t with ⟨tcpu, tw⟩
        dsimp at hpc ht hw
        rw [htr, ht, hw]
        unfold a64LoopStepTrace
        cases hcond : Sim.condHolds (Sim.subFlags (scpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 with
        | true =>
          have hred := a64Loop_reduction_taken hpc hcond
          rw [← heBuf] at hred
          have hedge : EventEdge (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace true) ⟨a64LoopStepCpu scpu, sw⟩ :=
            EventEdge.reduction (by simp [a64RedsBackend, loopRedsCosts, hpc]) hred
          simpa using EventPath.step hedge (EventPath.refl _)
        | false =>
          obtain ⟨mid, hred, hmidPc, hstep⟩ := a64Loop_reduction_notTaken hpc hcond
          rw [← heBuf] at hred hstep
          have he1 : EventEdge (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace false) ⟨mid, sw⟩ :=
            EventEdge.reduction (by simp [a64RedsBackend, loopRedsCosts, hpc]) hred
          have he2 : EventEdge (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts
              ⟨mid, sw⟩ [] ⟨a64LoopStepCpu scpu, sw⟩ :=
            EventEdge.instruction (by simp [a64RedsBackend, loopRedsCosts, hmidPc]) hstep
          simpa [yieldTrace] using EventPath.step he1 (EventPath.step he2 (EventPath.refl _))
      stopPath := fun _ _ _ h => h.elim
      step := fun src s tr t ⟨hm, hpcSrc, hreg0, _⟩ ⟨_, ht, _, htr⟩ => by
        refine ⟨(src.charge identityRuntime 1).2.atPc 0, (src.charge identityRuntime 1).1,
          loopTargetSsa_fullTrace_step src hm hpcSrc hreg0, ?_, ?_⟩
        · refine ⟨by simp [State.atPc, State.charge]; exact hm, rfl,
            by simpa [State.atPc, State.charge] using hreg0, ?_⟩
          rw [ht]; rfl
        · rw [htr]
          have h1 : eraseYields (a64LoopStepTrace s.cpu) = [] := by
            unfold a64LoopStepTrace
            cases Sim.condHolds (Sim.subFlags (s.cpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 <;> rfl
          exact h1.trans (eraseYields_charge identityRuntime src).symm
      finish := fun _ _ _ _ _ h => h.elim }
  obtain ⟨original, sourceEntry, hbyteProg, hsrcEntry, hfin, hinf, _, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_native loopPipeline [] identityLinkage loopBeamBytes identityRuntime
      trivial loopBeamModule loopBeamBytes_decode ⟨loopFullBeam, loopBeamModule_representable⟩
      (loopBeamBytes_decodeToFullSsa loopBeamBytes_decode) sel loopCall process
      loopTargetSsa_linked loopTargetSsa_valid loopTargetSsa_entry
      (native := ⟨a64LoopInitCpu, process.world⟩) ⟨rfl, rfl, ⟨.int 0, rfl⟩, rfl⟩
  let nativeStates : Nat → EventState Sim.A64St Unit := fun n => ⟨a64LoopSeq n, process.world⟩
  let nativeEvents : Nat → Trace := fun n => a64LoopStepTrace (a64LoopSeq n)
  have hstepAll : ∀ n, sel.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1)) := by
    intro n
    exact ⟨a64LoopSeq_pc n, rfl, rfl, rfl⟩
  have hev0 : nativeEvents 0 = [Event.evYield] := by
    show yieldTrace (Sim.condHolds (Sim.subFlags (a64LoopInitCpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13) = [Event.evYield]
    rw [a64Loop_init_taken]; rfl
  have hselYield : SelectedTrace sel.group sel.stops ⟨a64LoopInitCpu, process.world⟩ [Event.evYield] := by
    have h0 : sel.group ⟨a64LoopInitCpu, process.world⟩ [Event.evYield] (nativeStates 1) := by
      rw [← hev0]; exact hstepAll 0
    have hstep := SelectedTrace.step (stops := sel.stops) h0 (SelectedTrace.empty _)
    simpa using hstep
  have hrunYield : EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts 1
      a64LoopInitCpu [Event.evYield] (nativeStates 1).cpu := by
    have hred := a64Loop_reduction_taken (s := a64LoopInitCpu) rfl a64Loop_init_taken
    rw [← heBuf] at hred
    have hrstep : Sim.RedsStep (a64RedsBackend e.buf.val) loopRedsCosts
        a64LoopInitCpu (Sim.redsEvent true) (a64LoopStepCpu a64LoopInitCpu) :=
      Sim.RedsStep.check (by simp [a64RedsBackend, loopRedsCosts, a64LoopInitCpu]) hred
    simpa [yieldTrace, nativeStates, a64LoopSeq] using
      EventReductionRun.cons hrstep (EventReductionRun.nil _)
  exact ⟨out, e, addr, pending, original, sourceEntry, sel, ⟨a64LoopInitCpu, process.world⟩,
    nativeStates, nativeEvents, he, hb, heBuf, hsim, hbyteProg, hsrcEntry,
    rfl, hev0, hstepAll, hselYield, hrunYield, hfin,
    hinf nativeStates nativeEvents rfl hstepAll,
    fun R hcert n before trace after run noYield =>
      hbound R loopRedsCosts_pos hcert n before trace after run noYield⟩

/-! ### x86-64 real `Event.evYield` preemption + diverging infinite trace witness -/

private def x86LoopStepCpu (s : Sim.X86St) : Sim.X86St :=
  { (s.alu .Sub 14 (BitVec.ofNat 64 1)) with pc := 0 }

private def x86LoopStepTrace (s : Sim.X86St) : Trace :=
  yieldTrace ((Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14).getD false)

private def x86LoopInitCpu : Sim.X86St :=
  { pc := 0
    r := Function.update (fun _ => 0#64) 14 1#64
    flags := Sim.x86SubFlags 0#64 0#64 }

private def x86LoopSeq : Nat → Sim.X86St
  | 0 => x86LoopInitCpu
  | n + 1 => x86LoopStepCpu (x86LoopSeq n)

private theorem x86LoopSeq_pc (n : Nat) : (x86LoopSeq n).pc = 0 := by
  cases n <;> rfl

private def x86LoopFirst : List U8 := [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8]
private def x86LoopSecond : List U8 := [0x0F#u8, 0x8E#u8, 0xF6#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]
private def x86LoopThird : List U8 := [0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]

private theorem x86Loop_bytes0 : Sim.X86BytesAt loopX86Bytes 0 x86LoopFirst :=
  ⟨[], x86LoopSecond ++ x86LoopThird, rfl, rfl⟩

private theorem x86Loop_bytes4 : Sim.X86BytesAt loopX86Bytes 4 x86LoopSecond :=
  ⟨x86LoopFirst, x86LoopThird, rfl, rfl⟩

private theorem x86Loop_bytes10 : Sim.X86BytesAt loopX86Bytes 10 x86LoopThird :=
  ⟨x86LoopFirst ++ x86LoopSecond, [], rfl, rfl⟩

private theorem x86Loop_decode0 :
    BeamcProofs.X86.decodeX86 (x86LoopFirst.map (·.bv)) =
      some ⟨0, true, [0x83#8], 5, some (.reg 14), [0x01#8]⟩ := by decide
private theorem x86Loop_decode4 :
    BeamcProofs.X86.decodeX86 (x86LoopSecond.map (·.bv)) =
      some ⟨0, false, [0x0F#8, 0x8E#8], 0, none, [0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ := by decide
private theorem x86Loop_decode10 :
    BeamcProofs.X86.decodeX86 (x86LoopThird.map (·.bv)) =
      some ⟨0, false, [0xE9#8], 0, none, [0xF1#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ := by decide
private theorem x86Loop_imm : Sim.x86Imm 0x83#8 [0x01#8] = some (BitVec.ofNat 64 1) := by decide
private theorem x86Loop_jle_target :
    Sim.x86Target 4 6 (BeamcProofs.X86.le32val 0xF6#8 0xFF#8 0xFF#8 0xFF#8) = some 0 := by decide
private theorem x86Loop_jmp_target :
    Sim.x86Target 10 5 (BeamcProofs.X86.le32val 0xF1#8 0xFF#8 0xFF#8 0xFF#8) = some 0 := by decide

private theorem x86Loop_cond_isSome (s : Sim.X86St) :
    ∃ b, Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some b := by
  exact ⟨_, rfl⟩

private theorem x86Loop_init_taken :
    Sim.x86CondHolds (Sim.x86SubFlags (x86LoopInitCpu.r 14) (BitVec.ofNat 64 1)) 14 = some true := by
  decide

private theorem x86Loop_reduction_taken {s : Sim.X86St} (hpc : s.pc = 0)
    (htaken : Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some true) :
    Sim.X86Reduction loopX86Bytes s 1 true (x86LoopStepCpu s) := by
  have hpc4 : ((s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4).pc = 4 := by
    simp [Sim.X86St.alu, Sim.X86St.write, Sim.X86St.adv, hpc]
  have hfl : ((s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4).flags = Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1) := rfl
  refine ⟨x86LoopFirst, x86LoopSecond, 0x83#8, [0x01#8], 0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8,
    by omega, x86Loop_imm, hpc.symm ▸ x86Loop_bytes0, x86Loop_decode0,
    by simpa [hpc, x86LoopFirst] using x86Loop_bytes4, x86Loop_decode4, ?_, ?_⟩
  · exact htaken
  · have hbr := Sim.ExecX86.jccTaken (n := 6) (s := (s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4)
      (cc := 14#8) (a := 0xF6#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
      (by decide) (hfl.symm ▸ htaken)
      (hpc4.symm ▸ x86Loop_jle_target)
    exact hbr

private theorem x86Loop_reduction_notTaken {s : Sim.X86St} (hpc : s.pc = 0)
    (hnot : Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some false) :
    ∃ mid,
      Sim.X86Reduction loopX86Bytes s 1 false mid ∧
      mid.pc = 10 ∧
      (x86LTS loopX86Bytes).step mid none (x86LoopStepCpu s) := by
  let debited := (s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4
  have hpc10 : (debited.adv 6).pc = 10 := by
    simp [debited, Sim.X86St.alu, Sim.X86St.write, Sim.X86St.adv, hpc]
  have hfl : debited.flags = Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1) := rfl
  refine ⟨debited.adv 6, ?_, hpc10, ?_⟩
  · refine ⟨x86LoopFirst, x86LoopSecond, 0x83#8, [0x01#8], 0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8,
      by omega, x86Loop_imm, hpc.symm ▸ x86Loop_bytes0, x86Loop_decode0,
      by simpa [hpc, x86LoopFirst] using x86Loop_bytes4, x86Loop_decode4, ?_, ?_⟩
    · exact hnot
    · exact Sim.ExecX86.jccNot (n := 6) (s := debited) (cc := 14#8)
        (a := 0xF6#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
        (by decide) (hfl.symm ▸ hnot)
  · have hbr := Sim.ExecX86.jmp (n := 5) (s := debited.adv 6)
      (a := 0xF1#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
      (hpc10.symm ▸ x86Loop_jmp_target)
    have hbr' : Sim.ExecX86 x86LoopThird.length (debited.adv 6)
        ⟨0, false, [0xE9#8], 0, none, [0xF1#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ (x86LoopStepCpu s) := by
      simpa [x86LoopThird, debited, Sim.X86St.adv, x86LoopStepCpu] using hbr
    exact Sim.x86_step (hpc10.symm ▸ x86Loop_bytes10) x86Loop_decode10 hbr'

/-- Complete dual-ISA Part 1 witness (x86-64): decodes real 104-byte `.beam`
bytes `loopBeamBytes` via `beam.decode_module` (zero decode hypotheses!),
runs `loopPipeline`, emits real 15-byte x86-64 reduction-checking loop code
`loopX86Bytes` via `encode.x86_64.emit_ops`, and proves for ANY `process`:
1. Genuine `Event.evYield` observed on the emitted bytes via `SelectedTrace`
   AND via a 1-step `EventReductionRun` (`X86Reduction` with `taken = true`);
2. Non-trivial diverging infinite native execution `(nativeStates, nativeEvents)`
   with `nativeEvents 0 = [.evYield]` refining a `byteInfinite` source trace
   with exact `VisiblePrefix` equivalence;
3. Active x86-64 `r14` soft-realtime preemption step bound under `loopRedsCosts`. -/
theorem example_yield_infinite_loop_to_x86 (process : Process Unit) :
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
          (x86RedsBackend e.buf.val) loopRedsCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) witnessRegisterPlacement))
        (native : EventState Sim.X86St Unit)
        (nativeStates : Nat → EventState Sim.X86St Unit)
        (nativeEvents : Nat → Trace),
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = loopX86Bytes ∧
      Mach.ForwardSim (Sim.machLTS loopX86Ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage loopBeamBytes original ∧
      loopCall.entry (compile original) = some sourceEntry ∧
      nativeStates 0 = native ∧
      nativeEvents 0 = [Event.evYield] ∧
      (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) ∧
      SelectedTrace selected.group selected.stops native [Event.evYield] ∧
      EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts 1 native.cpu [Event.evYield] (nativeStates 1).cpu ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage loopBeamBytes identityRuntime (State.initial sourceEntry process loopCall.args)) ∧
      (∃ sourceStates sourceEvents,
        byteInfinite identityLinkage loopBeamBytes identityRuntime
          (State.initial sourceEntry process loopCall.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (∀ R, Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine loopRedsCosts) R →
        ∀ n before trace after, EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  obtain ⟨out, e, addr, he, hb, _, hsim⟩ :=
    Sim.x86_emit_ops_sim ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32
      loopX86Ops_frag loopX86Ops_labels (by simp [loopX86Ops]; scalar_tac) (by decide)
  have heBuf : e.buf.val = loopX86Bytes := by
    have h := loopX86_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = loopX86Bytes).2
  let sel : TraceSelection (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
      (x86RedsBackend e.buf.val) loopRedsCosts
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) witnessRegisterPlacement) :=
    { represents := fun src s =>
        src.currentModule = 0 ∧ src.frame.point.pc = 0 ∧
          (∃ v, src.frame.regs 0 = some v) ∧ s.cpu.pc = 0
      group := fun s tr t =>
        s.cpu.pc = 0 ∧ t.cpu = x86LoopStepCpu s.cpu ∧ t.world = s.world ∧
          tr = x86LoopStepTrace s.cpu
      stops := fun _ _ _ => False
      groupPath := fun s tr t ⟨hpc, ht, hw, htr⟩ => by
        rcases s with ⟨scpu, sw⟩
        rcases t with ⟨tcpu, tw⟩
        dsimp at hpc ht hw
        rw [htr, ht, hw]
        obtain ⟨b, hb⟩ := x86Loop_cond_isSome scpu
        have htrB : x86LoopStepTrace scpu = yieldTrace b := by
          unfold x86LoopStepTrace
          rw [hb]
          rfl
        rw [htrB]
        cases b with
        | true =>
          have hred := x86Loop_reduction_taken hpc hb
          rw [← heBuf] at hred
          have hedge : EventEdge (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
              (x86RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace true) ⟨x86LoopStepCpu scpu, sw⟩ :=
            EventEdge.reduction (by simp [x86RedsBackend, loopRedsCosts, hpc]) hred
          simpa using EventPath.step hedge (EventPath.refl _)
        | false =>
          obtain ⟨mid, hred, hmidPc, hstep⟩ := x86Loop_reduction_notTaken hpc hb
          rw [← heBuf] at hred hstep
          have he1 : EventEdge (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
              (x86RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace false) ⟨mid, sw⟩ :=
            EventEdge.reduction (by simp [x86RedsBackend, loopRedsCosts, hpc]) hred
          have he2 : EventEdge (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
              (x86RedsBackend e.buf.val) loopRedsCosts
              ⟨mid, sw⟩ [] ⟨x86LoopStepCpu scpu, sw⟩ :=
            EventEdge.instruction (by simp [x86RedsBackend, loopRedsCosts, hmidPc]) hstep
          simpa [yieldTrace] using EventPath.step he1 (EventPath.step he2 (EventPath.refl _))
      stopPath := fun _ _ _ h => h.elim
      step := fun src s tr t ⟨hm, hpcSrc, hreg0, _⟩ ⟨_, ht, _, htr⟩ => by
        refine ⟨(src.charge identityRuntime 1).2.atPc 0, (src.charge identityRuntime 1).1,
          loopTargetSsa_fullTrace_step src hm hpcSrc hreg0, ?_, ?_⟩
        · refine ⟨by simp [State.atPc, State.charge]; exact hm, rfl,
            by simpa [State.atPc, State.charge] using hreg0, ?_⟩
          rw [ht]; rfl
        · rw [htr]
          have h1 : eraseYields (x86LoopStepTrace s.cpu) = [] := by
            unfold x86LoopStepTrace
            cases (Sim.x86CondHolds (Sim.x86SubFlags (s.cpu.r 14) (BitVec.ofNat 64 1)) 14).getD false <;> rfl
          exact h1.trans (eraseYields_charge identityRuntime src).symm
      finish := fun _ _ _ _ _ h => h.elim }
  obtain ⟨original, sourceEntry, hbyteProg, hsrcEntry, hfin, hinf, _, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_native loopPipeline [] identityLinkage loopBeamBytes identityRuntime
      trivial loopBeamModule loopBeamBytes_decode ⟨loopFullBeam, loopBeamModule_representable⟩
      (loopBeamBytes_decodeToFullSsa loopBeamBytes_decode) sel loopCall process
      loopTargetSsa_linked loopTargetSsa_valid loopTargetSsa_entry
      (native := ⟨x86LoopInitCpu, process.world⟩) ⟨rfl, rfl, ⟨.int 0, rfl⟩, rfl⟩
  let nativeStates : Nat → EventState Sim.X86St Unit := fun n => ⟨x86LoopSeq n, process.world⟩
  let nativeEvents : Nat → Trace := fun n => x86LoopStepTrace (x86LoopSeq n)
  have hstepAll : ∀ n, sel.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1)) := by
    intro n
    exact ⟨x86LoopSeq_pc n, rfl, rfl, rfl⟩
  have hev0 : nativeEvents 0 = [Event.evYield] := by
    show yieldTrace ((Sim.x86CondHolds (Sim.x86SubFlags (x86LoopInitCpu.r 14) (BitVec.ofNat 64 1)) 14).getD false) = [Event.evYield]
    rw [x86Loop_init_taken]; rfl
  have hselYield : SelectedTrace sel.group sel.stops ⟨x86LoopInitCpu, process.world⟩ [Event.evYield] := by
    have h0 : sel.group ⟨x86LoopInitCpu, process.world⟩ [Event.evYield] (nativeStates 1) := by
      rw [← hev0]; exact hstepAll 0
    have hstep := SelectedTrace.step (stops := sel.stops) h0 (SelectedTrace.empty _)
    simpa using hstep
  have hrunYield : EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts 1
      x86LoopInitCpu [Event.evYield] (nativeStates 1).cpu := by
    have hred := x86Loop_reduction_taken (s := x86LoopInitCpu) rfl x86Loop_init_taken
    rw [← heBuf] at hred
    have hrstep : Sim.RedsStep (x86RedsBackend e.buf.val) loopRedsCosts
        x86LoopInitCpu (Sim.redsEvent true) (x86LoopStepCpu x86LoopInitCpu) :=
      Sim.RedsStep.check (by simp [x86RedsBackend, loopRedsCosts, x86LoopInitCpu]) hred
    simpa [yieldTrace, nativeStates, x86LoopSeq] using
      EventReductionRun.cons hrstep (EventReductionRun.nil _)
  exact ⟨out, e, addr, original, sourceEntry, sel, ⟨x86LoopInitCpu, process.world⟩,
    nativeStates, nativeEvents, he, hb, heBuf, hsim, hbyteProg, hsrcEntry,
    rfl, hev0, hstepAll, hselYield, hrunYield, hfin,
    hinf nativeStates nativeEvents rfl hstepAll,
    fun R hcert n before trace after run noYield =>
      hbound R loopRedsCosts_pos hcert n before trace after run noYield⟩

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
