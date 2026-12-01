/- A concrete BEAM program returns 42 on bytes produced by the AArch64 emitter. -/
import BeamcProofs.Sim.EndToEnd.A64
import BeamcProofs.Sim.EndToEnd.Example
import BeamcProofs.Sim.EndToEnd.ExampleOps

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std beamc_core
open Spec.Mach (CompilerCorrect)

theorem example_a64_correct :
    ∃ out e exit,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ exampleOps 0#u32 0#usize 0#u32 = .ok (out, e) ∧
      out.bad = false ∧
      CompilerCorrect exampleBeam (observed (a64LTS e.buf.val)
        (exampleConvention A64St.pc (fun (s : A64St) => s.x 0) exit)) exampleStart
        (a64Init (fun _ => 0) exampleMachine) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change A64Reg 0
    unfold A64Reg
    decide
  obtain ⟨out, e, addr, pending, he, hb, hzero, hfirst, hlast, hsim⟩ :=
    a64_emit_ops_sim e0 exampleOps 0#u32 0#usize 0#u32
      hf example_labels (by change 20 < U32.max; scalar_tac) (by decide)
  let i0 := a64Init (fun _ => 0) exampleMachine
  have hi : A64FusedMatch addr pending exampleMachine i0 :=
    (a64_fused_match_boundary hfirst).mpr ⟨hzero.symm, (a64Init_match (fun _ => 0) exampleMachine rfl).2⟩
  obtain ⟨t, ht, hreg⟩ := hsim.trace_preserved example_op_run i0 hi
  have hout : A64Match addr (exampleMachine.set 0 42).adv t :=
    (a64_fused_match_boundary hlast).mp hreg
  have hv : t.x 0 = 42 := hout.2.regs 0 (by unfold A64Reg; decide)
  exact ⟨out, e, t.pc, he, hb, example_raw_correct (I := a64LTS e.buf.val) A64St.pc (fun (s : A64St) => s.x 0) ht hv⟩

end BeamcProofs.Sim.EndToEnd
