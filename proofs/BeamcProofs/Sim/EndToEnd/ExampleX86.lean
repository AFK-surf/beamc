/- A concrete BEAM program returns 42 on bytes produced by the x86-64 emitter. -/
import BeamcProofs.Sim.EndToEnd.X86
import BeamcProofs.Sim.EndToEnd.Example
import BeamcProofs.Sim.EndToEnd.ExampleOps

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std beamc_core
open Spec.Mach (CompilerCorrect)

theorem example_x86_correct :
    ∃ out e exit,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ exampleOps 0#u32 0#usize 0#u32 = .ok (out, e) ∧
      out.bad = false ∧
      CompilerCorrect exampleBeam (observed (x86LTS e.buf.val)
        (exampleConvention X86St.pc (fun (s : X86St) => s.r 0) exit)) exampleStart
        (x86Init (fun _ => 0) exampleMachine) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    change (0 : Nat) < 16
    decide
  obtain ⟨out, e, addr, he, hb, hzero, hsim⟩ := x86_emit_ops_sim e0 exampleOps 0#u32 0#usize 0#u32
    hf example_labels (by change 10 < U32.max; scalar_tac) (by decide)
  let i0 := x86Init (fun _ => 0) exampleMachine
  have hi : X86Match addr exampleMachine i0 := by
    refine ⟨hzero.symm, (x86Init_match (fun _ => 0) exampleMachine rfl).2⟩
  obtain ⟨t, ht, hreg⟩ := hsim.trace_preserved example_op_run i0 hi
  have hv : t.r 0 = 42 := hreg.2.regs 0 (by decide)
  exact ⟨out, e, t.pc, he, hb, example_raw_correct (I := x86LTS e.buf.val) X86St.pc (fun (s : X86St) => s.r 0) ht hv⟩

end BeamcProofs.Sim.EndToEnd
