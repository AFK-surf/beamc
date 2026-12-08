import BeamcProofs.Sim.EndToEnd.ChargedEmitterEvaluation
import BeamcProofs.Sim.MachToIsa.ChargedLayout
import BeamcProofs.Sim.SsaToMach.FoldedReturnSite

namespace BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

open SsaToMach (foldedReturnSite)

open Aeneas Aeneas.Std Result beamc_core

def chargedReturnOps (reg : U8) : Slice mach.MachOp :=
  foldedReturnSite.ops reg

theorem a64_emits_return :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 27#u8) 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, a64ReturnCode) := by
  have ops : chargedReturnOps 27#u8 = returnOpsFixture 27#u8 := rfl
  rw [ops]
  exact a64_emits_return_fixture

theorem x86_emits_return :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (chargedReturnOps 14#u8) 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, x86ReturnCode) := by
  have ops : chargedReturnOps 14#u8 = returnOpsFixture 14#u8 := rfl
  rw [ops]
  exact x86_emits_return_fixture

end BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness
