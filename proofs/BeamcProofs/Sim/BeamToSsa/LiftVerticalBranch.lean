import BeamcProofs.Sim.BeamToSsa.LiftVertical

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted

private def branchVec (items : List α) (fits : items.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from items fits

private def branchFunction : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 1#u16, .Boxed, branchVec [.Term], branchVec [.Term],
    branchVec [
      ⟨0#u32, branchVec [0#u32], branchVec [
        .UnboxI64 1#u32 0#u32 3#u32, .ConstSmall 2#u32 0#i64, .CmpEq 3#u32 1#u32 2#u32,
        .ConstSmall 4#u32 7#i64, .ConstSmall 5#u32 9#i64],
        .Branch 3#u32 1#u32 (branchVec [4#u32]) 2#u32 (branchVec [5#u32])⟩,
      ⟨1#u32, branchVec [6#u32], branchVec [], .Return (branchVec [6#u32])⟩,
      ⟨2#u32, branchVec [7#u32], branchVec [], .Return (branchVec [7#u32])⟩,
      ⟨3#u32, branchVec [], branchVec [], .Return (branchVec [0#u32])⟩],
    branchVec [.Term, .I64, .I64, .Bool, .Term, .Term, .Term, .Term]⟩

private def branchCore : ssa.SsaProgram :=
  ⟨branchVec [], branchVec [branchFunction], branchVec [(0#u32, 1#u32, 1#u32, 0#u32)],
    branchVec [], branchVec [], branchVec []⟩

private def noExternal : Exports := fun _ _ _ => .undefined

private theorem branchLowers : (CoreToFullSsa.program (funIndex := none) branchCore noExternal).isSome = true := by
  with_unfolding_all rfl

private def fullBranch : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) branchCore noExternal).get branchLowers

/-- The actual SSA lowering of a runtime integer comparison passes one
argument on each arm. Both parameter writes are consumed by the corresponding
return. The function, link and rows are all obtained by production projection. -/
theorem linked_parameterized_branch :
    ∃ (core : ssa.SsaProgram) (f : ssa.SsaFunction) (program : LiftSsaExt.Program),
      f ∈ core.functions.val ∧
      f.blocks.val[0]?.map (·.term) =
        some (.Branch 3#u32 1#u32 (branchVec [4#u32]) 2#u32 (branchVec [5#u32])) ∧
      LiftSsaExt.program (funIndex := none) core noExternal = some program ∧ Representable program ∧
      program.fetch ⟨0, 5⟩ = some (.reference (.control
        (.condBr (.param 5) ⟨6, [(7, .param 6)]⟩ ⟨7, [(8, .param 7)]⟩))) ∧
      ∀ {World : Type} (runtime : Runtime World) (process : Process World) (input : Bool),
        let arg := FullVal.int (if input then 0 else 1)
        let out := FullVal.int (if input then 7 else 9)
        let initial := State.initial ⟨0, 0⟩ process [arg]
        TracedStep.run (LiftSsaExt.step runtime program) 7 initial =
          ([.evReturn out], some (.inl (.returned out))) ∧
        TracedStep.run (FullSsa.step runtime (project program)) 7 initial =
          ([.evReturn out], some (.inl (.returned out))) := by
  have lowered : CoreToFullSsa.program (funIndex := none) branchCore noExternal = some fullBranch :=
    (Option.some_get _).symm
  refine ⟨branchCore, branchFunction, .reference fullBranch, List.mem_cons_self .., rfl,
    LiftSsaExt.program_reference lowered, reference_representable _, ?_, ?_⟩
  · with_unfolding_all rfl
  · intro World runtime process input
    cases input <;> constructor <;> with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftVertical
