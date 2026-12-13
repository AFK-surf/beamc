import BeamcProofs.Sim.SsaToMach.LowerRtProgram
import BeamcProofs.Sim.BeamToSsa.LiftFunctionCount
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering

/-! # Function ids of the lowered program in the certified build (E1, for ENTRY-LINK)

`FunctionIds (lowOf st)`: every function of the program `lower_rt` hands to instruction selection
sits at the index of its own id. The lifter numbers row `i` as `FuncId(i as u32)`
(`LiftProgram.lift_program_function_ids`, below `2^32` rows), the certified build does not run the
optimizer (`OptimizeStep`), and certified lowering keeps every function header
(`LowerRtProgram.certified_function_shape`). -/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt

/-- A successful lift numbers every function by its row. -/
theorem lift_functionIds {prog : BeamcCore.Lift.beam.BeamProgram} {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program prog = ok (.Ok p)) :
    BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p := by
  obtain ⟨plan, prepared, _, functionsRun, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled
  have fits := BeamcProofs.Sim.BeamToSsa.LiftFunctionCount.prepared_functions_fit prepared
  have ids := BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_function_ids functionsRun
  have width := (BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_functions_rows functionsRun).1
  intro i g hg
  have inside : i < p.functions.val.length := (List.getElem?_eq_some_iff.mp hg).1
  exact ids i g hg (by omega)

/-- Certified lowering keeps each function's id at its row. -/
theorem lowered_functionIds {p : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (loweredProgram p low) := by
  obtain ⟨_, _, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions run
  intro i g hg
  have hg' : (low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa))[i]? = some g := by
    simpa only [loweredProgram, alloc.vec.Vec.from_val] using hg
  rw [List.getElem?_map] at hg'
  cases h : low.functions.val[i]? with
  | none => simp [h] at hg'
  | some lf =>
  simp only [h, Option.map_some, Option.some.injEq] at hg'
  subst hg'
  obtain ⟨hi, hlf⟩ := List.getElem?_eq_some_iff.mp h
  have hp : i < p.functions.val.length := by omega
  obtain ⟨_, withReds, inserted, rebuilt, _⟩ :=
    Sim.SsaToMach.LowerRtProgram.lower_function_certified cert (each i hi hp)
  have header := (Sim.SsaToMach.LowerRtProgram.DomainShape.certified_function_shape inserted rebuilt).1
  have sameId : lf.ssa.id = p.functions.val[i].id := by
    have := congrArg (fun f : ssa.SsaFunction => f.id) header
    rw [hlf] at this
    simpa [Sim.SsaToMach.LowerRtPlacement.functionHeader] using this
  rw [sameId]
  exact ids i _ (List.getElem?_eq_getElem hp)

/-- The certified build mode passes `lower_rt`'s certified test. -/
theorem certifiedMode_lowerRt' :
    certifiedMode &&& BeamcCore.LowerRt.build_mode.CERTIFIED ≠ 0#u64 := by
  unfold certifiedMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
    BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.LowerRt.build_mode.CERTIFIED
  decide

/-- **`FunctionIds` of the lowered program for every certified compilation** (ENTRY-LINK's `ids`
input, `Top/EntryLink.lean`). -/
theorem CompileSpec.functionIds {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec certifiedMode raw target witness extra st) :
    BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (loweredProgram st.optimized st.low) := by
  have opt := compiled.optimized
  simp only [OptimizeStep, certified_certifiedMode, ↓reduceIte] at opt
  have core : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds st.optimized := by
    rw [opt.2]; exact lift_functionIds compiled.lifted
  exact lowered_functionIds certifiedMode_lowerRt' compiled.lowered core

end BeamcProofs.Top
