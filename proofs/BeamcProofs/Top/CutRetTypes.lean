import BeamcProofs.Opt.FullPassSound.TypedCalls
import BeamcProofs.Top.CutEntryTerms
import BeamcProofs.Top.CutProg

/-!
# Every function of a certified build returns one `Term` (V5)

`FollowRun.Boot.stack`'s `ret` (WHOLE-STACK: the function booted returns one term) needs no check of its own:

* the lift gives every function `ret_types = [Term]` (`lift_function_emission`): `lift_ret_types`;
* a certified build does not optimize (`optimized_eq_core`), and certified lowering keeps the function's header
  (`certified_rets`): `rets_of_compileSpec`, for every lowered function, exported or not.

`wprog_ret` reads it at the whole program `CutProg.wprog` of an accepted `check_program_cut`, for every function `g`:
`Boot.stack`'s `ret` is it at `s0.func`, and the premise `rt` of `LeftArm.left_return` and `WholeStep`'s `ret` are it
at the running function. On the lifted program it gives the named premises `BoxedSigs` and `DynamicTailsBoxed`
(`TypedCalls.lean`) in every build mode.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutRetTypes

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Sim.SsaToMach.LowerRtProgram (lower_function_certified)
open BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape (certified_function_shape)

/-- **The lift gives every function the result types `[Term]`**, in every build mode. -/
theorem lift_ret_types {prog : BeamcCore.Lift.beam.BeamProgram} {mode : Std.U64} {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    ∀ (g : Nat) (f : ssa.SsaFunction), p.functions.val[g]? = some f → f.ret_types.val = [.Term] := by
  obtain ⟨plan, -, -, functionsRun, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled
  have rows := (BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_functions_rows functionsRun).2
  intro g f hf
  have hg : g < p.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  let gu : Usize := UScalar.ofNatCore g (by have := p.functions.property; scalar_tac)
  have hgu : gu.val = g := by simp [gu]
  obtain ⟨_, _, run, _⟩ := rows gu f (by rw [hgu]; exact hf)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rets, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftFunction.lift_function_emission run
  exact rets

/-- Certified lowering keeps a function's result types. -/
theorem certified_rets {f : ssa.SsaFunction} {all : U32} {mode : U64} {lf : lower_rt.LowFunction}
    (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok lf)) :
    lf.ssa.ret_types = f.ret_types := by
  obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert run
  have e : lf.ssa.ret_types = g0.ret_types :=
    congrArg (fun h => h.ret_types) (certified_function_shape inserted rebuilt).1
  rcases cs with ⟨-, rfl⟩ | ⟨-, -, -, -, hsplit⟩
  · exact e
  · obtain ⟨-, -, -, -, -, -, rt, -⟩ :=
      BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Outer.split_checked_spec hsplit
    exact e.trans rt

/-- **Every lowered function returns one `Term`**, in every certified mode. -/
theorem rets_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (certLow : mode &&& build_mode.CERTIFIED ≠ 0#u64) :
    ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.ret_types.val = [.Term] := by
  intro g lf hlf
  obtain ⟨_, -, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions compiled.lowered
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hlf
  have hp : g < st.optimized.functions.val.length := by omega
  have same := certified_rets certLow (each g hg hp)
  rw [hgv] at same
  have hcore : st.core.functions.val[g]? = some st.optimized.functions.val[g] := by
    rw [← optimized_eq_core compiled.optimized cert]
    exact List.getElem?_eq_getElem hp
  rw [same]
  exact lift_ret_types compiled.lifted g _ hcore

/-- **The `ret` of `Boot.stack`, at every function** of the whole program of an accepted `check_program_cut` of a certified build. -/
theorem wprog_ret {World : Type} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (certLow : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    {mach' : mach.PhysMachProgram} {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)}
    {E : CutCtxOf.CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutCtxOf.CutFnData}
    {W : Nat → BeamcProofs.CertCheck.CutWalk.SegCalls} {rd : CutProg.RunData}
    (A : CutProg.ProgData st.low mach' certs sigs E p t D W) {n g : Nat} (hg : g < mach'.functions.val.length) :
    ((CutProg.wprog E p t n D W rd).X g).f.ret_types.val = [.Term] :=
  rets_of_compileSpec compiled cert certLow g (D g).lf (A.acc g hg).lf

/-- **`BoxedSigs` of a lifted program.** -/
theorem boxedSigs_of_lift {prog : BeamcCore.Lift.beam.BeamProgram} {mode : Std.U64} {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    BeamcProofs.SsaSym.BoxedSigs p := by
  intro m n a id g _ hg
  refine ⟨CutEntryTerms.lift_param_types compiled _ g hg, fun t ht => ?_⟩
  rw [lift_ret_types compiled _ g hg] at ht
  simpa using ht

/-- **`DynamicTailsBoxed` of a lifted program.** -/
theorem dynamicTailsBoxed_of_lift {prog : BeamcCore.Lift.beam.BeamProgram} {mode : Std.U64} {p : ssa.SsaProgram}
    (compiled : BeamcCore.Lift.ssa.program.lift_program_mode prog mode = ok (.Ok p)) :
    BeamcProofs.SsaSym.DynamicTailsBoxed p := by
  intro i f hf _ _ _ _ _ _
  exact lift_ret_types compiled i f hf

end BeamcProofs.Top.CutRetTypes
