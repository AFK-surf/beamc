import BeamcProofs.Opt.Extracted.EscapeProgramProjection
import BeamcProofs.Opt.Extracted.EscapeWitnessPass
import BeamcProofs.Opt.Extracted.EscapeSanitizePass

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa

/-- The common FullSsa image gives both finite-trace refinement and equal
terminal results from every common initial state. The bridge may reject
CoreSSA instructions outside its supported fragment. Heap placement and
ownership transfer are governed by the production checks, separately from
the language semantics of this projection. -/
def RefinesOnProjection (p q : ssa.SsaProgram) : Prop :=
  ∀ {external : Exports} {source target : Program},
    CoreToFullSsa.program (funIndex := none) p external = some source →
    CoreToFullSsa.program (funIndex := none) q external = some target →
    ∀ {World : Type} (runtime : Runtime World) (initial : State World),
      ForwardRewrite.Refines runtime source target initial initial

theorem program_rows_refine {p q : ssa.SsaProgram} (rows : ProgramRows SameOperands p q) :
    RefinesOnProjection p q := by
  intro external source target before after World runtime initial
  exact projection_refines rows before after runtime initial

theorem apply_with_live_refines {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {live : Slice Bool} {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply_with_live p fx hints claims live = ok (stats, q)) :
    RefinesOnProjection p q :=
  program_rows_refine (apply_with_live_rows run).1

theorem apply_refines {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply p fx hints claims = ok (stats, q)) :
    RefinesOnProjection p q :=
  program_rows_refine (apply_rows run).1

theorem sanitize_flags_refines {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, q)) :
    RefinesOnProjection p q :=
  program_rows_refine ((sanitize_flags_rows run).1.weaken (fun _ _ h => h.1))

theorem sanitize_function_flags_refines {p : ssa.SsaProgram} {f out : ssa.SsaFunction}
    {fi : Usize} {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool} {count : U32}
    (found : p.functions.val[fi.val]? = some f)
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, out)) :
    RefinesOnProjection p { p with functions := p.functions.set fi out } := by
  obtain ⟨_, _, rows, _⟩ := sanitize_function_rows run
  apply program_rows_refine
  refine ⟨rfl, ?_⟩
  rw [alloc.vec.Vec.set_val_eq]
  exact edit_list (FunctionRows.refl (r := SameOperands) (fun _ => rfl)) found
    (rows.weaken (fun _ _ h => h.1))

end BeamcProofs.Opt.Extracted.EscapeFlags
