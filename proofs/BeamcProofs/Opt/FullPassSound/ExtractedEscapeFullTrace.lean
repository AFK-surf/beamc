import BeamcProofs.Opt.Extracted.EscapeRefinement
import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-! # Real Extracted `opt.escape.*` → Unconditional `FullTraceRefines` (Zero `cbv`, Zero `*Cbv`)

Lifts all four real Aeneas-extracted escape flag passes from
`BeamcProofs.Opt.Extracted.EscapeFlags` (`opt.escape.apply`,
`opt.escape.apply_with_live`, `opt.escape.sanitize_flags`, and
`opt.escape.sanitize_function_flags`) directly to **unconditional
`FullTraceRefines`** (simultaneous finite `ObservableTraceRefines` and infinite
`InfiniteTraceRefinesAt`, including silent divergence), with **zero `cbv`**,
**zero legacy `*Cbv` transitive dependencies**, **zero rank functions**, and
**zero site hypotheses**, since `EscapeFlags.program_projection` proves
`CoreToFullSsa.program p external = CoreToFullSsa.program q external`.

**Scope note on `CoreToFullSsa` erasure**: `CoreToFullSsa.instr` erases the
low-level `stack_alloc` (`MakeTuple`) and `move_unique` (`Send`) annotation bits
when projecting `CoreSSA` to `FullSsa` (which models observable BEAM semantics).
Consequently, `FullTraceRefines` captures observable semantic preservation
across flag updates, while low-level stack-allocation / unique-send memory
safety of those flags is separately guaranteed by the `EscapeFlags` soundness
theorems (`EscapeFlags.apply_with_live_rows`, `EscapeFlags.sanitize_flags_rows`).
(Note: `ExtractedStutteringBridge` is imported solely because it defines
`FullTraceRefines` and `FullTraceRefines.refl`.)
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedEscapeFullTrace

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-- Any `EscapeFlags.ProgramRows SameOperands` preserves `CoreToFullSsa.program`
identically, yielding unconditional **`FullTraceRefines`** (both finite traces
and infinite runs, zero rank, zero site hypotheses). -/
theorem extracted_escape_program_rows_fullTraceRefines {p q : ssa.SsaProgram}
    (rows : EscapeFlags.ProgramRows EscapeFlags.SameOperands p q)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial := by
  rw [EscapeFlags.program_projection rows external, after] at before
  cases Option.some.inj before
  exact FullTraceRefines.refl runtime source initial

theorem extracted_escape_apply_with_live_fullTraceRefines
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {live : Slice Bool} {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply_with_live p fx hints claims live = ok (stats, q))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial :=
  extracted_escape_program_rows_fullTraceRefines (EscapeFlags.apply_with_live_rows run).1
    before after runtime initial

theorem extracted_escape_apply_fullTraceRefines
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply p fx hints claims = ok (stats, q))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial :=
  extracted_escape_program_rows_fullTraceRefines (EscapeFlags.apply_rows run).1
    before after runtime initial

theorem extracted_escape_sanitize_flags_fullTraceRefines
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {claims : Slice witness.NoEscapeParam} {count : U32}
    (run : opt.escape.sanitize_flags p fx claims = ok (count, q))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial :=
  extracted_escape_program_rows_fullTraceRefines
    ((EscapeFlags.sanitize_flags_rows run).1.weaken (fun _ _ h => h.1))
    before after runtime initial

theorem extracted_escape_sanitize_function_flags_fullTraceRefines
    {p : ssa.SsaProgram} {f out : ssa.SsaFunction}
    {fi : Usize} {fx : opt.facts.Facts} {index : EscapeFlags.ClaimIndex}
    {live : Slice Bool} {count : U32}
    (found : p.functions.val[fi.val]? = some f)
    (run : opt.escape.sanitize_function_flags f fi fx index live = ok (count, out))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) { p with functions := p.functions.set fi out } external = some target)
    {World : Type} (runtime : Runtime World) (initial : State World) :
    FullTraceRefines runtime source target initial initial := by
  obtain ⟨_, _, rows, _⟩ := EscapeFlags.sanitize_function_rows run
  apply extracted_escape_program_rows_fullTraceRefines _ before after runtime initial
  refine ⟨rfl, ?_⟩
  rw [alloc.vec.Vec.set_val_eq]
  exact EscapeFlags.edit_list
    (EscapeFlags.FunctionRows.refl (r := EscapeFlags.SameOperands) (fun _ => rfl))
    found (rows.weaken (fun _ _ h => h.1))

end BeamcProofs.Opt.FullPassSound.ExtractedEscapeFullTrace
