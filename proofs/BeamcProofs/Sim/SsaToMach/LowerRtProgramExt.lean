/-
L6 on `programExt`: the certified build's `lower_rt` as one `StageResumable` stage of the
full-form translation (the type of the `lowHop` field).

Each function is replaced in turn by its `insert_cycle_reductions` output (L2, `inserted_stage_ext`)
and then by its `rebuild_heap_checks` output (L3, `rebuilt_stage_ext`); L1 rejects wide operations
and L4 / L5 do not run in the certified build (`lower_function_certified`). Every intermediate
program is in the domain by `replace_lowers_ext` / `prefixed_lowers`.

No named premise: the strip compaction keeps the row after every kept wait on both sides
(`stripWaitNextKept`, from C3's `waitNextKept_strip_check`), and `functionExt_some`,
`functionExt_waits` and the exception landings (`heapHandlers`, `handlerAt_strip_check`) are
theorems.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtProgram
import BeamcProofs.Sim.SsaToMach.LowerRtResumableExt
import BeamcProofs.Sim.SsaToMach.LowerRtStripWaitNext

namespace BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Spec FullMachine
open LowerRtPlacement (functionHeader blockWithoutChecks)

/-- The statement that **the strip compaction keeps the row after every kept wait** (`WaitNextKept`
on both sides of every check-moving replacement; proved below, `stripWaitNextKept`). -/
def StripWaitNextKept : Prop :=
  ∀ (check : LowerRtPlacement.RuntimeCheck) {p : ssa.SsaProgram} {slot : Usize}
    {f output : ssa.SsaFunction} (atSlot : p.functions.val[slot.val]? = some f)
    {external : Exports} {source target : FullSsa.Program},
    (functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check)) →
    programExt p external = some source →
    programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction p slot output) external = some target →
    LowerRtResumable.ErasedExtPremises check atSlot output source target

/-- **The strip compaction keeps the row after every kept wait**, on both sides (C3's
`waitNextKept_strip_check`: a wait row ends its block, so the next row is a terminator). -/
theorem stripWaitNextKept : StripWaitNextKept := by
  intro check p slot f output atSlot external source target _ before after
  exact ⟨LowerRtReductionLink.waitNextKept_strip_check (check := check) (atSlot := atSlot) before,
    LowerRtReductionLink.waitNextKept_strip_check (check := check)
      (atSlot := LowerRtReductionLink.replacement_at atSlot output) after⟩

/-- **`lowHop` in the certified build, on `programExt`**: the type of the `lowHop` field. -/
theorem lowHop_certified_ext {World : Type}
    (runtime : Runtime World) {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program}
    (before : programExt p external = some source)
    (outside : ∀ f ∈ p.functions.val, LowerRtReductionLink.ExternalOutside external f.mod_atom.val) :
    BeamcProofs.Top.StageResumable runtime external p (BeamcProofs.Top.loweredProgram p low) := by
  obtain ⟨all, _, hlen, each⟩ := lower_program_functions run
  let gs := low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)
  have hlen' : gs.length = p.functions.val.length := by simp [gs, hlen]
  -- the per-function facts (as in `lowLinks_certified`)
  have facts : ∀ k (hk : k < p.functions.val.length), ∃ withReds,
      lower_rt.insert_cycle_reductions p.functions.val[k] = ok withReds ∧
      LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok (gs[k]'(by omega))) ∧
      WaitsLast p.functions.val[k] := by
    intro k hk
    obtain ⟨_, withReds, inserted, rebuilt, _⟩ := lower_function_certified cert (each k (by omega) hk)
    have inP : p.functions.val[k] ∈ p.functions.val := List.getElem_mem _
    obtain ⟨base, placed⟩ := exists_module_function_at inP
    obtain ⟨code, _, _⟩ := programExt_function_code before inP placed
    refine ⟨withReds, inserted, ?_, functionExtWaits _ code.lowered⟩
    simpa [gs] using rebuilt
  have shapes : ∀ k (hk : k < p.functions.val.length),
      functionHeader (gs[k]'(by omega)) = functionHeader p.functions.val[k] ∧
        SameShape p.functions.val[k] (gs[k]'(by omega)) ∧
        RowsMovedChecks p.functions.val[k] (gs[k]'(by omega)) ∧
        SameBlockRows p.functions.val[k] (gs[k]'(by omega)) ∧
        (gs[k]'(by omega)).blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns =
          p.functions.val[k].blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns ∧
        WaitsLast (gs[k]'(by omega)) ∧
        ∀ e, handlerAt (gs[k]'(by omega)) e = handlerAt p.functions.val[k] e := by
    intro k hk
    obtain ⟨withReds, inserted, rebuilt, waitsF⟩ := facts k hk
    obtain ⟨h1, h2, h3, h4⟩ := certified_function_shape inserted rebuilt
    have sameRows := sameBlockRows_trans
      (sameBlockRows_of_layout .reductions (LowerRtPlacement.insert_cycle_reductions_layout inserted).2)
      (sameBlockRows_of_layout .heap (LowerRtPlacement.rebuild_heap_checks_layout rebuilt).2)
    exact ⟨h1, h2, h3, sameRows, h4, waitsLast_rebuilt rebuilt (waitsLast_inserted inserted waitsF),
      fun e => (heapHandlers rebuilt e).trans (handlers_inserted inserted e)⟩
  have domain := prefixed_lowers hlen' shapes before
  have chain : ∀ k ≤ p.functions.val.length,
      BeamcProofs.Top.StageResumable runtime external p (prefixed p gs k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [prefixed_zero]
      exact BeamcProofs.Top.StageResumable.refl before
    | succ k ih =>
      intro hk
      have stages := ih (by omega)
      obtain ⟨A, hA⟩ := domain k (by omega)
      obtain ⟨i, hi, step⟩ := prefixed_succ p gs hlen' (k := k) (by omega)
      obtain ⟨withReds, inserted, rebuilt, waitsF⟩ := facts k (by omega)
      let f := p.functions.val[k]'(by omega)
      have at_ : (prefixed p gs k).functions.val[i.val]? = some f := by
        rw [prefixed_val p gs k hlen' (by omega), hi,
          List.getElem?_append_right (by simp only [List.length_take]; omega)]
        simp [f, List.getElem?_drop, show min k gs.length = k by omega]
      have reds := LowerRtPlacement.insert_cycle_reductions_layout inserted
      have heap := LowerRtPlacement.rebuild_heap_checks_layout rebuilt
      obtain ⟨s1, r1⟩ := shape_of_layout .reductions reds
      obtain ⟨M, hM⟩ := replace_lowers_ext at_ reds.1 s1 r1
        (sameBlockRows_of_layout .reductions reds.2) (waitsLast_inserted inserted waitsF)
        (handlers_inserted inserted) (makeFuns_of_layout reds.2) hA
      let mid := BeamcProofs.Opt.Extracted.Pipeline.replaceFunction (prefixed p gs k) i withReds
      have atMid : mid.functions.val[i.val]? = some withReds := by
        simp only [mid, BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
      have last : BeamcProofs.Opt.Extracted.Pipeline.replaceFunction mid i (gs[k]'(by omega)) =
          prefixed p gs (k + 1) := by
        rw [step]
        simp only [mid]
        exact LowerRtReductionLink.replace_twice _ _ _ _
      obtain ⟨N, hN⟩ := domain (k + 1) hk
      rw [← last] at hN
      have outF : LowerRtReductionLink.ExternalOutside external f.mod_atom.val :=
        outside f (List.getElem_mem _)
      have outR : LowerRtReductionLink.ExternalOutside external withReds.mod_atom.val := by
        have moduleEq := congrArg ssa.SsaFunction.mod_atom reds.1
        change withReds.mod_atom = f.mod_atom at moduleEq
        rw [moduleEq]; exact outF
      have first := LowerRtResumable.inserted_stage_ext runtime at_ inserted outF hA hM
        (stripWaitNextKept .reductions at_ reds hA hM)
      have second := LowerRtResumable.rebuilt_stage_ext runtime atMid rebuilt outR hM hN
        (stripWaitNextKept .heap atMid heap hM hN)
      rw [last] at second
      exact stages.trans (first.trans second)
  have final := chain p.functions.val.length le_rfl
  rwa [prefixed_all p low hlen] at final

end BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape
