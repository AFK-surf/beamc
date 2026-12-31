import BeamcProofs.Opt.FullPassSound.Fold.Rows
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every production block is visited in index order, using the fact table
and definitions from before the row loop. -/
inductive RowSweep (atoms : alloc.vec.Vec String) (fi : Usize) (facts : opt.facts.Facts)
    (useExec : Bool) (defs : alloc.vec.Vec opt.cfg.DefSite) (start : Usize)
    (initial : Functions) : Nat → Functions → Prop where
  | start : RowSweep atoms fi facts useExec defs start initial start.val initial
  | next {index : Usize} {before after : Functions} :
      RowSweep atoms fi facts useExec defs start initial index.val before →
      RowChange atoms fi facts useExec defs index before after →
      RowSweep atoms fi facts useExec defs start initial (index.val + 1) after

theorem fold_rows {atoms : alloc.vec.Vec String} {fi limit start : Usize}
    {facts finalFacts : opt.facts.Facts} {useExec : Bool} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {initial updated : Functions} (within : start.val ≤ limit.val)
    (run : opt.fold.fold_function_loop0 atoms initial fi facts useExec defs limit start =
      ok (updated, finalFacts)) :
    RowSweep atoms fi facts useExec defs start initial limit.val updated ∧ finalFacts = facts := by
  unfold opt.fold.fold_function_loop0 at run
  refine Extracted.loop_partial _
    (fun state => state.2.val ≤ limit.val ∧
      RowSweep atoms fi facts useExec defs start initial state.2.val state.1)
    (fun output => RowSweep atoms fi facts useExec defs start initial limit.val output.1 ∧
      output.2 = facts)
    ?_ _ ⟨within, .start⟩ _ run
  rintro ⟨functions, index⟩ ⟨closed, sweep⟩
  constructor
  · rintro ⟨final, finalFx⟩ done
    change opt.fold.fold_function_loop0.body atoms fi facts useExec defs limit functions index =
      ok (.done (final, finalFx)) at done
    by_cases active : index < limit
    · cases useExec <;> simp [opt.fold.fold_function_loop0.body, active, bind_eq_ok] at done
    · simp only [opt.fold.fold_function_loop0.body, ite_eq_right active] at done
      cases Result.ok_injective done
      have endIndex : index.val = limit.val := by
        change ¬ index.val < limit.val at active
        exact Nat.le_antisymm closed (Nat.le_of_not_gt active)
      exact ⟨endIndex ▸ sweep, rfl⟩
  · rintro ⟨after, next⟩ step
    obtain ⟨changes, advance⟩ := fold_row_body step
    have active : index.val < limit.val := by
      change opt.fold.fold_function_loop0.body atoms fi facts useExec defs limit functions index =
        ok (.cont (after, next)) at step
      by_contra outside
      change ¬ index < limit at outside
      simp only [opt.fold.fold_function_loop0.body, ite_eq_right outside] at step
      cases Result.ok_injective step
    exact ⟨advance.symm ▸ Nat.succ_le_of_lt active, advance.symm ▸ .next sweep changes⟩

/-- The extracted whole invocation rederives the actual facts, drives the
row sweep for the selected function in the original program arena, and then
runs `fold_dom_branches` on the updated function. -/
structure FoldExecution (input output : ssa.SsaProgram) (fi : Usize)
    (initial final : opt.facts.Facts) (useExec : Bool) : Type where
  original : ssa.SsaFunction
  sourceAt : input.functions.val[fi.val]? = some original
  definitions : alloc.vec.Vec opt.cfg.DefSite
  refined : opt.fold.rederive input fi initial = ok final
  defSites : opt.cfg.def_sites original = ok definitions
  swept : Functions
  rows : RowSweep input.atom_table fi final useExec definitions 0#usize input.functions
    original.blocks.len.val swept
  mid : ssa.SsaFunction
  midAt : swept.val[fi.val]? = some mid
  domFolded : Std.U32
  finalFn : ssa.SsaFunction
  domBranches : opt.fold.fold_dom_branches mid = ok (domFolded, finalFn)
  outputFunctions : output.functions = swept.set fi finalFn
  tables : output = { input with functions := output.functions }

theorem fold_execution {input output : ssa.SsaProgram} {fi : Usize}
    {initial final : opt.facts.Facts} {useExec : Bool}
    (run : opt.fold.fold_function input fi initial useExec = ok (output, final)) :
    Nonempty (FoldExecution input output fi initial final useExec) := by
  unfold opt.fold.fold_function at run
  rw [bind_eq_ok] at run
  obtain ⟨facts, refined, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨original, source, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨defs, defSites, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨updated, finalFacts⟩, iterations, run⟩ := run
  obtain ⟨rows, rfl⟩ := fold_rows (by simp) iterations
  change Std.bind _ _ = ok (output, final) at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨sf1, put⟩, readMid, run⟩ := run
  obtain ⟨midInside, midEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ readMid
  change Std.bind _ _ = ok (output, final) at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨domCount, sf2⟩, domRun, run⟩ := run
  have result := Result.ok_injective run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
  exact ⟨⟨original, vector_index.mp source, defs, refined, defSites, updated, rows, sf1,
    List.getElem?_eq_some_iff.mpr ⟨midInside, midEq.symm⟩, domCount, sf2, domRun, rfl, rfl⟩⟩

end BeamcProofs.Opt.FullPassSound.Fold
