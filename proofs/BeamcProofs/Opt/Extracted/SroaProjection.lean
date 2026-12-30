import BeamcProofs.Opt.Extracted.SroaCalls

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (read_row Instructions Values)
open MergeBlocks (clone_instr)

/-- One production projection step either keeps the original row or
removes it and records the exact destination-to-result substitution. -/
inductive Projection (t : ssa.ValId) (elements : Values) (instr : ssa.SsaInstr)
    (before : Values) (emitted : Instructions) : Values → Instructions → Prop where
  | kept {more} : (∀ dst index, instr ≠ .TupleGet dst t index) →
      more.val = emitted.val ++ [instr] → Projection t elements instr before emitted before more
  | erased {dst index value} : instr = .TupleGet dst t index →
      elements.val[index.val]? = some value →
      Projection t elements instr before emitted (before.set (UScalar.cast .Usize dst) value) emitted

private theorem projection_row {t : ssa.ValId} {elements before after : Values}
    {old emitted result : Instructions} {i next : Usize} {instr : ssa.SsaInstr}
    (within : i < old.len)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old i = ok instr)
    (run : opt.sroa.rewrite_calls_loop1_loop1_loop0.body t elements old before emitted i =
      ok (.cont (after, result, next))) :
    Projection t elements instr before emitted after result ∧ next.val = i.val + 1 := by
  cases instr
  case TupleGet dst src index =>
    by_cases same : src = t
    · subst src
      obtain ⟨value, selected, rfl, rfl, advance⟩ := forward_projection within read run
      exact ⟨.erased rfl selected, advance⟩
    · have unequal : (decide (src = t)) = false := decide_eq_false same
      simp only [opt.sroa.rewrite_calls_loop1_loop1_loop0.body, within, ite_true, read, bind_ok,
        ssa.ValId.Insts.CoreCmpPartialEqValId.eq, unequal, Bool.false_eq_true, ite_false, clone_instr] at run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [Bool.false_eq_true, ite_false] at pushed
      obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨.kept (by intro _ _ eq; cases eq; exact same rfl) (push_ok _ _ _ pushed), add1_ok _ _ advance⟩
  all_goals
    simp only [opt.sroa.rewrite_calls_loop1_loop1_loop0.body, within, ite_true, read, bind_ok, clone_instr] at run
    obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, advance, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨.kept (by intro _ _ eq; cases eq) (push_ok _ _ _ pushed), add1_ok _ _ advance⟩

/-- The scan visits every input row once, carrying the updated substitution
map and appending retained instructions in input order. -/
inductive ProjectionScan (t : ssa.ValId) (elements : Values) (old : Instructions)
    (initial : Values) (emitted : Instructions) : Usize → Values → Instructions → Prop where
  | start : ProjectionScan t elements old initial emitted 0#usize initial emitted
  | append {i next : Usize} {before after : Values} {prior more : Instructions} {instr : ssa.SsaInstr} :
      ProjectionScan t elements old initial emitted i before prior →
      old.val[i.val]? = some instr → Projection t elements instr before prior after more →
      next.val = i.val + 1 → ProjectionScan t elements old initial emitted next after more

/-- The real instruction loop yields the complete projection scan. -/
theorem projection_scan {t : ssa.ValId} {elements initial final : Values} {old emitted result : Instructions}
    (run : opt.sroa.rewrite_calls_loop1_loop1_loop0 t elements initial old emitted 0#usize = ok (final, result)) :
    ProjectionScan t elements old initial emitted old.len final result := by
  unfold opt.sroa.rewrite_calls_loop1_loop1_loop0 at run
  refine loop_partial _ (fun (subst, out, i) => i ≤ old.len ∧ ProjectionScan t elements old initial emitted i subst out)
    (fun (subst, out) => ProjectionScan t elements old initial emitted old.len subst out)
    ?_ _ ⟨by scalar_tac, .start⟩ _ run
  rintro ⟨subst, out, i⟩ ⟨bound, prior⟩
  constructor
  · intro result stop
    have beyond : ¬ i < old.len := by
      intro within
      simp only [opt.sroa.rewrite_calls_loop1_loop1_loop0.body, within, ite_true] at stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨⟨_, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases Result.ok_injective stop
    simp only [opt.sroa.rewrite_calls_loop1_loop1_loop0.body, beyond, ite_false] at stop
    cases Result.ok_injective stop
    have eq : i = old.len := le_antisymm bound (le_of_not_gt beyond)
    exact eq ▸ prior
  · rintro ⟨nextSubst, nextOut, j⟩ advance
    have within : i < old.len := by
      by_contra beyond
      simp [opt.sroa.rewrite_calls_loop1_loop1_loop0.body, beyond] at advance
    obtain ⟨instr, read, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.index_usize_spec old i within)
    change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old i = ok instr at read
    obtain ⟨projection, inc⟩ := projection_row within read advance
    exact ⟨by scalar_tac, .append prior (read_row read) projection inc⟩

end BeamcProofs.Opt.Extracted.Sroa
