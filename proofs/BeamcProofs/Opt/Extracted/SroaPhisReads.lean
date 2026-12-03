import BeamcProofs.Opt.Extracted.SroaProjection

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (Blocks Instructions Values open_row)

/-- The two production scans use the same per-instruction projection
rewrite. In this pass the forwarded values are fresh block parameters. -/
theorem projection_scan {tuple : ssa.ValId} {fresh initial final : Values}
    {old emitted result : Instructions}
    (run : opt.sroa.sroa_phis_loop0_loop4_loop0 tuple fresh initial old emitted 0#usize = ok (final, result)) :
    Sroa.ProjectionScan tuple fresh old initial emitted old.len final result :=
  Sroa.projection_scan run

inductive ProjectionRows (tuple : ssa.ValId) (fresh : Values) (old : Blocks)
    (initial : Values) : Nat → Blocks → Values → Prop where
  | start : ProjectionRows tuple fresh old initial 0 old initial
  | append {i before after subst assigned row kept} :
      ProjectionRows tuple fresh old initial i.val before subst →
      before.val[i.val]? = some row →
      Sroa.ProjectionScan tuple fresh row.instrs subst
        (alloc.vec.Vec.with_capacity ssa.SsaInstr row.instrs.len)
        row.instrs.len assigned kept →
      after = before.set i { row with instrs := kept } →
      ProjectionRows tuple fresh old initial (i.val + 1) after assigned

private theorem projection_row {tuple : ssa.ValId} {fresh initial final : Values}
    {before after : Blocks} {i j : Usize}
    (run : opt.sroa.sroa_phis_loop0_loop4.body tuple fresh before initial i = ok (.cont (after, final, j))) :
    j.val = i.val + 1 ∧ ∃ row kept, before.val[i.val]? = some row ∧
      Sroa.ProjectionScan tuple fresh row.instrs initial
        (alloc.vec.Vec.with_capacity ssa.SsaInstr row.instrs.len)
        row.instrs.len final kept ∧
      after = before.set i { row with instrs := kept } := by
  simp only [opt.sroa.sroa_phis_loop0_loop4.body] at run
  split at run
  · obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨read, rfl⟩ := open_row opened
    simp only [core.mem.replace] at run
    obtain ⟨⟨assigned, kept⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨intermediate, put⟩, openedAgain, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨readAgain, rfl⟩ := open_row openedAgain
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at readAgain
    cases Option.some.inj readAgain
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, row, kept, read, projection_scan scanned, ?_⟩
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.set_val_eq, List.set_set]
  · cases Result.ok_injective run

theorem projection_rows {tuple : ssa.ValId} {fresh initial final : Values} {before after : Blocks}
    (run : opt.sroa.sroa_phis_loop0_loop4 tuple fresh before initial 0#usize = ok (after, final)) :
    ProjectionRows tuple fresh before initial before.val.length after final := by
  unfold opt.sroa.sroa_phis_loop0_loop4 at run
  refine loop_partial _
    (fun (rows, subst, i) => rows.val.length = before.val.length ∧ i.val ≤ before.val.length ∧
      ProjectionRows tuple fresh before initial i.val rows subst)
    (fun (rows, subst) => ProjectionRows tuple fresh before initial before.val.length rows subst)
    ?_ _ ⟨rfl, Nat.zero_le _, .start⟩ _ run
  rintro ⟨rows, subst, i⟩ ⟨sameLength, within, prior⟩
  constructor
  · rintro ⟨result, substituted⟩ stop
    simp only [opt.sroa.sroa_phis_loop0_loop4.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      cases Result.ok_injective stop
      have complete : i.val = before.val.length := le_antisymm within
        (by simpa [← sameLength] using beyond)
      exact complete ▸ prior
  · rintro ⟨result, assigned, j⟩ step
    obtain ⟨inc, row, kept, read, scanned, rfl⟩ := projection_row step
    have bound := (List.getElem?_eq_some_iff.mp read).1
    refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sameLength, by omega, ?_⟩
    rw [inc]
    exact .append prior read scanned rfl

end BeamcProofs.Opt.Extracted.SroaPhis
