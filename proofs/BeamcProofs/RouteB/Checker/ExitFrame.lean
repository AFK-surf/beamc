import BeamcProofs.RouteB.Checker.AllocFrame
import BeamcProofs.RouteB.Checker.Rule6Args

/-! # The arena frames the exit rules use

`ExitWords`, `AllocWord` and `EndLoc` read words through `vword_at` (`wexpand`, then `alloc_word`) and nodes
through `src_val`; all only extend the arena. This gathers the frames they use: `AllocFrame`'s for the three
functions of the `alloc_word` block at one depth (`aw_all`), `gt_vword_at`, and `Rule6Args`' `gt_src_val` and
`fr_down`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ExitFrame

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame

export BeamcProofs.RouteB.Checker.AllocFrame (gt_alloc_at gt_alloc_word)
export BeamcProofs.RouteB.Checker.Rule6Args (gt_src_val fr_down)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-- `alloc_word`, `field_word` and `field_words` at any depth only grow the arena. -/
theorem aw_all (depth : U32) :
    (∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (v : U32) (work : U64),
      GT ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1)) ∧
    (∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (x : U32) (work : U64),
      GT ar (certcheck_mach.path_check.field_word ar ps x depth work) (fun x => x.2.1)) ∧
    ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (items : Slice U32) (i : Usize) (work : U64)
      (want : alloc.vec.Vec U32),
      GT ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1) :=
  ⟨fun _ _ _ _ => AllocFrame.gt_alloc_word, fun _ _ _ _ => AllocFrame.gt_field_word (AllocFrame.allocAt _),
    fun _ _ _ _ _ _ => AllocFrame.gt_field_words (AllocFrame.allocAt _) _ le_rfl⟩

theorem add1_u32 {k k1 : U32} (h : k + 1#u32 = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#u32
  rw [h] at this; simp at this; simpa using this.2.1

theorem gt_vword_at {ar : Arena} {ps : certcheck_mach.path_check.P} {v epoch : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.vword_at ar ps v epoch work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w, ar1, work1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_wexpand _ hw
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact f1
  · split at h
    · exact f1.trans (AllocFrame.gt_alloc_word _ h)
    · cases Result.ok_injective h; exact f1

theorem gt_exit_word_ok {ar : Arena} {ps : certcheck_mach.path_check.P} {v got : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.exit_word_ok ar ps v got work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.exit_word_ok at h
  obtain ⟨⟨w, ar1, w1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_vword_at _ (by unfold certcheck_mach.path_check.vword at hw; exact hw)
  simp only [uncurry_apply_pair] at h
  split at h
  · split at h
    · cases Result.ok_injective h; exact f1
    · exact f1.trans (MovedFrame.gt_moved_is _ h)
  · exact f1.trans (MovedFrame.gt_moved_is _ h)

end BeamcProofs.RouteB.Checker.ExitFrame
