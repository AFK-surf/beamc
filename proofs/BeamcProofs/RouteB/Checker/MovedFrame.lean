import BeamcProofs.RouteB.Checker.AllocFrame
import BeamcProofs.CertCheck.ArenaFacts

/-!
# The search through moved words only grows the arena (MOVED-OK; G7)

`gt_moved_is`: `path_check.moved_is`, which looks for a value's word among the names the collections gave, whatever
it answers, extends the arena (`ArenaFrame.Fr`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.MovedFrame

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.RouteB.Checker.SrcFrame
open BeamcProofs.RouteB.Checker.AllocFrame (gt_alloc_word)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

theorem gt_view_is_loop {ar : Arena} {ps : certcheck_mach.path_check.P} {v got : U32} {work : U64}
    {lo y : U32} {found : Bool} :
    GT ar (certcheck_mach.path_check.view_is_loop ar ps v got work lo y found) (fun x => x.2.1) := by
  have j0 := @gt_wexpand_from
  have j1 := @gt_alloc_word
  unfold certcheck_mach.path_check.view_is_loop
  refine gt_loop (ga := fun (x : Arena × U64 × U32 × Bool) => x.1)
    (gb := fun (z : Bool × Arena × U64) => z.2.1) _ ?_ (ar, work, y, found)
  rintro ⟨ar1, w1, y1, f1⟩
  dsimp only
  unfold certcheck_mach.path_check.view_is_loop.body
  kcrawl

theorem gt_view_is {ar : Arena} {ps : certcheck_mach.path_check.P} {seed : Slice (U32 × U32)}
    {v ep got : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.view_is ar ps seed v ep got work) (fun x => x.2.1) := by
  have j0 := @gt_wexpand_from
  have j1 := @gt_alloc_word
  have jl := @gt_view_is_loop
  unfold certcheck_mach.path_check.view_is
  kcrawl

theorem gt_view_name_loop {ar : Arena} {ps : certcheck_mach.path_check.P} {y n : U32}
    {work : U64} {out lo y1 : U32} :
    GT ar (certcheck_mach.path_check.view_name_loop ar ps y n work out lo y1) (fun x => x.2.1) := by
  have j0 := @gt_wexpand_from
  have j1 := @gt_alloc_word
  unfold certcheck_mach.path_check.view_name_loop
  refine gt_loop (ga := fun (x : Arena × U64 × U32 × U32) => x.1)
    (gb := fun (z : U32 × Arena × U64) => z.2.1) _ ?_ (ar, work, out, y1)
  rintro ⟨ar1, w1, o1, y2⟩
  dsimp only
  unfold certcheck_mach.path_check.view_name_loop.body
  kcrawl

theorem gt_view_name {ar : Arena} {ps q : certcheck_mach.path_check.P} {n : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.view_name ar ps q n work) (fun x => x.2.1) := by
  have j0 := @gt_wexpand_from
  have j1 := @gt_alloc_word
  have jl := @gt_view_name_loop
  unfold certcheck_mach.path_check.view_name
  kcrawl

theorem gt_moved_name {ar : Arena} {ps last first : certcheck_mach.path_check.P} {n : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.moved_name ar ps last first n work) (fun x => x.2.1) := by
  have j0 := @gt_view_name
  unfold certcheck_mach.path_check.moved_name
  kcrawl

theorem gt_moved_step {ar : Arena} {ps : certcheck_mach.path_check.P} {m : certcheck_mach.path_check.Moves}
    {nodes : Slice U32} {e : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.moved_step ar ps m nodes e work) (fun x => x.2.1) := by
  have j0 := @gt_moved_name
  have j1 := @gt_wexpand_from
  have jl : ∀ {ar : Arena} {last first : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
      {alive : alloc.vec.Vec U32} {v v1 : alloc.vec.Vec (U32 × U32)} {i : Usize} {work : U64},
      GT ar (certcheck_mach.path_check.moved_step_loop ar ps nodes e work last first lits alive v v1 i)
        (fun x => x.1) := by
    intro ar last first lits alive v v1 i work
    unfold certcheck_mach.path_check.moved_step_loop
    refine gt_loop (ga := fun (x : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec (U32 × U32) × Usize) => x.1)
      (gb := fun (y : Arena × U64 × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec (U32 × U32)) => y.1) _ ?_
      (ar, work, v, v1, i)
    rintro ⟨ar1, w1, a1, b1, i1⟩
    dsimp only
    unfold certcheck_mach.path_check.moved_step_loop.body
    kcrawl
  unfold certcheck_mach.path_check.moved_step
  kcrawl

theorem gt_moved_words {ar : Arena} {ps : certcheck_mach.path_check.P} {v ep : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.moved_words ar ps v ep work) (fun x => x.2.1) := by
  have j0 := @gt_moved_step
  have jl : ∀ {ar : Arena} {m : certcheck_mach.path_check.Moves} {e : U32} {nodes : alloc.vec.Vec U32}
      {work : U64}, GT ar (certcheck_mach.path_check.moved_words_loop ar ps ep work m e nodes) (fun x => x.2.1) := by
    intro ar m e nodes work
    unfold certcheck_mach.path_check.moved_words_loop
    refine gt_loop (ga := fun (x : Arena × U64 × certcheck_mach.path_check.Moves × U32) => x.1)
      (gb := fun (y : certcheck_mach.path_check.Moves × Arena × U64) => y.2.1) _ ?_ (ar, work, m, e)
    rintro ⟨ar1, w1, m1, e1⟩
    dsimp only
    unfold certcheck_mach.path_check.moved_words_loop.body
    kcrawl
  unfold certcheck_mach.path_check.moved_words
  kcrawl

theorem gt_moved_by_name {ar : Arena} {ps : certcheck_mach.path_check.P} {v ep got : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.moved_by_name ar ps v ep got work) (fun x => x.2.1) := by
  have j0 := @gt_moved_words
  have j1 := @gt_view_is
  unfold certcheck_mach.path_check.moved_by_name
  kcrawl

theorem gt_word_carried {ar : Arena} {ps : certcheck_mach.path_check.P} {v ep got : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.word_carried ar ps v ep got work) (fun x => x.2.1) := by
  have j0 := @gt_wexpand
  have jl : ∀ {ar : Arena} {alive : alloc.vec.Vec U32} {now : certcheck_word.Lits} {work : U64} {y : U32},
      GT ar (certcheck_mach.path_check.word_carried_loop ar v ep got work alive now y) (fun x => x.2.1) := by
    intro ar alive now work y
    unfold certcheck_mach.path_check.word_carried_loop
    refine gt_loop (ga := fun (x : Arena × U64 × U32) => x.1) (gb := fun (y : Bool × Arena × U64) => y.2.1) _ ?_
      (ar, work, y)
    rintro ⟨ar1, w1, y1⟩
    dsimp only
    unfold certcheck_mach.path_check.word_carried_loop.body
    kcrawl
  unfold certcheck_mach.path_check.word_carried
  kcrawl

theorem gt_moved_is {ar : Arena} {ps : certcheck_mach.path_check.P} {v ep got : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.moved_is ar ps v ep got work) (fun x => x.2.1) := by
  have j0 := @gt_moved_by_name
  have j1 := @gt_word_carried
  unfold certcheck_mach.path_check.moved_is
  kcrawl

/-- **`moved_is` accepts no word for a value's own leaf or a call's result**: those have no word but their own. -/
theorem moved_is_leaf {ar a1 : Arena} {ps : certcheck_mach.path_check.P} {v ep got : U32} {work w1 : U64}
    (h : certcheck_mach.path_check.moved_is ar ps v ep got work = ok (true, a1, w1)) :
    v ≠ ssa_sym.sym.NONE ∧ got ≠ ssa_sym.sym.NONE ∧ ∀ u, ar.nodes.val[v.val]? ≠ some (.Val u) ∧
      ar.nodes.val[v.val]? ≠ some (.Fresh u) := by
  unfold certcheck_mach.path_check.moved_is at h
  split at h
  · cases Result.ok_injective h
  rename_i vne
  split at h
  · cases Result.ok_injective h
  rename_i gne
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i hf
  refine ⟨vne, gne, fun u => ?_⟩
  unfold certcheck_mach.path_check.src_leaf at hb
  obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
  have hg := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  constructor <;> intro e <;> rw [e] at hg <;> cases hg <;> exact hf (Result.ok_injective hb).symm

end BeamcProofs.RouteB.Checker.MovedFrame
