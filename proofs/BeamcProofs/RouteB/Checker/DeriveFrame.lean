import BeamcProofs.RouteB.Checker.JustifiesFrame

/-!
# DERIVE-DECISION-FRAME: `derive_decision` adds machine-word nodes only (B3; DECIDE, review B 12-19)

`derive_decision` replays the certificate's derive steps (`derive_run` → `derive_replay_range` →
`apply_step` → the `row_*` transfer functions). The only arena writes on that path are
`wexpand` (through `word`), `Arena.imm` / `Arena.add` and the `And` node of `and_node`: all machine
words. So every arena the decision returns extends its input by machine-word nodes (`GTW`), the
`hD` premise of `JustifiesOk.justOk_of` / `jframe_forall`, now a theorem (`gtw_derive_decision`).
-/

namespace BeamcProofs.RouteB.Checker.JustifiesFrame

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame

theorem gtw_derive_word :
    ∀ {ar g v work}, GTW ar (certcheck_derive.word ar g v work) (fun x => x.2.1) := by
  intro ar g v work
  have jw0 := @gtw_wexpand
  unfold certcheck_derive.word
  wcrawl

theorem gtw_and_node :
    ∀ {ar x y}, GTW ar (certcheck_derive.and_node ar x y) (fun x => x.2) := by
  intro ar x y
  have jw0 := @gtw_imm
  unfold certcheck_derive.and_node
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_prim :
    ∀ {ar g st s work}, GTW ar (certcheck_derive.row_prim ar g st s work) (fun x => x.1) := by
  intro ar g st s work
  have jw2 := @gtw_derive_word
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_prim
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_cmp :
    ∀ {ar g st s work}, GTW ar (certcheck_derive.row_cmp ar g st s work) (fun x => x.1) := by
  intro ar g st s work
  have jw1 := @gtw_and_node
  have jw2 := @gtw_derive_word
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_cmp
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_hdr_inv :
    ∀ {ar g st s work}, GTW ar (certcheck_derive.row_hdr_inv ar g st s work) (fun x => x.1) := by
  intro ar g st s work
  have jw0 := @gtw_derive_word
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_hdr_inv
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_hdr :
    ∀ {ar g st s work}, GTW ar (certcheck_derive.row_hdr ar g st s work) (fun x => x.1) := by
  intro ar g st s work
  have jw0 := @gtw_derive_word
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_hdr
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_type_inv :
    ∀ {ar g st s work}, GTW ar (certcheck_derive.row_type_inv ar g st s work) (fun x => x.1) := by
  intro ar g st s work
  have jw0 := @gtw_derive_word
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_type_inv
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_type :
    ∀ {ar g st s work}, GTW ar (certcheck_derive.row_type ar g st s work) (fun x => x.1) := by
  intro ar g st s work
  have jw0 := @gtw_derive_word
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_type
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_saturate_loop2 :
    ∀ {ar i i1 l v v1 v2 i2 v3 v4 v5 v6 b was work v7},
      GTW ar (certcheck_derive.row_saturate_loop2 ar i i1 l v v1 v2 i2 v3 v4 v5 v6 b was work v7)
        (fun x => x.1) := by
  intro ar i i1 l v v1 v2 i2 v3 v4 v5 v6 b was work v7
  have jw0 := @gtw_row_hdr_inv
  have jw1 := @gtw_row_type_inv
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_saturate_loop2
  refine gtw_loop
    (ga := fun (x : Arena × alloc.vec.Vec (U32 × certcheck_derive.Dom) × alloc.vec.Vec (U32 × U64) ×
      alloc.vec.Vec (U8 × U32 × U32) × alloc.vec.Vec (U32 × Bool) × Bool × Bool × U64 × Usize) => x.1)
    (gb := fun (y : Arena × alloc.vec.Vec (U32 × certcheck_derive.Dom) × alloc.vec.Vec (U32 × U64) ×
      alloc.vec.Vec (U8 × U32 × U32) × alloc.vec.Vec (U32 × Bool) × Bool × Bool × U64) => y.1) _ ?_
    (ar, v3, v4, v5, v6, b, was, work, v7)
  rintro ⟨a1, x3, x4, x5, x6, b1, w1, k1, x7⟩
  dsimp only
  unfold certcheck_derive.row_saturate_loop2.body
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_saturate_loop3 :
    ∀ {ar i i1 l v v1 v2 i2 st work v3},
      GTW ar (certcheck_derive.row_saturate_loop3 ar i i1 l v v1 v2 i2 st work v3)
        (fun x => x.1) := by
  intro ar i i1 l v v1 v2 i2 st work v3
  have jw0 := @gtw_row_hdr_inv
  have jw1 := @gtw_row_type_inv
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_saturate_loop3
  refine gtw_loop
    (ga := fun (x : Arena × certcheck_derive.St × U64 × Usize) => x.1)
    (gb := fun (y : Arena × alloc.vec.Vec (U32 × certcheck_derive.Dom) × alloc.vec.Vec (U32 × U64) ×
      alloc.vec.Vec (U8 × U32 × U32) × alloc.vec.Vec (U32 × Bool) × Bool × Bool × U64) => y.1) _ ?_
    (ar, st, work, v3)
  rintro ⟨a1, s1, k1, x3⟩
  dsimp only
  unfold certcheck_derive.row_saturate_loop3.body
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_row_saturate :
    ∀ {ar g st work}, GTW ar (certcheck_derive.row_saturate ar g st work) (fun x => x.1) := by
  intro ar g st work
  have jw0 := @gtw_derive_word
  have jw1 := @gtw_row_saturate_loop2
  have jw2 := @gtw_row_saturate_loop3
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.row_saturate
  wcrawl

set_option maxHeartbeats 3000000 in
theorem gtw_apply_step :
    ∀ {ar g st s0 work}, GTW ar (certcheck_derive.apply_step ar g st s0 work) (fun x => x.1) := by
  intro ar g st s0 work
  have jw0 := @gtw_row_prim
  have jw1 := @gtw_row_cmp
  have jw2 := @gtw_row_hdr_inv
  have jw3 := @gtw_row_hdr
  have jw4 := @gtw_row_type_inv
  have jw5 := @gtw_row_type
  have jw6 := @gtw_row_saturate
  have jb0 := @gtw_imm
  have jb1 := @gtw_add
  have jb2 := @gtw_is_small
  have jb3 := @gtw_no_ovf
  have jb4 := @gtw_eq_lit
  have jb5 := @gtw_alu
  have jb6 := @gtw_shift
  unfold certcheck_derive.apply_step
  wcrawl

theorem gtw_derive_replay_range_loop1 :
    ∀ {ar i i1 l v v1 v2 i2 steps «end» work st s},
      GTW ar (certcheck_derive.derive_replay_range_loop1 ar i i1 l v v1 v2 i2 steps «end» work st s)
        (fun x => x.1) := by
  intro ar i i1 l v v1 v2 i2 steps «end» work st s
  have jw0 := @gtw_apply_step
  unfold certcheck_derive.derive_replay_range_loop1
  refine gtw_loop
    (ga := fun (x : Arena × U64 × certcheck_derive.St × Usize) => x.1)
    (gb := fun (y : Arena × U64 × certcheck_derive.St) => y.1) _ ?_ (ar, work, st, s)
  rintro ⟨a1, k1, s1, x1⟩
  dsimp only
  unfold certcheck_derive.derive_replay_range_loop1.body
  wcrawl

theorem gtw_derive_replay_range :
    ∀ {ar g steps first «end» work},
      GTW ar (certcheck_derive.derive_replay_range ar g steps first «end» work) (fun x => x.2.1) := by
  intro ar g steps first «end» work
  have jw0 := @gtw_derive_replay_range_loop1
  unfold certcheck_derive.derive_replay_range
  wcrawl

theorem gtw_derive_run :
    ∀ {ar ps px step first count cond work},
      GTW ar (certcheck_mach.path_check.derive_run ar ps px step first count cond work)
        (fun x => x.2.1) := by
  intro ar ps px step first count cond work
  have jw0 := @gtw_derive_replay_range
  unfold certcheck_mach.path_check.derive_run
  wcrawl

/-- **DERIVE-DECISION-FRAME**: the `Derive` decision extends the arena by machine-word nodes only
(the `hD` premise of `justOk_of` / `jframe_forall`). -/
theorem gtw_derive_decision :
    ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1) := by
  intro ar ps px step first count cond holds work
  have jw0 := @gtw_derive_run
  unfold certcheck_mach.path_check.derive_decision
  wcrawl

end BeamcProofs.RouteB.Checker.JustifiesFrame
