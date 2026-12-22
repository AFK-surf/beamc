import BeamcProofs.Sim.F0.CertBridgeFunc
import BeamcCore.CertCheck.Funs

/-!
# CUT-STRUCT-UNCHECKED: the cut slice's structural predicates are the strict route's (V1b)

`mach_verify::cert`'s structural predicates are extracted twice: in `BeamcCore.MachVerify` (the
strict route, `check_func_cert`) and in `BeamcCore.CertCheck` (the cut route, `check_func_struct`),
over the same types. The two texts agree up to how a loop is written (`partial_fixpoint` recursion
there, `loop body` here). So a predicate accepting in the cut slice accepts in the strict one
(`*_ok`), and the strict route's lemmas (`Sim/F0/CertBridge*.lean`) read it. Functions without a
loop are equal (`*_eq`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StructSlice

open BeamcProofs.Ssa (bind_eq_ok)

section Replay

open Lean.Order Aeneas.Data.Coinductive

unseal Result in
/-- **A loop replayed by a recursion**: if `F` follows every step of `body`, a result of the loop is
`F`'s. No termination bound: a diverging loop has no result. -/
theorem loop_replay {α β : Type} (body : α → Result (ControlFlow α β)) (F : α → Result β)
    (step : ∀ x y z, body x = ok (.cont y) → F y = ok z → F x = ok z)
    (stop : ∀ x z, body x = ok (.done z) → F x = ok z) :
    ∀ x z, loop body x = ok z → F x = ok z := by
  refine loop.fixpoint_induct body (fun run => ∀ x z, run x = ok z → F x = ok z) ?_ ?_
  · refine admissible_pi_apply (fun x (r : Result β) => ∀ z, r = ok z → F x = ok z) ?_
    intro x c hc hgood z hret
    exact hgood _ (ITree.csup_ret_mem hc hret) z rfl
  · intro run ih x z hr
    obtain ⟨s, hs, hr⟩ := (bind_eq_ok _ _ _).mp hr
    cases s with
    | cont y => exact step x y z hs (ih y z hr)
    | done w =>
      cases Result.ok_injective hr
      exact stop x _ hs

end Replay

/-- One bind of `h`, replayed as the goal's first bind (the same term up to unfolding). -/
macro "bstep " h:ident : tactic => `(tactic| (
  obtain ⟨w, e, h'⟩ := (bind_eq_ok _ _ _).mp $h
  refine (bind_eq_ok _ _ _).mpr ⟨w, by first | exact e | with_unfolding_all exact e, ?_⟩
  clear $h
  rename' h' => $h))

/-- As `bstep`, through an inner loop's lemma. -/
macro "bstep " h:ident " using " l:ident : tactic => `(tactic| (
  obtain ⟨w, e, h'⟩ := (bind_eq_ok _ _ _).mp $h
  refine (bind_eq_ok _ _ _).mpr ⟨w, $l e, ?_⟩
  clear $h
  rename' h' => $h))

/-- As `bstep`, the bound value a pair. -/
macro "bstepP " h:ident : tactic => `(tactic| (
  obtain ⟨⟨a, b⟩, e, h'⟩ := (bind_eq_ok _ _ _).mp $h
  refine (bind_eq_ok _ _ _).mpr ⟨(a, b), by first | exact e | with_unfolding_all exact e, ?_⟩
  try dsimp only at h' ⊢
  clear $h
  rename' h' => $h))

macro "bstepP " h:ident " using " l:ident : tactic => `(tactic| (
  obtain ⟨⟨a, b⟩, e, h'⟩ := (bind_eq_ok _ _ _).mp $h
  refine (bind_eq_ok _ _ _).mpr ⟨(a, b), $l e, ?_⟩
  try dsimp only at h' ⊢
  clear $h
  rename' h' => $h))

/-- As `bstep`, the bound value an export row. -/
macro "bstepQ " h:ident : tactic => `(tactic| (
  obtain ⟨⟨a, b, c, d⟩, e, h'⟩ := (bind_eq_ok _ _ _).mp $h
  refine (bind_eq_ok _ _ _).mpr ⟨(a, b, c, d), by first | exact e | with_unfolding_all exact e, ?_⟩
  try dsimp only at h' ⊢
  clear $h
  rename' h' => $h))

theorem NONE_eq : @BeamcCore.CertCheck.mach_verify.cert.NONE = @BeamcCore.MachVerify.mach_verify.cert.NONE := by with_unfolding_all rfl

theorem NO_REG_eq : @BeamcCore.CertCheck.mach_verify.cert.NO_REG = @BeamcCore.MachVerify.mach_verify.cert.NO_REG := by with_unfolding_all rfl

theorem X86_CSRS_eq : @BeamcCore.CertCheck.mach_verify.cert.X86_CSRS = @BeamcCore.MachVerify.mach_verify.cert.X86_CSRS := by with_unfolding_all rfl

theorem X86_CARGS_eq : @BeamcCore.CertCheck.mach_verify.cert.X86_CARGS = @BeamcCore.MachVerify.mach_verify.cert.X86_CARGS := by with_unfolding_all rfl

theorem A64_CSRS_eq : @BeamcCore.CertCheck.mach_verify.cert.A64_CSRS = @BeamcCore.MachVerify.mach_verify.cert.A64_CSRS := by with_unfolding_all rfl

theorem A64_CARGS_eq : @BeamcCore.CertCheck.mach_verify.cert.A64_CARGS = @BeamcCore.MachVerify.mach_verify.cert.A64_CARGS := by with_unfolding_all rfl

theorem is_label_eq : @BeamcCore.CertCheck.mach_verify.cert.is_label = @BeamcCore.MachVerify.mach_verify.cert.is_label := by with_unfolding_all rfl

theorem jump_label_eq : @BeamcCore.CertCheck.mach_verify.cert.jump_label = @BeamcCore.MachVerify.mach_verify.cert.jump_label := by with_unfolding_all rfl

theorem depth_here_eq : @BeamcCore.CertCheck.mach_verify.cert.depth_here = @BeamcCore.MachVerify.mach_verify.cert.depth_here := by with_unfolding_all rfl

theorem same_eq : @BeamcCore.CertCheck.mach_verify.cert.same = @BeamcCore.MachVerify.mach_verify.cert.same := by with_unfolding_all rfl

theorem depth_keeping_eq : @BeamcCore.CertCheck.mach_verify.cert.depth_keeping = @BeamcCore.MachVerify.mach_verify.cert.depth_keeping := by with_unfolding_all rfl

theorem xmm_eq : @BeamcCore.CertCheck.mach_verify.cert.xmm = @BeamcCore.MachVerify.mach_verify.cert.xmm := by with_unfolding_all rfl

theorem gpr16_eq : @BeamcCore.CertCheck.mach_verify.cert.gpr16 = @BeamcCore.MachVerify.mach_verify.cert.gpr16 := by with_unfolding_all rfl

theorem tracked_eq : @BeamcCore.CertCheck.mach_verify.cert.tracked = @BeamcCore.MachVerify.mach_verify.cert.tracked := by with_unfolding_all rfl

theorem float_commutes_eq : @BeamcCore.CertCheck.mach_verify.cert.float_commutes = @BeamcCore.MachVerify.mach_verify.cert.float_commutes := by with_unfolding_all rfl

theorem int_cond_eq : @BeamcCore.CertCheck.mach_verify.cert.int_cond = @BeamcCore.MachVerify.mach_verify.cert.int_cond := by with_unfolding_all rfl

theorem a64_fpr_eq : @BeamcCore.CertCheck.mach_verify.cert.a64_fpr = @BeamcCore.MachVerify.mach_verify.cert.a64_fpr := by with_unfolding_all rfl

theorem a64_reg_eq : @BeamcCore.CertCheck.mach_verify.cert.a64_reg = @BeamcCore.MachVerify.mach_verify.cert.a64_reg := by with_unfolding_all rfl

theorem a64_tracked_eq : @BeamcCore.CertCheck.mach_verify.cert.a64_tracked = @BeamcCore.MachVerify.mach_verify.cert.a64_tracked := by with_unfolding_all rfl

theorem a64_base_eq : @BeamcCore.CertCheck.mach_verify.cert.a64_base = @BeamcCore.MachVerify.mach_verify.cert.a64_base := by with_unfolding_all rfl

theorem op_class_ok_eq : @BeamcCore.CertCheck.mach_verify.cert.op_class_ok = @BeamcCore.MachVerify.mach_verify.cert.op_class_ok := by with_unfolding_all rfl

theorem op_class_ok_a64_eq : @BeamcCore.CertCheck.mach_verify.cert.op_class_ok_a64 = @BeamcCore.MachVerify.mach_verify.cert.op_class_ok_a64 := by with_unfolding_all rfl

theorem writes_config_eq : @BeamcCore.CertCheck.mach_verify.cert.writes_config = @BeamcCore.MachVerify.mach_verify.cert.writes_config := by with_unfolding_all rfl

theorem local_dst_eq : @BeamcCore.CertCheck.mach_verify.cert.local_dst = @BeamcCore.MachVerify.mach_verify.cert.local_dst := by with_unfolding_all rfl

theorem pinned_eq : @BeamcCore.CertCheck.mach_verify.cert.pinned = @BeamcCore.MachVerify.mach_verify.cert.pinned := by with_unfolding_all rfl

theorem row_step_eq : @BeamcCore.CertCheck.mach_verify.cert.row_step = @BeamcCore.MachVerify.mach_verify.cert.row_step := by with_unfolding_all rfl

theorem ty_of_eq : @BeamcCore.CertCheck.mach_verify.cert.ty_of = @BeamcCore.MachVerify.mach_verify.cert.ty_of := by with_unfolding_all rfl

theorem frame_fits_eq : @BeamcCore.CertCheck.mach_verify.cert.frame_fits = @BeamcCore.MachVerify.mach_verify.cert.frame_fits := by with_unfolding_all rfl

theorem arch_of_eq : @BeamcCore.CertCheck.mach_verify.cert.arch_of = @BeamcCore.MachVerify.mach_verify.cert.arch_of := by with_unfolding_all rfl

theorem Fx_op_eq : @BeamcCore.CertCheck.mach_verify.cert.Fx.op = @BeamcCore.MachVerify.mach_verify.cert.Fx.op := by with_unfolding_all rfl

theorem Fx_label_pos_eq : @BeamcCore.CertCheck.mach_verify.cert.Fx.label_pos = @BeamcCore.MachVerify.mach_verify.cert.Fx.label_pos := by with_unfolding_all rfl

theorem depth_eq : @BeamcCore.CertCheck.mach_verify.cert.depth = @BeamcCore.MachVerify.mach_verify.cert.depth := by with_unfolding_all rfl

theorem grow_label_eq : @BeamcCore.CertCheck.mach_verify.cert.grow_label = @BeamcCore.MachVerify.mach_verify.cert.grow_label := by with_unfolding_all rfl

theorem first_frame_enter_loop_ok {ops : Slice beamc_core.mach.MachOp} {k : Usize} {q res : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.first_frame_enter_loop ops k q = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop ops k q = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.first_frame_enter_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop ops p.1 p.2) ?_ ?_ (k, q) res h
  · rintro ⟨k, q⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.first_frame_enter_loop.body ops k q = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop ops k q = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.first_frame_enter_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop.eq_def]
    rw [NONE_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 2 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨k, q⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.first_frame_enter_loop.body ops k q = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop ops k q = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.first_frame_enter_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.first_frame_enter_loop.eq_def]
    rw [NONE_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 2 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem frame_depth_ok_loop_ok {ac : BeamcCore.MachVerify.mach_verify.cert.ArchC} {sf : BeamcCore.Opt.ssa.SsaFunction} {fi : BeamcCore.Opt.ssa.FuncId}
    {i i1 i3 i4 i5 i7 : U32} {i2 : U16} {i6 : U8} {v : alloc.vec.Vec beamc_core.mach.MachOp}
    {v1 : alloc.vec.Vec BeamcCore.Mach.mach.JumpTable} {v2 : alloc.vec.Vec BeamcCore.Mach.mach.MachSafepoint}
    {fraw : BeamcCore.Opt.witness.FuncRegAllocWitness} {ras : BeamcCore.Mach.mach.RegAllocSource}
    {v3 : alloc.vec.Vec BeamcCore.Opt.ssa.PrimOp} {i8 i9 : U64} {v4 v5 : alloc.vec.Vec U32}
    {fc : BeamcCore.MachVerify.mach_verify.cert.FuncCert} {q kc : U32} {k : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok_loop ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc k ok1 = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok_loop ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc k ok1 = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok_loop ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc p.1 p.2) ?_ ?_ (k, ok1) res h
  · rintro ⟨k, ok1⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok_loop.body ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc k ok1 = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok_loop ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc k ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok_loop.eq_def]
    rw [depth_eq, depth_here_eq, depth_keeping_eq, same_eq, jump_label_eq, NONE_eq, Fx_label_pos_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 11 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨k, ok1⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok_loop.body ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc k ok1 = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok_loop ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc k ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok_loop.eq_def]
    rw [depth_eq, depth_here_eq, depth_keeping_eq, same_eq, jump_label_eq, NONE_eq, Fx_label_pos_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 11 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem jump_distance_ok_loop0_ok {ops : Slice beamc_core.mach.MachOp} {nl res : alloc.vec.Vec U32} {k : Usize} {c : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop0 ops nl k c = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop0 ops nl k c = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop0 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop0 ops p.1 p.2.1 p.2.2) ?_ ?_ (nl, k, c) res h
  · rintro ⟨nl, k, c⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop0.body ops nl k c = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop0 ops nl k c = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop0.eq_def]
    rw [is_label_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 5 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨nl, k, c⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop0.body ops nl k c = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop0 ops nl k c = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop0.eq_def]
    rw [is_label_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 5 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem jump_distance_ok_loop1_ok {ops : Slice beamc_core.mach.MachOp} {label_at : Slice U32} {nl : alloc.vec.Vec U32} {k : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop1 ops label_at nl k ok1 = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop1 ops label_at nl k ok1 = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop1 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop1 ops label_at nl p.1 p.2) ?_ ?_ (k, ok1) res h
  · rintro ⟨k, ok1⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop1.body ops label_at nl k ok1 = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop1 ops label_at nl k ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop1.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop1.eq_def]
    rw [jump_label_eq, NONE_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 4 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨k, ok1⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop1.body ops label_at nl k ok1 = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop1 ops label_at nl k ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok_loop1.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok_loop1.eq_def]
    rw [jump_label_eq, NONE_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 4 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem register_class_ok_loop_ok {x : BeamcCore.MachVerify.mach_verify.cert.Fx} {k : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.register_class_ok_loop x k ok1 = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.register_class_ok_loop x k ok1 = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.register_class_ok_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.register_class_ok_loop x p.1 p.2) ?_ ?_ (k, ok1) res h
  · rintro ⟨k, ok1⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.register_class_ok_loop.body x k ok1 = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.register_class_ok_loop x k ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.register_class_ok_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.register_class_ok_loop.eq_def]
    rw [op_class_ok_a64_eq, op_class_ok_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 3 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨k, ok1⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.register_class_ok_loop.body x k ok1 = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.register_class_ok_loop x k ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.register_class_ok_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.register_class_ok_loop.eq_def]
    rw [op_class_ok_a64_eq, op_class_ok_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 3 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem csr_mask_roots_ok_loop0_loop0_ok {mask : U8} {ok1 : Bool} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot} {n : I32} {j : Usize} {res : Bool × I32}
    (h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0_loop0 mask ok1 rs n j = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0_loop0 mask ok1 rs n j = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0_loop0 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0_loop0 mask p.1 rs p.2.1 p.2.2) ?_ ?_ (ok1, n, j) res h
  · rintro ⟨ok1, n, j⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0_loop0.body mask rs ok1 n j = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0_loop0 mask ok1 rs n j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 2 bstep h
    bstepP h
    bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨ok1, n, j⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0_loop0.body mask rs ok1 n j = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0_loop0 mask ok1 rs n j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 2 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

theorem csr_mask_roots_ok_loop0_ok {v : alloc.vec.Vec BeamcCore.Mach.mach.MachSafepoint} {mask : U8} {s : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0 v mask s ok1 = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0 v mask s ok1 = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0 v mask p.1 p.2) ?_ ?_ (s, ok1) res h
  · rintro ⟨s, ok1⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0.body v mask s ok1 = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0 v mask s ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    bstep h
    bstepP h using csr_mask_roots_ok_loop0_loop0_ok
    iterate 3 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨s, ok1⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0.body v mask s ok1 = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0 v mask s ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    iterate 3 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem csr_mask_roots_ok_loop1_ok {ac : BeamcCore.MachVerify.mach_verify.cert.ArchC} {sf : BeamcCore.Opt.ssa.SsaFunction} {fi : BeamcCore.Opt.ssa.FuncId}
    {i i1 i3 i4 i5 i7 : U32} {i2 : U16} {i6 : U8} {v : alloc.vec.Vec beamc_core.mach.MachOp}
    {v1 : alloc.vec.Vec BeamcCore.Mach.mach.JumpTable} {v2 : alloc.vec.Vec BeamcCore.Mach.mach.MachSafepoint}
    {fraw : BeamcCore.Opt.witness.FuncRegAllocWitness} {ras : BeamcCore.Mach.mach.RegAllocSource}
    {v3 : alloc.vec.Vec BeamcCore.Opt.ssa.PrimOp} {i8 i9 : U64} {v4 v5 : alloc.vec.Vec U32}
    {fc : BeamcCore.MachVerify.mach_verify.cert.FuncCert} {q kc : U32} {k : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop1 ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc ok1 q kc k = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop1 ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc ok1 q kc k = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop1 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop1 ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc p.1 q kc p.2) ?_ ?_ (ok1, k) res h
  · rintro ⟨ok1, k⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop1.body ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc ok1 k = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop1 ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc ok1 q kc k = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop1.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop1.eq_def]
    rw [depth_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 4 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨ok1, k⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop1.body ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc q kc ok1 k = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop1 ac sf fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2 fraw ras v3 i8 i9 v4 v5 fc ok1 q kc k = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok_loop1.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok_loop1.eq_def]
    rw [depth_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 4 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem roots_in_frame_loop0_loop0_ok {i i1 : U64} {ok1 : Bool} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot} {j : Usize} {res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0_loop0 i i1 ok1 rs j = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0_loop0 i i1 ok1 rs j = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0_loop0 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0_loop0 i i1 p.1 rs p.2) ?_ ?_ (ok1, j) res h
  · rintro ⟨ok1, j⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0_loop0.body i i1 rs ok1 j = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0_loop0 i i1 ok1 rs j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 4 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨ok1, j⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0_loop0.body i i1 rs ok1 j = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0_loop0 i i1 ok1 rs j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 4 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem roots_in_frame_loop0_ok {x : BeamcCore.MachVerify.mach_verify.cert.Fx} {s : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0 x s ok1 = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0 x s ok1 = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0 at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0 x p.1 p.2) ?_ ?_ (s, ok1) res h
  · rintro ⟨s, ok1⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0.body x s ok1 = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0 x s ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    bstep h
    bstep h using roots_in_frame_loop0_loop0_ok
    bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨s, ok1⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0.body x s ok1 = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0 x s ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame_loop0.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.roots_in_frame_loop0.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    exfalso
    iterate 3 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem no_literal_lea_loop_ok {mf : BeamcCore.Mach.mach.PhysMachFunction} {k : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop mf ok1 k = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.no_literal_lea_loop mf ok1 k = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.no_literal_lea_loop mf p.1 p.2) ?_ ?_ (ok1, k) res h
  · rintro ⟨ok1, k⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop.body mf ok1 k = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.no_literal_lea_loop mf ok1 k = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.no_literal_lea_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c1]
    iterate 4 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨ok1, k⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop.body mf ok1 k = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.no_literal_lea_loop mf ok1 k = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.no_literal_lea_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c1]
    rw [if_pos c1]
    exfalso
    iterate 4 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem export_arities_ok_loop_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : BeamcCore.Opt.ssa.FuncId} {n e : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.export_arities_ok_loop prog fi n ok1 e = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.export_arities_ok_loop prog fi n ok1 e = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.export_arities_ok_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.export_arities_ok_loop prog p.1 n p.2.1 p.2.2) ?_ ?_ (fi, ok1, e) res h
  · rintro ⟨fi, ok1, e⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.export_arities_ok_loop.body prog n fi ok1 e = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.export_arities_ok_loop prog fi n ok1 e = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.export_arities_ok_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.export_arities_ok_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c1]
    bstepQ h
    iterate 2 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨fi, ok1, e⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.export_arities_ok_loop.body prog n fi ok1 e = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.export_arities_ok_loop prog fi n ok1 e = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.export_arities_ok_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.export_arities_ok_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c1]
    rw [if_pos c1]
    exfalso
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    iterate 2 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem entry_params_term_loop_ok {fi : BeamcCore.Opt.ssa.FuncId} {i i1 : U32} {i2 : U16} {cc : BeamcCore.Opt.ssa.CallConv}
    {v v1 v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType} {v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock}
    {entry : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {j : Usize} {ok1 res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.entry_params_term_loop fi i i1 i2 cc v v1 v2 v3 entry ok1 j = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.entry_params_term_loop fi i i1 i2 cc v v1 v2 v3 entry ok1 j = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.entry_params_term_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.entry_params_term_loop fi i i1 i2 cc v v1 v2 v3 entry p.1 p.2) ?_ ?_ (ok1, j) res h
  · rintro ⟨ok1, j⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.entry_params_term_loop.body fi i i1 i2 cc v v1 v2 v3 entry ok1 j = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.entry_params_term_loop fi i i1 i2 cc v v1 v2 v3 entry ok1 j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.entry_params_term_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.entry_params_term_loop.eq_def]
    rw [ty_of_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c1]
    iterate 5 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨ok1, j⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.entry_params_term_loop.body fi i i1 i2 cc v v1 v2 v3 entry ok1 j = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.entry_params_term_loop fi i i1 i2 cc v v1 v2 v3 entry ok1 j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.entry_params_term_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.entry_params_term_loop.eq_def]
    rw [ty_of_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c1]
    rw [if_pos c1]
    exfalso
    iterate 5 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem nsaved_loop_ok {a : BeamcCore.MachVerify.mach_verify.cert.ArchC} {mask : U8} {i : Usize} {n res : U64}
    (h : BeamcCore.CertCheck.mach_verify.cert.nsaved_loop a mask i n = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.nsaved_loop a mask i n = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.nsaved_loop at h
  refine loop_replay _ (fun p => BeamcCore.MachVerify.mach_verify.cert.nsaved_loop a mask p.1 p.2) ?_ ?_ (i, n) res h
  · rintro ⟨i, n⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.nsaved_loop.body a mask i n = ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.nsaved_loop a mask i n = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.nsaved_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.nsaved_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c1]
    iterate 4 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨i, n⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.nsaved_loop.body a mask i n = ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.nsaved_loop a mask i n = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.nsaved_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.nsaved_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c1]
    rw [if_pos c1]
    exfalso
    iterate 4 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem clone_function (f : BeamcCore.Opt.ssa.SsaFunction) :
    BeamcCore.CertCheck.ssa.SsaFunction.Insts.CoreCloneClone.clone f = ok f := by
  have e : @BeamcCore.CertCheck.ssa.SsaFunction.Insts.CoreCloneClone.clone =
      @BeamcCore.MachVerify.ssa.SsaFunction.Insts.CoreCloneClone.clone := by with_unfolding_all rfl
  rw [e]; exact BeamcProofs.Sim.F0.CertBridge.mv_clone_function f

theorem clone_physfn (mf : BeamcCore.Mach.mach.PhysMachFunction) :
    BeamcCore.CertCheck.mach.PhysMachFunction.Insts.CoreCloneClone.clone mf = ok mf := by
  have e : @BeamcCore.CertCheck.mach.PhysMachFunction.Insts.CoreCloneClone.clone =
      @BeamcCore.MachVerify.mach.PhysMachFunction.Insts.CoreCloneClone.clone := by with_unfolding_all rfl
  rw [e]; exact BeamcProofs.Sim.F0.CertBridge.mv_clone_physfn mf

/-- `check_func_struct`'s label loop is `check_func_cert`'s. -/
theorem label_loop_ok {v : alloc.vec.Vec beamc_core.mach.MachOp} {la : alloc.vec.Vec U32} {i : Usize}
    {ok1 : Bool} {res : alloc.vec.Vec U32 × Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.check_func_struct_loop1 v la i ok1 = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.check_func_cert_loop1 v la i ok1 = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.check_func_struct_loop1 at h
  refine loop_replay _
    (fun p => BeamcCore.MachVerify.mach_verify.cert.check_func_cert_loop1 v p.1 p.2.1 p.2.2)
    ?_ ?_ (la, i, ok1) res h
  · rintro ⟨la, i, ok1⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.check_func_struct_loop1.body v la i ok1 =
      ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.check_func_cert_loop1 v la i ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.check_func_struct_loop1.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.check_func_cert_loop1.eq_def]
    rw [NONE_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c, h⟩ | ⟨c, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c]
    bstep h
    bstepP h
    bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨la, i, ok1⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.check_func_struct_loop1.body v la i ok1 =
      ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.check_func_cert_loop1 v la i ok1 = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.check_func_struct_loop1.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.check_func_cert_loop1.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c, h⟩ | ⟨c, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c]
    exfalso
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

/-! ## The predicates `check_func_struct` calls -/

section

variable {x : BeamcCore.MachVerify.mach_verify.cert.Fx} {b : Bool}

theorem first_frame_enter_ok {ops : Slice beamc_core.mach.MachOp} {q : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.first_frame_enter ops = ok q) :
    BeamcCore.MachVerify.mach_verify.cert.first_frame_enter ops = ok q := by
  unfold BeamcCore.CertCheck.mach_verify.cert.first_frame_enter at h
  unfold BeamcCore.MachVerify.mach_verify.cert.first_frame_enter
  rw [NONE_eq] at h
  exact first_frame_enter_loop_ok h

theorem frame_depth_ok_ok (h : BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok x = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok x = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.frame_depth_ok at h
  unfold BeamcCore.MachVerify.mach_verify.cert.frame_depth_ok
  rw [grow_label_eq] at h
  try dsimp only at h ⊢
  bstep h using first_frame_enter_ok
  bstep h
  exact frame_depth_ok_loop_ok h

theorem jump_distance_ok_ok {ops : Slice beamc_core.mach.MachOp} {la : Slice U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok ops la = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok ops la = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.jump_distance_ok at h
  unfold BeamcCore.MachVerify.mach_verify.cert.jump_distance_ok
  bstep h
  bstep h using jump_distance_ok_loop0_ok
  exact jump_distance_ok_loop1_ok h

theorem register_class_ok_ok (h : BeamcCore.CertCheck.mach_verify.cert.register_class_ok x = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.register_class_ok x = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.register_class_ok at h
  unfold BeamcCore.MachVerify.mach_verify.cert.register_class_ok
  exact register_class_ok_loop_ok h

theorem csr_mask_roots_ok_ok (h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok x = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok x = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_roots_ok at h
  unfold BeamcCore.MachVerify.mach_verify.cert.csr_mask_roots_ok
  rw [grow_label_eq] at h
  bstep h using csr_mask_roots_ok_loop0_ok
  rcases ite_eq_iff.mp h with ⟨c, h⟩ | ⟨c, h⟩
  · rw [if_pos c]
    try dsimp only at h ⊢
    bstep h using first_frame_enter_ok
    bstep h
    exact csr_mask_roots_ok_loop1_ok h
  · rw [if_neg c]; exact h

theorem roots_in_frame_ok (h : BeamcCore.CertCheck.mach_verify.cert.roots_in_frame x = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.roots_in_frame x = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.roots_in_frame at h
  unfold BeamcCore.MachVerify.mach_verify.cert.roots_in_frame
  exact roots_in_frame_loop0_ok h

theorem no_literal_lea_ok {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.no_literal_lea mf = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.no_literal_lea mf = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.no_literal_lea at h
  unfold BeamcCore.MachVerify.mach_verify.cert.no_literal_lea
  exact no_literal_lea_loop_ok h

theorem export_arities_ok_ok {prog : BeamcCore.Mach.lower_rt.LowProgram}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.export_arities_ok prog f = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.export_arities_ok prog f = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.export_arities_ok at h
  unfold BeamcCore.MachVerify.mach_verify.cert.export_arities_ok
  bstep h
  exact export_arities_ok_loop_ok h

theorem entry_params_term_ok {f : BeamcCore.Opt.ssa.SsaFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.entry_params_term f = ok b) :
    BeamcCore.MachVerify.mach_verify.cert.entry_params_term f = ok b := by
  unfold BeamcCore.CertCheck.mach_verify.cert.entry_params_term at h
  unfold BeamcCore.MachVerify.mach_verify.cert.entry_params_term
  bstep h
  exact entry_params_term_loop_ok h

theorem save_bytes_ok {a : BeamcCore.MachVerify.mach_verify.cert.ArchC}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {n : U64}
    (h : BeamcCore.CertCheck.mach_verify.cert.save_bytes a mf = ok n) :
    BeamcCore.MachVerify.mach_verify.cert.save_bytes a mf = ok n := by
  unfold BeamcCore.CertCheck.mach_verify.cert.save_bytes at h
  unfold BeamcCore.MachVerify.mach_verify.cert.save_bytes
  bstep h
  obtain ⟨w, e, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold BeamcCore.CertCheck.mach_verify.cert.nsaved at e
  refine (bind_eq_ok _ _ _).mpr ⟨w, ?_, ?_⟩
  · unfold BeamcCore.MachVerify.mach_verify.cert.nsaved
    exact nsaved_loop_ok e
  · exact h

end

end BeamcProofs.CertCheck.StructSlice
