import BeamcProofs.CertCheck.StructSlice

/-!
# The cut slice's literal admission is the strict route's (LITERAL-ADDR-73)

`check_function_cut` admits a literal's `LeaSym` by `literal_lea_ok`, as `check_func_cert` does
(reason 69). Both slices carry the text (`BeamcCore.CertCheck`: `loop body`; `BeamcCore.MachVerify`:
`partial_fixpoint`). `lit_kinds` accepting there accepts here (`lit_kinds_ok`, by `loop_replay`), and
`literal_lea_kinds` reads it off an accepted `literal_lea_ok`: every literal address is on x86-64 and
its literal's kinds are admitted. The key order of map literals (reason 89) only refuses more, so it
is not carried.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.LitSlice

open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.CertCheck.StructSlice (loop_replay)

section Rel

open Lean.Order Aeneas.Data.Coinductive

unseal Result in
/-- **A relation between a loop's start and its result**, kept by every step (`loop_replay` with a
relation for the recursion). -/
theorem loop_rel {α β : Type} (body : α → Result (ControlFlow α β)) (R : α → β → Prop)
    (step : ∀ x y z, body x = ok (.cont y) → R y z → R x z)
    (stop : ∀ x z, body x = ok (.done z) → R x z) :
    ∀ x z, loop body x = ok z → R x z := by
  refine loop.fixpoint_induct body (fun run => ∀ x z, run x = ok z → R x z) ?_ ?_
  · refine admissible_pi_apply (fun x (r : Result β) => ∀ z, r = ok z → R x z) ?_
    intro x c hc hgood z hret
    exact hgood _ (ITree.csup_ret_mem hc hret) z rfl
  · intro run ih x z hr
    obtain ⟨s, hs, hr⟩ := (bind_eq_ok _ _ _).mp hr
    cases s with
    | cont y => exact step x y z hs (ih y z hr)
    | done w =>
      cases Result.ok_injective hr
      exact stop x _ hs

end Rel

theorem lit_push_eq : @BeamcCore.CertCheck.mach_verify.cert.lit_push =
    @BeamcCore.MachVerify.mach_verify.cert.lit_push := by with_unfolding_all rfl

theorem lit_kind_refused_eq : @BeamcCore.CertCheck.mach_verify.cert.lit_kind_refused =
    @BeamcCore.MachVerify.mach_verify.cert.lit_kind_refused := by with_unfolding_all rfl

theorem all_below_loop_ok {ids : Slice U32} {len : Usize} {ok1 res : Bool} {j : Usize}
    (h : BeamcCore.CertCheck.mach_verify.cert.all_below_loop ids len ok1 j = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.all_below_loop ids len ok1 j = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.all_below_loop at h
  refine loop_replay _
    (fun p => BeamcCore.MachVerify.mach_verify.cert.all_below_loop ids len p.1 p.2)
    ?_ ?_ (ok1, j) res h
  · rintro ⟨ok1, j⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.all_below_loop.body ids len ok1 j =
      ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.all_below_loop ids len ok1 j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.all_below_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.all_below_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    iterate 4 bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨ok1, j⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.all_below_loop.body ids len ok1 j =
      ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.all_below_loop ids len ok1 j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.all_below_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.all_below_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    exfalso
    iterate 4 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    cases Result.ok_injective h

theorem lit_push_all_loop_ok {ids : Slice U32} {seen : Slice Bool} {work : alloc.vec.Vec U32}
    {j : Usize} {res : Slice Bool × alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.lit_push_all_loop ids seen work j = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.lit_push_all_loop ids seen work j = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_push_all_loop at h
  refine loop_replay _
    (fun p => BeamcCore.MachVerify.mach_verify.cert.lit_push_all_loop ids p.1 p.2.1 p.2.2)
    ?_ ?_ (seen, work, j) res h
  · rintro ⟨seen, work, j⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.lit_push_all_loop.body ids seen work j =
      ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.lit_push_all_loop ids seen work j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.lit_push_all_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.lit_push_all_loop.eq_def]
    rw [lit_push_eq] at h
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h
    rw [if_pos c0]
    bstep h
    bstepP h
    bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨seen, work, j⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.lit_push_all_loop.body ids seen work j =
      ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.lit_push_all_loop ids seen work j = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.lit_push_all_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.lit_push_all_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    exfalso
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

theorem lit_children_in_range_ok {node : BeamcCore.Opt.ssa.LitNode} {len : Usize} {res : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.lit_children_in_range node len = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.lit_children_in_range node len = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_children_in_range at h
  unfold BeamcCore.MachVerify.mach_verify.cert.lit_children_in_range
  cases node
  case Tuple ids => exact all_below_loop_ok h
  case NativeRecord => exact all_below_loop_ok h
  case Map keys values =>
    dsimp only at h ⊢
    bstep h using all_below_loop_ok
    split at h
    · rename_i c; rw [if_pos c]; exact all_below_loop_ok h
    · rename_i c; rw [if_neg c]; exact h
  all_goals exact h

theorem lit_push_children_ok {node : BeamcCore.Opt.ssa.LitNode} {seen : Slice Bool}
    {work : alloc.vec.Vec U32} {res : Slice Bool × alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.lit_push_children node seen work = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.lit_push_children node seen work = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_push_children at h
  unfold BeamcCore.MachVerify.mach_verify.cert.lit_push_children
  rw [lit_push_eq] at h
  cases node
  case Tuple ids => exact lit_push_all_loop_ok h
  case NativeRecord => exact lit_push_all_loop_ok h
  case Map keys values =>
    dsimp only at h ⊢
    bstepP h using lit_push_all_loop_ok
    exact lit_push_all_loop_ok h
  all_goals exact h

theorem lit_kinds_loop_ok {lits : Slice BeamcCore.Opt.ssa.LitNode} {seen : alloc.vec.Vec Bool}
    {work : alloc.vec.Vec U32} {why res : U16} {cur : Usize}
    (h : BeamcCore.CertCheck.mach_verify.cert.lit_kinds_loop lits seen work why cur = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.lit_kinds_loop lits seen work why cur = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_kinds_loop at h
  refine loop_replay _
    (fun p => BeamcCore.MachVerify.mach_verify.cert.lit_kinds_loop lits p.1 p.2.1 p.2.2.1 p.2.2.2)
    ?_ ?_ (seen, work, why, cur) res h
  · rintro ⟨seen, work, why, cur⟩ y z h hy
    replace h : BeamcCore.CertCheck.mach_verify.cert.lit_kinds_loop.body lits seen work why cur =
      ok (.cont y) := h
    show BeamcCore.MachVerify.mach_verify.cert.lit_kinds_loop lits seen work why cur = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.lit_kinds_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.lit_kinds_loop.eq_def]
    rw [lit_kind_refused_eq] at h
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
    -- the children's range
    obtain ⟨why2, e2, h⟩ := (bind_eq_ok _ _ _).mp h
    refine (bind_eq_ok _ _ _).mpr ⟨why2, ?_, ?_⟩
    · split at e2
      · rename_i c; rw [if_pos c]
        bstep e2 using lit_children_in_range_ok
        exact e2
      · rename_i c; rw [if_neg c]; exact e2
    -- the children pushed
    obtain ⟨⟨seen1, work1⟩, e3, h⟩ := (bind_eq_ok _ _ _).mp h
    refine (bind_eq_ok _ _ _).mpr ⟨(seen1, work1), ?_, ?_⟩
    · split at e3
      · rename_i c; rw [if_pos c]
        bstepP e3
        bstepP e3 using lit_push_children_ok
        exact e3
      · rename_i c; rw [if_neg c]; exact e3
    try dsimp only at h ⊢
    bstep h
    cases Result.ok_injective h
    exact hy
  · rintro ⟨seen, work, why, cur⟩ z h
    replace h : BeamcCore.CertCheck.mach_verify.cert.lit_kinds_loop.body lits seen work why cur =
      ok (.done z) := h
    show BeamcCore.MachVerify.mach_verify.cert.lit_kinds_loop lits seen work why cur = ok z
    unfold BeamcCore.CertCheck.mach_verify.cert.lit_kinds_loop.body at h
    rw [BeamcCore.MachVerify.mach_verify.cert.lit_kinds_loop.eq_def]
    try dsimp only at h ⊢
    rcases ite_eq_iff.mp h with ⟨c0, h⟩ | ⟨c0, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c0]
    rw [if_pos c0]
    rcases ite_eq_iff.mp h with ⟨c1, h⟩ | ⟨c1, h⟩
    swap
    · cases Result.ok_injective h; rw [if_neg c1]
    exfalso
    iterate 5 (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

/-- **`lit_kinds`, carried**: the cut slice's answer is the strict one's. -/
theorem lit_kinds_ok {lits : Slice BeamcCore.Opt.ssa.LitNode} {n : U32} {res : U16}
    (h : BeamcCore.CertCheck.mach_verify.cert.lit_kinds lits n = ok res) :
    BeamcCore.MachVerify.mach_verify.cert.lit_kinds lits n = ok res := by
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_kinds at h
  unfold BeamcCore.MachVerify.mach_verify.cert.lit_kinds
  try dsimp only at h ⊢
  bstep h
  split at h
  · rename_i c; rw [if_pos c]; exact h
  rename_i c; rw [if_neg c]
  iterate 2 bstep h
  bstepP h
  bstep h
  exact lit_kinds_loop_ok h

/-- `lit_admitted` accepting: `lit_kinds` admits the literal. -/
theorem lit_kinds_of_admitted {lits : Slice BeamcCore.Opt.ssa.LitNode} {atoms : Slice String}
    {n : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.lit_admitted lits atoms n = ok 0#u16) :
    BeamcCore.MachVerify.mach_verify.cert.lit_kinds lits n = ok 0#u16 := by
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_admitted at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · cases Result.ok_injective h
  unfold BeamcCore.CertCheck.mach_verify.cert.lit_admitted_kinds at h
  obtain ⟨why, hwhy, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hw : why = 0#u16
  · subst hw; exact lit_kinds_ok hwhy
  · exfalso
    split at h
    · exact hw (Result.ok_injective h)
    · rename_i hne; simp_all

/-- What `literal_lea_ok` gives of one op: a literal's address is on x86-64, its kinds admitted. -/
def LitOp (prog : BeamcCore.Mach.lower_rt.LowProgram) (x86 : Bool)
    (op : beamc_core.mach.MachOp) : Prop :=
  ∀ d l, op = .LeaSym d (.Literal l) → x86 = true ∧
    BeamcCore.MachVerify.mach_verify.cert.lit_kinds (alloc.vec.Vec.deref prog.literals) l = ok 0#u16

theorem literal_op_ok_true {prog : BeamcCore.Mach.lower_rt.LowProgram} {x86 : Bool}
    {op : beamc_core.mach.MachOp}
    (h : BeamcCore.CertCheck.mach_verify.cert.literal_op_ok prog x86 op = ok true) :
    LitOp prog x86 op := by
  rintro d l rfl
  unfold BeamcCore.CertCheck.mach_verify.cert.literal_op_ok at h
  dsimp only at h
  split at h
  · rename_i hx
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi0 : i = 0#u16 := by simpa using Result.ok_injective h
    subst hi0
    exact ⟨hx, lit_kinds_of_admitted hi⟩
  · cases Result.ok_injective h

/-- **`literal_lea_ok` accepting, in the cut slice** (`CUT_LITERAL_LEA`). -/
theorem literal_lea_kinds {prog : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok prog target mf = ok true) :
    ∃ x86, BeamcCore.CertCheck.mach_verify.cert.is_x86_64 target = ok x86 ∧
      ∀ (k : Nat) op, mf.ops.val[k]? = some op → LitOp prog x86 op := by
  unfold BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok at h
  obtain ⟨x86, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨x86, hx, ?_⟩
  unfold BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok_loop at h
  have key := loop_rel _
    (fun (p : Bool × Usize) (z : Bool) => z = true → p.1 = true ∧
      ∀ (j : Nat) op, p.2.val ≤ j → mf.ops.val[j]? = some op → LitOp prog x86 op)
    ?_ ?_ (true, 0#usize) true h rfl
  · exact fun k op hk => key.2 k op (by simp) hk
  · rintro ⟨ok1, k⟩ y z hb ih hz
    replace hb : BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok_loop.body prog mf x86 ok1 k =
      ok (.cont y) := hb
    unfold BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok_loop.body at hb
    dsimp only at hb ⊢
    split at hb
    swap
    · cases Result.ok_injective hb
    rename_i hok
    split at hb
    swap
    · cases Result.ok_injective hb
    obtain ⟨mo, hmo, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨hkl, hmo'⟩ := vidx_ok _ _ _ hmo
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hk1v := add1_ok _ _ hk1
    have e := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq] at e
    subst e
    obtain ⟨h2, rest⟩ := ih hz
    dsimp only at h2 rest
    subst h2
    refine ⟨hok, fun j op hj hop => ?_⟩
    rcases Nat.lt_or_ge k.val j with lt | ge
    · exact rest j op (by omega) hop
    · have ej : j = k.val := by omega
      subst ej
      rw [List.getElem?_eq_getElem hkl, ← hmo'] at hop
      cases hop
      exact literal_op_ok_true hok2
  · rintro ⟨ok1, k⟩ z hb hz
    replace hb : BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok_loop.body prog mf x86 ok1 k =
      ok (.done z) := hb
    unfold BeamcCore.CertCheck.mach_verify.cert.literal_lea_ok_loop.body at hb
    dsimp only at hb ⊢
    split at hb
    · rename_i hok
      split at hb
      · exfalso
        iterate 3 (obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb)
        cases Result.ok_injective hb
      · rename_i hk
        have hk' : ¬ k.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
        refine ⟨hok, fun j op hj hop => ?_⟩
        have := (List.getElem?_eq_some_iff.mp hop).1
        omega
    · rename_i hok
      cases Result.ok_injective hb
      exact absurd hz hok

end BeamcProofs.CertCheck.LitSlice
