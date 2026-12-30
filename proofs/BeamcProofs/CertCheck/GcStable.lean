import BeamcProofs.CertCheck.Collect
import BeamcProofs.CertCheck.Rebuild
import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.Opt.EscapeLoop

/-!
# `gc_stable` is sound

`gc_stable_sound`: when the checker's `gc_stable ar x epoch` accepts, node `x` is `Stable` in the
word arena at epoch `epoch`: every node it reaches is in the arena, neither a value node nor a
read leaf, a load only of an earlier epoch, no `Opaque`.
The work list closes under children (`kidsW`), so every reachable node is on it and was checked.
-/

namespace BeamcProofs.CertCheck.GcStable

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- A checked node of the work list `L`: in the arena, neither a value node nor a read leaf,
its children on `L`. -/
def Good (A : WArena) (ep : Nat) (ub : Nat → Bool) (L : List U32) (n : U32) : Prop :=
  ∃ w, A[n.val]? = some w ∧ (isValueNode w = false ∨ unbVal ub w = true) ∧ isReadLeaf w = false ∧
    epOK ep w = true ∧ isCsr w = false ∧ ∀ k ∈ kidsW w, k ∈ L

/-- The unboxed lanes the checker passes (`MState.unboxed`, by source value id; out of range:
not unboxed). -/
def ubOf (unboxed : Slice Bool) : Nat → Bool := fun u => (unboxed.val[u]?).getD false

theorem Good.mono {A : WArena} {ep : Nat} {ub : Nat → Bool} {L L' : List U32} {n : U32}
    (h : Good A ep ub L n) (s : ∀ k ∈ L, k ∈ L') : Good A ep ub L' n := by
  obtain ⟨w, hw, hv, hr, he, hc, hk⟩ := h
  exact ⟨w, hw, hv, hr, he, hc, fun k hk' => s k (hk k hk')⟩

/-- A list closed under `Good` that holds `x` makes `x` stable. -/
theorem stable_of_closed {A : WArena} {ep : Nat} {ub : Nat → Bool} {L : List U32} {x : U32}
    (hx : x ∈ L) (hg : ∀ n ∈ L, Good A ep ub L n) : Stable A ep ub x.val := by
  have reach : ∀ y, Reaches A x.val y → ∃ n ∈ L, n.val = y := by
    intro y hy
    induction hy with
    | refl => exact ⟨x, hx, rfl⟩
    | tail _ k ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨w', hw', -, c, hc, rfl⟩ := k
      obtain ⟨w, hw, -, -, -, -, hk⟩ := hg n hn
      rw [hw] at hw'
      cases hw'
      exact ⟨c, hk c hc, rfl⟩
  intro y hy
  obtain ⟨n, hn, rfl⟩ := reach y hy
  obtain ⟨w, hw, hv, hr, he, hc, -⟩ := hg n hn
  exact ⟨w, hw, hv, hr, he, hc⟩

/-! ## `gc_list` -/

theorem gc_list_loop_mem {work : alloc.vec.Vec U32} {n : U32} {seen : Bool} {i : Usize}
    (h : certcheck_mach.gc_list_loop work n seen i = ok true) (hs : seen = true → n ∈ work.val) :
    n ∈ work.val := by
  unfold certcheck_mach.gc_list_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Bool × Usize) => x.1 = true → n ∈ work.val)
    (fun r => r = true → n ∈ work.val) ?_ ?_ _ _ hs h rfl
  · rintro ⟨s, ii⟩ x' hs step
    unfold certcheck_mach.gc_list_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      intro hb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | rfl
      · exact hs hb
      · obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hi2
        exact List.getElem_mem hl
    · okc step
  · rintro ⟨s, ii⟩ r hs step
    unfold certcheck_mach.gc_list_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step
      exact hs

/-- `gc_list` appends at most `n`, and `n` is then on the list. -/
theorem gc_list_spec {work work' : alloc.vec.Vec U32} {n : U32}
    (h : certcheck_mach.gc_list work n = ok work') :
    (∃ t, work'.val = work.val ++ t) ∧ n ∈ work'.val := by
  unfold certcheck_mach.gc_list at h
  obtain ⟨seen, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hst
    okc h
    rw [hst] at hs
    exact ⟨⟨[], by simp⟩, gc_list_loop_mem hs (by simp)⟩
  · rw [push_ok _ _ _ h]
    exact ⟨⟨[n], rfl⟩, by simp⟩

/-! ## One node -/

theorem node_spec {ar : Arena} {n e : U32} {unb : Slice Bool} {work work2 : alloc.vec.Vec U32}
    {b : Bool}
    (h : certcheck_mach.gc_stable_node ar n e unb work = ok (b, work2)) :
    (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) e.val (ubOf unb) work2.val n) := by
  unfold certcheck_mach.gc_stable_node at h
  split at h
  · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n1 with
  | Add a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Sub a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | And a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Or a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Xor a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Mul a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | SetCC k a c => exact bin_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Shift k a c => exact un_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Load a e' =>
    dsimp only at h
    split at h
    · rename_i hlt
      exact un_case hn ⟨rfl, rfl, .inl rfl, rfl, by
        show decide (e'.val < e.val) = true
        simp only [decide_eq_true_eq]; exact hlt, rfl⟩ h
    · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  | Val u =>
    dsimp only at h
    obtain ⟨ui, hui, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hlt
      obtain ⟨bb, hbb, h⟩ := (bind_eq_ok _ _ _).mp h
      okc h
      refine ⟨⟨[], by simp⟩, fun hb => ?_⟩
      subst hb
      have huv : ui.val = u.val := by
        have := (Result.ok_injective (show lift (UScalar.cast .Usize u) = ok ui from hui)).symm
        subst this; exact BeamcProofs.Ssa.cast_usize u
      have hget : unb.val[u.val]? = some true := by
        obtain ⟨hi, hx⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hbb
        rw [← huv, List.getElem?_eq_getElem hi, ← hx]
      refine ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, .inr ?_, rfl, rfl, rfl, ?_⟩
      swap
      · intro k hk; simp [kidsW, ofExtracted] at hk
      show (ubOf unb) u.val = true
      unfold ubOf; rw [hget]; rfl
    · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  | I64C _ => exact leaf_case hn ⟨rfl, rfl, .inr rfl, rfl, rfl, rfl⟩ h
  | BoolC _ => exact leaf_case hn ⟨rfl, rfl, .inr rfl, rfl, rfl, rfl⟩ h
  | F64C _ => exact leaf_case hn ⟨rfl, rfl, .inr rfl, rfl, rfl, rfl⟩ h
  | Imm _ => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Fresh _ => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | SpEntry => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Ctx => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | Literal _ => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | XEntry _ => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | XRet => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | PrimDesc _ => exact leaf_case hn ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩ h
  | _ => okc h; exact ⟨⟨[], by simp⟩, by simp⟩
where
  leaf_case {ep : Nat} {ub : Nat → Bool} {ar : Arena} {n : U32} {work work2 : alloc.vec.Vec U32}
      {b : Bool} {nd : BeamcCore.Opt.ssa_sym.sym.Node} (hn : ar.nodes.val[n.val]? = some nd)
      (hk : kidsW (ofExtracted nd) = [] ∧ decodeLeaf nd = none ∧
        (isValueNode (ofExtracted nd) = false ∨ unbVal ub (ofExtracted nd) = true) ∧
        isReadLeaf (ofExtracted nd) = false ∧ epOK ep (ofExtracted nd) = true ∧
        isCsr (ofExtracted nd) = false)
      (h : ok (true, work) = ok (b, work2)) :
      (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) ep ub work2.val n) := by
    okc h
    refine ⟨⟨[], by simp⟩, fun _ => ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn hk.2.1, hk.2.2.1,
      hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2, ?_⟩⟩
    rw [hk.1]; simp
  un_case {ep : Nat} {ub : Nat → Bool} {ar : Arena} {n a : U32} {work work2 : alloc.vec.Vec U32}
      {b : Bool} {nd : BeamcCore.Opt.ssa_sym.sym.Node} (hn : ar.nodes.val[n.val]? = some nd)
      (hk : kidsW (ofExtracted nd) = [a] ∧ decodeLeaf nd = none ∧
        (isValueNode (ofExtracted nd) = false ∨ unbVal ub (ofExtracted nd) = true) ∧
        isReadLeaf (ofExtracted nd) = false ∧ epOK ep (ofExtracted nd) = true ∧
        isCsr (ofExtracted nd) = false)
      (h : (certcheck_mach.gc_list work a >>= fun work1 => ok (true, work1)) = ok (b, work2)) :
      (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) ep ub work2.val n) := by
    obtain ⟨w1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    obtain ⟨⟨t, e1⟩, m1⟩ := gc_list_spec h1
    refine ⟨⟨t, e1⟩, fun _ => ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn hk.2.1, hk.2.2.1,
      hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2, ?_⟩⟩
    rw [hk.1]
    intro k hk'
    simp only [List.mem_singleton] at hk'
    subst hk'
    exact m1
  bin_case {ep : Nat} {ub : Nat → Bool} {ar : Arena} {n a c : U32} {work work2 : alloc.vec.Vec U32}
      {b : Bool} {nd : BeamcCore.Opt.ssa_sym.sym.Node} (hn : ar.nodes.val[n.val]? = some nd)
      (hk : kidsW (ofExtracted nd) = [a, c] ∧ decodeLeaf nd = none ∧
        (isValueNode (ofExtracted nd) = false ∨ unbVal ub (ofExtracted nd) = true) ∧
        isReadLeaf (ofExtracted nd) = false ∧ epOK ep (ofExtracted nd) = true ∧
        isCsr (ofExtracted nd) = false)
      (h : (certcheck_mach.gc_list work a >>= fun work1 =>
              certcheck_mach.gc_list work1 c >>= fun work3 => ok (true, work3)) = ok (b, work2)) :
      (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) ep ub work2.val n) := by
    obtain ⟨w1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    obtain ⟨⟨t1, e1⟩, m1⟩ := gc_list_spec h1
    obtain ⟨⟨t2, e2⟩, m2⟩ := gc_list_spec h2
    refine ⟨⟨t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩,
      fun _ => ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn hk.2.1, hk.2.2.1, hk.2.2.2.1,
        hk.2.2.2.2.1, hk.2.2.2.2.2, ?_⟩⟩
    rw [hk.1]
    intro k hk'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · rw [e2]; exact List.mem_append_left _ m1
    · exact m2

/-! ## The loop -/

/-- The loop invariant: `x` is on the list; while no node failed, every node before the cursor
is `Good` on the current list. -/
def Inv (A : WArena) (ep : Nat) (ub : Nat → Bool) (x : U32) (s : alloc.vec.Vec U32 × Bool × Usize) : Prop :=
  x ∈ s.1.val ∧ (s.2.1 = true → ∀ j (hj : j < s.1.val.length), j < s.2.2.val →
    Good A ep ub s.1.val (s.1.val[j]))

theorem loop_sound {ar : Arena} {e x : U32} {unb : Slice Bool} {work : alloc.vec.Vec U32}
    {ok1 : Bool} {i : Usize}
    (h : certcheck_mach.gc_stable_loop ar e unb work ok1 i = ok true)
    (inv : Inv (wArena ar) e.val (ubOf unb) x (work, ok1, i)) :
    Stable (wArena ar) e.val (ubOf unb) x.val := by
  unfold certcheck_mach.gc_stable_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (Inv (wArena ar) e.val (ubOf unb) x)
    (fun r => r = true → Stable (wArena ar) e.val (ubOf unb) x.val) ?_ ?_ _ _ inv h rfl
  · rintro ⟨wk, o, ii⟩ x' ⟨hx, hg⟩ step
    unfold certcheck_mach.gc_stable_loop.body at step
    try dsimp only at step
    split at step
    · rename_i hlt0
      have hlt : ii.val < wk.val.length := by simpa [alloc.vec.Vec.len] using hlt0
      split at step
      · rename_i ho
        obtain ⟨⟨w1, o2⟩, hw, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        have hi3' := add1_ok _ _ hi3
        split at hw
        · okc hw
          exact ⟨hx, by simp⟩
        · obtain ⟨n, hn, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨⟨o3, w2⟩, hs, hw⟩ := (bind_eq_ok _ _ _).mp hw
          have ew := Result.ok_injective hw
          simp only [Prod.mk.injEq] at ew
          obtain ⟨rfl, rfl⟩ := ew
          obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hn
          obtain ⟨⟨t, et⟩, hgood⟩ := node_spec hs
          have sub : ∀ k ∈ wk.val, k ∈ w2.val := fun k hk => by
            rw [et]; exact List.mem_append_left _ hk
          refine ⟨sub x hx, fun ho3 j hj hji => ?_⟩
          rw [hi3'] at hji
          have hjw : j < wk.val.length := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hj' | rfl
            · exact Nat.lt_trans hj' hlt
            · exact hlt
          have ge : w2.val[j] = wk.val[j] := by
            simp only [et, List.getElem_append_left hjw]
          rw [ge]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hj' | rfl
          · exact (hg ho j hjw hj').mono sub
          · exact hgood ho3
      · okc step
    · okc step
  · rintro ⟨wk, o, ii⟩ r ⟨hx, hg⟩ step
    unfold certcheck_mach.gc_stable_loop.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨w1, o2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step
        intro hr; simp_all
    · rename_i hge
      okc step
      intro ho
      refine stable_of_closed hx (fun n hn => ?_)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hge' : ¬ ii.val < wk.val.length := by simpa [alloc.vec.Vec.len] using hge
      have hj2 : j < wk.val.length := hj
      exact hg ho j hj (show j < ii.val by omega)

/-- **`gc_stable` is sound.** -/
theorem gc_stable_sound {ar : Arena} {x e : U32} {unb : Slice Bool}
    (h : certcheck_mach.gc_stable ar x e unb = ok true) :
    Stable (wArena ar) e.val (ubOf unb) x.val := by
  unfold certcheck_mach.gc_stable at h
  obtain ⟨work, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv := push_ok _ _ _ hw
  refine loop_sound h ⟨by rw [hv]; simp, fun _ j _ hj => absurd hj (by simp)⟩

end BeamcProofs.CertCheck.GcStable
