import BeamcProofs.CertCheck.GcStable
import BeamcProofs.CertCheck.SpTerm

/-!
# `addr_tree` is sound (`SLOT-ADDR-NOVAL`, P3 12-20)

`addr_tree_sound`: when the checker's `addr_tree ar x` accepts, node `x` is a stack-address tree
in the word arena (`HomesSp.SpTerm`: every node it reaches is `SpEntry`, `Imm`, `Add` or `Sub`),
so it reaches no value node (`HomesSp.spTerm_noVal`). `gc_boundary` asks it of every root slot
address it carries (fail-closed): the root-slot half of `SLOT-ADDR-NOVAL`. Same work-list shape
as `gc_stable` (`GcStable`): the list closes under children, so every reachable node was checked.
-/

namespace BeamcProofs.CertCheck.AddrTree

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.GcStable (gc_list_spec)
open BeamcProofs.CertCheck.HomesSp (SpAddrNode SpTerm)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- A checked node of the work list `L`: in the arena, a stack-address node, its children on `L`. -/
def Good (A : WArena) (L : List U32) (n : U32) : Prop :=
  ∃ w, A[n.val]? = some w ∧ SpAddrNode w = true ∧ ∀ k ∈ kidsW w, k ∈ L

theorem Good.mono {A : WArena} {L L' : List U32} {n : U32} (h : Good A L n)
    (s : ∀ k ∈ L, k ∈ L') : Good A L' n := by
  obtain ⟨w, hw, hs, hk⟩ := h
  exact ⟨w, hw, hs, fun k hk' => s k (hk k hk')⟩

/-- A list closed under `Good` that holds `x` makes `x` a stack-address tree. -/
theorem spTerm_of_closed {A : WArena} {L : List U32} {x : U32}
    (hx : x ∈ L) (hg : ∀ n ∈ L, Good A L n) : SpTerm A x.val := by
  have reach : ∀ y, Reaches A x.val y → ∃ n ∈ L, n.val = y := by
    intro y hy
    induction hy with
    | refl => exact ⟨x, hx, rfl⟩
    | tail _ k ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨w', hw', -, c, hc, rfl⟩ := k
      obtain ⟨w, hw, -, hk⟩ := hg n hn
      rw [hw] at hw'
      cases hw'
      exact ⟨c, hk c hc, rfl⟩
  intro y hy
  obtain ⟨n, hn, rfl⟩ := reach y hy
  obtain ⟨w, hw, hs, -⟩ := hg n hn
  exact ⟨w, hw, hs⟩

/-! ## One node -/

theorem node_spec {ar : Arena} {n : U32} {work work2 : alloc.vec.Vec U32} {b : Bool}
    (h : certcheck_mach.addr_tree_node ar n work = ok (b, work2)) :
    (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) work2.val n) := by
  unfold certcheck_mach.addr_tree_node at h
  split at h
  · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n1 with
  | Add a c => exact bin_case hn ⟨rfl, rfl, rfl⟩ h
  | Sub a c => exact bin_case hn ⟨rfl, rfl, rfl⟩ h
  | Imm _ => exact leaf_case hn ⟨rfl, rfl, rfl⟩ h
  | SpEntry => exact leaf_case hn ⟨rfl, rfl, rfl⟩ h
  | _ => okc h; exact ⟨⟨[], by simp⟩, by simp⟩
where
  leaf_case {ar : Arena} {n : U32} {work work2 : alloc.vec.Vec U32}
      {b : Bool} {nd : BeamcCore.Opt.ssa_sym.sym.Node} (hn : ar.nodes.val[n.val]? = some nd)
      (hk : kidsW (ofExtracted nd) = [] ∧ decodeLeaf nd = none ∧ SpAddrNode (ofExtracted nd) = true)
      (h : ok (true, work) = ok (b, work2)) :
      (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) work2.val n) := by
    okc h
    refine ⟨⟨[], by simp⟩, fun _ => ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn hk.2.1, hk.2.2, ?_⟩⟩
    rw [hk.1]; simp
  bin_case {ar : Arena} {n a c : U32} {work work2 : alloc.vec.Vec U32}
      {b : Bool} {nd : BeamcCore.Opt.ssa_sym.sym.Node} (hn : ar.nodes.val[n.val]? = some nd)
      (hk : kidsW (ofExtracted nd) = [a, c] ∧ decodeLeaf nd = none ∧
        SpAddrNode (ofExtracted nd) = true)
      (h : (certcheck_mach.gc_list work a >>= fun work1 =>
              certcheck_mach.gc_list work1 c >>= fun work3 => ok (true, work3)) = ok (b, work2)) :
      (∃ t, work2.val = work.val ++ t) ∧ (b = true → Good (wArena ar) work2.val n) := by
    obtain ⟨w1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    obtain ⟨⟨t1, e1⟩, m1⟩ := gc_list_spec h1
    obtain ⟨⟨t2, e2⟩, m2⟩ := gc_list_spec h2
    refine ⟨⟨t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩,
      fun _ => ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn hk.2.1, hk.2.2, ?_⟩⟩
    rw [hk.1]
    intro k hk'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · rw [e2]; exact List.mem_append_left _ m1
    · exact m2

/-! ## The loop -/

/-- The loop invariant: `x` is on the list; while no node failed, every node before the cursor
is `Good` on the current list. -/
def Inv (A : WArena) (x : U32) (s : alloc.vec.Vec U32 × Bool × Usize) : Prop :=
  x ∈ s.1.val ∧ (s.2.1 = true → ∀ j (hj : j < s.1.val.length), j < s.2.2.val →
    Good A s.1.val (s.1.val[j]))

theorem loop_sound {ar : Arena} {x : U32} {work : alloc.vec.Vec U32} {ok1 : Bool} {i : Usize}
    (h : certcheck_mach.addr_tree_loop ar work ok1 i = ok true)
    (inv : Inv (wArena ar) x (work, ok1, i)) : SpTerm (wArena ar) x.val := by
  unfold certcheck_mach.addr_tree_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (Inv (wArena ar) x)
    (fun r => r = true → SpTerm (wArena ar) x.val) ?_ ?_ _ _ inv h rfl
  · rintro ⟨wk, o, ii⟩ x' ⟨hx, hg⟩ step
    unfold certcheck_mach.addr_tree_loop.body at step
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
    unfold certcheck_mach.addr_tree_loop.body at step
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
      refine spTerm_of_closed hx (fun n hn => ?_)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hge' : ¬ ii.val < wk.val.length := by simpa [alloc.vec.Vec.len] using hge
      have hj2 : j < wk.val.length := hj
      exact hg ho j hj (show j < ii.val by omega)

/-- **`addr_tree` is sound.** -/
theorem addr_tree_sound {ar : Arena} {x : U32}
    (h : certcheck_mach.addr_tree ar x = ok true) : SpTerm (wArena ar) x.val := by
  unfold certcheck_mach.addr_tree at h
  obtain ⟨work, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv := push_ok _ _ _ hw
  refine loop_sound h ⟨by rw [hv]; simp, fun _ j _ hj => absurd hj (by simp)⟩

end BeamcProofs.CertCheck.AddrTree
