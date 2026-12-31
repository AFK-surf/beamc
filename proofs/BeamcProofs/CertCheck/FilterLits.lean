import BeamcProofs.CertCheck.GcMachProd
import BeamcProofs.CertCheck.GcStable

/-!
# `filter_lits` keeps only literals a collection cannot falsify (`LitsKept`)

`filter_lits_sound`: every literal `filter_lits ar lits epoch` keeps is `Stable` at `epoch`
(`gc_stable`) or a relocation-invariant tag test (`ImmLit`, `relocation_invariant_tag_test`).

The tag test is `SetCC(c, m, k)` asserting equality (`Eq` true or `Ne` false), `k = Imm c'`,
`m = And(mask, w)` (either order), `mask = Imm mask'`, both constants with the low two bits set,
and `w` a value-word tree: a value node or an `And` of such trees (`value_and_tree`). Wherever the
literal holds, `w`'s word and the constant agree under the mask, so `w`'s low two bits are `11`,
and so are those of every value node of the tree (an `And` has `11` only if both operands do).
-/

namespace BeamcProofs.CertCheck.FilterLits
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.GcMachProd (ImmLit LitsKept)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-! ## Bits -/

theorem and3_left {x y : BitVec 64} (h : x &&& y &&& 3#64 = 3#64) : x &&& 3#64 = 3#64 :=
  calc x &&& 3#64 = x &&& (x &&& y &&& 3#64) := by rw [h]
    _ = x &&& y &&& 3#64 := by rw [← BitVec.and_assoc, ← BitVec.and_assoc, BitVec.and_self]
    _ = 3#64 := h

theorem and3_right {x y : BitVec 64} (h : x &&& y &&& 3#64 = 3#64) : y &&& 3#64 = 3#64 :=
  and3_left (x := y) (y := x) (by rw [BitVec.and_comm y x]; exact h)

/-- Under a mask with both low bits set, a word equal to a constant with both low bits set has
both low bits set. -/
theorem masked3 {mk w c : BitVec 64} (hm : mk &&& 3#64 = 3#64) (hc : c &&& 3#64 = 3#64)
    (h : mk &&& w = c) : w &&& 3#64 = 3#64 :=
  calc w &&& 3#64 = w &&& (mk &&& 3#64) := by rw [hm]
    _ = mk &&& w &&& 3#64 := by rw [← BitVec.and_assoc, BitVec.and_comm w mk]
    _ = c &&& 3#64 := by rw [h]
    _ = 3#64 := hc

theorem imm3 {c : U64} (h : c &&& 3#u64 = 3#u64) : BitVec.ofNat 64 c.val &&& 3#64 = 3#64 := by
  have hv : c.val &&& 3 = 3 := by
    have := congrArg UScalar.val h
    simpa [UScalar.val_and] using this
  have hlt : c.val < 2 ^ 64 := by scalar_tac
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, Nat.mod_eq_of_lt hlt, hv]

/-! ## Reaching -/

/-- A value node has no children to reach, reads nothing and loads nothing. -/
theorem value_ok {w : WNode} (h : isValueNode w = true) (ep : Nat) :
    isReadLeaf w = false ∧ epOK ep w = true ∧ isCsr w = false := by
  cases w <;> simp_all [isValueNode, isReadLeaf, epOK, isCsr]

/-- One step of reaching from a non-value node goes to one of its children. -/
theorem reach_head {A : WArena} {x y : Nat} {wx : WNode} (hx : A[x]? = some wx)
    (h : Reaches A x y) : y = x ∨ ∃ k ∈ kidsW wx, Reaches A k.val y := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, ⟨w', hw', -, k, hk, rfl⟩, hr⟩
  · exact .inl rfl
  · rw [hx] at hw'
    cases hw'
    exact .inr ⟨k, hk, hr⟩

/-- A node with no children reaches only itself. -/
theorem reach_leaf {A : WArena} {x y : Nat} {wx : WNode} (hx : A[x]? = some wx)
    (hk : kidsW wx = []) (h : Reaches A x y) : y = x := by
  rcases reach_head hx h with rfl | ⟨k, hk', -⟩
  · rfl
  · rw [hk] at hk'; cases hk'

/-! ## `value_and_tree` -/

/-- A checked node of the value-word work list `L`: a value node, or an `And` with both operands
on `L`. -/
def GoodV (A : WArena) (L : List U32) (n : U32) : Prop :=
  ∃ w, A[n.val]? = some w ∧ (isValueNode w = true ∨ ∃ a c, w = .And a c ∧ a ∈ L ∧ c ∈ L)

theorem GoodV.mono {A : WArena} {L L' : List U32} {n : U32} (h : GoodV A L n)
    (s : ∀ k ∈ L, k ∈ L') : GoodV A L' n := by
  obtain ⟨w, hw, hv | ⟨a, c, rfl, ha, hc⟩⟩ := h
  · exact ⟨w, hw, .inl hv⟩
  · exact ⟨_, hw, .inr ⟨a, c, rfl, s a ha, s c hc⟩⟩

/-- A value-word tree: every node it reaches is a value node or an `And`. -/
def VTree (A : WArena) (x : Nat) : Prop :=
  ∀ y, Reaches A x y → ∃ w, A[y]? = some w ∧ (isValueNode w = true ∨ ∃ a c, w = .And a c)

theorem vtree_of_closed {A : WArena} {L : List U32} {x : U32} (hx : x ∈ L)
    (hg : ∀ n ∈ L, GoodV A L n) : VTree A x.val := by
  have reach : ∀ y, Reaches A x.val y → ∃ n ∈ L, n.val = y := by
    intro y hy
    induction hy with
    | refl => exact ⟨x, hx, rfl⟩
    | tail _ k ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨w', hw', nv, c, hc, rfl⟩ := k
      obtain ⟨w, hw, hv | ⟨a, b, rfl, ha, hb⟩⟩ := hg n hn
      · rw [hw] at hw'; cases hw'; rw [nv] at hv; cases hv
      · rw [hw] at hw'
        cases hw'
        simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨_, ha, rfl⟩
        · exact ⟨_, hb, rfl⟩
  intro y hy
  obtain ⟨n, hn, rfl⟩ := reach y hy
  obtain ⟨w, hw, hv | ⟨a, c, rfl, -, -⟩⟩ := hg n hn
  · exact ⟨w, hw, .inl hv⟩
  · exact ⟨_, hw, .inr ⟨a, c, rfl⟩⟩

theorem vnode_spec {ar : Arena} {n : U32} {work work2 : alloc.vec.Vec U32} {b : Bool}
    (h : certcheck_mach.path_check.value_and_node ar n work = ok (b, work2)) :
    (∃ t, work2.val = work.val ++ t) ∧ (b = true → GoodV (wArena ar) work2.val n) := by
  unfold certcheck_mach.path_check.value_and_node at h
  split at h
  · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · okc h; exact ⟨⟨[], by simp⟩, by simp⟩
  obtain ⟨bv, hbv, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hb
    subst hb
    okc h
    obtain ⟨w, hw, hv⟩ := BeamcProofs.CertCheck.ApplyGc.isValue_of hbv
    exact ⟨⟨[], by simp⟩, fun _ => ⟨w, hw, .inl hv⟩⟩
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n1 with
  | And a c =>
    dsimp only at h
    obtain ⟨w1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    have e1 := push_ok _ _ _ h1
    have e2 := push_ok _ _ _ h2
    refine ⟨⟨[a, c], by rw [e2, e1]; simp⟩, fun _ =>
      ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, .inr ⟨a, c, rfl, ?_, ?_⟩⟩⟩
    · rw [e2, e1]; simp
    · rw [e2]; simp
  | _ => okc h; exact ⟨⟨[], by simp⟩, by simp⟩

/-- The loop invariant: `x` is on the list; while no node failed, every node before the cursor
is `GoodV` on the current list. -/
def InvV (A : WArena) (x : U32) (s : alloc.vec.Vec U32 × Bool × Usize) : Prop :=
  x ∈ s.1.val ∧ (s.2.1 = true → ∀ j (hj : j < s.1.val.length), j < s.2.2.val →
    GoodV A s.1.val (s.1.val[j]))

theorem vloop_sound {ar : Arena} {x : U32} {work : alloc.vec.Vec U32} {ok1 : Bool} {i : Usize}
    (h : certcheck_mach.path_check.value_and_tree_loop ar work ok1 i = ok true)
    (inv : InvV (wArena ar) x (work, ok1, i)) : VTree (wArena ar) x.val := by
  unfold certcheck_mach.path_check.value_and_tree_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (InvV (wArena ar) x)
    (fun r => r = true → VTree (wArena ar) x.val) ?_ ?_ _ _ inv h rfl
  · rintro ⟨wk, o, ii⟩ x' ⟨hx, hg⟩ step
    unfold certcheck_mach.path_check.value_and_tree_loop.body at step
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
          obtain ⟨⟨t, et⟩, hgood⟩ := vnode_spec hs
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
    unfold certcheck_mach.path_check.value_and_tree_loop.body at step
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
      refine vtree_of_closed hx (fun n hn => ?_)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hge' : ¬ ii.val < wk.val.length := by simpa [alloc.vec.Vec.len] using hge
      have hj2 : j < wk.val.length := hj
      exact hg ho j hj (show j < ii.val by omega)

theorem vtree_sound {ar : Arena} {w : U32}
    (h : certcheck_mach.path_check.value_and_tree ar w = ok true) : VTree (wArena ar) w.val := by
  unfold certcheck_mach.path_check.value_and_tree at h
  obtain ⟨work, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv := push_ok _ _ _ hw
  exact vloop_sound h ⟨by rw [hv]; simp, fun _ j _ hj => absurd hj (by simp)⟩

/-- A value-word tree whose word has both low bits set: so does every node it reaches. -/
theorem vtree_tag {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) {x : Nat}
    (ht : VTree A x) (h3 : ρ x &&& 3#64 = 3#64) : ∀ y, Reaches A x y → ρ y &&& 3#64 = 3#64 := by
  intro y hy
  induction hy with
  | refl => exact h3
  | tail hr k ih =>
    rename_i b c
    obtain ⟨w', hw', nv, kk, hk, rfl⟩ := k
    obtain ⟨w, hw, hv | ⟨a, d, rfl⟩⟩ := ht b hr
    · rw [hw] at hw'; cases hw'; rw [nv] at hv; cases hv
    · rw [hw] at hw'
      cases hw'
      have e := pv.band b a d hw
      rw [e] at ih
      simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact and3_left ih
      · exact and3_right ih

/-- What every node of a value-word tree is: in the arena, no read leaf, no load or `Opaque`, no
entry word. -/
theorem vtree_nodes {A : WArena} {x : Nat} (ht : VTree A x) (ep : Nat) :
    ∀ y, Reaches A x y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧ epOK ep w = true ∧
      isCsr w = false := by
  intro y hy
  obtain ⟨w, hw, hv | ⟨a, c, rfl⟩⟩ := ht y hy
  · exact ⟨w, hw, value_ok hv ep⟩
  · exact ⟨_, hw, rfl, rfl, rfl⟩

/-! ## The tag test's shape -/

/-- `masked_operand_ok ar mask w c`: `mask` is `Imm` with both low bits set, so is `c`, and `w`
is a value-word tree. -/
def MOK (A : WArena) (mask w : U32) (c : U64) : Prop :=
  (∃ mk, A[mask.val]? = some (.Imm mk) ∧ mk &&& 3#u64 = 3#u64) ∧ c &&& 3#u64 = 3#u64 ∧
    VTree A w.val

theorem mok_spec {ar : Arena} {mask w : U32} {c : U64}
    (h : certcheck_mach.path_check.masked_operand_ok ar mask w c = ok true) :
    MOK (wArena ar) mask w c := by
  unfold certcheck_mach.path_check.masked_operand_ok at h
  split at h
  · okc h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · okc h
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n1 with
  | Imm mk =>
    dsimp only at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e2
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i e3
        have hi2' : i2 = mk &&& 3#u64 := (Result.ok_injective (show ok (mk &&& 3#u64) = ok i2 from hi2)).symm
        have hi3' : i3 = c &&& 3#u64 := (Result.ok_injective (show ok (c &&& 3#u64) = ok i3 from hi3)).symm
        exact ⟨⟨mk, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, hi2' ▸ e2⟩, hi3' ▸ e3,
          vtree_sound h⟩
      · okc h
    · okc h
  | _ => okc h

/-- `masked_vs_imm ar m k`: `k` is `Imm c` and `m` is `And` of a mask and a value-word tree. -/
def MVI (A : WArena) (m k : U32) : Prop :=
  ∃ c, A[k.val]? = some (.Imm c) ∧ ∃ x y, A[m.val]? = some (.And x y) ∧
    (MOK A x y c ∨ MOK A y x c)

theorem mvi_spec {ar : Arena} {m k : U32}
    (h : certcheck_mach.path_check.masked_vs_imm ar m k = ok true) : MVI (wArena ar) m k := by
  unfold certcheck_mach.path_check.masked_vs_imm at h
  split at h
  · okc h
  split at h
  · okc h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · okc h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · okc h
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hk := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n1 with
  | Imm c =>
    try dsimp only at h
    obtain ⟨n2, hg2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hm := BeamcProofs.CertCheck.ArenaFacts.get_ok hg2
    cases n2 with
    | And x y =>
      try dsimp only at h
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      refine ⟨c, BeamcProofs.CertCheck.Rebuild.w_plain hk rfl, x, y,
        BeamcProofs.CertCheck.Rebuild.w_plain hm rfl, ?_⟩
      split at h
      · rename_i e; subst e; exact .inl (mok_spec hb)
      · exact .inr (mok_spec h)
    | _ => okc h
  | _ => okc h

theorem asserts_spec {c : U8} {pol : Bool}
    (h : certcheck_mach.path_check.asserts_equal c pol = ok true) :
    (c.val = 0 ∧ pol = true) ∨ (c.val = 1 ∧ pol = false) := by
  have e0 : ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok 0#u8 := rfl
  have e1 : ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne = ok 1#u8 := rfl
  unfold certcheck_mach.path_check.asserts_equal at h
  simp only [e0, e1, bind_ok] at h
  rcases (show c = 0#u8 ∨ c = 1#u8 ∨ (c ≠ 0#u8 ∧ c ≠ 1#u8) by
    by_cases a : c = 0#u8 <;> by_cases b : c = 1#u8 <;> simp_all) with rfl | rfl | ⟨h0, h1⟩
  · left; refine ⟨by simp, ?_⟩; cases pol <;> simp_all (config := {decide := true})
  · right; refine ⟨by simp, ?_⟩; cases pol <;> simp_all (config := {decide := true})
  · simp [h0, h1] at h

/-- The shape `relocation_invariant_tag_test` accepts: `n` is `SetCC(c, a, b)` asserting
equality, with `masked_vs_imm` of its operands in either order. -/
def RIT (A : WArena) (n : Nat) (pol : Bool) : Prop :=
  ∃ c a b, A[n]? = some (.SetCC c a b) ∧
    ((c.val = 0 ∧ pol = true) ∨ (c.val = 1 ∧ pol = false)) ∧ (MVI A a b ∨ MVI A b a)

theorem rit_spec {ar : Arena} {n : U32} {pol : Bool}
    (h : certcheck_mach.path_check.relocation_invariant_tag_test ar n pol = ok true) :
    RIT (wArena ar) n.val pol := by
  unfold certcheck_mach.path_check.relocation_invariant_tag_test at h
  split at h
  · okc h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · okc h
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaFacts.get_ok hg
  cases n1 with
  | SetCC c a b =>
    dsimp only at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e1
      subst e1
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      refine ⟨c, a, b, BeamcProofs.CertCheck.Rebuild.w_plain hn rfl, asserts_spec hb1, ?_⟩
      split at h
      · rename_i e2; subst e2; exact .inl (mvi_spec hb2)
      · exact .inr (mvi_spec h)
    · okc h
  | _ => okc h

/-! ## The tag test is relocation-invariant -/

theorem eq_of_test {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) {n : Nat}
    {c : U8} {a b : U32} {pol : Bool} (hn : A[n]? = some (.SetCC c a b))
    (hc : (c.val = 0 ∧ pol = true) ∨ (c.val = 1 ∧ pol = false))
    (hρ : ρ n = BeamcProofs.Sim.boolWord pol) : ρ (u a) = ρ (u b) := by
  rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have := pv.setCC n c a b .Eq _ hn (by rw [hc]; rfl) rfl
    rw [hρ] at this
    by_contra hne
    simp [BeamcProofs.Sim.boolWord, hne] at this
  · have := pv.setCC n c a b .Ne _ hn (by rw [hc]; rfl) rfl
    rw [hρ] at this
    by_contra hne
    simp [BeamcProofs.Sim.boolWord, hne] at this

/-- One side of the test: `m` equal (as a word) to `k`, and `masked_vs_imm m k`. The nodes `m`
reaches are in the arena, read nothing, load nothing; its value nodes have both low bits set. -/
theorem mvi_side {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal A E ρ)
    {m k : U32} (hmv : MVI A m k) (heq : ρ (u m) = ρ (u k)) (ep : Nat) :
    (∀ y, Reaches A m.val y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧
        epOK ep w = true ∧ (isValueNode w = true → ρ y &&& 3#64 = 3#64)) ∧
      (∀ y, Reaches A k.val y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧
        epOK ep w = true ∧ isValueNode w = false) := by
  obtain ⟨c, hk, x, y, hm, hok⟩ := hmv
  have hρk : ρ (u k) = BitVec.ofNat 64 c.val := pv.imm _ c hk
  have hρm : ρ (u m) = ρ (u x) &&& ρ (u y) := pv.band _ x y hm
  -- the mask side and the tree side, either order
  have side : ∀ {mask w : U32}, MOK A mask w c → ρ (u m) = ρ (u mask) &&& ρ (u w) →
      (∀ z, Reaches A mask.val z → z = mask.val) ∧ (∃ mk, A[mask.val]? = some (.Imm mk)) ∧
        VTree A w.val ∧ ρ (u w) &&& 3#64 = 3#64 := by
    intro mask w ⟨⟨mk, hmk, hmk3⟩, hc3, hvt⟩ hsplit
    refine ⟨fun z hz => reach_leaf hmk rfl hz, ⟨mk, hmk⟩, hvt, ?_⟩
    have hρmk : ρ (u mask) = BitVec.ofNat 64 mk.val := pv.imm _ mk hmk
    have e : BitVec.ofNat 64 mk.val &&& ρ (u w) = BitVec.ofNat 64 c.val := by
      rw [← hρmk, ← hsplit, heq, hρk]
    exact masked3 (imm3 hmk3) (imm3 hc3) e
  have both : (∀ z, Reaches A x.val z → ∃ w, A[z]? = some w ∧
      isReadLeaf w = false ∧ epOK ep w = true ∧ (isValueNode w = true → ρ z &&& 3#64 = 3#64)) ∧
      (∀ z, Reaches A y.val z → ∃ w, A[z]? = some w ∧
      isReadLeaf w = false ∧ epOK ep w = true ∧ (isValueNode w = true → ρ z &&& 3#64 = 3#64)) := by
    have tree : ∀ {w : U32}, VTree A w.val → ρ (u w) &&& 3#64 = 3#64 →
        ∀ z, Reaches A w.val z → ∃ wn, A[z]? = some wn ∧
          isReadLeaf wn = false ∧ epOK ep wn = true ∧ (isValueNode wn = true → ρ z &&& 3#64 = 3#64) := by
      intro w hvt h3 z hz
      obtain ⟨wn, hwn, hr, he, -⟩ := vtree_nodes hvt ep z hz
      exact ⟨wn, hwn, hr, he, fun _ => vtree_tag pv hvt h3 z hz⟩
    have maskN : ∀ {mask : U32}, (∀ z, Reaches A mask.val z → z = mask.val) →
        (∃ mk, A[mask.val]? = some (.Imm mk)) →
        ∀ z, Reaches A mask.val z → ∃ wn, A[z]? = some wn ∧
          isReadLeaf wn = false ∧ epOK ep wn = true ∧ (isValueNode wn = true → ρ z &&& 3#64 = 3#64) := by
      intro mask hl ⟨mk, hmk⟩ z hz
      rw [hl z hz]
      exact ⟨_, hmk, rfl, rfl, fun h => by cases h⟩
    rcases hok with hxy | hyx
    · obtain ⟨hl, hi, hvt, h3⟩ := side hxy hρm
      exact ⟨maskN hl hi, tree hvt h3⟩
    · obtain ⟨hl, hi, hvt, h3⟩ := side hyx (by rw [hρm, BitVec.and_comm])
      exact ⟨tree hvt h3, maskN hl hi⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases reach_head hm hz with rfl | ⟨kk, hkk, hr⟩
    · exact ⟨_, hm, rfl, rfl, fun h => by cases h⟩
    · simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hkk
      rcases hkk with rfl | rfl
      · exact both.1 z hr
      · exact both.2 z hr
  · rw [reach_leaf hk rfl hz]
    exact ⟨_, hk, rfl, rfl, rfl⟩

/-- **The tag test is relocation-invariant** (`relocation_invariant_tag_test` ⇒ `ImmLit`). -/
theorem RIT.sound {A : WArena} {n : Nat} {pol : Bool} (ep : Nat) (h : RIT A n pol) :
    ImmLit A ep n pol := by
  obtain ⟨c, a, b, hn, hc, hmv⟩ := h
  -- the structural half does not need a valuation: use the zero one's shape facts
  have shape : ∀ E ρ, PathVal A E ρ → ρ n = BeamcProofs.Sim.boolWord pol →
      ∀ y, Reaches A n y → ∃ w, A[y]? = some w ∧ isReadLeaf w = false ∧
        epOK ep w = true ∧ (isValueNode w = true → ρ y &&& 3#64 = 3#64) := by
    intro E ρ pv hρ y hy
    have heq := eq_of_test pv hn hc hρ
    rcases reach_head hn hy with rfl | ⟨kk, hkk, hr⟩
    · exact ⟨_, hn, rfl, rfl, fun h => by cases h⟩
    · simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hkk
      rcases hmv with hab | hba
      · have s := mvi_side pv hab heq ep
        rcases hkk with rfl | rfl
        · exact s.1 y hr
        · obtain ⟨w, hw, hr', he, hv⟩ := s.2 y hr
          exact ⟨w, hw, hr', he, fun h => by rw [hv] at h; cases h⟩
      · have s := mvi_side pv hba heq.symm ep
        rcases hkk with rfl | rfl
        · obtain ⟨w, hw, hr', he, hv⟩ := s.2 y hr
          exact ⟨w, hw, hr', he, fun h => by rw [hv] at h; cases h⟩
        · exact s.1 y hr
  refine ⟨fun y hy => ?_, fun E ρ pv hρ y hy hv => ?_⟩
  · -- every reached node: the test's operands are known nodes regardless of the valuation
    rcases reach_head hn hy with rfl | ⟨kk, hkk, hr⟩
    · exact ⟨_, hn, rfl, rfl, rfl⟩
    · simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hkk
      have nodes : ∀ {m k : U32}, MVI A m k →
          (∀ z, Reaches A m.val z → ∃ w, A[z]? = some w ∧
            isReadLeaf w = false ∧ epOK ep w = true ∧ isCsr w = false) ∧
          (∀ z, Reaches A k.val z → ∃ w, A[z]? = some w ∧
            isReadLeaf w = false ∧ epOK ep w = true ∧ isCsr w = false) := by
        intro m k ⟨c', hk, x, y', hm, hok⟩
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rcases reach_head hm hz with rfl | ⟨k2, hk2, hr2⟩
          · exact ⟨_, hm, rfl, rfl, rfl⟩
          · simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk2
            have one : ∀ {mask w : U32}, MOK A mask w c' →
                (∀ z, Reaches A mask.val z → ∃ wn, A[z]? = some wn ∧
                  isReadLeaf wn = false ∧ epOK ep wn = true ∧ isCsr wn = false) ∧
                (∀ z, Reaches A w.val z → ∃ wn, A[z]? = some wn ∧
                  isReadLeaf wn = false ∧ epOK ep wn = true ∧ isCsr wn = false) := by
              rintro mask w ⟨⟨mk, hmk, -⟩, -, hvt⟩
              refine ⟨fun z hz => ?_, vtree_nodes hvt ep⟩
              rw [reach_leaf hmk rfl hz]
              exact ⟨_, hmk, rfl, rfl, rfl⟩
            rcases hok with hxy | hyx
            · rcases hk2 with rfl | rfl
              · exact (one hxy).1 z hr2
              · exact (one hxy).2 z hr2
            · rcases hk2 with rfl | rfl
              · exact (one hyx).2 z hr2
              · exact (one hyx).1 z hr2
        · rw [reach_leaf hk rfl hz]; exact ⟨_, hk, rfl, rfl, rfl⟩
      rcases hmv with hab | hba
      · rcases hkk with rfl | rfl
        · exact (nodes hab).1 y hr
        · exact (nodes hab).2 y hr
      · rcases hkk with rfl | rfl
        · exact (nodes hba).2 y hr
        · exact (nodes hba).1 y hr
  · obtain ⟨w, hw, -, -, hval⟩ := shape E ρ pv hρ y hy
    rw [hw] at hv
    exact hval (by simpa using hv)

theorem rit_sound {ar : Arena} {n : U32} {pol : Bool} (ep : Nat)
    (h : certcheck_mach.path_check.relocation_invariant_tag_test ar n pol = ok true) :
    ImmLit (wArena ar) ep n.val pol :=
  (rit_spec h).sound ep

/-! ## `filter_lits` -/

/-- What `filter_lits` keeps, structurally: each literal GC-stable at the epoch, or of the tag
test's shape. -/
def LitsKeptS (A : WArena) (ep : Nat) (ub : Nat → Bool) (l : certcheck_word.Lits) : Prop :=
  ∀ p ∈ l.v.val, Stable A ep ub p.1.val ∨ RIT A p.1.val p.2

theorem LitsKeptS.sound {A : WArena} {ep : Nat} {l : certcheck_word.Lits} (h : LitsKeptS A ep ub l) :
    LitsKept A ep ub l := fun p hp => (h p hp).imp id (fun r => r.sound ep)

theorem filter_loop_sound {ar : Arena} {lits : certcheck_word.Lits} {ep : U32} {unb : Slice Bool}
    {kept r : alloc.vec.Vec (U32 × Bool)} {i : Usize}
    (h : certcheck_mach.path_check.filter_lits_loop ar lits ep unb kept i = ok r)
    (inv : ∀ p ∈ kept.val, Stable (wArena ar) ep.val (BeamcProofs.CertCheck.GcStable.ubOf unb) p.1.val ∨
      RIT (wArena ar) p.1.val p.2) :
    ∀ p ∈ r.val, Stable (wArena ar) ep.val (BeamcProofs.CertCheck.GcStable.ubOf unb) p.1.val ∨
      RIT (wArena ar) p.1.val p.2 := by
  unfold certcheck_mach.path_check.filter_lits_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : alloc.vec.Vec (U32 × Bool) × Usize) => ∀ p ∈ s.1.val,
      Stable (wArena ar) ep.val (BeamcProofs.CertCheck.GcStable.ubOf unb) p.1.val ∨
        RIT (wArena ar) p.1.val p.2)
    (fun r => ∀ p ∈ r.val, Stable (wArena ar) ep.val (BeamcProofs.CertCheck.GcStable.ubOf unb) p.1.val ∨
      RIT (wArena ar) p.1.val p.2)
    ?_ ?_ _ _ inv h
  · rintro ⟨kp, ii⟩ x' hk step
    unfold certcheck_mach.path_check.filter_lits_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨n, b⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      dsimp only
      split at hk1
      · rename_i e1
        subst e1
        rw [push_ok _ _ _ hk1]
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hk p hp
        · exact .inl (BeamcProofs.CertCheck.GcStable.gc_stable_sound hb1)
      · obtain ⟨b2, hb2, hk1⟩ := (bind_eq_ok _ _ _).mp hk1
        split at hk1
        · rename_i e2
          subst e2
          rw [push_ok _ _ _ hk1]
          intro p hp
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hk p hp
          · exact .inr (rit_spec hb2)
        · okc hk1
          exact hk
    · okc step
  · rintro ⟨kp, ii⟩ r' hk step
    unfold certcheck_mach.path_check.filter_lits_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨n, b⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step
      exact hk

/-- **`filter_lits` is sound** (structurally): each literal it keeps is GC-stable at the epoch or
of the tag test's shape. -/
theorem filter_lits_spec {ar : Arena} {lits l : certcheck_word.Lits} {ep : U32} {unb : Slice Bool}
    (h : certcheck_mach.path_check.filter_lits ar lits ep unb = ok l) :
    LitsKeptS (wArena ar) ep.val (BeamcProofs.CertCheck.GcStable.ubOf unb) l := by
  unfold certcheck_mach.path_check.filter_lits at h
  obtain ⟨kept, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  okc h
  exact filter_loop_sound hk (by simp)

/-- **`filter_lits` is sound**: each literal it keeps is GC-stable at the epoch or a
relocation-invariant tag test (`LitsKept`). -/
theorem filter_lits_sound {ar : Arena} {lits l : certcheck_word.Lits} {ep : U32} {unb : Slice Bool}
    (h : certcheck_mach.path_check.filter_lits ar lits ep unb = ok l) :
    LitsKept (wArena ar) ep.val (BeamcProofs.CertCheck.GcStable.ubOf unb) l :=
  (filter_lits_spec h).sound

/-! ## Moving to a prefix of the arena -/

theorem kid_reach {A : WArena} {x : Nat} {w : WNode} (hx : A[x]? = some w) (nv : isValueNode w = false)
    {k : U32} (hk : k ∈ kidsW w) : Reaches A x k.val :=
  Relation.ReflTransGen.single ⟨w, hx, nv, k, hk, rfl⟩

section Down
variable {A A' : WArena} (pre : A <+: A') (wf : BeamcProofs.SsaSym.W.Arena.WF A')
include pre wf

theorem at_down {n : Nat} (hn : n < A.length) {y : Nat} (hy : Reaches A' n y) {w : WNode}
    (h : A'[y]? = some w) : A[y]? = some w := by
  have hyl : y < A.length := lt_of_le_of_lt (BeamcProofs.CertCheck.LiveStep.Reaches.le wf hy) hn
  rw [BeamcProofs.CertCheck.Extend.old_at pre hyl] at h
  exact h

theorem VTree.down {x : Nat} (hx : x < A.length) (h : VTree A' x) : VTree A x := by
  intro y hy
  have hy' := Reaches.of_prefix pre hy
  obtain ⟨w, hw, hv⟩ := h y hy'
  exact ⟨w, at_down pre wf hx hy' hw, hv⟩

theorem MOK.down {n : Nat} (hn : n < A.length) {mask w : U32} {c : U64}
    (rm : Reaches A' n mask.val) (rwt : Reaches A' n w.val) (h : MOK A' mask w c) : MOK A mask w c := by
  obtain ⟨⟨mk, hmk, h3⟩, hc, hvt⟩ := h
  have hwl : w.val < A.length :=
    lt_of_le_of_lt (BeamcProofs.CertCheck.LiveStep.Reaches.le wf rwt) hn
  exact ⟨⟨mk, at_down pre wf hn rm hmk, h3⟩, hc, hvt.down pre wf hwl⟩

theorem MVI.down {n : Nat} (hn : n < A.length) {m k : U32}
    (rm : Reaches A' n m.val) (rk : Reaches A' n k.val) (h : MVI A' m k) : MVI A m k := by
  obtain ⟨c, hk, x, y, hm, hok⟩ := h
  have rx : Reaches A' n x.val := rm.trans (kid_reach hm rfl (by simp [kidsW]))
  have ry : Reaches A' n y.val := rm.trans (kid_reach hm rfl (by simp [kidsW]))
  refine ⟨c, at_down pre wf hn rk hk, x, y, at_down pre wf hn rm hm, ?_⟩
  rcases hok with h1 | h2
  · exact .inl (h1.down pre wf hn rx ry)
  · exact .inr (h2.down pre wf hn ry rx)

theorem RIT.down {n : Nat} (hn : n < A.length) {pol : Bool} (h : RIT A' n pol) : RIT A n pol := by
  obtain ⟨c, a, b, hnd, hc, hmv⟩ := h
  have ra : Reaches A' n a.val := kid_reach hnd rfl (by simp [kidsW])
  have rb : Reaches A' n b.val := kid_reach hnd rfl (by simp [kidsW])
  refine ⟨c, a, b, at_down pre wf hn .refl hnd, hc, ?_⟩
  rcases hmv with h1 | h2
  · exact .inl (h1.down pre wf hn ra rb)
  · exact .inr (h2.down pre wf hn rb ra)

/-- The kept literals of a longer well-formed arena, all of whose nodes the prefix holds. -/
theorem LitsKeptS.down {ep : Nat} {l : certcheck_word.Lits}
    (hl : ∀ p ∈ l.v.val, p.1.val < A.length) (h : LitsKeptS A' ep ub l) : LitsKeptS A ep ub l :=
  fun p hp => (h p hp).imp (BeamcProofs.CertCheck.ApplyGc.Stable.down pre wf (hl p hp))
    (RIT.down pre wf (hl p hp))

end Down

section Up
variable {A A' : WArena} (pre : A <+: A')
include pre

theorem VTree.up {x : Nat} (h : VTree A x) : VTree A' x := by
  have reach : ∀ y, Reaches A' x y → Reaches A x y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | tail hr hk ih =>
      rename_i b c
      obtain ⟨w', hw', nv, k, hk, rfl⟩ := hk
      obtain ⟨w, hw, -⟩ := h b ih
      have e : w = w' := Option.some.inj ((BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw).symm.trans hw')
      exact .tail ih ⟨w', e ▸ hw, nv, k, hk, rfl⟩
  intro y hy
  obtain ⟨w, hw, hv⟩ := h y (reach y hy)
  exact ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, hv⟩

theorem MOK.up {mask w : U32} {c : U64} (h : MOK A mask w c) : MOK A' mask w c :=
  ⟨let ⟨mk, hmk, h3⟩ := h.1; ⟨mk, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hmk, h3⟩,
   h.2.1, h.2.2.up pre⟩

theorem MVI.up {m k : U32} (h : MVI A m k) : MVI A' m k := by
  obtain ⟨c, hk, x, y, hm, hok⟩ := h
  exact ⟨c, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk, x, y,
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hm,
    hok.imp (MOK.up pre) (MOK.up pre)⟩

theorem RIT.up {n : Nat} {pol : Bool} (h : RIT A n pol) : RIT A' n pol := by
  obtain ⟨c, a, b, hn, hc, hmv⟩ := h
  exact ⟨c, a, b, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn, hc,
    hmv.imp (MVI.up pre) (MVI.up pre)⟩

/-- The kept literals of a prefix are kept in the longer arena. -/
theorem LitsKeptS.up {ep : Nat} {l : certcheck_word.Lits} (h : LitsKeptS A ep ub l) :
    LitsKeptS A' ep ub l :=
  fun p hp => (h p hp).imp (BeamcProofs.CertCheck.ApplyGc.Stable.up pre) (RIT.up pre)

end Up

end BeamcProofs.CertCheck.FilterLits
