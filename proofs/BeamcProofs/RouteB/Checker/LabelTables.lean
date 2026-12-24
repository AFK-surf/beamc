import BeamcProofs.CertCheck.SegprodLinkWalk

/-!
# The whole-program check and the producer read each label at one op (CALL-PROP-CHECK, P4)

`label_table` (`calls_checked`) and the scan of `produce` (`produce_loop0`) go over the same ops and both keep the last
binding of a label (`LastAt`). So where both tables have an entry, the entries are equal (`Table.agree`): no fact on
labels bound twice is needed. `produce` then writes one more entry, `nl`, past every label of the function
(`final_of_set`).

`labelPos_of`: `PropAtBlock.propBlock_of_propAt`'s premise `pos`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.LabelTables

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind sidx_ok vidx_ok add1_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_index_mut_ok)
open BeamcProofs.CertCheck.SegprodTrace (resize_nopos resize_len)

private theorem u32_usize (x : U32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-! ## The last binding -/

/-- No op of `v` before `k`, from `a` on, binds label `l`. -/
def Unbound (v : List beamc_core.mach.MachOp) (a k l : Nat) : Prop :=
  ∀ (j : Nat) (l' : U32), a ≤ j → j < k → v[j]? = some (.Label l') → l'.val ≠ l

/-- **`x` is the last of the first `k` ops of `v` that binds label `l`**; `NOPOS` when none does. -/
def LastAt (v : List beamc_core.mach.MachOp) (k l : Nat) (x : Usize) : Prop :=
  (x.val < k ∧ (∃ l' : U32, v[x.val]? = some (.Label l') ∧ l'.val = l) ∧ Unbound v (x.val + 1) k l) ∨
    (x = mach_verify.segprod.NOPOS ∧ Unbound v 0 k l)

theorem Unbound.snoc {v : List beamc_core.mach.MachOp} {a k l : Nat} (h : Unbound v a k l)
    (hk : ∀ l' : U32, v[k]? = some (.Label l') → l'.val ≠ l) : Unbound v a (k + 1) l := by
  intro j l' ha hj hop
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h j l' ha hj hop
  · exact hk l' hop

theorem LastAt.snoc {v : List beamc_core.mach.MachOp} {k l : Nat} {x : Usize} (h : LastAt v k l x)
    (hk : ∀ l' : U32, v[k]? = some (.Label l') → l'.val ≠ l) : LastAt v (k + 1) l x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by omega, h2, h3.snoc hk⟩
  · exact .inr ⟨h1, h2.snoc hk⟩

theorem lastAt_self {v : List beamc_core.mach.MachOp} {x : Usize} {l' : U32} (h : v[x.val]? = some (.Label l')) :
    LastAt v (x.val + 1) l'.val x :=
  .inl ⟨by omega, ⟨l', h, rfl⟩, fun j _ h1 h2 => by omega⟩

/-- **The last binding is one op.** -/
theorem LastAt.unique {v : List beamc_core.mach.MachOp} {k l : Nat} {x y : Usize} (h : LastAt v k l x)
    (h' : LastAt v k l y) : x = y := by
  rcases h with ⟨h1, ⟨a, h2, ea⟩, h3⟩ | ⟨h1, h3⟩ <;>
    rcases h' with ⟨g1, ⟨b, g2, eb⟩, g3⟩ | ⟨g1, g3⟩
  · rcases Nat.lt_trichotomy x.val y.val with lt | e | lt
    · exact absurd eb (h3 _ b (by omega) g1 g2)
    · exact UScalar.eq_of_val_eq e
    · exact absurd ea (g3 _ a (by omega) h1 h2)
  · exact absurd ea (g3 _ a (Nat.zero_le _) h1 h2)
  · exact absurd eb (h3 _ b (Nat.zero_le _) g1 g2)
  · rw [h1, g1]

/-! ## A table under the scan -/

/-- Each of the `n` entries of `t` is its label's last binding in the first `k` ops. -/
def Table (v : List beamc_core.mach.MachOp) (k n : Nat) (t : List Usize) : Prop :=
  t.length = n ∧ ∀ (l : Nat) (x : Usize), t[l]? = some x → LastAt v k l x

/-- **Two tables of the same ops agree** where both have an entry. -/
theorem Table.agree {v : List beamc_core.mach.MachOp} {k n m : Nat} {t t' : List Usize} (h : Table v k n t)
    (h' : Table v k m t') {l : Nat} {x : Usize} (hx : t[l]? = some x) (hl : l < m) : t'[l]? = some x := by
  have hl' : l < t'.length := by rw [h'.1]; exact hl
  have e := List.getElem?_eq_getElem hl'
  rw [e, (h.2 l x hx).unique (h'.2 l _ e)]

theorem table_start {v : List beamc_core.mach.MachOp} {n : Usize} {t : alloc.vec.Vec Usize}
    (h : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n mach_verify.segprod.NOPOS = ok t) :
    Table v 0 n.val t.val :=
  ⟨resize_len h, fun _ x hx => .inr ⟨resize_nopos h x (List.mem_of_getElem? hx), fun _ _ _ hj => by omega⟩⟩

theorem Table.skip {v : List beamc_core.mach.MachOp} {k n : Nat} {t : List Usize} (h : Table v k n t)
    (hk : ∀ l' : U32, v[k]? = some (.Label l') → n ≤ l'.val) : Table v (k + 1) n t := by
  refine ⟨h.1, fun l x hx => (h.2 l x hx).snoc fun l' hop => ?_⟩
  have h1 := hk l' hop
  have h2 := (List.getElem?_eq_some_iff.mp hx).1
  have h3 := h.1
  omega

theorem Table.set {v : List beamc_core.mach.MachOp} {n : Nat} {k : Usize} {t : List Usize} (h : Table v k.val n t)
    {l' : U32} (hop : v[k.val]? = some (.Label l')) (hl : l'.val < n) :
    Table v (k.val + 1) n (t.set l'.val k) := by
  have hl' : l'.val < t.length := by rw [h.1]; exact hl
  refine ⟨by rw [List.length_set]; exact h.1, fun l x hx => ?_⟩
  by_cases e : l'.val = l
  · subst e
    rw [List.getElem?_set_self hl'] at hx
    obtain rfl := Option.some.inj hx
    exact lastAt_self hop
  · rw [List.getElem?_set_ne e] at hx
    refine (h.2 l x hx).snoc fun l2 h2 => ?_
    rw [hop] at h2
    cases h2
    exact e

/-! ## The two scans -/

private theorem boundLabel_inv {op : beamc_core.mach.MachOp} {l : U32}
    (h : mach_verify.segprod.bound_label op = ok l) :
    op = .Label l ∨ ((∀ l', op ≠ .Label l') ∧ l = opt_verify.seg.NONE) := by
  unfold mach_verify.segprod.bound_label at h
  cases op
  case Label l' => exact .inl (by rw [Result.ok_injective h])
  all_goals exact .inr ⟨fun _ => by simp, (Result.ok_injective h).symm⟩

private theorem none_val : opt_verify.seg.NONE.val = 4294967295 := by
  unfold opt_verify.seg.NONE
  first | rfl | (unfold core.num.U32.MAX; rfl) | decide

/-- **`label_table`**: the last binding of each label. -/
theorem labelTable_table {ops : Slice beamc_core.mach.MachOp} {n : Usize} {labels : alloc.vec.Vec Usize}
    (h : mach_verify.segprod.label_table ops n = ok labels) (hn : n.val ≤ 4294967295) :
    Table ops.val ops.val.length n.val labels.val := by
  unfold mach_verify.segprod.label_table at h
  obtain ⟨t0, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold mach_verify.segprod.label_table_loop at h
  refine loop_ind _ (fun x => ops.val.length - x.2.val)
    (fun x => x.2.val ≤ ops.val.length ∧ Table ops.val x.2.val n.val x.1.val)
    (fun y => Table ops.val ops.val.length n.val y.val) ?_ (t0, 0#usize) labels
    ⟨by simp, by simpa using table_start h0⟩ h
  rintro ⟨t, k⟩ ⟨hk, hI⟩
  dsimp only at hk hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.label_table_loop.body at hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hlt
      have hlt' : ¬ k.val < ops.val.length := by simpa [Slice.len] using hlt
      have e := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at e
      subst e
      have ek : k.val = ops.val.length := by omega
      rw [ek] at hI
      exact hI
  · intro x' hx
    unfold mach_verify.segprod.label_table_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : k.val < ops.val.length := by simpa [Slice.len] using hlt
      obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨l, hl, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨li, hli, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨t1, ht1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have ek := add1_ok _ _ hk1
      have e := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at e
      subst e
      dsimp only
      have hop : ops.val[k.val]? = some mo := by
        obtain ⟨h1, e1⟩ := sidx_ok _ _ _ hmo
        rw [List.getElem?_eq_getElem h1, e1]
      have hliv : li.val = l.val := by
        simp only [lift] at hli
        rw [← Result.ok_injective hli]
        exact u32_usize l
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [ek]
      have hlen := hI.1
      by_cases hc : li < alloc.vec.Vec.len t
      · rw [if_pos hc] at ht1
        have hc' : l.val < n.val := by
          have : li.val < t.val.length := by simpa [alloc.vec.Vec.len] using hc
          omega
        obtain ⟨pr, hpr, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
        obtain ⟨-, hset⟩ := vec_index_mut_ok hpr
        obtain ⟨a, back⟩ := pr
        dsimp only at ht1 hset
        have e1 := Result.ok_injective ht1
        subst e1
        rw [hset k, hliv]
        rcases boundLabel_inv hl with rfl | ⟨-, rfl⟩
        · exact hI.set hop hc'
        · rw [none_val] at hc'
          omega
      · rw [if_neg hc] at ht1
        have e1 := Result.ok_injective ht1
        subst e1
        have hc' : n.val ≤ l.val := by
          have : ¬ li.val < t.val.length := by simpa [alloc.vec.Vec.len] using hc
          omega
        refine hI.skip fun l' hop' => ?_
        rw [hop] at hop'
        cases hop'
        rcases boundLabel_inv hl with e2 | ⟨ne, -⟩
        · cases e2
          exact hc'
        · exact absurd rfl (ne l')
    · simp at hx

/-- One step of the producer's scan: while no label was refused (`labels_ok`), the table is the bindings so far. -/
theorem scan_step {N : Std.U32} {v : alloc.vec.Vec beamc_core.mach.MachOp} {n : Nat} {t t' : alloc.vec.Vec Usize}
    {okb okb' : Bool} {k k' : Usize} (hI : okb = true → Table v.val k.val n t.val)
    (h : mach_verify.segprod.produce_loop0.body N v t okb k = ok (cont (t', okb', k'))) :
    k.val < v.val.length ∧ k'.val = k.val + 1 ∧ (okb' = true → Table v.val k'.val n t'.val) := by
  unfold mach_verify.segprod.produce_loop0.body at h
  by_cases hi : k < alloc.vec.Vec.len v
  swap
  · rw [if_neg hi] at h
    cases Result.ok_injective h
  rw [if_pos hi] at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hmo
  obtain ⟨⟨t1, ok1⟩, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only at h
  obtain ⟨k1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
  have ek := add1_ok _ _ hk1
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨hlt, ek, ?_⟩
  rw [ek]
  have hop := List.getElem?_eq_getElem hlt
  generalize v.val[k.val] = mo at hop ht1
  cases mo
  case Label l =>
    try simp only at ht1
    obtain ⟨j, hj, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
    have hjv : j.val = l.val := by
      simp only [lift] at hj
      rw [← Result.ok_injective hj]
      exact u32_usize l
    obtain ⟨jN, -, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
    by_cases hge : j >= jN
    · rw [if_pos hge] at ht1
      have e1 := Result.ok_injective ht1
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact fun h => by cases h
    rw [if_neg hge] at ht1
    obtain ⟨j5, hj5, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
    have hj5v : j5.val = l.val := by
      simp only [lift] at hj5
      rw [← Result.ok_injective hj5]
      exact u32_usize l
    obtain ⟨cur, hcur, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
    obtain ⟨hjl, rfl⟩ := vidx_ok _ _ _ hcur
    by_cases hne : (t.val[j5.val] != mach_verify.segprod.NOPOS) = true
    · rw [if_pos hne] at ht1
      have e1 := Result.ok_injective ht1
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact fun h => by cases h
    rw [if_neg hne] at ht1
    obtain ⟨j7, hj7, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
    have hj7v : j7.val = l.val := by
      simp only [lift] at hj7
      rw [← Result.ok_injective hj7]
      exact u32_usize l
    obtain ⟨pr, hpr, ht1⟩ := (bind_eq_ok _ _ _).mp ht1
    obtain ⟨-, hset⟩ := vec_index_mut_ok hpr
    obtain ⟨a, back⟩ := pr
    try simp only at ht1 hset
    have e1 := Result.ok_injective ht1
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    intro hokb
    have hlen := (hI hokb).1
    rw [hset k, hj7v]
    exact (hI hokb).set hop (by omega)
  all_goals
    try simp only at ht1
    have e1 := Result.ok_injective ht1
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    refine fun hokb => (hI hokb).skip fun l' hop' => ?_
    rw [hop] at hop'
    cases hop'

/-- **The producer's scan**, when it refused no label: the last binding of each label. -/
theorem scan_table {N : Std.U32} {v : alloc.vec.Vec beamc_core.mach.MachOp} {n : Usize} {t0 : alloc.vec.Vec Usize}
    {y : alloc.vec.Vec Usize × Bool}
    (h0 : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n mach_verify.segprod.NOPOS = ok t0)
    (h : mach_verify.segprod.produce_loop0 N v t0 true 0#usize = ok y) (hok : y.2 = true) :
    Table v.val v.val.length n.val y.1.val := by
  unfold mach_verify.segprod.produce_loop0 at h
  refine loop_ind _ (fun x => v.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ v.val.length ∧ (x.2.1 = true → Table v.val x.2.2.val n.val x.1.val))
    (fun y => y.2 = true → Table v.val v.val.length n.val y.1.val) ?_ (t0, true, 0#usize) y
    ⟨by simp, fun _ => by simpa using table_start h0⟩ h hok
  rintro ⟨t1, ok1, k⟩ ⟨hk, hI⟩
  dsimp only at hk hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.produce_loop0.body at hy
    try simp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hlt
      have hlt' : ¬ k.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have e := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at e
      subst e
      have ek : k.val = v.val.length := by omega
      rw [ek] at hI
      exact hI
  · rintro ⟨t2, ok2, k2⟩ hx
    obtain ⟨h1, h2, h3⟩ := scan_step hI hx
    dsimp only
    exact ⟨⟨by omega, h3⟩, by omega⟩

/-! ## `propBlock_of_propAt`'s premise -/

/-- **Both read a label at one op.** `final`: the producer's table is its scan's below `nl`, the entry it writes for
block 0's label. -/
theorem labelPos_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels t0 tf : alloc.vec.Vec Usize}
    {y : alloc.vec.Vec Usize × Bool} {n1 : Usize}
    {nl : Nat}
    (hl : mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels)
    (h0 : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n1 mach_verify.segprod.NOPOS = ok t0)
    (hs : mach_verify.segprod.produce_loop0 mf.num_labels mf.ops t0 true 0#usize = ok y) (hok : y.2 = true)
    (hn1 : n1.val = nl + 1)
    (hnl : mf.num_labels.val ≤ nl) (final : ∀ l, l < nl → tf.val[l]? = y.1.val[l]?) :
    ∀ (l : U32) (x : Usize), labels.val[l.val]? = some x → tf.val[l.val]? = some x := by
  intro l x hx
  have e := u32_usize mf.num_labels
  have T := labelTable_table hl (by rw [e]; scalar_tac)
  have hd : (alloc.vec.Vec.deref mf.ops).val = mf.ops.val := by
    unfold alloc.vec.Vec.deref
    exact Slice.from_val _ _
  rw [hd] at T
  have h1 := (List.getElem?_eq_some_iff.mp hx).1
  have h2 := T.1
  rw [e] at h2
  rw [final _ (by omega)]
  exact T.agree (scan_table h0 hs hok) hx (by omega)

/-- `final`, of `produce`'s last write. -/
theorem final_of_set {t : List Usize} {nl : Nat} {x : Usize} : ∀ l, l < nl → (t.set nl x)[l]? = t[l]? :=
  fun l hl => List.getElem?_set_ne (by omega)

/-- **Both read a label at one op**, of the producer's own table (`produce_link_scan`). -/
theorem labelPos_of_scan {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels lp : alloc.vec.Vec Usize}
    (hl : mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels)
    (S : BeamcProofs.CertCheck.SegprodTrace.ScanTab mf lp.val) :
    ∀ (l : U32) (x : Usize), labels.val[l.val]? = some x → lp.val[l.val]? = some x := by
  obtain ⟨nl, n1, t0, y, hnl, hn1, h0, hs, hok, final⟩ := S
  exact labelPos_of hl h0 hs hok hn1 hnl final

/-- **No label the table has is `NONE`**: there are at most `num_labels`, a `u32`. -/
theorem labelTable_small {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : alloc.vec.Vec Usize}
    (hl : mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels) :
    labels.val.length ≤ opt_verify.seg.NONE.val := by
  have e := u32_usize mf.num_labels
  have h := (labelTable_table hl (by rw [e]; scalar_tac)).1
  rw [h, e, none_val]
  scalar_tac

end BeamcProofs.RouteB.Checker.LabelTables
