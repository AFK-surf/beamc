import BeamcProofs.CertCheck.SegprodLink
import BeamcProofs.CertCheck.TailEntry
import BeamcProofs.RouteB.E2.RtStub
import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.CertCheck.SegprodCallInd
import BeamcProofs.CertCheck.SegprodOnPath

/-!
# E2 `SegSound`, layer 3: every step's call, origin and links (P4)

Each step of a produced segment is assigned the `one_op` call that pushed it (`C`, a partial map
from step indices to calls, the same call for every step a call pushed). Against it:

* `OriginAt`: the step is what that call (or the walk right after it) pushed (layer 2, now with
  the call fixed per index);
* `LinkAt`: its `next` is a step of the same call, or of a later call whose op the walk reaches
  from where this call leaves it (`Call.exit`) over calls that push nothing and only move the walk
  (`Absorb`); a branch arm likewise from where the branch's `Jcc` goes on that arm
  (`Call.armExit`).

The segment's first step is reached the same way from the segment's start.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
variable {p0 : mach_verify.segprod.Prod}

/-! ### The label table (`LP`, SEGPROD `LabelPosOK`) -/

/-- **The scan's table** (`produce_loop0`): `n` entries, every one other than `NOPOS` the position
of a `Label` with the entry's id. -/
def LPs (v : alloc.vec.Vec beamc_core.mach.MachOp) (n : Nat) (lp : alloc.vec.Vec Usize) : Prop :=
  lp.val.length = n ∧ ∀ (l : Nat) (x : Usize), lp.val[l]? = some x →
    x ≠ mach_verify.segprod.NOPOS → ∃ l' : U32, v.val[x.val]? = some (.Label l') ∧ l'.val = l

/-- **The producer's label table** (after the scan and the fresh id `nl` of block 0's label,
`label_pos[nl] = label_pos[0]`, `segprod.rs` `produce`): longer than the function's label count,
and every entry other than `NOPOS` is the position of a `Label` with the entry's id, except
possibly the last one (`nl`, past every label id the function can bind: `LabelsBelow`). -/
def LP (mf : BeamcCore.Mach.mach.PhysMachFunction) (lp : alloc.vec.Vec Usize) : Prop :=
  mf.num_labels.val < lp.val.length ∧ ∀ (l : Nat) (x : Usize), lp.val[l]? = some x →
    x ≠ mach_verify.segprod.NOPOS → ∃ l' : U32, mf.ops.val[x.val]? = some (.Label l') ∧
      (l'.val = l ∨ l + 1 = lp.val.length)

/-- **The producer state a call reads** (against `produce`'s `p0`): its label table meets `LP`, and
its register roles, label table, cuts and frame are `p0`'s (`Rest`: no primitive changes them,
`segprod.rs` `Prod`), so every call of a segment sees one `ri` / `frame` / `cut_of`. -/
def PB (mf : BeamcCore.Mach.mach.PhysMachFunction) (p0 p : mach_verify.segprod.Prod) : Prop :=
  LP mf p.label_pos ∧ Rest p0 p

theorem Rest.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : Rest p1 p2) (h2 : Rest p2 p3) :
    Rest p1 p3 :=
  ⟨h2.ri.trans h1.ri, h2.labelPos.trans h1.labelPos, h2.isCut.trans h1.isCut, h2.frame.trans h1.frame⟩

theorem PB.rest {p0 p p' : mach_verify.segprod.Prod} (h : PB mf p0 p) (r : Rest p p') : PB mf p0 p' :=
  ⟨r.labelPos ▸ h.1, h.2.trans r⟩

/-- The producer's label table at a state that meets `LP`. -/
theorem LP.labOk {p : mach_verify.segprod.Prod} (h : LP mf p.label_pos) : LabOk mf p := by
  intro l
  unfold labelAt
  cases hx : p.label_pos.val[l.val]? with
  | none => exact .inl rfl
  | some x =>
    by_cases hne : x = mach_verify.segprod.NOPOS
    · exact .inl (by subst hne; rfl)
    · obtain ⟨l', hl', -⟩ := h.2 _ x hx hne
      exact .inr ⟨l', hl'⟩

/-- **What a call reads** (every call of a segment's table, and every absorbed one): `produce`'s
tables (`PB`), and the resolver record the function's ops fix at the call's position
(`CallIndAt`, `ResolverAt`). So two calls at one position read the same fold condition of a
`CallInd`'s check. -/
structure CallOk (p0 : mach_verify.segprod.Prod) (c : Call mf sigs atoms) : Prop where
  pb : PB mf p0 c.pB
  ci : CallIndAt mf c.pos.val c.pB
  res : ResolverAt mf c.pB
  hr : HandlerResAt mf c.pos.val c.pB

/-- **The function's labels are below its label count and bound once** (`produce`'s labels
check, `ERR_LABELS`: E2-SEGSOUND-PREMISES (1) `LabelsBelow`, (2) `LabelsUnique`). -/
def LabelsOK (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  (∀ (k : Nat) (l : U32), mf.ops.val[k]? = some (.Label l) → l.val < mf.num_labels.val) ∧
  (∀ (l : U32) (k k' : Nat), mf.ops.val[k]? = some (.Label l) →
    mf.ops.val[k']? = some (.Label l) → k = k')

/-- The scan's labels so far (`produce_loop0`, while `labels_ok`): every `Label l` before `idx`
is below `N` and is the table's entry `l`; every entry is before `idx`. -/
def LSeen (v : alloc.vec.Vec beamc_core.mach.MachOp) (N : Nat) (lp : alloc.vec.Vec Usize)
    (ok : Bool) (idx : Nat) : Prop :=
  (ok = true → ∀ (k : Nat) (l : U32), k < idx → v.val[k]? = some (.Label l) →
    l.val < N ∧ ∃ x : Usize, lp.val[l.val]? = some x ∧ x.val = k) ∧
  (∀ (l : Nat) (x : Usize), lp.val[l]? = some x → x ≠ mach_verify.segprod.NOPOS → x.val < idx)

/-- **One scan step keeps `LP` and `LSeen`.** -/
theorem produce_loop0_body_lp {N : U32} {v : alloc.vec.Vec beamc_core.mach.MachOp} {n : Nat}
    {lp lp' : alloc.vec.Vec Usize} {okb okb' : Bool} {i i' : Usize}
    (inv : LPs v n lp ∧ LSeen v N.val lp okb i.val)
    (h : mach_verify.segprod.produce_loop0.body N v lp okb i = ok (cont (lp', okb', i'))) :
    LPs v n lp' ∧ LSeen v N.val lp' okb' i'.val := by
  unfold mach_verify.segprod.produce_loop0.body at h
  by_cases hi : i < alloc.vec.Vec.len v
  · rw [if_pos hi] at h
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
    obtain ⟨⟨lp1, ok1⟩, hlp1, h⟩ := (bind_eq_ok _ _ _).mp h
    try simp only at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hi2v : i2.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [hi2] at this; simp at this; omega
    rw [hi2v]
    obtain ⟨⟨hlen, hent⟩, hseen, hbelow⟩ := inv
    have hiN : i.val < mach_verify.segprod.NOPOS.val := by
      have h1 : v.val.length ≤ Usize.max := v.property
      have h2 : mach_verify.segprod.NOPOS.val = Usize.max := by
        unfold mach_verify.segprod.NOPOS
        first | rfl | simp [core.num.Usize.MAX] | scalar_tac
      omega
    -- a step that keeps the table and clears the flag, or keeps both and sees no label
    have keep : ∀ (okk : Bool), (okk = true → okb = true ∧
        ∀ l : U32, v.val[i.val]? = some (.Label l) → False) →
        LPs v n lp ∧ LSeen v N.val lp okk (i.val + 1) := by
      intro okk hk
      refine ⟨⟨hlen, hent⟩, fun ht k l hk' hkl => ?_, fun l x hx hne => by
        have := hbelow l x hx hne; omega⟩
      obtain ⟨hok, hnl⟩ := hk ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · exact hseen hok k l hk' hkl
      · exact absurd hkl (hnl l)
    generalize hm : v.val[i.val] = mo at hlp1
    have hvi : v.val[i.val]? = some mo := by rw [List.getElem?_eq_getElem hlt, hm]
    cases mo
    case Label l =>
      try simp only at hlp1
      obtain ⟨j, hj, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
      have hjv : j.val = l.val := by
        simp only [lift] at hj
        rw [← Result.ok_injective hj]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨jN, hjN, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
      have hjNv : jN.val = N.val := by
        simp only [lift] at hjN
        rw [← Result.ok_injective hjN]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      by_cases hge : j >= jN
      · rw [if_pos hge] at hlp1
        have e := Result.ok_injective hlp1
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact keep false (fun h => by cases h)
      · rw [if_neg hge] at hlp1
        have hlN : l.val < N.val := by
          have : ¬ jN.val ≤ j.val := hge
          omega
        obtain ⟨j5, hj5, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
        have hj5v : j5 = j := by
          simp only [lift] at hj hj5
          rw [← Result.ok_injective hj, ← Result.ok_injective hj5]
        subst j5
        obtain ⟨cur, hcur, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
        obtain ⟨hjl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hcur
        by_cases hne : (lp.val[j.val] != mach_verify.segprod.NOPOS) = true
        · rw [if_pos hne] at hlp1
          have e := Result.ok_injective hlp1
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact keep false (fun h => by cases h)
        · rw [if_neg hne] at hlp1
          have hnp : lp.val[j.val] = mach_verify.segprod.NOPOS :=
            UScalar.eq_of_val_eq (by simpa using hne)
          obtain ⟨j7, hj7, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
          have hj7v : j7 = j := by
            simp only [lift] at hj hj7
            rw [← Result.ok_injective hj, ← Result.ok_injective hj7]
          subst j7
          obtain ⟨pr, hpr, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
          obtain ⟨-, hset⟩ := vec_index_mut_ok hpr
          obtain ⟨a, back⟩ := pr
          try simp only at hlp1 hset
          have e := Result.ok_injective hlp1
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨⟨by rw [hset i, List.length_set]; exact hlen, fun l2 x hx hne2 => ?_⟩,
            fun ht k l2 hk hkl => ?_, fun l2 x hx hne2 => ?_⟩
          · rw [hset i] at hx
            by_cases heq : j.val = l2
            · subst heq
              rw [List.getElem?_set_self hjl] at hx
              obtain rfl := Option.some.inj hx
              exact ⟨l, by rw [hvi], hjv.symm⟩
            · rw [List.getElem?_set_ne heq] at hx
              exact hent l2 x hx hne2
          · rw [hset i]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · obtain ⟨hl2N, x, hx, hxk⟩ := hseen ht k l2 hk hkl
              refine ⟨hl2N, x, ?_, hxk⟩
              by_cases heq : j.val = l2.val
              · exfalso
                have h1 : lp.val[l2.val]? = some lp.val[j.val] := by
                  rw [← heq]; exact List.getElem?_eq_getElem hjl
                rw [h1, hnp] at hx
                obtain rfl := Option.some.inj hx
                omega
              · rw [List.getElem?_set_ne heq]; exact hx
            · rw [hvi] at hkl
              obtain rfl := (by simpa using hkl : l = l2)
              refine ⟨hlN, i, ?_, rfl⟩
              rw [← hjv]
              exact List.getElem?_set_self hjl
          · rw [hset i] at hx
            by_cases heq : j.val = l2
            · subst heq
              rw [List.getElem?_set_self hjl] at hx
              obtain rfl := Option.some.inj hx
              omega
            · rw [List.getElem?_set_ne heq] at hx
              have := hbelow l2 x hx hne2; omega
    all_goals (try simp only at hlp1
               have e := Result.ok_injective hlp1
               simp only [Prod.mk.injEq] at e
               obtain ⟨rfl, rfl⟩ := e
               exact keep okb (fun ht => ⟨ht, fun l hl => by rw [hvi] at hl; cases hl⟩))
  · rw [if_neg hi] at h
    cases Result.ok_injective h

/-- **The scan keeps `LP`, and with `labels_ok` gives `LabelsOK`** (`produce_loop0`). -/
theorem produce_loop0_lp {N : U32} {v : alloc.vec.Vec beamc_core.mach.MachOp} {n : Nat}
    {lp : alloc.vec.Vec Usize} {y : alloc.vec.Vec Usize × Bool}
    (inv : LPs v n lp) (hnone : ∀ x ∈ lp.val, x = mach_verify.segprod.NOPOS)
    (h : mach_verify.segprod.produce_loop0 N v lp true 0#usize = ok y) :
    LPs v n y.1 ∧ (y.2 = true → ∀ (k : Nat) (l : U32), v.val[k]? = some (.Label l) →
      l.val < N.val ∧ ∃ x : Usize, y.1.val[l.val]? = some x ∧ x.val = k) := by
  unfold mach_verify.segprod.produce_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Usize × Bool × Usize) =>
      mach_verify.segprod.produce_loop0.body N v x.1 x.2.1 x.2.2)
    (fun x => LPs v n x.1 ∧ LSeen v N.val x.1 x.2.1 x.2.2.val)
    (fun y => LPs v n y.1 ∧ (y.2 = true → ∀ (k : Nat) (l : U32), v.val[k]? = some (.Label l) →
      l.val < N.val ∧ ∃ x : Usize, y.1.val[l.val]? = some x ∧ x.val = k))
    ?_ ?_ (lp, true, 0#usize) y ⟨inv, fun _ k _ hk => by simp at hk, fun l x hx hne => by
      exact absurd (hnone x (List.mem_of_getElem? hx)) hne⟩ h
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ha hs
    exact produce_loop0_body_lp ha hs
  · rintro ⟨a, b, c⟩ y ha hs
    try dsimp only at ha
    unfold mach_verify.segprod.produce_loop0.body at hs
    try simp only at hs
    split at hs
    · obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      cases Result.ok_injective hs
    · rename_i hge
      have e := Result.ok_injective hs
      simp only [ControlFlow.done.injEq] at e
      subst e
      refine ⟨ha.1, fun ht k l hk => ha.2.1 ht k l ?_ hk⟩
      have hkl : k < v.val.length := (List.getElem?_eq_some_iff.mp hk).1
      have : ¬ c.val < (alloc.vec.Vec.len v).val := hge
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      omega

/-- The scan's `LabelsOK`: below and unique. -/
theorem labelsOK_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {lp : alloc.vec.Vec Usize}
    (h : ∀ (k : Nat) (l : U32), mf.ops.val[k]? = some (.Label l) →
      l.val < mf.num_labels.val ∧ ∃ x : Usize, lp.val[l.val]? = some x ∧ x.val = k) :
    LabelsOK mf :=
  ⟨fun k l hk => (h k l hk).1, fun l k k' hk hk' => by
    obtain ⟨-, x, hx, rfl⟩ := h k l hk
    obtain ⟨-, x', hx', rfl⟩ := h k' l hk'
    rw [hx] at hx'
    cases hx'
    rfl⟩

/-- `resize` of an empty vector with `NOPOS` holds only `NOPOS`. -/
theorem resize_nopos {n : Usize} {v : alloc.vec.Vec Usize}
    (h : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n
      mach_verify.segprod.NOPOS = ok v) :
    ∀ x ∈ v.val, x = mach_verify.segprod.NOPOS := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneUsize (alloc.vec.Vec.new Usize) n
    mach_verify.segprod.NOPOS rfl
  rw [h] at spec
  have content : v.val = List.replicate n.val mach_verify.segprod.NOPOS := by
    simpa [List.resize] using (WP.spec_ok v).mp spec
  intro x hx
  rw [content] at hx
  exact List.eq_of_mem_replicate hx

theorem resize_len {n : Usize} {v : alloc.vec.Vec Usize}
    (h : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n
      mach_verify.segprod.NOPOS = ok v) : v.val.length = n.val := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneUsize (alloc.vec.Vec.new Usize) n
    mach_verify.segprod.NOPOS rfl
  rw [h] at spec
  have content : v.val = List.replicate n.val mach_verify.segprod.NOPOS := by
    simpa [List.resize] using (WP.spec_ok v).mp spec
  rw [content, List.length_replicate]

/-- `produce`'s copies of the scan (one per path of its extraction) are the scan. -/
theorem produce_loop4_eq : mach_verify.segprod.produce_loop4 = mach_verify.segprod.produce_loop0 := by
  funext N v lp ok i
  unfold mach_verify.segprod.produce_loop4 mach_verify.segprod.produce_loop0
    mach_verify.segprod.produce_loop4.body mach_verify.segprod.produce_loop0.body
  rfl

theorem produce_loop8_eq : mach_verify.segprod.produce_loop8 = mach_verify.segprod.produce_loop0 := by
  funext N v lp ok i
  unfold mach_verify.segprod.produce_loop8 mach_verify.segprod.produce_loop0
    mach_verify.segprod.produce_loop8.body mach_verify.segprod.produce_loop0.body
  rfl

theorem produce_loop12_eq :
    mach_verify.segprod.produce_loop12 = mach_verify.segprod.produce_loop0 := by
  funext N v lp ok i
  unfold mach_verify.segprod.produce_loop12 mach_verify.segprod.produce_loop0
    mach_verify.segprod.produce_loop12.body mach_verify.segprod.produce_loop0.body
  rfl

/-- **`produce`'s label table meets `LP`**: the scan from a table of `NOPOS` of `nl + 1` entries
(`nl ≥ num_labels`), then block 0's label also at the fresh id `nl`. -/
theorem produce_label_lp {mf : BeamcCore.Mach.mach.PhysMachFunction} {nb i nl n1 i3 : Usize}
    {lp0 : alloc.vec.Vec Usize} {y : alloc.vec.Vec Usize × Bool} {c1 l1 b1 : alloc.vec.Vec U32}
    {x : alloc.vec.Vec Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h1 : lift (UScalar.cast .Usize mf.num_labels) = ok i)
    (h2 : (if i > nb then ok (UScalar.cast .Usize mf.num_labels) else ok nb) = ok nl)
    (h3 : nl + 1#usize = ok n1)
    (h4 : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n1
      mach_verify.segprod.NOPOS = ok lp0)
    (h5 : mach_verify.segprod.produce_loop0 mf.num_labels mf.ops lp0 true 0#usize = ok y)
    (h6 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) y.1 0#usize = ok i3)
    (h7 : (if (i3 != mach_verify.segprod.NOPOS) = true then do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) c1 0#usize
        let i4 ← lift (UScalar.cast .U32 nl)
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) y.1 nl
        let i5 ← lift (UScalar.cast .U32 nl)
        let cut_labels3 ← alloc.vec.Vec.push l1 i5
        let cut_blocks2 ← alloc.vec.Vec.push b1 0#u32
        let label_pos3 := index_mut_back1 i3
        let cut_of3 := index_mut_back i4
        ok (label_pos3, cut_of3, cut_labels3, cut_blocks2)
      else ok (y.1, c1, l1, b1)) = ok x) (hok : y.2 = true) :
    LP mf x.1 ∧ LabelsOK mf := by
  have hiv : i.val = mf.num_labels.val := by
    simp only [lift] at h1
    rw [← Result.ok_injective h1]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hnl : mf.num_labels.val ≤ nl.val := by
    split at h2
    · rw [← Result.ok_injective h2]
      have : (UScalar.cast UScalarTy.Usize mf.num_labels).val = mf.num_labels.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      omega
    · rename_i hg
      rw [← Result.ok_injective h2]
      have : i.val ≤ nb.val := by scalar_tac
      omega
  have hn1 : n1.val = nl.val + 1 := by
    have := UScalar.add_equiv nl 1#usize
    rw [h3] at this
    simp at this
    omega
  have s0 : LPs mf.ops n1.val lp0 :=
    ⟨resize_len h4, fun l y hy hne => absurd ((resize_nopos h4) y (List.mem_of_getElem? hy)) hne⟩
  have s1' := produce_loop0_lp s0 (resize_nopos h4) h5
  have s1 := s1'.1
  have lok : LabelsOK mf := labelsOK_of (s1'.2 hok)
  obtain ⟨hlt0, hi3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h6
  split at h7
  · obtain ⟨pr, hpr, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨a, f⟩ := pr
    dsimp only at h7
    obtain ⟨i4, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨pr2, hpr2, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨hnlt, hset⟩ := vec_index_mut_ok hpr2
    obtain ⟨a2, f2⟩ := pr2
    dsimp only at h7 hset
    obtain ⟨i5, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cl3, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cb2, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    have e := Result.ok_injective h7
    subst e
    dsimp only
    have hlen : (f2 i3).val.length = n1.val := by rw [hset, List.length_set]; exact s1.1
    refine ⟨⟨by rw [hlen]; omega, fun l y hy hne => ?_⟩, lok⟩
    rw [hset] at hy
    by_cases hl : nl.val = l
    · subst hl
      rw [List.getElem?_set_self hnlt] at hy
      obtain rfl := Option.some.inj hy
      obtain ⟨l', hl', -⟩ := s1.2 0 i3 (by rw [hi3]; exact List.getElem?_eq_getElem hlt0) hne
      exact ⟨l', hl', .inr (by rw [hlen]; omega)⟩
    · rw [List.getElem?_set_ne hl] at hy
      obtain ⟨l', hl', he⟩ := s1.2 l y hy hne
      exact ⟨l', hl', .inl he⟩
  · have e := Result.ok_injective h7
    subst e
    exact ⟨⟨by rw [s1.1]; omega, fun l y hy hne => by
      obtain ⟨l', hl', he⟩ := s1.2 l y hy hne
      exact ⟨l', hl', .inl he⟩⟩, lok⟩

/-- **The producer's cut table** (`segprod.rs` `produce`; `nl`, block 0's own id, past every label the
function can bind), against its label table `lp`: a cut label other than the entry's `0` has the
position of its own `Label`, or is `nl` and has that of `Label 0`; what `cut_of` gives for a label
is the cut label of its `Label`; and (`rev`) the `Label` at a cut's position has a cut, unless `nl` is the value
`NONE` itself (`cut_of[0] = nl` then reads as no cut). -/
structure CutTab (mf : BeamcCore.Mach.mach.PhysMachFunction) (nl : Nat) (lp : List Usize)
    (co cl : List U32) : Prop where
  below : mf.num_labels.val ≤ nl
  pos : ∀ l ∈ cl, l.val ≠ 0 → ∃ (x : Usize) (l' : U32), lp[l.val]? = some x ∧
    mf.ops.val[x.val]? = some (.Label l') ∧ (l'.val = l.val ∨ (l.val = nl ∧ l'.val = 0))
  of : ∀ (l : Nat) (c : U32), co[l]? = some c → c ≠ opt_verify.seg.NONE →
    c ∈ cl ∧ c.val ≠ 0 ∧ (c.val = l ∨ (c.val = nl ∧ l = 0)) ∧ lp[l]? = lp[c.val]?
  rev : nl ≠ opt_verify.seg.NONE.val → ∀ l ∈ cl, l.val ≠ 0 → ∀ (x : Usize) (l' : U32), lp[l.val]? = some x →
    mf.ops.val[x.val]? = some (.Label l') → ∃ c, co[l'.val]? = some c ∧ c ≠ opt_verify.seg.NONE

/-- The cuts loop's invariant (`produce_loop1`): every cut label but `0` is a bound label below the
block count that `cut_of` maps to itself, and `cut_of` maps a label to nothing else. -/
def CutsI (nb : Nat) (lp : List Usize) (co cl : List U32) : Prop :=
  (∀ l ∈ cl, l.val = 0 ∨ (l.val < nb ∧ (∃ x, lp[l.val]? = some x ∧ x ≠ mach_verify.segprod.NOPOS) ∧
      co[l.val]? = some l)) ∧
    ∀ (l : Nat) (c : U32), co[l]? = some c → c ≠ opt_verify.seg.NONE → c ∈ cl ∧ c.val ≠ 0 ∧ c.val = l

theorem cast_u32_val {a : Usize} {b : U32} (h : lift (UScalar.cast .U32 a) = ok b)
    (ha : a.val < 2 ^ 32) : b.val = a.val := by
  simp only [lift] at h
  rw [← Result.ok_injective h]
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa [UScalarTy.numBits] using ha)

/-- **One iteration of the cuts loop** adds label `b` when it is bound and next in the certificate's list. -/
theorem produce_loop1_body_cuts {nb b : Usize} {cuts : Slice (U32 × U32)} {lp : alloc.vec.Vec Usize}
    {co cl cb : alloc.vec.Vec U32}
    {x' : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize}
    (hnb : nb.val < 2 ^ 32) (inv : CutsI nb.val lp.val co.val cl.val) (hb0 : b.val ≠ 0)
    (h : mach_verify.segprod.produce_loop1.body nb cuts lp co cl cb b = ok (cont x')) :
    CutsI nb.val lp.val x'.1.val x'.2.1.val ∧ x'.2.2.2.val ≠ 0 := by
  unfold mach_verify.segprod.produce_loop1.body at h
  by_cases hc : b < nb
  · rw [if_pos hc] at h
    have hbn : b.val < nb.val := hc
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, hiv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
    obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨co1, cl1, cb1⟩ := y
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    have hb1v : b1.val = b.val + 1 := by
      have := UScalar.add_equiv b 1#usize
      rw [hb1] at this
      simp at this
      omega
    refine ⟨?_, by show b1.val ≠ 0; omega⟩
    show CutsI nb.val lp.val co1.val cl1.val
    split at hy
    · rename_i hne
      have hne' : i ≠ mach_verify.segprod.NOPOS := by simpa using hne
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy
      swap
      · have e := Result.ok_injective hy
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact inv
      obtain ⟨pr, hpr, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨hblt, hset⟩ := vec_index_mut_ok hpr
      obtain ⟨a, back⟩ := pr
      dsimp only at hy hset
      obtain ⟨i1, hi1, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨i2, hi2, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨cl2, hcl2, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨i3, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨cb2, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      have e := Result.ok_injective hy
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have h1v := cast_u32_val hi1 (by omega)
      have h2v := cast_u32_val hi2 (by omega)
      have h12 : i1 = i2 := UScalar.eq_of_val_eq (h1v.trans h2v.symm)
      have hv := vec_push_ok hcl2
      refine ⟨fun l hl => ?_, fun l c hl hcn => ?_⟩
      · rw [hv] at hl
        rcases List.mem_append.mp hl with hl | hl
        · rcases inv.1 l hl with h0 | ⟨h1, h2, h3⟩
          · exact .inl h0
          · refine .inr ⟨h1, h2, ?_⟩
            rw [hset i1]
            by_cases hlb : b.val = l.val
            · rw [← hlb, List.getElem?_set_self hblt, UScalar.eq_of_val_eq (h1v.trans hlb)]
            · rw [List.getElem?_set_ne hlb]
              exact h3
        · rw [List.mem_singleton.mp hl]
          refine .inr ⟨by omega, ⟨i, ?_, hne'⟩, ?_⟩
          · rw [h2v, hiv]
            exact List.getElem?_eq_getElem hlt
          · rw [hset i1, h2v, List.getElem?_set_self hblt, h12]
      · rw [hset i1] at hl
        by_cases hlb : b.val = l
        · subst hlb
          have hlen : b.val < co.val.length := by
            have := (List.getElem?_eq_some_iff.mp hl).1
            simpa using this
          rw [List.getElem?_set_self hlen] at hl
          obtain rfl := Option.some.inj hl
          exact ⟨by rw [hv, h12]; simp, by omega, h1v⟩
        · rw [List.getElem?_set_ne hlb] at hl
          obtain ⟨m, h1, h2⟩ := inv.2 l c hl hcn
          exact ⟨by rw [hv]; exact List.mem_append_left _ m, h1, h2⟩
    · have e := Result.ok_injective hy
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact inv
  · rw [if_neg hc] at h
    cases Result.ok_injective h

/-- **The cuts loop** (`produce_loop1`) keeps `CutsI`. -/
theorem produce_loop1_cuts {nb b : Usize} {cuts : Slice (U32 × U32)} {lp : alloc.vec.Vec Usize}
    {co cl cb : alloc.vec.Vec U32} {y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (hnb : nb.val < 2 ^ 32) (inv : CutsI nb.val lp.val co.val cl.val) (hb0 : b.val ≠ 0)
    (h : mach_verify.segprod.produce_loop1 nb cuts lp co cl cb b = ok y) :
    CutsI nb.val lp.val y.1.val y.2.1.val := by
  unfold mach_verify.segprod.produce_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) =>
      mach_verify.segprod.produce_loop1.body nb cuts lp x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => CutsI nb.val lp.val x.1.val x.2.1.val ∧ x.2.2.2.val ≠ 0)
    (fun y => CutsI nb.val lp.val y.1.val y.2.1.val) ?_ ?_ (co, cl, cb, b) y ⟨inv, hb0⟩ h
  · rintro ⟨a1, a2, a3, a4⟩ x' ⟨ha, h0⟩ hs
    exact produce_loop1_body_cuts hnb ha h0 hs
  · rintro ⟨a1, a2, a3, a4⟩ y ⟨ha, -⟩ hs
    dsimp only at hs ha
    unfold mach_verify.segprod.produce_loop1.body at hs
    split at hs
    · obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨⟨_, _, _⟩, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      cases Result.ok_injective hs
    · have e := Result.ok_injective hs
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact ha

/-- `produce`'s copies of the cuts loop (one per path of its extraction) are the loop. -/
theorem produce_loop5_eq : mach_verify.segprod.produce_loop5 = mach_verify.segprod.produce_loop1 := by
  funext nb cuts lp co cl cb b
  unfold mach_verify.segprod.produce_loop5 mach_verify.segprod.produce_loop1
    mach_verify.segprod.produce_loop5.body mach_verify.segprod.produce_loop1.body
  rfl

theorem produce_loop9_eq : mach_verify.segprod.produce_loop9 = mach_verify.segprod.produce_loop1 := by
  funext nb cuts lp co cl cb b
  unfold mach_verify.segprod.produce_loop9 mach_verify.segprod.produce_loop1
    mach_verify.segprod.produce_loop9.body mach_verify.segprod.produce_loop1.body
  rfl

theorem produce_loop13_eq :
    mach_verify.segprod.produce_loop13 = mach_verify.segprod.produce_loop1 := by
  funext nb cuts lp co cl cb b
  unfold mach_verify.segprod.produce_loop13 mach_verify.segprod.produce_loop1
    mach_verify.segprod.produce_loop13.body mach_verify.segprod.produce_loop1.body
  rfl

/-- `resize` of an empty vector with `NONE` holds only `NONE`. -/
theorem resize_none {n : Usize} {v : alloc.vec.Vec U32}
    (h : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n
      opt_verify.seg.NONE = ok v) : ∀ x ∈ v.val, x = opt_verify.seg.NONE := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) n
    opt_verify.seg.NONE rfl
  rw [h] at spec
  have content : v.val = List.replicate n.val opt_verify.seg.NONE := by
    simpa [List.resize] using (WP.spec_ok v).mp spec
  intro x hx
  rw [content] at hx
  exact List.eq_of_mem_replicate hx

/-- `NONE` is the last `u32`. -/
theorem seg_none_u32 : (opt_verify.seg.NONE).val = 4294967295 := by
  simp [opt_verify.seg.NONE, core.num.U32.MAX, U32.rMax]

/-- **What `produce`'s label table is** (CALL-PROP-CHECK, P4): the scan's (`produce_loop0`) below `nl`, the entry
`produce` writes for block 0's label, with `nl` past every label of the function. -/
def ScanTab (mf : BeamcCore.Mach.mach.PhysMachFunction) (lp : List Usize) : Prop :=
  ∃ (nl n1 : Usize) (t0 : alloc.vec.Vec Usize) (y : alloc.vec.Vec Usize × Bool), mf.num_labels.val ≤ nl.val ∧ n1.val = nl.val + 1 ∧
    alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n1 mach_verify.segprod.NOPOS = ok t0 ∧
    mach_verify.segprod.produce_loop0 mf.num_labels mf.ops t0 true 0#usize = ok y ∧ y.2 = true ∧
    ∀ l, l < nl.val → lp[l]? = y.1.val[l]?

/-- **`produce`'s label table is its scan's** below `nl`. -/
theorem produce_scan_tab {mf : BeamcCore.Mach.mach.PhysMachFunction} {nb i nl n1 i3 : Usize}
    {lp0 : alloc.vec.Vec Usize} {y : alloc.vec.Vec Usize × Bool} {c1 l1 b1 : alloc.vec.Vec U32}
    {x : alloc.vec.Vec Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h1 : lift (UScalar.cast .Usize mf.num_labels) = ok i)
    (h2 : (if i > nb then ok (UScalar.cast .Usize mf.num_labels) else ok nb) = ok nl)
    (h3 : nl + 1#usize = ok n1)
    (h4 : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n1
      mach_verify.segprod.NOPOS = ok lp0)
    (h5 : mach_verify.segprod.produce_loop0 mf.num_labels mf.ops lp0 true 0#usize = ok y)
    (h6 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) y.1 0#usize = ok i3)
    (h7 : (if (i3 != mach_verify.segprod.NOPOS) = true then do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) c1 0#usize
        let i4 ← lift (UScalar.cast .U32 nl)
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) y.1 nl
        let i5 ← lift (UScalar.cast .U32 nl)
        let cut_labels3 ← alloc.vec.Vec.push l1 i5
        let cut_blocks2 ← alloc.vec.Vec.push b1 0#u32
        let label_pos3 := index_mut_back1 i3
        let cut_of3 := index_mut_back i4
        ok (label_pos3, cut_of3, cut_labels3, cut_blocks2)
      else ok (y.1, c1, l1, b1)) = ok x) (hok : y.2 = true) :
    ScanTab mf x.1.val := by
  have hiv : i.val = mf.num_labels.val := by
    simp only [lift] at h1
    rw [← Result.ok_injective h1]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hnl : mf.num_labels.val ≤ nl.val := by
    split at h2
    · rw [← Result.ok_injective h2]
      have : (UScalar.cast UScalarTy.Usize mf.num_labels).val = mf.num_labels.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      omega
    · rename_i hg
      rw [← Result.ok_injective h2]
      have : i.val ≤ nb.val := by scalar_tac
      omega
  have hn1 : n1.val = nl.val + 1 := by
    have := UScalar.add_equiv nl 1#usize
    rw [h3] at this
    simp at this
    omega
  refine ⟨nl, n1, lp0, y, hnl, hn1, h4, h5, hok, fun l hl => ?_⟩
  split at h7
  · obtain ⟨pr, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨a, f⟩ := pr
    dsimp only at h7
    obtain ⟨i4, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨pr2, hpr2, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨-, hset⟩ := vec_index_mut_ok hpr2
    obtain ⟨a2, f2⟩ := pr2
    dsimp only at h7 hset
    obtain ⟨i5, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cl3, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cb2, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    have e := Result.ok_injective h7
    subst e
    dsimp only
    rw [hset, List.getElem?_set_ne (by omega)]
  · have e := Result.ok_injective h7
    subst e
    rfl

/-- `produce`'s copies of the frame scan are one. -/
theorem produce_loop6_eq : mach_verify.segprod.produce_loop6 = mach_verify.segprod.produce_loop2 := by
  funext v fr i
  unfold mach_verify.segprod.produce_loop6 mach_verify.segprod.produce_loop2
    mach_verify.segprod.produce_loop6.body mach_verify.segprod.produce_loop2.body
  rfl

theorem produce_loop10_eq : mach_verify.segprod.produce_loop10 = mach_verify.segprod.produce_loop2 := by
  funext v fr i
  unfold mach_verify.segprod.produce_loop10 mach_verify.segprod.produce_loop2
    mach_verify.segprod.produce_loop10.body mach_verify.segprod.produce_loop2.body
  rfl

theorem produce_loop14_eq : mach_verify.segprod.produce_loop14 = mach_verify.segprod.produce_loop2 := by
  funext v fr i
  unfold mach_verify.segprod.produce_loop14 mach_verify.segprod.produce_loop2
    mach_verify.segprod.produce_loop14.body mach_verify.segprod.produce_loop2.body
  rfl

/-- **`produce`'s cut table** (`CutTab`), for a block count that fits a `u32` (a verified function's,
`VerifyBuildSegments`): the scan, the cuts loop, then block 0's label under the fresh id `nl`, the label count
or the block count. -/
theorem produce_cut_tab {mf : BeamcCore.Mach.mach.PhysMachFunction} {nb i nl n1 i3 : Usize}
    {cuts : Slice (U32 × U32)} {lp0 : alloc.vec.Vec Usize} {y0 : alloc.vec.Vec Usize × Bool} {co0 cl0 : alloc.vec.Vec U32}
    {y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {x : alloc.vec.Vec Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h0 : ¬ nb = 0#usize)
    (h1 : lift (UScalar.cast .Usize mf.num_labels) = ok i)
    (h2 : (if i > nb then ok (UScalar.cast .Usize mf.num_labels) else ok nb) = ok nl)
    (h3 : nl + 1#usize = ok n1)
    (h4 : alloc.vec.Vec.resize core.clone.CloneUsize (alloc.vec.Vec.new Usize) n1
      mach_verify.segprod.NOPOS = ok lp0)
    (h5 : mach_verify.segprod.produce_loop0 mf.num_labels mf.ops lp0 true 0#usize = ok y0)
    (hco : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) (alloc.vec.Vec.len y0.1)
      opt_verify.seg.NONE = ok co0)
    (hcl : alloc.vec.Vec.push (alloc.vec.Vec.new U32) 0#u32 = ok cl0)
    (hl1 : mach_verify.segprod.produce_loop1 nb cuts y0.1 co0 cl0 cl0 1#usize = ok y)
    (h6 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) y0.1 0#usize = ok i3)
    (h7 : (if (i3 != mach_verify.segprod.NOPOS) = true then do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) y.1 0#usize
        let i4 ← lift (UScalar.cast .U32 nl)
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) y0.1 nl
        let i5 ← lift (UScalar.cast .U32 nl)
        let cut_labels3 ← alloc.vec.Vec.push y.2.1 i5
        let cut_blocks2 ← alloc.vec.Vec.push y.2.2 0#u32
        let label_pos3 := index_mut_back1 i3
        let cut_of3 := index_mut_back i4
        ok (label_pos3, cut_of3, cut_labels3, cut_blocks2)
      else ok (y0.1, y.1, y.2.1, y.2.2)) = ok x)
    (hnb : nb.val < 2 ^ 32) :
    (nl.val = mf.num_labels.val ∨ nl.val = nb.val) ∧ CutTab mf nl.val x.1.val x.2.1.val x.2.2.1.val := by
  have hn0 : nb.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
  have hiv : i.val = mf.num_labels.val := by
    simp only [lift] at h1
    rw [← Result.ok_injective h1]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hnl32 : mf.num_labels.val < 2 ^ 32 := by
    have := mf.num_labels.hBounds
    simpa [UScalarTy.numBits] using this
  have hnl : (nl.val = mf.num_labels.val ∨ nl.val = nb.val) ∧ mf.num_labels.val ≤ nl.val ∧ nb.val ≤ nl.val ∧
      nl.val < 2 ^ 32 := by
    split at h2
    · rename_i hg
      have hg' : nb.val < i.val := hg
      rw [← Result.ok_injective h2]
      have : (UScalar.cast UScalarTy.Usize mf.num_labels).val = mf.num_labels.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      omega
    · rename_i hg
      have hg' : ¬ nb.val < i.val := hg
      rw [← Result.ok_injective h2]
      omega
  obtain ⟨hor, hn1, hn2, hn3⟩ := hnl
  refine ⟨hor, ?_⟩
  -- a cut label the loop pushed is its own cut
  have own : ∀ {l : U32}, l.val < nb.val → nl.val ≠ opt_verify.seg.NONE.val → l ≠ opt_verify.seg.NONE := by
    intro l h1 h2 e
    rw [e] at h1
    have hN := seg_none_u32
    omega
  have s0 : LPs mf.ops n1.val lp0 :=
    ⟨resize_len h4, fun l y hy hne => absurd ((resize_nopos h4) y (List.mem_of_getElem? hy)) hne⟩
  have s1 := (produce_loop0_lp s0 (resize_nopos h4) h5).1
  have c0 : CutsI nb.val y0.1.val co0.val cl0.val := by
    refine ⟨fun l hl => ?_, fun l c hl hc => ?_⟩
    · rw [vec_push_ok hcl] at hl
      left
      have hl' : l = 0#u32 := by simpa [alloc.vec.Vec.new] using hl
      rw [hl']
      rfl
    · exact absurd (resize_none hco c (List.mem_of_getElem? hl)) hc
  obtain ⟨p1, p2⟩ := produce_loop1_cuts hnb c0 (by simp) hl1
  obtain ⟨hlt0, hi3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h6
  have z0 : (0#usize : Usize).val = 0 := by simp
  split at h7
  · rename_i hne
    have hne' : i3 ≠ mach_verify.segprod.NOPOS := by simpa using hne
    obtain ⟨pr, hpr, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨hylt, hset1⟩ := vec_index_mut_ok hpr
    obtain ⟨a, f⟩ := pr
    dsimp only at h7 hset1
    obtain ⟨i4, hi4, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨pr2, hpr2, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨hnlt, hset⟩ := vec_index_mut_ok hpr2
    obtain ⟨a2, f2⟩ := pr2
    dsimp only at h7 hset
    obtain ⟨i5, hi5, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cl3, hcl3, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cb2, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    have e := Result.ok_injective h7
    subst e
    have h4v := cast_u32_val hi4 hn3
    have h5v := cast_u32_val hi5 hn3
    have h45 : i4 = i5 := UScalar.eq_of_val_eq (h4v.trans h5v.symm)
    have hv := vec_push_ok hcl3
    refine ⟨hn1, fun l hl hl0 => ?_, fun l c hl hc => ?_, fun hnn l hl hl0 x l' hx hop => ?_⟩
    · show ∃ (x : Usize) (l' : U32), (f2 i3).val[l.val]? = some x ∧ _
      change l ∈ cl3.val at hl
      rw [hset i3]
      rw [hv] at hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases p1 l hl with h | ⟨hlb, ⟨x, hx, hxn⟩, -⟩
        · exact absurd h hl0
        · obtain ⟨l', hl', he⟩ := s1.2 l.val x hx hxn
          exact ⟨x, l', by rw [List.getElem?_set_ne (by omega)]; exact hx, hl', .inl he⟩
      · rw [List.mem_singleton.mp hl]
        obtain ⟨l', hl', he⟩ := s1.2 0 i3 (by
          rw [hi3]; exact List.getElem?_eq_getElem hlt0) hne'
        exact ⟨i3, l', by rw [h5v]; exact List.getElem?_set_self hnlt, hl', .inr ⟨h5v, he⟩⟩
    · change (f i4).val[l]? = some c at hl
      show c ∈ cl3.val ∧ _
      rw [hset1 i4] at hl
      by_cases hlz : (0#usize : Usize).val = l
      · subst hlz
        have hlen : (0#usize : Usize).val < y.1.val.length := by
          have := (List.getElem?_eq_some_iff.mp hl).1
          simpa using this
        rw [List.getElem?_set_self hlen] at hl
        obtain rfl := Option.some.inj hl
        refine ⟨by rw [hv, h45]; simp, by omega, .inr ⟨h4v, z0⟩, ?_⟩
        show (f2 i3).val[(0#usize : Usize).val]? = (f2 i3).val[i4.val]?
        rw [hset i3, h4v, List.getElem?_set_self hnlt, List.getElem?_set_ne (by omega), hi3]
        exact List.getElem?_eq_getElem hlt0
      · rw [List.getElem?_set_ne hlz] at hl
        obtain ⟨m, q1, q2⟩ := p2 l c hl hc
        exact ⟨by rw [hv]; exact List.mem_append_left _ m, q1, .inl q2, by rw [q2]⟩
    · change l ∈ cl3.val at hl
      change (f2 i3).val[l.val]? = some x at hx
      show ∃ c, (f i4).val[l'.val]? = some c ∧ _
      rw [hset i3] at hx
      rw [hset1 i4]
      rw [hv] at hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases p1 l hl with h | ⟨hlb, ⟨x', hx', hxn⟩, hco'⟩
        · exact absurd h hl0
        · rw [List.getElem?_set_ne (by omega), hx'] at hx
          obtain rfl := Option.some.inj hx
          obtain ⟨l'', hl'', he⟩ := s1.2 l.val _ hx' hxn
          rw [hop] at hl''
          cases hl''
          refine ⟨l, ?_, own hlb hnn⟩
          rw [he, List.getElem?_set_ne (by omega)]
          exact hco'
      · rw [List.mem_singleton.mp hl, h5v, List.getElem?_set_self hnlt] at hx
        obtain rfl := Option.some.inj hx
        obtain ⟨l'', hl'', he⟩ := s1.2 0 _ (by
          rw [hi3]; exact List.getElem?_eq_getElem hlt0) hne'
        rw [hop] at hl''
        cases hl''
        refine ⟨i4, ?_, fun e => hnn (by rw [← h4v, e])⟩
        have hz := List.getElem?_set_self (a := i4) hylt
        rw [he]
        simpa using hz
  · have e := Result.ok_injective h7
    subst e
    refine ⟨hn1, fun l hl hl0 => ?_, fun l c hl hc => ?_, fun hnn l hl hl0 x l' hx hop => ?_⟩
    · rcases p1 l hl with h | ⟨-, ⟨x, hx, hxn⟩, -⟩
      · exact absurd h hl0
      · obtain ⟨l', hl', he⟩ := s1.2 l.val x hx hxn
        exact ⟨x, l', hx, hl', .inl he⟩
    · obtain ⟨m, q1, q2⟩ := p2 l c hl hc
      exact ⟨m, q1, .inl q2, by rw [q2]⟩
    · rcases p1 l hl with h | ⟨hlb, ⟨x', hx', hxn⟩, hco'⟩
      · exact absurd h hl0
      · obtain rfl := Option.some.inj (hx'.symm.trans hx)
        obtain ⟨l'', hl'', he⟩ := s1.2 l.val _ hx' hxn
        rw [hop] at hl''
        cases hl''
        exact ⟨l, by rw [he]; exact hco', own hlb hnn⟩

/-- A walk point: an op position and the stack offset there. -/
abbrev Pt := Nat × I64

/-- Where the call's op starts. -/
def Call.entry (c : Call mf sigs atoms) : Pt := (c.pos.val, c.sp)

/-- Where the walk goes on after the call: the next op (a step) or the `Goto` target. -/
def Call.exit (c : Call mf sigs atoms) : Option Pt :=
  match c.r with
  | .Ok (.Step _ _) => some (c.pos.val + 1, c.sp')
  | .Ok (.Goto q) => some (q.val, c.sp')
  | _ => none

/-- Where a `Jcc` call's branch goes on its `then` (label) or `else` (next op) arm. -/
def Call.armExit (c : Call mf sigs atoms) (th : Bool) : Option Pt :=
  match c.op with
  | .Jcc _ l => some (if th then labelAt c.pB l else c.pos.val + 1, c.sp)
  | _ => none

variable (mf sigs atoms p0) in
/-- **Absorbed ops**: from `x` the walk reaches `y` over calls that push no step and only move
the walk (`Goto`): a non-cut `Label`, a non-cut `Jmp`, a folded `Jcc` (T11), a `CallInd` (the end
of a resolver call); a T6 stub's `Jcc` pushes its steps first, so it is not absorbed. Only `Label` / `Jmp` are silent on the machine
(`AbsorbLJ`, `AbsorbS`); the others belong to the barrier's composite step. Each call reads the
function's real label table (`ok`, `LP`: the walk's table is `produce`'s scan), so a `Jmp`'s `q` is
where the machine jumps (`absorb_jmp_step`), and the segment's own tables and resolver record
(`CallOk`), so a folded `Jcc` is folded at every call of the segment there. The run stops where it arrives at a cut
`Label` (`nc`, `segprod.rs` `one_op`'s `Label`); its first op may be one, the walk's `start`. -/
inductive Absorb : Pt → Pt → Prop
  | refl (x : Pt) : Absorb x x
  | goto (c : Call mf sigs atoms) {x y : Pt} {q : Usize} (hx : c.entry = x)
      (hr : c.r = .Ok (.Goto q)) (np : c.pA.steps.val.length = c.pB.steps.val.length)
      (ok : CallOk p0 c)
      (nc : ∀ l, mf.ops.val[q.val]? = some (.Label l) → IsCut p0 l → y = (q.val, c.sp'))
      (rest : Absorb (q.val, c.sp') y) : Absorb x y

theorem Absorb.snoc {x y : Pt} (a : Absorb mf sigs atoms p0 x y) (c : Call mf sigs atoms) {q : Usize}
    (hy : c.entry = y) (hr : c.r = .Ok (.Goto q))
    (np : c.pA.steps.val.length = c.pB.steps.val.length) (ok : CallOk p0 c)
    (nc : x = y ∨ ∀ l, c.op = .Label l → ¬ IsCut p0 l) :
    Absorb mf sigs atoms p0 x (q.val, c.sp') := by
  have one : Absorb mf sigs atoms p0 y (q.val, c.sp') := .goto c hy hr np ok (fun _ _ _ => rfl) (.refl _)
  rcases nc with rfl | nc
  · exact one
  induction a with
  | refl x => exact one
  | goto c' hx hr' np' lp' nc' rest ih =>
    refine .goto c' hx hr' np' lp' (fun l hl hcut => ?_) (ih hy one)
    have e := hy.trans (nc' l hl hcut)
    have hp : c.pos.val = _ := congrArg Prod.fst e
    have hop := c.atOp
    rw [hp, hl] at hop
    exact absurd hcut (nc l (Option.some.inj hop).symm)

variable (mf) in
/-- **Where the walk goes on it is not at op 0**, the entry, or that op is a `Label`: every call leaves the walk at the
next op or at a label. -/
def Landed (pos : Nat) : Prop := pos = 0 → ∃ l, mf.ops.val[pos]? = some (.Label l)

theorem landed_succ (pos : Nat) : Landed mf (pos + 1) := fun h => absurd h (Nat.succ_ne_zero pos)

theorem nopos_ne_zero : mach_verify.segprod.NOPOS.val ≠ 0 := by
  have e : mach_verify.segprod.NOPOS.val = Usize.max := by
    unfold mach_verify.segprod.NOPOS
    first
      | (simp [core.num.Usize.MAX]; done)
      | (simp [core.num.Usize.MAX, UScalar.max_USize_eq]; done)
      | scalar_tac
  have : 0 < Usize.max := by scalar_tac
  omega

theorem landed_labelAt {p : mach_verify.segprod.Prod} (lab : LabOk mf p) (l : U32) : Landed mf (labelAt p l) := by
  intro h0
  rcases lab l with h | h
  · rw [h0] at h
    exact absurd h.symm nopos_ne_zero
  · exact h

theorem Call.landed_goto (c : Call mf sigs atoms) (lab : LabOk mf c.pB) {q : Usize} (hr : c.r = .Ok (.Goto q)) :
    Landed mf q.val := by
  rcases c.goto_next hr with e | ⟨l, e⟩ <;> rw [e]
  · exact landed_succ _
  · exact landed_labelAt lab l

variable (mf) in
/-- **A run from `x`, where a call left the walk, to `y` stops at `x`, if `x` is at a cut `Label`**: `Absorb`'s `nc`
says so of every op it goes over but the first, which may be the cut the walk started at. -/
def Stop (p0 : mach_verify.segprod.Prod) (x y : Pt) : Prop :=
  Landed mf x.1 ∧ ∀ l, mf.ops.val[x.1]? = some (.Label l) → IsCut p0 l → y = x

theorem Stop.refl {p0 : mach_verify.segprod.Prod} {x : Pt} (h : Landed mf x.1) : Stop mf p0 x x :=
  ⟨h, fun _ _ _ => rfl⟩

/-- **Past a call that is at no cut `Label`** the run did not start at one. -/
theorem Stop.past {p0 : mach_verify.segprod.Prod} {x : Pt} {c : Call mf sigs atoms} (h : Stop mf p0 x c.entry)
    (nc : ∀ l, c.op = .Label l → ¬ IsCut p0 l) (z : Pt) : Stop mf p0 x z := by
  refine ⟨h.1, fun l hl hcut => ?_⟩
  have hp : c.pos.val = x.1 := congrArg Prod.fst (h.2 l hl hcut)
  have hop := c.atOp
  rw [hp, hl] at hop
  exact absurd hcut (nc l (Option.some.inj hop).symm)

/-- Step `c'`'s call follows step `c`'s: the same call, or reached from where `c` leaves the walk, which stops there
if that is a cut `Label`. -/
abbrev Follows (p0 : mach_verify.segprod.Prod) (c c' : Call mf sigs atoms) : Prop :=
  c = c' ∨ ∃ e, c.exit = some e ∧ Absorb mf sigs atoms p0 e c'.entry ∧ Stop mf p0 e c'.entry

/-- An arm's call follows a branch's `Jcc` call on that arm. Only the `then` arm can stay in the same call: the cut
edge the `Jcc` pushed itself; `else` always leaves it, for the next op. -/
abbrev ArmFollows (p0 : mach_verify.segprod.Prod) (c : Call mf sigs atoms) (th : Bool)
    (c' : Call mf sigs atoms) : Prop :=
  (th = true ∧ c = c') ∨ ∃ e, c.armExit th = some e ∧ Absorb mf sigs atoms p0 e c'.entry ∧ Stop mf p0 e c'.entry

/-- Layer 2's origin with the call fixed. -/
inductive OriginAt (c : Call mf sigs atoms) (arF : XA) (j : Nat) (a : SymStep) : Prop
  | stepped {kind : StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
      (hr : c.r = .Ok (.Step kind ws)) (hj : j = c.pA.steps.val.length)
      (same : Same (fresh kind ws) a) (pre : Grows c.arA arF)
  | inCall (lo : c.pB.steps.val.length ≤ j) {b : SymStep}
      (hb : c.pA.steps.val[j]? = some b) (same : Same b a) (pre : Grows c.arA arF)

theorem OriginAt.origin {c : Call mf sigs atoms} {arF : XA} {j : Nat} {a : SymStep}
    (o : OriginAt c arF j a) : Origin mf sigs atoms arF j a := by
  cases o with
  | stepped hr hj same pre => exact .stepped c hr hj same pre
  | inCall lo hb same pre => exact .inCall c lo hb same pre

theorem OriginAt.mono {c : Call mf sigs atoms} {arF arF' : XA} {j : Nat} {a a' : SymStep}
    (o : OriginAt c arF j a) (s : Same a a') (g : Grows arF arF') : OriginAt c arF' j a' := by
  cases o with
  | stepped hr hj same pre => exact .stepped hr hj (same.trans s) (pre.trans g)
  | inCall lo hb same pre => exact .inCall lo hb (same.trans s) (pre.trans g)

/-- Step `a` (pushed by call `c`) links and branches to steps whose calls follow `c`'s. -/
abbrev LinkAt (p0 : mach_verify.segprod.Prod) (C : Nat → Option (Call mf sigs atoms))
    (c : Call mf sigs atoms) (a : SymStep) : Prop :=
  (a.next ≠ opt_verify.seg.NONE → ∃ c', C a.next.val = some c' ∧ Follows p0 c c') ∧
  (∀ cd th el, a.kind = .Branch cd th el →
    (th ≠ opt_verify.seg.NONE → ∃ c', C th.val = some c' ∧ ArmFollows p0 c true c') ∧
    (el ≠ opt_verify.seg.NONE → ∃ c', C el.val = some c' ∧ ArmFollows p0 c false c'))

/-- A link from a step of call `c` to step `i` enters another call at its first step. -/
def Ent (C : Nat → Option (Call mf sigs atoms)) (c : Call mf sigs atoms) (i : U32) : Prop :=
  ∀ c', C i.val = some c' → c' ≠ c → i.val = c'.pB.steps.val.length

/-- A link to step `i` enters its call at the call's first step, also from a step of the same call. -/
def First (C : Nat → Option (Call mf sigs atoms)) (i : U32) : Prop :=
  ∀ c', C i.val = some c' → i.val = c'.pB.steps.val.length

/-- `Ent` of step `a`'s `next` and of its branch's taken arm (a stub is pushed by the `Jcc` itself), `First` of its
other arm (every one is a task's first step). -/
abbrev EntAt (C : Nat → Option (Call mf sigs atoms)) (c : Call mf sigs atoms) (a : SymStep) : Prop :=
  (a.next ≠ opt_verify.seg.NONE → Ent C c a.next) ∧
  (∀ cd th el, a.kind = .Branch cd th el →
    (th ≠ opt_verify.seg.NONE → Ent C c th) ∧ (el ≠ opt_verify.seg.NONE → First C el))

/-- Step `j` of call `c` has a later step of `c`, one the call pushed itself or the walk right after it. -/
def Inner (c : Call mf sigs atoms) (j : Nat) : Prop :=
  j + 1 < c.pA.steps.val.length ∨ (j + 1 = c.pA.steps.val.length ∧ ∃ kind ws, c.r = .Ok (.Step kind ws))

/-- **A `Float` with a later step of its call links into its call** (a call's `Float`s go to its next step,
`RtStub.float_gc_pair`), and as the call itself linked it when the walk pushed nothing after the call. So does every
such step of a call that ended the walk (`Done`: a tail resolver call's `Barrier`). -/
def Stay (C : Nat → Option (Call mf sigs atoms)) (c : Call mf sigs atoms) (j : Nat) (a : SymStep) : Prop :=
  Inner c j → (a.kind = .Float ∨ c.r = .Ok .Done) → a.next ≠ opt_verify.seg.NONE → C a.next.val = some c ∧
    ((∀ kind ws, c.r ≠ .Ok (.Step kind ws)) → ∀ b, c.pA.steps.val[j]? = some b → a.next = b.next)

variable (mf sigs atoms) in
/-- **The steps' calls**: `C` assigns every step its call, against which the step has its origin
and its links. -/
structure Inv (p0 : mach_verify.segprod.Prod) (steps : List SymStep) (ar : XA)
    (C : Nat → Option (Call mf sigs atoms)) : Prop where
  out : ∀ j, steps.length ≤ j → C j = none
  get : ∀ j a, steps[j]? = some a → ∃ c, C j = some c ∧ OriginAt c ar j a ∧ LinkAt p0 C c a
  /-- Every call reads the function's real label table, `p0`'s register roles, cuts and frame, and
  the resolver record of its position. -/
  ok : ∀ j c, C j = some c → CallOk p0 c
  /-- A call is entered from another call's step at the first step it pushed only. -/
  ent : ∀ j a c, steps[j]? = some a → C j = some c → EntAt C c a
  /-- A `Float` inside its call links into it, as does any step inside a call that ended the walk. -/
  stay : ∀ j a c, steps[j]? = some a → C j = some c → Stay C c j a
  /-- A `Branch`'s non-`NONE` taken arm keeps its call's value, unless reset to a call's first step. -/
  arm_keep : ∀ j a c b cd th el cd' th' el', steps[j]? = some a → C j = some c →
    c.pA.steps.val[j]? = some b → b.kind = .Branch cd th el → a.kind = .Branch cd' th' el' →
    th' ≠ opt_verify.seg.NONE → th' = th ∨ (th = opt_verify.seg.NONE ∧ First C th')
  /-- Every step in a call's pushed span `[c.pB.len, c.pA.len)` belongs to `c`, when `j` is in that span. -/
  span : ∀ j c, C j = some c → c.pB.steps.val.length ≤ j → j < c.pA.steps.val.length →
    ∀ j', c.pB.steps.val.length ≤ j' → j' < c.pA.steps.val.length → C j' = some c
  /-- No step has the index `NONE` (`push_step`'s `MAX_STEPS`; SEG-SMALL). -/
  cap : steps.length ≤ opt_verify.seg.NONE.val

theorem Inv.nil (ar : XA) : Inv mf sigs atoms p0 [] ar (fun _ => none) :=
  ⟨fun _ _ => rfl, fun j a h => by simp at h, fun j c h => by simp at h,
    fun j a c h => by simp at h, fun j a c h => by simp at h,
    fun j a _ _ _ _ _ _ _ _ h => by simp at h, fun j c h => by simp at h, by simp⟩

/-- Every call reads the function's real label table and `p0`'s register roles, cuts and frame. -/
theorem Inv.lp {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) : ∀ j c, C j = some c → PB mf p0 c.pB :=
  fun j c h => (I.ok j c h).pb

theorem Inv.lt {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {c : Call mf sigs atoms} (h : C j = some c) :
    j < steps.length := by
  by_contra hc
  rw [I.out j (by omega)] at h
  cases h

/-- The segment's first step is the first one its call pushed (with `Inv.ent`: every call a walk
reaches is entered at its first step). -/
theorem Inv.at_zero {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {c : Call mf sigs atoms} (hc : C 0 = some c) :
    c.pB.steps.val.length = 0 := by
  obtain ⟨c', hc', o, -⟩ := I.get 0 _ (List.getElem?_eq_getElem (I.lt hc))
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped _ hj _ _ =>
    by_contra hne
    obtain ⟨b, hb, -⟩ := (one_op_ext c.eq).mono.get 0 _ (List.getElem?_eq_getElem (by omega))
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  | inCall lo _ _ _ => omega

theorem Inv.grow {steps : List SymStep} {ar ar' : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) (g : Grows ar ar') : Inv mf sigs atoms p0 steps ar' C := by
  refine ⟨I.out, fun j a h => ?_, I.ok, I.ent, I.stay, I.arm_keep, I.span, I.cap⟩
  obtain ⟨c, hc, o, l⟩ := I.get j a h
  exact ⟨c, hc, o.mono (Same.refl a) g, l⟩

theorem Inv.orig {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) : Orig mf sigs atoms steps ar := fun j a h => by
  obtain ⟨c, -, o, -⟩ := I.get j a h
  exact o.origin

/-- Extending the assignment: indices in `[lo, hi)` get call `c`. -/
def extC (C : Nat → Option (Call mf sigs atoms)) (lo hi : Nat) (c : Call mf sigs atoms) :
    Nat → Option (Call mf sigs atoms) :=
  fun j => if j < lo then C j else if j < hi then some c else none

theorem extC_old {C : Nat → Option (Call mf sigs atoms)} {lo hi j : Nat} {c c' : Call mf sigs atoms}
    (hj : j < lo) (h : C j = some c') : extC C lo hi c j = some c' := by
  simp [extC, hj, h]

theorem extC_new {C : Nat → Option (Call mf sigs atoms)} {lo hi j : Nat} {c : Call mf sigs atoms}
    (h1 : lo ≤ j) (h2 : j < hi) : extC C lo hi c j = some c := by
  simp [extC, show ¬ j < lo by omega, h2]

theorem extC_ok {C : Nat → Option (Call mf sigs atoms)} {lo hi : Nat} {c : Call mf sigs atoms}
    {p0 : mach_verify.segprod.Prod}
    (h : ∀ j c0, C j = some c0 → CallOk p0 c0) (hc : CallOk p0 c) :
    ∀ j c0, extC C lo hi c j = some c0 → CallOk p0 c0 := by
  intro j c0 hj
  unfold extC at hj
  split at hj
  · exact h j c0 hj
  · split at hj
    · cases hj; exact hc
    · cases hj

/-- `Stay` of an old step after a call. -/
theorem Stay.ext {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {lo hi j : Nat} {c c0 : Call mf sigs atoms} {a : SymStep}
    (hlo : steps.length ≤ lo) (h : Stay C c0 j a) : Stay (extC C lo hi c) c0 j a := by
  intro hi hk hne
  obtain ⟨h1, h2⟩ := h hi hk hne
  exact ⟨extC_old (by have := I.lt h1; omega) h1, h2⟩

theorem extC_out {C : Nat → Option (Call mf sigs atoms)} {lo hi j : Nat} {c : Call mf sigs atoms}
    (h1 : lo ≤ hi) (h2 : hi ≤ j) : extC C lo hi c j = none := by
  simp [extC, show ¬ j < lo by omega, show ¬ j < hi by omega]

/-- **The ends, against the steps' calls** (`Inv`'s table `C`): each end is of a pushed step, in
increasing order (so a step has at most one), and every call's ends are among the first ones, in
their order: a later call only appends. -/
structure EndsInv (C : Nat → Option (Call mf sigs atoms)) (steps : List SymStep)
    (ends : List (U32 × opt_verify.seg.SegEnd)) : Prop where
  lt : ∀ x ∈ ends, x.1.val < steps.length
  sorted : ends.Pairwise (fun a b => a.1.val < b.1.val)
  calls : ∀ j c, C j = some c → c.pA.ends.val <+: ends

/-- A producer step that only extends the state keeps `EndsInv`, for a table whose calls are old
ones or end where the new state's ends begin. -/
theorem EndsInv.step {p p' : Prod'} {C C' : Nat → Option (Call mf sigs atoms)}
    (en : EndsInv C p.steps.val p.ends.val) (e : Ext p p')
    (h : ∀ j c, C' j = some c → C j = some c ∨ c.pA.ends.val <+: p'.ends.val) :
    EndsInv C' p'.steps.val p'.ends.val := by
  obtain ⟨new, he, hb, hs⟩ := e.ends
  have hl := e.mono.length
  refine ⟨fun x hx => ?_, ?_, fun j c hj => ?_⟩
  · rw [he] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have := en.lt x hx; omega
    · exact (hb x hx).2
  · rw [he]
    refine List.pairwise_append.mpr ⟨en.sorted, hs, fun a ha b hb' => ?_⟩
    have := en.lt a ha
    have := (hb b hb').1
    show a.1.val < b.1.val
    omega
  · rcases h j c hj with h | h
    · refine (en.calls j c h).trans ?_
      rw [he]
      exact List.prefix_append _ _
    · exact h

/-- `EndsInv.step` for a table extended by one call. -/
theorem EndsInv.ext {p p' : Prod'} {C : Nat → Option (Call mf sigs atoms)}
    (en : EndsInv C p.steps.val p.ends.val) (e : Ext p p') {lo hi : Nat} {c : Call mf sigs atoms}
    (hc : c.pA.ends.val <+: p'.ends.val) :
    EndsInv (extC C lo hi c) p'.steps.val p'.ends.val := by
  refine en.step e fun j c0 hj => ?_
  unfold extC at hj
  split at hj
  · exact .inl hj
  · split at hj
    · cases hj; exact .inr hc
    · cases hj

/-- A link of an old step transfers to an extended assignment. -/
theorem LinkAt.ext {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {lo hi : Nat} (hlo : steps.length ≤ lo)
    {c c0 : Call mf sigs atoms} {a : SymStep} (l : LinkAt p0 C c0 a) :
    LinkAt p0 (extC C lo hi c) c0 a := by
  refine ⟨fun hn => ?_, fun cd th el hk => ⟨fun ht => ?_, fun he => ?_⟩⟩
  · obtain ⟨c', h, f⟩ := l.1 hn
    exact ⟨c', extC_old (by have := I.lt h; omega) h, f⟩
  · obtain ⟨c', h, f⟩ := (l.2 cd th el hk).1 ht
    exact ⟨c', extC_old (by have := I.lt h; omega) h, f⟩
  · obtain ⟨c', h, f⟩ := (l.2 cd th el hk).2 he
    exact ⟨c', extC_old (by have := I.lt h; omega) h, f⟩

/-- `Ent` of an assigned step transfers to an extended assignment. -/
theorem Ent.ext {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {lo hi : Nat} (hlo : steps.length ≤ lo)
    {c c0 c1 : Call mf sigs atoms} {i : U32} (h1 : C i.val = some c1) (e : Ent C c0 i) :
    Ent (extC C lo hi c) c0 i := by
  intro c' h hne
  rw [extC_old (by have := I.lt h1; omega) h1] at h
  cases h
  exact e _ h1 hne

/-- `First` of an assigned step transfers to an extended assignment. -/
theorem First.ext {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {lo hi : Nat} (hlo : steps.length ≤ lo)
    {c c1 : Call mf sigs atoms} {i : U32} (h1 : C i.val = some c1) (e : First C i) :
    First (extC C lo hi c) i := by
  intro c' h
  rw [extC_old (by have := I.lt h1; omega) h1] at h
  cases h
  exact e _ h1

/-- `EntAt` of an old step transfers to an extended assignment. -/
theorem EntAt.ext {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {lo hi : Nat} (hlo : steps.length ≤ lo)
    {c c0 : Call mf sigs atoms} {a : SymStep} (l : LinkAt p0 C c0 a) (e : EntAt C c0 a) :
    EntAt (extC C lo hi c) c0 a := by
  refine ⟨fun hn => ?_, fun cd th el hk => ⟨fun ht => ?_, fun he => ?_⟩⟩
  · obtain ⟨c', h, -⟩ := l.1 hn
    exact Ent.ext I hlo h (e.1 hn)
  · obtain ⟨c', h, -⟩ := (l.2 cd th el hk).1 ht
    exact Ent.ext I hlo h ((e.2 cd th el hk).1 ht)
  · obtain ⟨c', h, -⟩ := (l.2 cd th el hk).2 he
    exact First.ext I hlo h ((e.2 cd th el hk).2 he)

/-- **`Inv.ent` after a call**: a call links the pending step to its first step (`Good.old`);
its own steps link within the call. -/
theorem inv_call_ent (c : Call mf sigs atoms) {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 c.pB.steps.val c.arB C)
    (lk : Good c.pB c.first c.prev c.pA c.first') :
    ∀ j a c0, c.pA.steps.val[j]? = some a →
      extC C c.pB.steps.val.length c.pA.steps.val.length c j = some c0 →
      EntAt (extC C c.pB.steps.val.length c.pA.steps.val.length c) c0 a := by
  intro j a c0 ha hC
  by_cases hj : j < c.pB.steps.val.length
  · obtain ⟨a0, ha0⟩ : ∃ a0, c.pB.steps.val[j]? = some a0 :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨c1, hc1, -, l0⟩ := I.get j a0 ha0
    rw [extC_old hj hc1] at hC
    cases hC
    have e0 := EntAt.ext (c := c) (hi := c.pA.steps.val.length) I (le_refl _) l0
      (I.ent j a0 _ ha0 hc1)
    obtain ⟨b', hb', hk, hn⟩ := lk.old j a0 hj ha0
    rw [ha] at hb'
    cases hb'
    refine ⟨fun hne => ?_, fun cd th el hk' => e0.2 cd th el (hk ▸ hk')⟩
    rcases hn with hn | ⟨-, -, ht⟩
    · rw [hn] at hne ⊢
      exact e0.1 hne
    · intro c' h _
      rw [extC_new (by omega) (by omega)] at h
      cases h
      exact ht.1
  · have hlt : j < c.pA.steps.val.length := (List.getElem?_eq_some_iff.mp ha).1
    rw [extC_new (by omega) hlt] at hC
    cases hC
    obtain ⟨tn, ta⟩ := lk.new j a (by omega) ha
    have own : ∀ i : U32, c.pB.steps.val.length ≤ i.val → i.val < c.pA.steps.val.length →
        Ent (extC C c.pB.steps.val.length c.pA.steps.val.length c) c i := by
      intro i h1 h2 c' h hne
      rw [extC_new h1 h2] at h
      cases h
      exact absurd rfl hne
    refine ⟨fun hne => ?_, fun cd th el hk => ?_⟩
    · rcases tn with tn | ⟨t1, t2⟩
      · exact absurd tn hne
      · exact own _ t1 t2
    · rw [hk] at ta
      obtain ⟨tt, te⟩ := ta
      refine ⟨fun ht => ?_, fun he => ?_⟩
      · rcases tt with tt | ⟨t1, t2⟩
        · exact absurd tt ht
        · exact own _ t1 t2
      · exact absurd te he

set_option maxHeartbeats 1000000 in
/-- The resolver's own `CmpRI` changes nothing in the producer. -/
theorem one_op_goto_CmpRI_same {p p' : mach_verify.segprod.Prod} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r = .Ok (.Goto q) → p' = p := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
       intro q hq
       first
         | (cases hq; done)
         | rfl)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

/-- **A call that goes on after steps of its own leaves no `Float` pending**: it is a cold stub's `Jcc`, whose pending
step is its `Gc` (`RtStub.jcc_stub_float_gc`). -/
theorem goto_prev_kind (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q))
    (new : c.pB.steps.val.length < c.pA.steps.val.length) :
    ∀ a, c.pA.steps.val[c.prev'.val]? = some a → a.kind ≠ .Float := by
  have np : c.pA.steps = c.pB.steps → False := fun h => by rw [h] at new; omega
  have e := c.eq
  rcases goto_op c hr with ⟨l, hop⟩ | ⟨l, hop⟩ | ⟨cond, l, hop⟩ | ⟨reg, n, hop⟩ | ⟨reg, imm, hop⟩
  · rw [hr, hop] at e
    obtain ⟨-, -, ⟨hd, -⟩ | ⟨_, -, -, h⟩⟩ := BeamcProofs.RouteB.E2.one_op_label e
    · cases hd
    · exact (np (congrArg _ h)).elim
  · rw [hr, hop] at e
    obtain ⟨-, -, ⟨hd, -⟩ | ⟨_, -, -, -, -, h⟩⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
    · cases hd
    · exact (np (congrArg _ h)).elim
  · rw [hr, hop] at e
    obtain ⟨h1, -, -⟩ := one_op_jcc_pushed e new
    have h2 := h1
    unfold mach_verify.segprod.jcc at h2
    obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp h2
    cases o with
    | none => exact (np (congrArg _ (SegprodSound.jcc_goto h1 ho).2.1)).elim
    | some stub =>
      obtain ⟨_, -, -, sg, hsg, _, _, _, _, hk⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc ho h1
      intro a ha
      rw [hsg] at ha
      cases ha
      rw [hk]
      simp
  · rw [hr, hop] at e
    obtain ⟨-, -, h1⟩ := BeamcProofs.RouteB.E2.one_op_callInd e
    rcases call_ind_cases h1 with ⟨_, hx⟩ | ⟨_, hx⟩
    · cases congrArg Prod.fst hx
    · exact (np (congrArg (fun x => x.2.steps) hx)).elim
  · rw [hop] at e
    exact (np (congrArg _ (one_op_goto_CmpRI_same e q hr))).elim

/-- **`Inv.stay` after a call**: the pending step the call links is no `Float` inside its own call, nor one of a call
that ended the walk. -/
theorem inv_call_stay (c : Call mf sigs atoms) {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 c.pB.steps.val c.arB C)
    (lk : Good c.pB c.first c.prev c.pA c.first')
    (pl : c.prev ≠ opt_verify.seg.NONE → ∀ a c0, c.pB.steps.val[c.prev.val]? = some a →
      (a.kind = .Float ∨ c0.r = .Ok .Done) → C c.prev.val = some c0 → ¬ Inner c0 c.prev.val) :
    ∀ j a c0, c.pA.steps.val[j]? = some a →
      extC C c.pB.steps.val.length c.pA.steps.val.length c j = some c0 →
      Stay (extC C c.pB.steps.val.length c.pA.steps.val.length c) c0 j a := by
  intro j a c0 ha hC
  by_cases hj : j < c.pB.steps.val.length
  · have ha0 : c.pB.steps.val[j]? = some c.pB.steps.val[j] := List.getElem?_eq_getElem hj
    obtain ⟨c1, hc1, -⟩ := I.get j _ ha0
    rw [extC_old hj hc1] at hC
    cases hC
    refine Stay.ext I (le_refl _) fun hin hk hne => ?_
    obtain ⟨b, hb, hkb, hn⟩ := lk.old j _ hj ha0
    rw [ha] at hb
    cases hb
    have hk0 := hk.imp_left fun h => hkb.symm.trans h
    rcases hn with hn | ⟨hjv, hpn, -, -⟩
    · rw [hn] at hne ⊢
      exact I.stay j _ _ ha0 hc1 hin hk0 hne
    · subst hjv
      exact absurd hin (pl hpn _ _ ha0 hk0 hc1)
  · have hlt := (List.getElem?_eq_some_iff.mp ha).1
    rw [extC_new (by omega) hlt] at hC
    cases hC
    intro _ _ hne
    refine ⟨?_, fun _ b hb => by rw [ha] at hb; cases hb; rfl⟩
    rcases (lk.new j a (by omega) ha).1 with h | ⟨h1, h2⟩
    · exact absurd h hne
    · exact extC_new h1 h2

/-- **After a call**: its new steps are assigned to it. The pending step `prev` (if the call
linked it) must be followed by the call. -/
theorem inv_call (c : Call mf sigs atoms) {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 c.pB.steps.val c.arB C)
    (lk : Good c.pB c.first c.prev c.pA c.first')
    (pend : c.prev ≠ opt_verify.seg.NONE → c.prev.val < c.pB.steps.val.length →
      ∃ c0, C c.prev.val = some c0 ∧ Follows p0 c0 c) (hok : CallOk p0 c)
    (pl : c.prev ≠ opt_verify.seg.NONE → ∀ a c0, c.pB.steps.val[c.prev.val]? = some a →
      (a.kind = .Float ∨ c0.r = .Ok .Done) → C c.prev.val = some c0 → ¬ Inner c0 c.prev.val) :
    Inv mf sigs atoms p0 c.pA.steps.val c.arA
      (extC C c.pB.steps.val.length c.pA.steps.val.length c) := by
  have hext := one_op_ext c.eq
  have hgr := one_op_grows c.eq
  refine ⟨fun j hj => extC_out lk.len hj, fun j a ha => ?_, extC_ok I.ok hok,
    inv_call_ent c I lk, inv_call_stay c I lk pl, fun j a c0 b cd th el cd' th' el' ha hC hb hkb hka hne => by
      by_cases hj : j < c.pB.steps.val.length
      · have ha0 : c.pB.steps.val[j]? = some c.pB.steps.val[j] := List.getElem?_eq_getElem hj
        obtain ⟨c1, hc1, -, l0⟩ := I.get j _ ha0
        rw [extC_old hj hc1] at hC
        cases hC
        obtain ⟨b', hb', hk, -⟩ := lk.old j _ hj ha0
        rw [ha] at hb'
        cases hb'
        rcases I.arm_keep j _ _ b cd th el cd' th' el' ha0 hc1 hb hkb (hk.symm.trans hka) hne with h | ⟨htn, h⟩
        · exact .inl h
        · refine .inr ⟨htn, fun c' hc' => ?_⟩
          obtain ⟨c2, hc2, -⟩ := (l0.2 cd' th' el' (hk.symm.trans hka)).1 hne
          have hlt := I.lt hc2
          rw [extC_old hlt hc2] at hc'
          cases hc'
          exact h c' hc2
      · have hlt : j < c.pA.steps.val.length := (List.getElem?_eq_some_iff.mp ha).1
        rw [extC_new (by omega) hlt] at hC
        cases hC
        rw [ha] at hb; cases hb
        rw [hka] at hkb; cases hkb
        exact .inl rfl,
    fun j c0 hC hjl hjh j' hlo hhi => by
      by_cases hj : j < c.pB.steps.val.length
      · have ha0 : c.pB.steps.val[j]? = some c.pB.steps.val[j] := List.getElem?_eq_getElem hj
        obtain ⟨c1, hc1, -, -⟩ := I.get j _ ha0
        rw [extC_old hj hc1] at hC
        cases hC
        have hc' := I.span j c0 hc1 hjl hjh j' hlo hhi
        exact extC_old (I.lt hc') hc'
      · have hlt : j < c.pA.steps.val.length := by
          by_contra hge
          simp [extC, hj, hge] at hC
        rw [extC_new (by omega) hlt] at hC
        cases hC
        exact extC_new hlo hhi,
    lk.cap I.cap⟩
  by_cases hj : j < c.pB.steps.val.length
  · obtain ⟨a0, ha0⟩ : ∃ a0, c.pB.steps.val[j]? = some a0 :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨c0, hc0, o0, l0⟩ := I.get j a0 ha0
    obtain ⟨b, hb, sb⟩ := hext.mono.get j a0 ha0
    rw [ha] at hb
    cases hb
    obtain ⟨b', hb', hk, hn⟩ := lk.old j a0 hj ha0
    rw [ha] at hb'
    cases hb'
    refine ⟨c0, extC_old hj hc0, o0.mono sb hgr, ?_, fun cd th el hk' => ?_⟩
    · intro hne
      rcases hn with hn | ⟨hjv, hpn, t1, t2⟩
      · rw [hn] at hne ⊢
        exact (l0.ext I (le_refl _)).1 hne
      · obtain ⟨c0', hc0', f⟩ := pend hpn (by omega)
        rw [← hjv, hc0] at hc0'
        cases hc0'
        exact ⟨c, extC_new (by omega) (by omega), f⟩
    · rw [hk] at hk'
      exact (l0.ext I (le_refl _)).2 cd th el hk'
  · have hlt : j < c.pA.steps.val.length := (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨tn, ta⟩ := lk.new j a (by omega) ha
    refine ⟨c, extC_new (by omega) hlt, .inCall (by omega) ha (Same.refl a) (Grows.refl _), ?_, ?_⟩
    · intro hne
      rcases tn with tn | ⟨t1, t2⟩
      · exact absurd tn hne
      · exact ⟨c, extC_new t1 t2, .inl rfl⟩
    · intro cd th el hk
      rw [hk] at ta
      obtain ⟨tt, te⟩ := ta
      refine ⟨fun ht => ?_, fun he => ?_⟩
      · rcases tt with tt | ⟨t1, t2⟩
        · exact absurd tt ht
        · exact ⟨c, extC_new t1 t2, .inl ⟨rfl, rfl⟩⟩
      · exact absurd te he

/-- **The walk's push** after a call that returned `Step kind ws`: the fresh step is the call's. -/
theorem inv_push (c : Call mf sigs atoms) {C : Nat → Option (Call mf sigs atoms)}
    {kind : StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (I : Inv mf sigs atoms p0 c.pA.steps.val c.arA C) (hr : c.r = .Ok (.Step kind ws))
    (hb : Bare kind) {p2 : Prod'}
    (hs : p2.steps.val = c.pA.steps.val ++ [fresh kind ws]) (hok : CallOk p0 c)
    (hcap : c.pA.steps.val.length < opt_verify.seg.NONE.val) :
    Inv mf sigs atoms p0 p2.steps.val c.arA
      (extC C c.pA.steps.val.length (c.pA.steps.val.length + 1) c) := by
  refine ⟨fun j hj => extC_out (by omega) (by rw [hs] at hj; simpa using hj), fun j a ha => ?_,
    extC_ok I.ok hok, fun j a c0 ha hC => ?_,
    fun j a c0 ha hC => by
      by_cases hj : j < c.pA.steps.val.length
      · rw [hs, List.getElem?_append_left hj] at ha
        obtain ⟨c1, hc1, -⟩ := I.get j a ha
        rw [extC_old hj hc1] at hC
        cases hC
        exact Stay.ext I (le_refl _) (I.stay j a _ ha hc1)
      · intro _ _ hne
        have hlt := (List.getElem?_eq_some_iff.mp ha).1
        rw [hs] at hlt
        simp only [List.length_append, List.length_cons, List.length_nil] at hlt
        obtain rfl : j = c.pA.steps.val.length := by omega
        rw [hs, List.getElem?_append_right (le_refl _)] at ha
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        exact absurd rfl hne,
    fun j a c0 b cd th el cd' th' el' ha hC hb hkb hka hne => by
      by_cases hj : j < c.pA.steps.val.length
      · rw [hs, List.getElem?_append_left hj] at ha
        obtain ⟨c1, hc1, -, l0⟩ := I.get j a ha
        rw [extC_old hj hc1] at hC
        cases hC
        rcases I.arm_keep j a _ b cd th el cd' th' el' ha hc1 hb hkb hka hne with h | ⟨htn, h⟩
        · exact .inl h
        · exact .inr ⟨htn, fun c' hc' => by
            obtain ⟨c2, hc2, -⟩ := (l0.2 cd' th' el' hka).1 hne
            have hlt := I.lt hc2
            rw [extC_old hlt hc2] at hc'
            cases hc'
            exact h c' hc2⟩
      · have hj2 : j = c.pA.steps.val.length := by
          have := (List.getElem?_eq_some_iff.mp ha).1
          rw [hs] at this; simp at this; omega
        subst hj2
        rw [hs] at ha; simp at ha; subst ha
        simp only [fresh] at hka
        subst hka
        exact absurd hb.1 hne,
    fun j c0 hC hjl hjh j' hlo hhi => by
      by_cases hj : j < c.pA.steps.val.length
      · have ha0 : c.pA.steps.val[j]? = some c.pA.steps.val[j] := List.getElem?_eq_getElem hj
        obtain ⟨c1, hc1, -, -⟩ := I.get j _ ha0
        rw [extC_old hj hc1] at hC
        cases hC
        have hc' := I.span j c0 hc1 hjl hjh j' hlo hhi
        exact extC_old (I.lt hc') hc'
      · have hlt : j = c.pA.steps.val.length := by
          by_contra hne'
          simp [extC, hj, show ¬ j < c.pA.steps.val.length + 1 by omega] at hC
        rw [extC_new (by omega) (by omega)] at hC
        cases hC
        omega,
    by rw [hs]; simpa using hcap⟩
  rotate_left
  · by_cases hj : j < c.pA.steps.val.length
    · rw [hs, List.getElem?_append_left hj] at ha
      obtain ⟨c1, hc1, -, l0⟩ := I.get j a ha
      rw [extC_old hj hc1] at hC
      cases hC
      exact EntAt.ext I (le_refl _) l0 (I.ent j a _ ha hc1)
    · have hj2 : j = c.pA.steps.val.length := by
        have := (List.getElem?_eq_some_iff.mp ha).1
        rw [hs] at this; simp at this; omega
      subst hj2
      rw [hs] at ha
      simp at ha
      subst ha
      refine ⟨fun hn => absurd rfl hn, fun cd th el hk => ?_⟩
      simp only [fresh] at hk
      subst hk
      obtain ⟨e1, e2⟩ := hb
      exact ⟨fun h => absurd e1 h, fun h => absurd e2 h⟩
  by_cases hj : j < c.pA.steps.val.length
  · rw [hs, List.getElem?_append_left hj] at ha
    obtain ⟨c0, hc0, o0, l0⟩ := I.get j a ha
    exact ⟨c0, extC_old hj hc0, o0, l0.ext I (le_refl _)⟩
  · have hj2 : j = c.pA.steps.val.length := by
      have := (List.getElem?_eq_some_iff.mp ha).1
      rw [hs] at this; simp at this; omega
    subst hj2
    rw [hs] at ha
    simp at ha
    subst ha
    refine ⟨c, extC_new (le_refl _) (by omega), .stepped hr rfl (Same.refl _) (Grows.refl _),
      fun hn => absurd rfl hn, fun cd th el hk => ?_⟩
    simp only [fresh] at hk
    subst hk
    obtain ⟨e1, e2⟩ := hb
    exact ⟨fun h => absurd e1 h, fun h => absurd e2 h⟩

/-- **`link`** of a step to one whose call follows its own. -/
theorem inv_link {p p' : Prod'} {ar : XA} {C : Nat → Option (Call mf sigs atoms)} {f f' v i : U32}
    (I : Inv mf sigs atoms p0 p.steps.val ar C)
    (h : mach_verify.segprod.link p f v i = ok (p', f'))
    (fol : v ≠ opt_verify.seg.NONE → v.val < p.steps.val.length →
      ∃ c0 c1, C v.val = some c0 ∧ C i.val = some c1 ∧ Follows p0 c0 c1 ∧ Ent C c0 i)
    (st : ∀ a c0, v ≠ opt_verify.seg.NONE → p.steps.val[v.val]? = some a →
      (a.kind = .Float ∨ c0.r = .Ok .Done) → C v.val = some c0 → Inner c0 v.val →
      C i.val = some c0 ∧ ∃ kind ws, c0.r = .Ok (.Step kind ws)) :
    Inv mf sigs atoms p0 p'.steps.val ar C := by
  obtain ⟨-, -, -, hn, hs⟩ := link_ok h
  by_cases hp : v = opt_verify.seg.NONE
  · rw [hn hp]; exact I
  · obtain ⟨hlt, e⟩ := hs hp
    rw [e]
    refine ⟨fun j hj => I.out j (by simpa using hj), fun j a ha => ?_, I.ok,
      fun j a c0 ha hC => ?_, fun j a c0 ha hC => by
        by_cases hjv : j = v.val
        · subst hjv
          rw [List.getElem?_set_self hlt] at ha
          cases ha
          intro hin hk _
          obtain ⟨h1, kd, ws, h2⟩ := st _ c0 hp (List.getElem?_eq_getElem hlt) hk hC hin
          exact ⟨h1, fun hn => absurd h2 (hn kd ws)⟩
        · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
          exact I.stay j a c0 ha hC,
      fun j a c0 b cd th el cd' th' el' ha hC hb hkb hka hne => by
        by_cases hjv : j = v.val
        · subst hjv
          rw [List.getElem?_set_self hlt] at ha
          cases ha
          exact I.arm_keep v.val _ c0 b cd th el cd' th' el' (List.getElem?_eq_getElem hlt) hC hb hkb hka hne
        · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
          exact I.arm_keep j a c0 b cd th el cd' th' el' ha hC hb hkb hka hne,
      I.span,
      by simpa using I.cap⟩
    rotate_left
    · by_cases hjv : j = v.val
      · subst hjv
        rw [List.getElem?_set_self hlt] at ha
        cases ha
        have e0 := I.ent v.val _ _ (List.getElem?_eq_getElem hlt) hC
        refine ⟨fun _ => ?_, e0.2⟩
        obtain ⟨c0', c1, h0, -, -, en⟩ := fol hp hlt
        rw [hC] at h0
        cases h0
        exact en
      · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
        exact I.ent j a c0 ha hC
    by_cases hjv : j = v.val
    · subst hjv
      rw [List.getElem?_set_self hlt] at ha
      cases ha
      obtain ⟨c0, hc0, o0, l0⟩ := I.get v.val _ (List.getElem?_eq_getElem hlt)
      refine ⟨c0, hc0, o0.mono ⟨rfl, rfl, rfl, rfl⟩ (Grows.refl _), fun _ => ?_, l0.2⟩
      obtain ⟨c0', c1, h0, h1, fo, -⟩ := fol hp hlt
      rw [hc0] at h0
      cases h0
      exact ⟨c1, h1, fo⟩
    · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
      exact I.get j a ha

/-! ### `set_arm` and the task stack -/

/-- **`set_arm`** rewrites at most branch `b`'s arm. -/
theorem set_arm_ok {p p' : Prod'} {b : U32} {th : Bool} {tgt : U32}
    (h : mach_verify.segprod.set_arm p b th tgt = ok p') :
    p'.steps = p.steps ∨ ∃ (hlt : b.val < p.steps.val.length) (cond t e : U32),
      p.steps.val[b.val].kind = .Branch cond t e ∧
      p'.steps.val = p.steps.val.set b.val
        { p.steps.val[b.val] with kind := .Branch cond (if th then tgt else t) (if th then e else tgt) } := by
  unfold mach_verify.segprod.set_arm at h
  obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = b.val := by
    simp only [lift] at hi
    rw [← Result.ok_injective hi]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨ss, hss, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨hlt, hssv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
  obtain ⟨k, hk, h3⟩ := (bind_eq_ok _ _ _).mp h2
  clear h h1 h2
  rcases k with _ | _ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨cond, t, e⟩ | _ | _
  case Branch =>
    have hkind := kind_clone_branch hk
    simp only at h3
    obtain ⟨⟨i1, i2⟩, hii, h4⟩ := (bind_eq_ok _ _ _).mp h3
    obtain ⟨i3, hi3, h5⟩ := (bind_eq_ok _ _ _).mp h4
    have hi3v : i3 = i := by
      simp only [lift] at hi hi3
      rw [← Result.ok_injective hi, ← Result.ok_injective hi3]
    subst hi3v
    obtain ⟨⟨ss1, back⟩, hidx, h6⟩ := (bind_eq_ok _ _ _).mp h5
    obtain ⟨hlt', hss1, hset⟩ := index_mut_elem hidx
    have e6 := Result.ok_injective h6
    subst e6
    have hb : b.val < p.steps.val.length := hiv ▸ hlt
    have hk2 : p.steps.val[b.val].kind = .Branch cond t e := by
      have : ss = p.steps.val[b.val] := by rw [hssv]; simp [hiv]
      rw [← this, hkind]
    have hii' : i1 = (if th then tgt else t) ∧ i2 = (if th then e else tgt) := by
      cases th
      · simp only [Bool.false_eq_true, ↓reduceIte] at hii ⊢
        have := Result.ok_injective hii
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1.symm, this.2.symm⟩
      · simp only [↓reduceIte] at hii ⊢
        have := Result.ok_injective hii
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hii'
    refine .inr ⟨hb, cond, t, e, hk2, ?_⟩
    show (back _).val = _
    rw [hset, hiv]
    have : ss1 = p.steps.val[b.val] := by rw [hss1]; simp [hiv]
    rw [this]
  all_goals
    simp only at h3
    have e := Result.ok_injective h3
    subst e
    exact .inl rfl

/-- **`set_arm`** of an arm whose call follows the branch's `Jcc` on that arm. -/
theorem inv_setArm {p p' : Prod'} {ar : XA} {C : Nat → Option (Call mf sigs atoms)} {b : U32}
    {th : Bool} {tgt : U32}
    (I : Inv mf sigs atoms p0 p.steps.val ar C) (h : mach_verify.segprod.set_arm p b th tgt = ok p')
    (armN : ∀ c0 b' cd th' el', th = true → C b.val = some c0 → c0.pA.steps.val[b.val]? = some b' →
      b'.kind = .Branch cd th' el' → th' = opt_verify.seg.NONE)
    (fol : tgt ≠ opt_verify.seg.NONE →
      ∃ c0 c1, C b.val = some c0 ∧ C tgt.val = some c1 ∧ ArmFollows p0 c0 th c1 ∧ First C tgt) :
    Inv mf sigs atoms p0 p'.steps.val ar C := by
  rcases set_arm_ok h with e | ⟨hlt, cond, t, e0, hk, hs⟩
  · rw [e]; exact I
  · rw [hs]
    refine ⟨fun j hj => I.out j (by simpa using hj), fun j a ha => ?_, I.ok,
      fun j a c0 ha hC => ?_, fun j a c0 ha hC => by
        by_cases hjv : j = b.val
        · subst hjv
          rw [List.getElem?_set_self hlt] at ha
          cases ha
          intro hin hk' hne
          rcases hk' with hk' | hd
          · exact absurd hk' (by simp)
          · have h := I.stay b.val _ c0 (List.getElem?_eq_getElem hlt) hC hin (.inr hd) hne
            exact h
        · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
          exact I.stay j a c0 ha hC,
      fun j a c0 b' cd th' el' cd'' th'' el'' ha hC hb' hkb' hka' hne => by
        by_cases hjv : j = b.val
        · subst hjv
          rw [List.getElem?_set_self hlt] at ha
          cases ha
          cases th
          · simp only [Bool.false_eq_true, ↓reduceIte] at hka'
            simp only [opt_verify.seg.StepKind.Branch.injEq] at hka'
            obtain ⟨rfl, rfl, rfl⟩ := hka'
            exact I.arm_keep b.val _ c0 b' cd th' el' cond t e0 (List.getElem?_eq_getElem hlt) hC hb' hkb' hk hne
          · simp only [↓reduceIte] at hka'
            simp only [opt_verify.seg.StepKind.Branch.injEq] at hka'
            obtain ⟨rfl, rfl, rfl⟩ := hka'
            obtain ⟨_, _, _, -, -, en⟩ := fol hne
            exact .inr ⟨armN c0 b' cd th' el' rfl hC hb' hkb', en⟩
        · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
          exact I.arm_keep j a c0 b' cd th' el' cd'' th'' el'' ha hC hb' hkb' hka' hne,
      I.span,
      by simpa using I.cap⟩
    rotate_left
    · by_cases hjv : j = b.val
      · subst hjv
        rw [List.getElem?_set_self hlt] at ha
        cases ha
        have en0 := I.ent b.val _ _ (List.getElem?_eq_getElem hlt) hC
        have en2 := en0.2 cond t e0 hk
        refine ⟨en0.1, fun cd th' el' hk' => ?_⟩
        simp only [opt_verify.seg.StepKind.Branch.injEq] at hk'
        obtain ⟨rfl, rfl, rfl⟩ := hk'
        have en' : tgt ≠ opt_verify.seg.NONE → First C tgt := by
          intro hne
          obtain ⟨c0', c1, h0, -, -, en⟩ := fol hne
          rw [hC] at h0
          cases h0
          exact en
        cases th
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨en2.1, en'⟩
        · simp only [↓reduceIte]
          exact ⟨fun hne c' h _ => en' hne c' h, en2.2⟩
      · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
        exact I.ent j a c0 ha hC
    by_cases hjv : j = b.val
    · subst hjv
      rw [List.getElem?_set_self hlt] at ha
      cases ha
      obtain ⟨c0, hc0, o0, l0⟩ := I.get b.val _ (List.getElem?_eq_getElem hlt)
      have l2 := l0.2 cond t e0 hk
      refine ⟨c0, hc0, o0.mono ⟨?_, rfl, rfl, rfl⟩ (Grows.refl _), l0.1, fun cd th' el' hk' => ?_⟩
      · show skel _ = skel (opt_verify.seg.StepKind.Branch _ _ _)
        rw [hk]; rfl
      · simp only [opt_verify.seg.StepKind.Branch.injEq] at hk'
        obtain ⟨rfl, rfl, rfl⟩ := hk'
        have fol' : tgt ≠ opt_verify.seg.NONE → ∃ c1, C tgt.val = some c1 ∧ ArmFollows p0 c0 th c1 := by
          intro hne
          obtain ⟨c0', c1, h0, h1, f, -⟩ := fol hne
          rw [hc0] at h0
          cases h0
          exact ⟨c1, h1, f⟩
        cases th
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨l2.1, fol'⟩
        · simp only [↓reduceIte]
          exact ⟨fol', l2.2⟩
    · rw [List.getElem?_set_ne (Ne.symm hjv)] at ha
      exact I.get j a ha

theorem task_clone (t : mach_verify.segprod.Task) :
    mach_verify.segprod.Task.Insts.CoreCloneClone.clone t = ok t := by
  simp only [mach_verify.segprod.Task.Insts.CoreCloneClone.clone, lift,
    core.clone.impls.CloneUsize.clone, core.clone.impls.CloneI64.clone,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, bind_ok]
  rw [clone_vec_id _ _ (fun _ => rfl), bind_ok]

/-- The stack reload puts the walk's tasks above `top`. -/
theorem stack_loop {stack stack' sub : alloc.vec.Vec mach_verify.segprod.Task} {top top' j : Usize}
    (h : mach_verify.segprod.run_tasks_loop0_loop0 stack top sub j = ok (stack', top'))
    (hj : j.val ≤ sub.val.length) (ht : top.val ≤ stack.val.length) :
    top'.val ≤ stack'.val.length ∧ ∀ k t, k < top'.val → stack'.val[k]? = some t →
      (k < top.val ∧ stack.val[k]? = some t) ∨ t ∈ sub.val := by
  unfold mach_verify.segprod.run_tasks_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun x => mach_verify.segprod.run_tasks_loop0_loop0.body sub x.1 x.2.1 x.2.2)
    (fun x => x.2.2.val ≤ sub.val.length ∧ x.2.1.val ≤ x.1.val.length ∧
      ∀ k t, k < x.2.1.val → x.1.val[k]? = some t →
        (k < top.val ∧ stack.val[k]? = some t) ∨ t ∈ sub.val)
    (fun y => y.2.val ≤ y.1.val.length ∧ ∀ k t, k < y.2.val → y.1.val[k]? = some t →
        (k < top.val ∧ stack.val[k]? = some t) ∨ t ∈ sub.val)
    ?_ ?_ (stack, top, j) (stack', top') ⟨hj, ht, fun k t hk h => .inl ⟨hk, h⟩⟩ h
  · intro x x' ⟨xj, xt, xk⟩ hb
    obtain ⟨s, tp, jj⟩ := x
    simp only at xj xt xk hb
    unfold mach_verify.segprod.run_tasks_loop0_loop0.body at hb
    by_cases c : jj > 0#usize
    · rw [if_pos c] at hb
      obtain ⟨j1, hj1, h1⟩ := (bind_eq_ok _ _ _).mp hb
      have hj1v : j1.val = jj.val - 1 := by
        have := UScalar.sub_equiv jj 1#usize
        rw [hj1] at this; simp at this; omega
      have c' : 0 < jj.val := by simpa using c
      obtain ⟨s1, hs1, h2⟩ := (bind_eq_ok _ _ _).mp h1
      obtain ⟨tp1, htp1, h3⟩ := (bind_eq_ok _ _ _).mp h2
      have htp1v : tp1.val = tp.val + 1 := by
        have := UScalar.add_equiv tp 1#usize
        rw [htp1] at this; simp at this; omega
      have e := Result.ok_injective h3
      simp only [ControlFlow.cont.injEq] at e
      subst e
      -- the task written at `tp` is `sub[j1]`
      have key : ∃ t, t ∈ sub.val ∧ s1.val = (if tp.val < s.val.length then s.val.set tp.val t
          else s.val ++ [t]) := by
        split at hs1
        · rename_i hlt
          obtain ⟨t0, ht0, hs2⟩ := (bind_eq_ok _ _ _).mp hs1
          obtain ⟨hlt0, ht0v⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht0
          rw [task_clone] at hs2
          simp only [bind_ok] at hs2
          obtain ⟨⟨u, back⟩, hidx, hs3⟩ := (bind_eq_ok _ _ _).mp hs2
          obtain ⟨-, -, hset⟩ := index_mut_elem hidx
          refine ⟨t0, by rw [ht0v]; exact List.getElem_mem _, ?_⟩
          rw [← Result.ok_injective hs3, hset, if_pos (by simpa using hlt)]
        · rename_i hlt
          obtain ⟨t0, ht0, hs2⟩ := (bind_eq_ok _ _ _).mp hs1
          obtain ⟨hlt0, ht0v⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht0
          rw [task_clone] at hs2
          simp only [bind_ok] at hs2
          refine ⟨t0, by rw [ht0v]; exact List.getElem_mem _, ?_⟩
          rw [vec_push_ok hs2, if_neg (by simpa using hlt)]
      obtain ⟨t0, ht0, hs1v⟩ := key
      refine ⟨by simp only; omega, ?_, fun k t hk hkt => ?_⟩
      · simp only
        rw [hs1v]
        split <;> simp <;> omega
      · simp only at hk hkt
        rw [hs1v] at hkt
        by_cases hkt' : k = tp.val
        · subst hkt'
          split at hkt
          · rw [List.getElem?_set_self (by assumption)] at hkt
            cases hkt; exact .inr ht0
          · rw [List.getElem?_append_right (by omega)] at hkt
            have e0 : tp.val - s.val.length = 0 := by omega
            rw [e0] at hkt
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hkt
            subst hkt; exact .inr ht0
        · have hk2 : k < tp.val := by omega
          apply xk k t hk2
          split at hkt
          · rwa [List.getElem?_set_ne (Ne.symm hkt')] at hkt
          · rwa [List.getElem?_append_left (by omega)] at hkt
    · rw [if_neg c] at hb
      cases Result.ok_injective hb
  · intro x y ⟨xj, xt, xk⟩ hb
    obtain ⟨s, tp, jj⟩ := x
    unfold mach_verify.segprod.run_tasks_loop0_loop0.body at hb
    by_cases c : jj > 0#usize
    · rw [if_pos c] at hb
      obtain ⟨_, _, h1⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, h2⟩ := (bind_eq_ok _ _ _).mp h1
      obtain ⟨_, _, h3⟩ := (bind_eq_ok _ _ _).mp h2
      cases Result.ok_injective h3
    · rw [if_neg c] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact ⟨xt, xk⟩

/-! ### The walk -/

/-- A pending task: an arm of a branch, starting where the branch's `Jcc` goes on that arm, with no `start` op. -/
abbrev TaskInv (C : Nat → Option (Call mf sigs atoms)) (t : mach_verify.segprod.Task) : Prop :=
  t.fix_step ≠ opt_verify.seg.NONE ∧ t.start = mach_verify.segprod.NOPOS ∧
    ∃ c0, C t.fix_step.val = some c0 ∧ c0.armExit t.fix_then = some (t.pos.val, t.sp) ∧
      (∀ b cd th el, t.fix_then = true → c0.pA.steps.val[t.fix_step.val]? = some b →
        b.kind = .Branch cd th el → th = opt_verify.seg.NONE)

theorem TaskInv.ext {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {lo hi : Nat} {c : Call mf sigs atoms}
    (hlo : steps.length ≤ lo) {t : mach_verify.segprod.Task} (h : TaskInv C t) :
    TaskInv (extC C lo hi c) t := by
  obtain ⟨ne, hs, c0, h0, e, an⟩ := h
  exact ⟨ne, hs, c0, extC_old (by have := I.lt h0; omega) h0, e, an⟩

theorem TaskInv.agree {C C' : Nat → Option (Call mf sigs atoms)}
    (ag : ∀ j c0, C j = some c0 → C' j = some c0) {t : mach_verify.segprod.Task}
    (h : TaskInv C t) : TaskInv C' t := by
  obtain ⟨ne, hs, c0, h0, e, an⟩ := h
  exact ⟨ne, hs, c0, ag _ _ h0, e, an⟩

/-- The walk returned its refusal. -/
theorem err_ne {e : U16} (h : (e != 0#u16) = true) : e ≠ 0#u16 := by
  intro h0
  rw [h0] at h
  first
    | (simp at h; done)
    | exact absurd h (by decide)

/-- The walk had none to return. -/
theorem err_eq {e : U16} (h : ¬ (e != 0#u16) = true) : e = 0#u16 := by
  first
    | exact UScalar.eq_of_val_eq (by simpa using h)
    | exact Classical.byContradiction fun h0 => h (bne_iff_ne.mpr h0)

/-- **No recorded call was refused**: with code 0 at most, which no refusal of an event's op has
(`SegprodErr.one_op_nz_CallRt` and the others). -/
def NoErr (C : Nat → Option (Call mf sigs atoms)) : Prop :=
  ∀ j c0 e, C j = some c0 → c0.r = .Err e → e = 0#u16

theorem NoErr.ext {C : Nat → Option (Call mf sigs atoms)} (h : NoErr C) {lo hi : Nat} {c : Call mf sigs atoms}
    (hc : ∀ e, c.r = .Err e → e = 0#u16) : NoErr (extC C lo hi c) := by
  intro j c0 e hj hr
  unfold extC at hj
  split at hj
  · exact h j c0 e hj hr
  · split at hj
    · cases hj
      exact hc e hr
    · cases hj

variable (mf sigs atoms p0) in
/-- **The walk's invariant** (task start `tp`, assignment extending `C0`; the first step's call has the task's
`start`, the op a segment may not end at again: `one_op`'s `Label`; a pending `Float` is not inside its call, nor is
the call of a pending step one that ended the walk; no recorded call was refused while the walk goes on, nor after it
with `err = 0`). -/
abbrev WI (st0 : Usize) (tp : Pt) (C0 : Nat → Option (Call mf sigs atoms)) (p : Prod') (ar : XA)
    (sub : alloc.vec.Vec mach_verify.segprod.Task) (pos : Usize) (sp : I64) (first prev : U32)
    (going : Bool) (err : U16) : Prop :=
  ∃ C : Nat → Option (Call mf sigs atoms), Inv mf sigs atoms p0 p.steps.val ar C ∧
    (∀ j c0, C0 j = some c0 → C j = some c0) ∧
    (going = true → prev ≠ opt_verify.seg.NONE → ∃ c0, C prev.val = some c0 ∧
      ∃ e, c0.exit = some e ∧ Absorb mf sigs atoms p0 e (pos.val, sp) ∧ Stop mf p0 e (pos.val, sp)) ∧
    (first = opt_verify.seg.NONE → going = true →
      prev = opt_verify.seg.NONE ∧ Absorb mf sigs atoms p0 tp (pos.val, sp) ∧
        (st0 = mach_verify.segprod.NOPOS → Stop mf p0 tp (pos.val, sp))) ∧
    (first ≠ opt_verify.seg.NONE → ∃ c0, C first.val = some c0 ∧
      (Absorb mf sigs atoms p0 tp c0.entry ∧ (st0 = mach_verify.segprod.NOPOS → Stop mf p0 tp c0.entry)) ∧
      first.val = c0.pB.steps.val.length ∧ c0.start = st0) ∧
    (∀ t ∈ sub.val, TaskInv C t) ∧ EndsInv C p.steps.val p.ends.val ∧
    (going = true → prev ≠ opt_verify.seg.NONE → ∀ a c0, p.steps.val[prev.val]? = some a →
      (a.kind = .Float ∨ c0.r = .Ok .Done) → C prev.val = some c0 → ¬ Inner c0 prev.val) ∧
    ((going = true ∨ err = 0#u16) → NoErr C)

theorem usize_succ {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#usize
  rw [h] at this; simp at this; omega

/-- An arm's task starts at the next op, or at a label. -/
theorem TaskInv.landed {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {t : mach_verify.segprod.Task} (h : TaskInv C t) :
    Landed mf t.pos.val := by
  obtain ⟨-, -, c0, h0, e, -⟩ := h
  have hl := (I.ok _ _ h0).pb.1.labOk
  unfold Call.armExit at e
  split at e
  · have e1 := congrArg Prod.fst (Option.some.inj e)
    dsimp only at e1
    rw [← e1]
    split
    · exact landed_labelAt hl _
    · exact landed_succ _
  · cases e

/-- An arm's task starts where `CallIndAt` asks nothing: after the `Jcc`, or at its label. -/
theorem TaskInv.free {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {t : mach_verify.segprod.Task} (h : TaskInv C t) :
    Free mf t.pos.val := by
  obtain ⟨-, -, c0, h0, e, -⟩ := h
  have hl := (I.ok _ _ h0).pb.1.labOk
  have hat := c0.atOp
  unfold Call.armExit at e
  split at e
  · rename_i cc l hop
    rw [hop] at hat
    have e1 := congrArg Prod.fst (Option.some.inj e)
    dsimp only at e1
    rw [← e1]
    split
    · exact free_labelAt hl l
    · exact free_succ hat (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (by rintro (⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h)
  · cases e

set_option maxHeartbeats 2000000 in
/-- **One walk iteration keeps the resolver record's facts** at the walk's position. -/
theorem walk_body_ci {start : Usize}
    {p : Prod'} {ar : XA} {sub : alloc.vec.Vec mach_verify.segprod.Task} {pos : Usize} {sp : I64}
    {onPath : alloc.vec.Vec U32} {first prev : U32} {going : Bool} {err : U16}
    {x' : Prod' × XA × alloc.vec.Vec mach_verify.segprod.Task × Usize × I64 ×
      alloc.vec.Vec U32 × U32 × U32 × Bool × U16}
    (hb : mach_verify.segprod.walk_loop.body mf sigs atoms start p ar sub pos sp onPath first prev
      going err = ok (cont x'))
    (lab : LabOk mf p) (hci : going = true → CallIndAt mf pos.val p) (hrs : ResolverAt mf p)
    (hhr : going = true → HandlerResAt mf pos.val p) :
    (x'.2.2.2.2.2.2.2.2.1 = true → CallIndAt mf x'.2.2.2.1.val x'.1) ∧ ResolverAt mf x'.1 ∧
      (x'.2.2.2.2.2.2.2.2.1 = true → HandlerResAt mf x'.2.2.2.1.val x'.1) := by
  unfold mach_verify.segprod.walk_loop.body at hb
  by_cases hg : going = true
  · rw [if_pos hg] at hb
    by_cases hp : pos ≥ alloc.vec.Vec.len mf.ops
    · rw [if_pos hp] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact ⟨fun h => by simp at h, hrs, fun h => by simp at h⟩
    · rw [if_neg hp] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨mo, hmo, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨op, hop, h2⟩ := h1
      rw [cloneOp'] at hop
      have hop' := Result.ok_injective hop
      subst hop'
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1, sp1, on1, f1, pv1, sub1⟩, hc, h3⟩ := h2
      simp only [uncurry_eq] at h3
      obtain ⟨hlt, hmov⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
      have atOp : mf.ops.val[pos.val]? = some mo := by
        rw [hmov]; exact List.getElem?_eq_getElem hlt
      let c : Call mf sigs atoms := ⟨p, ar, mo, pos, sp, start, onPath, first, prev, sub, r, p1, ar1,
        sp1, on1, f1, pv1, sub1, atOp, hc⟩
      have rs1 : ResolverAt mf p1 := c.res hrs
      have nxt : ∀ o, r = .Ok o → CallIndAt mf (pos.val + 1) p1 := fun o hr =>
        c.ci_succ (hci hg) hr
      have gto : ∀ q, r = .Ok (.Goto q) → CallIndAt mf q.val p1 := fun q hr =>
        c.ci_goto (hci hg) lab hr
      have hnxt : ∀ o, r = .Ok o → o ≠ .Done → HandlerResAt mf (pos.val + 1) p1 := fun o hr hne =>
        c.hr_succ (hhr hg) hr hne
      have hgto : ∀ q, r = .Ok (.Goto q) → HandlerResAt mf q.val p1 := fun q hr =>
        c.hr_goto (hhr hg) lab hr
      clear c
      cases r with
      | Err e =>
        simp only at h3
        have e := Result.ok_injective h3
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact ⟨fun h => by simp at h, rs1, fun h => by simp at h⟩
      | Ok o' =>
        cases o' with
        | Step kind writes =>
          simp only at h3
          rw [bind_eq_ok] at h3
          obtain ⟨⟨r1, p2⟩, hps, h4⟩ := h3
          simp only [uncurry_eq] at h4
          have k2 : Kr False pos p1 p2 := push_step_kr hps
          have r2 : Rest p1 p2 := (push_step_ext hps).rest
          cases r1 with
          | Err er =>
            simp only at h4
            have e := Result.ok_injective h4
            simp only [ControlFlow.cont.injEq] at e
            subst e
            exact ⟨fun h => by simp at h, rs1.congr k2.res, fun h => by simp at h⟩
          | Ok i =>
            simp only at h4
            rw [bind_eq_ok] at h4
            obtain ⟨⟨p3, f2⟩, hl, h5⟩ := h4
            simp only [uncurry_eq] at h5
            rw [bind_eq_ok] at h5
            obtain ⟨pos1, hpos1, h6⟩ := h5
            have e := Result.ok_injective h6
            simp only [ControlFlow.cont.injEq] at e
            subst e
            have k3 : Kr False pos p1 p3 := k2.trans (link_kr hl)
            have r3 : Rest p1 p3 := r2.trans (link_ext hl).rest
            refine ⟨fun _ => ?_, rs1.congr k3.res, fun _ => ?_⟩
            · dsimp only
              rw [usize_succ hpos1]
              exact (nxt _ rfl).congr k3.ci
            · dsimp only
              rw [usize_succ hpos1]
              exact (hnxt _ rfl (by intro h; cases h)).congr r3 k3.res
        | Goto q =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact ⟨fun _ => gto q rfl, rs1, fun _ => hgto q rfl⟩
        | Done =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact ⟨fun h => by simp at h, rs1, fun h => by simp at h⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hb
    cases Result.ok_injective hb

set_option maxHeartbeats 2000000 in
/-- **One walk iteration keeps the walk's invariant.** -/
theorem walk_body_link {tp : Pt} {C0 : Nat → Option (Call mf sigs atoms)} {start : Usize}
    {p : Prod'} {ar : XA} {sub : alloc.vec.Vec mach_verify.segprod.Task} {pos : Usize} {sp : I64}
    {onPath : alloc.vec.Vec U32} {first prev : U32} {going : Bool} {err : U16}
    {x' : Prod' × XA × alloc.vec.Vec mach_verify.segprod.Task × Usize × I64 ×
      alloc.vec.Vec U32 × U32 × U32 × Bool × U16}
    (hb : mach_verify.segprod.walk_loop.body mf sigs atoms start p ar sub pos sp onPath first prev
      going err = ok (cont x'))
    (w : WI mf sigs atoms p0 start tp C0 p ar sub pos sp first prev going err)
    (hlp : PB mf p0 p) (hci : going = true → CallIndAt mf pos.val p) (hrs : ResolverAt mf p)
    (hhr : going = true → HandlerResAt mf pos.val p)
    (hseen : going = true → Seen mf start tp onPath pos sp prev) :
    WI mf sigs atoms p0 start tp C0 x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.1 x'.2.2.2.2.1 x'.2.2.2.2.2.2.1
      x'.2.2.2.2.2.2.2.1 x'.2.2.2.2.2.2.2.2.1 x'.2.2.2.2.2.2.2.2.2 := by
  obtain ⟨C, I, ag, pend, fnone, fsome, tasks, en, pl, nz⟩ := w
  unfold mach_verify.segprod.walk_loop.body at hb
  by_cases hg : going = true
  · rw [if_pos hg] at hb
    by_cases hp : pos ≥ alloc.vec.Vec.len mf.ops
    · rw [if_pos hp] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact ⟨C, I, ag, fun h => by simp at h, fun _ h => by simp at h, fsome, tasks, en, fun h => by simp at h,
        fun _ => nz (.inl hg)⟩
    · rw [if_neg hp] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨mo, hmo, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨op, hop, h2⟩ := h1
      rw [cloneOp'] at hop
      have hop' := Result.ok_injective hop
      subst hop'
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1, sp1, on1, f1, pv1, sub1⟩, hc, h3⟩ := h2
      simp only [uncurry_eq] at h3
      obtain ⟨hlt, hmov⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
      have atOp : mf.ops.val[pos.val]? = some mo := by
        rw [hmov]; exact List.getElem?_eq_getElem hlt
      obtain ⟨g, hv, ⟨ts, hts, tok⟩, gok, bare⟩ := one_op_lk hc
      have pend' : prev ≠ opt_verify.seg.NONE → prev.val < p.steps.val.length →
          ∃ c0, C prev.val = some c0 ∧
            Follows p0 c0 (⟨p, ar, mo, pos, sp, start, onPath, first, prev, sub, r, p1, ar1, sp1, on1,
              f1, pv1, sub1, atOp, hc⟩ : Call mf sigs atoms) := by
        intro h1 _
        obtain ⟨c0, h0, e, he, ha⟩ := pend hg h1
        exact ⟨c0, h0, .inr ⟨e, he, ha⟩⟩
      generalize hcdef : (⟨p, ar, mo, pos, sp, start, onPath, first, prev, sub, r, p1, ar1, sp1, on1,
        f1, pv1, sub1, atOp, hc⟩ : Call mf sigs atoms) = c at pend'
      have hok : CallOk p0 c := by subst hcdef; exact ⟨hlp, hci hg, hrs, hhr hg⟩
      have I1 := inv_call c (by subst hcdef; exact I) (by subst hcdef; exact g)
        (by subst hcdef; exact pend') hok (by subst hcdef; exact pl hg)
      have hpB : c.pB = p := by subst hcdef; rfl
      have hpA : c.pA = p1 := by subst hcdef; rfl
      have harA : c.arA = ar1 := by subst hcdef; rfl
      have hent : c.entry = (pos.val, sp) := by subst hcdef; rfl
      have hst0 : c.start = start := by subst hcdef; rfl
      rw [hpB, hpA, harA] at I1
      have en1 : EndsInv (extC C p.steps.val.length p1.steps.val.length c) p1.steps.val p1.ends.val :=
        en.ext (one_op_ext hc) (by simp [hpA])
      have ag1 : ∀ j c0, C0 j = some c0 →
          extC C p.steps.val.length p1.steps.val.length c j = some c0 := fun j c0 h =>
        extC_old (I.lt (ag j c0 h)) (ag j c0 h)
      have tasks1 : ∀ t ∈ sub1.val, TaskInv (extC C p.steps.val.length p1.steps.val.length c) t := by
        intro t ht
        rw [hts] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact (tasks t ht).ext I (le_refl _)
        · obtain ⟨lo, hi, hsp, ⟨cond, label, hopj, hpos⟩, ne, hns, hnone⟩ := tok t ht
          refine ⟨ne, hns, c, extC_new lo hi, ?_, ?_⟩
          · subst hcdef
            simp only [Call.armExit, hopj, hsp, hpos]
          · intro b cd th el hft hb hkb
            subst hcdef
            exact hnone b cd th el hft hb hkb
      have first1 : f1 ≠ opt_verify.seg.NONE → ∃ c0,
          extC C p.steps.val.length p1.steps.val.length c f1.val = some c0 ∧
            (Absorb mf sigs atoms p0 tp c0.entry ∧ (start = mach_verify.segprod.NOPOS → Stop mf p0 tp c0.entry)) ∧
              f1.val = c0.pB.steps.val.length ∧ c0.start = start := by
        intro hf
        by_cases h0 : first = opt_verify.seg.NONE
        · rcases g.first.2 h0 with h' | ⟨t1, t2⟩
          · exact absurd h' hf
          · refine ⟨c, extC_new (by omega) (by omega), hent ▸ (fnone h0 hg).2, ?_, hst0⟩
            rw [hpB]
            exact t1
        · rw [g.first.1 h0]
          obtain ⟨c0, h1, a⟩ := fsome h0
          exact ⟨c0, extC_old (I.lt h1) h1, a⟩
      -- a pending step the call leaves pending keeps its kind
      have plOld : prev.val < p.steps.val.length → prev ≠ opt_verify.seg.NONE → ∀ a c0,
          p1.steps.val[prev.val]? = some a → (a.kind = .Float ∨ c0.r = .Ok .Done) → C prev.val = some c0 →
          ¬ Inner c0 prev.val := by
        intro hlt0 hne a c0 ha hk h0
        have ha0 := List.getElem?_eq_getElem hlt0
        obtain ⟨b, hb, hkb, -⟩ := g.old _ _ hlt0 ha0
        rw [ha] at hb
        cases hb
        exact pl hg hne _ _ ha0 (hk.imp_left fun h => hkb.symm.trans h) h0
      have f1none : f1 = opt_verify.seg.NONE → first = opt_verify.seg.NONE := by
        intro hf; by_contra h0; rw [g.first.1 h0] at hf; exact h0 hf
      have hr : c.r = r := by subst hcdef; rfl
      have nz1 : (∀ e, r = .Err e → e = 0#u16) →
          NoErr (extC C p.steps.val.length p1.steps.val.length c) := fun h =>
        (nz (.inl hg)).ext fun e he => h e (hr.symm.trans he)
      have hsp' : c.sp' = sp1 := by subst hcdef; rfl
      have hpos : c.pos = pos := by subst hcdef; rfl
      -- where the walk's `start` is no op, it goes over no cut `Label`
      have hns : ∀ q, r = .Ok (.Goto q) → start = mach_verify.segprod.NOPOS →
          ∀ l, c.op = .Label l → ¬ IsCut p0 l := by
        intro q hq hst l hl hcut
        have hne : c.pos ≠ c.start := by
          intro he
          have hop := c.atOp
          rw [he, hst0, hst, ops_nopos mf] at hop
          cases hop
        obtain ⟨cc, h1, h2⟩ := hcut.congr hok.pb.2.isCut
        rw [(label_goto c (hr.trans hq) hl).1 hne] at h1
        exact h2 (Result.ok_injective h1).symm
      have hnc : ∀ q, r = .Ok (.Goto q) → ((pos.val, sp) = tp ∧ prev = opt_verify.seg.NONE) ∨
          ∀ l, c.op = .Label l → ¬ IsCut p0 l := by
        intro q hq
        have s : Seen mf c.start tp c.onPath c.pos c.sp c.prev := by subst hcdef; exact hseen hg
        rcases s.noCut (hr.trans hq) with ⟨h1, h2⟩ | h
        · subst hcdef; exact .inl ⟨h1, h2⟩
        · exact .inr fun l hl hcut => h l hl (hcut.congr hok.pb.2.isCut)
      cases r with
      | Err e =>
        simp only at h3
        have e := Result.ok_injective h3
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨_, I1, ag1, fun h => by simp at h, fun _ h => by simp at h, first1, tasks1, en1, fun h => by simp at h,
          fun h0 => (nz (.inl hg)).ext fun e' he => ?_⟩
        rw [hr] at he
        cases he
        exact h0.resolve_left (by simp)
      | Ok o' =>
        cases o' with
        | Step kind writes =>
          simp only at h3
          rw [bind_eq_ok] at h3
          obtain ⟨⟨r1, p2⟩, hps, h4⟩ := h3
          simp only [uncurry_eq] at h4
          have hN := push_step_none hps
          rcases push_step_ok hps with ⟨er, ep⟩ | ⟨i, er, hiv, hsteps, hrest, hends⟩
          · subst er
            simp only at h4
            have e := Result.ok_injective h4
            simp only [ControlFlow.cont.injEq] at e
            subst e
            rw [ep]
            exact ⟨_, I1, ag1, fun h => by simp at h, fun _ h => by simp at h, first1, tasks1, en1,
              fun h => by simp at h, fun _ => nz1 fun e' he => by cases he⟩
          · subst er
            simp only at h4
            rw [bind_eq_ok] at h4
            obtain ⟨⟨p3, f2⟩, hl, h5⟩ := h4
            simp only [uncurry_eq] at h5
            rw [bind_eq_ok] at h5
            obtain ⟨pos1, hpos1, h6⟩ := h5
            have e := Result.ok_injective h6
            simp only [ControlFlow.cont.injEq] at e
            subst e
            have hiN := hN i rfl
            have I2 := inv_push c (by rw [hpA, harA]; exact I1) hr (bare kind writes rfl)
              (p2 := p2) (by rw [hpA]; exact hsteps) hok (by rw [hpA, ← hiv]; exact lt_none hiN)
            rw [hpA, harA] at I2
            set C2 := extC (extC C p.steps.val.length p1.steps.val.length c) p1.steps.val.length
              (p1.steps.val.length + 1) c with hC2
            have hC2i : C2 i.val = some c := extC_new (by omega) (by omega)
            -- the walk's step is the call's first, or the call's own pending step links to it
            have gokS := gok _ rfl (by intro h; cases h)
            have I3 := inv_link I2 hl (fun hne _ => by
              rcases hv with hv | ⟨h1, h2⟩
              · rw [hv] at hne ⊢
                obtain ⟨c0, h0, e, he, ha⟩ := pend hg hne
                have hlt0 := I.lt h0
                have := g.len
                have hlen1 : p1.steps.val.length = p.steps.val.length := by
                  rcases gokS with ⟨h', -, -⟩ | ⟨h', -, -⟩
                  · exact h'
                  · rw [hv] at h'; omega
                refine ⟨c0, c, extC_old (by omega) (extC_old hlt0 h0), hC2i,
                  .inr ⟨e, he, hent ▸ ha⟩, fun c' h _ => ?_⟩
                have hcc : c = c' := Option.some.inj (hC2i.symm.trans h)
                rw [← hcc, hpB]
                omega
              · exact ⟨c, c, extC_old h2 (extC_new h1 h2), hC2i, .inl rfl,
                  fun c' h hne => absurd (Option.some.inj (hC2i.symm.trans h)).symm hne⟩)
              (fun a c0 hne ha hk hCv hin => by
                rcases hv with hv | ⟨h1, h2⟩
                · rw [hv] at hne ha hCv hin
                  obtain ⟨c1, h0, -⟩ := pend hg hne
                  have hlt0 := I.lt h0
                  have := g.len
                  rw [hsteps, List.getElem?_append_left (by omega)] at ha
                  have hCo : C2 prev.val = some c1 := extC_old (by omega) (extC_old hlt0 h0)
                  rw [hCo] at hCv
                  exact absurd hin (plOld hlt0 hne a c0 ha hk (h0.trans hCv))
                · have hCo : C2 pv1.val = some c := extC_old h2 (extC_new h1 h2)
                  rw [hCo] at hCv
                  cases hCv
                  exact ⟨hC2i, _, _, hr⟩)
            obtain ⟨hf2, -, -, -, -⟩ := link_ok hl
            have hlen := g.len
            refine ⟨C2, I3, fun j c0 h => extC_old (by have := I1.lt (ag1 j c0 h); omega) (ag1 j c0 h),
              fun _ _ => ⟨c, hC2i, (pos.val + 1, sp1), ?_, ?_, ?_⟩, fun hf _ => ?_, fun hf => ?_,
              fun t ht => (tasks1 t ht).ext I1 (le_refl _), ?_, fun _ _ _ c0 _ _ hc0 => ?_,
              fun _ => (nz1 fun e' he => by cases he).ext fun e' he => by rw [hr] at he; cases he⟩
            rotate_right 2
            · have e13 : Ext p1 p3 := (push_step_ext hps).trans (link_ext hl)
              refine en1.ext e13 ?_
              rw [hpA]
              obtain ⟨new, he, -, -⟩ := e13.ends
              rw [he]
              exact List.prefix_append _ _
            · rw [hC2i] at hc0
              cases hc0
              rintro (h | ⟨h, -⟩) <;> rw [hpA] at h <;> dsimp only at h <;> omega
            · simp only [Call.exit, hr, hpos, hsp']
            · rw [usize_succ hpos1]; exact .refl _
            · rw [usize_succ hpos1]; exact .refl (landed_succ _)
            · rw [hf2] at hf
              split at hf
              · exact absurd hf hiN
              · rename_i hf1; exact absurd hf hf1
            · rw [hf2]
              by_cases hf1 : f1 = opt_verify.seg.NONE
              · rw [if_pos hf1]
                refine ⟨c, hC2i, hent ▸ (fnone (f1none hf1) hg).2, ?_, hst0⟩
                rcases gokS with ⟨h', -, -⟩ | ⟨-, -, h'⟩
                · rw [hpB]
                  show i.val = p.steps.val.length
                  omega
                · exact absurd hf1 h'
              · rw [if_neg hf1]
                obtain ⟨c0, h0, a⟩ := first1 hf1
                exact ⟨c0, extC_old (by have := I1.lt h0; omega) h0, a⟩
        | Goto q =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          rcases gok _ rfl (by intro h; cases h) with ⟨hlen, hpv, -⟩ | ⟨h1, h2, hfN⟩
          · refine ⟨_, I1, ag1, fun _ hne => ?_, fun hf _ => ?_, first1, tasks1, en1,
              fun _ hne a c0 ha hk hc0 => ?_, fun _ => nz1 fun e' he => by cases he⟩
            · rw [hpv] at hne ⊢
              obtain ⟨c0, h0, e, he, ha, hstop⟩ := pend hg hne
              have hn := (hnc q rfl).resolve_left fun h => hne h.2
              have a2 := ha.snoc c hent (q := q) hr (by rw [hpA, hpB]; exact hlen) hok (.inr hn)
              rw [hsp'] at a2
              exact ⟨c0, extC_old (I.lt h0) h0, e, he, a2, Stop.past (c := c) (by rw [hent]; exact hstop) hn _⟩
            · obtain ⟨hp0, ha, hstop⟩ := fnone (f1none hf) hg
              have a2 := ha.snoc c hent (q := q) hr (by rw [hpA, hpB]; exact hlen) hok
                ((hnc q rfl).imp (fun h => h.1.symm) id)
              rw [hsp'] at a2
              exact ⟨hpv ▸ hp0, a2, fun h => Stop.past (c := c) (by rw [hent]; exact hstop h) (hns q rfl h) _⟩
            · rw [hpv] at hne ha hc0 ⊢
              obtain ⟨c1, h0, -⟩ := pend hg hne
              rw [extC_old (I.lt h0) h0] at hc0
              exact plOld (I.lt h0) hne a c0 ha hk (h0.trans hc0)
          · refine ⟨_, I1, ag1, fun _ _ => ⟨c, extC_new h1 h2, (q.val, sp1), ?_, .refl _,
              .refl (c.landed_goto hok.pb.1.labOk hr)⟩,
              fun hf => absurd hf hfN, first1, tasks1, en1, fun _ _ a c0 ha hk hc0 => ?_,
              fun _ => nz1 fun e' he => by cases he⟩
            · simp only [Call.exit, hr, hsp']
            · rcases hk with hk | hd
              · exact absurd hk (goto_prev_kind c hr (by rw [hpA, hpB]; omega) a
                  (by subst hcdef; exact ha))
              · have e : c = c0 := Option.some.inj ((extC_new h1 h2).symm.trans hc0)
                rw [← e, hr] at hd
                cases hd
        | Done =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact ⟨_, I1, ag1, fun h => by simp at h, fun _ h => by simp at h, first1, tasks1, en1, fun h => by simp at h,
            fun _ => nz1 fun e' he => by cases he⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hb
    cases Result.ok_injective hb

set_option maxHeartbeats 2000000 in
/-- **One walk iteration keeps the `start` label on the path** (`Seen`). -/
theorem walk_body_seen {tp : Pt} {start : Usize}
    {p : Prod'} {ar : XA} {sub : alloc.vec.Vec mach_verify.segprod.Task} {pos : Usize} {sp : I64}
    {onPath : alloc.vec.Vec U32} {first prev : U32} {going : Bool} {err : U16}
    {x' : Prod' × XA × alloc.vec.Vec mach_verify.segprod.Task × Usize × I64 ×
      alloc.vec.Vec U32 × U32 × U32 × Bool × U16}
    (hb : mach_verify.segprod.walk_loop.body mf sigs atoms start p ar sub pos sp onPath first prev
      going err = ok (cont x'))
    (hs : tp.1 = start.val ∨ mf.ops.val[start.val]? = none)
    (hseen : going = true → Seen mf start tp onPath pos sp prev) :
    x'.2.2.2.2.2.2.2.2.1 = true →
      Seen mf start tp x'.2.2.2.2.2.1 x'.2.2.2.1 x'.2.2.2.2.1 x'.2.2.2.2.2.2.2.1 := by
  unfold mach_verify.segprod.walk_loop.body at hb
  by_cases hg : going = true
  · rw [if_pos hg] at hb
    by_cases hp : pos ≥ alloc.vec.Vec.len mf.ops
    · rw [if_pos hp] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact fun h => by simp at h
    · rw [if_neg hp] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨mo, hmo, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨op, hop, h2⟩ := h1
      rw [cloneOp'] at hop
      have hop' := Result.ok_injective hop
      subst hop'
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1, sp1, on1, f1, pv1, sub1⟩, hc, h3⟩ := h2
      simp only [uncurry_eq] at h3
      obtain ⟨hlt, hmov⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
      have atOp : mf.ops.val[pos.val]? = some mo := by
        rw [hmov]; exact List.getElem?_eq_getElem hlt
      let c : Call mf sigs atoms := ⟨p, ar, mo, pos, sp, start, onPath, first, prev, sub, r, p1, ar1,
        sp1, on1, f1, pv1, sub1, atOp, hc⟩
      have nxt : (∀ l, mo = .Label l → ∃ q, r = .Ok (.Goto q)) →
          ∀ l, mf.ops.val[start.val]? = some (.Label l) → l ∈ on1.val := fun h =>
        Seen.next (c := c) hs (hseen hg) h
      clear c
      cases r with
      | Err e =>
        simp only at h3
        have e := Result.ok_injective h3
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact fun h => by simp at h
      | Ok o' =>
        cases o' with
        | Step kind writes =>
          have nl : ∀ l, mo ≠ .Label l := by
            rintro l rfl
            obtain ⟨-, -, h | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_label hc
            · cases h.1
            · cases h
          simp only at h3
          rw [bind_eq_ok] at h3
          obtain ⟨⟨r1, p2⟩, hps, h4⟩ := h3
          simp only [uncurry_eq] at h4
          cases r1 with
          | Err er =>
            simp only at h4
            have e := Result.ok_injective h4
            simp only [ControlFlow.cont.injEq] at e
            subst e
            exact fun h => by simp at h
          | Ok i =>
            simp only at h4
            rw [bind_eq_ok] at h4
            obtain ⟨⟨p3, f2⟩, hl, h5⟩ := h4
            simp only [uncurry_eq] at h5
            rw [bind_eq_ok] at h5
            obtain ⟨pos1, hpos1, h6⟩ := h5
            have e := Result.ok_injective h6
            simp only [ControlFlow.cont.injEq] at e
            subst e
            exact fun _ => .inl (nxt fun l h => absurd h (nl l))
        | Goto q =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact fun _ => .inl (nxt fun _ _ => ⟨q, rfl⟩)
        | Done =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact fun h => by simp at h
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hb
    cases Result.ok_injective hb

/-- **`walk`**: from an assignment `C0` (with its pending tasks), the walk's steps get calls; its
first step is reached from the task's start; its new tasks are arms of its branches. -/
theorem walk_link {p p' : Prod'} {ar ar' : XA} {t : mach_verify.segprod.Task}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result U32 U16}
    {C0 : Nat → Option (Call mf sigs atoms)}
    (h : mach_verify.segprod.walk p mf sigs atoms ar t sub = ok (r, p', ar', sub'))
    (I : Inv mf sigs atoms p0 p.steps.val ar C0) (ts : ∀ t ∈ sub.val, TaskInv C0 t)
    (hlp : PB mf p0 p) (en0 : EndsInv C0 p.steps.val p.ends.val)
    (hfree : Free mf t.pos.val) (hrs : ResolverAt mf p)
    (hs : t.pos.val = t.start.val ∨ mf.ops.val[t.start.val]? = none)
    (hld : t.start = mach_verify.segprod.NOPOS → Landed mf t.pos.val) (nz0 : NoErr C0) :
    ∃ C : Nat → Option (Call mf sigs atoms), Inv mf sigs atoms p0 p'.steps.val ar' C ∧
      (∀ j c0, C0 j = some c0 → C j = some c0) ∧
      (∀ first, r = .Ok first → first ≠ opt_verify.seg.NONE →
        ∃ c0, C first.val = some c0 ∧ (Absorb mf sigs atoms p0 (t.pos.val, t.sp) c0.entry ∧
            (t.start = mach_verify.segprod.NOPOS → Stop mf p0 (t.pos.val, t.sp) c0.entry)) ∧
          first.val = c0.pB.steps.val.length ∧ c0.start = t.start) ∧
      (∀ t ∈ sub'.val, TaskInv C t) ∧ EndsInv C p'.steps.val p'.ends.val ∧ ResolverAt mf p' ∧
      ((∀ e, r = .Err e → e = 0#u16) → NoErr C) := by
  unfold mach_verify.segprod.walk at h
  rw [bind_eq_ok] at h
  obtain ⟨y, hy, h1⟩ := h
  have Q : ∃ C : Nat → Option (Call mf sigs atoms), Inv mf sigs atoms p0 y.1.steps.val y.2.1 C ∧
      (∀ j c0, C0 j = some c0 → C j = some c0) ∧
      (y.2.2.2.1 ≠ opt_verify.seg.NONE →
        ∃ c0, C y.2.2.2.1.val = some c0 ∧ (Absorb mf sigs atoms p0 (t.pos.val, t.sp) c0.entry ∧
            (t.start = mach_verify.segprod.NOPOS → Stop mf p0 (t.pos.val, t.sp) c0.entry)) ∧
          y.2.2.2.1.val = c0.pB.steps.val.length ∧ c0.start = t.start) ∧
      (∀ t ∈ y.2.2.1.val, TaskInv C t) ∧ EndsInv C y.1.steps.val y.1.ends.val ∧
      ResolverAt mf y.1 ∧ (y.2.2.2.2 = 0#u16 → NoErr C) := by
    unfold mach_verify.segprod.walk_loop at hy
    refine BeamcProofs.Opt.Escape.loop_success
      (fun x => mach_verify.segprod.walk_loop.body mf sigs atoms t.start x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2)
      (fun x => WI mf sigs atoms p0 t.start (t.pos.val, t.sp) C0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 ∧ PB mf p0 x.1 ∧
        ((x.2.2.2.2.2.2.2.2.1 = true → CallIndAt mf x.2.2.2.1.val x.1) ∧ ResolverAt mf x.1 ∧
          (x.2.2.2.2.2.2.2.2.1 = true → HandlerResAt mf x.2.2.2.1.val x.1)) ∧
        (x.2.2.2.2.2.2.2.2.1 = true → Seen mf t.start (t.pos.val, t.sp) x.2.2.2.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.2.2.1))
      (fun y => ∃ C : Nat → Option (Call mf sigs atoms), Inv mf sigs atoms p0 y.1.steps.val y.2.1 C ∧
        (∀ j c0, C0 j = some c0 → C j = some c0) ∧
        (y.2.2.2.1 ≠ opt_verify.seg.NONE →
          ∃ c0, C y.2.2.2.1.val = some c0 ∧ (Absorb mf sigs atoms p0 (t.pos.val, t.sp) c0.entry ∧
            (t.start = mach_verify.segprod.NOPOS → Stop mf p0 (t.pos.val, t.sp) c0.entry)) ∧
          y.2.2.2.1.val = c0.pB.steps.val.length ∧ c0.start = t.start) ∧
        (∀ t ∈ y.2.2.1.val, TaskInv C t) ∧ EndsInv C y.1.steps.val y.1.ends.val ∧
        ResolverAt mf y.1 ∧ (y.2.2.2.2 = 0#u16 → NoErr C))
      ?_ ?_ _ y ?_ hy
    · intro x x' hx hb
      obtain ⟨hw, hpb, ⟨hci, hrs', hhr⟩, hsn⟩ := hx
      refine ⟨walk_body_link hb hw hpb hci hrs' hhr hsn, ?_,
        walk_body_ci hb hpb.1.labOk hci hrs' hhr, walk_body_seen hb hs hsn⟩
      obtain ⟨C, I, -⟩ := hw
      exact hpb.rest (walk_body_orig mf sigs atoms hb I.orig).2.1.rest
    · intro x y hx hb
      have e := walk_body_done mf sigs atoms hb
      subst e
      obtain ⟨C, I, ag, -, -, fsome, tasks, en, -, nz⟩ := hx.1
      exact ⟨C, I, ag, fsome, tasks, en, hx.2.2.1.2.1, fun h => nz (.inr h)⟩
    · exact ⟨⟨C0, I, fun _ _ h => h, fun _ h => absurd rfl h, fun _ _ => ⟨rfl, .refl _, fun h => .refl (hld h)⟩,
        fun h => absurd rfl h, ts, en0, fun _ h => absurd rfl h, fun _ => nz0⟩, hlp,
        ⟨fun _ => (hfree p).1, hrs, fun _ => (hfree p).2⟩,
        fun _ => .inr ⟨rfl, rfl⟩⟩
  obtain ⟨C, IC, ag, fs, tk, enC, rsC, nzC⟩ := Q
  simp only [uncurry_eq] at h1
  split at h1
  · rename_i herr
    have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨C, IC, ag, fun _ h => by simp at h, tk, enC, rsC, fun h => absurd (h _ rfl) (err_ne herr)⟩
  · rename_i herr
    have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨C, IC, ag, fun first hf hne => ?_, tk, enC, rsC, fun _ => nzC (err_eq herr)⟩
    simp only [core.result.Result.Ok.injEq] at hf
    subst hf
    exact fs hne

/-! ### `run_tasks` -/

variable (mf sigs atoms p0) in
/-- **`run_tasks`' invariant**: the steps' calls, the pending tasks (the root task starts at the
segment's start, the others are branch arms), the root reached from the start, and no refused call while `err = 0`. -/
abbrev RI (st0 : Usize) (st : Pt) (p : Prod') (ar : XA) (stack : alloc.vec.Vec mach_verify.segprod.Task)
    (top : Usize) (root : U32) (err : U16) : Prop :=
  ∃ C : Nat → Option (Call mf sigs atoms), Inv mf sigs atoms p0 p.steps.val ar C ∧
    top.val ≤ stack.val.length ∧
    (∀ k t, k < top.val → stack.val[k]? = some t →
      (t.fix_step = opt_verify.seg.NONE → (t.pos.val, t.sp) = st ∧ t.start = st0) ∧
      (t.fix_step ≠ opt_verify.seg.NONE → TaskInv C t)) ∧
    (root ≠ opt_verify.seg.NONE → ∃ c0, C root.val = some c0 ∧ Absorb mf sigs atoms p0 st c0.entry ∧ c0.start = st0) ∧
    EndsInv C p.steps.val p.ends.val ∧ (err = 0#u16 → NoErr C)

set_option maxHeartbeats 1000000 in
theorem run_tasks_body_link {st0 : Usize} {st : Pt} {p : Prod'} {ar : XA}
    {stack : alloc.vec.Vec mach_verify.segprod.Task} {top : Usize} {root : U32} {err : U16}
    {x' : Prod' × XA × alloc.vec.Vec mach_verify.segprod.Task × Usize × U32 × U16}
    (hb : mach_verify.segprod.run_tasks_loop0.body mf sigs atoms p ar stack top root err =
      ok (cont x'))
    (ri : RI mf sigs atoms p0 st0 st p ar stack top root err) (hlp : PB mf p0 p) (hfree : Free mf st.1)
    (hrs : ResolverAt mf p) (hst0 : st.1 = st0.val) :
    RI mf sigs atoms p0 st0 st x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.1 x'.2.2.2.2.1
      x'.2.2.2.2.2 ∧ ResolverAt mf x'.1 := by
  obtain ⟨C, I, htop, hst, hroot, en, nz⟩ := ri
  unfold mach_verify.segprod.run_tasks_loop0.body at hb
  split at hb
  · rename_i htp
    split at hb
    · rename_i herr
      rw [bind_eq_ok] at hb
      obtain ⟨top1, htop1, h1⟩ := hb
      have htop1v : top1.val = top.val - 1 := by
        have := UScalar.sub_equiv top 1#usize
        rw [htop1] at this; simp at this; omega
      have htp' : 0 < top.val := by simpa using htp
      rw [bind_eq_ok] at h1
      obtain ⟨t, ht, h2⟩ := h1
      obtain ⟨hlt, htv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
      rw [task_clone, bind_ok] at h2
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1, sub⟩, hw, h4⟩ := h2
      simp only [uncurry_eq] at h4
      have hstk : stack.val[top1.val]? = some t := by rw [htv]; exact List.getElem?_eq_getElem hlt
      obtain ⟨tnone, tsome⟩ := hst top1.val t (by omega) hstk
      have hft : Free mf t.pos.val := by
        by_cases hf : t.fix_step = opt_verify.seg.NONE
        · have e := congrArg Prod.fst (tnone hf).1
          dsimp only at e
          rw [e]
          exact hfree
        · exact (tsome hf).free I
      have hss : t.pos.val = t.start.val ∨ mf.ops.val[t.start.val]? = none := by
        by_cases hf : t.fix_step = opt_verify.seg.NONE
        · obtain ⟨e, es⟩ := tnone hf
          exact .inl ((congrArg Prod.fst e).trans (hst0.trans (congrArg _ es.symm)))
        · rw [(tsome hf).2.1]
          exact .inr (ops_nopos mf)
      obtain ⟨C1, I1, ag, fs, tk, en1, rs1, nz1⟩ :=
        walk_link hw I (fun t ht => by simp at ht) hlp en hft hrs hss (nz0 := nz herr) fun hst => by
          by_cases hf : t.fix_step = opt_verify.seg.NONE
          · -- the segment's own task starts at its `start`
            obtain ⟨e, es⟩ := tnone hf
            intro h0
            have e1 := (congrArg Prod.fst e).trans (hst0.trans (congrArg _ es.symm))
            dsimp only at e1
            rw [h0, hst] at e1
            exact absurd e1.symm nopos_ne_zero
          · exact (tsome hf).landed I
      have hstk1 : ∀ k t', k < top1.val → stack.val[k]? = some t' →
          (t'.fix_step = opt_verify.seg.NONE → (t'.pos.val, t'.sp) = st ∧ t'.start = st0) ∧
          (t'.fix_step ≠ opt_verify.seg.NONE → TaskInv C1 t') := by
        intro k t' hk h'
        obtain ⟨a, b⟩ := hst k t' (by omega) h'
        exact ⟨a, fun hne => (b hne).agree ag⟩
      cases r with
      | Ok first =>
        simp only at h4
        rw [bind_eq_ok] at h4
        obtain ⟨⟨p2, root1⟩, hp2, h5⟩ := h4
        simp only [uncurry_eq] at h5
        rw [bind_eq_ok] at h5
        obtain ⟨⟨stack1, top2⟩, hsl, h6⟩ := h5
        simp only [uncurry_eq] at h6
        have e := Result.ok_injective h6
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hlen2, hmem⟩ := stack_loop hsl (le_refl _) (by omega)
        have hstack : ∀ k t', k < top2.val → stack1.val[k]? = some t' →
            (t'.fix_step = opt_verify.seg.NONE → (t'.pos.val, t'.sp) = st ∧ t'.start = st0) ∧
            (t'.fix_step ≠ opt_verify.seg.NONE → TaskInv C1 t') := by
          intro k t' hk h'
          rcases hmem k t' hk h' with ⟨hk', h''⟩ | hsub
          · exact hstk1 k t' hk' h''
          · have := tk t' hsub
            exact ⟨fun h0 => absurd h0 this.1, fun _ => this⟩
        have hroot1 : root ≠ opt_verify.seg.NONE →
            ∃ c0, C1 root.val = some c0 ∧ Absorb mf sigs atoms p0 st c0.entry ∧ c0.start = st0 := by
          intro hne
          obtain ⟨c0, h0, a⟩ := hroot hne
          exact ⟨c0, ag _ _ h0, a⟩
        split at hp2
        · rename_i hfix
          have e := Result.ok_injective hp2
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨⟨C1, I1, hlen2, hstack, fun hne => ?_, en1, fun _ => nz1 fun _ h => by cases h⟩, rs1⟩
          obtain ⟨c0, h0, ⟨a, -⟩, -, hs0⟩ := fs first rfl hne
          rw [(tnone hfix).1] at a
          exact ⟨c0, h0, a, hs0.trans (tnone hfix).2⟩
        · rename_i hfix
          rw [bind_eq_ok] at hp2
          obtain ⟨p3, hp3, hp2⟩ := hp2
          have e := Result.ok_injective hp2
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨-, -, c0, h0, ae, an⟩ := (tsome hfix).agree ag
          have k3 : Kr False 0#usize p1 p3 := set_arm_kr hp3
          refine ⟨⟨C1, inv_setArm I1 hp3 (fun c0' b' cd th' el' hft hc0' hb' hkb' => by
              rw [h0] at hc0'; cases hc0'; exact an b' cd th' el' hft hb' hkb') (fun hne => ?_),
            hlen2, hstack, hroot1,
            en1.step (set_arm_ext hp3) fun _ _ h => .inl h, fun _ => nz1 fun _ h => by cases h⟩, rs1.congr k3.res⟩
          obtain ⟨c1, h1, ⟨a, sa⟩, te, -⟩ := fs first rfl hne
          refine ⟨c0, c1, h0, h1, .inr ⟨_, ae, a, sa (tsome hfix).2.1⟩, fun c' h => ?_⟩
          rw [h1] at h
          cases h
          exact te
      | Err e =>
        simp only at h4
        have e := Result.ok_injective h4
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨⟨C1, I1, by simp only; omega, fun k t' hk h' => hstk1 k t' hk h', fun hne => ?_, en1,
          fun h0 => nz1 fun _ h => by cases h; exact h0⟩, rs1⟩
        obtain ⟨c0, h0, a⟩ := hroot hne
        exact ⟨c0, ag _ _ h0, a⟩
    · cases Result.ok_injective hb
  · cases Result.ok_injective hb

/-- **`run_tasks`**: the root (the segment's first step) is reached from the start. -/
theorem run_tasks_link {p p' : Prod'} {ar ar' : XA} {start : Usize} {sp : I64}
    {r : core.result.Result U32 U16}
    {C0 : Nat → Option (Call mf sigs atoms)}
    (h : mach_verify.segprod.run_tasks p mf sigs atoms ar start sp = ok (r, p', ar'))
    (I : Inv mf sigs atoms p0 p.steps.val ar C0) (hlp : PB mf p0 p)
    (en0 : EndsInv C0 p.steps.val p.ends.val) (hfree : Free mf start.val) (hrs : ResolverAt mf p)
    (nz0 : NoErr C0) :
    ∃ C : Nat → Option (Call mf sigs atoms), Inv mf sigs atoms p0 p'.steps.val ar' C ∧
      (∀ root, r = .Ok root → root ≠ opt_verify.seg.NONE →
        ∃ c0, C root.val = some c0 ∧ Absorb mf sigs atoms p0 (start.val, sp) c0.entry ∧ c0.start = start) ∧
      EndsInv C p'.steps.val p'.ends.val ∧ ResolverAt mf p' ∧ (∀ root, r = .Ok root → NoErr C) := by
  unfold mach_verify.segprod.run_tasks at h
  rw [bind_eq_ok] at h
  obtain ⟨stack, hstack, h1⟩ := h
  rw [bind_eq_ok] at h1
  obtain ⟨y, hy, h2⟩ := h1
  have Q : RI mf sigs atoms p0 start (start.val, sp) y.1 y.2.1 stack 0#usize y.2.2.1 y.2.2.2 ∧
      ResolverAt mf y.1 := by
    unfold mach_verify.segprod.run_tasks_loop0 at hy
    refine BeamcProofs.Opt.Escape.loop_success
      (fun x => mach_verify.segprod.run_tasks_loop0.body mf sigs atoms x.1 x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (fun x => RI mf sigs atoms p0 start (start.val, sp) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2 ∧
        PB mf p0 x.1 ∧ ResolverAt mf x.1)
      (fun y => RI mf sigs atoms p0 start (start.val, sp) y.1 y.2.1 stack 0#usize y.2.2.1 y.2.2.2 ∧
        ResolverAt mf y.1)
      ?_ ?_ _ y ?_ hy
    · intro x x' hx hb
      obtain ⟨hri, hpb, hrs'⟩ := hx
      obtain ⟨hri', hrs1⟩ := run_tasks_body_link hb hri hpb hfree hrs' rfl
      refine ⟨hri', ?_, hrs1⟩
      obtain ⟨C, I, -⟩ := hri
      exact hpb.rest (run_tasks_loop0_body_orig mf sigs atoms hb I.orig).2.1.rest
    · intro x y hx hb
      have e := run_tasks_loop0_body_done mf sigs atoms hb
      subst e
      obtain ⟨C, I, -, -, hroot, en, nz⟩ := hx.1
      exact ⟨⟨C, I, by simp, fun k t hk => by simp at hk, hroot, en, nz⟩, hx.2.2⟩
    · refine ⟨⟨C0, I, by rw [vec_push_ok hstack]; simp, fun k t hk ht => ?_, fun h => absurd rfl h,
        en0, fun _ => nz0⟩, hlp, hrs⟩
      rw [vec_push_ok hstack] at ht
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp at ht
      subst ht
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  obtain ⟨⟨C, IC, -, -, hroot, enC, nzC⟩, rsC⟩ := Q
  obtain ⟨p1, ar1, root1, err1⟩ := y
  simp only [uncurry_eq] at h2
  split at h2
  · have e := Result.ok_injective h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨C, IC, fun _ h => (by cases h), enC, rsC, fun _ h => (by cases h)⟩
  · rename_i herr
    have e := Result.ok_injective h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨C, IC, fun root hr hne => ?_, enC, rsC, fun _ _ => nzC (err_eq herr)⟩
    cases hr
    exact hroot hne

/-! ### The cuts' starts (`produce`'s `starts` / `sps` loop) -/

/-- **The cuts' starts** (`segprod.rs` `produce`): one start per cut label `l` of `cl`: op 0 at
offset 0 for the entry (`l = 0`), else the label's position `lp[l]` at the framed offset `fr`. -/
def StartsOf (lp : List Usize) (cl : List U32) (fr : I64) (starts : List Usize) (sps : List I64) :
    Prop :=
  starts.length = cl.length ∧ sps.length = cl.length ∧
    ∀ (k : Nat) (l : U32), cl[k]? = some l →
      (l.val = 0 → starts[k]? = some 0#usize ∧ sps[k]? = some 0#i64) ∧
      (l.val ≠ 0 → ∃ x, lp[l.val]? = some x ∧ starts[k]? = some x ∧ sps[k]? = some fr)

/-- The cuts' starts ask nothing of the resolver record: op 0, or a label's position. -/
theorem StartsOf.free {lp : alloc.vec.Vec Usize} {cl : List U32} {fr : I64} {starts : List Usize}
    {sps : List I64} (h : StartsOf lp.val cl fr starts sps) (hl : LP mf lp) :
    ∀ a ∈ starts, Free mf a.val := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨z, nz⟩ := h3 k _ (List.getElem?_eq_getElem (h1 ▸ hk))
  by_cases hz : (cl[k]'(h1 ▸ hk)).val = 0
  · have e := (z hz).1
    rw [List.getElem?_eq_getElem hk] at e
    rw [Option.some.inj e, show (0#usize).val = 0 from by simp]
    exact free_zero mf
  · obtain ⟨x, hx, e, -⟩ := nz hz
    rw [List.getElem?_eq_getElem hk] at e
    rw [Option.some.inj e]
    by_cases hne : x = mach_verify.segprod.NOPOS
    · rw [hne]; exact free_nopos mf
    · obtain ⟨l', hl', -⟩ := hl.2 _ x hx hne
      exact free_label hl'

/-- `produce_loop3`'s invariant at cursor `q`: the first `q` cuts' starts. -/
def StartsUpTo (lp : List Usize) (cl : List U32) (fr : I64) (starts : List Usize) (sps : List I64)
    (q : Nat) : Prop :=
  starts.length = q ∧ sps.length = q ∧ q ≤ cl.length ∧
    ∀ (k : Nat) (l : U32), k < q → cl[k]? = some l →
      (l.val = 0 → starts[k]? = some 0#usize ∧ sps[k]? = some 0#i64) ∧
      (l.val ≠ 0 → ∃ x, lp[l.val]? = some x ∧ starts[k]? = some x ∧ sps[k]? = some fr)

theorem StartsUpTo.snoc {lp : List Usize} {cl : List U32} {fr : I64} {st : List Usize}
    {sp : List I64} {q : Nat} {a : Usize} {b : I64} (I : StartsUpTo lp cl fr st sp q)
    (hq : q < cl.length)
    (hnew : ∀ l : U32, cl[q]? = some l → (l.val = 0 → a = 0#usize ∧ b = 0#i64) ∧
      (l.val ≠ 0 → ∃ x, lp[l.val]? = some x ∧ a = x ∧ b = fr)) :
    StartsUpTo lp cl fr (st ++ [a]) (sp ++ [b]) (q + 1) := by
  obtain ⟨hs, hp, -, ok0⟩ := I
  refine ⟨by simp [hs], by simp [hp], by omega, fun k l hk hkl => ?_⟩
  by_cases hkq : k < q
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact ok0 k l hkq hkl
  · have hk' : k = q := by omega
    have e1 : (st ++ [a])[k]? = some a := by
      rw [List.getElem?_append_right (by omega)]; simp [hs, hk']
    have e2 : (sp ++ [b])[k]? = some b := by
      rw [List.getElem?_append_right (by omega)]; simp [hp, hk']
    rw [e1, e2]
    rw [hk'] at hkl
    obtain ⟨h0, h1⟩ := hnew l hkl
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨rfl, rfl⟩ := h0 hz
      exact ⟨rfl, rfl⟩
    · obtain ⟨x, hx, rfl, rfl⟩ := h1 hz
      exact ⟨_, hx, rfl, rfl⟩

theorem StartsUpTo.done {lp : List Usize} {cl : List U32} {fr : I64} {st : List Usize}
    {sp : List I64} (I : StartsUpTo lp cl fr st sp cl.length) : StartsOf lp cl fr st sp :=
  ⟨I.1, I.2.1, fun k l hkl => I.2.2.2 k l (List.getElem?_eq_some_iff.mp hkl).1 hkl⟩

set_option maxHeartbeats 1000000 in
/-- **One iteration of the starts loop** adds cut `q`'s start. -/
theorem produce_loop3_body_starts {lp : alloc.vec.Vec Usize} {cl : alloc.vec.Vec U32} {fr : I64}
    {st : alloc.vec.Vec Usize} {sp : alloc.vec.Vec I64} {q : Usize}
    {x' : alloc.vec.Vec Usize × alloc.vec.Vec I64 × Usize}
    (inv : StartsUpTo lp.val cl.val fr st.val sp.val q.val)
    (h : mach_verify.segprod.produce_loop3.body lp cl fr st sp q = ok (cont x')) :
    StartsUpTo lp.val cl.val fr x'.1.val x'.2.1.val x'.2.2.val := by
  unfold mach_verify.segprod.produce_loop3.body at h
  by_cases hc : q < alloc.vec.Vec.len cl
  · rw [if_pos hc] at h
    have hql : q.val < cl.val.length := by
      have : (alloc.vec.Vec.len cl).val = cl.val.length := by simp
      have := (show q.val < (alloc.vec.Vec.len cl).val from hc); omega
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
    obtain ⟨l, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have hlv : l.val = (cl.val[q.val]).val := by
      rw [← Result.ok_injective hl]; exact BeamcProofs.Ssa.cast_usize _
    have hcl : ∀ l' : U32, cl.val[q.val]? = some l' → l'.val = l.val := by
      intro l' hl'
      rw [List.getElem?_eq_getElem hql] at hl'
      rw [← Option.some.inj hl', hlv]
    obtain ⟨⟨st1, sp1⟩, hss, h⟩ := (bind_eq_ok _ _ _).mp h
    try simp only [uncurry_eq] at h
    obtain ⟨q1, hq1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    have hq1v : q1.val = q.val + 1 := usize_succ hq1
    show StartsUpTo lp.val cl.val fr st1.val sp1.val q1.val
    rw [hq1v]
    by_cases hl0 : l = 0#usize
    · rw [if_pos hl0] at hss
      obtain ⟨s2, hs2, hss⟩ := (bind_eq_ok _ _ _).mp hss
      obtain ⟨p2, hp2, hss⟩ := (bind_eq_ok _ _ _).mp hss
      have e := Result.ok_injective hss
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [vec_push_ok hs2, vec_push_ok hp2]
      have l0 : l.val = 0 := by simp [hl0]
      refine inv.snoc hql (fun l' hl' => ⟨fun _ => ⟨rfl, rfl⟩, fun hne => ?_⟩)
      exact absurd ((hcl l' hl').trans l0) hne
    · rw [if_neg hl0] at hss
      obtain ⟨i2, hi2, hss⟩ := (bind_eq_ok _ _ _).mp hss
      obtain ⟨hlt2, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
      obtain ⟨s2, hs2, hss⟩ := (bind_eq_ok _ _ _).mp hss
      obtain ⟨p2, hp2, hss⟩ := (bind_eq_ok _ _ _).mp hss
      have e := Result.ok_injective hss
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [vec_push_ok hs2, vec_push_ok hp2]
      have l0 : l.val ≠ 0 := fun hz => hl0 (UScalar.eq_of_val_eq (by simp [hz]))
      refine inv.snoc hql (fun l' hl' => ⟨fun hz => absurd ((hcl l' hl').symm.trans hz) l0,
        fun _ => ⟨_, ?_, rfl, rfl⟩⟩)
      rw [hcl l' hl']
      exact List.getElem?_eq_getElem hlt2
  · rw [if_neg hc] at h
    cases Result.ok_injective h

/-- **The starts loop** (`produce_loop3`, from empty vectors at cursor 0) gives every cut's start. -/
theorem produce_loop3_starts {lp : alloc.vec.Vec Usize} {cl : alloc.vec.Vec U32} {fr : I64}
    {y : alloc.vec.Vec Usize × alloc.vec.Vec I64}
    (h : mach_verify.segprod.produce_loop3 lp cl fr (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new I64) 0#usize = ok y) :
    StartsOf lp.val cl.val fr y.1.val y.2.val := by
  unfold mach_verify.segprod.produce_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Usize × alloc.vec.Vec I64 × Usize) =>
      mach_verify.segprod.produce_loop3.body lp cl fr x.1 x.2.1 x.2.2)
    (fun x => StartsUpTo lp.val cl.val fr x.1.val x.2.1.val x.2.2.val)
    (fun y => StartsOf lp.val cl.val fr y.1.val y.2.val) ?_ ?_
    (alloc.vec.Vec.new Usize, alloc.vec.Vec.new I64, 0#usize) y ?_ h
  · intro x x' hx hb
    exact produce_loop3_body_starts hx hb
  · rintro ⟨a, b, c⟩ y ha hs
    dsimp only at hs ha
    unfold mach_verify.segprod.produce_loop3.body at hs
    by_cases hc : c < alloc.vec.Vec.len cl
    · rw [if_pos hc] at hs
      have hb := hs
      done_absurd
    · rw [if_neg hc] at hs
      have e := Result.ok_injective hs
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hle : cl.val.length ≤ c.val := by
        have : (alloc.vec.Vec.len cl).val = cl.val.length := by simp
        have := (show ¬ c.val < (alloc.vec.Vec.len cl).val from hc); omega
      have hcl : c.val = cl.val.length := by have := ha.2.2.1; omega
      rw [hcl] at ha
      exact ha.done
  · exact ⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], by simp,
      fun k l hk => by simp at hk⟩

/-- `produce`'s copies of the starts loop (one per path of its extraction) are the loop. -/
theorem produce_loop7_eq : mach_verify.segprod.produce_loop7 = mach_verify.segprod.produce_loop3 := by
  funext lp cl fr st sp q
  unfold mach_verify.segprod.produce_loop7 mach_verify.segprod.produce_loop3
    mach_verify.segprod.produce_loop7.body mach_verify.segprod.produce_loop3.body
  rfl

theorem produce_loop11_eq :
    mach_verify.segprod.produce_loop11 = mach_verify.segprod.produce_loop3 := by
  funext lp cl fr st sp q
  unfold mach_verify.segprod.produce_loop11 mach_verify.segprod.produce_loop3
    mach_verify.segprod.produce_loop11.body mach_verify.segprod.produce_loop3.body
  rfl

theorem produce_loop15_eq :
    mach_verify.segprod.produce_loop15 = mach_verify.segprod.produce_loop3 := by
  funext lp cl fr st sp q
  unfold mach_verify.segprod.produce_loop15 mach_verify.segprod.produce_loop3
    mach_verify.segprod.produce_loop15.body mach_verify.segprod.produce_loop3.body
  rfl

/-- **The frame loop** (`produce_loop2`): the frame it finds is that of some `FrameEnter`. -/
theorem produce_loop2_enter {v : alloc.vec.Vec beamc_core.mach.MachOp} {y : Option U32}
    (h : mach_verify.segprod.produce_loop2 v none 0#usize = ok y) :
    ∀ f, y = some f → ∃ k : Nat, v.val[k]? = some (.FrameEnter f) := by
  unfold mach_verify.segprod.produce_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Option U32 × Usize) => mach_verify.segprod.produce_loop2.body v x.1 x.2)
    (fun x => ∀ f, x.1 = some f → ∃ k : Nat, v.val[k]? = some (.FrameEnter f))
    (fun y => ∀ f, y = some f → ∃ k : Nat, v.val[k]? = some (.FrameEnter f)) ?_ ?_
    (none, 0#usize) y (fun f hf => by cases hf) h
  · rintro ⟨fr, k⟩ x' hx hb
    dsimp only at hb hx
    unfold mach_verify.segprod.produce_loop2.body at hb
    by_cases hc : k < alloc.vec.Vec.len v
    · simp only [hc, ↓reduceIte] at hb
      by_cases hn : core.option.Option.is_none fr = true
      · simp only [hn, ↓reduceIte] at hb
        obtain ⟨mo, hmo, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
        obtain ⟨fr1, hfr, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        intro f hf
        dsimp only at hf
        subst hf
        cases hop : v.val[k.val] <;> rw [hop] at hfr <;>
          first
            | exact hx f (Result.ok_injective hfr)
            | (obtain rfl := Option.some.inj (Result.ok_injective hfr)
               exact ⟨k.val, by rw [List.getElem?_eq_getElem hlt, hop]⟩)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hb
        cases Result.ok_injective hb
    · simp only [hc, ↓reduceIte] at hb
      cases Result.ok_injective hb
  · rintro ⟨fr, k⟩ y hx hb
    dsimp only at hb hx
    unfold mach_verify.segprod.produce_loop2.body at hb
    by_cases hc : k < alloc.vec.Vec.len v
    · simp only [hc, ↓reduceIte] at hb
      by_cases hn : core.option.Option.is_none fr = true
      · simp only [hn, ↓reduceIte] at hb
        obtain ⟨mo, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨fr1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact hx
    · simp only [hc, ↓reduceIte] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hx

/-- **The framed offset** (`segprod.rs` `produce`'s `framed`): `-(frame_size as i64)` when the
function has a `FrameEnter` (`p0.frame` is some), else 0; and `p0.frame` is some `FrameEnter`'s. -/
def FramedOf (mf : BeamcCore.Mach.mach.PhysMachFunction) (p0 : mach_verify.segprod.Prod) (fr : I64) :
    Prop :=
  (core.option.Option.is_some p0.frame = true →
    (-. (UScalar.hcast .I64 mf.frame_size) : Result I64) = ok fr) ∧
  (core.option.Option.is_some p0.frame = false → fr = 0#i64) ∧
  ∀ f, p0.frame = some f → ∃ k : Nat, mf.ops.val[k]? = some (.FrameEnter f)

theorem framed_of {b : Bool} {fs : U32} {fr : I64}
    (h : (if b = true then do
        let i4 ← lift (UScalar.hcast .I64 fs)
        -. i4
      else ok 0#i64) = ok fr) :
    (b = true → (-. (UScalar.hcast .I64 fs) : Result I64) = ok fr) ∧ (b = false → fr = 0#i64) := by
  by_cases hb : b = true
  · rw [if_pos hb] at h
    exact ⟨fun _ => by simpa [lift] using h, fun hf => by rw [hb] at hf; cases hf⟩
  · rw [if_neg hb] at h
    exact ⟨fun h' => absurd h' hb, fun _ => (Result.ok_injective h).symm⟩

/-! ### Segments and the whole producer -/

variable (mf sigs atoms) in
/-- **A segment's calls** (against `produce`'s state `p0`): every step has its call, origin and
links, every call reads `p0`'s tables (`Inv.lp`), the first step's call is reached from the
segment's start `st` (its first op and stack offset) and has it as its `start`, and the segment's ends are the calls'
(`EndsInv`). -/
def SegLink (p0 : mach_verify.segprod.Prod) (s : opt_verify.seg.Segment) (ar : XA) (st : Pt) : Prop :=
  ∃ (C : Nat → Option (Call mf sigs atoms)), Inv mf sigs atoms p0 s.steps.val ar C ∧
    (∃ c0, C 0 = some c0 ∧ Absorb mf sigs atoms p0 st c0.entry ∧ c0.start.val = st.1) ∧
    EndsInv C s.steps.val s.ends.val ∧ NoErr C

theorem SegLink.grow {s : opt_verify.seg.Segment} {ar ar' : XA} {st : Pt}
    (h : SegLink mf sigs atoms p0 s ar st) (g : Grows ar ar') : SegLink mf sigs atoms p0 s ar' st := by
  obtain ⟨C, I, h0, en⟩ := h
  exact ⟨C, I.grow g, h0, en⟩

theorem seg_at_link {p p' : Prod'} {ar ar' : XA} {start : Usize} {sp : I64}
    {seg : opt_verify.seg.Segment} {exc : alloc.vec.Vec U32}
    (h : mach_verify.segprod.seg_at p mf sigs atoms ar start sp = ok (.Ok (seg, exc), p', ar'))
    (hlp : PB mf p0 p) (hfree : Free mf start.val) (hrs : ResolverAt mf p) :
    SegLink mf sigs atoms p0 seg ar' (start.val, sp) := by
  unfold mach_verify.segprod.seg_at at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r, p1, ar1⟩, hr, h1⟩ := h
  simp only [uncurry_eq] at h1
  rw [bind_eq_ok] at h1
  obtain ⟨cf, hcf, h2⟩ := h1
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    simp only at h2
    rw [bind_eq_ok] at h2
    obtain ⟨r1, hr1, h3⟩ := h2
    have e := Result.ok_injective h3
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, -, -⟩ := e
    subst e1
    exact absurd rfl (from_residual_err hr1 _)
  | Ok v =>
    obtain ⟨C, IC, hroot, enC, -, nzC⟩ := run_tasks_link hr
      (Inv.nil (mf := mf) (sigs := sigs) (atoms := atoms) (p0 := p0) ar)
      ⟨hlp.1, hlp.2.ri, hlp.2.labelPos, hlp.2.isCut, hlp.2.frame⟩
      ⟨fun x hx => by simp [alloc.vec.Vec.new] at hx, by simp [alloc.vec.Vec.new],
        fun j c hj => by simp at hj⟩ hfree hrs (fun j c e hj => by simp at hj)
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    simp only at h2
    split at h2
    · have e := Result.ok_injective h2
      simp only [Prod.mk.injEq] at e
      cases e.1
    · rename_i hv
      have hv0 : v.val = 0 := by simpa using hv
      rw [bind_eq_ok] at h2
      obtain ⟨v1, hv1, h3⟩ := h2
      rw [clone_vec_id _ _ step_clone] at hv1
      have ev := Result.ok_injective hv1
      subst ev
      rw [bind_eq_ok] at h3
      obtain ⟨v2, hv2, h4⟩ := h3
      rw [clone_vec_id _ _ (fun _ => rfl)] at hv2
      have ev2 := Result.ok_injective hv2
      subst ev2
      rw [bind_eq_ok] at h4
      obtain ⟨v3, -, h5⟩ := h4
      have e := Result.ok_injective h5
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨⟨rfl, -⟩, -, rfl⟩ := e
      have upper : opt_verify.seg.NONE.val = 2 ^ 32 - 1 := by
        unfold opt_verify.seg.NONE core.num.U32.MAX
        rfl
      obtain ⟨c0, h0, a, hs0⟩ := hroot v rfl (fun h => by
        have := congrArg UScalar.val h
        omega)
      rw [hv0] at h0
      exact ⟨C, IC, ⟨c0, h0, a, congrArg _ hs0⟩, enC, nzC _ rfl⟩

/-- `seg_at` keeps the resolver position's fact, whatever it returns. -/
theorem seg_at_res {p p' : Prod'} {ar ar' : XA} {start : Usize} {sp : I64}
    {r : core.result.Result (opt_verify.seg.Segment × alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.seg_at p mf sigs atoms ar start sp = ok (r, p', ar'))
    (hlp : PB mf p0 p) (hfree : Free mf start.val) (hrs : ResolverAt mf p) : ResolverAt mf p' := by
  unfold mach_verify.segprod.seg_at at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r0, p1, ar1⟩, hr, h1⟩ := h
  obtain ⟨-, -, -, -, e1, -⟩ := run_tasks_link hr
      (Inv.nil (mf := mf) (sigs := sigs) (atoms := atoms) (p0 := p0) ar)
      ⟨hlp.1, hlp.2.ri, hlp.2.labelPos, hlp.2.isCut, hlp.2.frame⟩
      ⟨fun x hx => by simp [alloc.vec.Vec.new] at hx, by simp [alloc.vec.Vec.new],
        fun j c hj => by simp at hj⟩ hfree hrs (fun j c e hj => by simp at hj)
  simp only [uncurry_eq] at h1
  rw [bind_eq_ok] at h1
  obtain ⟨cf, -, h2⟩ := h1
  repeat' (first
    | (have e := Result.ok_injective h2
       simp only [Prod.mk.injEq] at e
       rw [← e.2.1]
       exact e1)
    | (rw [bind_eq_ok] at h2
       obtain ⟨_, -, h2⟩ := h2)
    | split at h2)

/-- `seg_at` keeps the label table, whatever it returns. -/
theorem seg_at_lp {p p' : Prod'} {ar ar' : XA} {start : Usize} {sp : I64}
    {r : core.result.Result (opt_verify.seg.Segment × alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.seg_at p mf sigs atoms ar start sp = ok (r, p', ar')) :
    p'.label_pos = p.label_pos := by
  unfold mach_verify.segprod.seg_at at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r0, p1, ar1⟩, hr, h1⟩ := h
  have e1 := (run_tasks_orig mf sigs atoms hr (orig_nil mf sigs atoms ar)).2.1.rest.labelPos
  simp only [uncurry_eq] at h1
  rw [bind_eq_ok] at h1
  obtain ⟨cf, -, h2⟩ := h1
  repeat' (first
    | (have e := Result.ok_injective h2
       simp only [Prod.mk.injEq] at e
       rw [← e.2.1]
       exact e1)
    | (rw [bind_eq_ok] at h2
       obtain ⟨_, -, h2⟩ := h2)
    | split at h2)

/-- `seg_at` keeps the producer's register roles, label table, cuts and frame. -/
theorem seg_at_rest {p p' : Prod'} {ar ar' : XA} {start : Usize} {sp : I64}
    {r : core.result.Result (opt_verify.seg.Segment × alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.seg_at p mf sigs atoms ar start sp = ok (r, p', ar')) :
    Rest p p' := by
  unfold mach_verify.segprod.seg_at at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r0, p1, ar1⟩, hr, h1⟩ := h
  have e1 := (run_tasks_orig mf sigs atoms hr (orig_nil mf sigs atoms ar)).2.1.rest
  simp only [uncurry_eq] at h1
  rw [bind_eq_ok] at h1
  obtain ⟨cf, -, h2⟩ := h1
  repeat' (first
    | (have e := Result.ok_injective h2
       simp only [Prod.mk.injEq] at e
       rw [← e.2.1]
       exact ⟨e1.ri, e1.labelPos, e1.isCut, e1.frame⟩)
    | (rw [bind_eq_ok] at h2
       obtain ⟨_, -, h2⟩ := h2)
    | split at h2)

variable (mf sigs atoms) in
/-- **The segments at their cuts' starts** (`all_segs`: segment `k` starts at `starts[k]` with
offset `sps[k]`). -/
def SegsAt (p0 : mach_verify.segprod.Prod) (segs : List opt_verify.seg.Segment) (ar : XA)
    (starts : Slice Usize) (sps : Slice I64) : Prop :=
  ∀ (k : Nat) s, segs[k]? = some s → ∃ (a : Usize) (b : I64), starts.val[k]? = some a ∧
    sps.val[k]? = some b ∧
    SegLink mf sigs atoms p0 s ar (a.val, b)

variable (mf sigs atoms) in
/-- **Every segment at some cut's start** (whatever `seg_at` refused on the way). -/
def SegsSome (p0 : mach_verify.segprod.Prod) (segs : List opt_verify.seg.Segment) (ar : XA)
    (starts : Slice Usize) (sps : Slice I64) : Prop :=
  ∀ s ∈ segs, ∃ (k : Nat) (a : Usize) (b : I64), starts.val[k]? = some a ∧ sps.val[k]? = some b ∧
    SegLink mf sigs atoms p0 s ar (a.val, b)

variable (mf sigs atoms) in
/-- `all_segs`' loop invariant at cursor `c`: no more segments than cuts visited, and exactly one
per cut (at its index) while no `seg_at` was refused. -/
def AllI (p0 p : mach_verify.segprod.Prod) (segs : List opt_verify.seg.Segment) (ar : XA)
    (starts : Slice Usize) (sps : Slice I64) (c : Nat) : Prop :=
  SegsSome mf sigs atoms p0 segs ar starts sps ∧ segs.length ≤ c ∧ c ≤ starts.val.length ∧
    (segs.length = c → SegsAt mf sigs atoms p0 segs ar starts sps) ∧ PB mf p0 p ∧ ResolverAt mf p

theorem all_segs_body_link {starts : Slice Usize} {sps : Slice I64} {p : Prod'}
    {ar : XA} {segs : alloc.vec.Vec opt_verify.seg.Segment}
    {excs : alloc.vec.Vec (alloc.vec.Vec U32)} {err : U16} {c : Usize}
    {x' : Prod' × XA × alloc.vec.Vec opt_verify.seg.Segment ×
      alloc.vec.Vec (alloc.vec.Vec U32) × U16 × Usize}
    (hb : mach_verify.segprod.all_segs_loop.body mf sigs atoms starts sps p ar segs excs err c =
      ok (cont x'))
    (hfree : ∀ a ∈ starts.val, Free mf a.val)
    (o : AllI mf sigs atoms p0 p segs.val ar starts sps c.val) :
    AllI mf sigs atoms p0 x'.1 x'.2.2.1.val x'.2.1 starts sps x'.2.2.2.2.2.val := by
  obtain ⟨os, hle, hc0, hat, hlp, hrs⟩ := o
  unfold mach_verify.segprod.all_segs_loop.body at hb
  by_cases hc : c < Slice.len starts
  · simp only [hc, ↓reduceIte] at hb
    have hcl : c.val < starts.val.length := by
      have : (Slice.len starts).val = starts.val.length := by simp
      have := (show c.val < (Slice.len starts).val from hc); omega
    by_cases he : err = 0#u16
    · simp only [he, ↓reduceIte] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨i1, hi1, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨i2, hi2, h2⟩ := h1
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1⟩, hs, h3⟩ := h2
      simp only [uncurry_eq] at h3
      rw [bind_eq_ok] at h3
      obtain ⟨⟨segs1, excs1, err1⟩, hq, h4⟩ := h3
      simp only [uncurry_eq] at h4
      rw [bind_eq_ok] at h4
      obtain ⟨c1, hc1, h5⟩ := h4
      have e := Result.ok_injective h5
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have hc1v : c1.val = c.val + 1 := by exact usize_succ hc1
      obtain ⟨hl1, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
      obtain ⟨hl2, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi2
      have g := seg_at_grows mf sigs atoms hs
      have hfr := hfree _ (List.getElem_mem hl1)
      have hlp1 : PB mf p0 p1 ∧ ResolverAt mf p1 :=
        ⟨hlp.rest (seg_at_rest hs), seg_at_res hs hlp hfr hrs⟩
      cases r with
      | Ok v =>
        obtain ⟨seg, exc⟩ := v
        have os1 := seg_at_link hs hlp hfr hrs
        simp only [uncurry_eq] at hq
        rw [bind_eq_ok] at hq
        obtain ⟨segs2, hsegs2, hq⟩ := hq
        rw [bind_eq_ok] at hq
        obtain ⟨excs2, -, hq⟩ := hq
        have e := Result.ok_injective hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -⟩ := e
        have hv := vec_push_ok hsegs2
        refine ⟨fun s hs' => ?_, ?_, by rw [hc1v]; omega, fun hlen => ?_, hlp1⟩
        · rw [hv] at hs'
          rcases List.mem_append.mp hs' with hs' | hs'
          · obtain ⟨k, a, b, ha, hb, l⟩ := os s hs'
            exact ⟨k, a, b, ha, hb, l.grow g⟩
          · rw [List.mem_singleton.mp hs']
            exact ⟨c.val, _, _, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, os1⟩
        · rw [hv, hc1v]; simp; omega
        · have hlen0 : segs.val.length = c.val := by rw [hv, hc1v] at hlen; simpa using hlen
          intro k s hks
          rw [hv] at hks
          by_cases hk : k < segs.val.length
          · rw [List.getElem?_append_left hk] at hks
            obtain ⟨a, b, ha, hb, l⟩ := hat hlen0 k s hks
            exact ⟨a, b, ha, hb, l.grow g⟩
          · rw [List.getElem?_append_right (by omega)] at hks
            have hk' : k = c.val := by
              have := (List.getElem?_eq_some_iff.mp hks).1; simp at this; omega
            subst hk'
            rw [hlen0] at hks
            simp at hks
            subst hks
            exact ⟨_, _, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, os1⟩
      | Err e =>
        simp only at hq
        have e := Result.ok_injective hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -⟩ := e
        refine ⟨fun s hs' => ?_, by dsimp only; rw [hc1v]; omega, by rw [hc1v]; omega,
          fun hlen => by dsimp only at hlen; rw [hc1v] at hlen; omega, hlp1⟩
        obtain ⟨k, a, b, ha, hb, l⟩ := os s hs'
        exact ⟨k, a, b, ha, hb, l.grow g⟩
    · simp only [he, ↓reduceIte] at hb
      cases Result.ok_injective hb
  · simp only [hc, ↓reduceIte] at hb
    cases Result.ok_injective hb

theorem all_segs_link {p p' : Prod'} {ar ar' : XA} {starts : Slice Usize}
    {sps : Slice I64} {segs : alloc.vec.Vec opt_verify.seg.Segment}
    {excs : alloc.vec.Vec (alloc.vec.Vec U32)}
    (h : mach_verify.segprod.all_segs p mf sigs atoms ar starts sps = ok (.Ok (segs, excs), p', ar'))
    (hlp : PB mf p0 p) (hfree : ∀ a ∈ starts.val, Free mf a.val) (hrs : ResolverAt mf p) :
    SegsSome mf sigs atoms p0 segs.val ar' starts sps ∧
      (segs.val.length = starts.val.length → SegsAt mf sigs atoms p0 segs.val ar' starts sps) := by
  unfold mach_verify.segprod.all_segs at h
  rw [bind_eq_ok] at h
  obtain ⟨y, hy, h1⟩ := h
  have Q : SegsSome mf sigs atoms p0 y.2.2.1.val y.2.1 starts sps ∧
      (y.2.2.2.2 = 0#u16 → y.2.2.1.val.length = starts.val.length →
        SegsAt mf sigs atoms p0 y.2.2.1.val y.2.1 starts sps) := by
    unfold mach_verify.segprod.all_segs_loop at hy
    refine BeamcProofs.Opt.Escape.loop_success
      (fun x => mach_verify.segprod.all_segs_loop.body mf sigs atoms starts sps x.1 x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (fun x => AllI mf sigs atoms p0 x.1 x.2.2.1.val x.2.1 starts sps x.2.2.2.2.2.val)
      (fun y => SegsSome mf sigs atoms p0 y.2.2.1.val y.2.1 starts sps ∧
        (y.2.2.2.2 = 0#u16 → y.2.2.1.val.length = starts.val.length →
          SegsAt mf sigs atoms p0 y.2.2.1.val y.2.1 starts sps))
      ?_ ?_ (p, ar, alloc.vec.Vec.new opt_verify.seg.Segment, alloc.vec.Vec.new (alloc.vec.Vec U32),
        0#u16, 0#usize) y
      ⟨fun s hs => by simp [alloc.vec.Vec.new] at hs, by simp [alloc.vec.Vec.new],
        by simp, fun _ k s hk => by simp [alloc.vec.Vec.new] at hk, hlp, hrs⟩ hy
    · intro x x' hx hb
      exact all_segs_body_link hb hfree hx
    · intro x y hx hb
      obtain ⟨os, hle, hcl, hat, -⟩ := hx
      have e := all_segs_body_done mf sigs atoms hb
      subst e
      refine ⟨os, fun he hlen => hat ?_⟩
      unfold mach_verify.segprod.all_segs_loop.body at hb
      by_cases hc : x.2.2.2.2.2 < Slice.len starts
      · simp only [hc, ↓reduceIte] at hb
        have he' : x.2.2.2.2.1 = 0#u16 := he
        rw [if_pos he'] at hb
        done_absurd
      · have : ¬ x.2.2.2.2.2.val < starts.val.length := by
          intro h'; apply hc
          show x.2.2.2.2.2.val < (Slice.len starts).val
          simpa using h'
        try simp only at hlen ⊢
        omega
  simp only [uncurry_eq] at h1
  split at h1
  · have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    cases e.1
  · rename_i herr
    have e := Result.ok_injective h1
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨⟨hs, -⟩, -, rfl⟩ := e
    subst hs
    exact ⟨Q.1, Q.2 (UScalar.eq_of_val_eq (by simpa using herr))⟩

theorem all_segs_link_out {p : Prod'} {ar : XA} {starts : Slice Usize}
    {sps : Slice I64}
    {x : core.result.Result (alloc.vec.Vec opt_verify.seg.Segment ×
      alloc.vec.Vec (alloc.vec.Vec U32)) U16 × Prod' × XA}
    {val : alloc.vec.Vec opt_verify.seg.Segment × alloc.vec.Vec (alloc.vec.Vec U32)}
    (h : mach_verify.segprod.all_segs p mf sigs atoms ar starts sps = ok x)
    (hc : x.1 = .Ok val) (hlp : PB mf p0 p) (hfree : ∀ a ∈ starts.val, Free mf a.val)
    (hrs : ResolverAt mf p) :
    SegsSome mf sigs atoms p0 val.1.val x.2.2 starts sps ∧
      (val.1.val.length = starts.val.length → SegsAt mf sigs atoms p0 val.1.val x.2.2 starts sps) := by
  obtain ⟨r, p', ar'⟩ := x
  simp only at hc
  subst hc
  exact all_segs_link h hlp hfree hrs

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref
  exact Slice.from_val _ _

/-- **Op 0 is no `Label` the cut table has no cut for** (CUT-LABELS). -/
def EntryCutLabel (mf : BeamcCore.Mach.mach.PhysMachFunction) (co : List U32) : Prop :=
  ∀ l : U32, mf.ops.val[0]? = some (.Label l) → ∃ c, co[l.val]? = some c ∧ c ≠ opt_verify.seg.NONE

/-- `produce` refuses the others (`ERR_ENTRY_LABEL`). -/
theorem entry_cut_label {co : alloc.vec.Vec U32} {b : Bool}
    (h : mach_verify.segprod.entry_label_uncut mf (alloc.vec.Vec.deref co) = ok b) (hb : ¬ b = true) :
    EntryCutLabel mf co.val := by
  intro l hl
  obtain ⟨h0, e0⟩ := List.getElem?_eq_some_iff.mp hl
  unfold mach_verify.segprod.entry_label_uncut at h
  obtain ⟨e, he, h⟩ := (bind_eq_ok _ _ _).mp h
  have hne : ¬ e = true := by
    intro et
    subst et
    unfold alloc.vec.Vec.is_empty at he
    have he := Result.ok_injective he
    have hnil : mf.ops.val = [] := by simpa using he
    rw [hnil] at h0
    exact absurd h0 (Nat.not_lt_zero _)
  rw [if_neg hne] at h
  obtain ⟨op, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, eo⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hop
  have eop : op = .Label l := by rw [eo, ← e0]; rfl
  subst eop
  have hv : (UScalar.cast .Usize l : Usize).val = l.val :=
    BeamcProofs.Ssa.cast_usize l
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, ec⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hc
    refine ⟨c, ?_, fun e => hb ?_⟩
    · have h1 := List.getElem?_eq_getElem hlt
      rw [← ec, vec_deref_val, hv] at h1
      exact h1
    · rw [← Result.ok_injective h]
      simpa using e
  · exact absurd (Result.ok_injective h).symm hb

/-- **`cut_of` maps no label at or past the block count**: the cuts loop goes over the blocks, and the entry's own cut
is label 0's. -/
theorem produce_cut_high {nb nl i3 : Usize} {cuts : Slice (U32 × U32)}
    {lp1 : alloc.vec.Vec Usize} {co0 cl0 : alloc.vec.Vec U32}
    {y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {x : alloc.vec.Vec Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h0 : ¬ nb = 0#usize)
    (hco : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) (alloc.vec.Vec.len lp1)
      opt_verify.seg.NONE = ok co0)
    (hcl : alloc.vec.Vec.push (alloc.vec.Vec.new U32) 0#u32 = ok cl0)
    (hl1 : mach_verify.segprod.produce_loop1 nb cuts lp1 co0 cl0 cl0 1#usize = ok y)
    (h7 : (if (i3 != mach_verify.segprod.NOPOS) = true then do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) y.1 0#usize
        let i4 ← lift (UScalar.cast .U32 nl)
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) lp1 nl
        let i5 ← lift (UScalar.cast .U32 nl)
        let cut_labels3 ← alloc.vec.Vec.push y.2.1 i5
        let cut_blocks2 ← alloc.vec.Vec.push y.2.2 0#u32
        let label_pos3 := index_mut_back1 i3
        let cut_of3 := index_mut_back i4
        ok (label_pos3, cut_of3, cut_labels3, cut_blocks2)
      else ok (lp1, y.1, y.2.1, y.2.2)) = ok x)
    (hnb : nb.val < 2 ^ 32) :
    ∀ (l : Nat) (c : U32), nb.val ≤ l → x.2.1.val[l]? = some c → c = opt_verify.seg.NONE := by
  have hn0 : nb.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
  have c0 : CutsI nb.val lp1.val co0.val cl0.val := by
    refine ⟨fun l hl => ?_, fun l c hl hc => ?_⟩
    · rw [vec_push_ok hcl] at hl
      left
      have hl' : l = 0#u32 := by simpa [alloc.vec.Vec.new] using hl
      rw [hl']
      rfl
    · exact absurd (resize_none hco c (List.mem_of_getElem? hl)) hc
  obtain ⟨p1, p2⟩ := produce_loop1_cuts hnb c0 (by simp) hl1
  have high : ∀ (l : Nat) (c : U32), nb.val ≤ l → y.1.val[l]? = some c → c = opt_verify.seg.NONE := by
    intro l c hl hc
    by_contra hne
    obtain ⟨m, q1, q2⟩ := p2 l c hc hne
    rcases p1 c m with h | h
    · exact q1 h
    · have := h.1
      omega
  split at h7
  · obtain ⟨pr, hpr, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨-, hset⟩ := vec_index_mut_ok hpr
    obtain ⟨a, f⟩ := pr
    dsimp only at h7 hset
    obtain ⟨i4, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨pr2, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨a2, f2⟩ := pr2
    obtain ⟨i5, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cl3, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    obtain ⟨cb2, -, h7⟩ := (bind_eq_ok _ _ _).mp h7
    have e := Result.ok_injective h7
    subst e
    intro l c hl hc
    change (f i4).val[l]? = some c at hc
    have z0 : (0#usize : Usize).val = 0 := by simp
    rw [hset i4, List.getElem?_set_ne (by omega)] at hc
    exact high l c hl hc
  · have e := Result.ok_injective h7
    subst e
    exact high

/-- Packing `produce_link`'s conclusion from `all_segs`' and the starts loop's. -/
theorem link_pack {target : BeamcCore.Opt.Target} {p0 : mach_verify.segprod.Prod}
    {stV : alloc.vec.Vec Usize} {spV : alloc.vec.Vec I64} {fr : I64}
    {segs : List opt_verify.seg.Segment} {arF : XA} {cl : List U32}
    (hsg : SegsSome mf sigs atoms p0 segs arF (alloc.vec.Vec.deref stV) (alloc.vec.Vec.deref spV) ∧
      (segs.length = (alloc.vec.Vec.deref stV).val.length →
        SegsAt mf sigs atoms p0 segs arF (alloc.vec.Vec.deref stV) (alloc.vec.Vec.deref spV)))
    (hst : StartsOf p0.label_pos.val cl fr stV.val spV.val) (hfr : FramedOf mf p0 fr)
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
      mach_verify.segprod.regs_of ri = ok p0.ri) (hlok : LabelsOK mf)
    {nb : Usize} (htab : nb.val < 2 ^ 32 →
      ∃ nl, (nl = mf.num_labels.val ∨ nl = nb.val) ∧ CutTab mf nl p0.label_pos.val p0.cut_of.val cl)
    (hel : EntryCutLabel mf p0.cut_of.val)
    (hscan : ScanTab mf p0.label_pos.val)
    (hframe : mach_verify.segprod.produce_loop2 mf.ops none 0#usize = ok p0.frame)
    (hhigh : nb.val < 2 ^ 32 → ∀ (l : Nat) (c : U32), nb.val ≤ l → p0.cut_of.val[l]? = some c → c = opt_verify.seg.NONE) :
    LabelsOK mf ∧ (∃ (p0 : mach_verify.segprod.Prod) (starts : Slice Usize) (sps : Slice I64) (fr : I64),
      (∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
        mach_verify.segprod.regs_of ri = ok p0.ri) ∧
      FramedOf mf p0 fr ∧ StartsOf p0.label_pos.val cl fr starts.val sps.val ∧
      SegsSome mf sigs atoms p0 segs arF starts sps ∧
      (segs.length = cl.length → SegsAt mf sigs atoms p0 segs arF starts sps) ∧
      (nb.val < 2 ^ 32 →
        ∃ nl, (nl = mf.num_labels.val ∨ nl = nb.val) ∧ CutTab mf nl p0.label_pos.val p0.cut_of.val cl) ∧
      EntryCutLabel mf p0.cut_of.val ∧
      ScanTab mf p0.label_pos.val ∧ mach_verify.segprod.produce_loop2 mf.ops none 0#usize = ok p0.frame ∧
      (nb.val < 2 ^ 32 → ∀ (l : Nat) (c : U32), nb.val ≤ l → p0.cut_of.val[l]? = some c → c = opt_verify.seg.NONE)) :=
  ⟨hlok, ⟨p0, alloc.vec.Vec.deref stV, alloc.vec.Vec.deref spV, fr, hri, hfr,
    by rw [vec_deref_val, vec_deref_val]; exact hst, hsg.1,
    fun e => hsg.2 (by rw [vec_deref_val]; exact e.trans hst.1.symm), htab, hel, hscan, hframe, hhigh⟩⟩

set_option maxHeartbeats 3000000 in
/-- **Layer 3 (`segSound_link`)**: every segment the producer returns assigns each step the
`one_op` call that pushed it (its origin, against the producer's final arena) and links each step
only to steps whose calls follow its own call; every call reads the producer's state `p0` (its
register roles `regs_of (reg_info target)`, label table, cuts and frame: `Inv.lp`); and each
segment's first step's call is reached from a cut's start, the starts being `produce`'s own
(`StartsOf`: for cut label `l` of `out.cut_labels`, op 0 at offset 0 when `l = 0`, else
`p0.label_pos[l]` at the framed offset `fr`, `FramedOf`): every segment from some cut's start
(`SegsSome`), and segment `k` from cut `k`'s when there are as many segments as cuts (`SegsAt`;
`all_segs` stops at the first refused cut, so fewer segments than cuts means a refusal). The label table is the
scan's (`ScanTab`), `p0.frame` the first `FrameEnter`'s (`produce_loop2`), and no label past the blocks has a cut. -/
theorem produce_link_scan {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    LabelsOK mf ∧ (∃ (p0 : mach_verify.segprod.Prod) (starts : Slice Usize) (sps : Slice I64) (fr : I64),
      (∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
        mach_verify.segprod.regs_of ri = ok p0.ri) ∧
      FramedOf mf p0 fr ∧ StartsOf p0.label_pos.val out.cut_labels.val fr starts.val sps.val ∧
      SegsSome mf sigs atoms p0 out.segs.val arF starts sps ∧
      (out.segs.val.length = out.cut_labels.val.length →
        SegsAt mf sigs atoms p0 out.segs.val arF starts sps) ∧
      (nb.val < 2 ^ 32 →
        ∃ nl, (nl = mf.num_labels.val ∨ nl = nb.val) ∧ CutTab mf nl p0.label_pos.val p0.cut_of.val out.cut_labels.val) ∧
      EntryCutLabel mf p0.cut_of.val ∧
      ScanTab mf p0.label_pos.val ∧ mach_verify.segprod.produce_loop2 mf.ops none 0#usize = ok p0.frame ∧
      (nb.val < 2 ^ 32 → ∀ (l : Nat) (c : U32), nb.val ≤ l → p0.cut_of.val[l]? = some c → c = opt_verify.seg.NONE)) := by
  unfold mach_verify.segprod.produce at h
  rw [bind_eq_ok] at h
  obtain ⟨b, -, h⟩ := h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    cases e.1
  · rw [if_neg hb] at h
    by_cases hn : nb = 0#usize
    · rw [if_pos hn] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      cases e.1
    · rw [if_neg hn] at h
      -- the first test by hand: `split` on the whole body exceeds `simp`'s step limit
      rw [ite_eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      repeat' (first
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq] at e
           obtain ⟨e1, -⟩ := e
           subst e1
           revert hx
           cases ‹core.result.Result Never U16› with
           | Ok n => cases n
           | Err e => intro hx; exact absurd rfl (from_residual_err hx out))
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
           obtain ⟨rfl, rfl⟩ := e
           clear h)
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq] at e
           cases e.1
           done)
        | (rw [bind_eq_ok] at h
           obtain ⟨x, hx, h⟩ := h
           try simp only [uncurry_eq] at h)
        | (split at h)
        | (simp only [uncurry_eq] at h)
        | (simp only at h))

      all_goals
        have hs3 := produce_loop3_starts (by
          first
            | assumption
            | (rw [← produce_loop7_eq]; assumption)
            | (rw [← produce_loop11_eq]; assumption)
            | (rw [← produce_loop15_eq]; assumption))
        have hfr := framed_of ‹_›
        have hen := produce_loop2_enter (v := mf.ops) (by
          first
            | assumption
            | (rw [← produce_loop6_eq]; assumption)
            | (rw [← produce_loop10_eq]; assumption)
            | (rw [← produce_loop14_eq]; assumption))
        have hlp := produce_label_lp ‹_› ‹_› ‹_› ‹_› (by
          first
            | assumption
            | (rw [← produce_loop4_eq]; assumption)
            | (rw [← produce_loop8_eq]; assumption)
            | (rw [← produce_loop12_eq]; assumption)) ‹_› ‹_› (by assumption)
        have hsg := all_segs_link_out ‹_› (branch_continue ‹_›) ⟨hlp.1, Rest.refl _⟩
          (by rw [vec_deref_val]; exact hs3.free hlp.1) (fun h => absurd rfl h)
        have htab := produce_cut_tab hn ‹_› ‹_› ‹_› ‹_› (by
          first
            | assumption
            | (rw [← produce_loop4_eq]; assumption)
            | (rw [← produce_loop8_eq]; assumption)
            | (rw [← produce_loop12_eq]; assumption)) ‹_› ‹_› (by
          first
            | assumption
            | (rw [← produce_loop5_eq]; assumption)
            | (rw [← produce_loop9_eq]; assumption)
            | (rw [← produce_loop13_eq]; assumption)) ‹_› ‹_›
        have hscan := produce_scan_tab ‹_› ‹_› ‹_› ‹_› (by
          first
            | assumption
            | (rw [← produce_loop4_eq]; assumption)
            | (rw [← produce_loop8_eq]; assumption)
            | (rw [← produce_loop12_eq]; assumption)) ‹_› ‹_› (by assumption)
        exact link_pack hsg hs3 ⟨hfr.1, hfr.2, hen⟩ ⟨_, ‹_›, ‹_›⟩ hlp.2 (fun hlt => ⟨_, htab hlt⟩)
          (entry_cut_label ‹_› ‹_›) hscan (by
          first
            | assumption
            | (rw [← produce_loop6_eq]; assumption)
            | (rw [← produce_loop10_eq]; assumption)
            | (rw [← produce_loop14_eq]; assumption))
          (produce_cut_high hn ‹_› ‹_› (by
          first
            | assumption
            | (rw [← produce_loop5_eq]; assumption)
            | (rw [← produce_loop9_eq]; assumption)
            | (rw [← produce_loop13_eq]; assumption)) ‹_›)

/-- `produce_link_scan` without the scans. -/
theorem produce_link_tab {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    LabelsOK mf ∧ (∃ (p0 : mach_verify.segprod.Prod) (starts : Slice Usize) (sps : Slice I64) (fr : I64),
      (∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
        mach_verify.segprod.regs_of ri = ok p0.ri) ∧
      FramedOf mf p0 fr ∧ StartsOf p0.label_pos.val out.cut_labels.val fr starts.val sps.val ∧
      SegsSome mf sigs atoms p0 out.segs.val arF starts sps ∧
      (out.segs.val.length = out.cut_labels.val.length →
        SegsAt mf sigs atoms p0 out.segs.val arF starts sps) ∧
      (nb.val < 2 ^ 32 →
        ∃ nl, (nl = mf.num_labels.val ∨ nl = nb.val) ∧ CutTab mf nl p0.label_pos.val p0.cut_of.val out.cut_labels.val) ∧
      EntryCutLabel mf p0.cut_of.val) := by
  refine ⟨(produce_link_scan h).1, ?_⟩
  obtain ⟨p0, starts, sps, fr, h1, h2, h3, h4, h5, h6, h7, -⟩ := (produce_link_scan h).2
  exact ⟨p0, starts, sps, fr, h1, h2, h3, h4, h5, h6, h7⟩

/-- `produce_link_tab` without the cut table. -/
theorem produce_link {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    LabelsOK mf ∧ (∃ (p0 : mach_verify.segprod.Prod) (starts : Slice Usize) (sps : Slice I64) (fr : I64),
      (∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
        mach_verify.segprod.regs_of ri = ok p0.ri) ∧
      FramedOf mf p0 fr ∧ StartsOf p0.label_pos.val out.cut_labels.val fr starts.val sps.val ∧
      SegsSome mf sigs atoms p0 out.segs.val arF starts sps ∧
      (out.segs.val.length = out.cut_labels.val.length →
        SegsAt mf sigs atoms p0 out.segs.val arF starts sps)) := by
  refine ⟨(produce_link_tab h).1, ?_⟩
  obtain ⟨p0, starts, sps, fr, h1, h2, h3, h4, h5, -⟩ := (produce_link_tab h).2
  exact ⟨p0, starts, sps, fr, h1, h2, h3, h4, h5⟩

/-- **E2-SEGSOUND-PREMISES (1)-(2) on the cut route**: an accepted `produce` (its labels check,
`ERR_LABELS`) gives `LabelsOK mf`: every `Label l` below `num_labels`, each bound once. -/
theorem produce_labels {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    LabelsOK mf :=
  (produce_link h).1

private theorem small_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {nb i nl i1 : Usize}
    (h1 : lift (UScalar.cast .Usize mf.num_labels) = ok i)
    (h2 : (if i > nb then ok (UScalar.cast .Usize mf.num_labels) else ok nb) = ok nl)
    (h3 : lift (UScalar.cast .Usize opt_verify.seg.NONE) = ok i1) (h : ¬ nl ≥ i1) :
    nb.val + 1 < 2 ^ 32 ∧ mf.num_labels.val + 1 < 2 ^ 32 := by
  have cv : ∀ x : U32, (UScalar.cast UScalarTy.Usize x).val = x.val := fun x =>
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  simp only [lift] at h1 h3
  have e1 := cv mf.num_labels
  rw [Result.ok_injective h1] at e1
  have e3 := cv opt_verify.seg.NONE
  rw [Result.ok_injective h3] at e3
  have hN := seg_none_u32
  have hlt : ¬ i1.val ≤ nl.val := h
  split at h2
  · rename_i hg
    have hg' : nb.val < i.val := hg
    have e := cv mf.num_labels
    rw [Result.ok_injective h2] at e
    omega
  · rename_i hg
    have hg' : ¬ nb.val < i.val := hg
    have e := congrArg UScalar.val (Result.ok_injective h2)
    omega

set_option maxHeartbeats 3000000 in
/-- **An accepted `produce` has fewer than `2 ^ 32 - 1` blocks and labels**: it refuses a count that reaches `NONE`
(`ERR_LABELS`). -/
theorem produce_small {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    nb.val + 1 < 2 ^ 32 ∧ mf.num_labels.val + 1 < 2 ^ 32 := by
  unfold mach_verify.segprod.produce at h
  rw [bind_eq_ok] at h
  obtain ⟨b, -, h⟩ := h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    cases e.1
  · rw [if_neg hb] at h
    by_cases hn : nb = 0#usize
    · rw [if_pos hn] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      cases e.1
    · rw [if_neg hn] at h
      rw [ite_eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      -- up to the test against `NONE`
      repeat' (first
        | exact small_of ‹_› ‹_› ‹_› ‹_›
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq] at e
           cases e.1
           done)
        | (rw [bind_eq_ok] at h
           obtain ⟨x, hx, h⟩ := h)
        | (split at h))

end BeamcProofs.CertCheck.SegprodTrace
