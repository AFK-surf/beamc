import BeamcProofs.CertCheck.ApplyGcMem

/-!
# `apply_gc` accepted: what the new state is

`apply_gc_spec`: an accepted collection is `gc_boundary` (#1754) at `saved = with_csrs kept`:
loop 0 (a `Chain` with the old reads, every carried root slot `RootCarry`), loop 1 (arena growth
only, every carried CSR home `CsrCarry`), the register loop (every register `RegOK`: kept with
`Keep`, or a new `Fresh`), the fact filter (tags / terms / sizes of held nodes); then `new_epoch`
(the epoch registers are the new registers), the carried words as the new memory and its facts
(`mem_facts`), and (heap register, `room > 0`) a read of the heap register.

The base of the collection, `(ar1, st1)`, is the state after loops 0 and 1.
-/

namespace BeamcProofs.CertCheck.ApplyGcSpec
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Held RootHeld FreshGrow ubS filter_tags filter_terms filter_sizes
  filter_ctx_slots
  loop2_spec)
open BeamcProofs.CertCheck.ApplyGcMem

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

theorem clone_val {α} {v w : alloc.vec.Vec α}
    (h : alloc.vec.CloneVec.clone (BuiltinClone α) v = ok w) : w.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  have sp := Slice.clone_spec (clone := (BuiltinClone α).clone) (s := v.slice) (fun _ _ => rfl)
  rw [hs] at sp
  have e := (Aeneas.Std.WP.spec_ok _).mp sp
  subst e
  rw [← Result.ok_injective h]

/-! ## What a collection records of the epoch it closes (`closed_epoch`, `record_moved`) -/

/-- **The closed epoch's snapshot** is the base's: its memory, the heap register's node, and the room left. -/
def ClosedAt (st : MState) (c : certcheck_mach.Past) : Prop :=
  c.epoch = st.epoch ∧ c.mem.val = st.mem.val ∧
  (c.heap = ssa_sym.sym.NONE ∨ RegHolds st st.heap_reg.val c.heap.val) ∧
  ((c.heap0 = ssa_sym.sym.NONE ∧ c.room = 0#i64) ∨
    (c.heap0 = st.heap0 ∧ c.room = st.room ∧ st.heap_reg ≠ ssa_sym.sym.NONE ∧ 0#i64 < st.room))

theorem closed_epoch_spec {st : MState} {c : certcheck_mach.Past}
    (h : certcheck_mach.closed_epoch st = ok c) : ClosedAt st c := by
  unfold certcheck_mach.closed_epoch at h
  try dsimp only at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hp, hhp, h⟩ := (bind_eq_ok (α := U32) _ _ _).mp h
  have hh : hp = ssa_sym.sym.NONE ∨ RegHolds st st.heap_reg.val hp.val := by
    split at hhp
    · obtain ⟨⟨a, b⟩, hb, hhp⟩ := (bind_eq_ok _ _ _).mp hhp
      obtain ⟨hl, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
      change (if a = st.heap_reg then ok b else ok ssa_sym.sym.NONE) = ok hp at hhp
      split at hhp
      · rename_i ha
        have e := Result.ok_injective hhp
        subst e
        exact .inr ⟨(a, b), by rw [he]; exact List.getElem_mem hl, by rw [← ha], rfl⟩
      · exact .inl (Result.ok_injective hhp).symm
    · exact .inl (Result.ok_injective hhp).symm
  split at h
  · obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    subst e
    exact ⟨rfl, clone_val hm, hh, .inl ⟨rfl, rfl⟩⟩
  · rename_i hreg
    split at h
    · obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      subst e
      exact ⟨rfl, clone_val hm, hh, .inl ⟨rfl, rfl⟩⟩
    · rename_i hroom
      obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      subst e
      exact ⟨rfl, clone_val hm, hh, .inr ⟨rfl, rfl, hreg, by scalar_tac⟩⟩

/-- A name recorded for the next epoch: a root register whose word was not kept (`record_moved`). -/
def NameOf (st1 : MState) (regs : List (U32 × U32)) (roots : Slice Loc) (m : U32 × U32 × U32) : Prop :=
  m.1.val = st1.epoch.val + 1 ∧ m.2.1 ≠ m.2.2 ∧
  ∃ (j : Nat) (hj : j < st1.regs.val.length) (hj' : j < regs.length),
    st1.regs.val[j].2 = m.2.1 ∧ regs[j].2 = m.2.2 ∧
      certcheck_mach.loc_in roots (.Reg st1.regs.val[j].1) = ok true

/-- A moved-name witness for an uncarried 8-byte root stack slot (B3). -/
def SlotNameOf (R : Reads) (ar1 : Arena) (st1 : MState) (roots : Slice Loc)
    (carry : List (U32 × U8 × U32)) (m : U32 × U32 × U32) (ar2 : Arena := ar1) : Prop :=
  m.1.val = st1.epoch.val + 1 ∧ m.2.1 ≠ m.2.2 ∧ m.2.2 ≠ ssa_sym.sym.NONE ∧
    (ar2.overflow = false → ar1.nodes.val.length ≤ m.2.2.val) ∧
    ∃ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val (ubS st1) roots u ∧
      u.2.2 = m.2.1 ∧ (u.1, 8#u8, m.2.2) ∈ carry

/-- **What the collection records** (MOVED-OK): the closed epoch's snapshot, and names of root registers' words
(or, when `memOk` is given, uncarried 8-byte root stack slots). -/
def Recorded (st1 : MState) (regs : List (U32 × U32)) (roots : Slice Loc)
    (Mv : alloc.vec.Vec (U32 × U32 × U32)) (Pa : alloc.vec.Vec certcheck_mach.Past)
    (memOk : U32 × U32 × U32 → Prop := fun _ => False) : Prop :=
  (∃ c, ClosedAt st1 c ∧ Pa.val = st1.past.val ++ [c]) ∧
  ∃ nw, Mv.val = st1.moved.val ++ nw ∧ ∀ m ∈ nw, NameOf st1 regs roots m ∨ memOk m

theorem record_moved_spec {st1 st st' : MState} {c : certcheck_mach.Past} {roots : Slice Loc}
    {old : alloc.vec.Vec (U32 × U32)}
    (h : certcheck_mach.record_moved st c roots (alloc.vec.Vec.deref old) = ok st')
    (hc : ClosedAt st1 c) (ho : old.val = st1.regs.val)
    (ep : st.epoch = st1.epoch) (em : st.moved = st1.moved) (epa : st.past = st1.past) :
    ∃ Mv Pa, st' = { st with moved := Mv, past := Pa } ∧ Recorded st1 st.regs.val roots Mv Pa := by
  unfold certcheck_mach.record_moved at h
  obtain ⟨P, hP, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨M, hM, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨M, P, (Result.ok_injective h).symm, ⟨c, hc, by rw [BeamcProofs.Ssa.push_ok _ _ _ hP, epa]⟩, ?_⟩
  unfold certcheck_mach.record_moved_loop at hM
  have old' : (alloc.vec.Vec.deref old).val = st1.regs.val := by rw [BeamcProofs.Ssa.deref_val]; exact ho
  let I : alloc.vec.Vec (U32 × U32 × U32) → Prop := fun M =>
    ∃ nw, M.val = st1.moved.val ++ nw ∧ ∀ m ∈ nw, NameOf st1 st.regs.val roots m
  suffices I M by
    obtain ⟨nw, hnw, hall⟩ := this
    exact ⟨nw, hnw, fun m hm => .inl (hall m hm)⟩
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec (U32 × U32 × U32) × Usize) =>
      certcheck_mach.record_moved_loop.body st.regs st.epoch roots (alloc.vec.Vec.deref old) y.1 y.2)
    (fun y => I y.1) I ?_ ?_ _ _ ⟨[], by rw [em]; simp, by simp⟩ hM
  · rintro ⟨M0, i⟩ y' inv step
    unfold certcheck_mach.record_moved_loop.body at step
    try dsimp only at step inv
    split at step
    swap
    · okc step
    split at step
    swap
    · okc step
    obtain ⟨⟨r, w⟩, hp, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
    obtain ⟨⟨q, k⟩, hk, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
    try dsimp only at step
    obtain ⟨M1, h1, step⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32 × U32)) _ _ _).mp step
    obtain ⟨i1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
    okc step
    dsimp only
    split at h1
    swap
    · okc h1; exact inv
    split at h1
    swap
    · okc h1; exact inv
    rename_i hne
    obtain ⟨b, hb, h1⟩ := (bind_eq_ok (α := Bool) _ _ _).mp h1
    split at h1
    swap
    · okc h1; exact inv
    rename_i hbt
    subst hbt
    obtain ⟨e1, he1, h1⟩ := (bind_eq_ok (α := U32) _ _ _).mp h1
    obtain ⟨hl1, hv1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
    obtain ⟨hl2, hv2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hk
    obtain ⟨nw, hnw, all⟩ := inv
    refine ⟨nw ++ [(e1, w, k)], by rw [BeamcProofs.Ssa.push_ok _ _ _ h1, hnw, List.append_assoc], ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact all m hm
    rw [List.mem_singleton] at hm
    subst hm
    have hl1' : i.val < st1.regs.val.length := by rw [← old']; exact hl1
    have hv1' : st1.regs.val[i.val] = (r, w) := by
      rw [hv1]; congr 1; exact old'.symm
    refine ⟨?_, by simpa using hne, i.val, hl1', hl2, by rw [hv1'], by rw [← hv2], by rw [hv1']; exact hb⟩
    have := UScalar.add_equiv st.epoch 1#u32
    rw [he1] at this
    simp at this
    rw [← ep]
    dsimp only
    omega
  · rintro ⟨M0, i⟩ y' inv step
    unfold certcheck_mach.record_moved_loop.body at step
    try dsimp only at step inv
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · okc step; exact inv
    · okc step; exact inv

/-- `carry_known_moved` only appends terms/tags/sizes for moved targets matching `known` in the new epoch. -/
theorem carry_known_moved_loop0_loop0_spec {v v' : alloc.vec.Vec U32}
    {v1 v1' : alloc.vec.Vec (U32 × U64)} {v2 v2' : alloc.vec.Vec (U32 × I64)}
    {known : Slice (U32 × U64 × I64)} {w k : U32} {m : Usize} {matched : Bool}
    (h : certcheck_mach.carry_known_moved_loop0_loop0 v v1 v2 known w k m matched = ok (v', v1', v2')) :
    (∀ x ∈ v'.val, x ∈ v.val ∨ x = k ∧ ∃ tag sz, (w, tag, sz) ∈ known.val) ∧
    (∀ p ∈ v1'.val, p ∈ v1.val ∨ p.1 = k ∧ p.2 ≠ core.num.U64.MAX ∧ ∃ sz, (w, p.2, sz) ∈ known.val) ∧
    (∀ p ∈ v2'.val, p ∈ v2.val ∨ p.1 = k ∧ p.2 > 1#i64 ∧ ∃ tag, (w, tag, p.2) ∈ known.val) := by
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × Usize × Bool =>
      (∀ x ∈ s.1.val, x ∈ v.val ∨ x = k ∧ ∃ tag sz, (w, tag, sz) ∈ known.val) ∧
      (∀ p ∈ s.2.1.val, p ∈ v1.val ∨ p.1 = k ∧ p.2 ≠ core.num.U64.MAX ∧ ∃ sz, (w, p.2, sz) ∈ known.val) ∧
      (∀ p ∈ s.2.2.1.val, p ∈ v2.val ∨ p.1 = k ∧ p.2 > 1#i64 ∧ ∃ tag, (w, tag, p.2) ∈ known.val))
    (fun r : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) =>
      (∀ x ∈ r.1.val, x ∈ v.val ∨ x = k ∧ ∃ tag sz, (w, tag, sz) ∈ known.val) ∧
      (∀ p ∈ r.2.1.val, p ∈ v1.val ∨ p.1 = k ∧ p.2 ≠ core.num.U64.MAX ∧ ∃ sz, (w, p.2, sz) ∈ known.val) ∧
      (∀ p ∈ r.2.2.val, p ∈ v2.val ∨ p.1 = k ∧ p.2 > 1#i64 ∧ ∃ tag, (w, tag, p.2) ∈ known.val))
    ?_ ?_ _ _ ⟨fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl⟩ h
  · rintro ⟨a, b, c, i, md⟩ y' hP step
    unfold certcheck_mach.carry_known_moved_loop0_loop0.body at step
    try dsimp only at step hP
    split at step
    · split at step
      · okc step
      · obtain ⟨⟨i1, i2, i3⟩, hi, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi
        have hmem : (i1, i2, i3) ∈ known.val := by rw [← hv.symm]; exact List.getElem_mem hl
        obtain ⟨⟨a', b', c', md'⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
        split at hbr
        · rename_i heq
          subst heq
          obtain ⟨a1, ha1, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨b1, hb1, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨c1, hc1, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          okc hbr
          refine ⟨fun x hx => ?_, fun p hp => ?_, fun p hp => ?_⟩
          · rw [BeamcProofs.Ssa.push_ok _ _ _ ha1] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hP.1 x hx
            · rw [List.mem_singleton] at hx; exact Or.inr ⟨hx, i2, i3, hmem⟩
          · split at hb1
            · rename_i hne
              rw [BeamcProofs.Ssa.push_ok _ _ _ hb1] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact hP.2.1 p hp
              · rw [List.mem_singleton] at hp; subst hp
                exact Or.inr ⟨rfl, by simpa using hne, i3, hmem⟩
            · okc hb1; exact hP.2.1 p hp
          · split at hc1
            · rename_i hgt
              rw [BeamcProofs.Ssa.push_ok _ _ _ hc1] at hp
              rcases List.mem_append.mp hp with hp | hp
              · exact hP.2.2 p hp
              · rw [List.mem_singleton] at hp; subst hp
                exact Or.inr ⟨rfl, hgt, i2, hmem⟩
            · okc hc1; exact hP.2.2 p hp
        · okc hbr; exact hP
    · okc step
  · rintro ⟨a, b, c, i, md⟩ y' hP step
    unfold certcheck_mach.carry_known_moved_loop0_loop0.body at step
    try dsimp only at step hP
    split at step
    · split at step
      · okc step; exact hP
      · obtain ⟨⟨i1, i2, i3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a', b', c', md'⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
    · okc step; exact hP

theorem carry_known_moved_spec {st st' : MState} {known : Slice (U32 × U64 × I64)}
    (h : certcheck_mach.carry_known_moved st known = ok st') :
    ∃ T' G' Z',
      st' = { st with terms := T', tags := G', sizes := Z' } ∧
      (∀ k ∈ T'.val, k ∈ st.terms.val ∨
        ∃ e w tag sz, e.val = st.epoch.val + 1 ∧ (e, w, k) ∈ st.moved.val ∧ (w, tag, sz) ∈ known.val) ∧
      (∀ p ∈ G'.val, p ∈ st.tags.val ∨
        ∃ e w sz, e.val = st.epoch.val + 1 ∧ (e, w, p.1) ∈ st.moved.val ∧ (w, p.2, sz) ∈ known.val ∧
          p.2 ≠ core.num.U64.MAX) ∧
      (∀ p ∈ Z'.val, p ∈ st.sizes.val ∨
        ∃ e w tag, e.val = st.epoch.val + 1 ∧ (e, w, p.1) ∈ st.moved.val ∧ (w, tag, p.2) ∈ known.val ∧
          p.2 > 1#i64) := by
  unfold certcheck_mach.carry_known_moved at h
  obtain ⟨tep, htep, h⟩ := (bind_eq_ok _ _ _).mp h
  have htepv : tep.val = st.epoch.val + 1 := by
    have := UScalar.add_equiv st.epoch 1#u32; rw [htep] at this; simp at this; omega
  obtain ⟨⟨T', G', Z'⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  okc h
  refine ⟨T', G', Z', rfl, ?_⟩
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × Usize =>
      (∀ k ∈ s.1.val, k ∈ st.terms.val ∨
        ∃ e w tag sz, e.val = st.epoch.val + 1 ∧ (e, w, k) ∈ st.moved.val ∧ (w, tag, sz) ∈ known.val) ∧
      (∀ p ∈ s.2.1.val, p ∈ st.tags.val ∨
        ∃ e w sz, e.val = st.epoch.val + 1 ∧ (e, w, p.1) ∈ st.moved.val ∧ (w, p.2, sz) ∈ known.val ∧
          p.2 ≠ core.num.U64.MAX) ∧
      (∀ p ∈ s.2.2.1.val, p ∈ st.sizes.val ∨
        ∃ e w tag, e.val = st.epoch.val + 1 ∧ (e, w, p.1) ∈ st.moved.val ∧ (w, tag, p.2) ∈ known.val ∧
          p.2 > 1#i64))
    (fun r : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) =>
      (∀ k ∈ r.1.val, k ∈ st.terms.val ∨
        ∃ e w tag sz, e.val = st.epoch.val + 1 ∧ (e, w, k) ∈ st.moved.val ∧ (w, tag, sz) ∈ known.val) ∧
      (∀ p ∈ r.2.1.val, p ∈ st.tags.val ∨
        ∃ e w sz, e.val = st.epoch.val + 1 ∧ (e, w, p.1) ∈ st.moved.val ∧ (w, p.2, sz) ∈ known.val ∧
          p.2 ≠ core.num.U64.MAX) ∧
      (∀ p ∈ r.2.2.val, p ∈ st.sizes.val ∨
        ∃ e w tag, e.val = st.epoch.val + 1 ∧ (e, w, p.1) ∈ st.moved.val ∧ (w, tag, p.2) ∈ known.val ∧
          p.2 > 1#i64))
    ?_ ?_ _ _ ⟨fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl⟩ hl
  · rintro ⟨a, b, c, j⟩ y' hP step
    unfold certcheck_mach.carry_known_moved_loop0.body at step
    try dsimp only at step hP
    split at step
    · obtain ⟨⟨e, w, k⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hlm, hvm⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
      have hmem : (e, w, k) ∈ st.moved.val := by rw [← hvm.symm]; exact List.getElem_mem hlm
      by_cases he : e = tep
      · have step' : (do
            let b_1 ← certcheck_mach.contains a.deref k
            if b_1 = true then do
              let j1 ← j + 1#usize
              ok (cont (a, b, c, j1))
            else do
              let (v4, v5, v6) ← certcheck_mach.carry_known_moved_loop0_loop0 a b c known w k 0#usize false
              let j1 ← j + 1#usize
              ok (cont (v4, v5, v6, j1))) =
            (ok (cont y') : Result (ControlFlow _ (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64)))) := by
          simpa [he] using step
        have hev : e.val = st.epoch.val + 1 := by rw [he, htepv]
        obtain ⟨bd, -, step'⟩ := (bind_eq_ok _ _ _).mp step'
        split at step'
        · obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'; okc step'; exact hP
        · obtain ⟨⟨a', b', c'⟩, hsub, step'⟩ := (bind_eq_ok _ _ _).mp step'
          obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'
          okc step'
          obtain ⟨hT, hG, hZ⟩ := carry_known_moved_loop0_loop0_spec hsub
          refine ⟨fun x hx => ?_, fun p hp => ?_, fun p hp => ?_⟩
          · rcases hT x hx with hx | ⟨rfl, tag, sz, hk⟩
            · exact hP.1 x hx
            · exact Or.inr ⟨e, w, tag, sz, hev, hmem, hk⟩
          · rcases hG p hp with hp | ⟨hp1, hne, sz, hk⟩
            · exact hP.2.1 p hp
            · exact Or.inr ⟨e, w, sz, hev, by rwa [hp1], hk, hne⟩
          · rcases hZ p hp with hp | ⟨hp1, hgt, tag, hk⟩
            · exact hP.2.2 p hp
            · exact Or.inr ⟨e, w, tag, hev, by rwa [hp1], hk, hgt⟩
      · have step' : (do let j1 ← j + 1#usize; ok (cont (a, b, c, j1))) =
            (ok (cont y') : Result (ControlFlow _ (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64)))) := by
          simpa [he] using step
        obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'; okc step'; exact hP
    · okc step
  · rintro ⟨a, b, c, j⟩ y' hP step
    unfold certcheck_mach.carry_known_moved_loop0.body at step
    try dsimp only at step hP
    split at step
    · obtain ⟨⟨e, w, k⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases he : e = tep
      · have step' : (do
            let b_1 ← certcheck_mach.contains a.deref k
            if b_1 = true then do
              let j1 ← j + 1#usize
              ok (cont (a, b, c, j1))
            else do
              let (v4, v5, v6) ← certcheck_mach.carry_known_moved_loop0_loop0 a b c known w k 0#usize false
              let j1 ← j + 1#usize
              ok (cont (v4, v5, v6, j1))) =
            (ok (done y') : Result (ControlFlow (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × Usize) _)) := by
          simpa [he] using step
        obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'
        split at step'
        · obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'; okc step'
        · obtain ⟨⟨a', b', c'⟩, -, step'⟩ := (bind_eq_ok _ _ _).mp step'
          obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'; okc step'
      · have step' : (do let j1 ← j + 1#usize; ok (cont (a, b, c, j1))) =
            (ok (done y') : Result (ControlFlow (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × Usize) _)) := by
          simpa [he] using step
        obtain ⟨_, -, step'⟩ := (bind_eq_ok _ _ _).mp step'; okc step'
    · okc step; exact hP

/-- The state after the collection (before the heap register read). -/
def gcState (st1 : MState) (v : alloc.vec.Vec (U32 × U32))
    (carry : alloc.vec.Vec (U32 × U8 × U32)) (ep : U32) (er : alloc.vec.Vec (U32 × U32))
    (T : alloc.vec.Vec U32) (G : alloc.vec.Vec (U32 × U64)) (Z : alloc.vec.Vec (U32 × I64))
    (Mv : alloc.vec.Vec (U32 × U32 × U32)) (Pa : alloc.vec.Vec certcheck_mach.Past)
    (C : alloc.vec.Vec U32 := st1.ctx_slots) : MState :=
  { regs := v, flags := ssa_sym.sym.NONE, mem := carry, epoch := ep, epoch_regs := er,
    stack_lo := st1.stack_lo, stack_hi := st1.stack_hi, terms := T, unboxed := st1.unboxed,
    raw := st1.raw, tags := G, sizes := Z, heap_reg := st1.heap_reg, heap0 := ssa_sym.sym.NONE, room := 0#i64,
    csr_homes := st1.csr_homes, mem_facts := alloc.vec.Vec.len carry,
    moved := Mv, past := Pa, ctx_slots := C, ctx_rem_bounds := alloc.vec.Vec.new _ }

variable {lits : certcheck_word.Lits}

/-- A carried word: a root slot, a CSR home, (at `!en`) a `ctx` x-register slot, or an uncarried
8-byte root slot renamed to a fresh node across collection (B3). -/
def CarryOK (R : Reads) (ar : Arena) (st : MState) (en : Bool) (roots : Slice Loc)
    (e : U32 × U8 × U32) (ar2 : Arena := ar) : Prop :=
  RootCarry R ar st st.epoch.val (ubS st) roots e ∨
  CsrCarry R ar st en e ∨
  CtxXCarry R ar st en e ∨
  (e.2.1 = 8#u8 ∧
    (BeamcProofs.CertCheck.Collect.Stable (wArena ar) st.epoch.val (ubS st) e.1.val ∧
      BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e.1.val) ∧
    (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ roots.val ∧ Good R ar st ad e.1) ∧
    e.2.2 ≠ ssa_sym.sym.NONE ∧
    (ar2.overflow = false → ar.nodes.val.length ≤ e.2.2.val ∧
      e.2.2.val < ar2.nodes.val.length ∧
      ∃ f, ar2.nodes.val[e.2.2.val]? = some (.Fresh f)))

theorem CarryOK.mono_ar2 {R : Reads} {ar ar2 ar2' : Arena} {st : MState} {en : Bool}
    {roots : Slice Loc} {e : U32 × U8 × U32}
    (pre : ar2.nodes.val <+: ar2'.nodes.val) (ov : ar2.overflow = true → ar2'.overflow = true)
    (h : CarryOK R ar st en roots e ar2) : CarryOK R ar st en roots e ar2' := by
  rcases h with h1 | h2 | h3 | ⟨h8, ha, had, hne, hfr⟩
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · refine .inr (.inr (.inr ⟨h8, ha, had, hne, fun ho => ?_⟩))
    have ho2 : ar2.overflow = false := by
      cases hh : ar2.overflow
      · rfl
      · rw [ov hh] at ho; cases ho
    obtain ⟨hl1, hl2, f, hf⟩ := hfr ho2
    exact ⟨hl1, Nat.lt_of_lt_of_le hl2 pre.length_le, f,
      by rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hl2 pre.length_le),
             ← pre.getElem hl2]; simpa [List.getElem?_eq_getElem hl2] using hf⟩

private theorem held_mono_carry {ar ar' : Arena} {ep : Nat} {ub : Nat → Bool}
    {regs : List (U32 × U32)} {c nc : List (U32 × U8 × U32)} {x : U32}
    (pre : ar.nodes.val <+: ar'.nodes.val) (h : Held ar ep ub regs c x) :
    Held ar' ep ub regs (c ++ nc) x := by
  rcases h with h1 | ⟨e, he, rfl⟩ | h3
  · exact .inl h1
  · exact .inr (.inl ⟨e, List.mem_append_left nc he, rfl⟩)
  · exact .inr (.inr (BeamcProofs.CertCheck.ApplyGc.Stable.up (wArena_prefix pre) h3))

private theorem rootHeld_mono_carry {ar ar' : Arena} {roots : Slice Loc}
    {regs : List (U32 × U32)} {c nc : List (U32 × U8 × U32)} {x : U32}
    (pre : ar.nodes.val <+: ar'.nodes.val) (h : RootHeld ar roots regs c x) :
    RootHeld ar' roots regs (c ++ nc) x := by
  obtain ⟨⟨u, hu⟩, h2⟩ := h
  refine ⟨⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix pre) hu⟩, ?_⟩
  rcases h2 with h2 | ⟨e, he, rfl⟩
  · exact .inl h2
  · exact .inr ⟨e, List.mem_append_left nc he, rfl⟩

private theorem freshGrow_trans {a b c : Arena} (h1 : FreshGrow a b) (h2 : FreshGrow b c) :
    FreshGrow a c :=
  ⟨h1.1.trans h2.1, fun e => h2.2.1 (h1.2.1 e), fun ho idx hidx nd hnd => by
    have ho1 : b.overflow = false := by
      cases hh : b.overflow
      · rfl
      · rw [h2.2.1 hh] at ho; cases ho
    by_cases hlt : idx < b.nodes.val.length
    · rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt h2.1.length_le)] at hnd
      have heq := h2.1.getElem hlt
      exact h1.2.2 ho1 idx hidx nd (by rw [List.getElem?_eq_getElem hlt, heq]; exact hnd)
    · exact h2.2.2 ho idx (by omega) nd hnd⟩

/-- Loop 2's output paired with optional B3 fresh growth from `carry_moved_root_slots`. -/
def Loop2Out (ar1 : Arena) (st1 : MState) (roots saved : Slice Loc) (en : Bool)
    (ar2 : Arena) (v : alloc.vec.Vec (U32 × U32))
    (carry : alloc.vec.Vec (U32 × U8 × U32) := alloc.vec.Vec.new _) (okb : Bool := true) : Prop :=
  ∃ ar3, certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
    st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.raw st1.tags st1.sizes st1.heap_reg st1.heap0
    st1.room st1.csr_homes st1.mem_facts st1.moved st1.past st1.ctx_slots st1.ctx_rem_bounds roots saved en st1.epoch 0#usize = ok (ar3, v) ∧
    FreshGrow ar3 ar2 ∧
    (okb = true → ar2.overflow = false →
      (∀ e ∈ carry.val, ar1.nodes.val.length ≤ e.2.2.val → ar3.nodes.val.length ≤ e.2.2.val) ∧
      (∀ i j (hi : i < carry.val.length) (hj : j < carry.val.length),
        ar1.nodes.val.length ≤ carry.val[i].2.2.val →
        ar1.nodes.val.length ≤ carry.val[j].2.2.val →
        carry.val[i].2.2 = carry.val[j].2.2 → i = j))

/-- **What an accepted `apply_gc ar st roots kept room en` is**, at its states: the base
`(ar1, st1)` after loops 0 and 1 (a `Chain` from the start), the collected `(ar2, st2)`, and the
result `(arF, stF)` (the collected state, or with `room > 0` and a heap register, its heap
register read). `saved` is `with_csrs kept`. -/
def GcOut (R : Reads) (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots kept : Slice Loc) (room : U32) (en : Bool) (saved : Slice Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st2 : MState) (arF : Arena) (stF : MState) : Prop :=
  ∃ sv carry v ep er T G Z Mv Pa C,
    (certcheck_mach.with_csrs kept = ok sv ∧
      -- the base keeps the walk's cover for any predicate (`PendFree` at the base), and `Below`
      ∀ L : Nat → Prop, (ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st)) →
        BeamcProofs.CertCheck.LiveWalk.Cov L ar st →
        (ar1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar1, st1)) ∧
          BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st1) ∧ saved = alloc.vec.Vec.deref sv ∧
    st2 = gcState st1 v carry ep er T G Z Mv Pa C ∧
    -- the register loop (it pins the registers), and what is recorded of the closed epoch
    (Loop2Out ar1 st1 roots saved en ar2 v carry true ∧
      Recorded st1 v.val roots Mv Pa (fun m => SlotNameOf R ar1 st1 roots carry.val m ar2)) ∧
    -- what they are
    Chain R lits (ar, st) (ar1, st1) ∧ st1.epoch = st.epoch ∧ st1.unboxed = st.unboxed ∧
    (∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2) ∧
    FreshGrow ar1 ar2 ∧
    v.val.length = st1.regs.val.length ∧
    (∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j]) ∧
    (∀ e ∈ G.val, (e ∈ st1.tags.val ∧ Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1) ∨
      ∃ ep' w sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, e.2, sz) ∈ known.val) ∧
        e.2 ≠ core.num.U64.MAX) ∧
    (∀ e ∈ T.val, (e ∈ st1.terms.val ∧ RootHeld ar2 roots v.val carry.val e) ∨
      ∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e) ∈ Mv.val ∧
        ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, sz) ∈ known.val) ∧
    (∀ e ∈ Z.val, (e ∈ st1.sizes.val ∧ RootHeld ar2 roots v.val carry.val e.1) ∨
      ∃ ep' w tag, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, e.2) ∈ known.val) ∧
        e.2 > 1#i64) ∧
    (∀ e ∈ C.val, e ∈ st1.ctx_slots.val ∧ RootHeld ar2 roots v.val carry.val e) ∧
    er.val = v.val ∧ ep.val = st1.epoch.val + 1 ∧
    ((arF = ar2 ∧ stF = st2) ∨
      ((st1.heap_reg != ssa_sym.sym.NONE) = true ∧ room > 0#u32 ∧
        ∃ i6 st4, certcheck_mach.reg_get ar2 st2 st1.heap_reg = ok (i6, arF, st4) ∧
          RegHolds st4 st1.heap_reg.val i6.val ∧
          stF = { st4 with heap0 := i6, room := UScalar.hcast .I64 room }))

set_option maxHeartbeats 3000000 in
/-- **An accepted `apply_gc`** (`GcOut` at its states), for every literal list at once: the states are the run's. -/
theorem apply_gc_spec_all (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    ∃ saved ar1 st1 ar2 st2, ∀ lits : certcheck_word.Lits,
      GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    cases e.1
  obtain ⟨sv, hsv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ar3, st3⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [bind_ok] at h
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    cases e.1
  | some c =>
  try dsimp only at h
  obtain ⟨st4, hn, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  -- the boundary
  unfold certcheck_mach.gc_boundary at hg
  obtain ⟨bm, -, hg⟩ := (bind_eq_ok _ _ _).mp hg
  split at hg
  · have e := Result.ok_injective hg
    simp only [Prod.mk.injEq] at e
    cases e.1
  obtain ⟨known, hknown, hg⟩ := (bind_eq_ok _ _ _).mp hg
  obtain ⟨rs, hrs, hg⟩ := (bind_eq_ok _ _ _).mp hg
  obtain ⟨⟨ar1, st1, ok1, carry, uncarried⟩, h0, hg⟩ :=
    (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
  try simp only [bind_ok] at hg
  obtain ⟨⟨ar2, v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1⟩, h1, hg⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × U64) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
  obtain ⟨carry2, hcx, hg⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
  obtain ⟨cl, hcl, hg⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp hg
  obtain ⟨old, hold, hg⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp hg
  obtain ⟨⟨ar3', v8⟩, h2, hg⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp hg
  try simp only [bind_ok] at hg
  obtain ⟨stM, hf, hg⟩ := (bind_eq_ok (α := MState) _ _ _).mp hg
  obtain ⟨stR, hrm, hg⟩ := (bind_eq_ok (α := MState) _ _ _).mp hg
  obtain ⟨stF', hckm, hg⟩ := (bind_eq_ok (α := MState) _ _ _).mp hg
  have hok : ok1 = true := by
    split at hg
    · rename_i h'; simpa using h'
    · have e := Result.ok_injective hg
      simp only [Prod.mk.injEq] at e
      cases e.1
  rw [if_pos hok] at hg
  obtain ⟨⟨ar4', st4', carry3⟩, hcm, hg⟩ := (bind_eq_ok _ _ _).mp hg
  have e := Result.ok_injective hg
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst e1 e2 e3
  have l0 := fun lits : certcheck_word.Lits => loop0_spec (lits := lits) R (memLocs_spec hrs) h0
  obtain ⟨ch0, hcar0, hunc0⟩ := l0 ⟨alloc.vec.Vec.new _⟩
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcar1⟩ :=
    loop1_spec R h1
  have hep1 : st1.epoch = st.epoch := ch0.1.2.2.2.2.1
  have hub1 : st1.unboxed = st.unboxed := Step.unboxed ch0.1
  rw [← hep1] at h2 hcx
  have h2' := h2
  obtain ⟨fg2, hlen, hreg⟩ := loop2_spec h2
  obtain ⟨fg4, ⟨Mv2, nm, nc, hst4', hMv2, hc2, hnm, hnc⟩, huniq⟩ :=
    carry_moved_root_slots_spec hcm
  subst hst4'
  have fg : FreshGrow ar2 ar4' := freshGrow_trans fg2 fg4
  -- the base: after loops 0 and 1
  have s01 : Step (ar1, st1) (ar2, st1) := BeamcProofs.CertCheck.Rebuild.step_of_grows g1
  have ch : ∀ lits : certcheck_word.Lits, Chain R lits (ar, st) (ar2, st1) := fun lits =>
    chain_trans (l0 lits).1 (chain_grows R g1)
  have hcar12 : ∀ e ∈ carry2.val, e ∈ carry1.val ∨ CtxXCarry R ar2 st1 en e := by
    cases en
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcx
      exact carry_ctx_x_slots_spec R hcx rfl
    · simp only [↓reduceIte] at hcx
      have := Result.ok_injective hcx
      intro e he; exact .inl (this ▸ he)
  have hcar : ∀ e ∈ carry3.val, CarryOK R ar2 st1 en roots e ar4' := by
    intro e he
    rw [hc2] at he
    rcases List.mem_append.mp he with he | he
    · rcases hcar12 e he with he1 | hctx
      · rcases hcar1 e he1 with he0 | hcs
        · left
          have := (hcar0 hok e he0).mono s01
          have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
          rw [eu, ← hep1] at this
          exact this
        · exact .inr (.inl hcs)
      · exact .inr (.inr (.inl hctx))
    · obtain ⟨u, hu, h1u, h2u, hk_ne, -, hfresh⟩ := hnc e he
      have hu' := (hunc0 hok u (by simpa [BeamcProofs.Ssa.deref_val] using hu)).mono s01
      have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
      rw [eu, ← hep1] at hu'
      refine .inr (.inr (.inr ⟨by rw [← h2u]; exact hu'.1, by rw [← h1u]; exact hu'.2.1,
        by rw [← h1u]; exact hu'.2.2.2.1, hk_ne, fun ho => ?_⟩))
      obtain ⟨hl1, hl2, fk, hfk⟩ := hfresh ho
      exact ⟨Nat.le_trans fg2.1.length_le hl1, hl2, fk, hfk⟩
  -- the fact filter
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, hG, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, hT, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, hZ, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨C, hC, hf⟩ := (bind_eq_ok _ _ _).mp hf
  have fG := filter_tags hG (by simp)
  have fT := filter_terms hT (by simp)
  have fZ := filter_sizes hZ (by simp)
  have fC := filter_ctx_slots hC (by simp)
  okc hf
  obtain ⟨Mv, Pa, rfl, recd⟩ := record_moved_spec (st1 := st1) hrm (closed_epoch_spec hcl) (clone_val hold) rfl rfl rfl
  obtain ⟨T', G', Z', rfl, hckT, hckG, hckZ⟩ := carry_known_moved_spec hckm
  have recd2 : Recorded st1 v8.val roots Mv2 Pa (fun m => SlotNameOf R ar2 st1 roots carry3.val m ar4') := by
    obtain ⟨hp', nw, hnw, hall⟩ := recd
    refine ⟨hp', nw ++ nm, by rw [hMv2, hnw, List.append_assoc], fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (hall m hm).imp_right False.elim
    · obtain ⟨m1, m2, m3, u, hu, hu1, hu2⟩ := hnm m hm
      have hu' := (hunc0 hok u (by simpa [BeamcProofs.Ssa.deref_val] using hu)).mono s01
      have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
      rw [eu, ← hep1] at hu'
      refine .inr ⟨by rw [hep1]; exact m1, m2, m3, fun ho => ?_, u, hu', hu1, ?_⟩
      · have hmem_nc : (u.1, 8#u8, m.2.2) ∈ nc := by rw [← hu'.1]; exact hu2
        obtain ⟨_, -, -, -, -, -, hfr⟩ := hnc _ hmem_nc
        exact Nat.le_trans fg2.1.length_le (hfr ho).1
      · rw [hc2, ← hu'.1]
        exact List.mem_append_right _ hu2
  -- the new epoch
  unfold certcheck_mach.new_epoch at hn
  obtain ⟨ep, hep, hn⟩ := (bind_eq_ok _ _ _).mp hn
  obtain ⟨er, her, hn⟩ := (bind_eq_ok _ _ _).mp hn
  okc hn
  have herv := clone_val her
  have hepv : ep.val = st1.epoch.val + 1 := by
    have := UScalar.add_equiv st1.epoch 1#u32
    rw [hep] at this
    simp at this; omega
  have hcarry_ge : ar4'.overflow = false → ∀ i (hi : i < carry3.val.length),
      ar2.nodes.val.length ≤ carry3.val[i].2.2.val → carry2.val.length ≤ i := by
    intro ho i hi hge
    by_contra hlt
    have hmem1 : carry3.val[i] ∈ carry2.val := by
      have hi1 : i < carry2.val.length := by omega
      have heq : carry3.val[i] = carry2.val[i] := by simp only [hc2, List.getElem_append_left hi1]
      rw [heq]; exact List.getElem_mem hi1
    have ho2 : ar2.overflow = false := by
      cases hh : ar2.overflow
      · rfl
      · rw [fg.2.1 hh] at ho; cases ho
    rcases hcar12 _ hmem1 with he1 | hctx
    · rcases hcar1 _ he1 with he0 | hcs
      · have hrc := (hcar0 hok _ he0).mono s01
        obtain ⟨-, -, -, -, -, -, w, hw, -, -⟩ := hrc
        have := (List.getElem?_eq_some_iff.mp hw).1
        simp only [wArena, List.length_map] at this
        omega
      · obtain ⟨-, -, ⟨r, -, -, hn⟩, -⟩ := hcs
        have := (List.getElem?_eq_some_iff.mp (hn ho2)).1
        simp only [wArena, List.length_map] at this
        omega
    · rcases hctx.2.2.2.2.2.2.2 ho2 with ⟨hv, -⟩ | ⟨hs, -⟩
      · cases hw : (wArena ar2)[carry3.val[i].2.2.val]? with
        | none => simp [hw] at hv
        | some w =>
          have := (List.getElem?_eq_some_iff.mp hw).1
          simp only [wArena, List.length_map] at this
          omega
      · obtain ⟨w, hw, -⟩ := hs _ .refl
        have := (List.getElem?_eq_some_iff.mp hw).1
        simp only [wArena, List.length_map] at this
        omega
  have hcarry_bounds : ar4'.overflow = false →
      (∀ e ∈ carry3.val, ar2.nodes.val.length ≤ e.2.2.val → ar3'.nodes.val.length ≤ e.2.2.val) ∧
      (∀ i j (hi : i < carry3.val.length) (hj : j < carry3.val.length),
        ar2.nodes.val.length ≤ carry3.val[i].2.2.val →
        ar2.nodes.val.length ≤ carry3.val[j].2.2.val →
        carry3.val[i].2.2 = carry3.val[j].2.2 → i = j) := fun ho =>
    ⟨fun e he hge => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hli := hcarry_ge ho i hi hge
      have hmem_nc : carry3.val[i] ∈ nc := by
        have := List.getElem_mem (l := nc) (n := i - carry2.val.length) (by
          rw [hc2, List.length_append] at hi; omega)
        have he' : carry3.val[i] = nc[i - carry2.val.length]'(
            by rw [hc2, List.length_append] at hi; omega) := by
          simp only [hc2, List.getElem_append_right hli]
        rwa [he']
      obtain ⟨_, -, -, -, -, -, hfr⟩ := hnc _ hmem_nc
      exact (hfr ho).1,
    fun i j hi hj hgi hgj heq => huniq ho i j hi hj (hcarry_ge ho i hi hgi) (hcarry_ge ho j hj hgj) heq⟩
  refine ⟨_, ar2, st1, ar4', gcState st1 v8 carry3 ep er T' G' Z' Mv2 Pa C, fun lits =>
    ⟨sv, carry3, v8, ep, er, T', G', Z', Mv2, Pa, C,
    ⟨hsv, fun L ba cv => by
      obtain ⟨ba1, cv1⟩ := loop0_cov R h0 ba cv
      exact ⟨BeamcProofs.CertCheck.LiveWalk.below_next ba1
        (BeamcProofs.CertCheck.SubstState.sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g1) rfl),
        BeamcProofs.CertCheck.LiveWalk.Cov.mono g1 cv1⟩⟩, rfl,
    rfl, ⟨⟨ar3', h2', fg4, fun _ => hcarry_bounds⟩, recd2⟩, ch lits, hep1, hub1, hcar, fg, hlen,
    fun j hj hj' => RegOK.mono fg4.1 fg4.2.1 (hreg j hj hj'),
    fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, herv, hepv, ?_⟩⟩
  · rcases hckG e he with he | ⟨ep', w, sz, hep', hm, hk, hne⟩
    · have := fG e he
      simp only [BeamcProofs.Ssa.deref_val] at this
      exact Or.inl ⟨this.1, by rw [hc2]; exact held_mono_carry fg4.1 this.2⟩
    · exact Or.inr ⟨ep', w, sz, by simpa [hep1] using hep', by rw [hMv2]; exact List.mem_append_left _ hm,
        ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩, hne⟩
  · rcases hckT e he with he | ⟨ep', w, tag, sz, hep', hm, hk⟩
    · have := fT e he
      simp only [BeamcProofs.Ssa.deref_val] at this
      exact Or.inl ⟨this.1, by rw [hc2]; exact rootHeld_mono_carry fg4.1 this.2⟩
    · exact Or.inr ⟨ep', w, tag, sz, by simpa [hep1] using hep', by rw [hMv2]; exact List.mem_append_left _ hm,
        known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩
  · rcases hckZ e he with he | ⟨ep', w, tag, hep', hm, hk, hgt⟩
    · have := fZ e he
      simp only [BeamcProofs.Ssa.deref_val] at this
      exact Or.inl ⟨this.1, by rw [hc2]; exact rootHeld_mono_carry fg4.1 this.2⟩
    · exact Or.inr ⟨ep', w, tag, by simpa [hep1] using hep', by rw [hMv2]; exact List.mem_append_left _ hm,
        ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩, hgt⟩
  · have := fC e he
    simp only [BeamcProofs.Ssa.deref_val] at this
    exact ⟨this.1, by rw [hc2]; exact rootHeld_mono_carry fg4.1 this.2⟩
  split at h
  · rename_i hne
    split at h
    · rename_i hroom
      obtain ⟨⟨i6', ar4, st5⟩, hrg, h⟩ := (bind_eq_ok _ _ _).mp h
      try simp only [bind_ok] at h
      obtain ⟨i7', hi7, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      have e7 : i7' = UScalar.hcast .I64 room := (Result.ok_injective hi7).symm
      subst e7
      exact .inr ⟨hne, hroom, i6', st5, hrg, (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).2, rfl⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact .inl ⟨rfl, rfl⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact .inl ⟨rfl, rfl⟩

/-- **An accepted `apply_gc`** (`GcOut` at its states). -/
theorem apply_gc_spec (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    ∃ saved ar1 st1 ar2 st2, GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ := apply_gc_spec_all R h
  exact ⟨saved, ar1, st1, ar2, st2, out lits⟩

/-! ## `gc_boundary` alone (shared by `apply_gc` and the collecting barrier, `barrier_gc_step`) -/

/-- **What `gc_boundary ar st roots saved en` did**, at its states: the base `(ar1, st1)` after
loops 0 and 1 (a `Chain` from the start), the result `(ar2, st2)`: the registers of the register
loop (every one `RegOK`), the facts filtered to held nodes, every other field the base's; when the
boundary accepted (`okb`), every carried word is a root slot or a CSR home. -/
def BoundaryOut (R : Reads) (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots saved : Slice Loc) (en : Bool) (carry : alloc.vec.Vec (U32 × U8 × U32)) (okb : Bool)
    (ar1 : Arena) (st1 : MState) (ar2 : Arena) (st2 : MState) : Prop :=
  ∃ v T G Z Mv Pa C,
    st2 = { st1 with regs := v, terms := T, tags := G, sizes := Z, ctx_slots := C, moved := Mv, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ } ∧
    (Loop2Out ar1 st1 roots saved en ar2 v carry okb ∧
      Recorded st1 v.val roots Mv Pa (fun m => okb = true ∧ SlotNameOf R ar1 st1 roots carry.val m ar2)) ∧
    Chain R lits (ar, st) (ar1, st1) ∧ st1.epoch = st.epoch ∧ st1.unboxed = st.unboxed ∧
    (okb = true → ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2) ∧
    FreshGrow ar1 ar2 ∧
    v.val.length = st1.regs.val.length ∧
    (∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j]) ∧
    (∀ e ∈ G.val, (e ∈ st1.tags.val ∧ Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1) ∨
      ∃ ep' w sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, e.2, sz) ∈ known.val) ∧
        e.2 ≠ core.num.U64.MAX) ∧
    (∀ e ∈ T.val, (e ∈ st1.terms.val ∧ RootHeld ar2 roots v.val carry.val e) ∨
      ∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e) ∈ Mv.val ∧
        ∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, sz) ∈ known.val) ∧
    (∀ e ∈ Z.val, (e ∈ st1.sizes.val ∧ RootHeld ar2 roots v.val carry.val e.1) ∨
      ∃ ep' w tag, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, e.2) ∈ known.val) ∧
        e.2 > 1#i64) ∧
    (∀ e ∈ C.val, e ∈ st1.ctx_slots.val ∧ RootHeld ar2 roots v.val carry.val e) ∧
    -- the base keeps the walk's cover for any predicate (`PendFree` at the base: BAR-RES-NEW,
    -- `BarPendOK`), and `Below`
    (∀ L : Nat → Prop, (ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st)) →
      BeamcProofs.CertCheck.LiveWalk.Cov L ar st →
      (ar1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar1, st1)) ∧
        BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st1) ∧
    ((ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st)) → ar1.overflow = false →
      ∀ r x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st1 r x →
        BeamcProofs.RouteB.Checker.MachInv.RegHolds st r x ∨ ar.nodes.val.length ≤ x)

set_option maxHeartbeats 3000000 in
/-- **`gc_boundary`'s result** (`BoundaryOut`), whether it accepted or not. -/
theorem gc_boundary_spec (R : Reads) {ar ar2 : Arena} {st st2 : MState}
    {roots saved : Slice Loc} {en : Bool} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2)) :
    (o = none ∧ ar2 = ar ∧ st2 = st) ∨
    ∃ carry okb ar1 st1, o = (if okb then some carry else none) ∧
      BoundaryOut R lits ar st roots saved en carry okb ar1 st1 ar2 st2 := by
  unfold certcheck_mach.gc_boundary at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · -- a register holds a NIF bitmap base (BITMAP-PROVENANCE, #1875): refused, nothing changes
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact .inl ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩
  refine .inr ?_
  obtain ⟨known, hknown, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, st1, ok1, carry, uncarried⟩, h0, h⟩ :=
    (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32) ×
      alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1⟩, h1, h⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × U64) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨carry2, hcx, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨cl, hcl, h⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp h
  obtain ⟨old, hold, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, h2, h⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stM, hf, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stR, hrm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stF, hckm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨ch0, hcar0, hunc0⟩ := loop0_spec (lits := lits) R (memLocs_spec hrs) h0
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcar1⟩ :=
    loop1_spec R h1
  have hep1 : st1.epoch = st.epoch := ch0.1.2.2.2.2.1
  have hub1 : st1.unboxed = st.unboxed := Step.unboxed ch0.1
  rw [← hep1] at h2 hcx
  have h2' := h2
  obtain ⟨fg, hlen, hreg⟩ := loop2_spec h2
  have s01 : Step (ar1, st1) (ar2', st1) := BeamcProofs.CertCheck.Rebuild.step_of_grows g1
  have ch : Chain R lits (ar, st) (ar2', st1) := chain_trans ch0 (chain_grows R g1)
  have hcar12 : ∀ e ∈ carry2.val, e ∈ carry1.val ∨ CtxXCarry R ar2' st1 en e := by
    cases en
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcx
      exact carry_ctx_x_slots_spec R hcx rfl
    · simp only [↓reduceIte] at hcx
      have := Result.ok_injective hcx
      intro e he; exact .inl (this ▸ he)
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, hG, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, hT, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, hZ, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨C, hC, hf⟩ := (bind_eq_ok _ _ _).mp hf
  have fG := filter_tags hG (by simp)
  have fT := filter_terms hT (by simp)
  have fZ := filter_sizes hZ (by simp)
  have fC := filter_ctx_slots hC (by simp)
  okc hf
  obtain ⟨Mv, Pa, rfl, recd⟩ := record_moved_spec (st1 := st1) hrm (closed_epoch_spec hcl) (clone_val hold) rfl rfl rfl
  obtain ⟨T', G', Z', rfl, hckT, hckG, hckZ⟩ := carry_known_moved_spec hckm
  split at h
  · rename_i hk
    obtain ⟨⟨ar4, st4, carry3⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨fg4, ⟨Mv2, nm, nc, hst4, hMv2, hc2, hnm, hnc⟩, huniq⟩ :=
      carry_moved_root_slots_spec hcm
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    subst e2 e3
    have ho1 : o = (if ok1 then some carry3 else none) := by rw [if_pos hk]; exact e1.symm
    have hcar : ok1 = true → ∀ e ∈ carry3.val, CarryOK R ar2' st1 en roots e ar4 := by
      intro hok e he
      rw [hc2] at he
      rcases List.mem_append.mp he with he | he
      · rcases hcar12 e he with he1 | hctx
        · rcases hcar1 e he1 with he0 | hcs
          · left
            have := (hcar0 hok e he0).mono s01
            have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
            rw [eu, ← hep1] at this
            exact this
          · exact .inr (.inl hcs)
        · exact .inr (.inr (.inl hctx))
      · obtain ⟨u, hu, h1u, h2u, hk_ne, -, hfresh⟩ := hnc e he
        have hu' := (hunc0 hok u (by simpa [BeamcProofs.Ssa.deref_val] using hu)).mono s01
        have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
        rw [eu, ← hep1] at hu'
        refine .inr (.inr (.inr ⟨by rw [← h2u]; exact hu'.1, by rw [← h1u]; exact hu'.2.1,
          by rw [← h1u]; exact hu'.2.2.2.1, hk_ne, fun ho => ?_⟩))
        obtain ⟨hl1, hl2, fk, hfk⟩ := hfresh ho
        exact ⟨Nat.le_trans fg.1.length_le hl1, hl2, fk, hfk⟩
    have recd2 : Recorded st1 v8.val roots Mv2 Pa (fun m => ok1 = true ∧ SlotNameOf R ar2' st1 roots carry3.val m ar4) := by
      obtain ⟨hp', nw, hnw, hall⟩ := recd
      refine ⟨hp', nw ++ nm, by rw [hMv2, hnw, List.append_assoc], fun m hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact (hall m hm).imp_right False.elim
      · refine .inr ⟨hk, ?_⟩
        obtain ⟨m1, m2, m3, u, hu, hu1, hu2⟩ := hnm m hm
        have hu' := (hunc0 hk u (by simpa [BeamcProofs.Ssa.deref_val] using hu)).mono s01
        have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
        rw [eu, ← hep1] at hu'
        refine ⟨by rw [hep1]; exact m1, m2, m3, fun ho => ?_, u, hu', hu1, ?_⟩
        · have hmem_nc : (u.1, 8#u8, m.2.2) ∈ nc := by rw [← hu'.1]; exact hu2
          obtain ⟨_, -, -, -, -, -, hfr⟩ := hnc _ hmem_nc
          exact Nat.le_trans fg.1.length_le (hfr ho).1
        · rw [hc2, ← hu'.1]
          exact List.mem_append_right _ hu2
    have hcarry_ge : ar4.overflow = false → ∀ i (hi : i < carry3.val.length),
        ar2'.nodes.val.length ≤ carry3.val[i].2.2.val → carry2.val.length ≤ i := by
      intro ho i hi hge
      by_contra hlt
      have hmem1 : carry3.val[i] ∈ carry2.val := by
        have hi1 : i < carry2.val.length := by omega
        have heq : carry3.val[i] = carry2.val[i] := by simp only [hc2, List.getElem_append_left hi1]
        rw [heq]; exact List.getElem_mem hi1
      have ho2 : ar2'.overflow = false := by
        cases hh : ar2'.overflow
        · rfl
        · rw [(freshGrow_trans fg fg4).2.1 hh] at ho; cases ho
      rcases hcar12 _ hmem1 with he1 | hctx
      · rcases hcar1 _ he1 with he0 | hcs
        · have hrc := (hcar0 (by simpa using hk) _ he0).mono s01
          obtain ⟨-, -, -, -, -, -, w, hw, -, -⟩ := hrc
          have := (List.getElem?_eq_some_iff.mp hw).1
          simp only [wArena, List.length_map] at this
          omega
        · obtain ⟨-, -, ⟨r, -, -, hn⟩, -⟩ := hcs
          have := (List.getElem?_eq_some_iff.mp (hn ho2)).1
          simp only [wArena, List.length_map] at this
          omega
      · rcases hctx.2.2.2.2.2.2.2 ho2 with ⟨hv, -⟩ | ⟨hs, -⟩
        · cases hw : (wArena ar2')[carry3.val[i].2.2.val]? with
          | none => simp [hw] at hv
          | some w =>
            have := (List.getElem?_eq_some_iff.mp hw).1
            simp only [wArena, List.length_map] at this
            omega
        · obtain ⟨w, hw, -⟩ := hs _ .refl
          have := (List.getElem?_eq_some_iff.mp hw).1
          simp only [wArena, List.length_map] at this
          omega
    have hcarry_bounds : ar4.overflow = false →
        (∀ e ∈ carry3.val, ar2'.nodes.val.length ≤ e.2.2.val → ar3.nodes.val.length ≤ e.2.2.val) ∧
        (∀ i j (hi : i < carry3.val.length) (hj : j < carry3.val.length),
          ar2'.nodes.val.length ≤ carry3.val[i].2.2.val →
          ar2'.nodes.val.length ≤ carry3.val[j].2.2.val →
          carry3.val[i].2.2 = carry3.val[j].2.2 → i = j) := fun ho =>
      ⟨fun e he hge => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hli := hcarry_ge ho i hi hge
        have hmem_nc : carry3.val[i] ∈ nc := by
          have := List.getElem_mem (l := nc) (n := i - carry2.val.length) (by
            rw [hc2, List.length_append] at hi; omega)
          have he' : carry3.val[i] = nc[i - carry2.val.length]'(
              by rw [hc2, List.length_append] at hi; omega) := by
            simp only [hc2, List.getElem_append_right hli]
          rwa [he']
        obtain ⟨_, -, -, -, -, -, hfr⟩ := hnc _ hmem_nc
        exact (hfr ho).1,
      fun i j hi hj hgi hgj heq => huniq ho i j hi hj (hcarry_ge ho i hi hgi) (hcarry_ge ho j hj hgj) heq⟩
    refine ⟨carry3, ok1, ar2', st1, ho1, v8, T', G', Z', Mv2, Pa, C, by rw [hst4], ⟨⟨ar3, h2', fg4, fun _ => hcarry_bounds⟩, recd2⟩, ch, hep1,
      hub1, hcar, freshGrow_trans fg fg4, hlen,
      fun j hj hj' => RegOK.mono fg4.1 fg4.2.1 (hreg j hj hj'),
      fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun L ba cv => ?_, fun ba no1 => loop0_regs_old R h0 ba (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no1)⟩
    · rcases hckG e he with he | ⟨ep', w, sz, hep', hm, hk', hne⟩
      · have := fG e he
        simp only [BeamcProofs.Ssa.deref_val] at this
        exact Or.inl ⟨this.1, by rw [hc2]; exact held_mono_carry fg4.1 this.2⟩
      · exact Or.inr ⟨ep', w, sz, by simpa [hep1] using hep', by rw [hMv2]; exact List.mem_append_left _ hm,
          ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk'⟩, hne⟩
    · rcases hckT e he with he | ⟨ep', w, tag, sz, hep', hm, hk'⟩
      · have := fT e he
        simp only [BeamcProofs.Ssa.deref_val] at this
        exact Or.inl ⟨this.1, by rw [hc2]; exact rootHeld_mono_carry fg4.1 this.2⟩
      · exact Or.inr ⟨ep', w, tag, sz, by simpa [hep1] using hep', by rw [hMv2]; exact List.mem_append_left _ hm,
          known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk'⟩
    · rcases hckZ e he with he | ⟨ep', w, tag, hep', hm, hk', hgt⟩
      · have := fZ e he
        simp only [BeamcProofs.Ssa.deref_val] at this
        exact Or.inl ⟨this.1, by rw [hc2]; exact rootHeld_mono_carry fg4.1 this.2⟩
      · exact Or.inr ⟨ep', w, tag, by simpa [hep1] using hep', by rw [hMv2]; exact List.mem_append_left _ hm,
          ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk'⟩, hgt⟩
    · have := fC e he
      simp only [BeamcProofs.Ssa.deref_val] at this
      exact ⟨this.1, by rw [hc2]; exact rootHeld_mono_carry fg4.1 this.2⟩
    · obtain ⟨ba1, cv1⟩ := loop0_cov R h0 ba cv
      exact ⟨BeamcProofs.CertCheck.LiveWalk.below_next ba1
        (BeamcProofs.CertCheck.SubstState.sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g1) rfl),
        BeamcProofs.CertCheck.LiveWalk.Cov.mono g1 cv1⟩
  · rename_i hk
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    subst e2 e3
    have ho1 : o = (if ok1 then some carry2 else none) := by rw [if_neg hk]; exact e1.symm
    have fgR : FreshGrow ar3 ar3 :=
      ⟨List.prefix_refl _, id, fun _ _ hk' _ hnd => absurd (List.getElem?_eq_some_iff.mp hnd).1 (by omega)⟩
    refine ⟨carry2, ok1, ar2', st1, ho1, v8, T', G', Z', Mv, Pa, C, rfl,
      ⟨⟨ar3, h2', fgR, fun hok => absurd hok hk⟩,
        ⟨recd.1, recd.2.imp fun _ ⟨h1, h2⟩ => ⟨h1, fun m hm => (h2 m hm).imp_right False.elim⟩⟩⟩,
      ch, hep1, hub1,
      fun hok => absurd hok hk, fg, hlen, hreg,
      fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun L ba cv => ?_, fun ba no1 => loop0_regs_old R h0 ba (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no1)⟩
    · rcases hckG e he with he | ⟨ep', w, sz, hep', hm, hk', hne⟩
      · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fG e he)
      · exact Or.inr ⟨ep', w, sz, by simpa [hep1] using hep', hm, ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk'⟩, hne⟩
    · rcases hckT e he with he | ⟨ep', w, tag, sz, hep', hm, hk'⟩
      · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fT e he)
      · exact Or.inr ⟨ep', w, tag, sz, by simpa [hep1] using hep', hm, known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk'⟩
    · rcases hckZ e he with he | ⟨ep', w, tag, hep', hm, hk', hgt⟩
      · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fZ e he)
      · exact Or.inr ⟨ep', w, tag, by simpa [hep1] using hep', hm, ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk'⟩, hgt⟩
    · simpa [BeamcProofs.Ssa.deref_val] using fC e he
    · obtain ⟨ba1, cv1⟩ := loop0_cov R h0 ba cv
      exact ⟨BeamcProofs.CertCheck.LiveWalk.below_next ba1
        (BeamcProofs.CertCheck.SubstState.sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g1) rfl),
        BeamcProofs.CertCheck.LiveWalk.Cov.mono g1 cv1⟩

/-- **`gc_boundary` only grows the arena** (`gcBoundary_grow`). -/
theorem gcBoundary_grow (R : Reads) {ar ar2 : Arena} {st st2 : MState}
    {roots saved : Slice Loc} {en : Bool} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2)) :
    Grow (ar, st) (ar2, st2) := by
  rcases gc_boundary_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h with
    ⟨-, rfl, rfl⟩ | ⟨-, -, ar1, st1, -, v, T, G, Z, Mv, Pa, -, -, -, ch, -, -, -, fg, -⟩
  · exact grow_of_step (BeamcProofs.CertCheck.Coh.step_refl _)
  · exact grow_trans (grow_of_step ch.1) ⟨fg.1, fg.2.1⟩

/-- **`BarrierGcGrowsP`** (LV's `GcGrows` conjunct): the checker's step at a barrier
(`barrier_gc_step`: a collecting barrier is `gc_boundary`, anything else leaves the arena) only
grows the arena. -/
theorem barrierGc_grow (R : Reads) {ar ar2 : Arena} {st st2 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice opt_verify.seg.Write} {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar2, st2)) :
    Grow (ar, st) (ar2, st2) := by
  unfold certcheck_mach.barrier_gc_step at h
  have refl : Grow (ar, st) (ar, st) := ⟨List.prefix_rfl, id⟩
  cases kind with
  | Barrier op imm args roots =>
    try dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact refl
      obtain ⟨sv, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact gcBoundary_grow R h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact refl
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact refl
  | _ =>
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact refl

end BeamcProofs.CertCheck.ApplyGcSpec
