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

/-- **A new entry**: a root register's word `w` of the base, and its new node `k` (another one). -/
def NameOf (st1 : MState) (regs : List (U32 × U32)) (roots : Slice Loc) (m : U32 × U32 × U32) : Prop :=
  m.1.val = st1.epoch.val + 1 ∧ m.2.1 ≠ m.2.2 ∧
  ∃ (j : Nat) (hj : j < st1.regs.val.length) (hj' : j < regs.length),
    st1.regs.val[j].2 = m.2.1 ∧ regs[j].2 = m.2.2 ∧
      certcheck_mach.loc_in roots (.Reg st1.regs.val[j].1) = ok true

/-- **What the collection records** (MOVED-OK): the closed epoch's snapshot, and names of root registers' words. -/
def Recorded (st1 : MState) (regs : List (U32 × U32)) (roots : Slice Loc)
    (Mv : alloc.vec.Vec (U32 × U32 × U32)) (Pa : alloc.vec.Vec certcheck_mach.Past) : Prop :=
  (∃ c, ClosedAt st1 c ∧ Pa.val = st1.past.val ++ [c]) ∧
  ∃ nw, Mv.val = st1.moved.val ++ nw ∧ ∀ m ∈ nw, NameOf st1 regs roots m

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
    (Mv : alloc.vec.Vec (U32 × U32 × U32)) (Pa : alloc.vec.Vec certcheck_mach.Past) : MState :=
  { regs := v, flags := ssa_sym.sym.NONE, mem := carry, epoch := ep, epoch_regs := er,
    stack_lo := st1.stack_lo, stack_hi := st1.stack_hi, terms := T, unboxed := st1.unboxed,
    raw := st1.raw, tags := G, sizes := Z, heap_reg := st1.heap_reg, heap0 := ssa_sym.sym.NONE, room := 0#i64,
    csr_homes := st1.csr_homes, mem_facts := alloc.vec.Vec.len carry,
    moved := Mv, past := Pa }

variable {lits : certcheck_word.Lits}

/-- A carried word: a root slot or a CSR home. -/
def CarryOK (R : Reads) (ar : Arena) (st : MState) (en : Bool) (roots : Slice Loc)
    (e : U32 × U8 × U32) : Prop :=
  RootCarry R ar st st.epoch.val (ubS st) roots e ∨ CsrCarry R ar st en e

/-- **What an accepted `apply_gc ar st roots kept room en` is**, at its states: the base
`(ar1, st1)` after loops 0 and 1 (a `Chain` from the start), the collected `(ar2, st2)`, and the
result `(arF, stF)` (the collected state, or with `room > 0` and a heap register, its heap
register read). `saved` is `with_csrs kept`. -/
def GcOut (R : Reads) (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots kept : Slice Loc) (room : U32) (en : Bool) (saved : Slice Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st2 : MState) (arF : Arena) (stF : MState) : Prop :=
  ∃ sv carry v ep er T G Z Mv Pa,
    (certcheck_mach.with_csrs kept = ok sv ∧
      -- the base keeps the walk's cover for any predicate (`PendFree` at the base), and `Below`
      ∀ L : Nat → Prop, (ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st)) →
        BeamcProofs.CertCheck.LiveWalk.Cov L ar st →
        (ar1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar1, st1)) ∧
          BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st1) ∧ saved = alloc.vec.Vec.deref sv ∧
    st2 = gcState st1 v carry ep er T G Z Mv Pa ∧
    -- the register loop (it pins the registers), and what is recorded of the closed epoch
    (certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
      st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.raw st1.tags st1.sizes st1.heap_reg st1.heap0
      st1.room st1.csr_homes st1.mem_facts st1.moved st1.past roots saved en st1.epoch 0#usize = ok (ar2, v) ∧
      Recorded st1 v.val roots Mv Pa) ∧
    -- what they are
    Chain R lits (ar, st) (ar1, st1) ∧ st1.epoch = st.epoch ∧ st1.unboxed = st.unboxed ∧
    (∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e) ∧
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
  obtain ⟨⟨ar1, st1, ok1, carry⟩, h0, hg⟩ := (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
  try simp only [bind_ok] at hg
  obtain ⟨⟨ar2, v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, carry1⟩, h1, hg⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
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
  have e := Result.ok_injective hg
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst carry1 ar3' stF'
  have l0 := fun lits : certcheck_word.Lits => loop0_spec (lits := lits) R (memLocs_spec hrs) h0
  obtain ⟨ch0, hcar0⟩ := l0 ⟨alloc.vec.Vec.new _⟩
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcar1⟩ :=
    loop1_spec R h1
  have hep1 : st1.epoch = st.epoch := ch0.1.2.2.2.2.1
  have hub1 : st1.unboxed = st.unboxed := Step.unboxed ch0.1
  rw [← hep1] at h2
  have h2' := h2
  obtain ⟨fg, hlen, hreg⟩ := loop2_spec h2
  -- the base: after loops 0 and 1
  have s01 : Step (ar1, st1) (ar2, st1) := BeamcProofs.CertCheck.Rebuild.step_of_grows g1
  have ch : ∀ lits : certcheck_word.Lits, Chain R lits (ar, st) (ar2, st1) := fun lits =>
    chain_trans (l0 lits).1 (chain_grows R g1)
  have hcar : ∀ e ∈ c.val, CarryOK R ar2 st1 en roots e := by
    intro e he
    rcases hcar1 e he with he0 | hcs
    · left
      have := (hcar0 hok e he0).mono s01
      have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
      rw [eu, ← hep1] at this
      exact this
    · exact .inr hcs
  -- the fact filter
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, hG, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, hT, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, hZ, hf⟩ := (bind_eq_ok _ _ _).mp hf
  have fG := filter_tags hG (by simp)
  have fT := filter_terms hT (by simp)
  have fZ := filter_sizes hZ (by simp)
  okc hf
  obtain ⟨Mv, Pa, rfl, recd⟩ := record_moved_spec (st1 := st1) hrm (closed_epoch_spec hcl) (clone_val hold) rfl rfl rfl
  obtain ⟨T', G', Z', rfl, hckT, hckG, hckZ⟩ := carry_known_moved_spec hckm
  -- the new epoch
  unfold certcheck_mach.new_epoch at hn
  obtain ⟨ep, hep, hn⟩ := (bind_eq_ok _ _ _).mp hn
  obtain ⟨er, her, hn⟩ := (bind_eq_ok _ _ _).mp hn
  okc hn
  have herv := clone_val her
  have hepv : ep.val = st1.epoch.val + 1 := by
    have := UScalar.add_equiv st1.epoch 1#u32
    rw [hep] at this; simp at this; omega
  refine ⟨_, ar2, st1, ar3, gcState st1 v8 c ep er T' G' Z' Mv Pa, fun lits => ⟨sv, c, v8, ep, er, T', G', Z', Mv, Pa,
    ⟨hsv, fun L ba cv => by
      obtain ⟨ba1, cv1⟩ := loop0_cov R h0 ba cv
      exact ⟨BeamcProofs.CertCheck.LiveWalk.below_next ba1
        (BeamcProofs.CertCheck.SubstState.sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g1) rfl),
        BeamcProofs.CertCheck.LiveWalk.Cov.mono g1 cv1⟩⟩, rfl,
    rfl, ⟨h2', recd⟩, ch lits, hep1, hub1, hcar, fg, hlen, hreg, ?_, ?_,
    ?_, herv, hepv, ?_⟩⟩
  · intro e he
    rcases hckG e he with he | ⟨ep', w, sz, hep', hm, hk, hne⟩
    · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fG e he)
    · exact Or.inr ⟨ep', w, sz, by simpa [hep1] using hep', hm, ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩, hne⟩
  · intro e he
    rcases hckT e he with he | ⟨ep', w, tag, sz, hep', hm, hk⟩
    · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fT e he)
    · exact Or.inr ⟨ep', w, tag, sz, by simpa [hep1] using hep', hm, known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩
  · intro e he
    rcases hckZ e he with he | ⟨ep', w, tag, hep', hm, hk, hgt⟩
    · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fZ e he)
    · exact Or.inr ⟨ep', w, tag, by simpa [hep1] using hep', hm, ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩, hgt⟩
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
  ∃ v T G Z Mv Pa,
    st2 = { st1 with regs := v, terms := T, tags := G, sizes := Z, moved := Mv, past := Pa } ∧
    (certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
      st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.raw st1.tags st1.sizes st1.heap_reg st1.heap0
      st1.room st1.csr_homes st1.mem_facts st1.moved st1.past roots saved en st1.epoch 0#usize = ok (ar2, v) ∧
      Recorded st1 v.val roots Mv Pa) ∧
    Chain R lits (ar, st) (ar1, st1) ∧ st1.epoch = st.epoch ∧ st1.unboxed = st.unboxed ∧
    (okb = true → ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e) ∧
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
  obtain ⟨⟨ar1, st1, ok1, carry⟩, h0, h⟩ :=
    (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, carry1⟩, h1, h⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨cl, hcl, h⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp h
  obtain ⟨old, hold, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, h2, h⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stM, hf, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stR, hrm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨stF, hckm, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨ch0, hcar0⟩ := loop0_spec (lits := lits) R (memLocs_spec hrs) h0
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcar1⟩ :=
    loop1_spec R h1
  have hep1 : st1.epoch = st.epoch := ch0.1.2.2.2.2.1
  have hub1 : st1.unboxed = st.unboxed := Step.unboxed ch0.1
  rw [← hep1] at h2
  have h2' := h2
  obtain ⟨fg, hlen, hreg⟩ := loop2_spec h2
  have s01 : Step (ar1, st1) (ar2', st1) := BeamcProofs.CertCheck.Rebuild.step_of_grows g1
  have ch : Chain R lits (ar, st) (ar2', st1) := chain_trans ch0 (chain_grows R g1)
  have hcar : ok1 = true → ∀ e ∈ carry1.val, CarryOK R ar2' st1 en roots e := by
    intro hok e he
    rcases hcar1 e he with he0 | hcs
    · left
      have := (hcar0 hok e he0).mono s01
      have eu : ubS st = ubS st1 := by simp only [ubS, hub1]
      rw [eu, ← hep1] at this
      exact this
    · exact .inr hcs
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, hG, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, hT, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, hZ, hf⟩ := (bind_eq_ok _ _ _).mp hf
  have fG := filter_tags hG (by simp)
  have fT := filter_terms hT (by simp)
  have fZ := filter_sizes hZ (by simp)
  okc hf
  obtain ⟨Mv, Pa, rfl, recd⟩ := record_moved_spec (st1 := st1) hrm (closed_epoch_spec hcl) (clone_val hold) rfl rfl rfl
  obtain ⟨T', G', Z', rfl, hckT, hckG, hckZ⟩ := carry_known_moved_spec hckm
  have ho : o = (if ok1 then some carry1 else none) ∧ ar2 = ar3 ∧
      st2 = { st1 with regs := v8, terms := T', tags := G', sizes := Z', moved := Mv, past := Pa } := by
    split at h
    · rename_i hk
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      exact ⟨by rw [if_pos hk]; exact e1.symm, e2.symm, e3.symm⟩
    · rename_i hk
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      exact ⟨by rw [if_neg hk]; exact e1.symm, e2.symm, e3.symm⟩
  obtain ⟨ho1, rfl, rfl⟩ := ho
  refine ⟨carry1, ok1, ar2', st1, ho1, v8, T', G', Z', Mv, Pa, rfl, ⟨h2', recd⟩, ch, hep1, hub1, hcar, fg, hlen, hreg,
    ?_, ?_, ?_, (fun L ba cv => ?_), (fun ba no1 => loop0_regs_old R h0 ba (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no1))⟩
  · intro e he
    rcases hckG e he with he | ⟨ep', w, sz, hep', hm, hk, hne⟩
    · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fG e he)
    · exact Or.inr ⟨ep', w, sz, by simpa [hep1] using hep', hm, ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩, hne⟩
  · intro e he
    rcases hckT e he with he | ⟨ep', w, tag, sz, hep', hm, hk⟩
    · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fT e he)
    · exact Or.inr ⟨ep', w, tag, sz, by simpa [hep1] using hep', hm, known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩
  · intro e he
    rcases hckZ e he with he | ⟨ep', w, tag, hep', hm, hk, hgt⟩
    · exact Or.inl (by simpa [BeamcProofs.Ssa.deref_val] using fZ e he)
    · exact Or.inr ⟨ep', w, tag, by simpa [hep1] using hep', hm, ⟨known, hknown, by simpa [BeamcProofs.Ssa.deref_val] using hk⟩, hgt⟩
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
    ⟨-, rfl, rfl⟩ | ⟨-, -, ar1, st1, -, v, T, G, Z, Mv, Pa, -, -, ch, -, -, -, fg, -⟩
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
