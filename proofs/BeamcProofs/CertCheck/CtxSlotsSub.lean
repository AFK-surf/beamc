import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.TgtBarrier
import BeamcProofs.CertCheck.FinishBarrierRun
import BeamcProofs.CertCheck.InArenaWalk
import BeamcProofs.CertCheck.CutWalk

/-!
# `ctx_slots ⊆ terms` along accepted walks

`MState.ctx_slots` starts empty (`MState.new`), `record_ctx_slots` only pushes elements of a
barrier's `terms` (which `finish_barrier` appends to `st.terms`), and `gc_filter_facts` filters both
`terms` and `ctx_slots` with the exact same `root_keeps_val` predicate. So `∀ b ∈ st.ctx_slots.val,
b ∈ st.terms.val` holds at every state of an accepted walk, and hence `PendFree` already covers
`ctx_slots` without widening `Live.StateNode`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CtxSlotsSub

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok)
open BeamcProofs.CertCheck.CutWalk (WalkRun TgtAt)
open BeamcProofs.SsaSym.W (Reads)

/-- Unfold `alloc.vec.Vec.push` equality (avoids name clashes with `push_ok` simp lemmas). -/
private theorem vec_push_eq {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] :=
  BeamcProofs.Ssa.push_ok v x w h

/-- Completeness of `gc_filter_facts_loop1`: every element of `v3` at index `≥ k` accepted by
`root_keeps_val` appears in the output. -/
theorem filter_terms_has
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {v : alloc.vec.Vec (U32 × U32)} {i : U32}
    {v1 : alloc.vec.Vec (U32 × U8 × U32)} {i1 : U32} {v2 : alloc.vec.Vec (U32 × U32)}
    {i2 i3 : I64} {v3 : alloc.vec.Vec U32} {v4 rv : alloc.vec.Vec Bool}
    {v5 : alloc.vec.Vec (U32 × U64)} {v6 : alloc.vec.Vec (U32 × I64)} {i4 i5 : U32}
    {i6 : I64} {v7 : alloc.vec.Vec (U32 × U32)} {i7 : Usize}
    {mvd : alloc.vec.Vec (U32 × U32 × U32)} {pst : alloc.vec.Vec certcheck_mach.Past}
    {cs : alloc.vec.Vec U32} {crb : alloc.vec.Vec (U32 × U32 × U64)} {roots : Slice opt_verify.seg.Loc}
    {carry : Slice (U32 × U8 × U32)} {terms out : alloc.vec.Vec U32} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop1 ar v i v1 i1 v2 i2 i3 v3 v4 rv v5 v6 i4 i5 i6 v7 i7
      mvd pst cs crb roots carry terms k = ok out) :
    ∀ e, (e ∈ terms.val ∨ ∃ (j : Nat) (hj : j < v3.val.length), k.val ≤ j ∧ v3.val[j] = e ∧
      certcheck_mach.root_keeps_val ar
        { regs := v, flags := i, mem := v1, epoch := i1, epoch_regs := v2, stack_lo := i2,
          stack_hi := i3, terms := v3, unboxed := v4, raw := rv, tags := v5, sizes := v6,
          heap_reg := i4, heap0 := i5, room := i6, csr_homes := v7, mem_facts := i7, moved := mvd,
          past := pst, ctx_slots := cs, ctx_rem_bounds := crb } roots carry e = ok true) →
      e ∈ out.val := by
  intro e he
  unfold certcheck_mach.gc_filter_facts_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => certcheck_mach.gc_filter_facts_loop1.body ar v
      i v1 i1 v2 i2 i3 v3 v4 rv v5 v6 i4 i5 i6 v7 i7 mvd pst cs crb roots carry y.1 y.2)
    (fun (y : alloc.vec.Vec U32 × Usize) =>
      e ∈ y.1.val ∨ ∃ (j : Nat) (hj : j < v3.val.length), y.2.val ≤ j ∧ v3.val[j] = e ∧
        certcheck_mach.root_keeps_val ar
          { regs := v, flags := i, mem := v1, epoch := i1, epoch_regs := v2, stack_lo := i2,
            stack_hi := i3, terms := v3, unboxed := v4, raw := rv, tags := v5, sizes := v6,
            heap_reg := i4, heap0 := i5, room := i6, csr_homes := v7, mem_facts := i7, moved := mvd,
            past := pst, ctx_slots := cs, ctx_rem_bounds := crb } roots carry e = ok true)
    (fun r => e ∈ r.val) ?_ ?_ _ _ he h
  · rintro ⟨tg, kk⟩ ⟨tg', kk'⟩ inv step
    unfold certcheck_mach.gc_filter_facts_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      have ec := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at ec
      obtain ⟨rfl, rfl⟩ := ec
      obtain ⟨hl, hae⟩ := vidx_ok _ _ _ hb
      have hkv : k1.val = kk.val + 1 := add1_ok kk k1 hk1
      rcases inv with hmem | ⟨j, hj, hkj, hje, hrk⟩
      · left
        split at ht1
        · rw [vec_push_eq ht1]; exact List.mem_append_left _ hmem
        · rw [← Result.ok_injective ht1]; exact hmem
      · by_cases hjk : j = kk.val
        · subst hjk
          have ha_eq : a = e := by rw [hae, hje]
          subst ha_eq
          rw [hrk] at hkb
          have hkb' : kb = true := (Result.ok_injective hkb).symm
          subst hkb'
          simp only [↓reduceIte] at ht1
          left; rw [vec_push_eq ht1]; simp
        · right; exact ⟨j, hj, by dsimp only; omega, hje, hrk⟩
    · cases Result.ok_injective step
  · rintro ⟨tg, kk⟩ r inv step
    unfold certcheck_mach.gc_filter_facts_loop1.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have ed := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at ed
      rw [← ed]
      rcases inv with hmem | ⟨j, hj, hkj, -, -⟩
      · exact hmem
      · exfalso
        have hge : ¬ kk.val < v3.val.length := by
          rename_i hnl; simpa [alloc.vec.Vec.len] using hnl
        omega

/-- Soundness of `gc_filter_facts_loop3`: every element of the output was in `cs` and accepted by
`root_keeps_val`. -/
theorem filter_ctx_slots_mem
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {v : alloc.vec.Vec (U32 × U32)} {i : U32}
    {v1 : alloc.vec.Vec (U32 × U8 × U32)} {i1 : U32} {v2 : alloc.vec.Vec (U32 × U32)}
    {i2 i3 : I64} {v3 : alloc.vec.Vec U32} {v4 rv : alloc.vec.Vec Bool}
    {v5 : alloc.vec.Vec (U32 × U64)} {v6 : alloc.vec.Vec (U32 × I64)} {i4 i5 : U32}
    {i6 : I64} {v7 : alloc.vec.Vec (U32 × U32)} {i7 : Usize}
    {mvd : alloc.vec.Vec (U32 × U32 × U32)} {pst : alloc.vec.Vec certcheck_mach.Past}
    {cs : alloc.vec.Vec U32} {crb : alloc.vec.Vec (U32 × U32 × U64)} {roots : Slice opt_verify.seg.Loc}
    {carry : Slice (U32 × U8 × U32)} {ctx out : alloc.vec.Vec U32} {k : Usize}
    (h : certcheck_mach.gc_filter_facts_loop3 ar v i v1 i1 v2 i2 i3 v3 v4 rv v5 v6 i4 i5 i6 v7 i7
      mvd pst cs crb roots carry ctx k = ok out)
    (hi : ∀ e ∈ ctx.val, e ∈ cs.val ∧
      certcheck_mach.root_keeps_val ar
        { regs := v, flags := i, mem := v1, epoch := i1, epoch_regs := v2, stack_lo := i2,
          stack_hi := i3, terms := v3, unboxed := v4, raw := rv, tags := v5, sizes := v6,
          heap_reg := i4, heap0 := i5, room := i6, csr_homes := v7, mem_facts := i7, moved := mvd,
          past := pst, ctx_slots := cs, ctx_rem_bounds := crb } roots carry e = ok true) :
    ∀ e ∈ out.val, e ∈ cs.val ∧
      certcheck_mach.root_keeps_val ar
        { regs := v, flags := i, mem := v1, epoch := i1, epoch_regs := v2, stack_lo := i2,
          stack_hi := i3, terms := v3, unboxed := v4, raw := rv, tags := v5, sizes := v6,
          heap_reg := i4, heap0 := i5, room := i6, csr_homes := v7, mem_facts := i7, moved := mvd,
          past := pst, ctx_slots := cs, ctx_rem_bounds := crb } roots carry e = ok true := by
  unfold certcheck_mach.gc_filter_facts_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => certcheck_mach.gc_filter_facts_loop3.body ar v
      i v1 i1 v2 i2 i3 v3 v4 rv v5 v6 i4 i5 i6 v7 i7 mvd pst cs crb roots carry y.1 y.2)
    (fun (y : alloc.vec.Vec U32 × Usize) => ∀ e ∈ y.1.val, e ∈ cs.val ∧
      certcheck_mach.root_keeps_val ar
        { regs := v, flags := i, mem := v1, epoch := i1, epoch_regs := v2, stack_lo := i2,
          stack_hi := i3, terms := v3, unboxed := v4, raw := rv, tags := v5, sizes := v6,
          heap_reg := i4, heap0 := i5, room := i6, csr_homes := v7, mem_facts := i7, moved := mvd,
          past := pst, ctx_slots := cs, ctx_rem_bounds := crb } roots carry e = ok true)
    (fun r => ∀ e ∈ r.val, e ∈ cs.val ∧
      certcheck_mach.root_keeps_val ar
        { regs := v, flags := i, mem := v1, epoch := i1, epoch_regs := v2, stack_lo := i2,
          stack_hi := i3, terms := v3, unboxed := v4, raw := rv, tags := v5, sizes := v6,
          heap_reg := i4, heap0 := i5, room := i6, csr_homes := v7, mem_facts := i7, moved := mvd,
          past := pst, ctx_slots := cs, ctx_rem_bounds := crb } roots carry e = ok true) ?_ ?_ _ _ hi h
  · rintro ⟨tg, kk⟩ ⟨tg', kk'⟩ inv step
    unfold certcheck_mach.gc_filter_facts_loop3.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨a, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kb, hkb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have ec := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at ec
      obtain ⟨rfl, rfl⟩ := ec
      obtain ⟨hl, hae⟩ := vidx_ok _ _ _ hb
      split at ht1
      · rename_i hkt
        subst hkt
        rw [vec_push_eq ht1]
        intro e he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | he'
        · exact inv e he'
        · subst he'; exact ⟨by rw [hae]; exact List.getElem_mem hl, hkb⟩
      · rw [← Result.ok_injective ht1]; exact inv
    · cases Result.ok_injective step
  · rintro ⟨tg, kk⟩ r inv step
    unfold certcheck_mach.gc_filter_facts_loop3.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have ed := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at ed
      rw [← ed]; exact inv

/-- `gc_filter_facts` preserves `ctx_slots ⊆ terms`. -/
theorem gcFilterFacts_ctx_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {roots : Slice opt_verify.seg.Loc}
    {carry : Slice (U32 × U8 × U32)}
    (h : certcheck_mach.gc_filter_facts ar st roots carry = ok st')
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val) :
    ∀ b ∈ st'.ctx_slots.val, b ∈ st'.terms.val := by
  unfold certcheck_mach.gc_filter_facts at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨T, hT, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨C, hC, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [← Result.ok_injective h]
  intro b hb
  obtain ⟨hbc, hkb⟩ := filter_ctx_slots_mem hC (by simp) b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hsub b hbc)
  exact filter_terms_has hT _ (.inr ⟨j, hj, Nat.zero_le _, rfl, hkb⟩)

/-- `gc_boundary` preserves `ctx_slots ⊆ terms`. -/
theorem gcBoundary_ctx_sub (R : Reads) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar', st'))
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val) :
    ∀ b ∈ st'.ctx_slots.val, b ∈ st'.terms.val := by
  unfold certcheck_mach.gc_boundary at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2]; exact hsub
  obtain ⟨known, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, st1, ok1, carry, uncarried⟩, h0, h⟩ :=
    (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Bool ×
      alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  try simp only [bind_ok] at h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1⟩,
    h1, h⟩ :=
    (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (U32 × U32) × U32 ×
      alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 ×
      alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) ×
      alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize ×
      alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × U32 × U64) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨carry2, -, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨cl, -, h⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp h
  obtain ⟨old, -, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, -, h⟩ := (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stM, hgf, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  obtain ⟨stR, hrm, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  obtain ⟨stF, hckm, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  have hsub0 : ∀ b ∈ st1.ctx_slots.val, b ∈ st1.terms.val := by
    obtain ⟨ch0, -⟩ := BeamcProofs.CertCheck.ApplyGcMem.loop0_spec
      (lits := certcheck_word.Lits.mk (alloc.vec.Vec.new _)) R
      (BeamcProofs.CertCheck.ApplyGcMem.memLocs_spec hrs) h0
    have e1 : st1.ctx_slots = st.ctx_slots := ch0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have e2 : st1.terms = st.terms := ch0.1.2.2.2.2.2.2.2.1
    rw [e1, e2]; exact hsub
  have hsub1 : ∀ b ∈ cs.val, b ∈ v3.val := by
    obtain ⟨-, -, -, -, -, -, -, -, et, -, -, -, -, -, -, -, -, -, -, -, ec, -, -⟩ :=
      BeamcProofs.CertCheck.ApplyGcMem.loop1_spec R h1
    rw [ec, et]; exact hsub0
  have hsub2 : ∀ b ∈ stM.ctx_slots.val, b ∈ stM.terms.val := gcFilterFacts_ctx_sub hgf hsub1
  unfold certcheck_mach.record_moved at hrm
  obtain ⟨_, -, hrm⟩ := (bind_eq_ok _ _ _).mp hrm
  obtain ⟨_, -, hrm⟩ := (bind_eq_ok _ _ _).mp hrm
  have heq := (Result.ok_injective hrm).symm
  have hck_eq : stF.ctx_slots = stR.ctx_slots ∧ ∀ b ∈ stR.terms.val, b ∈ stF.terms.val := by
    unfold certcheck_mach.carry_known_moved at hckm
    obtain ⟨_, -, hckm⟩ := (bind_eq_ok _ _ _).mp hckm
    obtain ⟨⟨T', G', Z'⟩, hl, hckm⟩ := (bind_eq_ok _ _ _).mp hckm
    have hstF := Result.ok_injective hckm; subst hstF
    refine ⟨rfl, ?_⟩
    have hsub_l00 : ∀ (a : alloc.vec.Vec U32) (b : alloc.vec.Vec (U32 × U64)) (c : alloc.vec.Vec (U32 × I64))
        (w k : U32) (i : Usize) (f : Bool) (a' b' c'),
        certcheck_mach.carry_known_moved_loop0_loop0 a b c known.deref w k i f = ok (a', b', c') →
        ∀ x ∈ a.val, x ∈ a'.val := by
      intro a b c w k i f a' b' c' h00
      unfold certcheck_mach.carry_known_moved_loop0_loop0 at h00
      exact BeamcProofs.Opt.Escape.loop_success _
        (fun s : alloc.vec.Vec U32 × _ × _ × _ × _ => ∀ x ∈ a.val, x ∈ s.1.val)
        (fun r : alloc.vec.Vec U32 × _ × _ => ∀ x ∈ a.val, x ∈ r.1.val)
        (fun s y hs stp => by
          unfold certcheck_mach.carry_known_moved_loop0_loop0.body at stp; dsimp only at stp
          split at stp
          · split at stp
            · cases Result.ok_injective stp
            · obtain ⟨⟨i1, i2, i3⟩, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              obtain ⟨⟨a', b', c', md'⟩, hbr, stp⟩ := (bind_eq_ok _ _ _).mp stp
              obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              cases Result.ok_injective stp
              split at hbr
              · obtain ⟨a1, ha1, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
                obtain ⟨_, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
                obtain ⟨_, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
                cases Result.ok_injective hbr
                intro x hx
                rw [BeamcProofs.Ssa.push_ok _ _ _ ha1]
                exact List.mem_append_left _ (hs x hx)
              · cases Result.ok_injective hbr; exact hs
          · cases Result.ok_injective stp)
        (fun s y hs stp => by
          unfold certcheck_mach.carry_known_moved_loop0_loop0.body at stp; dsimp only at stp
          split at stp
          · split at stp
            · cases Result.ok_injective stp; exact hs
            · obtain ⟨⟨i1, i2, i3⟩, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              obtain ⟨⟨a', b', c', md'⟩, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              cases Result.ok_injective stp
          · cases Result.ok_injective stp; exact hs)
        _ _ (fun _ hx => hx) h00
    unfold certcheck_mach.carry_known_moved_loop0 at hl
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun s : alloc.vec.Vec U32 × _ × _ × _ => ∀ x ∈ stR.terms.val, x ∈ s.1.val)
      (fun r : alloc.vec.Vec U32 × _ × _ => ∀ x ∈ stR.terms.val, x ∈ r.1.val)
      (fun s y hs stp => by
        unfold certcheck_mach.carry_known_moved_loop0.body at stp; dsimp only at stp
        split at stp
        · obtain ⟨⟨e, w, k⟩, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
          change (if e = _ then _ else _) = ok _ at stp
          split at stp
          · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
            split at stp
            · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              cases Result.ok_injective stp; exact hs
            · obtain ⟨⟨v4, v5, v6⟩, h00, stp⟩ := (bind_eq_ok _ _ _).mp stp
              obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              cases Result.ok_injective stp
              intro x hx; exact hsub_l00 _ _ _ _ _ _ _ _ _ _ h00 x (hs x hx)
          · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
            cases Result.ok_injective stp; exact hs
        · cases Result.ok_injective stp)
      (fun s y hs stp => by
        unfold certcheck_mach.carry_known_moved_loop0.body at stp; dsimp only at stp
        split at stp
        · obtain ⟨⟨e, w, k⟩, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
          change (if e = _ then _ else _) = ok _ at stp
          split at stp
          · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
            split at stp
            · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp; cases Result.ok_injective stp
            · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp
              obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp; cases Result.ok_injective stp
          · obtain ⟨_, -, stp⟩ := (bind_eq_ok _ _ _).mp stp; cases Result.ok_injective stp
        · cases Result.ok_injective stp; exact hs)
      _ _ (fun _ hx => hx) hl
  split at h
  · obtain ⟨⟨ar4, st4, carry3⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨-, ⟨Mv, -, -, hst4, -⟩, -⟩ :=
      BeamcProofs.CertCheck.ApplyGcMem.carry_moved_root_slots_spec hcm
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2, hst4]; dsimp only; rw [hck_eq.1]
    intro b hb; exact hck_eq.2 b (by rw [heq] at hb ⊢; exact hsub2 b hb)
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2, hck_eq.1]
    intro b hb; exact hck_eq.2 b (by rw [heq] at hb ⊢; exact hsub2 b hb)

/-- `apply_gc` preserves `ctx_slots ⊆ terms`. -/
theorem applyGc_ctx_sub (R : Reads) {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st stF : certcheck_mach.MState} {roots kept : Slice opt_verify.seg.Loc}
    {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val) :
    ∀ b ∈ stF.ctx_slots.val, b ∈ stF.terms.val := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  obtain ⟨sv, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ar1, st1⟩, hgb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  | some c =>
    try dsimp only at h
    obtain ⟨st2, hne, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
    obtain ⟨_, _, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne
    have hsub1 := gcBoundary_ctx_sub R hgb hsub
    dsimp only at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨⟨_, ar2, st3⟩, hrg, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have rs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).1.2.2.2.2.2
        have ec : st3.ctx_slots = st1.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have et : st3.terms = st1.terms := rs.2.2.1
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        rw [← e.2.2]; dsimp only; rw [ec, et]; exact hsub1
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        rw [← e.2.2]; exact hsub1
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      rw [← e.2.2]; exact hsub1

/-- `barrier_gc_step` preserves `ctx_slots ⊆ terms`. -/
theorem barrierGc_ctx_sub (R : Reads) {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 : certcheck_mach.MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice opt_verify.seg.Write} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1))
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val) :
    ∀ b ∈ st1.ctx_slots.val, b ∈ st1.terms.val := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    dsimp only at h
    split at h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨saved, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact gcBoundary_ctx_sub R h hsub
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
        rw [← e.2.2]; exact hsub
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  | _ =>
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1

private theorem name_known_terms_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} (h : certcheck_mach.name_known ar st = ok st') :
    ∀ b ∈ st.terms.val, b ∈ st'.terms.val := by
  unfold certcheck_mach.name_known certcheck_mach.name_known_loop at h
  obtain ⟨known, -, h⟩ := (bind_eq_ok _ _ _).mp h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : certcheck_mach.MState × Usize => ∀ b ∈ st.terms.val, b ∈ s.1.terms.val)
    (fun r : certcheck_mach.MState => ∀ b ∈ st.terms.val, b ∈ r.terms.val)
    ?_ ?_ _ _ (fun _ hb => hb) h
  · rintro ⟨s, i⟩ y hinv step
    unfold certcheck_mach.name_known_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨v, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro b hb
      split at hbr
      · cases Result.ok_injective hbr; exact hinv b hb
      · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr]
        exact List.mem_append_left _ (hinv b hb)
    · cases Result.ok_injective step
  · rintro ⟨s, i⟩ y hinv step
    unfold certcheck_mach.name_known_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step; exact hinv

/-- `finish_barrier` preserves `ctx_slots ⊆ terms`. -/
theorem finishBarrier_ctx_sub (R : Reads) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {s : opt_verify.seg.Segment} {st st' : certcheck_mach.MState}
    {step : U32} {res terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step res terms cur = ok (true, ar', st', cur'))
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) →
      BeamcProofs.CertCheck.RegFile.Sorted st1.regs.val)
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val) :
    ∀ b ∈ st'.ctx_slots.val, b ∈ st'.terms.val := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp
  obtain ⟨bw, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  obtain ⟨⟨ws, k, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = ok (true, ar', st', cur') at h
  split at h
  swap; · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  rename_i hok1; subst hok1
  change (if k = res.len then _ else _) = ok (true, ar', st', cur') at h
  split at h
  swap; · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  obtain ⟨⟨o, arA, stA⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  | some c =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st2a, hnk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨st2, hne, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cm, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨arB, stC⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl, -⟩ := e
    have hsubA := barrierGc_ctx_sub R hg hsub
    have hsub_nk : (∀ b ∈ stA.terms.val, b ∈ st2a.terms.val) ∧ st2a.ctx_slots = stA.ctx_slots := by
      split at hnk
      · obtain ⟨T', -, hst2a_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
        exact ⟨fun b hb => name_known_terms_sub hnk b hb, by rw [hst2a_eq]⟩
      · cases Result.ok_injective hnk
        exact ⟨fun _ hb => hb, rfl⟩
    obtain ⟨_, _, -, -, he⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne
    have hsub2 : ∀ b ∈ st2.ctx_slots.val, b ∈ st2.terms.val := by
      intro b hb
      rw [he] at hb ⊢
      exact hsub_nk.1 b (hsubA b (by rwa [hsub_nk.2] at hb))
    have hidx : s.steps.val[step.val]? = some stp := by
      have hiv : (UScalar.cast .Usize step).val = step.val := by simp
      have hiv' : j.val = step.val := by
        rw [← hiv]
        first
          | (cases hj; rfl)
          | (simp only [lift, ok.injEq] at hj; rw [hj])
          | (simp at hj; rw [hj])
          | (simp at hj; rw [← hj])
      rw [estp, ← hiv']; exact List.getElem?_eq_getElem hil
    have srt1 := sorted stp c arA stA _ hidx hg
    have srt2 : BeamcProofs.CertCheck.RegFile.Sorted st2.regs.val := by
      rw [he]; dsimp only
      have : st2a.regs = stA.regs := by
        split at hnk
        · obtain ⟨_, -, hst2a_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
          rw [hst2a_eq]
        · cases Result.ok_injective hnk; rfl
      rw [this]; exact srt1
    have w := BeamcProofs.CertCheck.FinishBarrier.loop2_spec
      (st0 := { st2 with
        flags := ssa_sym.sym.NONE, mem := cm, terms := v, mem_facts := alloc.vec.Vec.len cm })
      rfl srt2 hl2
    have hv_eq := BeamcProofs.CertCheck.FinishBarrier.loop1_zero hv
    intro b hb
    dsimp only at hb ⊢
    rw [w.2.1] at hb ⊢
    dsimp only at hb ⊢
    rw [hv_eq]
    exact List.mem_append_left _ (hsub2 b hb)

/-- Every `b ∈ st.ctx_slots.val` is not pending when `PendFree` holds and `ctx_slots ⊆ terms`. -/
theorem not_pend_ctx_of_sub {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    (fa : BeamcProofs.CertCheck.Walk.Facts ar)
    (pf : BeamcProofs.CertCheck.PendPin.PendFree ps lits (ar, st))
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val)
    (pendVal : ∀ x, BeamcProofs.CertCheck.PendPin.Pend ps x →
      (∃ v, ar.nodes.val[x]? = some (.Val v)) ∨ ∃ j, ar.nodes.val[x]? = some (.Fresh j)) :
    ∀ b ∈ st.ctx_slots.val, (∃ k, ar.nodes.val[b.val]? = some (.Val k)) →
      ¬ BeamcProofs.CertCheck.PendPin.Pend ps b.val := by
  intro b hb ⟨k, hk⟩ hp
  have hv := BeamcProofs.CertCheck.PendFree.val_isValue hk
  exact BeamcProofs.CertCheck.PendFree.reachL_here
    (pf.1 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hsub b hb, rfl⟩))))))
    fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hv hp

private theorem sstep_ctx_sub {a b : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState}
    (hs : BeamcProofs.CertCheck.SubstState.SStep a b)
    (hsub : ∀ x ∈ a.2.ctx_slots.val, x ∈ a.2.terms.val) :
    ∀ x ∈ b.2.ctx_slots.val, x ∈ b.2.terms.val := by
  have rs := hs.1.2.2.2.2.2
  have ec : b.2.ctx_slots = a.2.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have et : b.2.terms = a.2.terms := rs.2.2.1
  rw [ec, et]; exact hsub

set_option maxHeartbeats 800000 in
/-- One walk iteration preserves `ctx_slots ⊆ terms`. -/
theorem iter_ctx_sub (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32)
    {y z : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y z)
    (ia : BeamcProofs.CertCheck.Walk.InArena (y.1, y.2.1))
    (no : z.1.overflow = false)
    (hsub : ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val)
    (nobad : z.2.2.2.2 = false → ∀ k, z.2.2.2.1 ≠ certcheck_mach.Ev.Bad k) :
    ∀ b ∈ z.2.1.ctx_slots.val, b ∈ z.2.1.terms.val := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := z
  cases run with
  | false =>
    unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at h
    simp [Bool.false_eq_true] at h
  | true =>
    rcases hst : s.steps.val[cur.step.val]? with _ | stp
    · unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at h
      simp only [↓reduceIte, lift, bind_ok] at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      obtain ⟨stp', hidx, -⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, -⟩ := vidx_ok _ _ _ hidx
      have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      rw [List.getElem?_eq_none_iff] at hst; omega
    · by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
      · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
        exact applyGc_ctx_sub R
          (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hst nobad hk) hsub
      unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at h
      simp only [↓reduceIte, lift, bind_ok] at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hidx
      have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hst
      have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
        rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
      rw [est] at h
      have viaWrites : ∀ {ar0 ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st0 st1 : certcheck_mach.MState}
          {ws : Slice opt_verify.seg.Write},
          BeamcProofs.CertCheck.SubstState.Below (ar0, st0) → ar1.overflow = false →
          certcheck_mach.apply_writes ar0 st0 ws = ok (true, ar1, st1) →
          (∀ x ∈ st0.ctx_slots.val, x ∈ st0.terms.val) →
          ∀ x ∈ st1.ctx_slots.val, x ∈ st1.terms.val := by
        intro ar0 ar1 st0 st1 ws ba0 no1 hw h0
        have rs := BeamcProofs.CertCheck.YoungBelowHeap0.applyWrites_regionSame R ba0 no1 hw
        have ec : st1.ctx_slots = st0.ctx_slots := rs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have et : st1.terms = st0.terms := rs.2.2.1
        rw [ec, et]; exact h0
      split at h
      case h_1 =>
        split at h
        · split at h
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
          obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
          change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
          split at h
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
          have h1 := sstep_ctx_sub (BeamcProofs.CertCheck.SubstState.substS R hs).1 hsub
          by_cases h81 : i8 = 1#u32
          · simp only [h81, ↓reduceIte] at h
            have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            rw [← e.2.1]; exact h1
          · simp only [h81, ↓reduceIte] at h
            obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
            change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
            split at h
            · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, -, -, -⟩ := e
              obtain rfl : b = true := by assumption
              have no1 : ar1.overflow = false := by
                cases ho : ar1.overflow
                · rfl
                · rw [(BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).2 ho] at no; cases no
              have ba1 := (BeamcProofs.CertCheck.SubstBound.inArena_sstep
                (BeamcProofs.CertCheck.SubstState.substS R hs).1 no1 ia).1
              exact viaWrites ba1 no hw h1
            · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
              exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
          change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
          split at h
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, -, -, -⟩ := e
            obtain rfl : b = true := by assumption
            exact viaWrites ia.1 no hw hsub
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      case h_2 =>
        obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          exact viaWrites ia.1 no hw hsub
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      case h_3 op imm args =>
        rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
        simp only [decide_eq_true_eq] at h
        split at h
        · obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          swap
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
          obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
          change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
          split at h
          · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨st2, hne, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨st4, hne4, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, -, -, -⟩ := e
            obtain rfl : b = true := by assumption
            obtain ⟨_, _, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne4
            obtain ⟨T', -, hst2⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hne
            have hsubT := name_known_terms_sub hne
            have no0 : ar0.overflow = false := by
              cases ho : ar0.overflow
              · rfl
              · rw [(BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).2 ho] at no; cases no
            have hs0 := BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hr
            have h0 := sstep_ctx_sub hs0 hsub
            have ba0 := (BeamcProofs.CertCheck.SubstBound.inArena_sstep hs0 no0 ia).1
            have h1 := viaWrites ba0 no hw h0
            have hctx2 : st2.ctx_slots = st1.ctx_slots := by rw [hst2]
            intro x hx
            exact hsubT x (h1 x (by rwa [hctx2] at hx))
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        rw [← e.2.1]; exact sstep_ctx_sub (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hr) hsub
      case h_4 k ro ke rm hk =>
        exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
      case h_5 =>
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        have fin : ar' = ar2 ∧ st' = st2 := by
          by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
          · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
            exact ⟨e.1.symm, e.2.1.symm⟩
        obtain ⟨rfl, rfl⟩ := fin
        obtain ⟨e21, t, z, tm, crb, rfl, g⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
        subst e21
        have h1 := sstep_ctx_sub (BeamcProofs.CertCheck.SubstState.substS R hs).1 hsub
        intro b hbm
        rcases g with rfl | ⟨x, hx, -⟩
        · exact h1 b hbm
        · rw [hx]; exact List.mem_append_left _ (h1 b hbm)
      case h_6 =>
        obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          exact viaWrites ia.1 no hw hsub
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
      case h_7 =>
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
        change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd e.2.2.2.1 (by rintro rfl; exact nobad e.2.2.2.2.symm _ rfl)
        have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        rw [← e.2.1]; exact sstep_ctx_sub (BeamcProofs.CertCheck.CovIter.sstep_resolveEnd R hr) hsub

/-- An accepted `tgt_event` preserves `ctx_slots ⊆ terms` when the register table is sorted. -/
theorem tgtEvent_ctx_sub (R : Reads) {s : opt_verify.seg.Segment}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (srt : BeamcProofs.CertCheck.RegFile.Sorted st.regs.val)
    (hsub : ∀ b ∈ st.ctx_slots.val, b ∈ st.terms.val) :
    ∀ b ∈ st2.ctx_slots.val, b ∈ st2.terms.val := by
  cases ev with
  | Barrier step op imm args =>
    obtain ⟨vals, ar1, res, terms, st1, -, -, -, hf, cs, rfl, hcm⟩ :=
      BeamcProofs.CertCheck.TgtBarrier.tgtEvent_barrier_ctx_mem h
    have hsub1 := finishBarrier_ctx_sub R hf
      (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R hg srt) hsub
    obtain ⟨stp, ws, c, arA, stA, st2', vt, st3, run⟩ :=
      BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
        (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R hg srt)
    obtain ⟨-, -, hst2, hvt, wi, ⟨_, _, est'⟩, -⟩ := run
    obtain ⟨Tnk, -, -, hst2'⟩ := hst2
    have hne := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2'
    have et : st1.terms.val = Tnk.val ++ terms.val := by
      rw [est', wi.2.1]; dsimp only
      rcases hne with ⟨_, _, -, -, he⟩; rw [hvt, he]; simp [BeamcProofs.Ssa.deref_val]
    intro b hb
    rcases hcm b hb with hb1 | hbt
    · exact hsub1 b hb1
    · show b ∈ st1.terms.val
      rw [et]; exact List.mem_append_right _ hbt
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]; exact hsub
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h <;>
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2.2.1]; exact hsub
  | Gc _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    try simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]; exact hsub
  | End _ _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]; exact hsub
  | Bad _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]; exact hsub

/-- `ctx_slots ⊆ terms` along an accepted `WalkRun`, using `InArenaWalk.kept_run` for `InArena` /
`Sorted` and `CutEndLabel.body_bad` to rule out `Ev.Bad` stops. -/
theorem walkRun_ctx_sub' {World : Type} (R : Reads)
    (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows)
    {s : opt_verify.seg.Segment} {choices : Slice U32}
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : BeamcProofs.CertCheck.CutWalk.SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    {hr : U32} {arH : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hw : WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (fa : BeamcProofs.CertCheck.Walk.Facts y.1)
    (hom : BeamcProofs.CertCheck.HomesSp.HomesInv arH (x0.1, x0.2.1))
    (rv : BeamcProofs.CertCheck.ResVal.ResVal ps0 x0.1)
    (hk0 : BeamcProofs.CertCheck.InArenaWalk.Kept hr x0.1 x0.2.1)
    (hMv0 : BeamcProofs.CertCheck.MovedRec.UpTo x0.2.1)
    (hpw0 : ∀ q ∈ ps0.src_proj_words.val, q.2.val < x0.1.nodes.val.length)
    (h0 : ∀ b ∈ x0.2.1.ctx_slots.val, b ∈ x0.2.1.terms.val) :
    ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val := by
  induction hw with
  | refl => exact h0
  | @iter m z w pz q hw' hi ih =>
    have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    rcases z with ⟨ar, st, cur, ev, run⟩
    rcases w with ⟨ar', st', cur', ev', run'⟩
    have hrt : run = true := hrun
    subst hrt
    unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
    rcases hs : s.steps.val[cur.step.val]? with _ | stp
    · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
      exact ih (.inl rfl) fa
    · have hv : run' = false → ∀ k, ev' = certcheck_mach.Ev.Bad k → k = opt_verify.VALID := by
        intro hf k hk
        rcases hy with hy | hy
        · simp only at hy; rw [hy] at hf; cases hf
        · exact hy k hk
      have g : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar', st') :=
        BeamcProofs.CertCheck.Walk.iter_grows_v R s choices stp hi hs hv
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
      have nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k := by
        intro hf k hk
        subst hk
        exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi hf (hv hf k rfl)
      have fa_pre := BeamcProofs.CertCheck.Walk.facts_back' g fa
      have hkept := (BeamcProofs.CertCheck.InArenaWalk.kept_run R gcG hw' (.inl rfl) fa_pre hom rv hk0 hMv0 hpw0).1
      exact iter_ctx_sub R s choices hi hkept.1 fa.2.2.1 (ih (.inl rfl) fa_pre) nobad
  | @event m ar st cur ev pz q ar2 st2 st3 ps1 cur2 q2 hw' ht hsmf ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1
    have g := BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows gcG) ht
    have fa_pre := BeamcProofs.CertCheck.Walk.facts_back' g fa
    have hkept := (BeamcProofs.CertCheck.InArenaWalk.kept_run R gcG hw' (.inr hb) fa_pre hom rv hk0 hMv0 hpw0).1
    have hfm : st3 = { st2 with tags := st3.tags, sizes := st3.sizes } := hsmf.frame
    have hres := tgtEvent_ctx_sub R ht hkept.1.1.1 (ih (.inr hb) fa_pre)
    rw [hfm]; simpa using hres

/-- At every running state of an accepted path's target walk, `ctx_slots ⊆ terms`. -/
theorem ctxSub_tgtAt {World : Type} (R : Reads)
    (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (fa : BeamcProofs.CertCheck.Walk.Facts y.1) :
    ∀ b ∈ y.2.1.ctx_slots.val, b ∈ y.2.1.terms.val := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0,
    hsr, -, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  obtain ⟨homes, ar1, hch, hh⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr
  have g13 := BeamcProofs.CertCheck.StartGrows.startGrows X ci.val ar0 w0 w1 ar3 st env rd lits hsr homes ar1 hch
  have g34 := BeamcProofs.CertCheck.CutWalk.paired_results_grow hpr
  obtain ⟨p4s, o4s, ⟨_, _, _, hst2s⟩, ⟨ws0, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  have g4s : BeamcProofs.CertCheck.AddSound.Grows ar4 ar4s := ⟨p4s, o4s⟩
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have h4 : BeamcProofs.CertCheck.HomesSp.HomesInv ar1 (ar4s, st2s) := by
    have hch_eq : stM.csr_homes = st.csr_homes := by
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
    exact ⟨by rw [hst2s, hch_eq]; exact (BeamcProofs.CertCheck.HomesSp.homesInv_start hch hh).1,
      BeamcProofs.CertCheck.AddReach.grows_trans' g13 (BeamcProofs.CertCheck.AddReach.grows_trans' g34 g4s)⟩
  have g := BeamcProofs.CertCheck.CutWalk.walkRun_grow R gcG (BeamcProofs.CertCheck.CutWalk.barGrows gcG) hw hy
  have nov4s : ar4s.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g fa.2.2.1
  have nov : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g4s nov4s
  have h1 := BeamcProofs.CertCheck.InArenaWalk.startRun_kept hsr g34 nov
  have htts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp nov4s
    (by rw [hmf]; exact h1.1.2.2.2.1) (by intro q hq; simp [BeamcProofs.CertCheck.CutWalk.startP] at hq)
  have hkM : BeamcProofs.CertCheck.InArenaWalk.Kept X.abi.heap_reg ar4s st2s := by
    rw [hst2s]
    refine ⟨⟨⟨by rw [hmf]; exact h1.1.1.1,
        fun r x hx => by rw [hmf] at hx; exact lt_of_lt_of_le (h1.1.1.2.1 r x hx) p4s.length_le,
        by rw [hmf]; exact h1.1.1.2.2.imp id fun h' => lt_of_lt_of_le h' p4s.length_le⟩,
      fun e he => by rw [hmf] at he; exact ⟨lt_of_lt_of_le (h1.1.2.1 e he).1 p4s.length_le, lt_of_lt_of_le (h1.1.2.1 e he).2 p4s.length_le⟩,
      fun hr => by rw [hmf] at hr ⊢; exact lt_of_lt_of_le (h1.1.2.2.1 hr) p4s.length_le,
      fun t ht => htts.1 t (by rwa [hst2s]),
      fun b hb => by rw [hmf] at hb; exact lt_of_lt_of_le (h1.1.2.2.2.2 b hb) p4s.length_le⟩,
      ⟨by rw [hmf]; exact h1.2.1.1, by rw [hmf]; exact h1.2.1.2.1, fun h0 hr hreg => by
        rw [hmf] at h0 hr hreg ⊢
        exact ⟨(h1.2.1.2.2 h0 hr hreg).1, fun x hx =>
          ((h1.2.1.2.2 h0 hr hreg).2 x hx).imp id fun ⟨kk, hb, h1', h2', h3'⟩ =>
            ⟨kk, BeamcProofs.CertCheck.YoungBelowHeap0.base_off_prefix p4s hb, h1', h2', h3'⟩⟩⟩,
      by rw [hmf]; exact h1.2.2⟩
  have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr g34 nov
  have h0 : ∀ b ∈ st2s.ctx_slots.val, b ∈ st2s.terms.val := by
    have ecs : st2s.ctx_slots = st.ctx_slots := by
      rw [hst2s]; unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
    intro b hb
    rw [ecs, sh.ctx_slots] at hb
    cases hb
  have hMv0 : BeamcProofs.CertCheck.MovedRec.UpTo st2s := by
    obtain ⟨-, hm0, hp0⟩ := BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr
    exact ⟨by rw [hst2s, hmf, hm0]; simp, by rw [hst2s, hmf, hp0]; simp⟩
  have rv0 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4s := by
    intro e he v hv
    rw [hps0] at he
    rcases BeamcProofs.CertCheck.PendFreeStart.resVal_start
      (ps := BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br tr al) rfl hpr nov e he v hv with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk⟩
    · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩
  exact walkRun_ctx_sub' (World := World) R gcG hw hy fa h4 rv0 hkM hMv0 htts.2.2.1 h0

/-- Every `b ∈ y.2.1.ctx_slots.val` is not pending at a running state of an accepted path's target walk. -/
theorem not_pend_ctx_tgtAt {World : Type} (R : Reads)
    (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true)
    (fa : BeamcProofs.CertCheck.Walk.Facts y.1)
    (pf : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1))
    (pendVal : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x →
      (∃ v, y.1.nodes.val[x]? = some (.Val v)) ∨ ∃ j, y.1.nodes.val[x]? = some (.Fresh j)) :
    ∀ b ∈ y.2.1.ctx_slots.val, (∃ k, y.1.nodes.val[b.val]? = some (.Val k)) →
      ¬ BeamcProofs.CertCheck.PendPin.Pend psT b.val :=
  not_pend_ctx_of_sub fa pf (ctxSub_tgtAt R gcG ht (.inl hr) fa) pendVal

end BeamcProofs.CertCheck.CtxSlotsSub
