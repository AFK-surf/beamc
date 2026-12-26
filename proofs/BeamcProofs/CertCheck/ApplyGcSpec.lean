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

/-- The state after the collection (before the heap register read). -/
def gcState (st1 : MState) (v : alloc.vec.Vec (U32 × U32))
    (carry : alloc.vec.Vec (U32 × U8 × U32)) (ep : U32) (er : alloc.vec.Vec (U32 × U32))
    (T : alloc.vec.Vec U32) (G : alloc.vec.Vec (U32 × U64)) (Z : alloc.vec.Vec (U32 × I64)) :
    MState :=
  { regs := v, flags := ssa_sym.sym.NONE, mem := carry, epoch := ep, epoch_regs := er,
    stack_lo := st1.stack_lo, stack_hi := st1.stack_hi, terms := T, unboxed := st1.unboxed,
    tags := G, sizes := Z, heap_reg := st1.heap_reg, heap0 := ssa_sym.sym.NONE, room := 0#i64,
    csr_homes := st1.csr_homes, mem_facts := alloc.vec.Vec.len carry }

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
  ∃ sv carry v ep er T G Z,
    (certcheck_mach.with_csrs kept = ok sv ∧
      -- the base keeps the walk's cover for any predicate (`PendFree` at the base), and `Below`
      ∀ L : Nat → Prop, (ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st)) →
        BeamcProofs.CertCheck.LiveWalk.Cov L ar st →
        (ar1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar1, st1)) ∧
          BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st1) ∧ saved = alloc.vec.Vec.deref sv ∧
    st2 = gcState st1 v carry ep er T G Z ∧
    -- the register loop (it pins the registers)
    certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
      st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.tags st1.sizes st1.heap_reg st1.heap0
      st1.room st1.csr_homes st1.mem_facts roots saved en st1.epoch 0#usize = ok (ar2, v) ∧
    -- what they are
    Chain R lits (ar, st) (ar1, st1) ∧ st1.epoch = st.epoch ∧ st1.unboxed = st.unboxed ∧
    (∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e) ∧
    FreshGrow ar1 ar2 ∧
    v.val.length = st1.regs.val.length ∧
    (∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j]) ∧
    (∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1) ∧
    (∀ e ∈ T.val, e ∈ st1.terms.val ∧ RootHeld ar2 roots v.val carry.val e) ∧
    (∀ e ∈ Z.val, e ∈ st1.sizes.val ∧ RootHeld ar2 roots v.val carry.val e.1) ∧
    er.val = v.val ∧ ep.val = st1.epoch.val + 1 ∧
    ((arF = ar2 ∧ stF = st2) ∨
      ((st1.heap_reg != ssa_sym.sym.NONE) = true ∧ room > 0#u32 ∧
        ∃ i6 st4, certcheck_mach.reg_get ar2 st2 st1.heap_reg = ok (i6, arF, st4) ∧
          RegHolds st4 st1.heap_reg.val i6.val ∧
          stF = { st4 with heap0 := i6, room := UScalar.hcast .I64 room }))

set_option maxHeartbeats 3000000 in
/-- **An accepted `apply_gc`** (`GcOut` at its states). -/
theorem apply_gc_spec (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    ∃ saved ar1 st1 ar2 st2, GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF := by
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
  obtain ⟨rs, hrs, hg⟩ := (bind_eq_ok _ _ _).mp hg
  obtain ⟨⟨ar1, st1, ok1, carry⟩, h0, hg⟩ := (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
  try simp only [bind_ok] at hg
  obtain ⟨⟨ar2, v, i, v1, i1, v2, i2, i3, v3, v4, v5, v6, i4, i5, i6, v7, i7, carry1⟩, h1, hg⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hg
  obtain ⟨⟨ar3', v8⟩, h2, hg⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp hg
  try simp only [bind_ok] at hg
  obtain ⟨stF', hf, hg⟩ := (bind_eq_ok (α := MState) _ _ _).mp hg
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
  obtain ⟨ch0, hcar0⟩ := loop0_spec (lits := lits) R (memLocs_spec hrs) h0
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcar1⟩ :=
    loop1_spec R h1
  have hep1 : st1.epoch = st.epoch := ch0.1.2.2.2.2.1
  have hub1 : st1.unboxed = st.unboxed := Step.unboxed ch0.1
  rw [← hep1] at h2
  have h2' := h2
  obtain ⟨fg, hlen, hreg⟩ := loop2_spec h2
  -- the base: after loops 0 and 1
  have s01 : Step (ar1, st1) (ar2, st1) := BeamcProofs.CertCheck.Rebuild.step_of_grows g1
  have ch : Chain R lits (ar, st) (ar2, st1) := chain_trans ch0 (chain_grows R g1)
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
  -- the new epoch
  unfold certcheck_mach.new_epoch at hn
  obtain ⟨ep, hep, hn⟩ := (bind_eq_ok _ _ _).mp hn
  obtain ⟨er, her, hn⟩ := (bind_eq_ok _ _ _).mp hn
  okc hn
  have herv := clone_val her
  have hepv : ep.val = st1.epoch.val + 1 := by
    have := UScalar.add_equiv st1.epoch 1#u32
    rw [hep] at this; simp at this; omega
  refine ⟨_, ar2, st1, ar3, gcState st1 v8 c ep er T G Z, sv, c, v8, ep, er, T, G, Z,
    ⟨hsv, fun L ba cv => by
      obtain ⟨ba1, cv1⟩ := loop0_cov R h0 ba cv
      exact ⟨BeamcProofs.CertCheck.LiveWalk.below_next ba1
        (BeamcProofs.CertCheck.SubstState.sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g1) rfl),
        BeamcProofs.CertCheck.LiveWalk.Cov.mono g1 cv1⟩⟩, rfl,
    rfl, h2', ch, hep1, hub1, hcar, fg, hlen, hreg, fun e he => ?_, fun e he => ?_,
    fun e he => ?_, herv, hepv, ?_⟩
  · simpa [BeamcProofs.Ssa.deref_val] using fG e he
  · simpa [BeamcProofs.Ssa.deref_val] using fT e he
  · simpa [BeamcProofs.Ssa.deref_val] using fZ e he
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

/-! ## `gc_boundary` alone (shared by `apply_gc` and the collecting barrier, `barrier_gc_step`) -/

/-- **What `gc_boundary ar st roots saved en` did**, at its states: the base `(ar1, st1)` after
loops 0 and 1 (a `Chain` from the start), the result `(ar2, st2)`: the registers of the register
loop (every one `RegOK`), the facts filtered to held nodes, every other field the base's; when the
boundary accepted (`okb`), every carried word is a root slot or a CSR home. -/
def BoundaryOut (R : Reads) (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots saved : Slice Loc) (en : Bool) (carry : alloc.vec.Vec (U32 × U8 × U32)) (okb : Bool)
    (ar1 : Arena) (st1 : MState) (ar2 : Arena) (st2 : MState) : Prop :=
  ∃ v T G Z,
    st2 = { st1 with regs := v, terms := T, tags := G, sizes := Z } ∧
    certcheck_mach.gc_boundary_loop2 ar1 st1.regs st1.flags st1.mem st1.epoch st1.epoch_regs
      st1.stack_lo st1.stack_hi st1.terms st1.unboxed st1.tags st1.sizes st1.heap_reg st1.heap0
      st1.room st1.csr_homes st1.mem_facts roots saved en st1.epoch 0#usize = ok (ar2, v) ∧
    Chain R lits (ar, st) (ar1, st1) ∧ st1.epoch = st.epoch ∧ st1.unboxed = st.unboxed ∧
    (okb = true → ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e) ∧
    FreshGrow ar1 ar2 ∧
    v.val.length = st1.regs.val.length ∧
    (∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j]) ∧
    (∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1) ∧
    (∀ e ∈ T.val, e ∈ st1.terms.val ∧ RootHeld ar2 roots v.val carry.val e) ∧
    (∀ e ∈ Z.val, e ∈ st1.sizes.val ∧ RootHeld ar2 roots v.val carry.val e.1) ∧
    -- the base keeps the walk's cover for any predicate (`PendFree` at the base: BAR-RES-NEW,
    -- `BarPendOK`), and `Below`
    (∀ L : Nat → Prop, (ar.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar, st)) →
      BeamcProofs.CertCheck.LiveWalk.Cov L ar st →
      (ar1.overflow = false → BeamcProofs.CertCheck.SubstState.Below (ar1, st1)) ∧
        BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st1)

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
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, st1, ok1, carry⟩, h0, h⟩ :=
    (bind_eq_ok (α := Arena × MState × Bool × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, v5, v6, i4, i5, i6, v7, i7, carry1⟩, h1, h⟩ :=
    (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, h2, h⟩ := (bind_eq_ok (α := Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stF, hf, h⟩ := (bind_eq_ok (α := MState) _ _ _).mp h
  obtain ⟨ch0, hcar0⟩ := loop0_spec (lits := lits) R (memLocs_spec hrs) h0
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcar1⟩ :=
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
  have ho : o = (if ok1 then some carry1 else none) ∧ ar2 = ar3 ∧
      st2 = { st1 with regs := v8, terms := T, tags := G, sizes := Z } := by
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
  refine ⟨carry1, ok1, ar2', st1, ho1, v8, T, G, Z, rfl, h2', ch, hep1, hub1, hcar, fg, hlen, hreg,
    fun e he => ?_, fun e he => ?_, fun e he => ?_, fun L ba cv => ?_⟩
  · simpa [BeamcProofs.Ssa.deref_val] using fG e he
  · simpa [BeamcProofs.Ssa.deref_val] using fT e he
  · simpa [BeamcProofs.Ssa.deref_val] using fZ e he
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
    ⟨-, rfl, rfl⟩ | ⟨-, -, ar1, st1, -, v, T, G, Z, -, -, ch, -, -, -, fg, -⟩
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
