import BeamcProofs.CertCheck.ApplyGcMem

/-!
# `apply_gc` accepted: what the new state is

`apply_gc_spec`: an accepted collection is loop 0 (a `Chain` with the old reads, every carried word
`CarryOK`), the register loop (every register `RegOK`: kept with `Keep`, or a new `Fresh`), the
fact filter (tags / terms of held nodes only), `new_epoch` (the epoch registers are the new
registers), the carried words as the new memory, and (heap register, `room > 0`) a read of the
heap register.
-/

namespace BeamcProofs.CertCheck.ApplyGcSpec

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Held filter_tags filter_terms filter_sizes loop1_spec)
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
    stack_lo := st1.stack_lo, stack_hi := st1.stack_hi, terms := T, tags := G, sizes := Z,
    heap_reg := st1.heap_reg, heap0 := ssa_sym.sym.NONE, room := 0#i64 }

variable {lits : certcheck_word.Lits}

/-- The registers' state the filter reads. -/
def regState (st1 : MState) (v : alloc.vec.Vec (U32 × U32)) : MState :=
  { st1 with regs := v, flags := ssa_sym.sym.NONE }

/-- After the fact filter. -/
def filtState (st1 : MState) (v : alloc.vec.Vec (U32 × U32)) (T : alloc.vec.Vec U32)
    (G : alloc.vec.Vec (U32 × U64)) (Z : alloc.vec.Vec (U32 × I64)) : MState :=
  { st1 with regs := v, flags := ssa_sym.sym.NONE, terms := T, tags := G, sizes := Z }

/-- After `new_epoch`. -/
def epochState (st1 : MState) (v : alloc.vec.Vec (U32 × U32)) (T : alloc.vec.Vec U32)
    (G : alloc.vec.Vec (U32 × U64)) (Z : alloc.vec.Vec (U32 × I64)) (ep : U32)
    (er : alloc.vec.Vec (U32 × U32)) : MState :=
  { st1 with
    regs := v, flags := ssa_sym.sym.NONE, terms := T, tags := G, sizes := Z,
    mem := alloc.vec.Vec.new (U32 × U8 × U32), epoch := ep, epoch_regs := er,
    heap0 := ssa_sym.sym.NONE, room := 0#i64 }

/-- **What an accepted `apply_gc ar st roots kept room` is**, at its states: the base `(ar1, st1)`
after loop 0 (a `Chain` from the start), the collected `(ar2, st2)`, and the result `(arF, stF)`
(the collected state, or with `room > 0` and a heap register, its heap register read). -/
def GcOut (R : Reads) (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots kept : Slice opt_verify.seg.Loc) (room : U32) (ar1 : Arena) (st1 : MState)
    (ar2 : Arena) (st2 : MState) (arF : Arena) (stF : MState) : Prop :=
  ∃ carry v ep er T G Z,
    st2 = gcState st1 v carry ep er T G Z ∧
    -- the computation (these pin every state: `apply_gc`'s loops, filter and `new_epoch`)
    certcheck_mach.apply_gc_loop0 ar st roots kept true (alloc.vec.Vec.new (U32 × U8 × U32))
      0#usize = ok (ar1, st1, true, carry) ∧
    (∃ t, certcheck_mach.apply_gc_loop1 ar1 st1 roots kept true 0#usize = ok (ar2, v, t)) ∧
    certcheck_mach.gc_filter_facts ar2 (regState st1 v) (alloc.vec.Vec.deref carry) =
      ok (filtState st1 v T G Z) ∧
    certcheck_mach.new_epoch (filtState st1 v T G Z) = ok (epochState st1 v T G Z ep er) ∧
    -- what they are
    Chain R lits (ar, st) (ar1, st1) ∧ (∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e) ∧
    (ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f)) ∧
    v.val.length = st1.regs.val.length ∧
    (∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val roots kept true st1.regs.val[j] v.val[j]) ∧
    (∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 st1.epoch.val v.val carry.val e.1) ∧
    (∀ e ∈ T.val, e ∈ st1.terms.val ∧ Held ar2 st1.epoch.val v.val carry.val e) ∧
    (∀ e ∈ Z.val, e ∈ st1.sizes.val ∧ Held ar2 st1.epoch.val v.val carry.val e.1) ∧
    er.val = v.val ∧ ep.val = st1.epoch.val + 1 ∧
    ((arF = ar2 ∧ stF = st2) ∨
      ((st1.heap_reg != ssa_sym.sym.NONE) = true ∧ room > 0#u32 ∧
        ∃ i6 st4, certcheck_mach.reg_get ar2 st2 st1.heap_reg = ok (i6, arF, st4) ∧
          RegHolds st4 st1.heap_reg.val i6.val ∧
          stF = { st4 with heap0 := i6, room := UScalar.hcast .I64 room }))

set_option maxHeartbeats 3000000 in
/-- **An accepted `apply_gc`** (`GcOut` at its states). -/
theorem apply_gc_spec (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32}
    (h : certcheck_mach.apply_gc ar st roots kept room = ok (true, arF, stF)) :
    ∃ ar1 st1 ar2 st2, GcOut R lits ar st roots kept room ar1 st1 ar2 st2 arF stF := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨⟨ar1, st1, ok1, carry⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, v, v1, i, v2, i1, i2, v3, v4, v5, i3, i4, i5, ok2⟩, h1, h⟩ :=
    (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st3, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hf0 := hf
  have hn0 := hn
  obtain ⟨ch, hcar⟩ := loop0_spec (lits := lits) R h0
  obtain ⟨hoo, g12, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hlen, hreg⟩ := loop1_spec h1
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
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
  -- the result: `ok2` is the returned flag
  have hok : ok2 = true := by
    split at h
    · split at h
      · obtain ⟨⟨_, _, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact e.1
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact e.1
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact e.1
  subst hok
  have hok1 : ok1 = true := hoo rfl
  rw [hok1] at h0 h1
  refine ⟨ar1, st1, ar2, gcState st1 v carry ep er T G Z, carry, v, ep, er, T, G, Z, rfl, h0,
    ⟨_, h1⟩, hf0, hn0, ch,
    hcar hok1, g12, hlen, hreg, fun e he => ?_, fun e he => ?_, fun e he => ?_, herv, hepv, ?_⟩
  · simpa [BeamcProofs.Ssa.deref_val] using fG e he
  · simpa [BeamcProofs.Ssa.deref_val] using fT e he
  · simpa [BeamcProofs.Ssa.deref_val] using fZ e he
  split at h
  · rename_i hne
    split at h
    · rename_i hroom
      obtain ⟨⟨i6, ar3, st4⟩, hrg, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      have e7 : i7 = UScalar.hcast .I64 room := (Result.ok_injective hi7).symm
      subst e7
      exact .inr ⟨hne, hroom, i6, st4, hrg, (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).2, rfl⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact .inl ⟨rfl, rfl⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact .inl ⟨rfl, rfl⟩

end BeamcProofs.CertCheck.ApplyGcSpec
