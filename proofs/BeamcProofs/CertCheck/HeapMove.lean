import BeamcProofs.CertCheck.HeapRegFrom

/-!
# A walk step moves the heap register inside the allocation zone, by whole words (HEAP-RUN; LV)

The checker's `HeapRegFrom` / `HeapCheck` say where the heap register's *node* lies; here is what the machine's
*word* does at an accepted write step: it stays, or lies between the bounds of the allocation zone, equal mod 8 to the
word before (`applyWrites_heapWord`; `iter_heapWord` for one iteration of a write kind). The machine's side reads it
with the zone's bounds, the young generation's start and the heap limit (`RouteB.Checker.HeapRun.HeapMoves`).

A step that writes no heap register keeps its word by the step's effect. One that writes it was accepted by
`heap_bump_ok`: there is an allocation base `heap0` and room, the register's node is `heap0 + k` (`0 ≤ k ≤ room`,
`k % 8 = 0`) before and after, and `heap0`'s word is the same at both (pinned across the step).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.HeapMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Region (RegionFacts RegionSame)
open BeamcProofs.CertCheck.YoungBelowHeap0

variable {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}

/-- **An offset of the room lies in the zone's bounds**: `ρ heap0 + k`, `0 ≤ k ≤ room`. -/
theorem room_bounds {E : WEnv} {ρ : Nat → BitVec 64} {st : MState} (rf : RegionFacts Zn E ρ st)
    (h0 : st.room > 0#i64) {lo L : Nat} (hL : L < 2 ^ 64)
    (zone : ∀ a w, Zn.alloc a w → lo ≤ a ∧ a + w ≤ L) {k : Std.I64}
    (k0 : 0 ≤ k.val) (k1 : k.val ≤ st.room.val) :
    lo ≤ (ρ st.heap0.val + k.bv).toNat ∧ (ρ st.heap0.val + k.bv).toNat ≤ L := by
  have below : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64 := fun a w hz => lt_of_le_of_lt (zone a w hz).2 hL
  have hr : (0 : Int) < st.room.val := h0
  have bv : ∀ {j : Std.I64}, 0 ≤ j.val → j.bv = BitVec.ofNat 64 j.val.toNat := by
    intro j j0
    apply BitVec.eq_of_toNat_eq
    rw [BeamcProofs.CertCheck.HeapBump.i64_bv_toNat j0, BitVec.toNat_ofNat]
    have : j.val.toNat < 2 ^ 64 := by
      have := j.hmax; simp [IScalar.max] at this; omega
    omega
  have word : ∀ {j : Std.I64}, 0 ≤ j.val → j.val ≤ st.room.val →
      (ρ st.heap0.val + j.bv).toNat = (ρ st.heap0.val).toNat + j.val.toNat := by
    intro j j0 j1
    rw [bv j0]
    exact region_noWrap rf below j.val.toNat (by omega)
  -- the word at offset `j < room` lies in the zone
  have at' : ∀ j : Int, 0 ≤ j → j < st.room.val →
      lo ≤ (ρ st.heap0.val).toNat + j.toNat ∧ (ρ st.heap0.val).toNat + j.toNat + 1 ≤ L := by
    intro j j0 j1
    obtain ⟨k', hk', hw⟩ := BeamcProofs.CertCheck.HeapBump.heapWord_one (st := st) j0 j1
    obtain ⟨-, hz⟩ := rf.alloc st.heap0 k' 1#u8 (by decide) hw
    have h := zone _ _ hz
    rw [word (by omega) (by omega), hk', show ((1#u8 : Std.U8).val) = 1 from rfl] at h
    exact h
  have first := at' 0 le_rfl hr
  rw [word k0 k1]
  refine ⟨by omega, ?_⟩
  by_cases hk : k.val = 0
  · omega
  · have := at' (k.val - 1) (by omega) (by omega)
    omega

/-- **An accepted write step's heap register word** (module doc). `zone`: the bounds of the allocation zone. -/
theorem applyWrites_heapWord {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) {ar ar' : Arena}
    {st st' : MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → P E → StepEffect (wArena ar) E R R' ws.val)
    (swf : SegWF (wArena ar) ws) (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st)
    (hH : HeapRegFrom ar st) (hreg : st.heap_reg ≠ ssa_sym.sym.NONE)
    {lo L : Nat} (hL : L < 2 ^ 64) (zone : ∀ a w, Zn.alloc a w → lo ≤ a ∧ a + w ≤ L) :
    R'.reg st.heap_reg.val = R.reg st.heap_reg.val ∨
      (lo ≤ (R'.reg st.heap_reg.val).toNat ∧
        (R.reg st.heap_reg.val).toNat ≤ (R'.reg st.heap_reg.val).toNat ∧
        (R'.reg st.heap_reg.val).toNat ≤ L ∧
        (R'.reg st.heap_reg.val).toNat % 8 = (R.reg st.heap_reg.val).toNat % 8) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  by_cases w : ∃ k, ∃ hk : k < ws.val.length, ws.val[k].loc = .Reg st.heap_reg
  swap
  · left
    refine (eff E ρ φ hc hp).regK st.heap_reg fun x hx hl => w ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, hl⟩
  right
  obtain ⟨k, hk, hl⟩ := w
  have no : ar'.overflow = false := fa.2.2.1
  -- the write passed `heap_bump_ok`: an allocation base and room
  have h' := h
  unfold certcheck_mach.apply_writes at h'
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, hl0, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
  obtain ⟨st2, hl1, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
  have e := Result.ok_injective h'
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨hlen, hchk⟩ := loop0_heapCheck R hl0 rfl
  dsimp only at hlen hchk
  obtain ⟨n0, r0, -⟩ := hchk k (by omega) hk _ hl hreg rfl
  have rs := applyWrites_regionSame R ba no h
  have e0 : st'.heap0 = st.heap0 := rs.2.2.2.2.2.1
  have er : st'.room = st.room := rs.2.2.2.2.2.2.1
  have eh : st'.heap_reg = st.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
  have hH' := applyWrites_heapRegFrom R ba no fa.1 h hH
  -- the register's node before the step
  obtain ⟨⟨x, hx⟩, -⟩ := hH.2.2 n0 r0 hreg
  obtain ⟨ex, mx, hx1, hx2⟩ := hx
  have hx : RegHolds st st.heap_reg.val ex.2.val := ⟨ex, mx, hx1, rfl⟩
  have hlt_cur : ex.2.val < ar.nodes.val.length := ba.2.1 _ _ hx
  -- the step's coherent valuation, `heap0` and pre-step `heap_reg` pinned
  have hlt : st.heap0.val < ar.nodes.val.length := rb.1 r0
  have pn' : Pinned (fun x =>
      if x = st.heap0.val then some (ρ st.heap0.val)
      else if x = ex.2.val then some (ρ ex.2.val)
      else none) ar.nodes.val.length ρ := by
    intro x v hx'
    dsimp only at hx'
    split at hx'
    · rename_i ex0; subst ex0; exact ⟨hlt, Option.some.inj hx'⟩
    · split at hx'
      · rename_i exc; subst exc; exact ⟨hlt_cur, Option.some.inj hx'⟩
      · cases hx'
  have c' := cohAtP_write' hP R R' h
    ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn', hp⟩ fa nnv sia eff swf cmp
  obtain ⟨ba', -, rb', -, E', ρ', φ', hc', -, -, -, -, -, -, -, -, -, pk, -⟩ := c'
  have e0w : ρ' st.heap0.val = ρ st.heap0.val := (pk st.heap0.val _ (if_pos rfl)).2
  have ecw : ρ' ex.2.val = ρ ex.2.val := by
    by_cases hxc : ex.2.val = st.heap0.val
    · rw [hxc]; exact e0w
    · exact (pk ex.2.val _ (by simp [hxc])).2
  -- the register's node after the step
  obtain ⟨⟨y, hy⟩, hall⟩ := hH'.2.2 (by rw [e0]; exact n0) (by rw [er]; exact r0) (by rw [eh]; exact hreg)
  obtain ⟨ey, my, hy1, hy2⟩ := hy
  have hy : RegHolds st' st'.heap_reg.val ey.2.val := ⟨ey, my, hy1, rfl⟩
  have wx : R.reg st.heap_reg.val = ρ ex.2.val := hc.hm.regs _ _ hx
  have wy : R'.reg st.heap_reg.val = ρ' ey.2.val := by rw [← eh]; exact hc'.hm.regs _ _ hy
  have m8 : (ρ ex.2.val).toNat % 8 = (ρ st.heap0.val).toNat % 8 :=
    heap0_mod8_of_heapRegFrom hc.pv hH n0 r0 hreg hx
  have m8' : (ρ' ey.2.val).toNat % 8 = (ρ' st'.heap0.val).toNat % 8 :=
    heap0_mod8_of_heapRegFrom hc'.pv hH' (by rw [e0]; exact n0) (by rw [er]; exact r0) (by rw [eh]; exact hreg) hy
  rw [e0, e0w] at m8'
  have b : lo ≤ (ρ' ey.2.val).toNat ∧ (ρ' ey.2.val).toNat ≤ L := by
    have r0' : st'.room > 0#i64 := by rw [er]; exact r0
    rcases hall ey.2 hy with e | ⟨j, hj, j0, j1, -⟩
    · rw [e]
      have z : ∀ b : BitVec 64, b + I64.bv 0#i64 = b := fun b => BitVec.add_zero b
      have t := room_bounds hc'.region r0' hL zone (k := 0#i64) le_rfl (le_of_lt r0')
      rw [z] at t
      exact t
    · have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc'.pv
      have hw : ρ' ey.2.val = ρ' st'.heap0.val + j.bv :=
        BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ' u.val) val hj
      rw [hw]
      exact room_bounds hc'.region r0' hL zone j0 j1
  have hmono : (ρ ex.2.val).toNat ≤ (ρ' ey.2.val).toNat := by
    obtain ⟨s01, hpost⟩ := loop0_spec R ba hl0
    dsimp only at s01 hpost
    obtain ⟨hlv, hla, -, -⟩ := hpost rfl
    have b1 : Below (ar', st1) := below_of ba s01 no
    obtain ⟨-, -, srt2, -, hreg2, -⟩ := loop1_spec b1.1 hlv hla hl1
    have rs0 : RegionSame st st1 := s01.1.2.2.2.2.2
    have e0' : st1.heap0 = st.heap0 := rs0.2.2.2.2.2.1
    have eh' : st1.heap_reg = st.heap_reg := rs0.2.2.2.2.2.2.2.2.2.2.2.1
    have hx1' : RegHolds st1 st.heap_reg.val ex.2.val := s01.1.2.1 _ _ hx
    rcases hreg2 st1.heap_reg.val ey.2.val (by rw [eh', ← eh]; exact hy) with
      ⟨k', hk', ⟨-, hkw', rk', hrk', hrv', -⟩, hyv⟩ | ⟨-, hy1⟩
    · have hyk : ey.2 = vals.val[k'] := UScalar.eq_of_val_eq hyv
      have hrk_eq : rk' = st1.heap_reg := UScalar.eq_of_val_eq hrv'
      obtain ⟨-, -, kv, hbv, -, hkv, cur, kc, hcur, hbc, hkc0, hkckv, -⟩ :=
        hchk k' hk' hkw' rk' hrk' hreg (hrk_eq.trans eh')
      have ecur : cur.val = ex.2.val := regHolds_unique b1.1 hcur hx1'
      have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc'.pv
      have hwc : ρ' cur.val = ρ' st'.heap0.val + kc.bv := by
        rw [e0]; exact BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ' u.val) val hbc
      have hwv : ρ' ey.2.val = ρ' st'.heap0.val + kv.bv := by
        rw [hyk, e0]; exact BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ' u.val) val hbv
      have below : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64 := fun a w hz => lt_of_le_of_lt (zone a w hz).2 hL
      have bv : ∀ {j : Std.I64}, 0 ≤ j.val → j.bv = BitVec.ofNat 64 j.val.toNat := by
        intro j j0
        apply BitVec.eq_of_toNat_eq
        rw [BeamcProofs.CertCheck.HeapBump.i64_bv_toNat j0, BitVec.toNat_ofNat]
        have := j.hmax; simp [IScalar.max] at this; omega
      have hwc_n : (ρ' cur.val).toNat = (ρ' st'.heap0.val).toNat + kc.val.toNat := by
        rw [hwc, bv hkc0]
        exact region_noWrap hc'.region below kc.val.toNat (by rw [er]; omega)
      have hwv_n : (ρ' ey.2.val).toNat = (ρ' st'.heap0.val).toNat + kv.val.toNat := by
        rw [hwv, bv (le_trans hkc0 hkckv)]
        exact region_noWrap hc'.region below kv.val.toNat (by rw [er]; omega)
      rw [← ecw, ← ecur, hwc_n, hwv_n]
      omega
    · have eeq : ey.2.val = ex.2.val := regHolds_unique b1.1 (by rw [eh'] at hy1; exact hy1) hx1'
      rw [eeq, ecw]
  rw [wy, wx]
  exact ⟨b.1, hmono, b.2, m8'.trans m8.symm⟩

set_option maxHeartbeats 1000000 in
/-- **An accepted iteration of a write kind applied the step's writes**, after a failure condition's substitution if
the step has one, or stopped at a taken failure. -/
theorem iter_applyWrites (s : opt_verify.seg.Segment) (choices : Slice U32) {ar ar' : Arena} {st st' : MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool} {stp : opt_verify.seg.SymStep}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (kind : stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float) :
    (∃ A S, ((A, S) = (ar, st) ∨ ∃ cond c, certcheck_mach.subst ar st cond = ok (c, A, S)) ∧
      certcheck_mach.apply_writes A S (alloc.vec.Vec.deref stp.writes) = ok (true, ar', st')) ∨
    ∃ p, ev' = certcheck_mach.Ev.Fails cur.step p true ∧
      ∃ cond c, certcheck_mach.subst ar st cond = ok (c, ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  rcases kind with hk | hk | hk <;> rw [hk] at h <;> dsimp only at h
  case inr.inr =>
    split at h
    · split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, hev, -⟩ := e
        exact .inr ⟨p, by rw [← hev]; simp [h81], _, _, hs⟩
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          exact .inl ⟨ar1, st1, .inr ⟨_, _, hs⟩, hw⟩
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact .inl ⟨ar, st, .inl rfl, hw⟩
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  all_goals
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact .inl ⟨ar, st, .inl rfl, hw⟩
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))

/-- **One accepted iteration's heap register word**: the premises are `Walk.cohAtP_step`'s (`StepPrem`) for a write
kind, a taken failure's and every other kind's step keeps the reads. -/
theorem iter_heapWord {P : WEnv → Prop} (hP : FrameStable P) (R R' : Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (kind : stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float)
    (eff : ∀ {Zn} A S, ((A, S) = (ar, st) ∨ ∃ cond c, certcheck_mach.subst ar st cond = ok (c, A, S)) →
      ∀ E ρ φ, Coh Zn R A S E ρ φ → P E →
      StepEffect (wArena A) E R R' (alloc.vec.Vec.deref stp.writes).val)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : CmpWrites (wArena ar) (alloc.vec.Vec.deref stp.writes).val → CmpAt cm R st)
    (failR : ∀ p, ev' = certcheck_mach.Ev.Fails cur.step p true → R' = R)
    (hH : HeapRegFrom ar st) (hreg : st.heap_reg ≠ ssa_sym.sym.NONE)
    {lo L : Nat} (hL : L < 2 ^ 64) (zone : ∀ a w, Zn.alloc a w → lo ≤ a ∧ a + w ≤ L) :
    R'.reg st.heap_reg.val = R.reg st.heap_reg.val ∨
      (lo ≤ (R'.reg st.heap_reg.val).toNat ∧
        (R.reg st.heap_reg.val).toNat ≤ (R'.reg st.heap_reg.val).toNat ∧
        (R'.reg st.heap_reg.val).toNat ≤ L ∧
        (R'.reg st.heap_reg.val).toNat % 8 = (R.reg st.heap_reg.val).toNat % 8) := by
  rcases iter_applyWrites s choices h hstp nobad kind with ⟨A, S, from', hw⟩ | ⟨p, hev, -⟩
  swap
  · exact .inl (by rw [failR p hev])
  have eff' := fun {Zn} => @eff Zn A S from'
  rcases from' with e | ⟨cond, r, hs⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact applyWrites_heapWord hP R R' hw c fa nnv sia eff' swf cmp hH hreg hL zone
  · have s1 := (substS R hs).1.1
    have pre := wArena_prefix s1.1.1
    have fa1 : Facts A := facts_back' (a := (A, S)) (b := (ar', st')) (applyWrites_grows R hw) fa
    have nv := nnv.split pre (wArena_prefix (applyWrites_grows R hw).1)
    have c1 := (chain_subst R hs).2.2 fa1 nv.1 hP c
    have eh : S.heap_reg = st.heap_reg := s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := applyWrites_heapWord hP R R' hw c1 fa nv.2 sia eff' (SegWF.mono pre swf)
      (fun hc => CmpAt.step (a := (ar, st)) (b := (A, S)) s1 (cmp (swf.cmpWrites_back pre hc)))
      (heapRegFrom_step s1 c1.1.1 hH) (by rw [eh]; exact hreg) hL zone
    rw [eh] at this
    exact this

end BeamcProofs.CertCheck.HeapMove
