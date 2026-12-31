import BeamcProofs.CertCheck.StoreKeep
import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.ZonesIn
import BeamcProofs.Sim.FullReprAlloc
import BeamcProofs.Sim.F0.Moves

/-!
# STORE-REGION on the machine: accepted writes only grow the heap view (RC)

`MachEv.heapView` reads every word of `[youngLo, heap register)` from memory. `apply_writes` accepts a memory write
only in the stack, at a `ctx` x register, or in this epoch's allocation at or above the heap register's node
(`store_region_ok`), and a write of the heap register only as a rise inside the room (`heap_bump_ok`). So:

* `loop0_writeOk`: every write of an accepted loop 0 passed both checks, at the nodes the loop resolved it to;
* `writes_above`: read on the machine's words, the memory after the step is the memory before with writes that are each
  in the stack, at a `ctx` x register, or at or above the heap register before the step (`StoreAbove`); the heap
  register does not fall, and it is kept or stays under the allocation zone's bound;
* `heapView_le_of_writes`: such writes and such a rise only grow the heap view, the machine's regions being separated;
* `heapView_le_step`: the two together. This is what `StepPrem.vle` (VIEW-PIN) asks of a step whose writes
  `apply_writes` accepted; the steps that write nothing (a branch, a failed float, a barrier) are not covered here.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ViewGrow

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.ApplyWrites
open BeamcProofs.CertCheck.MemReadSem (base_off_sound get_ok)
open BeamcProofs.CertCheck.YoungBelowHeap0
open BeamcProofs.CertCheck.HeapBump (heap_bump_ok_spec bump_le_of_region i64_bv_toNat)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

/-! ## The checker side -/

/-- `heap_now` is a node the heap register holds. -/
theorem heap_now_holds {st : MState} {cur : U32} (h : certcheck_mach.heap_now st = ok cur)
    (hn : cur ≠ ssa_sym.sym.NONE) : RegHolds st st.heap_reg.val cur.val := by
  unfold certcheck_mach.heap_now at h
  split at h
  · exact absurd (Result.ok_injective h).symm hn
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · obtain ⟨⟨r, x⟩, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, he⟩ := vidx_ok _ _ _ hi
    replace h : (if r = st.heap_reg then ok x else ok ssa_sym.sym.NONE : Result U32) = ok cur := h
    split at h
    · rename_i hr
      cases Result.ok_injective h
      exact ⟨(r, _), by rw [he]; exact List.getElem_mem hlt, by rw [hr], rfl⟩
    · exact absurd (Result.ok_injective h).symm hn
  · exact absurd (Result.ok_injective h).symm hn

/-- `at_or_above_heap`: the node is the heap register's plus a non-negative offset, on one base. -/
theorem at_or_above_spec {ar : Arena} {st : MState} {x : U32}
    (h : certcheck_mach.at_or_above_heap ar st x = ok true) :
    ∃ (cur b : U32) (kx kc : I64), certcheck_mach.heap_now st = ok cur ∧ cur ≠ ssa_sym.sym.NONE ∧
      certcheck_mach.base_off ar x = ok (b, kx) ∧ certcheck_mach.base_off ar cur = ok (b, kc) ∧
      kc.val ≤ kx.val := by
  unfold certcheck_mach.at_or_above_heap at h
  obtain ⟨cur, hcur, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i hn
  obtain ⟨⟨bx, kx⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bc, kc⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  replace h : (if bx = bc then ok (decide (kx ≥ kc)) else ok false : Result Bool) = ok true := h
  split at h
  · rename_i hb
    subst hb
    have hk : kx ≥ kc := of_decide_eq_true (Result.ok_injective h)
    exact ⟨cur, bx, kx, kc, hcur, hn, hx, hc, hk⟩
  · cases Result.ok_injective h

/-- Write `w`, resolved to the address node `a` and the value node `v`, passed STORE-REGION, C2's frame check and the
heap register's rise (or `cursor_write_ok`) at some state on the way to `c`. -/
def WriteOk (c : Arena × MState) (w : SegWrite) (v a : U32) : Prop :=
  ∃ (ar2 : Arena) (st2 : MState), SStep (ar2, st2) c ∧
    ((certcheck_mach.store_region_ok ar2 st2 a w = ok true ∧
      certcheck_mach.writes_outside_frame ar2 a w = ok false ∧
      certcheck_mach.heap_reg_rises ar2 st2 v w = ok true) ∨
     certcheck_mach.cursor_write_ok ar2 st2 a v w = ok true)

theorem WriteOk.mono {c c' : Arena × MState} {w : SegWrite} {v a : U32} (h : WriteOk c w v a)
    (s : SStep c c') : WriteOk c' w v a := by
  obtain ⟨ar2, st2, h1, h2⟩ := h
  exact ⟨ar2, st2, sstep_trans _ _ _ h1 s, h2⟩

/-- An accepted `cursor_write_ok` 8-byte write lands in `Zn.cursor`. -/
private theorem cursorZone_of_ok {Zn : Zones} {E : WEnv} {ρ : Nat → BitVec 64} {ar : Arena} {st : MState}
    (rf : RegionFacts Zn E ρ st)
    (val : BeamcProofs.CertCheck.MemReadSem.AddrVal (fun u => ρ u.val) ar)
    {a v an : U32} {w : SegWrite} (hl : w.loc = .Mem an 8#u8)
    (h : certcheck_mach.cursor_write_ok ar st a v w = ok true) :
    Zn.cursor (ρ a.val).toNat 8 := by
  unfold certcheck_mach.cursor_write_ok at h
  rw [hl] at h
  dsimp only at h
  rw [if_neg (by decide)] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by decide)
  · rename_i hne
    have hir : i = certcheck_mach.RG_CURSOR := by
      by_contra hc
      exact hne (by simpa [bne_iff_ne] using hc)
    subst hir
    rw [region_of_eq] at hi
    obtain ⟨⟨b, k⟩, hb, hi⟩ := (bind_eq_ok _ _ _).mp hi
    obtain ⟨n, -, hi⟩ := (bind_eq_ok _ _ _).mp hi
    have hc := regionAt_cases hi (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_NONE])
    rcases hc with ⟨-, r, -⟩ | ⟨-, r, -⟩ | ⟨-, -, ⟨r, -⟩ | ⟨r, -⟩⟩ | ⟨-, -, -, -, hcur⟩
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_STACK])
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_CTX])
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_ALLOC])
    · exact absurd r (by simp [certcheck_mach.RG_CURSOR, certcheck_mach.RG_HEAP])
    · have ea : ρ a.val = ρ b.val + k.bv := base_off_sound (ρ := fun u => ρ u.val) val hb
      obtain ⟨-, z⟩ := rf.cursor b k 8#u8 (by decide) hcur
      rwa [ea]

set_option maxHeartbeats 3000000 in
/-- **Every write of an accepted loop 0 passed the region checks**, at the nodes the loop returns for it. -/
theorem loop0_writeOk (R : Reads) {ar : Arena} {st : MState} {ws : Slice SegWrite}
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) :
    y.2.2.2.2 = true → ∀ k (hv : k < y.2.2.1.val.length) (ha : k < y.2.2.2.1.val.length) (hw : k < ws.val.length),
      WriteOk (y.1, y.2.1) ws.val[k] y.2.2.1.val[k] y.2.2.2.1.val[k] := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      x.2.1.ctx_slots = st.ctx_slots ∧
      (x.2.2.2.2.1 = true → x.2.2.1.val.length = x.2.2.2.2.2.val ∧ x.2.2.2.1.val.length = x.2.2.2.2.2.val ∧
        ∀ k (hv : k < x.2.2.1.val.length) (ha : k < x.2.2.2.1.val.length) (hw : k < ws.val.length),
          WriteOk (x.1, x.2.1) ws.val[k] x.2.2.1.val[k] x.2.2.2.1.val[k]))
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      y.2.2.2.2 = true → ∀ k (hv : k < y.2.2.1.val.length) (ha : k < y.2.2.2.1.val.length) (hw : k < ws.val.length),
        WriteOk (y.1, y.2.1) ws.val[k] y.2.2.1.val[k] y.2.2.2.1.val[k]) ?cont ?done _ _
    ⟨rfl, fun _ => ⟨by simp, by simp, fun k hv => absurd hv (by simp)⟩⟩ h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨_, hinv⟩ hb
    dsimp only at hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · rw [if_neg hok] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro e; exact absurd e (by simpa using hok)
    · rw [if_neg hlt] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact fun hok => (hinv hok).2.2
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hcsC, hinv⟩ hb
    dsimp only at hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        have hi : i.val < ws.val.length := by simpa [Slice.len] using hlt
        obtain ⟨hlv, hla, hall⟩ := hinv hok
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := writeVal R hv
        obtain ⟨s2, -⟩ := writeAddr R ha
        have s12 := sstep_trans _ _ _ s1 s2
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hvals, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, haddrs, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        subst hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        have hv' := BeamcProofs.Ssa.push_ok _ _ _ hvals
        have ha' := BeamcProofs.Ssa.push_ok _ _ _ haddrs
        have hst : ar3 = ar2 ∧ st3 = st2 ∧ (ok2 = true →
            ((certcheck_mach.store_region_ok ar2 st2 a ws.val[i.val] = ok true ∧
              certcheck_mach.writes_outside_frame ar2 a ws.val[i.val] = ok false ∧
              certcheck_mach.heap_reg_rises ar2 st2 v ws.val[i.val] = ok true) ∨
             certcheck_mach.cursor_write_ok ar2 st2 a v ws.val[i.val] = ok true)) := by
          split at hok2
          · ok_inj hok2; obtain ⟨rfl, rfl, rfl⟩ := hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
          · split at hok2
            · ok_inj hok2; obtain ⟨rfl, rfl, rfl⟩ := hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
            · obtain ⟨b, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hm1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              try dsimp only at hok2
              have eo := Result.ok_injective hok2
              simp only [Prod.mk.injEq] at eo
              obtain ⟨rfl, rfl, rfl⟩ := eo
              split at hm1
              · ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, fun e => by cases e⟩
              · obtain ⟨b2, -, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                split at hm1
                · ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, fun e => by cases e⟩
                · obtain ⟨b3, -, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                  obtain ⟨b4, hb4, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                  ok_inj hm1
                  obtain ⟨rfl, rfl⟩ := hm1
                  refine ⟨rfl, rfl, fun e => ?_⟩
                  subst e
                  split at hb4
                  · ok_inj hb4
                  · obtain ⟨b5, h5, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                    cases b5 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                      obtain ⟨b6, hb6, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                      cases b6 with
                      | true => exact .inr hb6
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                        cases Result.ok_injective hb4
                    | true =>
                      simp only [↓reduceIte] at hb4
                      obtain ⟨b6, h6, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                      cases b6 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hb4
                        cases Result.ok_injective hb4
                      | true =>
                        simp only [↓reduceIte] at hb4
                        obtain ⟨b7, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                        split at hb4
                        · cases Result.ok_injective hb4
                        · obtain ⟨b8, h8, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
                          cases b8 with
                          | true =>
                            simp only [↓reduceIte] at hb4
                            cases Result.ok_injective hb4
                          | false => exact .inl ⟨h5, h8, h6⟩
        have hcs2 : st2.ctx_slots = st.ctx_slots := by
          have e2 := s2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have e1 := s1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact e2.trans (e1.trans hcsC)
        obtain ⟨rfl, rfl, reg⟩ := hst
        refine ⟨hcs2, ?_⟩
        intro hok2
        dsimp only at hok2 ⊢
        refine ⟨by simp [hv', hlv, hi2v], by simp [ha', hla, hi2v], fun k hvk hak hwk => ?_⟩
        have hk1 : k < vals.val.length + 1 := by simpa [hv'] using hvk
        by_cases hki : k < i.val
        · have ek : vals1.val[k] = vals.val[k]'(by omega) := by
            simp only [hv']; exact List.getElem_append_left (by omega)
          have ek' : addrs1.val[k] = addrs.val[k]'(by omega) := by
            simp only [ha']; exact List.getElem_append_left (by omega)
          rw [ek, ek']
          exact (hall k (by omega) (by omega) hwk).mono s12
        · have hk : k = i.val := by omega
          subst hk
          have ek : vals1.val[i.val] = v := by
            simp only [hv']; rw [List.getElem_append_right (by omega)]; simp [hlv]
          have ek' : addrs1.val[i.val] = a := by
            simp only [ha']; rw [List.getElem_append_right (by omega)]; simp [hla]
          rw [ek, ek']
          exact ⟨_, _, sstep_refl _, reg hok2⟩
      · rw [if_neg hok] at hb; exact absurd (Result.ok_injective hb) (by simp)
    · rw [if_neg hlt] at hb; exact absurd (Result.ok_injective hb) (by simp)

/-- An entry of loop 1's write list is the resolved address and value of a memory write. -/
theorem memList_mem {ws : List SegWrite} {vs ads : List U32} {e : U32 × U8 × U32} (h : e ∈ memList ws vs ads) :
    ∃ k, ∃ (hw : k < ws.length) (hv : k < vs.length) (ha : k < ads.length) (an : U32),
      ws[k].loc = .Mem an e.2.1 ∧ e.1 = ads[k] ∧ e.2.2 = vs[k] := by
  unfold memList at h
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip] at hk
  simp only [List.getElem_zip] at he
  refine ⟨k, by omega, by omega, by omega, ?_⟩
  split at he
  · rename_i an wd hl
    cases Option.some.inj he
    exact ⟨an, hl, rfl, rfl⟩
  · cases he

/-! ## The words of accepted writes -/

/-- Where an accepted store writes, seen from the heap register's word `hp` before the step: in the stack zone, at a
`ctx` x register, in the allocation zone at or above `hp`, or at a `MatchCtx` cursor slot. -/
def StoreAbove (Zn : Zones) (E : WEnv) (hp a : BitVec 64) : Prop :=
  Zn.stack a.toNat 8 ∨ (∃ i < 16, a = E.ctx + BitVec.ofNat 64 (abiReal.ctxOff (.xReg i))) ∨
    (Zn.alloc a.toNat 8 ∧ hp.toNat ≤ a.toNat) ∨ Zn.cursor a.toNat 8

/-- `ρ (heap0 + k)` is `ρ heap0 + k` as naturals, for `k` inside the room. -/
theorem room_toNat {Zn : Zones} {E : WEnv} {ρ : Nat → BitVec 64} {st : MState} (rf : RegionFacts Zn E ρ st)
    (below : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64) {k : I64} (k0 : 0 ≤ k.val) (k1 : k.val ≤ st.room.val) :
    (ρ st.heap0.val + k.bv).toNat = (ρ st.heap0.val).toNat + k.val.toNat := by
  have ek : k.bv = BitVec.ofNat 64 k.val.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [i64_bv_toNat k0, BitVec.toNat_ofNat]
    have : k.val.toNat < 2 ^ 64 := by
      have := k.hmax; simp [IScalar.max] at this; omega
    omega
  rw [ek]
  exact region_noWrap rf below k.val.toNat (by omega)

/-- **The word an accepted store goes to** is a `StoreAbove` word. -/
theorem storeAbove_of_writeOk {Zn : Zones} {R : Reads} {ar : Arena} {st : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ) (hH : HeapRegFrom ar st)
    (below : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64) (hn : st.heap_reg ≠ ssa_sym.sym.NONE)
    {w : SegWrite} {v a an : U32} (hl : w.loc = .Mem an 8#u8) (ok1 : WriteOk (ar, st) w v a) :
    StoreAbove Zn E (R.reg st.heap_reg.val) (ρ a.val) := by
  obtain ⟨ar2, st2, hs, okh⟩ := ok1
  have h2 : Coh Zn R ar2 st2 E ρ φ := Coh.back (a := (ar2, st2)) hs.1 hc
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) h2.pv
  rcases okh with ⟨reg, out, -⟩ | hcok
  swap
  · exact .inr (.inr (.inr (cursorZone_of_ok h2.region val hl hcok)))
  unfold certcheck_mach.store_region_ok at reg
  rw [hl] at reg
  dsimp only at reg
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp reg
  rw [region_of_eq] at hr
  obtain ⟨⟨b, k⟩, hb, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨n, hgn, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have ea : ρ a.val = ρ b.val + k.bv := base_off_sound (ρ := fun u => ρ u.val) val hb
  have ew := baseWord_eq h2.pv (get_ok hgn)
  have h8 : 0 < (8#u8 : U8).val := by decide
  by_cases r0 : r = certcheck_mach.RG_NONE
  · subst r0
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h
  rcases regionAt_cases hr r0 with ⟨rfl, -, hst⟩ | ⟨rfl, rfl, -, -⟩ | ⟨-, -, ⟨rfl, ha⟩ | ⟨rfl, -⟩⟩ | ⟨-, -, -, rfl, -⟩
  · left
    rw [ea, ← ew]
    exact (h2.region.stack k 8#u8 h8 hst).2
  · right; left
    rw [if_neg (by decide +kernel), if_pos rfl] at h
    obtain ⟨⟨b', k'⟩, hb', h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective (hb.symm.trans hb')
    obtain ⟨i, hi, hk⟩ := BeamcProofs.CertCheck.StoreKeep.ctx_x_reg_offset_val h
    refine ⟨i, hi, ?_⟩
    rw [ea, ← ew]
    show E.ctx + k.bv = _
    congr 1
    apply BitVec.eq_of_toInt_eq
    have e : k.bv.toInt = k.val := rfl
    have x : abiReal.ctxOff (.xReg i) = 0x68 + 8 * i := rfl
    rw [e, hk, x, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · right; right; left
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel)] at h
    refine ⟨by rw [ea]; exact (h2.region.alloc b k 8#u8 h8 ha).2, ?_⟩
    obtain ⟨cur, b', kx, kc, hcur, hcn, hx, hcb, hle⟩ := at_or_above_spec h
    cases Result.ok_injective (hb.symm.trans hx)
    obtain ⟨rfl, hroom, hk0, hk8⟩ := ha
    have rs : RegionSame st2 st := hs.1.2.2.2.2.2
    have e0 : st.heap0 = st2.heap0 := rs.2.2.2.2.2.1
    have er : st.room = st2.room := rs.2.2.2.2.2.2.1
    have eh : st.heap_reg = st2.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
    have ec : ρ cur.val = ρ st2.heap0.val + kc.bv := base_off_sound (ρ := fun u => ρ u.val) val hcb
    have hold : RegHolds st st.heap_reg.val cur.val := by
      rw [eh]; exact hs.1.2.1 _ _ (heap_now_holds hcur hcn)
    have k0 : (0 : Int) ≤ k.val := hk0
    have k1 : k.val ≤ st2.room.val := by
      have e8 : (UScalar.hcast .I64 (8#u8 : U8)).val = 8 := by rw [UScalar.hcast_val_eq]; decide +kernel
      have hs8 := BeamcProofs.CertCheck.GcOpening.sat_val k (UScalar.hcast .I64 (8#u8 : U8))
      have hk8' : (core.num.I64.saturating_add k (UScalar.hcast .I64 (8#u8 : U8))).val ≤ st2.room.val := hk8
      have := st2.room.hmax
      have hkm := k.hmax
      simp [IScalar.max] at this hkm
      rw [hs8, e8] at hk8'
      omega
    have h0n : st.heap0 ≠ ssa_sym.sym.NONE := by
      intro h0
      have hw := (get_ok hgn)
      rw [e0] at h0
      have hlt := (List.getElem?_eq_some_iff.mp hw).1
      rw [h0] at hlt
      have hsm := h2.small
      have hN : (ssa_sym.sym.NONE).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
      omega
    have kc0 : (0 : Int) ≤ kc.val := by
      rcases (hH.2.2 h0n (by rw [er]; exact hroom) hn).2 cur hold with e | ⟨k', hk', k'0, -⟩
      · have : kc.bv = 0 := by
          rw [e, e0] at ec
          exact (BitVec.add_right_eq_self).mp ec.symm
        have : kc.val = 0 := by
          show kc.bv.toInt = 0
          rw [this]; rfl
        omega
      · have hcb' := base_off_prefix hs.1.1.1 hcb
        rw [← e0, hk'] at hcb'
        have e := Result.ok_injective hcb'
        simp only [Prod.mk.injEq] at e
        rw [← e.2]; exact k'0
    rw [hc.hm.regs _ _ hold, ec, ea, room_toNat h2.region below kc0 (by omega),
      room_toNat h2.region below k0 k1]
    omega
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h
  · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
    cases Result.ok_injective h

/-- **The word an accepted write leaves in the heap register** is at or above the one before. -/
theorem rises_of_writeOk {Zn : Zones} {R : Reads} {ar : Arena} {st : MState} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ) {L : Nat} (hL : L < 2 ^ 64)
    (below : ∀ a w, Zn.alloc a w → a + w ≤ L) (hn : st.heap_reg ≠ ssa_sym.sym.NONE)
    {w : SegWrite} {v a : U32} (hl : w.loc = .Reg st.heap_reg) (ok1 : WriteOk (ar, st) w v a) :
    st.heap0 ≠ ssa_sym.sym.NONE ∧ st.room > 0#i64 ∧
      (R.reg st.heap_reg.val).toNat ≤ (ρ v.val).toNat ∧ (ρ v.val).toNat ≤ L := by
  obtain ⟨ar2, st2, hs, okh⟩ := ok1
  have h : certcheck_mach.heap_reg_rises ar2 st2 v w = ok true := by
    rcases okh with ⟨-, -, h⟩ | hcok
    · exact h
    · unfold certcheck_mach.cursor_write_ok at hcok
      rw [hl] at hcok
      exact absurd (Result.ok_injective hcok) (by decide)
  have h2 : Coh Zn R ar2 st2 E ρ φ := Coh.back (a := (ar2, st2)) hs.1 hc
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) h2.pv
  have rs : RegionSame st2 st := hs.1.2.2.2.2.2
  have e0 : st.heap0 = st2.heap0 := rs.2.2.2.2.2.1
  have er : st.room = st2.room := rs.2.2.2.2.2.2.1
  have eh : st.heap_reg = st2.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
  unfold certcheck_mach.heap_reg_rises at h
  rw [hl] at h
  simp only at h
  rw [if_pos (by rw [← eh]; simpa using hn), if_pos (by rw [eh])] at h
  have hb := bump_le_of_region h2.region hL below val h
  obtain ⟨h0, hr, cur, kc, kv, hcur, hcn, hcb, hvb, k0, k1, k2⟩ := heap_bump_ok_spec h
  have hold : RegHolds st st.heap_reg.val cur.val := by
    rw [eh]; exact hs.1.2.1 _ _ (heap_now_holds hcur hcn)
  have ec : ρ cur.val = ρ st2.heap0.val + kc.bv := base_off_sound (ρ := fun u => ρ u.val) val hcb
  have ev : ρ v.val = ρ st2.heap0.val + kv.bv := base_off_sound (ρ := fun u => ρ u.val) val hvb
  have bl : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64 := fun a w hz => lt_of_le_of_lt (below a w hz) hL
  refine ⟨by rw [e0]; exact h0, by rw [er]; exact hr, ?_, hb⟩
  rw [hc.hm.regs _ _ hold, ec, ev, room_toNat h2.region bl k0 (by omega), room_toNat h2.region bl (by omega) k2.1]
  omega

open BeamcProofs.CertCheck.Walk (CohAtP Facts SegWF)
open BeamcProofs.CertCheck.TermCmpSubst (CmpWrites CmpAt)
open BeamcProofs.CertCheck.Extend (NoNewVal)

set_option maxHeartbeats 1000000 in
/-- **STORE-REGION, read on the words of an accepted step.** From a coherent walk state whose heap register lies above
the allocation base (`HeapRegFrom`): the memory after the step is the memory before with `StoreAbove` writes, and the
heap register does not fall; it is kept, or stays at most `L`, the bound of the allocation zone. -/
theorem writes_above {P : WEnv → Prop} {Zn : Zones} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {pin : Nat → Option (BitVec 64)}
    {lits : certcheck_word.Lits} (R R' : Reads) {ar ar' : Arena} {st st' : MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → P E → StepEffect (wArena ar) E R R' ws.val)
    (swf : SegWF (wArena ar) ws) (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st)
    (hH : HeapRegFrom ar st) (hn : st.heap_reg ≠ ssa_sym.sym.NONE) {L : Nat} (hL : L < 2 ^ 64)
    (below : ∀ a w, Zn.alloc a w → a + w ≤ L) :
    ∃ E, P E ∧
      (∃ l : List (BitVec 64 × BitVec 64), R'.mem = l.foldl (fun m p => m.write64 p.1 p.2) R.mem ∧
        ∀ p ∈ l, StoreAbove Zn E (R.reg st.heap_reg.val) p.1) ∧
      (R.reg st.heap_reg.val).toNat ≤ (R'.reg st.heap_reg.val).toNat ∧
      (R'.reg st.heap_reg.val = R.reg st.heap_reg.val ∨ (R'.reg st.heap_reg.val).toNat ≤ L) := by
  obtain ⟨ba, bm, rb, -, E, ρ, φ, hc, opq, -, -, -, -, ci, ecm, -, -, -, hp⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨m1, m2, m3, m4⟩ := swf
  have eff0 := eff E ρ φ hc hp
  have hH' := applyWrites_heapRegFrom R ba no wf h hH
  obtain ⟨E', ρ', φ', ⟨hc', -, -, -, -, -, keeps, -⟩, st1, vals, addrs, h0, coh1⟩ :=
    SegStep.segStep_full R R' hc ba bm rb h eff0 m1 (fun h => ⟨ci, by rw [ecm]; exact cmp h⟩) m2 m3 m4 wf fu opq no
      sm nnv
  refine ⟨E, hp, ?_⟩
  have ectx : E'.ctx = E.ctx := keeps.2.2.2.1
  have bl : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64 := fun a w hz => lt_of_le_of_lt (below a w hz) hL
  -- the two loops
  have ok1 := loop0_writeOk R h0 rfl
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost ok1
  obtain ⟨hlv, hla, wok, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 no
  have h1 : certcheck_mach.apply_writes_loop1 st1 ws vals addrs true 0#usize = ok st' := by
    unfold certcheck_mach.apply_writes at h
    obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [h0] at hy
    cases Result.ok_injective hy
    obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2]; exact h1
  obtain ⟨-, ⟨hep, rs1⟩, -, hmem, hreg, -⟩ := loop1_spec b1.1 hlv hla h1
  have rs0 : RegionSame st st1 := s01.1.2.2.2.2.2
  have eh1 : st1.heap_reg = st.heap_reg := rs0.2.2.2.2.2.2.2.2.2.2.2.1
  have hn1 : st1.heap_reg ≠ ssa_sym.sym.NONE := by rw [eh1]; exact hn
  have hH1 : HeapRegFrom ar' st1 := heapRegFrom_step s01.1 b1.1 hH
  rw [← eh1]
  refine ⟨?_, ?_⟩
  · -- the memory
    obtain ⟨M, hM, e1⟩ := coh1.hm.mem
    obtain ⟨M', hM', e2⟩ := hc'.hm.mem
    rw [hep, hM] at hM'
    obtain rfl := Option.some.inj hM'
    refine ⟨(memList ws.val vals.val addrs.val).map fun e => (ρ' e.1.val, ρ' e.2.2.val), ?_, ?_⟩
    · rw [e2, hmem, e1]
      unfold applyWrites
      rw [List.foldl_append, List.foldl_map, List.take_of_length_le (le_refl _),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · intro p hpm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpm
      obtain ⟨k, hw, hv, ha, an, hl, ea, -⟩ := memList_mem he
      have wd : e.2.1 = 8#u8 := by
        have := (wok k hv ha hw).2.2
        rw [hl] at this
        exact this.1
      rw [wd] at hl
      have := storeAbove_of_writeOk coh1 hH1 bl hn1 hl (ok1 k hv ha hw)
      unfold StoreAbove at this ⊢
      rw [ectx] at this
      dsimp only
      rw [ea]
      exact this
  · -- the heap register
    by_cases nw : NoWrite ws.val (.Reg st.heap_reg)
    · have e := eff0.regK _ nw
      rw [← eh1] at e
      exact ⟨by rw [e], .inl e⟩
    obtain ⟨k0, hk0, hl0⟩ : ∃ k, ∃ hk : k < ws.val.length, ws.val[k].loc = .Reg st1.heap_reg := by
      unfold NoWrite at nw
      push Not at nw
      obtain ⟨w, hw, hl⟩ := nw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ⟨k, hk, by rw [eh1]; exact hl⟩
    obtain ⟨n0, nr, -, -⟩ := rises_of_writeOk coh1 hL below hn1 hl0 (ok1 k0 (by omega) (by omega) hk0)
    have eh' : st'.heap_reg = st1.heap_reg := rs1.2.2.2.2.2.2.2.2.2.2.2.1
    have e0' : st'.heap0 = st1.heap0 := rs1.2.2.2.2.2.1
    have er' : st'.room = st1.room := rs1.2.2.2.2.2.2.1
    obtain ⟨⟨y, hy⟩, -⟩ := hH'.2.2 (by rw [e0']; exact n0) (by rw [er']; exact nr) (by rw [eh']; exact hn1)
    rw [eh'] at hy
    have ey := hc'.hm.regs _ _ hy
    rcases hreg _ _ hy with ⟨k, hk, ⟨-, hkw, rk, hrk, hrv, -⟩, hxv⟩ | ⟨-, hy1⟩
    · obtain rfl : rk = st1.heap_reg := UScalar.eq_of_val_eq hrv
      obtain ⟨-, -, up, le⟩ := rises_of_writeOk coh1 hL below hn1 hrk (ok1 k hk (by omega) hkw)
      rw [ey, hxv]
      exact ⟨up, .inr le⟩
    · have e : R'.reg st1.heap_reg.val = R.reg st1.heap_reg.val := ey.trans (coh1.hm.regs _ _ hy1).symm
      exact ⟨by rw [e], .inl e⟩

/-! ## The machine side -/

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)

/-- Writes apart from a word leave it. -/
theorem read64_writes (a : BitVec 64) : ∀ (l : List (BitVec 64 × BitVec 64)) (m : Memory),
    (∀ p ∈ l, BeamcProofs.Sim.F0.Apart8 a p.1) →
      (l.foldl (fun (m : Memory) p => m.write64 p.1 p.2) m).read64 a = m.read64 a
  | [], _, _ => rfl
  | p :: l, m, h => by
    rw [List.foldl_cons, read64_writes a l _ fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact BeamcProofs.Sim.F0.read64_write64_apart m a p.1 p.2 (h p List.mem_cons_self)

/-- **Writes outside the view and a rise of the heap register inside the young generation only grow the heap view.** -/
theorem heapView_le_of_writes {World : Type} {arch : Arch} {abi : Abi} {prog : Prog} {s s' : State World}
    {l : List (BitVec 64 × BitVec 64)} (proc : s'.proc = s.proc)
    (mem : s'.m.mem = l.foldl (fun m p => m.write64 p.1 p.2) s.m.mem)
    (out : ∀ p ∈ l, p.1.toNat + 8 ≤ 2 ^ 64 ∧
      (p.1.toNat + 8 ≤ s.proc.youngLo.toNat ∨ (s.m.regs arch.heapReg).toNat ≤ p.1.toNat))
    (up : (s.m.regs arch.heapReg).toNat ≤ (s'.m.regs arch.heapReg).toNat)
    (lim : (s'.m.regs arch.heapReg).toNat ≤ (ctxWord abi s .heapLimit).toNat) (os : OffSeparated abi prog s) :
    (heapView arch prog s).Le (heapView arch prog s') := by
  refine ⟨fun a x hx => ?_, fun a bs hb => ⟨bs, by simpa [heapView, proc] using hb, List.prefix_refl bs⟩, rfl⟩
  unfold heapView at hx ⊢
  simp only at hx ⊢
  rw [proc]
  by_cases hca : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = true
  · simp [hca] at hx
  · have hcaf : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = false := by
      cases h : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) <;> simp_all
    simp only [hcaf, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    by_cases hin : s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs arch.heapReg).toNat
    · rw [if_pos hin] at hx
      have hin' : s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s'.m.regs arch.heapReg).toNat :=
        ⟨hin.1, by omega⟩
      rw [if_pos hin', ← hx, mem]
      have hp := (s.m.regs arch.heapReg).isLt
      have ea : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      unfold Memory.words
      rw [read64_writes _ l _ fun p hp' => BeamcProofs.Sim.F0.apart_of_sep (by
        rw [ea]
        rcases (out p hp').2 with h | h <;> omega) (by rw [ea]; omega) (out p hp').1]
    · rw [if_neg hin] at hx
      rw [if_neg fun hin' => ?_]
      · exact hx
      · obtain ⟨-, h, -⟩ := os a (by rw [hx]; rfl)
        omega

/-- A `StoreAbove` word is outside the heap view, the machine's regions being separated. -/
theorem out_of_storeAbove {World : Type} {arch : Arch} {s : State World} {Zn : Zones} {E : WEnv} {a : BitVec 64}
    (z : ZonesIn abiReal s Zn) (ctx : E.ctx = s.proc.ctxAddr) (sep : Separated arch abiReal s)
    (hcur : ∀ a w, Zn.cursor a w → a + w ≤ 2 ^ 64 ∧ (a + w ≤ s.proc.youngLo.toNat ∨ (s.m.regs arch.heapReg).toNat ≤ a))
    (h : StoreAbove Zn E (s.m.regs arch.heapReg) a) :
    a.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ s.proc.youngLo.toNat ∨ (s.m.regs arch.heapReg).toNat ≤ a.toNat) := by
  have h1 := sep.1
  rcases h with h | ⟨i, hi, rfl⟩ | ⟨h, up⟩ | h
  · obtain ⟨-, lo, hi⟩ := z.stack_in h
    have := s.stackTop.isLt
    rcases sep.2.1 with h2 | h2 <;> omega
  · have real : CtxReal abiReal (.xReg i) := hi
    obtain ⟨w, y, -⟩ := sep.2.2.1 _ real
    rw [ctx]
    omega
  · obtain ⟨top, -, -, ha⟩ := z.alloc
    obtain ⟨-, -, hi⟩ := ha _ _ h
    have := (ctxWord abiReal s .heapLimit).isLt
    exact ⟨by omega, .inr up⟩
  · exact hcur _ _ h

/-- **STORE-REGION: a step whose writes `apply_writes` accepted only grows the heap view** (VIEW-PIN). `st` is the state
`apply_writes` starts from: for a conditional float, the one after the condition's substitution. `R` / `R'` are
the walk's reads of the machine at `s` / `s'` (`CutInv.seen` may move SP and the pc, not the
memory or the heap register). -/
theorem heapView_le_step {World : Type} {arch : Arch} {prog : Prog} {s s' : State World} {P : WEnv → Prop}
    {Zn : Zones} {hv : HeapView} {cm : Nat → Nat → Option Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {pin : Nat → Option (BitVec 64)}
    {lits : certcheck_word.Lits} (R R' : Reads) {ar ar' : Arena} {st st' : Coh.MState} {ws : Slice SegWrite}
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar'))
    (eff : ∀ {Zn} E ρ φ, Coh Zn R ar st E ρ φ → P E → StepEffect (wArena ar) E R R' ws.val)
    (swf : SegWF (wArena ar) ws) (cmp : CmpWrites (wArena ar) ws.val → CmpAt cm R st)
    (hH : HeapRegFrom ar st) (hn : st.heap_reg ≠ ssa_sym.sym.NONE) (hr : st.heap_reg.val = arch.heapReg)
    (m : R.mem = s.m.mem) (m' : R'.mem = s'.m.mem) (g : R.reg arch.heapReg = s.m.regs arch.heapReg)
    (g' : R'.reg arch.heapReg = s'.m.regs arch.heapReg) (proc : s'.proc = s.proc)
    (ctx : ∀ E, P E → E.ctx = s.proc.ctxAddr) (z : ZonesIn abiReal s Zn) (sep : Separated arch abiReal s)
    (os : OffSeparated abiReal prog s) :
    (heapView arch prog s).Le (heapView arch prog s') := by
  have hcur : ∀ a w, Zn.cursor a w → a + w ≤ 2 ^ 64 ∧
      (a + w ≤ s.proc.youngLo.toNat ∨ (s.m.regs arch.heapReg).toNat ≤ a) := by
    intro a w hc
    obtain ⟨hw, h1, h2, ht⟩ := z.cursor a w hc
    have hf := sep.2.2.2.2.2 a h1 (by omega)
    have htr := ht a (Nat.le_refl a) (by omega)
    rw [hf] at htr
    cases htr
  obtain ⟨top, -, -, hz⟩ := z.alloc
  obtain ⟨E, hp, ⟨l, hl, habove⟩, up, keep⟩ := writes_above R R' h c fa nnv eff swf cmp hH hn
    (ctxWord abiReal s .heapLimit).isLt fun a w ha => (hz a w ha).2.2
  rw [hr, g] at habove up keep
  rw [g'] at up keep
  rw [m, m'] at hl
  refine heapView_le_of_writes (abi := abiReal) proc hl
    (fun p hpl => out_of_storeAbove z (ctx E hp) sep hcur (habove p hpl)) up ?_ os
  rcases keep with e | e
  · rw [e]; exact sep.1
  · exact e

end BeamcProofs.CertCheck.ViewGrow
