import BeamcProofs.CertCheck.AllocAboveWalk
import BeamcProofs.CertCheck.HeapBump
import BeamcProofs.CertCheck.MemLeaf
import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.BarrierRow

/-!
# `HeapRegFrom`: the heap register lies at or above the epoch's allocation base (`YOUNG-BELOW-HEAP0`)

W-ALLOC-SOUND's `alloc_word_loop` reads offsets from `heap0` mod 2^64 and needs the heap register's
word at or above `heap0`'s, as natural numbers (`ρ heap0 ≤ ρ heap`). The checker sets the heap
register to `heap0` itself when an epoch opens (`apply_gc`: `heap0 := reg_get heap_reg`) and accepts
a later write of it only as `heap0 + k` with `0 ≤ k ≤ room` (`heap_reg_rises` / `heap_bump_ok`,
fail-closed). The walk carries this as a syntactic fact of the checker's state (`HeapRegFrom`):
while the epoch has an allocation base, the heap register holds `heap0` or a node at offset
`0 ≤ k ≤ room` from it (`base_off`). With the region facts (`[ρ heap0, ρ heap0 + room)` does not
wrap) it gives the bound (`heap0_le_of_heapRegFrom`). It also carries `0 ≤ room ≤ u32::MAX` (`room`
is set only from a `u32` in `apply_gc`, and to `0` by `new_epoch`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.YoungBelowHeap0

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Region
open BeamcProofs.CertCheck.RegFile (Sorted sorted_lt)

/-! ## The arena only grows: `base_off` is stable -/

theorem vidx_prefix {α} {v w : alloc.vec.Vec α} (pre : v.val <+: w.val) {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) w i = ok x := by
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have hw : w.val[i.val]? = some v.val[i.val] :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split
  · rename_i hy; simp_all
  · rename_i y hy; simp_all

theorem get_prefix {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val) {x : Std.U32}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : ssa_sym.sym.Arena.get ar x = ok n) :
    ssa_sym.sym.Arena.get ar' x = ok n := by
  unfold ssa_sym.sym.Arena.get at h ⊢
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [hi, bind_ok]
  exact vidx_prefix pre h

theorem base_off_prefix {ar ar' : Arena} (pre : ar.nodes.val <+: ar'.nodes.val) {x : Std.U32}
    {r : Std.U32 × Std.I64} (h : certcheck_mach.base_off ar x = ok r) :
    certcheck_mach.base_off ar' x = ok r := by
  unfold certcheck_mach.base_off at h ⊢
  obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [get_prefix pre hn, bind_ok]
  cases n with
  | Add b k =>
    dsimp only at h ⊢
    obtain ⟨n1, hn1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [get_prefix pre hn1, bind_ok]
    exact h
  | Sub b k =>
    dsimp only at h ⊢
    obtain ⟨n1, hn1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [get_prefix pre hn1, bind_ok]
    exact h
  | _ => exact h

/-- A node is its own `base_off` base only at offset 0: an `Add` / `Sub` node's operand comes before
it (`Arena.WF`). -/
theorem base_off_self {ar : Arena} (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar)) {x : Std.U32}
    {k : Std.I64} (h : certcheck_mach.base_off ar x = ok (x, k)) : k.val = 0 := by
  unfold certcheck_mach.base_off at h
  obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hw : (wArena ar)[x.val]? = some (ofExtractedLeaf n) := by
    simp [wArena, BeamcProofs.CertCheck.MemReadSem.get_ok hn]
  have key : ∀ {a : Std.U32} {i j : Std.I64}, Result.ok (a, i) = Result.ok (x, j) → a = x ∧ i = j :=
    fun e => by have e := Result.ok_injective e; simpa using e
  have w := wf _ _ hw
  cases n with
  | Add b k' =>
    dsimp only at h
    obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb : b.val < x.val := w.1
    cases n1 with
    | Imm c =>
      dsimp only at h
      obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, -⟩ := key h; omega
    | _ => obtain ⟨-, rfl⟩ := key h; rfl
  | Sub b k' =>
    dsimp only at h
    obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb : b.val < x.val := w.1
    cases n1 with
    | Imm c =>
      dsimp only at h
      obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, -⟩ := key h; omega
    | _ => obtain ⟨-, rfl⟩ := key h; rfl
  | _ => obtain ⟨-, rfl⟩ := key h; rfl

/-- `heap_now` answers a node the heap register holds. -/
theorem regHolds_heapNow {st : MState} {cur : Std.U32} (h : certcheck_mach.heap_now st = ok cur)
    (hc : cur ≠ ssa_sym.sym.NONE) : RegHolds st st.heap_reg.val cur.val := by
  unfold certcheck_mach.heap_now at h
  split at h
  · exact absurd (Result.ok_injective h).symm hc
  dsimp only at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨⟨i2, i3⟩, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hi, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
    change (if i2 = st.heap_reg then Result.ok i3 else Result.ok ssa_sym.sym.NONE) = _ at h
    split at h
    · rename_i h2
      have h3 : i3 = cur := Result.ok_injective h
      refine ⟨(i2, i3), ?_, by rw [h2], by rw [h3]⟩
      rw [he]; exact List.getElem_mem hi
    · exact absurd (Result.ok_injective h).symm hc
  · exact absurd (Result.ok_injective h).symm hc

/-- In a sorted register table a register holds one node. -/
theorem regHolds_unique {st : MState} (hs : Sorted st.regs.val) {r x y : Nat}
    (h1 : RegHolds st r x) (h2 : RegHolds st r y) : x = y := by
  obtain ⟨e1, m1, a1, b1⟩ := h1
  obtain ⟨e2, m2, a2, b2⟩ := h2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m2
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := sorted_lt hs hi hj hij; omega
  · rw [← b1, ← b2]
  · have := sorted_lt hs hj hi hij; omega

/-! ## The invariant -/

/-- **The heap register lies at or above the allocation base** (and `room` is a `u32`): while the
epoch has an allocation base and the checker a heap register, the heap register is held, and each
node it holds is `heap0` or at an offset `0 ≤ k ≤ room`, a multiple of 8 (HEAP-BUMP-8), from
`heap0`. -/
def HeapRegFrom (ar : Arena) (st : MState) : Prop :=
  0 ≤ st.room.val ∧ st.room.val ≤ 4294967295 ∧
  (st.heap0 ≠ ssa_sym.sym.NONE → st.room > 0#i64 → st.heap_reg ≠ ssa_sym.sym.NONE →
    (∃ y, RegHolds st st.heap_reg.val y) ∧
    ∀ x : Std.U32, RegHolds st st.heap_reg.val x.val →
      x = st.heap0 ∨ ∃ k : Std.I64, certcheck_mach.base_off ar x = ok (st.heap0, k) ∧
        0 ≤ k.val ∧ k.val ≤ st.room.val ∧ k.val % 8 = 0)

/-- **`room` is a `u32`** (R3's `alloc_word`: `rel.saturating_add(size)` does not saturate). -/
theorem room_le_of_heapRegFrom {ar : Arena} {st : MState} (h : HeapRegFrom ar st) :
    0 ≤ st.room.val ∧ st.room.val ≤ 4294967295 :=
  ⟨h.1, h.2.1⟩

/-- An epoch without an allocation base and `0 ≤ room ≤ u32::MAX`. -/
theorem heapRegFrom_noHeap0 {ar : Arena} {st : MState} (h0 : st.heap0 = ssa_sym.sym.NONE)
    (r0 : 0 ≤ st.room.val) (r1 : st.room.val ≤ 4294967295) : HeapRegFrom ar st :=
  ⟨r0, r1, fun h => absurd h0 h⟩

/-- **A move keeps `HeapRegFrom`**: the region fields (`heap0`, `room`, `heap_reg`) are kept, the
heap register's node is kept (`Step`) and, in a sorted table, is its only node; `base_off` reads
only the grown arena's old nodes. -/
theorem heapRegFrom_step {a b : Arena × MState} (hs : Step a b) (srt : Sorted b.2.regs.val)
    (h : HeapRegFrom a.1 a.2) : HeapRegFrom b.1 b.2 := by
  have rs : RegionSame a.2 b.2 := hs.2.2.2.2.2
  have e0 : b.2.heap0 = a.2.heap0 := rs.2.2.2.2.2.1
  have er : b.2.room = a.2.room := rs.2.2.2.2.2.2.1
  have eh : b.2.heap_reg = a.2.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨r0, r1, hh⟩ := h
  refine ⟨by rw [er]; exact r0, by rw [er]; exact r1, fun h0 hr hreg => ?_⟩
  rw [e0] at h0 ⊢; rw [er] at hr ⊢; rw [eh] at hreg ⊢
  obtain ⟨⟨y, hy⟩, hall⟩ := hh h0 hr hreg
  have hy' : RegHolds b.2 a.2.heap_reg.val y := hs.2.1 _ _ hy
  refine ⟨⟨y, hy'⟩, fun x hx => ?_⟩
  have exy : x.val = y := regHolds_unique srt hx hy'
  have hxa : RegHolds a.2 a.2.heap_reg.val x.val := by rw [exy]; exact hy
  rcases hall x hxa with h | ⟨k, hk, k0, k1, k8⟩
  · exact .inl h
  · exact .inr ⟨k, base_off_prefix hs.1.1 hk, k0, k1, k8⟩

/-- **The opening** (`apply_gc` with a heap register and `room > 0`): the heap register holds
`heap0 := i6` itself, only it (a sorted table). -/
theorem heapRegFrom_open {ar : Arena} {st4 : MState} {i6 : Std.U32} {room : Std.U32}
    (srt : Sorted st4.regs.val) (hold : RegHolds st4 st4.heap_reg.val i6.val) :
    HeapRegFrom ar { st4 with heap0 := i6, room := UScalar.hcast .I64 room } := by
  have hv : (UScalar.hcast .I64 room).val = (room.val : Int) := by
    rw [UScalar.hcast_val_eq]
    have : IScalarTy.I64.numBits = 64 := rfl
    rw [this]; simp only [Int.bmod]
    have : room.val < 2 ^ 32 := by scalar_tac
    split <;> omega
  refine ⟨by show 0 ≤ (UScalar.hcast .I64 room).val; rw [hv]; omega,
    by show (UScalar.hcast .I64 room).val ≤ _; rw [hv]; have : room.val < 2 ^ 32 := by scalar_tac
       omega, fun _ _ _ => ⟨⟨_, hold⟩, fun x hx => .inl ?_⟩⟩
  have := regHolds_unique (st := { st4 with heap0 := i6, room := UScalar.hcast .I64 room }) srt hx hold
  exact UScalar.eq_of_val_eq this

/-! ## The bound -/

/-- **The region does not wrap**: `[ρ heap0, ρ heap0 + room)` is one interval of naturals. Each word
`[ρ heap0 + j, +1)` (`j < room`) is a `HeapWord` of the region, which `RegionFacts.alloc` keeps below
2^64; by induction on `j`, `ρ heap0 + j` is `(ρ heap0).toNat + j`. -/
theorem region_noWrap {Zn : Zones} {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    {st : MState} (rf : RegionFacts Zn E ρ st) (below : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64) :
    ∀ j : Nat, (j : Int) ≤ st.room.val →
      (ρ st.heap0.val + BitVec.ofNat 64 j).toNat = (ρ st.heap0.val).toNat + j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨k', hk', hw⟩ := BeamcProofs.CertCheck.HeapBump.heapWord_one (st := st) (j := (j : Int))
      (by omega) (by omega)
    obtain ⟨-, hz⟩ := rf.alloc st.heap0 k' 1#u8 (by decide) hw
    have hno := below _ _ hz
    simp only [show ((1#u8 : Std.U8).val) = 1 from rfl] at hno
    have hk'0 : 0 ≤ k'.val := by omega
    have ek : k'.bv = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [BeamcProofs.CertCheck.HeapBump.i64_bv_toNat hk'0, hk', BitVec.toNat_ofNat]
      have : j < 2 ^ 64 := by
        have := st.room.hmax; simp [IScalar.max] at this; omega
      simp <;> omega
    rw [ek, ih'] at hno
    have e2 : BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have : j + 1 < 2 ^ 64 := by omega
      simp [BitVec.toNat_add] <;> omega
    rw [e2, ← BitVec.add_assoc, BitVec.toNat_add, ih']
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := 1) (by decide)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`ρ heap0 ≤ ρ x`** for the heap register's node `x`: `x = heap0`, or `ρ x = ρ heap0 + k` with
`0 ≤ k ≤ room` (`base_off_sound`), which does not wrap (`region_noWrap`; `AllocAbove` keeps the zone below 2^64). -/
theorem heap0_le_of_heapRegFrom {Zn : Zones} {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    {ar : Arena} {st : MState} (pv : PathVal (wArena ar) E ρ)
    (rf : RegionFacts Zn E ρ st) {y : Nat} (hA : AllocAbove Zn y st)
    (hH : HeapRegFrom ar st)
    (h0 : st.heap0 ≠ ssa_sym.sym.NONE) (hr : st.room > 0#i64) (hreg : st.heap_reg ≠ ssa_sym.sym.NONE)
    {x : Std.U32} (hx : RegHolds st st.heap_reg.val x.val) :
    (ρ st.heap0.val).toNat ≤ (ρ x.val).toNat := by
  have below : ∀ a w, Zn.alloc a w → a + w < 2 ^ 64 := fun a w hz => (hA h0 hr a w hz).2
  rcases (hH.2.2 h0 hr hreg).2 x hx with rfl | ⟨k, hk, k0, k1, -⟩
  · exact le_rfl
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) pv
  have hxw : ρ x.val = ρ st.heap0.val + k.bv :=
    BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ u.val) val hk
  have ek : k.bv = BitVec.ofNat 64 k.val.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BeamcProofs.CertCheck.HeapBump.i64_bv_toNat k0, BitVec.toNat_ofNat]
    have : k.val.toNat < 2 ^ 64 := by
      have := k.hmax; simp [IScalar.max] at this; omega
    omega
  rw [hxw, ek, region_noWrap rf below k.val.toNat (by omega)]
  omega

/-- **The heap register's word is `ρ heap0` mod 8**: its node lies a multiple of 8 above `heap0`
(HEAP-BUMP-8), so a word-aligned heap register gives a word-aligned `heap0`. -/
theorem heap0_mod8_of_heapRegFrom {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    {ar : Arena} {st : MState} (pv : PathVal (wArena ar) E ρ) (hH : HeapRegFrom ar st)
    (h0 : st.heap0 ≠ ssa_sym.sym.NONE) (hr : st.room > 0#i64) (hreg : st.heap_reg ≠ ssa_sym.sym.NONE)
    {x : Std.U32} (hx : RegHolds st st.heap_reg.val x.val) :
    (ρ x.val).toNat % 8 = (ρ st.heap0.val).toNat % 8 := by
  rcases (hH.2.2 h0 hr hreg).2 x hx with rfl | ⟨k, hk, k0, k1, k8⟩
  · rfl
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) pv
  have hxw : ρ x.val = ρ st.heap0.val + k.bv :=
    BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ u.val) val hk
  rw [hxw, BitVec.toNat_add, BeamcProofs.CertCheck.HeapBump.i64_bv_toNat k0]
  omega

/-! ## `apply_writes` -/

open BeamcProofs.CertCheck.ApplyWrites in
open BeamcProofs.Ssa (sidx_ok push_ok) in
/-- A write the checker accepted after `heap_reg_rises`: a write of the heap register needs an
allocation base and room, and is a node at offset `0 ≤ k ≤ room` from `heap0`, a multiple of 8 from
a node the heap register held (`stC`: a state the loop reached). -/
def HeapCheck (st stC : MState) (ar : Arena) (w : SegWrite) (v : Std.U32) : Prop :=
  ∀ rr, w.loc = .Reg rr → st.heap_reg ≠ ssa_sym.sym.NONE → rr = st.heap_reg →
    st.heap0 ≠ ssa_sym.sym.NONE ∧ st.room > 0#i64 ∧ ∃ kv : Std.I64,
      certcheck_mach.base_off ar v = ok (st.heap0, kv) ∧ 0 ≤ kv.val ∧ kv.val ≤ st.room.val ∧ ∃ (cur : Std.U32) (kc : Std.I64),
        RegHolds stC st.heap_reg.val cur.val ∧
        certcheck_mach.base_off ar cur = ok (st.heap0, kc) ∧ 0 ≤ kc.val ∧ kc.val ≤ kv.val ∧
        (kv.val - kc.val) % 8 = 0

theorem HeapCheck.mono {st : MState} {a b : Arena × MState} (s : Step a b)
    {w : SegWrite} {v : Std.U32} (h : HeapCheck st a.2 a.1 w v) : HeapCheck st b.2 b.1 w v :=
  fun rr hl hn he => by
    obtain ⟨n0, r0, kv, hb, k0, k1, cur, kc, hc, hbc, hkc, hkckv, h8⟩ := h rr hl hn he
    exact ⟨n0, r0, kv, base_off_prefix s.1.1 hb, k0, k1, cur, kc, s.2.1 _ _ hc,
      base_off_prefix s.1.1 hbc, hkc, hkckv, h8⟩

/-- `heap_reg_rises` accepted: a write of the heap register passed `heap_bump_ok`. -/
theorem heapCheck_of_rises {st st2 : MState} {ar2 : Arena} {w : SegWrite} {v : Std.U32}
    (rs : RegionSame st st2) (h : certcheck_mach.heap_reg_rises ar2 st2 v w = ok true) :
    HeapCheck st st2 ar2 w v := by
  intro rr hl hn he
  have eh : st2.heap_reg = st.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
  have e0 : st2.heap0 = st.heap0 := rs.2.2.2.2.2.1
  have er : st2.room = st.room := rs.2.2.2.2.2.2.1
  unfold certcheck_mach.heap_reg_rises at h
  rw [hl] at h
  simp only at h
  rw [if_pos (by rw [eh]; simpa using hn), if_pos (by rw [eh, he])] at h
  obtain ⟨n0, r0, cur, kc, kv, hnow, hcn, hbc, hv, hkc, hk, hroom, h8⟩ :=
    BeamcProofs.CertCheck.HeapBump.heap_bump_ok_spec h
  rw [e0] at n0 hv hbc; rw [er] at r0 hroom
  exact ⟨n0, r0, kv, hv, by omega, hroom, cur, kc, eh ▸ regHolds_heapNow hnow hcn, hbc, hkc, hk, h8⟩

open BeamcProofs.CertCheck.ApplyWrites in
open BeamcProofs.Ssa (sidx_ok push_ok) in
set_option maxHeartbeats 3000000 in
/-- **Loop 0 of `apply_writes`**: every accepted write of the heap register passed
`heap_bump_ok`, at the loop's final arena. -/
theorem loop0_heapCheck (R : BeamcProofs.SsaSym.W.Reads) {ar : Arena} {st : MState}
    {ws : Slice SegWrite} {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) :
    y.2.2.2.2 = true → y.2.2.1.val.length = ws.val.length ∧
      ∀ k (hv : k < y.2.2.1.val.length) (hw : k < ws.val.length),
        HeapCheck st y.2.1 y.1 ws.val[k] y.2.2.1.val[k] := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize =>
      SStep (ar, st) (x.1, x.2.1) ∧ (x.2.2.2.2.1 = true → x.2.2.1.val.length = x.2.2.2.2.2.val ∧
        x.2.2.2.2.2.val ≤ ws.val.length ∧
        ∀ k (hv : k < x.2.2.1.val.length) (hw : k < ws.val.length),
          HeapCheck st x.2.1 x.1 ws.val[k] x.2.2.1.val[k]))
    (fun y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool =>
      y.2.2.2.2 = true → y.2.2.1.val.length = ws.val.length ∧
        ∀ k (hv : k < y.2.2.1.val.length) (hw : k < ws.val.length),
          HeapCheck st y.2.1 y.1 ws.val[k] y.2.2.1.val[k]) ?cont ?done _ _
    ⟨sstep_refl _, fun _ => ⟨by simp, by simp, fun k hv => absurd hv (by simp)⟩⟩ h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨hs, hinv⟩ hb
    dsimp only at hs hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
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
      intro hok
      obtain ⟨hlv, hle, hall⟩ := hinv hok
      have hi : i.val = ws.val.length := by
        have : ¬ i.val < ws.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by rw [hlv, hi], hall⟩
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hs, hinv⟩ hb
    dsimp only at hs hinv
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        have hi : i.val < ws.val.length := by simpa [Slice.len] using hlt
        obtain ⟨hlv, hle, hall⟩ := hinv hok
        obtain ⟨w, hw, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨s1, -, -⟩ := writeVal R hv
        obtain ⟨s2, -⟩ := writeAddr R ha
        have s12 := sstep_trans _ _ _ s1 s2
        have s0 := sstep_trans _ _ _ hs s12
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hvals, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
        subst hb
        have hi2v : i2.val = i.val + 1 := by
          have e := UScalar.add_equiv i 1#usize; rw [hi2] at e; simpa using e.2.1
        have hv' := push_ok _ _ _ hvals
        have hst : ar3 = ar2 ∧ st3 = st2 ∧
            (ok2 = true → certcheck_mach.heap_reg_rises ar2 st2 v ws.val[i.val] = ok true) := by
          split at hok2
          · ok_inj hok2; obtain ⟨rfl, rfl, rfl⟩ := hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
          · split at hok2
            · ok_inj hok2; obtain ⟨rfl, rfl, rfl⟩ := hok2; exact ⟨rfl, rfl, fun e => by cases e⟩
            · obtain ⟨b, -, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hm1, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
              try dsimp only at hok2
              have eo := Result.ok_injective hok2
              simp only [Prod.mk.injEq] at eo
              obtain ⟨rfl, rfl, rfl⟩ := eo
              split at hm1
              · ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, fun e => by cases e⟩
              · obtain ⟨b2, -, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
                split at hm1
                · ok_inj hm1; obtain ⟨rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, fun e => by cases e⟩
                · obtain ⟨b3, -, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
                  obtain ⟨b4, hb4, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
                  ok_inj hm1
                  obtain ⟨rfl, rfl⟩ := hm1
                  refine ⟨rfl, rfl, fun e => ?_⟩
                  subst e
                  split at hb4
                  · ok_inj hb4 <;> cases hb4
                  · obtain ⟨b5, -, hb4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb4
                    split at hb4
                    · obtain ⟨b6, hb6, hb4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb4
                      split at hb4
                      · rename_i h6; rw [hb6, h6]
                      · cases Result.ok_injective hb4
                    · obtain ⟨b6, -, hb4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb4
                      split at hb4
                      · obtain ⟨b7, hb7, hb4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb4
                        split at hb4
                        · rename_i h7; rw [hb7, h7]
                        · cases Result.ok_injective hb4
                      · cases Result.ok_injective hb4
        obtain ⟨rfl, rfl, hrise⟩ := hst
        refine ⟨s0, fun hok2 => ?_⟩
        refine ⟨by simp [hv', hlv, hi2v], by dsimp only; omega, fun k hvk hwk => ?_⟩
        have hk1 : k < vals.val.length + 1 := by simpa [hv'] using hvk
        by_cases hki : k < vals.val.length
        · have ek : vals1.val[k] = vals.val[k] := by
            simp only [hv']; exact List.getElem_append_left hki
          rw [ek]
          exact (hall k hki hwk).mono (a := (arC, stC)) (b := (ar3, st3)) s12.1
        · have hk : k = i.val := by omega
          subst hk
          have ek : vals1.val[i.val] = v := by
            simp only [hv']; rw [List.getElem_append_right (by omega)]; simp [hlv]
          rw [ek]
          exact heapCheck_of_rises s0.1.2.2.2.2.2 (hrise hok2)
      · rw [if_neg hok] at hb; exact absurd (Result.ok_injective hb) (by simp)
    · rw [if_neg hlt] at hb; exact absurd (Result.ok_injective hb) (by simp)

open BeamcProofs.CertCheck.ApplyWrites in
open BeamcProofs.Ssa (sidx_ok push_ok) in
open BeamcProofs.CertCheck.RegFile (reg_set_spec) in
/-- **Loop 1 keeps a held register held** (a register write replaces its node, others keep theirs). -/
theorem loop1_holder {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    (hs : Sorted st1.regs.val)
    (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs true 0#usize = ok st2) {r : Nat}
    (hx : ∃ y, RegHolds st1 r y) : ∃ y, RegHolds st2 r y := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => Sorted x.1.regs.val ∧ ∃ y, RegHolds x.1 r y)
    (fun st => ∃ y, RegHolds st r y) ?cont ?done _ _ ⟨hs, hx⟩ h
  case done =>
    rintro ⟨st, i⟩ y ⟨-, hinv⟩ hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact hinv
    · ok_inj hb; subst hb; exact hinv
  case cont =>
    rintro ⟨st, i⟩ x' ⟨hsrt, y, hy⟩ hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨w, hw, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨st3, hst3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        obtain ⟨i2, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
        subst hb
        cases hloc : w.loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨srt', -, iff⟩ := reg_set_spec hsrt hst3
          refine ⟨srt', ?_⟩
          by_cases hr : r = rr.val
          · exact ⟨x.val, (iff r x.val).mpr (.inl ⟨hr, rfl⟩)⟩
          · exact ⟨y, (iff r y).mpr (.inr ⟨hr, hy⟩)⟩
        | Mem an wd =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨m, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          exact ⟨hsrt, y, hy⟩
        | Flags =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          exact ⟨hsrt, y, hy⟩
      · ok_inj hb
    · ok_inj hb

open BeamcProofs.CertCheck.ApplyWrites in
/-- **An accepted `apply_writes` keeps `HeapRegFrom`**: the heap register's node after it is the last
write of it (which passed `heap_bump_ok`) or, with no such write, its node before. -/
theorem applyWrites_heapRegFrom (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} (ba : Below (ar, st)) (no : ar'.overflow = false)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar'))
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (hH : HeapRegFrom ar st) :
    HeapRegFrom ar' st' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  have hc := loop0_heapCheck R h0
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost hc
  obtain ⟨hlv, hla, -, -⟩ := hpost rfl
  obtain ⟨-, hchk⟩ := hc rfl
  have b1 : Below (ar', st1) := below_of ba s01 no
  have hH1 : HeapRegFrom ar' st1 := heapRegFrom_step s01.1 b1.1 hH
  obtain ⟨-, ⟨-, rs⟩, srt2, -, hreg2, -⟩ := loop1_spec b1.1 hlv hla h1
  have e0 : st'.heap0 = st1.heap0 := rs.2.2.2.2.2.1
  have er : st'.room = st1.room := rs.2.2.2.2.2.2.1
  have eh : st'.heap_reg = st1.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
  have rs0 : RegionSame st st1 := s01.1.2.2.2.2.2
  obtain ⟨r0, r1, hh⟩ := hH1
  refine ⟨by rw [er]; exact r0, by rw [er]; exact r1, fun h0' hr hreg => ?_⟩
  rw [e0] at h0' ⊢; rw [er] at hr ⊢; rw [eh] at hreg ⊢
  obtain ⟨hex, hall⟩ := hh h0' hr hreg
  refine ⟨loop1_holder b1.1 h1 hex, fun x hx => ?_⟩
  rcases hreg2 _ _ hx with ⟨k, hk, ⟨-, hkw, rk, hrk, hrv, -⟩, hxv⟩ | ⟨-, hx1⟩
  · have hxk : x = vals.val[k] := UScalar.eq_of_val_eq hxv
    have hrk' : rk = st.heap_reg := by
      have : st1.heap_reg = st.heap_reg := rs0.2.2.2.2.2.2.2.2.2.2.2.1
      exact UScalar.eq_of_val_eq (by rw [hrv, this])
    have e0' : st1.heap0 = st.heap0 := rs0.2.2.2.2.2.1
    have er' : st1.room = st.room := rs0.2.2.2.2.2.2.1
    have eh' : st1.heap_reg = st.heap_reg := rs0.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, kv, hb, k0, k1, cur, kc, hcur, hbc, -, -, h8⟩ :=
      hchk k hk hkw rk hrk (by rw [← eh']; exact hreg) hrk'
    refine .inr ⟨kv, by rw [hxk, e0']; exact hb, k0, by rw [er']; exact k1, ?_⟩
    have hc8 : kc.val % 8 = 0 := by
      rw [← e0'] at hbc
      rcases hall cur (by rw [eh']; exact hcur) with rfl | ⟨k', hk', -, -, k8⟩
      · rw [base_off_self wf hbc]; rfl
      · rw [hk'] at hbc
        have e := Result.ok_injective hbc
        simp only [Prod.mk.injEq, true_and] at e
        rw [← e]; exact k8
    omega
  · exact hall x hx1

/-! ## The other steps -/

/-- `new_epoch` clears the allocation base and the room and keeps the registers and the heap
register's name. -/
theorem newEpoch_shape {st st' : MState} (h : certcheck_mach.new_epoch st = ok st') :
    st'.heap0 = ssa_sym.sym.NONE ∧ st'.room = 0#i64 ∧ st'.heap_reg = st.heap_reg ∧
      st'.regs = st.regs := by
  unfold certcheck_mach.new_epoch at h
  peel_bind h
  peel_bind h
  ok_inj h
  rw [← h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An epoch without an allocation base and an empty room. -/
theorem heapRegFrom_empty {ar : Arena} {st : MState} (h0 : st.heap0 = ssa_sym.sym.NONE)
    (hr : st.room = 0#i64) : HeapRegFrom ar st :=
  heapRegFrom_noHeap0 h0 (by rw [hr]; decide) (by rw [hr]; decide)

open BeamcProofs.CertCheck.ApplyWrites in
/-- An accepted `apply_writes` keeps the region fields (`RegionSame`). -/
theorem applyWrites_regionSame (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} (ba : Below (ar, st)) (no : ar'.overflow = false)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) : RegionSame st st' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨s01, hpost⟩ := loop0_spec R ba h0
  dsimp only at s01 hpost
  obtain ⟨hlv, hla, -, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := below_of ba s01 no
  obtain ⟨-, hep, -⟩ := loop1_spec b1.1 hlv hla h1
  exact s01.1.2.2.2.2.2.trans hep.2

/-- **An accepted collection keeps `HeapRegFrom`** (its opening sets the heap register's node as
`heap0`, or the epoch has no base) and the heap register's name. -/
theorem applyGc_heapRegFrom (R : BeamcProofs.SsaSym.W.Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (srt : Sorted stF.regs.val) : HeapRegFrom arF stF ∧ stF.heap_reg = st.heap_reg := by
  obtain ⟨saved, ar1, st1, ar2, st2, sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, -, ch, -, -, -, -,
    -, -, -, -, -, -, -, -, hfin⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  have eh1 : st1.heap_reg = st.heap_reg := ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hst2
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, hold, rfl⟩
  · exact ⟨heapRegFrom_empty rfl rfl, eh1⟩
  · have e4 : st4.heap_reg = st1.heap_reg :=
      (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨heapRegFrom_open srt (by rw [e4]; exact hold), ?_⟩
    show st4.heap_reg = _
    rw [e4, eh1]

private theorem name_known_hr {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    (h : certcheck_mach.name_known ar st = ok st') :
    st'.heap_reg = st.heap_reg := by
  unfold certcheck_mach.name_known at h
  obtain ⟨known, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  unfold certcheck_mach.name_known_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : certcheck_mach.MState × Std.Usize => s.1.heap_reg = st.heap_reg)
    (fun r : certcheck_mach.MState => r.heap_reg = st.heap_reg)
    ?_ ?_ _ _ rfl h
  · rintro ⟨s, i⟩ y' hs step
    unfold certcheck_mach.name_known_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨w, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨v, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      cases e
      exact hs
    · have e := Result.ok_injective step
      cases e
  · rintro ⟨s, i⟩ y' hs step
    unfold certcheck_mach.name_known_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨w, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨v, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      cases e
      exact hs

/-- **An accepted barrier finish**: no allocation base, an empty room, the heap register's name
kept. -/
theorem finishBarrier_heapRegFrom (R : BeamcProofs.SsaSym.W.Reads)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st st' : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur')) :
    HeapRegFrom ar' st' ∧ st'.heap_reg = st.heap_reg := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h
  peel_bind h as stp
  try dsimp only at h
  peel_bind h as bw
  change (if bw = true then _ else _) = _ at h
  split at h
  swap
  · ok_inj h <;> simp_all
  peel_bind h as ⟨ws, k, ok1⟩
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · change (if k = Slice.len results then _ else _) = _ at h
    split at h
    · peel_bind h as ⟨o, ar1, st1⟩ with hbg
      cases o with
      | none => first | simp_all | (ok_inj h <;> simp_all) | simp at h
      | some c =>
        try simp only at h
        peel_bind h as nc
        peel_bind h as st2a with hnk
        have hnk_hr : st2a.heap_reg = st1.heap_reg := by
          split at hnk
          · exact name_known_hr hnk
          · rw [← Result.ok_injective hnk]
        peel_bind h as st2 with hne
        peel_bind h
        peel_bind h
        peel_bind h as ⟨ar2, st3⟩ with hl2
        peel_bind h
        ok_inj h
        obtain ⟨-, -, rfl, -⟩ := h
        obtain ⟨n0, nr, nh, -⟩ := newEpoch_shape hne
        have sa := finishBarrierLoop2_sameAlloc hl2
        have hb1 : st1.heap_reg = st.heap_reg := by
          unfold certcheck_mach.barrier_gc_step at hbg
          generalize stp.kind = sk at hbg
          cases sk with
          | Barrier op imm args roots =>
            try dsimp only at hbg
            obtain ⟨b, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
            split at hbg
            · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
              split at hbg
              swap
              · have e := Result.ok_injective hbg
                simp only [Prod.mk.injEq] at e
                obtain ⟨-, -, rfl⟩ := e
                rfl
              obtain ⟨sv, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
              rcases BeamcProofs.CertCheck.ApplyGcSpec.gc_boundary_spec
                  (lits := ⟨alloc.vec.Vec.new _⟩) R hbg with
                ⟨-, -, rfl⟩ | ⟨-, -, arA, stA, -, v, T, G, Z, Mv, Pa, C, rfl, -, ch, -⟩
              · rfl
              · exact ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · obtain ⟨b1, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
              split at hbg
              · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
                have e := Result.ok_injective hbg
                simp only [Prod.mk.injEq] at e
                obtain ⟨-, -, rfl⟩ := e
                rfl
              · have e := Result.ok_injective hbg
                simp only [Prod.mk.injEq] at e
                obtain ⟨-, -, rfl⟩ := e
                rfl
          | _ =>
            try dsimp only at hbg
            have e := Result.ok_injective hbg
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, -, rfl⟩ := e
            rfl
        refine ⟨heapRegFrom_empty (show st3.heap0 = _ by rw [sa.1]; exact n0)
          (show st3.room = _ by rw [sa.2.1]; exact nr), ?_⟩
        show st3.heap_reg = _
        rw [sa.2.2]
        show st2.heap_reg = _
        rw [nh, hnk_hr, hb1]
    · ok_inj h <;> simp_all
  · ok_inj h <;> simp_all


/-- Loop 1 of `apply_writes` keeps the heap register's name (no sortedness needed). -/
theorem loop1_heapReg {st1 st2 : MState} {ws : Slice SegWrite} {vals addrs : alloc.vec.Vec U32}
    {ok1 : Bool} (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 0#usize = ok st2) :
    st2.heap_reg = st1.heap_reg := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : MState × Usize => x.1.heap_reg = st1.heap_reg)
    (fun st => st.heap_reg = st1.heap_reg) ?cont ?done _ _ rfl h
  case done =>
    rintro ⟨st, i⟩ y hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact hinv
    · ok_inj hb; subst hb; exact hinv
  case cont =>
    rintro ⟨st, i⟩ x' hinv hb
    unfold certcheck_mach.apply_writes_loop1.body at hb
    dsimp only at hb
    split at hb
    · split at hb
      · obtain ⟨w, -, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨st3, hst3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        obtain ⟨i2, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        ok_inj hb
        subst hb
        show st3.heap_reg = _
        rw [← hinv]
        cases hloc : w.loc with
        | Reg rr =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨x, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          exact (regSet_sameAlloc hst3).2.2
        | Mem an wd =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          obtain ⟨m, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          rfl
        | Flags =>
          rw [hloc] at hst3
          simp only at hst3
          obtain ⟨_, -, hst3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hst3
          ok_inj hst3
          subst hst3
          rfl
      · ok_inj hb
    · ok_inj hb

open BeamcProofs.CertCheck.ApplyWrites in
/-- `apply_writes` keeps the heap register's name. -/
theorem applyWrites_heapReg (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} {b : Bool} (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) :
    st'.heap_reg = st.heap_reg := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  have e1 : st1.heap_reg = st.heap_reg := (loop0_sstep R h0).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact (loop1_heapReg h1).trans e1

set_option maxHeartbeats 3000000 in
/-- **One walk iteration keeps `HeapRegFrom`** and the heap register's name (a collection by
`applyGc_heapRegFrom`; `B_BIFCMP`'s `new_epoch` empties the room; every other step moves along
`Step` and `apply_writes`). `srt'` is the sorted table after the step (`Below`, from `CohAt`). -/
theorem iter_heapRegFrom (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32) {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp) (ba : Below (ar, st))
    (fa : BeamcProofs.CertCheck.Walk.Facts ar') (srt' : Sorted st'.regs.val)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) (hH : HeapRegFrom ar st) :
    HeapRegFrom ar' st' ∧ st'.heap_reg = st.heap_reg := by
  have no' : ar'.overflow = false := fa.2.2.1
  have noOf : ∀ {a : Arena}, (a.overflow = true → ar'.overflow = true) → a.overflow = false := by
    intro a hg
    cases ho : a.overflow
    · rfl
    · rw [hg ho] at no'; cases no'
  have viaStep : ∀ {a : Arena} {t : MState}, Step (ar, st) (a, t) → a = ar' → t = st' →
      HeapRegFrom ar' st' ∧ st'.heap_reg = st.heap_reg := by
    intro a t hs ea et
    subst ea et
    exact ⟨heapRegFrom_step hs srt' hH, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  by_cases hgc : ∃ k ro ke rm, stp.kind = .Gc k ro ke rm
  · obtain ⟨k, ro, ke, rm, hk⟩ := hgc
    exact applyGc_heapRegFrom R
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h hstp nobad hk) srt'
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
  have viaWrites : ∀ {ws : Slice SegWrite}, certcheck_mach.apply_writes ar st ws = ok (true, ar', st') →
      HeapRegFrom ar' st' ∧ st'.heap_reg = st.heap_reg := fun hw =>
    ⟨applyWrites_heapRegFrom R ba no' fa.1 hw hH,
      (applyWrites_regionSame R ba no' hw).2.2.2.2.2.2.2.2.2.2.2.1⟩
  split at h
  case h_1 hk =>
    -- Float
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
        obtain ⟨e1, e2, -, -, -⟩ := e
        exact viaStep (substS R hs).1.1 e1 e2
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          have s1 := (substS R hs).1
          have b1 : Below (ar1, st1) :=
            BeamcProofs.CertCheck.ApplyWrites.below_of ba s1 (noOf (fun ho => (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw).2 ho))
          have hH1 : HeapRegFrom ar1 st1 := heapRegFrom_step s1.1 b1.1 hH
          exact ⟨applyWrites_heapRegFrom R b1 no' fa.1 hw hH1,
            ((applyWrites_regionSame R b1 no' hw).2.2.2.2.2.2.2.2.2.2.2.1).trans
              (s1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
        · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact viaWrites hw
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_2 hk =>
    -- Stutter
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact viaWrites hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_3 op imm args hk =>
    -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP`: the writes, then `new_epoch`
      obtain ⟨⟨a, ar0, st0⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hb, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
      obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have hnk_hr : st2a.heap_reg = st1.heap_reg := by
          have := name_known_hr hnk
          exact this
        obtain ⟨st2, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        obtain ⟨n0, nr, nh, -⟩ := newEpoch_shape hne
        have s0 := (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1
        refine ⟨heapRegFrom_empty n0 nr, ?_⟩
        show st2.heap_reg = _
        rw [nh, hnk_hr]
        show st1.heap_reg = _
        rw [applyWrites_heapReg R hw]
        exact s0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2
  case h_4 k ro ke rm hk =>
    exact (hgc ⟨k, ro, ke, rm, by first | exact hk | simpa using hk⟩).elim
  case h_5 cond th el hk =>
    -- Branch
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    obtain ⟨e21, t, z, tm, crb, rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
    subst e21
    have s1 := (substS R hs).1.1
    have hH1 : HeapRegFrom ar' st1 := heapRegFrom_step s1 srt' hH
    exact ⟨hH1, s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  case h_6 hk =>
    -- Join
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact viaWrites hw
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  case h_7 hk =>
    -- End
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    exact viaStep (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1 e1 e2

open BeamcProofs.CertCheck.RegFile (reg_get_spec) in
/-- **`YOUNG-BELOW-HEAP0`, both halves, at the src walk's start** (`CutInv.SrcStart`): `path` reads
the heap register `hreg` at the tgt walk's end `st3` (`heap`) and hands the src walk `heap0` when
`room > 0`; then `youngLo ≤ ρ heap0 ≤ ρ heap` (LV's / R3's `W-ALLOC-SOUND` exit shape, `y` the
machine's `youngLo.toNat`). The end state carries `AllocAbove`, `HeapRegFrom` and `heap_reg = hreg`;
`AllocAbove` keeps the zone below 2^64. -/
theorem youngBelow_heap_srcStart {hreg : U32} {ar5 ar6 : Arena} {st3 st4 st5 : MState}
    {heap heap0 : U32} {Zn : Zones} {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {y : Nat}
    (hget : (if hreg = ssa_sym.sym.NONE then Result.ok (ar5, st3, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar5 st3 hreg
        Result.ok (ar8, st5, i8)) = Result.ok (ar6, st4, heap))
    (hh0 : (if hreg = ssa_sym.sym.NONE then Result.ok (st4, ssa_sym.sym.NONE)
      else do
        let i7 ← if st4.room <= 0#i64 then Result.ok ssa_sym.sym.NONE else Result.ok st4.heap0
        Result.ok (st4, i7)) = Result.ok (st5, heap0))
    (pv : PathVal (wArena ar5) E ρ) (hR : RegionFacts Zn E ρ st3) (hA : AllocAbove Zn y st3)
    (hH : HeapRegFrom ar5 st3) (srt : Sorted st3.regs.val) (hhr : st3.heap_reg = hreg)
    (hne : heap0 ≠ ssa_sym.sym.NONE) :
    y ≤ (ρ heap0.val).toNat ∧ (ρ heap0.val).toNat ≤ (ρ heap.val).toNat := by
  refine ⟨youngBelow_srcStart hget hh0 hR hA hne, ?_⟩
  by_cases hn : hreg = ssa_sym.sym.NONE
  · rw [if_pos hn] at hh0
    ok_inj hh0
    exact absurd hh0.2.symm hne
  rw [if_neg hn] at hget hh0
  peel_bind hget as ⟨i8, ar8, st6⟩ with hg
  have eg := Result.ok_injective hget
  simp only [Prod.mk.injEq] at eg
  obtain ⟨h6, h4, h8⟩ := eg
  subst h6 h4 h8
  obtain ⟨-, hcase⟩ := reg_get_spec srt hg
  by_cases hr0 : st6.room <= 0#i64
  · rw [ite_cond_eq_true _ _ (eq_true hr0)] at hh0
    simp only [bind_ok] at hh0
    ok_inj hh0
    exact absurd hh0.2.symm hne
  rw [if_neg hr0] at hh0
  simp only [bind_ok] at hh0
  ok_inj hh0
  obtain ⟨-, rfl⟩ := hh0
  rcases hcase with ⟨-, rfl, hold⟩ | hcase
  · have hpos : st6.room > 0#i64 := by
      have : ¬ (st6.room.val ≤ (0#i64 : I64).val) := hr0
      show (0#i64 : I64).val < st6.room.val
      omega
    have hreg' : st6.heap_reg ≠ ssa_sym.sym.NONE := by rw [hhr]; exact hn
    rw [← hhr] at hold
    exact heap0_le_of_heapRegFrom pv hR hA hH hne hpos hreg' hold
  · exfalso
    have hno := hcase.2.1
    have e0 : st6.heap0 = st3.heap0 := by
      have := congrArg certcheck_mach.MState.heap0 hcase.2.2.1; simpa using this
    have er : st6.room = st3.room := by
      have := congrArg certcheck_mach.MState.room hcase.2.2.1; simpa using this
    have hpos : st3.room > 0#i64 := by
      have : ¬ (st6.room.val ≤ (0#i64 : I64).val) := hr0
      rw [er] at this
      show (0#i64 : I64).val < st3.room.val
      omega
    obtain ⟨⟨y0, hy0⟩, -⟩ := hH.2.2 (by rw [← e0]; exact hne) hpos (by rw [hhr]; exact hn)
    exact hno ⟨y0, by rw [← hhr]; exact hy0⟩

end BeamcProofs.CertCheck.YoungBelowHeap0
