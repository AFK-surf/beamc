import BeamcProofs.CertCheck.LiveRebuild
import BeamcProofs.CertCheck.LoopSamples
import BeamcProofs.CertCheck.Eval
import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.CertCheck.Walk
import BeamcProofs.Opt.Interf.Base

/-!
# `arena_facts_ok` is sound (LV, RULES `ARENA-CHILDREN-BELOW`; P1 ruling 12-16 04:10)

`certcheck_mach::arena_facts_ok` runs once in the `check_mach` verdict, on the final arena of the
run. When it accepts, the arena is well formed in the sense the walk lemmas need:

* `Arena.WF (wArena ar)`: every operand a word node reads is an earlier node. The check requires,
  per node, every child slot that is not `NONE` to be below the node, and the slots the node's word
  shape reads (`kids_needed`) not to be `NONE`;
* `FreshUnique (wArena ar)`: two `Fresh` nodes have different keys (a bitmap over the keys);
* the arena has at most `MAX_NODES` nodes.

(`overflow = false` is not this check's: `check_mach` rejects an overflowed arena on its own.)
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ArenaFactsOk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Extend (FreshUnique)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A child slot `j` of a node at index `i` passed the check. -/
def SlotOk (i : Nat) (k : Array Std.U32 3#usize) (need : Std.U32) (j : Std.Usize) : Prop :=
  ∀ x, k.val[j.val]? = some x →
    (x = ssa_sym.sym.NONE → j.val < 2 → ∀ i2, need >>> j = ok i2 → (i2 &&& 1#u32) ≠ 1#u32) ∧
    (x ≠ ssa_sym.sym.NONE → x.val < i)

theorem cast_u32_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

theorem array_read {α : Type} {items : Array α 3#usize} {index : Usize} {value : α}
    (inside : index.val < 3) (read : Array.index_usize items index = ok value) :
    items.val[index.val]? = some value := by
  have bounded : index.val < items.val.length := by simpa using inside
  have spec := Array.index_usize_spec items index bounded
  rw [read, WP.spec_ok] at spec
  rw [List.getElem?_eq_getElem bounded, ← spec]

/-- **The child check of one node** (`arena_facts_ok`'s inner loop): accepted, every slot passed. -/
theorem inner_sound {ok1 : Bool} {i : Std.Usize} {k : Array Std.U32 3#usize} {need : Std.U32}
    (h : certcheck_mach.arena_facts_ok_loop0_loop0 ok1 i k need 0#usize = ok true) :
    ok1 = true ∧ ∀ j : Std.Usize, j.val < 3 → SlotOk i.val k need j := by
  unfold certcheck_mach.arena_facts_ok_loop0_loop0 at h
  refine loop_success _
    (fun s => s.1 = true → ok1 = true ∧ ∀ j : Std.Usize, j.val < s.2.val → SlotOk i.val k need j)
    (fun y => y = true → ok1 = true ∧ ∀ j : Std.Usize, j.val < 3 → SlotOk i.val k need j)
    ?_ ?_ _ _ (fun e => ⟨e, fun j hj => by simp at hj⟩) h rfl
  · rintro ⟨okc, j⟩ ⟨ok2, j'⟩ inv step
    unfold certcheck_mach.arena_facts_ok_loop0_loop0.body at step
    dsimp only at step inv ⊢
    split at step
    · rename_i hj3
      obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      have hk := array_read (by scalar_tac) hi1
      obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, hj1, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have j1v : j1.val = j.val + 1 := by
        have := UScalar.add_equiv j 1#usize; rw [hj1] at this; simp at this; omega
      -- `o = true` forces the slot's check and the earlier state
      have slot : o = true → okc = true ∧ SlotOk i.val k need j := by
        intro ho'
        subst ho'
        split at ho
        · rename_i hn
          split at ho
          · rename_i hj2
            obtain ⟨i2, hi2, ho⟩ := (bind_eq_ok _ _ _).mp ho
            obtain ⟨i3, hi3, ho⟩ := (bind_eq_ok _ _ _).mp ho
            split at ho
            · cases Result.ok_injective ho
            · rename_i hne
              have hokc := Result.ok_injective ho
              refine ⟨hokc, fun x hx => ?_⟩
              rw [hk] at hx
              obtain rfl := Option.some.inj hx
              refine ⟨fun _ _ i2' h2 => ?_, fun hx' => absurd hn hx'⟩
              rw [hi2] at h2
              obtain rfl := Result.ok_injective h2
              have : i3 = (i2 &&& 1#u32) := (Result.ok_injective hi3).symm
              rw [← this]; exact hne
          · rename_i hj2
            have hokc := Result.ok_injective ho
            refine ⟨hokc, fun x hx => ?_⟩
            rw [hk] at hx
            obtain rfl := Option.some.inj hx
            exact ⟨fun _ h2 => absurd h2 hj2, fun hx' => absurd hn hx'⟩
        · rename_i hn
          obtain ⟨i2, hi2, ho⟩ := (bind_eq_ok _ _ _).mp ho
          split at ho
          · cases Result.ok_injective ho
          · rename_i hge
            have hokc := Result.ok_injective ho
            refine ⟨hokc, fun x hx => ?_⟩
            rw [hk] at hx
            obtain rfl := Option.some.inj hx
            refine ⟨fun h => absurd h hn, fun _ => ?_⟩
            have hc : i2.val = i1.val := by
              have := (Result.ok_injective hi2).symm
              rw [this]; exact cast_u32_usize _
            first | scalar_tac | (simp only [ge_iff_le, UScalar.le_equiv, not_le] at hge; omega)
      intro ho'
      obtain ⟨hokc, hs⟩ := slot ho'
      obtain ⟨h1, hprev⟩ := inv hokc
      refine ⟨h1, fun jj hjj => ?_⟩
      rw [j1v] at hjj
      by_cases e : jj.val < j.val
      · exact hprev jj e
      · have : jj = j := by scalar_tac
        subst this; exact hs
    · simp at step
  · rintro ⟨okc, j⟩ y inv step
    unfold certcheck_mach.arena_facts_ok_loop0_loop0.body at step
    dsimp only at step inv
    split at step
    · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hj3
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro hy
      obtain ⟨h1, hprev⟩ := inv hy
      exact ⟨h1, fun jj hjj => hprev jj (by scalar_tac)⟩

/-- A slot the node's word shape needs (bit `j` of `need`) is a real earlier node. -/
theorem needed_below {i : Nat} {k : Array Std.U32 3#usize} {need : Std.U32} {j : Std.Usize}
    {x : Std.U32} (s : SlotOk i k need j) (hx : k.val[j.val]? = some x) (hj : j.val < 2)
    (bit : ∃ i2, need >>> j = ok i2 ∧ (i2 &&& 1#u32) = 1#u32) : x.val < i := by
  obtain ⟨n, z⟩ := s x hx
  by_cases e : x = ssa_sym.sym.NONE
  · obtain ⟨i2, h2, h1⟩ := bit
    exact absurd h1 (n e hj i2 h2)
  · exact z e

/-- `Arena.WF`'s condition at one node, and `ValKids`'s at a value node. -/
def WFNode (i : Nat) (n : WNode) : Prop :=
  match n with
  | .Add a b | .Sub a b | .And a b | .Or a b | .Xor a b | .Mul a b | .SetCC _ a b
  | .Opaque _ a b => u a < i ∧ u b < i
  | .Shift _ a _ | .Load a _ | .InMem a _ => u a < i
  -- the value nodes (`Walk.ValKids`)
  | .Op o a b => (a ≠ ssa_sym.sym.NONE → a.val < i) ∧ (b ≠ ssa_sym.sym.NONE → b.val < i) ∧
      (o.val = 14 → b ≠ ssa_sym.sym.NONE) ∧ (o.val ≠ 14 → a ≠ ssa_sym.sym.NONE)
  | .Fails _ a b => (a ≠ ssa_sym.sym.NONE → a.val < i) ∧ (b ≠ ssa_sym.sym.NONE → b.val < i) ∧
      a ≠ ssa_sym.sym.NONE
  | _ => True

theorem wf_of (ar : WArena) (h : ∀ i n, ar[i]? = some n → WFNode i n) : Arena.WF ar := by
  intro i n hn
  have := h i n hn
  cases n <;> first | exact this | trivial

theorem bit3_0 : ∃ i2, (3#u32 >>> (0#usize)) = ok i2 ∧ (i2 &&& 1#u32) = 1#u32 :=
  ⟨3#u32, by first | rfl | decide | (simp; rfl), by first | rfl | decide⟩
theorem bit3_1 : ∃ i2, (3#u32 >>> (1#usize)) = ok i2 ∧ (i2 &&& 1#u32) = 1#u32 :=
  ⟨1#u32, by first | rfl | decide | (simp; rfl), by first | rfl | decide⟩
theorem bit1_0 : ∃ i2, (1#u32 >>> (0#usize)) = ok i2 ∧ (i2 &&& 1#u32) = 1#u32 :=
  ⟨1#u32, by first | rfl | decide | (simp; rfl), by first | rfl | decide⟩

theorem bit1_0' : ∃ i2, (2#u32 >>> (1#usize)) = ok i2 ∧ (i2 &&& 1#u32) = 1#u32 :=
  ⟨1#u32, by first | rfl | decide | (simp; rfl), by first | rfl | decide⟩

/-- Both of the first two slots, required (`need = 3`). -/
theorem two_below {i : Nat} {a b c : Std.U32}
    (s : ∀ j : Std.Usize, j.val < 3 → SlotOk i (Array.make 3#usize [a, b, c]) 3#u32 j) :
    u a < i ∧ u b < i :=
  ⟨needed_below (s 0#usize (by simp)) (by rfl) (by simp) bit3_0,
   needed_below (s 1#usize (by simp)) (by rfl) (by simp) bit3_1⟩

/-- The first slot, required (`need` with bit 0). -/
theorem one_below {i : Nat} {a b c : Std.U32} {need : Std.U32}
    (bit : ∃ i2, need >>> (0#usize) = ok i2 ∧ (i2 &&& 1#u32) = 1#u32)
    (s : ∀ j : Std.Usize, j.val < 3 → SlotOk i (Array.make 3#usize [a, b, c]) need j) :
    u a < i :=
  needed_below (s 0#usize (by simp)) (by rfl) (by simp) bit

set_option maxHeartbeats 1000000 in
/-- **One node passing the child check meets `Arena.WF`'s condition.** -/
theorem node_wf {n : BeamcCore.Opt.ssa_sym.sym.Node} {i : Nat} {k : Array Std.U32 3#usize}
    {need : Std.U32} (hk : certcheck_mach.children n = ok k)
    (hn : certcheck_mach.kids_needed n = ok need)
    (s : ∀ j : Std.Usize, j.val < 3 → SlotOk i k need j) : WFNode i (ofExtractedLeaf n) := by
  cases n
  case Opaque kk a b =>
    unfold certcheck_mach.kids_needed at hn
    obtain ⟨o, ho, hn⟩ := (bind_eq_ok _ _ _).mp hn
    have dec := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
    unfold certcheck_mach.children at hk
    cases o with
    | none =>
      simp only at hn
      obtain rfl := (Result.ok_injective hn).symm
      obtain rfl := (Result.ok_injective hk).symm
      simp only [ofExtractedLeaf, dec, Option.map, Option.getD, ofExtracted, WFNode]
      exact two_below s
    | some l =>
      cases l with
      | Reg r => simp [ofExtractedLeaf, dec, BeamcProofs.CertCheck.LeafDecode.leafW, WFNode]
      | Flags => simp [ofExtractedLeaf, dec, BeamcProofs.CertCheck.LeafDecode.leafW, WFNode]
      | Mem a' w =>
        simp only at hn
        obtain rfl := (Result.ok_injective hn).symm
        have hk' := BeamcProofs.CertCheck.LiveRebuild.mem_children dec
        unfold certcheck_mach.children at hk'
        rw [hk] at hk'
        obtain rfl := Result.ok_injective hk'
        simp only [ofExtractedLeaf, dec, Option.map, Option.getD,
          BeamcProofs.CertCheck.LeafDecode.leafW, WFNode]
        exact one_below bit1_0 s
  case Op o a b =>
    unfold certcheck_mach.children at hk
    obtain rfl := (Result.ok_injective hk).symm
    have ha := s 0#usize (by simp) a (by rfl)
    have hb := s 1#usize (by simp) b (by rfl)
    unfold certcheck_mach.kids_needed at hn
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, WFNode]
    refine ⟨ha.2, hb.2, fun ho e => ?_, fun ho e => ?_⟩
    · have ho' : o = ssa_sym.ssa.OP_MAKE_TUPLE :=
        UScalar.eq_of_val_eq (by rw [ho]; simp [ssa_sym.ssa.OP_MAKE_TUPLE])
      simp only [ho', if_true] at hn
      obtain rfl := (Result.ok_injective hn).symm
      obtain ⟨i2, h2, h1⟩ := bit1_0'
      exact hb.1 e (by simp) i2 h2 h1
    · have ho' : ¬ o = ssa_sym.ssa.OP_MAKE_TUPLE := by
        intro e'; apply ho; rw [e']; simp [ssa_sym.ssa.OP_MAKE_TUPLE]
      simp only [ho', if_false] at hn
      obtain rfl := (Result.ok_injective hn).symm
      obtain ⟨i2, h2, h1⟩ := bit1_0
      exact ha.1 e (by simp) i2 h2 h1
  case Fails o a b =>
    unfold certcheck_mach.children at hk
    obtain rfl := (Result.ok_injective hk).symm
    have ha := s 0#usize (by simp) a (by rfl)
    have hb := s 1#usize (by simp) b (by rfl)
    unfold certcheck_mach.kids_needed at hn
    obtain rfl := (Result.ok_injective hn).symm
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, WFNode]
    refine ⟨ha.2, hb.2, fun e => ?_⟩
    obtain ⟨i2, h2, h1⟩ := bit1_0
    exact ha.1 e (by simp) i2 h2 h1
  all_goals
    unfold certcheck_mach.kids_needed at hn
    unfold certcheck_mach.children at hk
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, WFNode]
    try trivial
  all_goals
    obtain rfl := (Result.ok_injective hn).symm
    obtain rfl := (Result.ok_injective hk).symm
    first
      | exact two_below s
      | exact one_below bit1_0 s

open BeamcCore.Opt.InterfProofs (spec_iff_ok bit mask_spec bit_or bit_and bit_zero wordAt wordAt_set eq_iff_div_mod)

/-- Key `key`'s bit in the bitmap `bits`. -/
def Bset (bits : List Std.U64) (key : Nat) : Prop := bit (wordAt bits (key / 64)) (key % 64) = true

theorem vec_index_mut_get {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, ?_, fun y => ?_⟩
  · rw [← Result.ok_injective h]
  · rw [← Result.ok_injective h]; simp

theorem wordAt_get {l : List Std.U64} {q : Nat} (h : q < l.length) : wordAt l q = l[q] := by
  simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ofExtractedLeaf_fresh {m : BeamcCore.Opt.ssa_sym.sym.Node} {key : Std.U32}
    (h : ofExtractedLeaf m = .Fresh key) : m = .Fresh key := by
  cases m <;> simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted] at h <;>
    first
    | (cases h; rfl)
    | (cases h; done)
    | (split_ifs at h <;> simp at h)
    | simp at h

/-- What the outer loop has established for the nodes below `i1`. -/
def Done (v : List BeamcCore.Opt.ssa_sym.sym.Node) (bits : List Std.U64) (i1 : Nat) : Prop :=
  (∀ j < i1, ∀ n, v[j]? = some n → WFNode j (ofExtractedLeaf n)) ∧
  (∀ j < i1, ∀ key : Std.U32, v[j]? = some (.Fresh key) → Bset bits key.val) ∧
  (∀ j1 j2 (key : Std.U32), j1 < i1 → j2 < i1 → v[j1]? = some (.Fresh key) →
    v[j2]? = some (.Fresh key) → j1 = j2)

set_option maxHeartbeats 3000000 in
/-- **The outer loop**: accepted, every node passed (from the empty bitmap). -/
theorem outer_sound {v : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {len : Std.Usize}
    {bits : alloc.vec.Vec Std.U64} {y : Bool}
    (hlen : len.val = v.val.length) (hbits : bits.val.length = 16385)
    (h : certcheck_mach.arena_facts_ok_loop0 1048576#usize v len bits true 0#usize = ok y) :
    y = true → ∃ bits' : List Std.U64, Done v.val bits' v.val.length := by
  unfold certcheck_mach.arena_facts_ok_loop0 at h
  refine loop_success _
    (fun st => st.1.val.length = 16385 ∧ st.2.2.val ≤ len.val ∧ (st.2.1 = true → Done v.val st.1.val st.2.2.val))
    (fun y => y = true → ∃ bits' : List Std.U64, Done v.val bits' v.val.length)
    ?_ ?_ _ _ ⟨hbits, by simp, fun _ => ⟨fun j hj => by simp at hj, fun j hj => by simp at hj,
      fun j1 j2 _ hj1 => by simp at hj1⟩⟩ h
  · rintro ⟨bs, okc, i1⟩ ⟨bs', ok', i1'⟩ ⟨hbl, hle, inv⟩ step
    unfold certcheck_mach.arena_facts_ok_loop0.body at step
    dsimp only at step inv hle hbl ⊢
    split at step
    · rename_i hlt
      split at step
      · rename_i hokc
        obtain ⟨n, hn, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hnlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hn
        obtain ⟨k, hk, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨need, hneed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ok2, hok2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨bits1, ok3⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have i2v : i2.val = i1.val + 1 := by
          have := UScalar.add_equiv i1 1#usize; rw [hi2] at this; simp at this; omega
        have hnode : v.val[i1.val]? = some v.val[i1.val] := List.getElem?_eq_getElem hnlt
        generalize hnd : v.val[i1.val] = nd at hb hk hneed hnode
        rw [i2v]
        by_cases hf : ∃ key, nd = .Fresh key
        · obtain ⟨key, rfl⟩ := hf
          simp only at hb
          obtain ⟨kk, hkk, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have kkv : kk.val = key.val := by
            have := (Result.ok_injective hkk).symm
            rw [this]; exact cast_u32_usize _
          split at hb
          · have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨hbl, by omega, fun h3 => by cases h3⟩
          rename_i hkle
          obtain ⟨w, hw, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨m, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i4, hi4, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have wv : w.val = key.val / 64 := by
            obtain ⟨w', hw', hwv⟩ := (spec_iff_ok _ _).1 (Usize.div_spec kk (y := 64#usize) (by simp))
            rw [hw] at hw'; cases Result.ok_injective hw'; simp at hwv; omega
          have rv : r.val = key.val % 64 := by
            obtain ⟨r', hr', hrv⟩ := (spec_iff_ok _ _).1 (Usize.rem_spec kk (y := 64#usize) (by simp))
            rw [hr] at hr'; cases Result.ok_injective hr'; simp at hrv; omega
          obtain ⟨m', hm', hmbit⟩ := mask_spec r (by omega)
          rw [hm'] at hm; obtain rfl := Result.ok_injective hm
          obtain ⟨hwlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
          obtain rfl : i4 = bs.val[w.val] &&& m' := (Result.ok_injective hi4).symm
          split at hb
          · have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨hbl, by omega, fun h3 => by cases h3⟩
          rename_i hz
          obtain ⟨⟨i5, back⟩, hmut, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨hlt5, hi5, hset⟩ := vec_index_mut_get hmut
          obtain ⟨i6, hi6, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain rfl : i6 = i5 ||| m' := (Result.ok_injective hi6).symm
          have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          simp only at hi5 hset
          -- the key's bit was clear
          have clear : ¬ Bset bs.val key.val := by
            intro hs
            have hz' : bs.val[w.val] &&& m' = 0#u64 := by
              first | exact hz | exact not_not.mp hz | exact Classical.byContradiction (fun hne => hz (bne_iff_ne.mpr hne))
            have := congrArg (fun x => bit x (key.val % 64)) hz'
            simp only [bit_and, bit_zero, hmbit, rv, decide_true, Bool.and_true] at this
            unfold Bset at hs
            rw [← wv, wordAt_get hwlt] at hs
            rw [hs] at this; cases this
          have newbits : ∀ q, Bset (back (i5 ||| m')).val q ↔ Bset bs.val q ∨ q = key.val := by
            intro q
            unfold Bset
            rw [hset, wordAt_set]
            by_cases hq : q / 64 = w.val
            · rw [if_pos ⟨hq, hwlt⟩, bit_or, hi5, ← wordAt_get hwlt, ← hq, hmbit, rv]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro (h | h)
                · exact .inl h
                · right; exact (eq_iff_div_mod key.val q).mp ⟨by omega, h⟩
              · rintro (h | rfl)
                · exact .inl h
                · exact .inr rfl
            · rw [if_neg (fun h => hq h.1)]
              constructor
              · exact .inl
              · rintro (h | rfl)
                · exact h
                · exact absurd wv.symm hq
          refine ⟨by rw [hset]; simp [hbl], by omega, fun h3 => ?_⟩
          obtain ⟨D1, D2, D3⟩ := inv (by
            have := (inner_sound (by rw [h3] at hok2; exact hok2)).1; exact this)
          obtain ⟨-, slots⟩ := inner_sound (by rw [h3] at hok2; exact hok2)
          have wf_here := node_wf hk hneed (fun j hj => slots j hj)
          refine ⟨fun j hj n hjn => ?_, fun j hj key' hjk => ?_, fun j1 j2 key' h1 h2 e1 e2 => ?_⟩
          · by_cases e : j < i1.val
            · exact D1 j e n hjn
            · obtain rfl : j = i1.val := by omega
              rw [hnode] at hjn; obtain rfl := Option.some.inj hjn; exact wf_here
          · rw [newbits]
            by_cases e : j < i1.val
            · exact .inl (D2 j e key' hjk)
            · obtain rfl : j = i1.val := by omega
              rw [hnode] at hjk
              cases Option.some.inj hjk; exact .inr rfl
          · by_cases e1' : j1 < i1.val <;> by_cases e2' : j2 < i1.val
            · exact D3 j1 j2 key' e1' e2' e1 e2
            · obtain rfl : j2 = i1.val := by omega
              rw [hnode] at e2; cases Option.some.inj e2
              exact absurd (D2 j1 e1' key e1) clear
            · obtain rfl : j1 = i1.val := by omega
              rw [hnode] at e1; cases Option.some.inj e1
              exact absurd (D2 j2 e2' key e2) clear
            · omega
        · -- not a `Fresh` node: the bitmap and the flag pass through
          have pass : bits1 = bs ∧ ok3 = ok2 := by
            cases nd <;> simp only at hb <;>
              first
                | (have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e;
                   exact ⟨e.1.symm, e.2.symm⟩)
                | exact absurd ⟨_, rfl⟩ hf
          obtain ⟨rfl, rfl⟩ := pass
          refine ⟨hbl, by omega, fun h3 => ?_⟩
          obtain ⟨hokc', slots⟩ := inner_sound (by rw [h3] at hok2; exact hok2)
          obtain ⟨D1, D2, D3⟩ := inv hokc'
          have wf_here := node_wf hk hneed (fun j hj => slots j hj)
          have notf : ∀ key', v.val[i1.val]? ≠ some (.Fresh key') := by
            intro key' e; rw [hnode] at e; exact hf ⟨key', Option.some.inj e⟩
          refine ⟨fun j hj n hjn => ?_, fun j hj key' hjk => ?_, fun j1 j2 key' h1 h2 e1 e2 => ?_⟩
          · by_cases e : j < i1.val
            · exact D1 j e n hjn
            · obtain rfl : j = i1.val := by omega
              rw [hnode] at hjn; obtain rfl := Option.some.inj hjn; exact wf_here
          · by_cases e : j < i1.val
            · exact D2 j e key' hjk
            · obtain rfl : j = i1.val := by omega
              exact absurd hjk (notf key')
          · by_cases e1' : j1 < i1.val <;> by_cases e2' : j2 < i1.val
            · exact D3 j1 j2 key' e1' e2' e1 e2
            · obtain rfl : j2 = i1.val := by omega
              exact absurd e2 (notf key')
            · obtain rfl : j1 = i1.val := by omega
              exact absurd e1 (notf key')
            · omega
      · simp at step
    · simp at step
  · rintro ⟨bs, okc, i1⟩ y ⟨hbl, hle, inv⟩ step
    unfold certcheck_mach.arena_facts_ok_loop0.body at step
    dsimp only at step inv hle hbl
    split at step
    · rename_i hlt
      split at step
      · obtain ⟨n, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨need, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ok2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨bits1, ok3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i hk
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hy; exact absurd hy (by simpa using hk)
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro hy
      have hi : i1.val = v.val.length := by
        have : ¬ i1.val < len.val := by simpa using hge
        omega
      exact ⟨bs.val, hi ▸ inv hy⟩

/-- **`arena_facts_ok` is sound**: an accepted arena is well formed (`Arena.WF`; `ValKids` on the value nodes),
its `Fresh` keys are distinct (`FreshUnique`), and it has at most `MAX_NODES` nodes. -/
theorem arena_facts_ok_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.arena_facts_ok ar = ok true) :
    Arena.WF (wArena ar) ∧ FreshUnique (wArena ar) ∧ ar.nodes.val.length ≤ 1048576 ∧
      BeamcProofs.CertCheck.Walk.ValKids ar := by
  unfold certcheck_mach.arena_facts_ok at h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at h
  simp only [bind_ok] at h
  split at h
  · cases Result.ok_injective h
  rename_i hle
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bits, hbits, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | false => rw [if_neg (by simp)] at h; cases Result.ok_injective h
  | true =>
  clear h
  have h := h1
  have i1v : i1.val = 16384 := by
    obtain ⟨i1', hi1', hv⟩ := (spec_iff_ok _ _).1 (Usize.div_spec 1048576#usize (y := 64#usize) (by simp))
    rw [hi1] at hi1'; cases Result.ok_injective hi1'; simp at hv; omega
  have i2v : i2.val = 16385 := by
    have := UScalar.add_equiv i1 1#usize; rw [hi2] at this; simp at this; omega
  have bl : bits.val.length = 16385 := by
    rw [← i2v]
    have := alloc.vec.Vec.resize_spec core.clone.CloneU64 (alloc.vec.Vec.new Std.U64) i2 0#u64
    first
      | (rw [hbits] at this; simp at this; simpa using this)
      | (unfold alloc.vec.Vec.resize at hbits; simp at hbits; rw [← hbits]; simp)
  obtain ⟨bits', D1, D2, D3⟩ := outer_sound (v := ar.nodes) rfl bl h rfl
  have hlen : ar.nodes.val.length ≤ 1048576 := by
    have : ¬ (alloc.vec.Vec.len ar.nodes > 1048576#usize) := by simpa using hle
    simp [alloc.vec.Vec.len] at this; scalar_tac
  refine ⟨wf_of _ fun i n hn => ?_, fun i j key hi hj => ?_, hlen, fun i o a b => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · simp only [wArena, List.getElem?_map] at hn
    rcases hm : ar.nodes.val[i]? with _ | m
    · rw [hm] at hn; cases hn
    · rw [hm] at hn; simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      exact D1 i (List.getElem?_eq_some_iff.mp hm).1 m hm
  · simp only [wArena, List.getElem?_map] at hi hj
    rcases hmi : ar.nodes.val[i]? with _ | mi
    · rw [hmi] at hi; cases hi
    rcases hmj : ar.nodes.val[j]? with _ | mj
    · rw [hmj] at hj; cases hj
    rw [hmi] at hi; rw [hmj] at hj
    simp only [Option.map_some, Option.some.injEq] at hi hj
    rw [ofExtractedLeaf_fresh hi] at hmi
    rw [ofExtractedLeaf_fresh hj] at hmj
    exact D3 i j key (List.getElem?_eq_some_iff.mp hmi).1 (List.getElem?_eq_some_iff.mp hmj).1 hmi hmj
  · exact D1 i (List.getElem?_eq_some_iff.mp hn).1 _ hn
  · exact D1 i (List.getElem?_eq_some_iff.mp hn).1 _ hn

/-- **The walk's `Facts` of an accepted arena** that did not overflow, with room above its nodes. -/
theorem facts_of_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.arena_facts_ok ar = ok true) (no : ar.overflow = false) :
    BeamcProofs.CertCheck.Walk.Facts ar ∧ ar.nodes.val.length ≤ 1048576 := by
  obtain ⟨wf, fu, len, vk⟩ := arena_facts_ok_sound h
  exact ⟨⟨wf, fu, no, by omega, vk⟩, len⟩

end BeamcProofs.CertCheck.ArenaFactsOk
