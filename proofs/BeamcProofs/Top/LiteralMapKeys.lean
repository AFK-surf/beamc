import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.LiteralMapKeysSpec
import BeamcProofs.Spec.FullValueOrder
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Interf.Instr

/-! # Literal map keys are distinct (`FULLREPR-MAP-WF`, its literal-area half)

`check_narrow` refuses a program whose literal pool fails `first_wide_pool_node`, which since this
row also runs `map_keys_distinct` on every node: a literal map two of whose keys `lit_same` says may
be the same value is refused. Proved here:

* `lit_same_false`: `lit_same pool a b = ok false` makes the two nodes' values differ once their
  maps' bindings are erased (`eraseMaps`), on a pool every node of which converts;
* `literal_map_keys_nodup`: on a pool `first_wide_pool_node` accepts, every map value of the
  literal table has keys that are pairwise distinct after `eraseMaps`, so distinct in the pool's
  order and after the maps are made canonical (`eraseMaps_nodup_of`): `FullRepr.flatMap`'s
  `ks.Nodup` for a literal map.
-/

namespace BeamcProofs.Top.LiteralMapKeys

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Ssa (bind_eq_ok loop_ind add1_ok)
open BeamcProofs.Lift.AtomTable (slice_index_ok vec_index_ok)

private theorem sidx {α} {s : Slice α} {i : Usize} (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  rw [Slice.index_usize, show s[i]? = s.val[i.val]? from rfl, List.getElem?_eq_getElem hi]
  try rfl

private theorem cast32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

private theorem push_val {α} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] :=
  BeamcCore.Opt.InterfProofs.push_ok v x w h

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

/-- The value of pool entry `i`: the literal table's slot. -/
def litVal (p : ssa.SsaProgram) (i : Nat) : Option FullVal := (literalTable p)[i]?.join

/-- Entries `a` and `b` have values that agree once maps are erased (or are not both values). -/
def SameErased (p : ssa.SsaProgram) (a b : Nat) : Prop :=
  ∀ va vb, litVal p a = some va → litVal p b = some vb → eraseMaps va = eraseMaps vb

/-! ## Slots of the literal table -/

/-- Slot `i` is node `i` translated against the slots before it. -/
theorem slot {p : ssa.SsaProgram} {i : Nat} {node : ssa.LitNode} (h : p.literals.val[i]? = some node) :
    ∃ pre : Array (Option FullVal), pre.size = i ∧ (∀ j < i, pre[j]?.join = litVal p j) ∧
      litVal p i = literalNodeSpec p.records.val pre node := by
  obtain ⟨pre, size, agree, eq⟩ := programLink_literal_slot h
  exact ⟨pre, size, agree, eq⟩

/-! ## Bitstrings -/

/-- A byte's bits, most significant first (`BitSlice.ofBytes`). -/
private def byteBits (byte : UInt8) : List Bool := (List.range 8).map fun i => byte.toNat.testBit (7 - i)

private theorem byteBits_length (byte : UInt8) : (byteBits byte).length = 8 := by simp [byteBits]

private theorem byteBits_inj {x y : UInt8} (h : byteBits x = byteBits y) : x = y := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < 8
  · have hx : (byteBits x)[7 - i]'(by simp [byteBits_length]; omega) =
        (byteBits y)[7 - i]'(by simp [byteBits_length]; omega) := by simp only [h]
    simp only [byteBits, List.getElem_map, List.getElem_range] at hx
    rwa [show 7 - (7 - i) = i by omega] at hx
  · have bx : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have by' : y.toNat < 2 ^ i := Nat.lt_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt bx, Nat.testBit_eq_false_of_lt by']

private theorem take_flatMap_bytes (l : List UInt8) (w : Nat) (le : w ≤ l.length) :
    (l.flatMap byteBits).take (8 * w) = (l.take w).flatMap byteBits := by
  induction l generalizing w with
  | nil => simp at le; subst le; simp
  | cons x xs ih =>
    cases w with
    | zero => simp
    | succ w =>
      simp only [List.flatMap_cons, List.take_succ_cons]
      rw [show 8 * (w + 1) = (byteBits x).length + 8 * w by rw [byteBits_length]; omega,
        List.take_length_add_append, ih w (by simp at le; omega)]

private theorem flatMap_bytes_inj {a b : List UInt8} (len : a.length = b.length)
    (h : a.flatMap byteBits = b.flatMap byteBits) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hx, hr⟩ := List.append_inj h (by simp [byteBits_length])
      rw [byteBits_inj hx, ih (by simpa using len) hr]

private theorem ofBytes_bits (l : List UInt8) : (BitSlice.ofBytes l).bits = l.flatMap byteBits := rfl

/-- Two bitstring literals with one value agree on their whole bytes. -/
private theorem bytes_prefix_eq {a b : List U8} {sa sb : Nat} {s : BitSlice}
    (ha : (BitSlice.ofBytes (a.map fun byte => UInt8.ofNat byte.val)).extract 0 sa = some s)
    (hb : (BitSlice.ofBytes (b.map fun byte => UInt8.ofNat byte.val)).extract 0 sb = some s)
    {w : Nat} (wa : w ≤ a.length) (wb : w ≤ b.length) (ws : 8 * w ≤ sa) :
    ∀ j (hj : j < w), a[j]'(by omega) = b[j]'(by omega) := by
  have la := BitSlice.extract_length ha
  have lb := BitSlice.extract_length hb
  unfold BitSlice.extract at ha hb
  split at ha <;> split at hb <;> try contradiction
  simp only [Option.some.injEq, List.drop_zero] at ha hb
  have bits : ((BitSlice.ofBytes (a.map fun byte => UInt8.ofNat byte.val)).bits.take sa) =
      ((BitSlice.ofBytes (b.map fun byte => UInt8.ofNat byte.val)).bits.take sb) := by
    rw [← ha] at hb
    exact (congrArg BitSlice.bits hb).symm
  have ss : sa = sb := by rw [← la, ← lb]
  subst ss
  have tw := congrArg (List.take (8 * w)) bits
  simp only [List.take_take, Nat.min_eq_left ws, ofBytes_bits] at tw
  rw [take_flatMap_bytes _ w (by simpa using wa), take_flatMap_bytes _ w (by simpa using wb)] at tw
  have eqTake := flatMap_bytes_inj (by simp; omega) tw
  intro j hj
  have := congrArg (fun l => l[j]?) eqTake
  simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  apply UScalar.eq_of_val_eq
  have va := (a[j]'(by omega)).hBounds
  have vb := (b[j]'(by omega)).hBounds
  have := congrArg UInt8.toNat this
  simp only [UScalarTy.U8_numBits_eq] at va vb
  simp at this
  omega

private theorem bits_same_loop_true (a b : Slice U8) (whole : Usize)
    (eq : ∀ j, j < whole.val → a.val[j]? = b.val[j]?) :
    ∀ (z : Bool × Usize) r, z.1 = true →
      loop (fun (s, i) => BeamcCore.Lift.ssa.program.bits_same_loop.body a b whole s i) z = ok r →
      r = true := by
  intro z r h0 hl
  refine loop_ind _ (fun (z : Bool × Usize) => whole.val - z.2.val) (fun z => z.1 = true)
    (fun r => r = true) ?_ z r h0 hl
  rintro ⟨s, i⟩ hs
  dsimp only at hs ⊢
  subst hs
  simp only [BeamcCore.Lift.ssa.program.bits_same_loop.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · cases Result.ok_injective hy; rfl
  · intro x' hx
    split at hx
    · rename_i lt
      obtain ⟨x1, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨x2, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨s1, hs1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi1v := add1_ok _ _ hi1
      cases Result.ok_injective hx
      obtain ⟨ia, rfl⟩ := slice_index_ok h1
      obtain ⟨ib, rfl⟩ := slice_index_ok h2
      have ltv : i.val < whole.val := lt
      have e := eq i.val ltv
      rw [List.getElem?_eq_getElem ia, List.getElem?_eq_getElem ib, Option.some.injEq] at e
      refine ⟨?_, by dsimp only; omega⟩
      dsimp only
      split at hs1
      · rename_i ne
        exact absurd e (by simpa using ne)
      · cases Result.ok_injective hs1; rfl
    · cases Result.ok_injective hx

private theorem udiv_val {ty} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x / y = ok z) :
    z.val = x.val / y.val := by
  obtain ⟨z', hz', v⟩ := UScalar.div_spec x hy
  rw [h] at hz'
  cases Result.ok_injective hz'
  exact v

/-- `bits_same` on two bitstring nodes with one value. -/
theorem bits_same_true {a b : Slice U8} {sa sb : U64} {s : BitSlice} {r : Bool}
    (ha : (BitSlice.ofBytes (a.val.map fun byte => UInt8.ofNat byte.val)).extract 0 sa.val = some s)
    (hb : (BitSlice.ofBytes (b.val.map fun byte => UInt8.ofNat byte.val)).extract 0 sb.val = some s)
    (h : BeamcCore.Lift.ssa.program.bits_same a sa b sb = ok r) : r = true := by
  have la := BitSlice.extract_length ha
  have lb := BitSlice.extract_length hb
  have ss : sa = sb := UScalar.eq_of_val_eq (by rw [← la, ← lb])
  subst ss
  unfold BeamcCore.Lift.ssa.program.bits_same at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨whole, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  have qv := udiv_val (by decide) hq
  have wv : whole.val ≤ q.val := by
    simp only [lift, ok.injEq] at hw
    rw [← hw, UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  split at h
  · cases Result.ok_injective h; rfl
  · rename_i notA
    split at h
    · cases Result.ok_injective h; rfl
    · rename_i notB
      have wa : whole.val ≤ a.val.length := by
        have : ¬ (Slice.len a).val < whole.val := notA
        simp [Slice.len] at this; omega
      have wb : whole.val ≤ b.val.length := by
        have : ¬ (Slice.len b).val < whole.val := notB
        simp [Slice.len] at this; omega
      have eqb := bytes_prefix_eq ha hb (w := whole.val) (by simpa using wa) (by simpa using wb)
        (by rw [qv] at wv; have e8 : (8#u64 : U64).val = 8 := (by rfl); rw [e8] at wv; omega)
      unfold BeamcCore.Lift.ssa.program.bits_same_loop at h
      refine bits_same_loop_true a b whole (fun j hj => ?_) (true, 0#usize) r rfl h
      have := eqb j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some this

/-! ## `children_push` -/

private theorem push_loop_val (xs ys : Slice U32) (len : xs.val.length = ys.val.length) :
    ∀ (z : alloc.vec.Vec (U32 × U32) × Usize) w, z.2.val ≤ xs.val.length →
      loop (fun (w1, j1) => BeamcCore.Lift.ssa.program.children_push_loop1.body xs ys w1 j1) z = ok w →
      w.val = z.1.val ++ (xs.val.zip ys.val).drop z.2.val := by
  intro z w hz hl
  refine loop_ind _ (fun z => xs.val.length - z.2.val)
    (fun z' => z'.2.val ≤ xs.val.length ∧
      z'.1.val ++ (xs.val.zip ys.val).drop z'.2.val = z.1.val ++ (xs.val.zip ys.val).drop z.2.val)
    (fun w => w.val = z.1.val ++ (xs.val.zip ys.val).drop z.2.val) ?_ z w ⟨hz, rfl⟩ hl
  rintro ⟨work, j⟩ ⟨hj, inv⟩
  dsimp only at hj inv ⊢
  simp only [BeamcCore.Lift.ssa.program.children_push_loop1.body]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i ge
      cases Result.ok_injective hy
      have ge' : ¬ j.val < xs.val.length := by
        have : ¬ j.val < (Slice.len xs).val := ge
        simpa [Slice.len] using this
      rw [← inv, List.drop_eq_nil_of_le (by simp [len]; omega), List.append_nil]
  · intro x' hx
    split at hx
    · rename_i lt
      have ltv : j.val < xs.val.length := by
        have : j.val < (Slice.len xs).val := lt
        simpa [Slice.len] using this
      obtain ⟨a1, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨a2, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨w1, hw1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨j1, hj1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx
      obtain ⟨_, rfl⟩ := slice_index_ok h1
      obtain ⟨_, rfl⟩ := slice_index_ok h2
      have hj1v := add1_ok _ _ hj1
      refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [push_val hw1, ← inv, hj1v, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons (show j.val < (xs.val.zip ys.val).length by simp [len]; omega)]
      simp [List.getElem_zip]
    · cases Result.ok_injective hx

/-- `children_push` on equal arities says possibly the same and leaves the work list as it was or
extended by the child pairs. -/
theorem children_push_spec {xs ys : Slice U32} {x y : U32} {work w : alloc.vec.Vec (U32 × U32)}
    {s : Bool} (len : xs.val.length = ys.val.length)
    (h : BeamcCore.Lift.ssa.program.children_push xs x ys y work = ok (s, w)) :
    s = true ∧ (w = work ∨ w.val = work.val ++ xs.val.zip ys.val) := by
  unfold BeamcCore.Lift.ssa.program.children_push at h
  have lenEq : Slice.len xs = Slice.len ys := UScalar.eq_of_val_eq (by simp [Slice.len, len])
  simp only [lenEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ord, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ord
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, .inl this.2.symm⟩
  · simp only [↓reduceIte] at h
    obtain ⟨w1, hw1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    unfold BeamcCore.Lift.ssa.program.children_push_loop1 at hw1
    have v := push_loop_val xs ys len (work, 0#usize) w1 (by simp) hw1
    exact ⟨rfl, .inr (by simpa using v)⟩


/-! ## The value of a node, by its constructor -/

section Inversions
variable {r : List ssa.SsaRecordDef} {pre : Array (Option FullVal)} {v : FullVal}

theorem spec_small {n : I64} (h : literalNodeSpec r pre (.Small n) = some v) : v = .int n.val := by
  simp [literalNodeSpec] at h; exact h.symm

theorem spec_bigInt {neg : Bool} {bytes : alloc.vec.Vec U8}
    (h : literalNodeSpec r pre (.BigInt neg bytes) = some v) : ∃ z, v = .int z := by
  simp [literalNodeSpec] at h; exact ⟨_, h.symm⟩

theorem spec_atom {id : U32} (h : literalNodeSpec r pre (.Atom id) = some v) : v = .atom id.val := by
  simp [literalNodeSpec] at h; exact h.symm

theorem spec_nil (h : literalNodeSpec r pre .Nil = some v) : v = .nil := by
  simp [literalNodeSpec] at h; exact h.symm

theorem spec_floatBits {b : U64} (h : literalNodeSpec r pre (.FloatBits b) = some v) :
    v = .floatBits (UInt64.ofNat b.val) := by
  simp [literalNodeSpec] at h; exact h.symm

theorem spec_tuple {ids : alloc.vec.Vec U32} (h : literalNodeSpec r pre (.Tuple ids) = some v) :
    ∃ cs, ids.val.mapM (fun id : U32 => pre[id.val]?.join) = some cs ∧ v = .tuple cs := by
  dsimp only [literalNodeSpec] at h
  cases hc : ids.val.mapM (fun id : U32 => pre[id.val]?.join) with
  | none => simp [hc] at h
  | some cs => simp [hc] at h; exact ⟨cs, rfl, h.symm⟩

theorem spec_cons {hd tl : U32} (h : literalNodeSpec r pre (.Cons hd tl) = some v) :
    ∃ a b, pre[hd.val]?.join = some a ∧ pre[tl.val]?.join = some b ∧ v = .cons a b := by
  dsimp only [literalNodeSpec] at h
  cases ha : pre[hd.val]?.join with
  | none => simp [ha] at h
  | some a =>
    cases hb : pre[tl.val]?.join with
    | none => simp [ha, hb] at h
    | some b => simp [ha, hb] at h; exact ⟨a, b, rfl, rfl, h.symm⟩

theorem spec_binary {bytes : alloc.vec.Vec U8} {size : U64}
    (h : literalNodeSpec r pre (.Binary bytes size) = some v) :
    ∃ s, (BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)).extract 0 size.val = some s ∧
      v = .bitstring s := by
  dsimp only [literalNodeSpec] at h
  cases hs : (BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)).extract 0 size.val with
  | none => simp [hs] at h
  | some s => simp [hs] at h; exact ⟨s, rfl, h.symm⟩

theorem spec_map {keys values : alloc.vec.Vec U32} (h : literalNodeSpec r pre (.Map keys values) = some v) :
    ∃ es, v = .map es := by
  dsimp only [literalNodeSpec] at h
  split at h
  · simp at h
  · obtain ⟨es, -, hv⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, (Option.some.inj hv).symm⟩

theorem spec_fun {m n a : U32} (h : literalNodeSpec r pre (.ExternalFun m n a) = some v) :
    v = .fn (.exported m.val n.val a.val) [] := by
  simp [literalNodeSpec] at h; exact h.symm

end Inversions

/-- Erasure keeps the constructor of a value; the kinds of two nodes' values. -/
private def kind : FullVal → Nat
  | .int _ => 0 | .atom _ => 1 | .nil => 2 | .floatBits _ => 3 | .tuple _ => 4 | .cons _ _ => 5
  | .bitstring _ => 6 | .map _ => 7 | .fn _ _ => 8 | _ => 9

private theorem kind_erase (v : FullVal) : kind (eraseMaps v) = kind v := by
  cases v <;> simp [eraseMaps, kind, eraseMaps_tuple]

/-- The `kind` of a node's value, by the node's constructor. -/
private def nodeKind : ssa.LitNode → Nat
  | .Small _ => 0 | .BigInt _ _ => 0 | .Atom _ => 1 | .Nil => 2 | .FloatBits _ => 3
  | .Tuple _ => 4 | .Cons _ _ => 5 | .Binary _ _ => 6 | .Map _ _ => 7 | .ExternalFun _ _ _ => 8
  | .NativeRecord _ _ _ _ _ => 9

/-- What a node's value has for `kind`, by its constructor (a native record is outside the pool). -/
private theorem kind_of_spec {r : List ssa.SsaRecordDef} {pre : Array (Option FullVal)} {v : FullVal}
    {node : ssa.LitNode} {k : Nat} (ok : PoolNodeOk node k) (h : literalNodeSpec r pre node = some v) :
    kind v = nodeKind node := by
  cases node with
  | Small n => rw [spec_small h]; rfl
  | BigInt _ _ => obtain ⟨z, rfl⟩ := spec_bigInt h; rfl
  | Atom _ => rw [spec_atom h]; rfl
  | Nil => rw [spec_nil h]; rfl
  | FloatBits _ => rw [spec_floatBits h]; rfl
  | Tuple _ => obtain ⟨cs, -, rfl⟩ := spec_tuple h; rfl
  | Cons _ _ => obtain ⟨_, _, -, -, rfl⟩ := spec_cons h; rfl
  | Binary _ _ => obtain ⟨s, -, rfl⟩ := spec_binary h; rfl
  | Map _ _ => obtain ⟨es, rfl⟩ := spec_map h; rfl
  | ExternalFun _ _ _ => rw [spec_fun h]; rfl
  | NativeRecord _ _ _ _ _ => exact False.elim ok


private theorem mapM_some {α β} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      r.length = l.length ∧ ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i]
  | [], r, h => by simp at h; subst h; simp
  | a :: l, r, h => by
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [List.mapM_cons, ha, hl] at h
      | some bs =>
        simp [List.mapM_cons, ha, hl] at h
        subst h
        obtain ⟨len, at_⟩ := mapM_some hl
        refine ⟨by simp [len], fun i hi hr => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using at_ i (by simpa using hi) (by simpa using hr)

/-- Every pool node converts and passes `pool_node_narrow`. -/
structure PoolOk (p : ssa.SsaProgram) : Prop where
  narrow : ∀ k (hk : k < p.literals.val.length), PoolNodeOk p.literals.val[k] k
  values : ∀ k, k < p.literals.val.length → ∃ v, litVal p k = some v

/-- Node `i`'s value, computed against the earlier slots. -/
private theorem node_value {p : ssa.SsaProgram} (pool : PoolOk p) {i : Nat} (hi : i < p.literals.val.length) :
    ∃ v pre, litVal p i = some v ∧ pre.size = i ∧ (∀ j < i, pre[j]?.join = litVal p j) ∧
      literalNodeSpec p.records.val pre p.literals.val[i] = some v := by
  obtain ⟨v, hv⟩ := pool.values i hi
  obtain ⟨pre, size, agree, eq⟩ := slot (p := p) (List.getElem?_eq_getElem hi)
  exact ⟨v, pre, hv, size, agree, eq ▸ hv⟩

/-- The pushed pairs keep `SameErased`. -/
private theorem zip_same {p : ssa.SsaProgram} {xs ys : List U32} {cs ds : List FullVal}
    {prex prey : Array (Option FullVal)} {x y : Nat}
    (agx : ∀ j < x, prex[j]?.join = litVal p j) (agy : ∀ j < y, prey[j]?.join = litVal p j)
    (bx : ∀ id ∈ xs, id.val < x) (byy : ∀ id ∈ ys, id.val < y)
    (hcs : xs.mapM (fun id : U32 => prex[id.val]?.join) = some cs)
    (hds : ys.mapM (fun id : U32 => prey[id.val]?.join) = some ds)
    (eq : cs.map eraseMaps = ds.map eraseMaps) :
    xs.length = ys.length ∧ ∀ e ∈ xs.zip ys, SameErased p e.1.val e.2.val := by
  obtain ⟨lc, ac⟩ := mapM_some hcs
  obtain ⟨ld, ad⟩ := mapM_some hds
  have lcd : cs.length = ds.length := by simpa using congrArg List.length eq
  refine ⟨by omega, fun e he va vb hva hvb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  simp only [List.length_zip] at hj
  simp only [List.getElem_zip] at hva hvb ⊢
  have cx := ac j (by omega) (by omega)
  have dy := ad j (by omega) (by omega)
  rw [agx _ (bx _ (List.getElem_mem _)), hva] at cx
  rw [agy _ (byy _ (List.getElem_mem _)), hvb] at dy
  cases Option.some.inj cx; cases Option.some.inj dy
  have := congrArg (fun l => l[j]?) eq
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < cs.length by omega),
    List.getElem?_eq_getElem (show j < ds.length by omega), Option.map_some, Option.some.injEq] at this
  exact this

/-- **One step of `lit_same`.** On two in-pool nodes with the same erased value, `node_same_push`
says possibly the same and queues only pairs with the same erased value. -/
theorem node_same_push_spec {p : ssa.SsaProgram} (pool : PoolOk p) {x y : U32}
    (hx : x.val < p.literals.val.length) (hy : y.val < p.literals.val.length)
    (same : SameErased p x.val y.val) {work w : alloc.vec.Vec (U32 × U32)} {s : Bool}
    (h : BeamcCore.Lift.ssa.program.node_same_push (alloc.vec.Vec.deref p.literals) x y work = ok (s, w)) :
    s = true ∧ ∃ ext : List (U32 × U32), w.val = work.val ++ ext ∧
      ∀ e ∈ ext, SameErased p e.1.val e.2.val := by
  obtain ⟨vx, prex, hvx, -, agx, specx⟩ := node_value pool hx
  obtain ⟨vy, prey, hvy, -, agy, specy⟩ := node_value pool hy
  have er := same vx vy hvx hvy
  have ke : kind vx = kind vy := by rw [← kind_erase vx, er, kind_erase]
  have okx := pool.narrow x.val hx
  have oky := pool.narrow y.val hy
  unfold BeamcCore.Lift.ssa.program.node_same_push at h
  obtain ⟨iy, hiy, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ny, hny, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ix, hix, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nx, hnx, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, ok.injEq] at hiy hix
  subst hiy hix
  obtain ⟨_, rfl⟩ := slice_index_ok hny
  obtain ⟨_, rfl⟩ := slice_index_ok hnx
  simp only [deref_val, cast32] at h
  have kx := kind_of_spec okx specx
  have ky := kind_of_spec oky specy
  have extOf : ∀ {b : Bool} {w1 : alloc.vec.Vec (U32 × U32)} (ext : List (U32 × U32)),
      ok (b, w1) = ok (s, w) → b = true → w1.val = work.val ++ ext →
      (∀ e ∈ ext, SameErased p e.1.val e.2.val) →
      s = true ∧ ∃ ext : List (U32 × U32), w.val = work.val ++ ext ∧
        ∀ e ∈ ext, SameErased p e.1.val e.2.val := by
    intro b w1 ext hb bt wv eo
    have := Result.ok_injective hb
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨bt, ext, wv, eo⟩
  have childrenOk : ∀ {xs ys : Slice U32} {b : Bool} {w1 : alloc.vec.Vec (U32 × U32)},
      xs.val.length = ys.val.length → (∀ e ∈ xs.val.zip ys.val, SameErased p e.1.val e.2.val) →
      BeamcCore.Lift.ssa.program.children_push xs x ys y work = ok (b, w1) → ok (b, w1) = ok (s, w) →
      s = true ∧ ∃ ext : List (U32 × U32), w.val = work.val ++ ext ∧
        ∀ e ∈ ext, SameErased p e.1.val e.2.val := by
    intro xs ys b w1 len zs hc hb
    obtain ⟨bt, wv⟩ := children_push_spec len hc
    rcases wv with rfl | wv
    · exact extOf [] hb bt (by simp) (by simp)
    · exact extOf _ hb bt wv zs
  have contra : ∀ {a b : Nat}, kind vx = a → kind vy = b → a ≠ b → False := by
    intro a b ha hb ne; exact ne (ha ▸ hb ▸ ke)
  generalize p.literals.val[x.val] = nx at h specx okx kx
  generalize p.literals.val[y.val] = ny at h specy oky ky
  cases nx with
  | NativeRecord => exact False.elim okx
  | Small v =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Small w' =>
      simp only [BeamcCore.Lift.ssa.program.small_same, bind_ok] at h
      rw [spec_small specx, spec_small specy] at er
      simp only [eraseMaps, FullVal.int.injEq] at er
      have : v = w' := IScalar.eq_of_val_eq er
      subst this
      exact extOf [] h (by simp) (by simp) (by simp)
    | BigInt _ _ =>
      simp only [BeamcCore.Lift.ssa.program.small_same, bind_ok] at h
      exact extOf [] h rfl (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | BigInt _ _ =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Small _ =>
      simp only [BeamcCore.Lift.ssa.program.big_same, bind_ok] at h
      exact extOf [] h rfl (by simp) (by simp)
    | BigInt _ _ =>
      simp only [BeamcCore.Lift.ssa.program.big_same, bind_ok] at h
      exact extOf [] h rfl (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | Atom a =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Atom b =>
      simp only at h
      rw [spec_atom specx, spec_atom specy] at er
      simp only [eraseMaps, FullVal.atom.injEq] at er
      have : a = b := UScalar.eq_of_val_eq er
      subst this
      exact extOf [] h (by simp) (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | Nil =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Nil => simp only at h; exact extOf [] h rfl (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | FloatBits a =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | FloatBits b =>
      simp only at h
      rw [spec_floatBits specx, spec_floatBits specy] at er
      simp only [eraseMaps, FullVal.floatBits.injEq] at er
      have := congrArg UInt64.toNat er
      have ha := a.hBounds
      have hb := b.hBounds
      simp only [UScalarTy.U64_numBits_eq] at ha hb
      simp at this
      have : a = b := UScalar.eq_of_val_eq (by omega)
      subst this
      exact extOf [] h (by simp) (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | Tuple xs =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Tuple ys =>
      simp only at h
      obtain ⟨cs, hcs, rfl⟩ := spec_tuple specx
      obtain ⟨ds, hds, rfl⟩ := spec_tuple specy
      rw [eraseMaps_tuple, eraseMaps_tuple, FullVal.tuple.injEq] at er
      obtain ⟨len, zs⟩ := zip_same agx agy okx oky hcs hds er
      exact childrenOk (xs := alloc.vec.Vec.deref xs) (ys := alloc.vec.Vec.deref ys)
        (by simpa [deref_val] using len) (by simpa [deref_val] using zs) h rfl
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | Cons hd tl =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Cons hd2 tl2 =>
      simp only at h
      obtain ⟨sx, hsx, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sy, hsy, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift, ok.injEq] at hsx hsy
      subst hsx hsy
      obtain ⟨a, b, ha, hb, rfl⟩ := spec_cons specx
      obtain ⟨c, d, hc, hd', rfl⟩ := spec_cons specy
      simp only [eraseMaps, FullVal.cons.injEq] at er
      rw [agx _ okx.1] at ha; rw [agx _ okx.2] at hb
      rw [agy _ oky.1] at hc; rw [agy _ oky.2] at hd'
      refine childrenOk (by simp [Array.to_slice, Array.make]) ?_ h rfl
      intro e he
      simp [Array.to_slice, Array.make] at he
      rcases he with rfl | rfl <;> intro va vb hva hvb
      · rw [ha] at hva; rw [hc] at hvb
        cases Option.some.inj hva; cases Option.some.inj hvb; exact er.1
      · rw [hb] at hva; rw [hd'] at hvb
        cases Option.some.inj hva; cases Option.some.inj hvb; exact er.2
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | Binary bytes size =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Binary bytes2 size2 =>
      simp only at h
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sx, hsx, rfl⟩ := spec_binary specx
      obtain ⟨sy, hsy, rfl⟩ := spec_binary specy
      simp only [eraseMaps, FullVal.bitstring.injEq] at er
      subst er
      have bt := bits_same_true (a := alloc.vec.Vec.deref bytes) (b := alloc.vec.Vec.deref bytes2)
        (by simpa [deref_val] using hsx) (by simpa [deref_val] using hsy) hb
      exact extOf [] h bt (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | Map _ _ =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | Map _ _ => simp only at h; exact extOf [] h rfl (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)
  | ExternalFun m n a =>
    cases ny with
    | NativeRecord => exact False.elim oky
    | ExternalFun m2 n2 a2 =>
      rw [spec_fun specx, spec_fun specy] at er
      simp only [eraseMaps, FullVal.fn.injEq, FunRef.exported.injEq] at er
      obtain ⟨⟨em, en, ea⟩, -⟩ := er
      have := UScalar.eq_of_val_eq em; subst this
      have := UScalar.eq_of_val_eq en; subst this
      have := UScalar.eq_of_val_eq ea; subst this
      simp only [↓reduceIte] at h
      exact extOf [] h (by simp) (by simp) (by simp)
    | _ => all_goals (simp only [nodeKind] at kx ky; exact (contra kx ky (by decide)).elim)


/-! ## `lit_same` -/

/-- The work list's pending pairs (from the cursor on) all have the same erased value. -/
private def Pending (p : ssa.SsaProgram) (z : alloc.vec.Vec (U32 × U32) × Bool × Usize) : Prop :=
  z.2.1 = true ∧ ∀ j (hj : j < z.1.val.length), z.2.2.val ≤ j →
    SameErased p (z.1.val[j]'hj).1.val (z.1.val[j]'hj).2.val

private theorem pending_tail {p : ssa.SsaProgram} {work : alloc.vec.Vec (U32 × U32)} {i i2 : Usize}
    (h : ∀ j (hj : j < work.val.length), i.val ≤ j → SameErased p (work.val[j]'hj).1.val (work.val[j]'hj).2.val)
    (i2v : i2.val = i.val + 1) :
    Pending p (work, true, i2) :=
  ⟨rfl, fun j hj le => h j hj (by dsimp only at le; omega)⟩

/-- **`lit_same` is complete for the erased value.** On a pool every node of which converts, two
in-pool nodes with the same erased value make `lit_same` say possibly the same. -/
theorem lit_same_true {p : ssa.SsaProgram} (pool : PoolOk p) {a b : U32}
    (same : SameErased p a.val b.val) {r : Bool}
    (h : BeamcCore.Lift.ssa.program.lit_same (alloc.vec.Vec.deref p.literals) a b = ok r) :
    r = true := by
  unfold BeamcCore.Lift.ssa.program.lit_same at h
  obtain ⟨w0, hw0, h⟩ := (bind_eq_ok _ _ _).mp h
  have w0v := push_val hw0
  unfold BeamcCore.Lift.ssa.program.lit_same_loop at h
  refine BeamcProofs.Opt.Extracted.loop_partial _ (Pending p) (fun r => r = true) ?_
    (w0, true, 0#usize) ⟨rfl, fun j hj _ => ?_⟩ r h
  · rintro ⟨work, s, i⟩ ⟨hs, pend⟩
    dsimp only at hs pend
    subst hs
    simp only [BeamcCore.Lift.ssa.program.lit_same_loop.body, ↓reduceIte]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨pr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨x, y'⟩ := pr
        try dsimp only at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          split at hy
          · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            split at hy
            · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              cases Result.ok_injective hy
            · cases Result.ok_injective hy
          · cases Result.ok_injective hy
        · cases Result.ok_injective hy
      · cases Result.ok_injective hy; rfl
    · intro x' hx
      split at hx
      · rename_i lt
        have ltv : i.val < work.val.length := by
          have : i.val < (alloc.vec.Vec.len work).val := lt
          simpa [alloc.vec.Vec.len] using this
        obtain ⟨pr, hpr, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, hpv⟩ := vec_index_ok hpr
        obtain ⟨x, y⟩ := pr
        try dsimp only at hx
        obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have i2v := add1_ok _ _ hi2
        have cur := pend i.val ltv le_rfl
        rw [← hpv] at cur
        dsimp only at cur
        split at hx
        · rename_i ne
          obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
          simp only [lift, ok.injEq] at hi3
          subst hi3
          split at hx
          · rename_i xlt
            obtain ⟨i5, hi5, hx⟩ := (bind_eq_ok _ _ _).mp hx
            simp only [lift, ok.injEq] at hi5
            subst hi5
            split at hx
            · rename_i ylt
              obtain ⟨pair, hpair, hx⟩ := (bind_eq_ok _ _ _).mp hx
              obtain ⟨s1, work1⟩ := pair
              cases Result.ok_injective hx
              have xl : x.val < p.literals.val.length := by
                have : (UScalar.cast .Usize x).val < (Slice.len (alloc.vec.Vec.deref p.literals)).val := xlt
                simpa [cast32, Slice.len, deref_val] using this
              have yl : y.val < p.literals.val.length := by
                have : (UScalar.cast .Usize y).val < (Slice.len (alloc.vec.Vec.deref p.literals)).val := ylt
                simpa [cast32, Slice.len, deref_val] using this
              obtain ⟨st, ext, wv, extOk⟩ := node_same_push_spec pool xl yl cur hpair
              refine ⟨st, fun j hj le => ?_⟩
              dsimp only at hj le ⊢
              simp only [wv] at hj ⊢
              by_cases old : j < work.val.length
              · rw [List.getElem_append_left old]
                exact pend j old (by omega)
              · rw [List.getElem_append_right (by omega)]
                exact extOk _ (List.getElem_mem _)
            · cases Result.ok_injective hx
              exact pending_tail (fun j hj le => pend j hj le) i2v
          · cases Result.ok_injective hx
            exact pending_tail (fun j hj le => pend j hj le) i2v
        · cases Result.ok_injective hx
          exact pending_tail (fun j hj le => pend j hj le) i2v
      · cases Result.ok_injective hx
  · simp only [w0v, alloc.vec.Vec.new] at hj ⊢
    simp at hj
    subst hj
    simpa using same

/-! ## `map_keys_distinct` -/

private theorem inner_loop {pool : Slice ssa.LitNode} {keys : alloc.vec.Vec U32} {i : Usize}
    (z0 : Bool × Usize) (r : Bool) (d0 : z0.1 = true)
    (hl : loop (fun (d, j) => BeamcCore.Lift.ssa.program.map_keys_distinct_loop0_loop0.body pool keys i d j)
      z0 = ok r) :
    r = true → ∀ j (hj : j < keys.val.length), z0.2.val ≤ j →
      ∃ hi : i.val < keys.val.length,
        BeamcCore.Lift.ssa.program.lit_same pool (keys.val[i.val]'hi) (keys.val[j]'hj) = ok false := by
  refine loop_ind _ (fun (z : Bool × Usize) => keys.val.length - z.2.val)
    (fun z => z0.2.val ≤ z.2.val ∧ (z.1 = true → ∀ j (hj : j < keys.val.length), z0.2.val ≤ j → j < z.2.val →
      ∃ hi : i.val < keys.val.length,
        BeamcCore.Lift.ssa.program.lit_same pool (keys.val[i.val]'hi) (keys.val[j]'hj) = ok false))
    (fun r => r = true → ∀ j (hj : j < keys.val.length), z0.2.val ≤ j →
      ∃ hi : i.val < keys.val.length,
        BeamcCore.Lift.ssa.program.lit_same pool (keys.val[i.val]'hi) (keys.val[j]'hj) = ok false) ?_
    z0 r ⟨le_rfl, fun _ j _ a b => absurd b (by omega)⟩ hl
  rintro ⟨d, j⟩ ⟨le, inv⟩
  dsimp only at le inv ⊢
  simp only [BeamcCore.Lift.ssa.program.map_keys_distinct_loop0_loop0.body]
  constructor
  · intro y hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i nd
        cases Result.ok_injective hy
        intro yt; exact absurd yt (by simpa using nd)
    · rename_i ge
      cases Result.ok_injective hy
      intro yt j' hj' le'
      have ge' : ¬ j.val < keys.val.length := by
        have : ¬ j.val < (alloc.vec.Vec.len keys).val := ge
        simpa [alloc.vec.Vec.len] using this
      exact inv yt j' hj' le' (by omega)
  · intro x' hx
    split at hx
    · rename_i lt
      have ltv : j.val < keys.val.length := by
        have : j.val < (alloc.vec.Vec.len keys).val := lt
        simpa [alloc.vec.Vec.len] using this
      split at hx
      · rename_i dt
        obtain ⟨ki, hki, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨kj, hkj, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨j1, hj1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have j1v := add1_ok _ _ hj1
        cases Result.ok_injective hx
        obtain ⟨hi, rfl⟩ := vec_index_ok hki
        obtain ⟨_, rfl⟩ := vec_index_ok hkj
        refine ⟨⟨by dsimp only; omega, fun nb j' hj' le' lt' => ?_⟩, by dsimp only; omega⟩
        dsimp only at nb lt'
        have bf : b = false := by simpa using nb
        subst bf
        rcases Nat.lt_succ_iff_lt_or_eq.mp (j1v ▸ lt') with lt'' | rfl
        · exact inv dt j' hj' le' lt''
        · exact ⟨hi, hb⟩
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

private theorem outer_loop {pool : Slice ssa.LitNode} {keys : alloc.vec.Vec U32}
    (z0 : Bool × Usize) (r : Bool)
    (hl : loop (fun (d, i) => BeamcCore.Lift.ssa.program.map_keys_distinct_loop0.body pool keys d i) z0 = ok r) :
    r = true → ∀ i j (hi : i < keys.val.length) (hj : j < keys.val.length), z0.2.val ≤ i → i < j →
      BeamcCore.Lift.ssa.program.lit_same pool (keys.val[i]'hi) (keys.val[j]'hj) = ok false := by
  refine loop_ind _ (fun (z : Bool × Usize) => keys.val.length - z.2.val)
    (fun z => z0.2.val ≤ z.2.val ∧ (z.1 = true → ∀ i j (hi : i < keys.val.length) (hj : j < keys.val.length),
      z0.2.val ≤ i → i < z.2.val → i < j →
      BeamcCore.Lift.ssa.program.lit_same pool (keys.val[i]'hi) (keys.val[j]'hj) = ok false))
    (fun r => r = true → ∀ i j (hi : i < keys.val.length) (hj : j < keys.val.length), z0.2.val ≤ i → i < j →
      BeamcCore.Lift.ssa.program.lit_same pool (keys.val[i]'hi) (keys.val[j]'hj) = ok false) ?_
    z0 r ⟨le_rfl, fun _ i j _ _ a b _ => absurd b (by omega)⟩ hl
  rintro ⟨d, i⟩ ⟨le, inv⟩
  dsimp only at le inv ⊢
  simp only [BeamcCore.Lift.ssa.program.map_keys_distinct_loop0.body]
  constructor
  · intro y hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i nd
        cases Result.ok_injective hy
        intro yt; exact absurd yt (by simpa using nd)
    · rename_i ge
      cases Result.ok_injective hy
      intro yt i' j' hi' hj' le' lt'
      have ge' : ¬ i.val < keys.val.length := by
        have : ¬ i.val < (alloc.vec.Vec.len keys).val := ge
        simpa [alloc.vec.Vec.len] using this
      exact inv yt i' j' hi' hj' le' (by omega) lt'
  · intro x' hx
    split at hx
    · rename_i lt
      have ltv : i.val < keys.val.length := by
        have : i.val < (alloc.vec.Vec.len keys).val := lt
        simpa [alloc.vec.Vec.len] using this
      split at hx
      · rename_i dt
        obtain ⟨j, hj, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨d1, hd1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have jv := add1_ok _ _ hj
        have i2v := add1_ok _ _ hi2
        cases Result.ok_injective hx
        refine ⟨⟨by dsimp only; omega, fun d1t i' j' hi' hj' le' lt' ltj => ?_⟩, by dsimp only; omega⟩
        dsimp only at d1t lt'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (i2v ▸ lt') with lt'' | rfl
        · exact inv dt i' j' hi' hj' le' lt'' ltj
        · unfold BeamcCore.Lift.ssa.program.map_keys_distinct_loop0_loop0 at hd1
          subst dt
          obtain ⟨_, hk⟩ := inner_loop (i := i) (true, j) d1 rfl hd1 d1t j' hj' (by dsimp only; omega)
          exact hk
      · cases Result.ok_injective hx
    · cases Result.ok_injective hx

/-! ## The theorem -/

/-- `f` is injective on the members of a list whose image under `f` has no duplicates. -/
private theorem inj_of_nodup_map {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → g x = g y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact ex.trans ey.symm
    · subst ex; exact (h.1 (by rw [e]; exact List.mem_map_of_mem hy')).elim
    · subst ey; exact (h.1 (by rw [← e]; exact List.mem_map_of_mem hx')).elim
    · exact inj_of_nodup_map h.2 hx' hy' e

/-- Every binding of `canonPairs es` is a binding of `es`. -/
private theorem mem_canonPairs {es : List (FullVal × FullVal)} {p : FullVal × FullVal}
    (h : p ∈ FullVal.canonPairs es) : p ∈ es := by
  unfold FullVal.canonPairs at h
  suffices ∀ (l acc : List (FullVal × FullVal)), p ∈ l.foldl (fun acc (kv : FullVal × FullVal) =>
      FullVal.insertKey kv.1 kv.2 acc) acc → p ∈ acc ∨ p ∈ l from
    (this es [] h).resolve_left (by simp)
  intro l
  induction l with
  | nil => exact fun _ h => .inl h
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    intro acc h
    rcases ih _ h with h | h
    · rcases Spec.FullVal.mem_insertKey h with e | h
      · subst e; exact .inr (by simp)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- Making a binding list canonical keeps its keys distinct under any `f`: its bindings are
bindings of the list, and its keys are strictly ascending, so pairwise different. -/
private theorem canonPairs_nodup_of {es : List (FullVal × FullVal)} {f : FullVal → FullVal}
    (h : (es.map (f ∘ Prod.fst)).Nodup) : ((FullVal.canonPairs es).map (f ∘ Prod.fst)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine (Spec.FullVal.canonPairs_asc es).imp_of_mem fun {a b} ha hb lt same => ?_
  have := inj_of_nodup_map h (mem_canonPairs ha) (mem_canonPairs hb) same
  subst this
  exact Spec.FullVal.keyLt_irrefl _ lt

/-- A map node's value: the canonical form of one binding per key, the key's slot value first. -/
private theorem spec_map_keys {r : List ssa.SsaRecordDef} {pre : Array (Option FullVal)}
    {keys values : alloc.vec.Vec U32} {es : List (FullVal × FullVal)}
    (h : literalNodeSpec r pre (.Map keys values) = some (.map es)) :
    ∃ es', es = FullVal.canonPairs es' ∧ es'.length = keys.val.length ∧
      ∀ i (hi : i < es'.length) (hk : i < keys.val.length),
        pre[(keys.val[i]'hk).val]?.join = some (es'[i]'hi).1 := by
  dsimp only [literalNodeSpec] at h
  split at h
  · simp at h
  · rename_i lens
    have lens' : keys.val.length = values.val.length := by simpa using lens
    obtain ⟨es', hm, hv⟩ := Option.bind_eq_some_iff.mp h
    have hv' := Option.some.inj hv
    simp only [FullVal.map.injEq] at hv'
    subst hv'
    obtain ⟨len, at_⟩ := mapM_some hm
    simp only [List.length_zip, lens', Nat.min_self] at len
    refine ⟨es', rfl, by rw [len, lens'], fun i hi hk => ?_⟩
    have := at_ i (by simp [lens']; omega) hi
    simp only [List.getElem_zip] at this
    cases ha : pre[(keys.val[i]'hk).val]?.join with
    | none => simp [ha] at this
    | some a =>
      cases hb : pre[(values.val[i]'(by omega)).val]?.join with
      | none => simp [ha, hb] at this
      | some b =>
        simp [ha, hb] at this
        rw [← this]

/-- **Literal map keys are distinct.** On a pool `first_wide_pool_node` accepts, the keys of every
map value of the literal table are pairwise distinct once maps are erased, hence distinct in the
pool's order and after maps are made canonical (`eraseMaps_nodup_of`). -/
theorem literal_map_keys_nodup {p : ssa.SsaProgram} {q : Usize}
    (h : BeamcCore.Lift.ssa.program.first_wide_pool_node p = ok q)
    (ge : p.literals.val.length ≤ q.val) {k : Nat} {es : List (FullVal × FullVal)}
    (hk : litVal p k = some (.map es)) :
    (es.map (eraseMaps ∘ Prod.fst)).Nodup := by
  have checked := BeamcProofs.Top.NarrowLiterals.first_wide_pool_node_checked h ge
  have narrow : ∀ k (hk : k < p.literals.val.length), PoolNodeOk p.literals.val[k] k :=
    fun k hk => (checked k hk).1
  have pool : PoolOk p := ⟨narrow, fun k hk => literalTable_values narrow k hk⟩
  have kl : k < p.literals.val.length := by
    by_contra nk
    have : (literalTable p)[k]? = none := by
      rw [Array.getElem?_eq_none]; rw [literalTable_size]; omega
    simp [litVal, this] at hk
  obtain ⟨pre, -, agree, eq⟩ := slot (p := p) (List.getElem?_eq_getElem kl)
  rw [hk] at eq
  have kd := checked k kl
  obtain ⟨-, k', k'v, distinct⟩ := kd
  subst k'v
  have nk := narrow k'.val kl
  generalize hn : p.literals.val[k'.val] = node at eq nk distinct
  cases node with
  | Map keys values =>
    obtain ⟨es, rfl, lenEs, keyVal⟩ := spec_map_keys eq.symm
    refine canonPairs_nodup_of ?_
    obtain ⟨-, keysBelow, -⟩ := nk
    unfold BeamcCore.Lift.ssa.program.map_keys_distinct at distinct
    obtain ⟨ln, hln, distinct⟩ := (bind_eq_ok _ _ _).mp distinct
    obtain ⟨_, rfl⟩ := slice_index_ok hln
    simp only [deref_val, hn] at distinct
    unfold BeamcCore.Lift.ssa.program.map_keys_distinct_loop0 at distinct
    have pairs := outer_loop (true, 0#usize) true distinct rfl
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt same
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, Function.comp_apply] at same
    have hik : i < keys.val.length := by omega
    have hjk : j < keys.val.length := by omega
    have lf := pairs i j hik hjk (by simp) lt
    have vi := keyVal i hi hik
    have vj := keyVal j hj hjk
    rw [agree _ (keysBelow _ (List.getElem_mem _))] at vi vj
    have se : SameErased p (keys.val[i]'hik).val (keys.val[j]'hjk).val := by
      intro va vb ha hb
      rw [ha] at vi; rw [hb] at vj
      cases Option.some.inj vi; cases Option.some.inj vj
      exact same
    exact absurd (lit_same_true pool se lf) (by simp)
  | _ =>
    have kv := kind_of_spec nk eq.symm
    simp [kind, nodeKind] at kv
    all_goals first | exact absurd nk id | simp at kv


/-- **From a certified `check_narrow`.** The certified build's narrow check accepting the program
gives every map of the literal table pairwise distinct keys after `eraseMaps`. -/
theorem literal_map_keys_nodup_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {p : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog p true = ok (.Ok ()))
    {k : Nat} {es : List (FullVal × FullVal)} (hk : litVal p k = some (.map es)) :
    (es.map (eraseMaps ∘ Prod.fst)).Nodup := by
  obtain ⟨-, -, _, -, -, _, -, -, _, -, -, q, hq, ge, -⟩ := BeamcProofs.Top.Narrow.check_narrow_ok' h
  exact literal_map_keys_nodup hq ge hk

/-- **Literal map keys are distinct, in the literal's own order** (`FullRepr.flatMap`'s `ks.Nodup`
for the literal-area object, LIT-VALUE-KINDS): on a pool `first_wide_pool_node` accepts, the values
of a map node's keys, in the node's order, are pairwise distinct (`lit_same` refuses two keys that
may be the same value, and equal values are the same once maps are erased). -/
theorem literal_map_pool_keys_nodup {p : ssa.SsaProgram} {q : Usize}
    (h : BeamcCore.Lift.ssa.program.first_wide_pool_node p = ok q)
    (ge : p.literals.val.length ≤ q.val) {j : Nat} {keys values : alloc.vec.Vec U32}
    (hn : p.literals.val[j]? = some (.Map keys values)) {ks : List FullVal}
    (hks : List.Forall₂ (fun (id : U32) v => litVal p id.val = some v) keys.val ks) :
    ks.Nodup := by
  have checked := BeamcProofs.Top.NarrowLiterals.first_wide_pool_node_checked h ge
  have narrow : ∀ k (hk : k < p.literals.val.length), PoolNodeOk p.literals.val[k] k :=
    fun k hk => (checked k hk).1
  have pool : PoolOk p := ⟨narrow, fun k hk => literalTable_values narrow k hk⟩
  have kl : j < p.literals.val.length := (List.getElem?_eq_some_iff.mp hn).1
  have hnode : p.literals.val[j] = .Map keys values := by
    rw [List.getElem?_eq_getElem kl] at hn; exact Option.some.inj hn
  obtain ⟨-, k', k'v, distinct⟩ := checked j kl
  subst k'v
  unfold BeamcCore.Lift.ssa.program.map_keys_distinct at distinct
  obtain ⟨ln, hln, distinct⟩ := (bind_eq_ok _ _ _).mp distinct
  obtain ⟨_, rfl⟩ := slice_index_ok hln
  simp only [deref_val, hnode] at distinct
  unfold BeamcCore.Lift.ssa.program.map_keys_distinct_loop0 at distinct
  have pairs := outer_loop (true, 0#usize) true distinct rfl
  have len := hks.length_eq
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i i' hi hi' lt same
  have hik : i < keys.val.length := by omega
  have hjk : i' < keys.val.length := by omega
  have lf := pairs i i' hik hjk (by simp) lt
  have vi : litVal p (keys.val[i]'hik).val = some (ks[i]'hi) := by
    have := List.forall₂_iff_get.mp hks; exact this.2 i hik hi
  have vj : litVal p (keys.val[i']'hjk).val = some (ks[i']'hi') := by
    have := List.forall₂_iff_get.mp hks; exact this.2 i' hjk hi'
  have se : SameErased p (keys.val[i]'hik).val (keys.val[i']'hjk).val := by
    intro va vb ha hb
    rw [ha] at vi; rw [hb] at vj
    cases Option.some.inj vi; cases Option.some.inj vj
    rw [same]
  exact absurd (lit_same_true pool se lf) (by simp)

/-- `literal_map_pool_keys_nodup` from a certified `check_narrow`. -/
theorem literal_map_pool_keys_nodup_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram}
    {p : ssa.SsaProgram} (h : BeamcCore.Lift.ssa.program.check_narrow prog p true = ok (.Ok ()))
    {j : Nat} {keys values : alloc.vec.Vec U32} (hn : p.literals.val[j]? = some (.Map keys values))
    {ks : List FullVal} (hks : List.Forall₂ (fun (id : U32) v => litVal p id.val = some v) keys.val ks) :
    ks.Nodup := by
  obtain ⟨-, -, _, -, -, _, -, -, _, -, -, q, hq, ge, -⟩ := BeamcProofs.Top.Narrow.check_narrow_ok' h
  exact literal_map_pool_keys_nodup hq ge hn hks

end BeamcProofs.Top.LiteralMapKeys
