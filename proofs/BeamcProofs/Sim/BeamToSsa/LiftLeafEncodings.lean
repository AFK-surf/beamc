import BeamcCore.Lift.Funs
import BeamcProofs.Frontend.DecodeValues
import BeamcProofs.ScalarEval
import BeamcProofs.Opt.EscapeCommon

/-!
**`READ-LEAF-ENC`: the production encoders of integer leaves** (workstream D, G4).

`int_node v` (`ssa/program.rs`) is `Small v` when `v` fits a small, else the sign and the
little-endian magnitude bytes of `v`. `bigint_node be` reads the module's big-endian two's
complement bytes, negates them when the sign bit is set, and trims the high zero bytes. Both
denote, through `CoreToFullSsa.literalTable`'s leaf arm (`LeafValue`), the reference integer:
`v` itself, and the integer `Frontend.immediate` decodes from `.BigInt be` (`signedBytes`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Ssa (bind_eq_ok push_ok sidx_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

/-- The integer a leaf node denotes: `CoreToFullSsa.literalTable`'s leaf arm for integers
(`LiftReadPrefix.LeafValue` with an `.int` value). -/
inductive LeafInt : ssa.LitNode → Int → Prop
  | small (n : I64) : LeafInt (.Small n) n.val
  | big (negative : Bool) (bytes : alloc.vec.Vec U8) :
      LeafInt (.BigInt negative bytes)
        (let magnitude : Int := (bytes.val.foldr (fun byte total => total * 256 + byte.val) 0 : Nat)
          if negative then -magnitude else magnitude)

/-! ### Little-endian magnitudes -/

/-- The magnitude of little-endian bytes (the fold of `LeafValue.big`). -/
def littleMag : List U8 → Nat
  | [] => 0
  | b :: l => littleMag l * 256 + b.val

theorem littleMag_foldr (l : List U8) :
    l.foldr (fun byte total => total * 256 + byte.val) 0 = littleMag l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [littleMag, ih]

theorem littleMag_append (a b : List U8) :
    littleMag (a ++ b) = littleMag a + 256 ^ a.length * littleMag b := by
  induction a with
  | nil => simp [littleMag]
  | cons x xs ih =>
    simp only [List.cons_append, littleMag, ih, List.length_cons, Nat.pow_succ]
    ring

theorem littleMag_lt (l : List U8) : littleMag l < 256 ^ l.length := by
  induction l with
  | nil => simp [littleMag]
  | cons b l ih =>
    simp only [littleMag, List.length_cons, Nat.pow_succ]
    have := b.hBounds
    have hb : b.val < 256 := by simpa using b.hBounds
    nlinarith

/-- A big-endian fold is the little-endian magnitude of the reversed bytes. -/
theorem foldl_bigEndian (l : List U8) (acc : Nat) :
    l.foldl (fun n b => n * 256 + b.val) acc = acc * 256 ^ l.length + littleMag l.reverse := by
  induction l generalizing acc with
  | nil => simp [littleMag]
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, littleMag_append, List.length_reverse]
    simp only [littleMag, List.length_cons, Nat.pow_succ]
    ring

/-- High zero bytes add nothing. -/
theorem littleMag_take_of_zeros (l : List U8) (n : Nat)
    (zeros : ∀ j (h : j < l.length), n ≤ j → l[j].val = 0) :
    littleMag (l.take n) = littleMag l := by
  have rest : littleMag (l.drop n) = 0 := by
    have : ∀ (m : Nat) (r : List U8), (∀ j (h : j < r.length), r[j].val = 0) → littleMag r = 0 := by
      intro _ r all
      induction r with
      | nil => rfl
      | cons x xs ih =>
        simp only [littleMag]
        have hx := all 0 (by simp)
        have hxs := ih (fun j h => by
          have := all (j + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using this)
        simp at hx
        rw [hxs, hx]
    exact this 0 _ (fun j h => by
      rw [List.getElem_drop]
      exact zeros _ _ (by omega))
  conv_rhs => rw [← List.take_append_drop n l]
  rw [littleMag_append, rest]
  simp

/-! ### Scalar steps -/

private theorem u64_low_byte (m : U64) :
    (UScalar.cast .U8 (m &&& 255#u64)).val = m.val % 256 := by
  rw [UScalar.cast_val_eq, UScalar.val_and]
  have : (255#u64 : U64).val = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.mod_mod_of_dvd]

private theorem u64_shr8 (m : U64) {m' : U64} (run : m >>> 8#i32 = ok m') : m'.val = m.val / 256 := by
  rw [BeamcProofs.ushr_lit m 8 (by decide) (by decide) (by decide)] at run
  obtain rfl := Result.ok_injective run
  show (m.bv >>> 8).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem u16_low_byte (v : U16) :
    (UScalar.cast .U8 (v &&& 255#u16)).val = v.val % 256 := by
  rw [UScalar.cast_val_eq, UScalar.val_and]
  have : (255#u16 : U16).val = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.mod_mod_of_dvd]

private theorem u16_shr8 (v : U16) {v' : U16} (run : v >>> 8#i32 = ok v') : v'.val = v.val / 256 := by
  rw [BeamcProofs.ushr_lit v 8 (by decide) (by decide) (by decide)] at run
  obtain rfl := Result.ok_injective run
  show (v.bv >>> 8).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem u8_not_u16 (x : U8) : (UScalar.cast .U16 (~~~x)).val = 255 - x.val := by
  rw [UScalar.cast_val_eq]
  show (~~~x.bv).toNat % 2 ^ 16 = _
  rw [BitVec.toNat_not]
  have := x.hBounds
  have hx : x.val < 256 := by simpa using x.hBounds
  change (2 ^ 8 - 1 - x.val) % 2 ^ 16 = 255 - x.val
  omega

private theorem u8_sign (x : U8) : ((x &&& 128#u8) != 0#u8) = decide (128 ≤ x.val) := by
  have hx : x.val < 256 := by simpa using x.hBounds
  have key : ∀ n < 256, (n &&& 128 ≠ 0 ↔ 128 ≤ n) := by decide +kernel
  have val : (x &&& 128#u8).val = x.val &&& 128 := UScalar.val_and _ _
  by_cases h : 128 ≤ x.val
  · have ne : (x &&& 128#u8) ≠ 0#u8 := by
      intro eq
      have := congrArg UScalar.val eq
      rw [val] at this
      exact (key _ hx).mpr h (by simpa using this)
    simp [ne, h]
  · have eq : (x &&& 128#u8) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [val]
      have := mt (key _ hx).mp h
      simpa using this
    simp [eq, h]

/-! ### `int_node` -/

private theorem int_node_loop_mag (m : U64) (bytes out : alloc.vec.Vec U8)
    (run : int_node_loop m bytes = ok out) :
    littleMag out.val = littleMag bytes.val + 256 ^ bytes.val.length * m.val := by
  unfold int_node_loop at run
  refine loop_success _
    (fun (c : U64 × alloc.vec.Vec U8) =>
      littleMag c.2.val + 256 ^ c.2.val.length * c.1.val = littleMag bytes.val + 256 ^ bytes.val.length * m.val)
    (fun o => littleMag o.val = littleMag bytes.val + 256 ^ bytes.val.length * m.val)
    ?_ ?_ (m, bytes) out rfl run
  · rintro ⟨m0, b0⟩ ⟨m1, b1⟩ inv step
    simp only [int_node_loop.body] at step
    split at step
    · simp only [lift, bind_ok] at step
      obtain ⟨pushed, pushRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨shifted, shiftRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have pushedVal := push_ok _ _ _ pushRun
      have byte := u64_low_byte m0
      have shiftVal := u64_shr8 m0 shiftRun
      simp only at inv ⊢
      rw [pushedVal, littleMag_append, List.length_append, ← inv, shiftVal]
      simp only [littleMag, List.length_singleton, Nat.pow_succ, byte]
      have h := Nat.div_add_mod m0.val 256
      generalize m0.val / 256 = q at h ⊢
      generalize m0.val % 256 = r at h ⊢
      rw [← h]
      ring
    · cases Result.ok_injective step
  · rintro ⟨m0, b0⟩ o inv step
    simp only [int_node_loop.body] at step
    split at step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i small
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have zero : m0.val = 0 := by
        have : ¬ 0 < m0.val := by simpa [UScalar.lt_equiv] using small
        omega
      simpa [zero] using inv

private theorem int_magnitude (v : I64) {mag : U64}
    (run : (if v < 0#i64 then do
        let i ← lift (IScalar.hcast .U64 v)
        core.num.U64.wrapping_neg i
      else ok (IScalar.hcast .U64 v)) = ok mag) :
    (mag.val : Int) = if v < 0#i64 then -v.val else v.val := by
  have lower := v.hmin
  have upper := v.hmax
  split at run
  · rename_i negative
    simp only [lift, bind_ok, core.num.U64.wrapping_neg] at run
    obtain rfl := Result.ok_injective run
    have neg : v.val < 0 := by simpa [IScalar.lt_equiv] using negative
    rw [if_pos negative]
    show (((-(IScalar.hcast .U64 v).bv)).toNat : Int) = _
    rw [BitVec.toNat_neg]
    have cast := IScalar.hcast_val_eq .U64 v
    change (IScalar.hcast .U64 v).bv.toNat = _ at cast
    rw [cast]
    simp only [IScalarTy.numBits, UScalarTy.numBits] at lower upper ⊢
    omega
  · rename_i nonneg
    obtain rfl := Result.ok_injective run
    have pos : 0 ≤ v.val := by
      have : ¬ v.val < 0 := by simpa [IScalar.lt_equiv] using nonneg
      omega
    rw [if_neg nonneg, IScalar.hcast_val_eq]
    simp only [UScalarTy.numBits, IScalarTy.numBits] at lower upper ⊢
    omega

theorem int_node_value {v : I64} {node : ssa.LitNode} (run : int_node v = ok node) :
    LeafInt node v.val := by
  unfold int_node at run
  obtain ⟨small, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases small
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨mag, magRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨bytes, bytesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    have total := int_node_loop_mag mag _ bytes bytesRun
    rw [show (alloc.vec.Vec.new U8).val = [] from rfl] at total
    simp only [littleMag, List.length_nil, pow_zero, one_mul, zero_add] at total
    have value := int_magnitude v magRun
    have shape := LeafInt.big (decide (v < 0#i64)) bytes
    convert shape using 1
    rw [littleMag_foldr, total]
    by_cases negative : v < 0#i64
    · simp only [negative, decide_true, ite_true] at value ⊢
      omega
    · simp only [negative, decide_false, Bool.false_eq_true, ite_false] at value ⊢
      omega
  · obtain rfl := (Result.ok_injective run).symm
    exact .small v

/-! ### `bigint_node` -/

private theorem reverse_loop (be : Slice U8) (le out : alloc.vec.Vec U8) (i : Usize)
    (start : i.val ≤ be.val.length) (pre : le.val = (be.val.drop i.val).reverse)
    (run : bigint_node_loop0 be le i = ok out) : out.val = be.val.reverse := by
  unfold bigint_node_loop0 at run
  refine loop_success _
    (fun (c : alloc.vec.Vec U8 × Usize) => c.2.val ≤ be.val.length ∧ c.1.val = (be.val.drop c.2.val).reverse)
    (fun o => o.val = be.val.reverse)
    ?_ ?_ (le, i) out ⟨start, pre⟩ run
  · rintro ⟨l0, i0⟩ ⟨l1, i1⟩ ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [bigint_node_loop0.body] at step
    split at step
    · rename_i positive
      obtain ⟨j, jRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨x, xRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨l2, pushRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have pos : 0 < i0.val := by simpa [UScalar.lt_equiv] using positive
      have jVal : j.val = i0.val - 1 := by
        have := UScalar.sub_equiv i0 1#usize
        rw [jRun] at this
        simp at this
        omega
      obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ xRun
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ pushRun, inv, List.drop_eq_getElem_cons inside, List.reverse_cons,
        show j.val + 1 = i0.val by omega]
    · cases Result.ok_injective step
  · rintro ⟨l0, i0⟩ o ⟨bound, inv⟩ step
    dsimp only at bound inv ⊢
    simp only [bigint_node_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i zero
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have : i0.val = 0 := by
        have : ¬ 0 < i0.val := by simpa [UScalar.lt_equiv] using zero
        omega
      simpa [this] using inv

/-- The two's complement negation loop: after it, the bytes and the leftover carry sum with the
original magnitude to `256 ^ n`. -/
private theorem negate_loop (orig : List U8) (le out : alloc.vec.Vec U8) (carry : U16) (k : Usize)
    (inv : k.val ≤ orig.length ∧ le.val.length = orig.length ∧ le.val.drop k.val = orig.drop k.val ∧
      carry.val ≤ 1 ∧
      littleMag (le.val.take k.val) + 256 ^ k.val * carry.val + littleMag (orig.take k.val) = 256 ^ k.val)
    (run : bigint_node_loop1 le carry k = ok out) :
    ∃ c : Nat, c ≤ 1 ∧ out.val.length = orig.length ∧
      littleMag out.val + 256 ^ orig.length * c + littleMag orig = 256 ^ orig.length := by
  unfold bigint_node_loop1 at run
  refine loop_success _
    (fun (c : alloc.vec.Vec U8 × U16 × Usize) =>
      c.2.2.val ≤ orig.length ∧ c.1.val.length = orig.length ∧ c.1.val.drop c.2.2.val = orig.drop c.2.2.val ∧
      c.2.1.val ≤ 1 ∧
      littleMag (c.1.val.take c.2.2.val) + 256 ^ c.2.2.val * c.2.1.val + littleMag (orig.take c.2.2.val) =
        256 ^ c.2.2.val)
    (fun o => ∃ c : Nat, c ≤ 1 ∧ o.val.length = orig.length ∧
      littleMag o.val + 256 ^ orig.length * c + littleMag orig = 256 ^ orig.length)
    ?_ ?_ (le, carry, k) out inv run
  · rintro ⟨l0, c0, k0⟩ ⟨l1, c1, k1⟩ ⟨bound, width, rest, carryBit, sum⟩ step
    dsimp only at bound width rest carryBit sum ⊢
    simp only [bigint_node_loop1.body] at step
    split at step
    · rename_i inside
      have inside' : k0.val < l0.val.length := by simpa [UScalar.lt_equiv] using inside
      obtain ⟨y, yRun, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨item, back⟩, mutRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨c2, carryRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, kRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have eqs := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ yRun
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ mutRun
      have kVal := BeamcProofs.Ssa.add1_ok _ _ kRun
      have origAt : l0.val[k0.val] = orig[k0.val]'(by omega) := by
        have := congrArg (fun l : List U8 => l[0]?) rest
        simp only [List.getElem?_drop, Nat.add_zero] at this
        rw [List.getElem?_eq_getElem inside', List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have notVal := u8_not_u16 l0.val[k0.val]
      have vVal : v.val = (255 - (orig[k0.val]'(by omega)).val) + c0.val := by
        have := UScalar.add_equiv (UScalar.cast .U16 (~~~l0.val[k0.val])) c0
        rw [vRun] at this
        rw [this.2.1, notVal, origAt]
      have byteVal := u16_low_byte v
      have carryVal := u16_shr8 v carryRun
      have yBound : (orig[k0.val]'(by omega)).val < 256 := by
        simpa using (orig[k0.val]'(by omega)).hBounds
      simp only [alloc.vec.Vec.set_val_eq] at *
      refine ⟨by omega, by simp [width], ?_, ?_, ?_⟩
      · rw [kVal, List.drop_set_of_lt (by omega : k0.val < k0.val + 1)]
        have := congrArg (List.drop 1) rest
        simpa [List.drop_drop, Nat.add_comm] using this
      · rw [carryVal, vVal]; omega
      · rw [kVal]
        have takeL : (l0.val.set k0.val (UScalar.cast .U8 (v &&& 255#u16))).take (k0.val + 1) =
            l0.val.take k0.val ++ [UScalar.cast .U8 (v &&& 255#u16)] := by
          rw [List.take_add_one, List.getElem?_set_self (by omega)]
          simp [List.take_set_of_le]
        have takeO : orig.take (k0.val + 1) = orig.take k0.val ++ [orig[k0.val]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          rfl
        rw [takeL, takeO, littleMag_append, littleMag_append]
        simp only [List.length_take, littleMag, Nat.min_eq_left (by omega : k0.val ≤ l0.val.length),
          Nat.min_eq_left (by omega : k0.val ≤ orig.length), byteVal, carryVal, Nat.pow_succ]
        have hw := Nat.div_add_mod v.val 256
        rw [vVal] at hw ⊢
        generalize (255 - (orig[k0.val]'(by omega)).val + c0.val) / 256 = q at hw ⊢
        generalize (255 - (orig[k0.val]'(by omega)).val + c0.val) % 256 = r at hw ⊢
        generalize 256 ^ k0.val = P at sum ⊢
        have e1 : P * r + P * 256 * q = P * (255 - (orig[k0.val]'(by omega)).val + c0.val) := by
          rw [← hw]; ring
        have e2 : P * (255 - (orig[k0.val]'(by omega)).val + c0.val) + P * (orig[k0.val]'(by omega)).val =
            P * 255 + P * c0.val := by
          rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
        simp only [Nat.zero_mul, Nat.zero_add]
        linarith
    · cases Result.ok_injective step
  · rintro ⟨l0, c0, k0⟩ o ⟨bound, width, rest, carryBit, sum⟩ step
    dsimp only at bound width rest carryBit sum ⊢
    simp only [bigint_node_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have : k0.val = orig.length := by
        have : ¬ k0.val < l0.val.length := by simpa [UScalar.lt_equiv] using outside
        omega
      rw [this, ← width, List.take_length, width, List.take_length] at sum
      exact ⟨c0.val, carryBit, width, sum⟩

/-- The trim loops: the found length is a cut above which every byte is zero. -/
private theorem trim_loop (le : alloc.vec.Vec U8) (len out : Usize)
    (start : len.val ≤ le.val.length) (zeros : ∀ j (h : j < le.val.length), len.val ≤ j → le.val[j].val = 0)
    (body : (Usize → Result (ControlFlow Usize Usize)))
    (bodyEq : body = fun l => do
      if l > 0#usize then
        let i ← l - 1#usize
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) le i
        if i1 = 0#u8 then ok (ControlFlow.cont i) else ok (ControlFlow.done l)
      else ok (ControlFlow.done l))
    (run : loop body len = ok out) :
    out.val ≤ le.val.length ∧ ∀ j (h : j < le.val.length), out.val ≤ j → le.val[j].val = 0 := by
  subst bodyEq
  refine loop_success _
    (fun (l : Usize) => l.val ≤ le.val.length ∧ ∀ j (h : j < le.val.length), l.val ≤ j → le.val[j].val = 0)
    (fun (l : Usize) => l.val ≤ le.val.length ∧ ∀ j (h : j < le.val.length), l.val ≤ j → le.val[j].val = 0)
    ?_ ?_ len out ⟨start, zeros⟩ run
  · intro l0 l1 ⟨bound, above⟩ step
    split at step
    · rename_i positive
      obtain ⟨j, jRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨x, xRun, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · rename_i isZero
        obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
        have pos : 0 < l0.val := by simpa [UScalar.lt_equiv] using positive
        have jVal : j.val = l0.val - 1 := by
          have := UScalar.sub_equiv l0 1#usize
          rw [jRun] at this
          simp at this
          omega
        obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ xRun
        refine ⟨by omega, fun i h ge => ?_⟩
        by_cases at_j : i = j.val
        · subst at_j
          rw [isZero]; rfl
        · exact above i h (by omega)
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · intro l0 o inv step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · cases Result.ok_injective step
      · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact inv
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact inv

private theorem trimmed {le out : alloc.vec.Vec U8} {len : Usize}
    (cut : len.val ≤ le.val.length ∧ ∀ j (h : j < le.val.length), len.val ≤ j → le.val[j].val = 0)
    (run : alloc.vec.Vec.resize core.clone.CloneU8 le len 0#u8 = ok out) :
    littleMag out.val = littleMag le.val := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU8 le len 0#u8 rfl
  rw [run] at spec
  have resized : out.val = le.val.resize len.val 0#u8 := (WP.spec_ok out).mp spec
  rw [resized, List.resize]
  simp only [ge_iff_le, Nat.zero_le, ite_true, Nat.sub_eq_zero_of_le cut.1, List.replicate_zero,
    List.append_nil]
  exact littleMag_take_of_zeros _ _ cut.2

theorem bigint_node_value {bytes : alloc.vec.Vec U8} {node : ssa.LitNode} {link : Frontend.Linkage}
    {m : beam.BeamModule} {literals : List (Option FullVal)} {x : FullVal}
    (run : bigint_node (alloc.vec.Vec.deref bytes) = ok node)
    (decoded : Frontend.immediate link m literals (.BigInt bytes) = some x) :
    ∃ i, x = .int i ∧ LeafInt node i := by
  obtain ⟨first, rest, shape⟩ : ∃ first rest, bytes.val = first :: rest := by
    cases h : bytes.val with
    | nil =>
      have : Frontend.immediate link m literals (.BigInt bytes) = none := by
        show Option.map _ (Option.bind bytes.val.head? _) = none
        rw [h]; rfl
      rw [this] at decoded; cases decoded
    | cons f r => exact ⟨f, r, rfl⟩
  -- The reference value: the big-endian magnitude, minus `256 ^ n` when the sign bit is set.
  have reference : x = .int (if 128 ≤ first.val
      then (littleMag bytes.val.reverse : Int) - 256 ^ bytes.val.length
      else (littleMag bytes.val.reverse : Int)) := by
    have unfolded : Frontend.immediate link m literals (.BigInt bytes) =
        some (.int (if 128 ≤ first.val
          then ((bytes.val.foldl (fun n b => n * 256 + b.val) 0 : Nat) : Int) - 256 ^ bytes.val.length
          else ((bytes.val.foldl (fun n b => n * 256 + b.val) 0 : Nat) : Int))) := by
      show Option.map _ (Option.bind bytes.val.head? _) = _
      rw [shape]
      by_cases sign : 128 ≤ first.val <;> simp [sign, shape]
    rw [unfolded, foldl_bigEndian, Nat.zero_mul, Nat.zero_add] at decoded
    exact (Option.some.inj decoded).symm
  have length : (alloc.vec.Vec.deref bytes).val.length = bytes.val.length := by simp
  unfold bigint_node at run
  obtain ⟨b, bRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.slice.Slice.is_empty] at bRun
  obtain rfl := (Result.ok_injective bRun).symm
  obtain ⟨negative, negRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have negVal : negative = decide (128 ≤ first.val) := by
    split at negRun
    · rename_i empty
      simp [Slice.length, shape] at empty
    · obtain ⟨i, iRun, negRun⟩ := (bind_eq_ok _ _ _).mp negRun
      simp only [lift, bind_ok] at negRun
      obtain rfl := (Result.ok_injective negRun).symm
      obtain ⟨_, rfl⟩ := sidx_ok _ _ _ iRun
      rw [u8_sign]
      simp [shape]
  obtain ⟨le1, le1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have reversed : le1.val = bytes.val.reverse := by
    have := reverse_loop _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) le1Run
    simpa using this
  have total : littleMag le1.val = littleMag bytes.val.reverse := by rw [reversed]
  have width : le1.val.length = bytes.val.length := by rw [reversed, List.length_reverse]
  subst negVal
  by_cases sign : 128 ≤ first.val
  · rw [if_pos (by simpa using sign)] at run
    obtain ⟨le2, le2Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨len1, len1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨le3, le3Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    obtain ⟨c, carryBit, width2, sum⟩ := negate_loop le1.val le1 le2 1#u16 0#usize
      ⟨by simp, rfl, rfl, by decide, by simp [littleMag]⟩ le2Run
    have positive : 0 < littleMag le1.val := by
      rw [total, shape, List.reverse_cons, littleMag_append]
      simp only [littleMag]
      have : 0 < 256 ^ (List.length (List.reverse rest)) := Nat.pow_pos (by decide)
      have : 128 ≤ first.val := sign
      nlinarith
    have noCarry : c = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carryBit with h | h
      · exact h
      · subst h; omega
    subst noCarry
    have cut := trim_loop le2 (alloc.vec.Vec.len le2) len1 (by rw [alloc.vec.Vec.len_val])
      (fun j h ge => by
        have same : le2.length = le2.val.length := rfl
        rw [alloc.vec.Vec.len_val] at ge
        exact absurd h (by omega))
      (fun len => bigint_node_loop2.body le2 len) (by funext l; rfl)
      (by unfold bigint_node_loop2 at len1Run; exact len1Run)
    have final := trimmed cut le3Run
    refine ⟨_, reference, ?_⟩
    have big := LeafInt.big (decide (128 ≤ first.val)) le3
    convert big using 1
    rw [littleMag_foldr, final]
    simp only [sign, decide_true, ite_true]
    rw [width] at sum
    have nat : littleMag le2.val + littleMag bytes.val.reverse = 256 ^ bytes.val.length := by
      rw [← total]; simpa using sum
    have key : (littleMag le2.val : Int) + littleMag bytes.val.reverse = 256 ^ bytes.val.length := by
      exact_mod_cast nat
    linarith
  · rw [if_neg (by simpa using sign)] at run
    obtain ⟨len1, len1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨le2, le2Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    have cut := trim_loop le1 (alloc.vec.Vec.len le1) len1 (by rw [alloc.vec.Vec.len_val])
      (fun j h ge => by
        have same : le1.length = le1.val.length := rfl
        rw [alloc.vec.Vec.len_val] at ge
        exact absurd h (by omega))
      (fun len => bigint_node_loop3.body le1 len) (by funext l; rfl)
      (by unfold bigint_node_loop3 at len1Run; exact len1Run)
    have final := trimmed cut le2Run
    refine ⟨_, reference, ?_⟩
    have big := LeafInt.big (decide (128 ≤ first.val)) le2
    convert big using 1
    rw [littleMag_foldr, final, total]
    simp [sign]

end BeamcProofs.Sim.BeamToSsa.LiftLeafEncodings
