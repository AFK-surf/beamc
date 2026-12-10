/-
`FullRepr` (G2): how a machine word represents a lowered-SSA value of a given lane type, over a
**heap view** (MachEv r4 design, `machev-design-r4.md` §1, §4).

* `HeapView`: what a representation may read. `stable` holds heap words (MachEv's `heapView`:
  the young generation below the heap top, the heap outside it, the constant area; not the
  stack); `bins` holds the off-heap binary payloads, which only grow. The `legacy` encodings never
  read a heap match context, whose `remaining` / `position` words are the only heap words the
  process mutates in place. MachEv builds the view from its state; this file does not depend on
  MachEv.
* `FullRepr h w v`: an inductive with one constructor per encoding family. Today only `legacy`:
  the tagged-term encoding of `beamc_core::abi`, reused from the legacy refinement `RefinesVal`
  and lifted to `FullVal` (`RefinesLegacyWord`). Match contexts, references and remote
  identities are added as constructors later.
* `LaneRepr`: raw lanes. `I64` is the word's two's-complement value, `F64` its bits, `Bool` is
  `0` / `1` (the only lane that uses `.bool`; a `Term` boolean is an atom, `fullRepr_not_bool`).
  `RawHeapPtr` is never related.

Results: monotonicity in the view (`FullRepr.mono`: a larger stable view and more binaries keep
every representation, the fact the non-collecting runtime rows rely on), the immediates the F0
fragment uses, and that the immediates hold in every view.
-/
import BeamcProofs.Spec.FullValue
import BeamcProofs.Sim.MachToIsa.Memory
import BeamcCore.Opt.Types

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-- The machine memory as a word memory: every 8-byte aligned address reads the little-endian
word stored there. MachEv restricts it to the stable regions to build a `HeapView`. -/
def Memory.words (m : Memory) : Mem := fun a =>
  if a % 8 = 0 ∧ a < 2 ^ 64 then some (UInt64.ofNat (m.read64 (BitVec.ofNat 64 a)).toNat) else none

/-- A machine word as the `UInt64` of the term encoding. -/
def wordU (w : BitVec 64) : UInt64 := UInt64.ofNat w.toNat

/-- What a representation may read: the stable words and the off-heap binary payloads (by
binary address, the bytes up to the published length). -/
structure HeapView where
  stable : Mem
  bins : Nat → Option (List UInt8)

/-- `h ≤ h'`: every stable word and every binary payload of `h` is still there in `h'`. -/
def HeapView.Le (h h' : HeapView) : Prop :=
  (∀ a x, h.stable a = some x → h'.stable a = some x) ∧
  (∀ a bs, h.bins a = some bs → h'.bins a = some bs)

/-- `FullRepr h w v`: word `w` represents the term `v` in heap view `h`. -/
inductive FullRepr (h : HeapView) : BitVec 64 → FullVal → Prop where
  /-- The tagged-term encoding of the legacy refinement (immediates, cons, tuples, boxed floats,
  bignums), read from the stable words. -/
  | legacy {w : BitVec 64} {v : FullVal} : RefinesLegacyWord h.stable (wordU w) v → FullRepr h w v

/-- The representation of a value of lane type `t` (`ssa::ValType`). -/
def LaneRepr (h : HeapView) : BeamcCore.Opt.ssa.ValType → BitVec 64 → FullVal → Prop
  | .Term, w, v => FullRepr h w v
  | .I64, w, v => v = .i64 (Int64.ofInt w.toInt)
  | .F64, w, v => v = .f64 (wordU w)
  | .Bool, w, v => (w = 0 ∧ v = .bool false) ∨ (w = 1 ∧ v = .bool true)
  | .RawHeapPtr, _, _ => False

/-! ## Monotonicity -/

mutual
theorem RefinesVal.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {w : UInt64} {v : Val}, RefinesVal m w v → RefinesVal m' w v
  | _, _, .small h => .small h
  | _, _, .atom h => .atom h
  | _, _, .nil => .nil
  | _, _, .pid h => .pid h
  | _, _, .cons al lt hh ht rh rt =>
    .cons al lt (sub _ _ hh) (sub _ _ ht) (RefinesVal.mono sub rh) (RefinesVal.mono sub rt)
  | _, _, .tuple al lt ln hd es => .tuple al lt ln (sub _ _ hd) (RefinesElems.mono sub es)
  | _, _, .float al lt hd hb => .float al lt (sub _ _ hd) (sub _ _ hb)
  | _, _, .bignum al lt nf ln hd ls lv =>
    .bignum al lt nf ln (sub _ _ hd) (RefinesLimbs.mono sub ls) lv

theorem RefinesElems.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {a : Nat} {es : List Val}, RefinesElems m a es → RefinesElems m' a es
  | _, _, .nil => .nil
  | _, _, .cons hw re rs => .cons (sub _ _ hw) (RefinesVal.mono sub re) (RefinesElems.mono sub rs)

theorem RefinesLimbs.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {a : Nat} {ls : List UInt64}, RefinesLimbs m a ls → RefinesLimbs m' a ls
  | _, _, .nil => .nil
  | _, _, .cons hw rs => .cons (sub _ _ hw) (RefinesLimbs.mono sub rs)
end

/-- **Monotonicity.** A representation survives any growth of the view: the non-collecting
runtime rows only add stable words and binaries, so every live value keeps its representation. -/
theorem FullRepr.mono {h h' : HeapView} (le : h.Le h') {w : BitVec 64} {v : FullVal}
    (r : FullRepr h w v) : FullRepr h' w v := by
  cases r with
  | legacy r =>
    obtain ⟨old, rv, eq⟩ := r
    exact .legacy ⟨old, RefinesVal.mono le.1 rv, eq⟩

/-! ## No raw boolean in the `Term` lane -/

theorem ofVal_ne_bool (old : Val) (b : Bool) : FullVal.ofVal old ≠ .bool b := by
  cases old <;> simp [FullVal.ofVal]

/-- A `Term` word never represents a raw boolean: `.bool` is only the `Bool` lane's. -/
theorem fullRepr_not_bool {h : HeapView} {w : BitVec 64} {b : Bool} :
    ¬ FullRepr h w (.bool b) := by
  intro r
  cases r with
  | legacy r =>
    obtain ⟨old, _, eq⟩ := r
    exact ofVal_ne_bool old b eq

/-! ## Immediates -/

theorem fullRepr_small {h : HeapView} {n : Int} (hn : IsFixnum n) :
    FullRepr h (BitVec.ofNat 64 (encodeSmall n).toNat) (.int n) := by
  refine .legacy ⟨.int n, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 (encodeSmall n).toNat) = encodeSmall n := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.small hn

theorem fullRepr_atom {h : HeapView} {id : Nat} (hid : id < 2 ^ 32) :
    FullRepr h (BitVec.ofNat 64 (encodeAtom id).toNat) (.atom id) := by
  refine .legacy ⟨.atom id, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 (encodeAtom id).toNat) = encodeAtom id := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.atom hid

theorem fullRepr_nil {h : HeapView} :
    FullRepr h (BitVec.ofNat 64 termNil.toNat) .nil := by
  refine .legacy ⟨.nil, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 termNil.toNat) = termNil := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.nil

end BeamcProofs.Sim
