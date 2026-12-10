/-
`FullRepr` (G2): how a machine word represents a lowered-SSA value of a given lane type, over the
machine's byte memory.

* `Term` lane: the tagged-term encoding of `beamc_core::abi`, reused from the legacy refinement
  `RefinesVal` (immediates bit-exact, boxed / list values through the objects they point to) and
  lifted to `FullVal` by `FullVal.ofVal` (`RefinesLegacyWord`). The memory is read through
  `Memory.words` (aligned 64-bit little-endian words).
* Raw lanes: `I64` is the word's two's-complement value, `F64` its bits, `Bool` is `0` / `1`.
* `RawHeapPtr` has no `FullVal` meaning; it is never related (functions using it are outside the
  checked fragment).

Definitions plus the representation lemmas of the immediates the F0 fragment uses; the heap
lemmas (frame / other-object writes preserve a representation, fresh allocation) come next.
-/
import BeamcProofs.Spec.FullValue
import BeamcProofs.Sim.MachToIsa.Memory
import BeamcCore.Opt.Types

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-- The machine memory as the word memory of the term refinement: every 8-byte aligned address
reads the little-endian word stored there. -/
def Memory.words (m : Memory) : Mem := fun a =>
  if a % 8 = 0 ∧ a < 2 ^ 64 then some (UInt64.ofNat (m.read64 (BitVec.ofNat 64 a)).toNat) else none

/-- A machine word as the `UInt64` of the term encoding. -/
def wordU (w : BitVec 64) : UInt64 := UInt64.ofNat w.toNat

/-- `FullRepr m w v`: word `w` represents the term `v` in memory `m`. -/
def FullRepr (m : Memory) (w : BitVec 64) (v : FullVal) : Prop :=
  RefinesLegacyWord m.words (wordU w) v

/-- The representation of a value of lane type `t` (`ssa::ValType`). -/
def LaneRepr (m : Memory) : BeamcCore.Opt.ssa.ValType → BitVec 64 → FullVal → Prop
  | .Term, w, v => FullRepr m w v
  | .I64, w, v => v = .i64 (Int64.ofInt w.toInt)
  | .F64, w, v => v = .f64 (wordU w)
  | .Bool, w, v => (w = 0 ∧ v = .bool false) ∨ (w = 1 ∧ v = .bool true)
  | .RawHeapPtr, _, _ => False

theorem fullRepr_small {m : Memory} {n : Int} (h : IsFixnum n) :
    FullRepr m (BitVec.ofNat 64 (encodeSmall n).toNat) (.int n) := by
  refine ⟨.int n, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 (encodeSmall n).toNat) = encodeSmall n := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.small h

theorem fullRepr_atom {m : Memory} {id : Nat} (h : id < 2 ^ 32) :
    FullRepr m (BitVec.ofNat 64 (encodeAtom id).toNat) (.atom id) := by
  refine ⟨.atom id, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 (encodeAtom id).toNat) = encodeAtom id := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.atom h

theorem fullRepr_nil {m : Memory} :
    FullRepr m (BitVec.ofNat 64 termNil.toNat) .nil := by
  refine ⟨.nil, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 termNil.toNat) = termNil := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.nil

/-- An immediate (small, atom, nil, pid) does not read memory: its representation holds in every
memory. -/
theorem fullRepr_immediate_any {m m' : Memory} {w : BitVec 64} {v : FullVal}
    (h : ∃ old, RefinesVal m.words (wordU w) old ∧ FullVal.ofVal old = v ∧
      (∀ mem, RefinesVal mem (wordU w) old)) :
    FullRepr m' w v := by
  obtain ⟨old, _, hv, hall⟩ := h
  exact ⟨old, hall _, hv⟩

end BeamcProofs.Sim
