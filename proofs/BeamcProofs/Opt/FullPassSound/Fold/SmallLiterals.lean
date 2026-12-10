import BeamcProofs.Abi
-- Keeps the `Spec/Value` ↔ `beamc_core::abi` guard in the default build: this file relies on
-- the spec's fixnum range (`fixMin` / `fixMax`) agreeing with `abi::encode_small`.
import BeamcProofs.Spec.ValueAbi
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeValues
import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open FactsProofs (gamma)

/-- The literal condition is the production `opt::wf` check. The
control-flow verifier does not check this encoding bound. -/
def EncodableSmallLiterals (fn : ssa.SsaFunction) : Prop :=
  ∀ {block : ssa.SsaBlock} {dst : ssa.ValId} {value : I64},
    block ∈ fn.blocks.val → ssa.SsaInstr.ConstSmall dst value ∈ block.instrs.val →
    ∃ word, abi.encode_small value = ok (some word)

theorem small_literal_fits {value : I64} {word : U64}
    (encoded : abi.encode_small value = ok (some word)) :
    fixMin ≤ value.val ∧ value.val ≤ fixMax := by
  have same : abi.encode_small value = beamc_core.abi.encode_small value := by
    simp only [abi.encode_small, beamc_core.abi.encode_small, abi.SMALL_SHIFT, abi.TAG_SMALL,
      beamc_core.abi.SMALL_SHIFT, beamc_core.abi.TAG_SMALL]
  rw [same] at encoded
  have spec := BeamcProofs.Abi.encode_small_spec value
  split at spec
  · assumption
  · rw [encoded] at spec
    cases Result.ok_injective spec

/-- The reference unbox of the original legal literal is the exact bit
pattern used by Peephole's inserted `ConstSmall`. -/
theorem unbox_of_encoded_literal (runtime : Runtime World) (caller : Nat)
    (process : Process World) {value : I64} {word : U64}
    (encoded : abi.encode_small value = ok (some word)) :
    Prim.eval runtime caller process .unboxI64 [.int value.val] =
      .values [.i64 (Int64.ofInt value.val)] process [] := by
  have bounds := small_literal_fits encoded
  change (if fixMin ≤ value.val ∧ value.val ≤ fixMax
    then PrimOutcome.values [.i64 (Int64.ofInt value.val)] process []
    else .failed ⟨.error, .atom atomBadarg, .nil⟩ process []) = _
  rw [ite_eq_left bounds]

/-- A numerically valid fact inside the production fixnum domain makes
cancellation of the following unbox legal. -/
theorem unbox_box_with_range (runtime : Runtime World) (caller : Nat)
    (process : Process World) (raw : Int64) {low high : I64}
    (wellFormed : fixMin ≤ low.val ∧ high.val ≤ fixMax)
    (known : gamma (.SmallInt low high) (factValue (.i64 raw))) :
    Prim.eval runtime caller process .unboxI64 [.int raw.toInt] = .values [.i64 raw] process [] :=
  unbox_after_box runtime caller process raw
    ⟨wellFormed.1.trans known.1, known.2.trans wellFormed.2⟩

end BeamcProofs.Opt.FullPassSound.Fold
