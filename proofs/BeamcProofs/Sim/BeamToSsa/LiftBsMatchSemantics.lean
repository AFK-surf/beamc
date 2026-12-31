import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcCore.Lift.Funs

/-!
The command semantics of a combined bit match (`bs_match`, opcode 182) that G4-bsmatch owns: the
source piece (`Frontend.lowerMatchCommand`) and the row the lifter emits for it
(`FnLift.lift_bs_match_command`, `lift.rs`) agree on the match context, for `ensure_exactly`
(`BsEnsureExactly` is the tail test), `=:=` (`BsEqual` is `bsMatchBits` of the same big-endian
literal), both `ensure` forms on a live context, and the oversized-`ensure` branch of the lifter
(`unsigned_overflow`), which no `.Unsigned` operand takes.
-/

set_option maxHeartbeats 1000000

namespace BeamcProofs.Sim.BeamToSsa.LiftBsMatch

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted

variable {World : Type}

local macro "unfold_prim " field:ident : tactic =>
  let actual := Lean.mkIdent (Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (`BeamcProofs.Spec ++ field.getId))
  `(tactic| unfold $actual:ident)

/-- The `badarg` error a failed bit-syntax test raises. -/
def badargError : BeamcProofs.Spec.Exception := ⟨.error, .atom atomBadarg, .nil⟩

/-- **`ensure_exactly` on a live context.** The lifter's tail test (`BsEnsureExactly`, translated
to `bsTestTail`) answers `remaining == width`, and the source piece `bsEnsure width none` returns
exactly when it is `true` and fails otherwise; neither changes the process. With a fail label both
sides take the same edge: the source jumps on failure, the target branches on `false`. (Off a live
context the source is `.malformed`, which `SafeFrom` excludes.) -/
theorem ensureExactly_live (runtime : Runtime World) (caller : Nat) {process : Process World}
    {address width : Nat} {ctx : MatchCtx} (live : process.heap[address]? = some ctx) :
    Prim.eval runtime caller process (.bsTestTail width) [.matchCtx address] =
        .values [.bool (ctx.remaining == width)] process ∧
      Prim.eval runtime caller process (.bsEnsure width none) [.matchCtx address] =
        if ctx.remaining == width then .values [] process else .failed badargError process := by
  refine ⟨Prim.eval_bsTestTail_live runtime caller live, ?_⟩
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  simp only [live, Option.map_some]
  first | rfl | (split <;> simp_all <;> rfl)

/-- **`ensure_at_least` on a live context.** The lifter's test (`BsEnsureAtLeast`, translated to
the unboxed `bsEnsureAtLeast`) answers the Boolean `enough`, and the source piece
`bsEnsure width (some unit)` returns exactly when it is `true` and fails otherwise; neither changes
the process. (Off a live context the source is `.malformed`, which `SafeFrom` excludes.) -/
theorem ensureAtLeast_live (runtime : Runtime World) (caller : Nat) {process : Process World}
    {address width unit : Nat} {ctx : MatchCtx} (live : process.heap[address]? = some ctx) :
    let enough := decide (width ≤ ctx.remaining) && ((ctx.remaining - width) % max 1 unit == 0)
    Prim.eval runtime caller process (.bsEnsureAtLeast width unit false) [.matchCtx address] =
        .values [.bool enough] process ∧
      Prim.eval runtime caller process (.bsEnsure width (some unit)) [.matchCtx address] =
        if enough then .values [] process else .failed badargError process := by
  intro enough
  have target := Prim.eval_bsEnsureAtLeast runtime caller (width := width) (unit := unit) false live
  refine ⟨by simpa using target, ?_⟩
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  simp only [live, Option.map_some]
  first | rfl | (split <;> simp_all [enough] <;> rfl)

/-- The width the lifter gives `BsEqual` (`bits as u32`, after `bits ≤ 64`) is the operand. -/
theorem bsEqual_width {bits : U64} (small : bits.val ≤ 64) :
    (UScalar.cast .U32 bits).val = bits.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp; omega)

/-- **`=:=`.** The lifter's test `BsEqual (bits as u32) value` is the reference test
`bsMatchBits` of the big-endian literal the source piece matches (`lowerMatchCommand .equal`),
so both read the same primitive on the same context. -/
theorem bsEqual_testPrim {bits value : U64} (small : bits.val ≤ 64) :
    CoreToFullSsa.testPrim (.BsEqual (UScalar.cast .U32 bits) value) =
      some (.bsMatchBits (BitSlice.encodeInteger .big bits.val value.val)) := by
  simp only [CoreToFullSsa.testPrim, bsEqual_width small]

/-- **The oversized `ensure` branch is not taken.** `unsigned_overflow` holds only of a `BigInt`
size, and the reference front end lowers an `ensure` command only with an `.Unsigned` size
(`Frontend.matchCommands`), so a lowered `ensure` reaches the lifter's ordinary test. -/
theorem unsigned_overflow_unsigned (width : U64) :
    BeamcCore.Lift.ssa.lift.unsigned_overflow (.Unsigned width) = ok false := rfl

/-- **A `bsEnsure` that is not malformed reads a live context.** -/
theorem bsEnsure_live_of (runtime : Runtime World) (caller : Nat) {process : Process World} {width : Nat}
    {unit : Option Nat} {v : FullVal}
    (notMalformed : Prim.eval runtime caller process (.bsEnsure width unit) [v] ≠ .malformed) :
    ∃ address ctx, v = .matchCtx address ∧ process.heap[address]? = some ctx := by
  revert notMalformed
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  cases v with
  | matchCtx address =>
    cases h : process.heap[address]? with
    | none => simp [h]
    | some ctx => intro _; exact ⟨address, ctx, rfl, h⟩
  | _ => simp

/-- **`bsMatchBits` on two processes with the same heap** (the source's and the target's, which
differ only in `reds`): either both take the expected bits and advance the same context alike, or
both fail with `badarg` keeping their process (an operand that is no live context fails too). -/
theorem bsMatchBits_pair (runtime : Runtime World) (caller caller' : Nat) {sp tp : Process World}
    (heaps : sp.heap = tp.heap) (expected : BitSlice) (v : FullVal) :
    (∃ (address : Nat) (rest : MatchCtx),
      Prim.eval runtime caller sp (.bsMatchBits expected) [v] =
        .values [] { sp with heap := sp.heap.set! address rest } ∧
      Prim.eval runtime caller' tp (.bsMatchBits expected) [v] =
        .values [] { tp with heap := tp.heap.set! address rest }) ∨
    (Prim.eval runtime caller sp (.bsMatchBits expected) [v] = .failed badargError sp ∧
      Prim.eval runtime caller' tp (.bsMatchBits expected) [v] = .failed badargError tp) := by
  unfold Prim.eval
  dsimp only
  unfold_prim evalIndependent
  dsimp only
  unfold_prim getCtx
  cases v with
  | matchCtx a =>
    cases h : sp.heap[a]? with
    | none =>
      have h' : tp.heap[a]? = none := by rw [← heaps]; exact h
      right
      simp only [h, h', Option.map_none]
      exact ⟨rfl, rfl⟩
    | some ctx =>
      have h' : tp.heap[a]? = some ctx := by rw [← heaps]; exact h
      simp only [h, h', Option.map_some]
      cases hk : ctx.take expected.bits.length with
      | none =>
        right
        exact ⟨rfl, rfl⟩
      | some pr =>
        obtain ⟨part, rest⟩ := pr
        by_cases same : part == expected
        · left
          exact ⟨a, rest, by simp [same], by simp [same]⟩
        · right
          simp only [same]
          exact ⟨rfl, rfl⟩
  | _ =>
    right
    exact ⟨rfl, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftBsMatch
