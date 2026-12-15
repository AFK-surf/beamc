import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

/-!
# Binary reads: the source primitive and the lifted primitive evaluate alike

The `bs_match` commands and the `bs_get_*`/`bs_skip_*` instructions decode to source primitives
(`Frontend.DecodeInstructions`, `lowerMatchCommand`); the lifter emits `BsGet`/`BsSkip`/`BsGetTail`
rows that `LiftSsaExt.prim` maps to `LiftSsaExt.Primitive`s. This file states, per primitive and
on any arguments, that both evaluate to the same outcome, so a site proof only has to match the
operation and read the same argument values on both sides.

* `BsGet .Integer unit flags` → `.reference (.bsGetInteger unit (flagEndian flags) (flags bit 2))`;
  the source decodes the same flag word with `bitsFlags`: `flagEndian_eq` is that byte order.
* `BsGet .Binary unit _` → `.reference (.bsGetBinary unit)` and `BsGetTail` → `.reference .bsGetTail`:
  the source primitive itself (`eval_reference`).
* `BsSkip .Integer unit _` → `.bsSkipInteger unit`: the native skip takes numeric widths only, and
  on every other size the source skip fails with the same `badarg` (`bsSkipInteger_eval`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftBinaryEvalAgree

open Aeneas Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted

local macro "unfold_prim " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (`BeamcProofs.Spec ++ field.getId))
  `(tactic| unfold $actual:ident)

/-- A reference primitive evaluates as the source primitive, on any arguments. -/
@[simp] theorem eval_reference {World : Type} (runtime : Runtime World) (caller : Nat)
    (process : Process World) (op : Prim) (args : List FullVal) :
    LiftSsaExt.Primitive.eval runtime caller process (.reference op) args =
      op.eval runtime caller process args := rfl

/-- The lifter's byte order is the source decoder's (`bitsFlags`): bit 1 (little) or bit 4
(native, little on every supported target) selects little-endian. -/
theorem flagEndian_eq (flags : U32) :
    CoreToFullSsa.flagEndian flags =
      if flags.val.testBit 1 || flags.val.testBit 4 then .little else .big := by
  unfold CoreToFullSsa.flagEndian
  split <;> rename_i h <;> (try rw [h]) <;> rfl

/-- The integer read the lifter emits for flag word `flags` is the source read with the byte
order and signedness `bitsFlags` gives for the same word. -/
theorem bsGetInteger_eval {World : Type} (runtime : Runtime World) (caller : Nat)
    (process : Process World) (unit : Nat) (flags : U32) (args : List FullVal) :
    LiftSsaExt.Primitive.eval runtime caller process
        (.reference (.bsGetInteger unit (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2)))
        args =
      Prim.eval runtime caller process
        (.bsGetInteger unit (if flags.val.testBit 1 || flags.val.testBit 4 then .little else .big)
          (flags.val.testBit 2)) args := by
  rw [eval_reference, flagEndian_eq]

/-- The native integer skip and the source skip agree on every context and size: a numeric size
is the source skip itself; any other size fails with `badarg` and the process unchanged on both
sides, since the source width (`segmentWidth`) is defined on integers only. -/
theorem bsSkipInteger_eval {World : Type} (runtime : Runtime World) (caller : Nat)
    (process : Process World) (unit : Nat) (context size : FullVal) :
    LiftSsaExt.Primitive.eval runtime caller process (.bsSkipInteger unit) [context, size] =
      Prim.eval runtime caller process (.bsSkip unit) [context, size] := by
  cases size with
  | int n => rfl
  | _ =>
    unfold LiftSsaExt.Primitive.eval Prim.eval
    dsimp only
    unfold_prim evalIndependent
    dsimp only
    unfold_prim consume
    unfold_prim binaryWidth
    split <;> simp [segmentWidth] <;> rfl

/-- UTF-16/32 reads and skips: the lifter's byte order is the source decoder's. -/
theorem utfEncoding_utf16 (flags : U32) :
    CoreToFullSsa.utfEncoding .Utf16 flags =
      .utf16 (if flags.val.testBit 1 || flags.val.testBit 4 then .little else .big) := by
  simp only [CoreToFullSsa.utfEncoding, flagEndian_eq]

theorem utfEncoding_utf32 (flags : U32) :
    CoreToFullSsa.utfEncoding .Utf32 flags =
      .utf32 (if flags.val.testBit 1 || flags.val.testBit 4 then .little else .big) := by
  simp only [CoreToFullSsa.utfEncoding, flagEndian_eq]

/-- A float read without the default-size mark is the source float read with the same byte
order. -/
theorem getFloat_eq (unit flags : U32) (sized : flags.val.testBit 8 = false) :
    CoreToFullSsa.getFloat unit flags =
      some (.bsGetFloat unit.val (if flags.val.testBit 1 || flags.val.testBit 4 then .little else .big)) := by
  simp only [CoreToFullSsa.getFloat, sized, flagEndian_eq]
  rfl

/-- `bs_test_tail2` on a live context: the lifted Boolean tail test returns `b`, and the source
`bsEnsure width none` succeeds exactly when `b` holds and otherwise fails (to its fail label),
with the process unchanged on both sides. -/
theorem bsTestTail_agree {World : Type} (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address width : Nat} {ctx : MatchCtx}
    (live : process.heap[address]? = some ctx) :
    LiftSsaExt.Primitive.eval runtime caller process (.bsTestTail width) [.matchCtx address] =
        .values [.bool (ctx.remaining == width)] process ∧
      Prim.eval runtime caller process (.bsEnsure width none) [.matchCtx address] =
        (if ctx.remaining == width then .values [] process
         else .failed ⟨.error, .atom atomBadarg, .nil⟩ process) := by
  constructor
  · unfold LiftSsaExt.Primitive.eval
    rw [Prim.eval_bsTestTail_live runtime caller live]
  · unfold Prim.eval
    dsimp only
    unfold_prim evalIndependent
    unfold_prim getCtx
    simp only [live, Option.map_some]
    rfl

/-- `bs_test_unit` on a live context: the lifted unit test (`bsEnsureAtLeast 0 unit false`)
returns `b`, and the source `bsEnsure 0 (some unit)` succeeds exactly when `b` holds. -/
theorem bsTestUnit_agree {World : Type} (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address unit : Nat} {ctx : MatchCtx}
    (live : process.heap[address]? = some ctx) :
    LiftSsaExt.Primitive.eval runtime caller process (.reference (.bsEnsureAtLeast 0 unit false))
        [.matchCtx address] =
        .values [.bool (ctx.remaining % max 1 unit == 0)] process ∧
      Prim.eval runtime caller process (.bsEnsure 0 (some unit)) [.matchCtx address] =
        (if ctx.remaining % max 1 unit == 0 then .values [] process
         else .failed ⟨.error, .atom atomBadarg, .nil⟩ process) := by
  constructor
  · rw [eval_reference, Prim.eval_bsEnsureAtLeast runtime caller false live]
    simp
  · unfold Prim.eval
    dsimp only
    unfold_prim evalIndependent
    unfold_prim getCtx
    simp only [live, Option.map_some, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero]
    rfl

end BeamcProofs.Sim.BeamToSsa.LiftBinaryEvalAgree
