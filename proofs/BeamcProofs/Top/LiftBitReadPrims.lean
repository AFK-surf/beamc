import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordFamily

/-! # The F5 bit reads as primitives: `bs_get_utf*` / `bs_skip_utf*` and `bs_get_float2`

They move the cursor of the match context, so they change the process. On two processes that differ in
the reduction count only they give the same results or the same exception and processes that again
differ in the count only (`OutcomeAgree`), which is what `label_prim_site_process` takes.
-/

namespace BeamcProofs.Top.LiftBitReadPrims

open Aeneas.Std Spec FullMachine
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)

open private consumeDecoded getCtx bsGetFloatAt evalIndependent from BeamcProofs.Spec.FullPrim

variable {World : Type}

theorem heap_of_same {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    p.heap = q.heap := by
  have h := congrArg Process.heap same
  exact h

theorem set_heap_same {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 })
    (address : Nat) (ctx : MatchCtx) :
    { ({ p with heap := p.heap.set! address ctx } : Process World) with reds := 0 } =
      { ({ q with heap := q.heap.set! address ctx } : Process World) with reds := 0 } :=
  congrArg (fun r : Process World => { r with heap := r.heap.set! address ctx }) same

/-- A decoded read depends on the process through its heap alone. -/
theorem consume_agree {n : Nat} {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 })
    (ref : FullVal) (decode : List Bool → Option (List FullVal × Nat))
    (count : ∀ bits values width, decode bits = some (values, width) → values.length = n) :
    OutcomeAgree n (consumeDecoded p ref decode) (consumeDecoded q ref decode) := by
  have ctxSame : getCtx q ref = getCtx p ref := by
    cases ref <;> simp [getCtx, heap_of_same same]
  unfold consumeDecoded
  rw [ctxSame]
  cases getCtx p ref with
  | none => exact .failed _ _ _ same
  | some pair =>
    obtain ⟨address, ctx⟩ := pair
    dsimp only
    cases read : decode (ctx.slice.bits.drop ctx.position) with
    | none => exact .failed _ _ _ same
    | some result =>
      obtain ⟨values, width⟩ := result
      dsimp only
      cases ctx.seek (ctx.position + width) with
      | none => exact .failed _ _ _ same
      | some next => exact .values _ _ _ (count _ _ _ read) (set_heap_same same address next)

/-- `bs_get_utf*` (one result) and `bs_skip_utf*` (none). -/
theorem utf_agree (runtime : Runtime World) (caller : Nat) (encoding : UtfEncoding) (skip : Bool)
    (ref : FullVal) {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree (if skip then 0 else 1) ((Prim.bsGetUtf encoding skip).eval runtime caller p [ref])
      ((Prim.bsGetUtf encoding skip).eval runtime caller q [ref]) := by
  simp only [Prim.eval, evalIndependent]
  refine consume_agree same ref _ fun bits values width decoded => ?_
  obtain ⟨⟨cp, w⟩, _, eq⟩ := Option.map_eq_some_iff.mp decoded
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  cases skip <;> rfl

/-- `bs_get_float2`. -/
theorem get_float_agree (runtime : Runtime World) (caller : Nat) (unit : Nat) (endian : Endian)
    (ref size : FullVal) {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 ((Prim.bsGetFloat unit endian).eval runtime caller p [ref, size])
      ((Prim.bsGetFloat unit endian).eval runtime caller q [ref, size]) := by
  simp only [Prim.eval, evalIndependent]
  unfold bsGetFloatAt
  cases size
  case int n =>
    dsimp only
    split
    · refine consume_agree same ref _ fun bits values width decoded => ?_
      obtain ⟨⟨value, w⟩, _, eq⟩ := Option.map_eq_some_iff.mp decoded
      obtain ⟨rfl, _⟩ := Prod.mk.inj eq
      rfl
    · exact .failed _ _ _ same
  all_goals exact .failed _ _ _ same

end BeamcProofs.Top.LiftBitReadPrims
