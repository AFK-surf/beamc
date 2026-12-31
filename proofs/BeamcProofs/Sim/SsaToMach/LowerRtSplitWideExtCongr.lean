/-
L1 Ext port: **translation congruence for the full-form rows** (`instrExt`, `termBlockExt`).

Two functions with the same layout (`Congr.SameLayout`), the same value types below `n`
(`Congr.TypesAgree`) and the same handler blocks (`HandlerSame`) translate an instruction over
values below `n` to the same full-form row.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCongr
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideLink
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ExtCongr

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Congr

variable {f f' : ssa.SsaFunction}

/-- The two functions have the same handler blocks. -/
def HandlerSame (f f' : ssa.SsaFunction) : Prop := ∀ e, handlerAt f' e = handlerAt f e

theorem exceptionTarget_congr (s : SameLayout f f') (h : HandlerSame f f') (base : Nat) (e : ssa.BlockId) :
    exceptionTarget f' base e = exceptionTarget f base e := by
  unfold exceptionTarget
  rw [h e, s.blockPc]

theorem primitiveBlock_congr (s : SameLayout f f') (h : HandlerSame f f') (base : Nat) (op : ExtPrim)
    (args : List Operand) (writes : List Nat) (raw : Option ssa.BlockId) (lowered : Option Nat) :
    primitiveBlock f' base op args writes raw lowered = primitiveBlock f base op args writes raw lowered := by
  unfold primitiveBlock
  cases raw with
  | none => rfl
  | some e => simp only [Option.bind_some, exceptionTarget_congr s h]

theorem boxedFor_congr {n : Nat} (ty : TypesAgree f f' n) {dsts : List ssa.ValId}
    (below : ∀ x ∈ dsts, x.val < n) : boxedFor f' dsts = boxedFor f dsts := by
  unfold boxedFor
  split
  · rename_i dst
    rw [ty dst (below dst (by simp))]
  · rfl

theorem boolRep_congr {n : Nat} (ty : TypesAgree f f' n) {dsts : List ssa.ValId}
    (below : ∀ x ∈ dsts, x.val < n) : boolRep f' dsts = boolRep f dsts := by
  unfold boolRep
  split
  · rename_i dst
    rw [ty dst (below dst (by simp))]
  · rfl

theorem boxResult_congr {n : Nat} (ty : TypesAgree f f' n) {dsts : List ssa.ValId}
    (below : ∀ x ∈ dsts, x.val < n) (op : ExtPrim) : boxResult f' dsts op = boxResult f dsts op := by
  cases op <;> simp only [boxResult, resultRep_of_boxedFor (boxedFor_congr ty below), boxedFor_congr ty below]

theorem bifFailure_congr (s : SameLayout f f') (base : Nat) (entry : List ssa.ValId)
    (ordinary : ssa.SsaInstr) (edge : ssa.BlockId) :
    bifFailure f' base entry ordinary edge = bifFailure f base entry ordinary edge := by
  unfold bifFailure
  simp only [s.continuation base]

theorem callEdge_vals {i o : ssa.SsaInstr} {e : ssa.BlockId} (h : callEdge i = some (o, e)) :
    instrDests o = instrDests i ∧ instrOperands o = instrOperands i := by
  unfold callEdge at h
  split at h
  all_goals
    cases h
    try exact ⟨rfl, rfl⟩

/-- **Full-form translation congruence for an instruction.** -/
theorem instrExt_congr (s : SameLayout f f') {n : Nat} (ty : TypesAgree f f' n) (h : HandlerSame f f')
    (nifs : ∀ d, nifArgs f' d = nifArgs f d) (ctx : ExtCtx) (base : Nat) (entry : List ssa.ValId) (link : Link) (i : ssa.SsaInstr)
    (resume : Option Edge) (inRange : ∀ x ∈ instrDests i ++ instrOperands i, x.val < n) :
    instrExt ctx f' base entry i link resume = instrExt ctx f base entry i link resume := by
  have ic : ∀ j, (∀ x ∈ instrDests j ++ instrOperands j, x.val < n) →
      instr f' base entry j link = instr f base entry j link := fun j hj => instr_congr s ty base entry link j hj
  have dsts : ∀ x ∈ instrDests i, x.val < n := fun x hx => inRange x (List.mem_append_left _ hx)
  unfold instrExt
  cases hce : callEdge i with
  | some oe =>
    obtain ⟨ordinary, edge⟩ := oe
    obtain ⟨d1, d2⟩ := callEdge_vals hce
    have hord : ∀ x ∈ instrDests ordinary ++ instrOperands ordinary, x.val < n := by
      rw [d1, d2]; exact inRange
    dsimp only
    rw [exceptionTarget_congr s h]
    split
    · rw [ic ordinary hord]
    · exact bifFailure_congr s base entry ordinary edge
  | none =>
    dsimp only
    rw [ic i inRange]
    cases hi : instr f base entry i link with
    | some blk =>
      cases blk with
      | prim body => dsimp only; rw [primitiveBlock_congr s h]
      | control t => rfl
      | ext e => rfl
    | none =>
      dsimp only
      match i, dsts with
      | .Prim d o a fl, dsts =>
        have db : ∀ x ∈ d.val, x.val < n := fun x hx => dsts x (by simpa [instrDests] using hx)
        simp only [boolRep_congr ty db, s.continuation base, primitiveBlock_congr s h,
          boxResult_congr ty db, nifs]
      | .RecvPeek msg flag, dsts =>
        have m := dsts msg (by simp [instrDests])
        have fl := dsts flag (by simp [instrDests])
        simp only [ty msg m, ty flag fl]
      | .RecvWait duration timedOut, _ =>
        cases duration <;> cases timedOut <;> simp only [s.edge base entry]
      | .ConstSmall .., _ | .ConstAtom .., _ | .ConstNil .., _ | .ConstFloatBits .., _ | .BoxI64 .., _
      | .UnboxI64 .., _ | .Add .., _ | .Sub .., _ | .Mul .., _ | .IntDiv .., _ | .IntRem .., _
      | .CmpEq .., _ | .CmpLt .., _ | .MakeTuple .., _ | .TupleGet .., _ | .MakeCons .., _
      | .ConsHead .., _ | .ConsTail .., _ | .CallDirect .., _ | .CallBif .., _ | .CallApply .., _
      | .Send .., _ | .RecvRemove, _ | .RedsCheck .., _ | .HeapCheck .., _ | .Line .., _
      | .ConstLiteral .., _ | .MakeFun .., _ | .CallFun .., _ => rfl

/-- **Full-form translation congruence for a terminator row.** -/
theorem termBlockExt_congr (s : SameLayout f f') (base : Nat) (entry : List ssa.ValId)
    (control : ssa.SsaTerm) (link : Link) (pc : Nat) :
    termBlockExt f' base entry control link pc = termBlockExt f base entry control link pc := by
  unfold termBlockExt termExt
  split
  · simp only [s.edge base entry]
  · split
    · rfl
    · rw [term_congr s base entry (fun _ => none) link]

theorem instrExt_link_congr {l1 l2 : Link} (a : LinkCongr.LinkAgree l1 l2) (ctx : ExtCtx)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (i : ssa.SsaInstr) (resume : Option Edge) :
    instrExt ctx f base entry i l2 resume = instrExt ctx f base entry i l1 resume := by
  unfold instrExt
  simp only [LinkCongr.instr_link_congr a]

theorem termBlockExt_link_congr {l1 l2 : Link} (a : LinkCongr.LinkAgree l1 l2) (f : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (control : ssa.SsaTerm) (pc : Nat) :
    termBlockExt f base entry control l2 pc = termBlockExt f base entry control l1 pc := by
  unfold termBlockExt termExt
  simp only [LinkCongr.term_link_congr a]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ExtCongr
