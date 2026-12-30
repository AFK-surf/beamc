import BeamcProofs.Opt.FullPassSound.Fold.RawCheckedClaims
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceNumericTransfers

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand)
open FactsCheckProofs (getP)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}

/-- When a reachable unchecked raw instruction overflows, the input table
may carry no useful fact for the destination of that instruction. -/
def RawOverflowHasUnknownFact (code : ReferenceFunctionCode program f base)
    (runtime : Runtime World) (fi : Usize) (facts : opt.facts.Facts) : Prop :=
  ∀ {state : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {site : Licm.SourcePoint f} {op : I64Op} {dst lhs rhs : ssa.ValId} {left right : Int64},
    ProgramReachable runtime program state →
    ReachableReferenceRun code.cfg runtime program process args callers state →
    site.pc base = state.frame.point.pc →
    site.block.instrs.val[site.column]? = some (arithmeticInstruction op dst lhs rhs) →
    ReferenceValueInScope code lhs state.frame.point.pc → ReferenceValueInScope code rhs state.frame.point.pc →
    (operand code.entry.params.val lhs).read state.frame.regs = some (.i64 left) →
    (operand code.entry.params.val rhs).read state.frame.regs = some (.i64 right) →
    Prim.eval runtime state.currentModule state.process (.checkedI64 op) [.i64 left, .i64 right] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process [] →
    (storedValueFact facts fi dst).getD .Any = .Any

theorem RawOverflowHasUnknownFact.of_installed {input : ssa.SsaProgram}
    {round cleaned : opt.facts.Facts}
    (located : input.functions.val[fi.val]? = some f)
    (placed : InstalledCodePlacement input f base)
    (resolver : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (indexed : ∀ {index : Nat} {fn : ssa.SsaFunction}, input.functions.val[index]? = some fn → fn.id.val = index)
    (activation : ∀ {state}, ProgramReachable runtime program state →
      Nonempty (InstalledActivation input round runtime program state))
    (cleanup : InstalledCleanup input round cleaned) :
    RawOverflowHasUnknownFact code runtime fi cleaned := by
  intro state process args callers site op dst lhs rhs left right reached history pc atInstruction
    leftScope rightScope leftRead rightRead fails
  apply cleanup.keeps_unknown
  obtain ⟨active⟩ := activation reached
  obtain ⟨sameFunction, sameBase⟩ := active.same_interval placed history
  subst f
  subst base
  have sameCode := ReferenceFunctionCode.eq_of_link (active.codeResolve.trans resolver.symm)
    (active.codeLink.trans link.symm)
  subst code
  have sameIndex : active.fi = fi :=
    UScalar.eq_of_val_eq ((indexed active.source).symm.trans (indexed located))
  rw [← sameIndex]
  exact active.raw_overflow_unknown pc atInstruction leftScope rightScope leftRead rightRead fails

/-- If both tables record a destination as unknown, the actual candidate
merge retains that fact. -/
private theorem local_meet_keeps_unknown
    {before after : opt.facts.Facts} {dst : ssa.ValId} {width : Usize}
    {candidate : alloc.vec.Vec witness.ValFact}
    (initial : (storedValueFact before fi dst).getD .Any = .Any)
    (learned : getP candidate.val dst = .Any)
    (merged : opt.fold.local_fixpoint_loop3 fi before.vals width candidate 0#usize = ok after.vals) :
    (storedValueFact after fi dst).getD .Any = .Any := by
  let property (fn id : Nat) (claim : witness.ValFact) :=
    fn = fi.val → id = dst.val → claim = .Any
  have prior : SlotFacts property before.vals := by
    intro fn id row claim atRow atSlot sameFn sameSlot
    subst fn
    subst id
    simpa only [storedValueFact, atRow, Option.bind_some, atSlot, Option.getD_some] using initial
  have candidateAt : ∀ {slot : Nat} {claim : witness.ValFact},
      candidate.val[slot]? = some claim → property fi.val slot claim := by
    intro slot claim stored _ same
    subst slot
    simpa only [getP, List.getD_eq_getElem?_getD, stored, Option.getD_some] using learned
  have accepted : SlotFacts property after.vals := by
    intro fn id row claim atRow atSlot
    apply local_fixpoint_meet_slots prior candidateAt _ merged atRow atSlot
    intro index left right result checked inferred evaluates _ same
    cases checked rfl same
    cases inferred rfl same
    have anyMeet : opt.fold.meet .Any .Any = ok .Any := by simp [opt.fold.meet, opt.facts.meet, opt.facts.leq]
    exact Result.ok_injective (evaluates.symm.trans anyMeet)
  unfold storedValueFact
  cases found : after.vals.val[fi.val]? with
  | none => rfl
  | some row =>
    rw [Option.bind_some]
    cases stored : row.val[dst.val]? with
    | none => rfl
    | some claim => exact accepted found stored rfl rfl

theorem RawOverflowHasUnknownFact.of_local_candidate {core : ssa.SsaProgram}
    {before after : opt.facts.Facts} {candidate : alloc.vec.Vec witness.ValFact}
    {defs : alloc.vec.Vec opt.cfg.DefSite}
    (initial : RawOverflowHasUnknownFact code runtime fi before)
    (activated : ∀ {state : State World} {process : Process World} {args : List FullVal}
      {callers : List Continuation}, ProgramReachable runtime program state →
      ReachableReferenceRun code.cfg runtime program process args callers state →
      Nonempty (CheckedActivation code candidate.deref defs.deref state))
    (checked : opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref before.rets.deref = ok true)
    (merged : opt.fold.local_fixpoint_loop3 fi before.vals f.val_types.len candidate 0#usize = ok after.vals) :
    RawOverflowHasUnknownFact code runtime fi after := by
  intro state process args callers site op dst lhs rhs left right reached history atPc atInstruction leftScope
    rightScope leftRead rightRead fails
  obtain ⟨active⟩ := activated reached history
  exact local_meet_keeps_unknown (initial reached history atPc atInstruction leftScope rightScope leftRead rightRead fails)
    (active.local_raw_overflow_unknown checked atPc atInstruction leftScope rightScope leftRead rightRead fails) merged

end BeamcProofs.Opt.FullPassSound.Fold
