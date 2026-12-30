import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.ValidatedSteps

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.ScalarPost

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Pipeline (replaceFunction function_writeback)

/-- Successful execution records each actual program, function-slot writeback,
and the facts passed between the production phases. -/
structure Execution (p q : ssa.SsaProgram) (fi : Usize) (facts next : opt.facts.Facts) where
  peeled : ssa.SsaProgram
  numbered : ssa.SsaProgram
  hoisted : ssa.SsaProgram
  peeledFacts : opt.facts.Facts
  refreshed : Bool
  refreshedFacts : opt.facts.Facts
  beforeFirst : ssa.SsaFunction
  firstClean : ssa.SsaFunction
  beforeSecond : ssa.SsaFunction
  secondClean : ssa.SsaFunction
  sunk : ssa.SsaFunction
  removed : U32
  moved : U32
  boxes : U32
  peephole : opt.fold.peephole p fi facts = ok (peeled, peeledFacts)
  gvn : opt.gvn.gvn peeled fi = ok (removed, numbered)
  firstSelected : numbered.functions.val[fi.val]? = some beforeFirst
  cleanupFirst : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo beforeFirst firstClean
  localFixpoint : opt.fold.local_fixpoint (replaceFunction numbered fi firstClean) fi peeledFacts =
    ok (refreshed, refreshedFacts)
  licm : opt.licm.licm (replaceFunction numbered fi firstClean) fi refreshedFacts =
    ok (moved, hoisted, next)
  secondSelected : hoisted.functions.val[fi.val]? = some beforeSecond
  cleanupSecond : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo beforeSecond secondClean
  sinkSelected : (replaceFunction hoisted fi secondClean).functions.val[fi.val]? = some secondClean
  sink : opt.sink.sink_boxes secondClean = ok (boxes, sunk)
  result : q = replaceFunction (replaceFunction hoisted fi secondClean) fi sunk

theorem execution {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {stats finalStats : opt.OptStats}
    (run : opt.scalar_post p facts fi stats = ok (q, next, finalStats)) :
    Nonempty (Execution p q fi facts next) := by
  unfold opt.scalar_post at run
  obtain ⟨⟨peeled, peeledFacts⟩, peephole, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨removed, numbered⟩, gvn, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeFirst, _⟩, readFirst, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨firstClean, _⟩, cleanupFirst, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨firstSelected, rfl⟩ := function_writeback readFirst
  obtain ⟨⟨refreshed, refreshedFacts⟩, localFixpoint, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨moved, hoisted, afterFacts⟩, licm, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨beforeSecond, _⟩, readSecond, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨secondClean, _⟩, cleanupSecond, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨secondSelected, rfl⟩ := function_writeback readSecond
  obtain ⟨⟨beforeSink, _⟩, readSink, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sinkSelected, rfl⟩ :=
    function_writeback (p := replaceFunction hoisted fi secondClean) readSink
  have atClean : (replaceFunction hoisted fi secondClean).functions.val[fi.val]? =
      some secondClean := by
    simp only [replaceFunction, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp secondSelected).1]
  have same := Option.some.inj (sinkSelected.symm.trans atClean)
  subst beforeSink
  obtain ⟨⟨boxes, sunk⟩, sink, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective saved
  exact ⟨⟨peeled, numbered, hoisted, peeledFacts, refreshed, refreshedFacts, beforeFirst, firstClean,
    beforeSecond, secondClean, sunk, removed, moved, boxes, peephole, gvn, firstSelected,
    ⟨_, _, cleanupFirst⟩, localFixpoint, licm, secondSelected, ⟨_, _, cleanupSecond⟩, atClean,
    sink, rfl⟩⟩

end BeamcProofs.Opt.Extracted.ScalarPost
