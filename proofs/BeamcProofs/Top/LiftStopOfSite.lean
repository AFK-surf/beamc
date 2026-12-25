import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHop.BsMatchStop

/-! # The end of a run at a continuing site (G5)

A site that matches every continuing step of a lowered `exec` also matches its end (`ContinuingSite.exec_stop`).
An `exec` ends the run only by an exception that no handler catches (`exec_exits`), so every constructor whose
source returns, jumps or lands on a handler is out; the ones that raise carry the target's raise.
-/

set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted

open private prefix_bif_call charge_events from BeamcProofs.Sim.BeamToSsa.LiftMixed in
/-- **An edge-free BIF call that raises, with no handler in either frame, raises on both sides.** The premises
are those of `ContinuingSite.bifImportRaise`. -/
theorem bif_paired_raise {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t ready : State World}
    {events : Trace} {sop : Prim} {m f dst slot : Nat} {args : List FullBeam.Src} {operands : List FullSsa.Operand}
    {values : List FullVal} {exception : Exception} {world : World} {bifTrace : Trace}
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec sop args [dst] none)))
    (sourceRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (runs : sop.eval runtime s.currentModule s.process values =
      (Prim.callBif m f).eval runtime s.currentModule s.process values)
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (targetAt : program.fetch ready.frame.point =
      some (.reference (.control (.callImport m f operands (.keep slot)))))
    (targetRead : operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values)
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = ready.currentModule)
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = [])
    (invoked : runtime.bifCall s.process s.currentModule m f values = (.raised exception, world, bifTrace)) :
    PairedRaise runtime source program s t := by
  obtain ⟨sourceCall, targetCall, processes⟩ := prefix_bif_call agreement setup sameModule invoked
  let sourceProcess : Process World := { s.process with world }
  let targetProcess : Process World := { (ready.charge runtime 1).2.process with world }
  have sourceEval : sop.eval runtime s.currentModule s.process values =
      .failed exception { s.process with world } bifTrace := by
    rw [runs]; simp only [Prim.eval, sourceCall]
  have beam : LiftGuard.sourceStep runtime source s =
      (unwind sourceProcess exception s.frame s.stack).prepend bifTrace := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, sourceRead, sourceEval, State.raise, sourceProcess]
  have ssa := (LiftSsaExt.ExportCallSite.imported (m := m) (f := f) (mode := .keep slot) operands
    targetRead).step_keep runtime program targetAt
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, targetBuiltin,
    show (ready.charge runtime 1).2.currentModule = ready.currentModule from rfl,
    targetCall] at ssa
  change _ = (((unwind targetProcess exception ready.frame ready.stack).prepend bifTrace).prepend []).prepend
    (ready.charge runtime 1).1 at ssa
  have joined : LiftSsaExt.step runtime program ready =
      (unwind targetProcess exception ready.frame ready.stack).prepend ((ready.charge runtime 1).1 ++ bifTrace) := by
    rw [ssa]
    cases unwind targetProcess exception ready.frame ready.stack <;>
      simp only [TracedStep.prepend, List.nil_append, List.append_assoc]
  exact
    { raises := ⟨ready, events, bifTrace, (ready.charge runtime 1).1 ++ bifTrace, exception, sourceProcess,
        targetProcess, setup, beam, joined, by
          simp only [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, charge_events, List.nil_append],
        processes⟩
      sourceClear := sourceClear
      targetClear := targetClear }

/-- **A continuing site whose lowered `exec` ends the run is a stop site**, given that of a later piece of a
multi-piece lowering (`pieces`). -/
theorem ContinuingSite.exec_stop {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World} {width : Option Nat}
    (site : ContinuingSite runtime source program core s t width) (agree : StatesAgree core program s t)
    {P : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec P srcs dsts fail)))
    {tr : Trace} {final : Final} (ends : LiftGuard.sourceStep runtime source s = .done tr final)
    (pieces : PendingPieces core s.frame t.frame → LiftReverse.StopSite runtime program t (.done tr final)) :
    LiftReverse.StopSite runtime program t (.done tr final) := by
  obtain ⟨rfl, clear, values, exc, process, left, read, eval⟩ := exec_exits runtime source s fetched ends
  have other {i : LiftGuard.SourceInstruction} (at_ : source.fetch s.frame.point = some i)
      (ne : i ≠ .reference (.exec P srcs dsts none)) : False := ne (Option.some.inj (at_.symm.trans fetched))
  have continues (h : ∃ events s', LiftGuard.sourceStep runtime source s = .next events s') : False := by
    obtain ⟨_, _, h⟩ := h
    rw [h] at ends
    cases ends
  have guarded {passes : Bool} {after : State World} {failure : Nat}
      (step : LiftGuard.sourceStep runtime source s =
        if passes then .next [] after else jump runtime s failure) : False := by
    cases passes with
    | true => exact continues ⟨_, _, step.trans (if_pos rfl)⟩
    | false =>
      obtain ⟨_, _, goes⟩ := jump_next runtime s failure
      exact continues ⟨_, _, (step.trans (if_neg Bool.false_ne_true)).trans goes⟩
  have evaluated {op : Prim} {src : List FullBeam.Src} {dsts' : List Nat} {fail' : Option Nat}
      {args results : List FullVal} {q : Process World} {tr' : Trace}
      (at_ : source.fetch s.frame.point = some (.reference (.exec op src dsts' fail')))
      (r : src.mapM (FullBeam.Src.read s.frame.regs) = some args)
      (e : op.eval runtime s.currentModule s.process args = .values results q tr') : False := by
    have same := Option.some.inj (at_.symm.trans fetched)
    simp only [LiftGuard.SourceInstruction.reference.injEq, FullBeam.Instr.exec.injEq] at same
    obtain ⟨sameOp, sameSrc, -, -⟩ := same
    rw [sameSrc, read] at r
    obtain rfl := Option.some.inj r
    rw [sameOp, eval] at e
    cases e
  have moved {arg : FullBeam.Src} {dsts' : List Nat} {fail' : Option Nat} {v : FullVal}
      (at_ : source.fetch s.frame.point = some (.reference (.exec .move [arg] dsts' fail')))
      (h : arg.read s.frame.regs = some v) : False :=
    evaluated (args := [v]) (results := [v]) (q := s.process) (tr' := []) at_
      (by rw [List.mapM_cons, h]; rfl) (by simp [Prim.eval])
  have called {values : List FullVal} {sourceMode targetMode : CallMode} {callee : LiftIndirect.Callee}
      {call : FullSsa.Term} (pair : LiftIndirect.CallPair source s t values sourceMode targetMode callee call) :
      False := by
    cases pair with
    | applied at_ => exact other at_ (by simp)
    | closure at_ => exact other at_ (by simp)
    | foldedClosure at_ => exact other at_ (by simp)
  have exported {m f dst : Nat} {args : List FullVal} {term : FullSsa.Term} {l r : Trace}
      (pair : ExportCallPair runtime source s t m f args dst term l r) : False := by
    cases pair with
    | imported _ _ at_ => exact other at_ (by simp)
    | fallback _ _ _ _ at_ => exact other at_ (by simp)
    | applied _ _ _ _ _ _ at_ => exact other at_ (by simp)
    | closure _ _ _ _ _ at_ => exact other at_ (by simp)
  cases site with
  | placed frames step =>
    exfalso
    cases step with
    | registers step =>
      cases step with
      | move _ _ _ at_ value => exact moved at_ value
      | reset _ _ at_ => exact other at_ (by simp)
      | swap _ _ _ at_ => exact other at_ (by simp)
      | trim _ _ _ at_ => exact other at_ (by simp)
    | data step => exact continues ⟨_, _, step.computed.source_step step.sourceFetch step.readSource step.putSource⟩
    | indirectWrite writing => exact continues ⟨_, _, writing.step.1⟩
    | quietAdvance step => exact continues ⟨_, _, step⟩
    | label _ _ at_ => exact other at_ (by simp)
    | handlerEnd _ _ _ at_ => exact other at_ (by unfold handlerEndInstruction; split <;> simp)
    | handlerEnter at_ => exact other at_ (by unfold handlerEnterInstruction; split <;> simp)
    | returning _ _ at_ => exact other at_ (by simp)
    | jump at_ => exact other at_ (by simp)
    | select at_ => exact other at_ (by simp)
    | selectToLabel at_ => exact other at_ (by simp)
    | selectAfterRead at_ => exact other at_ (by simp)
    | jumpToLabel at_ => exact other at_ (by simp)
    | literalMove at_ => exact moved at_ rfl
    | indirectCall pair => exact called pair
    | indirectUnwrapBuiltin pair => exact called pair
    | indirectUnwrapCall pair => exact called pair
    | guard step => exact guarded step
    | arithmetic kind at_ targetAt sourceRead targetRead small active =>
      exact continues ⟨_, _, (matched_integer_arithmetic runtime source program s t kind _ _ _ _ _ _ at_ targetAt
        sourceRead targetRead small agree active).1⟩
    | call call at_ => exact other at_ (by cases call <;> simp [CallSite.source])
    | builtin pair => exact exported pair
    | fallibleValues at_ sourceRead sourceEval => exact evaluated at_ sourceRead sourceEval
    | fallibleJump at_ => exact other at_ (by simp)
    | valuesPiece at_ sourceRead sourceEval => exact evaluated at_ sourceRead sourceEval
    | movePiece at_ value => exact moved at_ value
    | inert _ _ at_ => exact other at_ (by simp)
    | lineDiscard at_ => exact other at_ (by simp)
    | @heapSafepoint need _ at_ =>
      exact evaluated (args := []) (results := []) (q := s.process) (tr' := [.evGcSafepoint need]) at_ rfl
        (by simp [Prim.eval])
    | guardToLabel _ step => exact guarded step
    | @nilFill filled _ _ _ at_ =>
      exact evaluated (args := []) (results := List.replicate filled.length .nil) (q := s.process) (tr' := []) at_ rfl
        (by simp [Prim.eval])
    | bifImport at_ sourceRead runs setup targetAt targetRead sameModule builtin invoked written resume notApply =>
      obtain ⟨_, _, step, -⟩ := matched_bif_import at_ sourceRead runs setup targetAt targetRead agree sameModule
        builtin notApply invoked written resume
      exact continues ⟨_, _, step⟩
    | applyCall at_ => exact other at_ (by simp)
  | blockLabel _ at_ => exact (other at_ (by simp)).elim
  | landingLabel _ _ _ at_ => exact (other at_ (by simp)).elim
  | protectedCall call =>
    exfalso
    cases call with
    | direct _ _ _ at_ => exact other at_ (by simp)
    | exported _ _ _ _ _ pair => exact exported pair
    | localClosure _ _ _ _ _ at_ => exact other at_ (by simp)
  | protectedBuiltin pair => exact (exported pair).elim
  | indirectTailBuiltin pair => exact (called pair).elim
  | indirectUnwrapTailBuiltin pair => exact (called pair).elim
  | indirectCaughtFault pair => exact (called pair).elim
  | indirectUnwrapCaughtFault pair => exact (called pair).elim
  | builtinRaise pair => exact (exported pair).elim
  | raiseSite raises lands => exact LiftReverse.StopSite.raise_exit raises lands agree ends
  | @raising sourceEvents targetEvents beamProcess ssaProcess exception sourceClear targetClear sourceRaises
      targetRaises observed processes =>
    have raise : PairedRaise runtime source program s t :=
      { raises := ⟨t, [], sourceEvents, targetEvents, exception, beamProcess, ssaProcess, .refl runtime program t,
          sourceRaises, targetRaises, observed, processes⟩
        sourceClear := sourceClear
        targetClear := targetClear }
    exact raise.exits agree.saved ends
  | tryLanding _ _ _ _ _ _ at_ => exact (other at_ (by simp)).elim
  | catchLanding _ _ _ _ _ _ at_ => exact (other at_ (by simp)).elim
  | piece pending => exact pieces pending
  | nifLoaded at_ => exact (other at_ (by simp)).elim
  | matched at_ notExec => exact (other at_ (notExec _ _ _ _)).elim
  | importTailBuiltin at_ => exact (other at_ (by simp)).elim
  | bifImportRaise at_ sourceRead runs setup targetAt targetRead sameModule builtin sourceClear targetClear invoked
      notApply =>
    exact (bif_paired_raise at_ sourceRead runs setup targetAt targetRead agree sameModule builtin notApply
      sourceClear targetClear invoked).exits agree.saved ends
  | bifImportCaught _ _ _ _ _ _ _ _ handlers =>
    rw [clear] at handlers
    cases handlers
  | received kind at_ =>
    exact (other at_ (by rcases kind with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)).elim

end BeamcProofs.Sim.BeamToSsa.LiftMixed
