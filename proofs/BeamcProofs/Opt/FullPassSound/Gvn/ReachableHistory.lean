import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open BeamcCore.Opt

/-- Every proper prefix of a concrete activation history occurred in the
program. The current state's reachability is supplied by the machine
simulation, so a call result can extend its caller's saved history. -/
inductive ReachableReferenceRun (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (process : Process World) (args : List FullVal) (callers : List Continuation) :
    State World → Prop where
  | entry : ReachableReferenceRun cfg runtime program process args callers
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers }
  | take : ReachableReferenceRun cfg runtime program process args callers before →
      ProgramReachable runtime program before →
      ReferenceTransfer runtime program before after writes →
      cfg.edge before.frame.point.pc after.frame.point.pc writes →
      ReachableReferenceRun cfg runtime program process args callers after

theorem ReachableReferenceRun.run {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (history : ReachableReferenceRun cfg runtime program process args callers state) :
    ReferenceRun cfg runtime program process args callers state := by
  induction history with
  | entry => exact .entry
  | take _ _ transfer edge ih => exact ih.take transfer edge

theorem ReachableReferenceRun.take_local {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after : State World} {trace : Trace}
    (code : ReferenceFunctionCode program f base)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (reachable : ProgramReachable runtime program before)
    (noHandlers : before.frame.handlers = [])
    (takes : ssaLocalStep runtime program before = .next trace after) :
    ReachableReferenceRun code.cfg runtime program initial args callers after := by
  obtain ⟨writes, transfer, edge⟩ := history.run.local_transfer code noHandlers takes
  exact history.take reachable transfer edge

theorem ReachableReferenceRun.resume_call {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {before after callee : State World} {trace : Trace} {saved : Continuation}
    {term : Term} {values : List FullVal}
    (code : ReferenceFunctionCode program f base)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (reachable : ProgramReachable runtime program before)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (returned : returnValues callee values = .next trace after) :
    ReachableReferenceRun code.cfg runtime program initial args callers after := by
  obtain ⟨writes, transfer, edge⟩ :=
    history.run.return_transfer code lookup nonlocal continuation stack frame returned
  exact history.take reachable transfer edge

end BeamcProofs.Opt.FullPassSound.Gvn
