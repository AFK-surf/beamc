import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open Spec FullMachine
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)

variable {World : Type}

/-- An indexed execution with the instructions allowed to change its saved
stack identified. Between those indices the same stack survives every step. -/
structure IndexedStackPath (step : State World → TracedStep (State World)) where
  state : Nat → State World
  last : Nat
  cuts : List Nat
  run : ∀ i < last, step (state i) = .next [] (state (i + 1))
  keeps : ∀ i < last, i ∉ cuts → (state (i + 1)).stack = (state i).stack

/-- A range inside the execution that stops before any cut it reaches. -/
def IndexedStackPath.ValidSpan {step : State World → TracedStep (State World)}
    (path : IndexedStackPath step) (first last : Nat) : Prop :=
  first ≤ last ∧ last ≤ path.last ∧
    path.cuts.all (fun cut => decide (cut < first ∨ last ≤ cut)) = true

instance {step : State World → TracedStep (State World)} (path : IndexedStackPath step) (first last : Nat) :
    Decidable (path.ValidSpan first last) := by
  unfold IndexedStackPath.ValidSpan
  infer_instance

theorem IndexedStackPath.span {step : State World → TracedStep (State World)}
    (path : IndexedStackPath step) {first last : Nat} (valid : path.ValidSpan first last) :
    SavedStackSteps step (path.state first) (path.state last) := by
  obtain ⟨ordered, bound, avoids⟩ := valid
  refine SavedStackSteps.of_indexed ordered (fun i _ hi => path.run i (hi.trans_le bound)) ?_
  intro i lo hi
  apply path.keeps i (hi.trans_le bound)
  intro cut
  have outside := of_decide_eq_true (List.all_eq_true.mp avoids i cut)
  omega

/-- The two executing instructions for a transfer need not have the same
index or the same number of preceding silent steps. -/
structure IndexedContinuationSite where
  index : Nat × Nat
  action : ContinuationAction

def IndexedStackPath.pairAt {source target : State World → TracedStep (State World)}
    (left : IndexedStackPath source) (right : IndexedStackPath target) (index : Nat × Nat) :
    State World × State World :=
  (left.state index.1, right.state index.2)

def IndexedContinuationSite.afterIndex (site : IndexedContinuationSite) : Nat × Nat :=
  (site.index.1 + 1, site.index.2 + 1)

/-- One pair of silent spans and its process boundary. -/
structure IndexedSilentSpan {source target : State World → TracedStep (State World)}
    (left : IndexedStackPath source) (right : IndexedStackPath target) (first last : Nat × Nat) : Prop where
  sourceSpan : left.ValidSpan first.1 last.1
  targetSpan : right.ValidSpan first.2 last.2
  process : SameProcess (left.state last.1).process (right.state last.2).process

/-- Verify an ordered list of exact indexed sites and the silent intervals
between them. Each transfer proof is required only at its listed indices. -/
def IndexedContinuationSite.covered {source target : State World → TracedStep (State World)}
    (left : IndexedStackPath source) (right : IndexedStackPath target)
    (Transfer : (State World × State World) → (State World × State World) → ContinuationAction → Prop)
    (finish : Nat × Nat) : (Nat × Nat) → List IndexedContinuationSite → Prop
  | start, [] => IndexedSilentSpan left right start finish
  | start, cut :: rest =>
      IndexedSilentSpan left right start cut.index ∧
      Transfer (left.pairAt right cut.index) (left.pairAt right cut.afterIndex) cut.action ∧
      covered left right Transfer finish cut.afterIndex rest

/-- Turn the finite indexed schedule into the common continuation chain,
ready to append a handler or return suffix. -/
theorem ContinuationChain.of_indexed_sites {source target : State World → TracedStep (State World)}
    {Transfer : (State World × State World) → (State World × State World) → ContinuationAction → Prop}
    {Return : (State World × State World) → FullVal → Prop}
    (left : IndexedStackPath source) (right : IndexedStackPath target) {start finish : Nat × Nat}
    {sites : List IndexedContinuationSite}
    (verified : IndexedContinuationSite.covered left right Transfer finish start sites) :
    ContinuationChain source target Transfer Return (left.pairAt right start) (left.pairAt right finish)
      (sites.map IndexedContinuationSite.action) none := by
  induction sites generalizing start with
  | nil =>
    exact .silent (middle := left.pairAt right finish) (left.span verified.sourceSpan) (right.span verified.targetSpan) verified.process .stop
  | cons site sites ih =>
    obtain ⟨before, step, rest⟩ := verified
    exact .silent (middle := left.pairAt right site.index) (left.span before.sourceSpan) (right.span before.targetSpan) before.process (.transfer step (ih rest))

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
