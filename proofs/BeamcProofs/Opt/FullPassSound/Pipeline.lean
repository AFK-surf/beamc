import BeamcProofs.Opt.FullPassSound.Dce
import BeamcProofs.Opt.FullPassSound.Fold
import BeamcProofs.Opt.FullPassSound.ForwardBranch
import BeamcProofs.Opt.FullPassSound.Tco

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine
open Sim.BeamToSsa.FullTrace (reductionMachine schedulerObs)
open Mach (QuietRun ReductionCertificate RedsContract mach_bounded_preemption)

def InfiniteTraceRefinesAt (target source : StepFn S) (targetStart sourceStart : S) : Prop :=
  ∀ states events, InfiniteRun target targetStart states events →
    ∃ originStates originEvents, InfiniteRun source sourceStart originStates originEvents ∧
      ∀ visible, VisiblePrefix originEvents visible ↔ VisiblePrefix events visible

theorem InfiniteTraceRefinesAt.trans {a b c : StepFn S} {startA startB startC : S}
    (ab : InfiniteTraceRefinesAt a b startA startB)
    (bc : InfiniteTraceRefinesAt b c startB startC) :
    InfiniteTraceRefinesAt a c startA startC := by
  intro states events run
  obtain ⟨midStates, midEvents, midRun, midPrefixes⟩ := ab states events run
  obtain ⟨sourceStates, sourceEvents, sourceRun, sourcePrefixes⟩ := bc midStates midEvents midRun
  exact ⟨sourceStates, sourceEvents, sourceRun, fun visible =>
    (sourcePrefixes visible).trans (midPrefixes visible)⟩

def InfiniteTraceRefines (target source : StepFn S) (initial : S) : Prop :=
  InfiniteTraceRefinesAt target source initial initial

theorem InfiniteTraceRefines.refl (step : StepFn S) (initial : S) :
    InfiniteTraceRefines step step initial :=
  fun states events run => ⟨states, events, run, fun _ => Iff.rfl⟩

theorem InfiniteTraceRefines.trans {a b c : StepFn S} {initial : S}
    (ab : InfiniteTraceRefines a b initial) (bc : InfiniteTraceRefines b c initial) :
    InfiniteTraceRefines a c initial :=
  InfiniteTraceRefinesAt.trans ab bc

def QuietRunRefines (target source : StepFn (State World)) : Prop :=
  ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
    {n : Nat} {before after : State World},
    QuietRun (reductionMachine target pointId edges checks) n before after →
    ∃ k, n ≤ k ∧ QuietRun (reductionMachine source pointId edges checks) k before after

theorem QuietRunRefines.refl (step : StepFn (State World)) : QuietRunRefines step step := by
  intro pointId edges checks n before after run
  exact ⟨n, Nat.le_refl _, run⟩

theorem QuietRunRefines.trans {a b c : StepFn (State World)}
    (ab : QuietRunRefines a b) (bc : QuietRunRefines b c) : QuietRunRefines a c := by
  intro pointId edges checks n before after run
  obtain ⟨middleSteps, bound, middle⟩ := ab pointId edges checks run
  obtain ⟨sourceSteps, bound', origin⟩ := bc pointId edges checks middle
  exact ⟨sourceSteps, Nat.le_trans bound bound', origin⟩

/-- A stage includes a local language simulation and a separate mapping of
uninterrupted scheduling runs. Its runtime program transformation is executable. -/
structure CertifiedPass where
  apply : FullSsa.Program → FullSsa.Program
  simulation : ∀ (runtime : Runtime World) (program : FullSsa.Program),
    StutteringSimulation (FullSsa.step runtime (apply program)) (FullSsa.step runtime program)
  initial : ∀ (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
    (simulation runtime program).related state state
  quiet : ∀ (runtime : Runtime World) (program : FullSsa.Program),
    QuietRunRefines (FullSsa.step runtime (apply program)) (FullSsa.step runtime program)

private def exactSimulation (target source : StepFn S) (same : target = source) :
    StutteringSimulation target source where
  related := Eq
  rank := fun _ _ => 0
  continuing := by
    intro t s equal output after step
    subst t
    rw [same] at step
    exact ⟨1, output, after, by simpa using Segment.cons step (.nil after), rfl, rfl, by decide⟩
  finished := by
    intro t s equal output final step
    subst t
    rw [same] at step
    exact ⟨0, [], output, s, .nil s, step, rfl⟩
  suspended := by
    intro t s equal output after step
    subst t
    rw [same] at step
    exact ⟨0, [], output, s, after, .nil s, step, rfl, rfl⟩

def CertifiedPass.ofStepEquality (apply : FullSsa.Program → FullSsa.Program)
    (same : ∀ {World : Type} (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
      FullSsa.step runtime (apply program) state = FullSsa.step runtime program state) :
    CertifiedPass where
  apply := apply
  simulation := fun runtime program =>
    exactSimulation _ _ (funext (same runtime program))
  initial := fun _ _ _ => rfl
  quiet := by
    intro World runtime program
    rw [funext (same runtime program)]
    exact QuietRunRefines.refl _

def foldPass : CertifiedPass :=
  CertifiedPass.ofStepEquality foldIntegers foldIntegers_step

def selfCopyPass : CertifiedPass :=
  CertifiedPass.ofStepEquality eliminateSelfCopies eliminateSelfCopies_step

def localTailCallPass : CertifiedPass :=
  CertifiedPass.ofStepEquality eliminateLocalTailCalls eliminateLocalTailCalls_step

def forwardBranchPass : CertifiedPass where
  apply := threadForwardBranches
  simulation := threadForwardBranches_simulation
  initial := fun _ _ _ => rfl
  quiet := threadForwardBranches_quietRun

def optimize (passes : List CertifiedPass) (source : FullSsa.Program) : FullSsa.Program :=
  passes.foldl (fun program pass => pass.apply program) source

theorem optimize_finite_refines (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) (initial : State World) :
    ObservableTraceRefines (executionTraces runtime (optimize passes source) initial)
      (executionTraces runtime source initial) := by
  induction passes generalizing source with
  | nil => exact TraceRefines.refl _
  | cons pass rest ih =>
    exact TraceRefines.trans (ih (pass.apply source))
      ((pass.simulation runtime source).finite (pass.initial runtime source initial))

theorem optimize_infinite_refines (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) (initial : State World) :
    InfiniteTraceRefines (FullSsa.step runtime (optimize passes source))
      (FullSsa.step runtime source) initial := by
  induction passes generalizing source with
  | nil => exact InfiniteTraceRefines.refl _ _
  | cons pass rest ih =>
    exact (ih (pass.apply source)).trans (fun _ _ run =>
      (pass.simulation runtime source).infinite (pass.initial runtime source initial) run)

theorem optimize_quiet_refines (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) :
    QuietRunRefines (FullSsa.step runtime (optimize passes source)) (FullSsa.step runtime source) := by
  induction passes generalizing source with
  | nil => exact QuietRunRefines.refl _
  | cons pass rest ih =>
    exact (ih (pass.apply source)).trans (pass.quiet runtime source)

structure PipelineSound (runtime : Runtime World) (source target : FullSsa.Program) : Prop where
  finite : ∀ initial, ObservableTraceRefines
    (executionTraces runtime target initial) (executionTraces runtime source initial)
  infinite : ∀ initial, InfiniteTraceRefines
    (FullSsa.step runtime target) (FullSsa.step runtime source) initial
  preemption : ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
      (rankBound : Nat),
    ReductionCertificate (reductionMachine (FullSsa.step runtime source) pointId edges checks)
      rankBound →
    RedsContract (reductionMachine (FullSsa.step runtime source) pointId edges checks) →
    ∀ {steps : Nat} {before after : State World},
      QuietRun (reductionMachine (FullSsa.step runtime target) pointId edges checks)
        steps before after →
      steps ≤ before.process.reds * (rankBound + 1) + rankBound

theorem full_opt_pipeline_sound (passes : List CertifiedPass) (runtime : Runtime World)
    (source : FullSsa.Program) : PipelineSound runtime source (optimize passes source) := by
  refine ⟨optimize_finite_refines passes runtime source,
    optimize_infinite_refines passes runtime source, ?_⟩
  intro pointId edges checks rankBound cert contract steps before after run
  obtain ⟨k, bound, sourceRun⟩ :=
    optimize_quiet_refines passes runtime source pointId edges checks run
  exact Nat.le_trans bound
    (mach_bounded_preemption _ rankBound cert contract k before after sourceRun)

/-- A callable MFA and its boxed BEAM arguments. Each program resolves the
MFA to its own entry PC. Internal PCs and raw worker registers cannot be used
to launch the same call on both programs. -/
structure ExportedCall where
  modAtom : Nat
  funAtom : Nat
  args : List FullVal

def ExportedCall.entry (call : ExportedCall) (program : FullSsa.Program) : Option Point :=
  if call.args.all (CallRep.accepts .term) then
    match program.exports call.modAtom call.funAtom call.args.length with
    | .function pc => some ⟨call.modAtom, pc⟩
    | _ => none
  else none

def ExportedCall.ValidFor (call : ExportedCall) (program : FullSsa.Program) : Prop :=
  ∀ value ∈ call.args, ValidEntryValue (funSignatures program.funs) value

/-- A scheduling state comes from a valid exported entry and actual machine
steps. A suspended state can also be scheduled again. -/
inductive ProgramReachable (runtime : Runtime World) (program : FullSsa.Program) :
    State World → Prop
  | entry (call : ExportedCall) (process : Process World) (point : Point) :
      call.ValidFor program → call.entry program = some point →
      ProgramReachable runtime program (State.initial point process call.args)
  | next {before after : State World} {trace : Trace} :
      ProgramReachable runtime program before →
      FullSsa.step runtime program before = .next trace after →
      ProgramReachable runtime program after
  | blocked {before after : State World} {trace : Trace} :
      ProgramReachable runtime program before →
      FullSsa.step runtime program before = .blocked trace after →
      ProgramReachable runtime program after

theorem ProgramReachable.segment {runtime : Runtime World} {program : FullSsa.Program}
    {before after : State World} {n : Nat} {trace : Trace}
    (reachable : ProgramReachable runtime program before)
    (runs : Segment (FullSsa.step runtime program) before n trace after) :
    ProgramReachable runtime program after := by
  induction runs with
  | nil => exact reachable
  | cons first _ ih => exact ih (.next reachable first)

noncomputable def restrictStep (valid : State World → Prop) (step : StepFn (State World)) :
    StepFn (State World) := by
  classical
  exact fun before => if valid before then step before else .stuck

theorem restrictStep_next {valid : State World → Prop} {step : StepFn (State World)}
    {before after : State World} {trace : Trace} :
    restrictStep valid step before = .next trace after ↔
      valid before ∧ step before = .next trace after := by
  classical
  unfold restrictStep
  by_cases enabled : valid before <;> simp [enabled]

/-- Local preemption measures the same steps wherever an actual exported
invocation can reach. Arbitrary control stacks do not enter the certificate. -/
noncomputable def reachableLocalStep (runtime : Runtime World) (program : FullSsa.Program) :
    StepFn (State World) :=
  restrictStep (ProgramReachable runtime program) (ssaLocalStep runtime program)

theorem reachableLocalStep_next {runtime : Runtime World} {program : FullSsa.Program}
    {before after : State World} {trace : Trace} :
    reachableLocalStep runtime program before = .next trace after ↔
      ProgramReachable runtime program before ∧ ssaLocalStep runtime program before = .next trace after :=
  restrictStep_next

private theorem quietRun_same_endpoint {machine : Mach.RedsMachine} {before after : machine.St}
    (run : QuietRun machine 0 before after) : before = after := by
  cases run
  rfl

private theorem quietRun_first {machine : Mach.RedsMachine} {n : Nat} {before after : machine.St}
    (run : QuietRun machine (n + 1) before after) :
    ∃ next, machine.step before none next ∧ QuietRun machine n next after := by
  cases run with
  | succ first tail => exact ⟨_, first, tail⟩

private theorem quietRun_unrestrict {valid : State World → Prop} {step : StepFn (State World)}
    {pointId : State World → Nat} {edges checks n before after}
    (run : QuietRun (reductionMachine (restrictStep valid step) pointId edges checks) n before after) :
    QuietRun (reductionMachine step pointId edges checks) n before after := by
  induction run with
  | zero _ => exact .zero _
  | succ head _ ih =>
    obtain ⟨trace, step, obs⟩ := head
    exact .succ ⟨trace, (restrictStep_next.mp step).2, obs⟩ ih

/-- An actual local run from a legal state is covered by the restricted
machine, with the same trace, length and endpoints. -/
theorem ProgramReachable.local_quiet_run {runtime : Runtime World} {program : FullSsa.Program}
    {pointId : State World → Nat} {edges checks n before after}
    (start : ProgramReachable runtime program before)
    (run : QuietRun (reductionMachine (ssaLocalStep runtime program) pointId edges checks) n before after) :
    QuietRun (reductionMachine (reachableLocalStep runtime program) pointId edges checks) n before after := by
  induction n generalizing before with
  | zero =>
    cases quietRun_same_endpoint run
    exact .zero _
  | succ n ih =>
    obtain ⟨next, first, tail⟩ := quietRun_first run
    obtain ⟨trace, take, obs⟩ := first
    exact .succ ⟨trace, reachableLocalStep_next.mpr ⟨start, take⟩, obs⟩
      (ih (.next start (scopedStep_next.mp take).1) tail)

/-- A scheduler certificate belongs to one machine. The CFG, reduction sites
and rank bound may change when an optimizer inserts or moves instructions. -/
structure PreemptionCertificate (step : StepFn (State World)) where
  pointId : State World → Nat
  edges : Nat → Nat → Prop
  checks : Nat → Prop
  rankBound : Nat
  rank : ReductionCertificate (reductionMachine step pointId edges checks) rankBound
  contract : RedsContract (reductionMachine step pointId edges checks)

theorem PreemptionCertificate.bounded {step : StepFn (State World)}
    (cert : PreemptionCertificate step) {n : Nat} {before after : State World}
    (run : QuietRun (reductionMachine step cert.pointId cert.edges cert.checks) n before after) :
    n ≤ before.process.reds * (cert.rankBound + 1) + cert.rankBound :=
  mach_bounded_preemption _ cert.rankBound cert.rank cert.contract n before after run

/-- An existing whole-state certificate serves unchanged on any smaller
scheduling domain. -/
def PreemptionCertificate.restrict {step : StepFn (State World)}
    (cert : PreemptionCertificate step) (valid : State World → Prop) :
    PreemptionCertificate (restrictStep valid step) := by
  refine ⟨cert.pointId, cert.edges, cert.checks, cert.rankBound,
    ⟨cert.rank.rank, cert.rank.bounded, cert.rank.decreasing⟩, ?_⟩
  have forget {before after : State World} {obs}
      (take : (reductionMachine (restrictStep valid step) cert.pointId cert.edges cert.checks).step before obs after) :
      (reductionMachine step cert.pointId cert.edges cert.checks).step before obs after := by
    obtain ⟨trace, step, seen⟩ := take
    exact ⟨trace, (restrictStep_next.mp step).2, seen⟩
  exact ⟨fun a o b step => cert.contract.follows a o b (forget step),
    fun a b step => cert.contract.atReds a b (forget step),
    fun a b step => cert.contract.notReds a b (forget step)⟩

/-- The certificate bounds an actual local run starting at an exported,
reachable state. It need not run from an invented handler stack. -/
theorem PreemptionCertificate.bounded_reachable {runtime : Runtime World} {program : FullSsa.Program}
    (cert : PreemptionCertificate (reachableLocalStep runtime program))
    {n : Nat} {before after : State World}
    (start : ProgramReachable runtime program before)
    (run : QuietRun (reductionMachine (ssaLocalStep runtime program) cert.pointId cert.edges cert.checks)
      n before after) :
    n ≤ before.process.reds * (cert.rankBound + 1) + cert.rankBound :=
  cert.bounded (start.local_quiet_run run)

private theorem quietRun_cost {M : Mach.RedsMachine} {bound : Nat}
    (cert : ReductionCertificate M bound) (contract : RedsContract M)
    {n : Nat} {before after : M.St} (run : QuietRun M n before after) :
    M.reds after ≤ M.reds before ∧
      n + Mach.potential M cert after ≤ Mach.potential M cert before := by
  induction run with
  | zero => simp
  | @succ n before mid after first _ ih =>
    have cost := Mach.potential_decreases M bound cert contract before mid first
    have reds : M.reds mid ≤ M.reds before := by
      by_cases check : M.isRedsNode (M.pc before)
      · exact Nat.le_of_lt (contract.atReds _ _ first check)
      · exact Nat.le_of_eq (contract.notReds _ _ first check)
    refine ⟨Nat.le_trans ih.1 reds, ?_⟩
    have prior := ih.2
    omega

private theorem quietStep_cost {target source : StepFn (State World)}
    (quiet : QuietRunRefines target source) (cert : PreemptionCertificate source)
    {before after : State World} {trace : Trace} (take : target before = .next trace after)
    (silent : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧
      (after.process.reds = before.process.reds →
        cert.rank.rank (cert.pointId after) < cert.rank.rank (cert.pointId before)) := by
  let M := reductionMachine target cert.pointId cert.edges cert.checks
  have run : QuietRun M 1 before after := .succ ⟨trace, take, silent⟩ (.zero (M := M) after)
  obtain ⟨n, positive, path⟩ := quiet cert.pointId cert.edges cert.checks run
  obtain ⟨reds, cost⟩ := quietRun_cost cert.rank cert.contract path
  change after.process.reds ≤ before.process.reds at reds
  change n + (after.process.reds * (cert.rankBound + 1) + cert.rank.rank (cert.pointId after)) ≤
    before.process.reds * (cert.rankBound + 1) + cert.rank.rank (cert.pointId before) at cost
  exact ⟨reds, fun eq => by rw [eq] at cost; omega⟩

private def stepCharges (step : StepFn (State World)) (before : State World) : Bool :=
  match step before with
  | .next trace after => (schedulerObs trace).isSome || decide (after.process.reds < before.process.reds)
  | _ => false

/-- A bounded rank on target states gives a scheduling certificate if a
quiet step either spends reductions or strictly decreases the rank. -/
def PreemptionCertificate.ofBoundedRank {target : StepFn (State World)}
    (remaining : State World → Nat) (bound : Nat) (bounded : ∀ state, remaining state ≤ bound)
    (progress : ∀ {before trace after}, target before = .next trace after →
      schedulerObs trace = none → after.process.reds ≤ before.process.reds ∧
        (after.process.reds = before.process.reds → remaining after < remaining before)) :
    PreemptionCertificate target := by
  let pointId := fun (s : State World) =>
    2 * remaining s + (if stepCharges target s then 1 else 0)
  let edges := fun u v => ∃ before trace after, target before = .next trace after ∧
    pointId before = u ∧ pointId after = v
  let checks := fun pc => pc % 2 = 1
  let rank := fun pc => min bound (pc / 2)
  have atRank (s : State World) : rank (pointId s) = remaining s := by
    have half : pointId s / 2 = remaining s := by
      unfold pointId
      split <;> omega
    exact (congrArg (min bound) half).trans (Nat.min_eq_right (bounded s))
  have atCheck (s : State World) : checks (pointId s) ↔ stepCharges target s = true := by
    unfold checks pointId
    split <;> simp_all
  have quietCheck {before after : State World} {trace : Trace}
      (take : target before = .next trace after) (silent : schedulerObs trace = none) :
      checks (pointId before) ↔ after.process.reds < before.process.reds := by
    rw [atCheck before]
    simp [stepCharges, take, silent]
  refine ⟨pointId, edges, checks, bound, ⟨rank, fun _ => Nat.min_le_left _ _, ?_⟩, ?_⟩
  · rintro _ _ ⟨before, trace, after, take, rfl, rfl⟩ nonCheck
    have silent : schedulerObs trace = none := by
      cases obs : schedulerObs trace with
      | none => rfl
      | some result =>
        exact (nonCheck ((atCheck before).mpr (by simp [stepCharges, take, obs]))).elim
    have cost := progress take silent
    have equal := Nat.le_antisymm cost.1 (Nat.le_of_not_gt (fun lt =>
      nonCheck ((quietCheck take silent).mpr lt)))
    rw [atRank after, atRank before]
    exact cost.2 equal
  · constructor
    · rintro before _ after ⟨trace, take, _⟩
      exact ⟨before, trace, after, take, rfl, rfl⟩
    · rintro _ _ ⟨trace, take, silent⟩ checked
      exact (quietCheck take silent).mp checked
    · rintro _ _ ⟨trace, take, silent⟩ nonCheck
      exact Nat.le_antisymm (progress take silent).1
        (Nat.le_of_not_gt (fun lt => nonCheck ((quietCheck take silent).mpr lt)))

/-- Quiet source replay also supplies the target rank, using the source
rank at the replay's identical endpoints. -/
def QuietRunRefines.preemption {target source : StepFn (State World)}
    (quiet : QuietRunRefines target source) (cert : PreemptionCertificate source) :
    PreemptionCertificate target :=
  PreemptionCertificate.ofBoundedRank (fun state => cert.rank.rank (cert.pointId state))
    cert.rankBound (fun state => cert.rank.bounded (cert.pointId state))
    (quietStep_cost quiet cert)

theorem Segment.quiet_followed {step : StepFn (State World)} {before ready after : State World}
    {count : Nat} {earlier trace : Trace} (segment : Segment step before count earlier ready)
    (silent : earlier = []) (last : step ready = .next trace after) (quiet : schedulerObs trace = none)
    (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop) :
    QuietRun (reductionMachine step pointId edges checks) (count + 1) before after := by
  induction segment with
  | nil => exact .succ ⟨trace, last, quiet⟩ (.zero _)
  | cons first _ ih =>
    obtain ⟨rfl, silentTail⟩ := List.append_eq_nil_iff.mp silent
    exact .succ ⟨[], first, rfl⟩ (ih silentTail last)

/-- Transfer a source scheduler certificate across relocated states. A
target-only quiet step decreases the bounded local phase, so it cannot
delay the next source reduction indefinitely. -/
def PreemptionCertificate.ofQuietReplay {target source : StepFn (State World)}
    (cert : PreemptionCertificate source) (embed : State World → State World)
    (sameReds : ∀ state, (embed state).process.reds = state.process.reds)
    (phase : State World → Nat) (limit : Nat) (phaseBound : ∀ state, phase state ≤ limit)
    (replay : ∀ {before trace after}, target before = .next trace after →
      schedulerObs trace = none →
      ∃ steps, QuietRun (reductionMachine source cert.pointId cert.edges cert.checks)
        steps (embed before) (embed after) ∧ (steps = 0 → phase after < phase before)) :
    PreemptionCertificate target := by
  let origin := fun state => cert.rank.rank (cert.pointId (embed state))
  let weight := limit + 1
  let remaining := fun state => weight * origin state + phase state
  refine .ofBoundedRank remaining (weight * cert.rankBound + limit) (fun state =>
    Nat.add_le_add (Nat.mul_le_mul_left _ (cert.rank.bounded _)) (phaseBound state)) ?_
  intro before trace after take quiet
  obtain ⟨steps, path, localProgress⟩ := replay take quiet
  have cost := quietRun_cost cert.rank cert.contract path
  have reds : after.process.reds ≤ before.process.reds := by
    have sourceReds := cost.1
    change (embed after).process.reds ≤ (embed before).process.reds at sourceReds
    simpa only [sameReds] using sourceReds
  refine ⟨reds, fun equal => ?_⟩
  by_cases empty : steps = 0
  · subst steps
    have atSameSource : embed before = embed after := quietRun_same_endpoint path
    have sameRank : origin before = origin after := congrArg (cert.rank.rank ∘ cert.pointId) atSameSource
    have falls := localProgress rfl
    change weight * origin after + phase after < weight * origin before + phase before
    rw [sameRank]
    omega
  · have potential := cost.2
    change steps + ((embed after).process.reds * (cert.rankBound + 1) + origin after) ≤
      (embed before).process.reds * (cert.rankBound + 1) + origin before at potential
    rw [sameReds, sameReds, equal] at potential
    have falls : origin after + 1 ≤ origin before := by omega
    have atNextRank : weight * origin after + phase after < weight * (origin after + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have bound := phaseBound after
      change weight * origin after + phase after < weight * origin after + (limit + 1)
      omega
    exact Nat.lt_of_lt_of_le atNextRank
      (Nat.le_trans (Nat.mul_le_mul_left weight falls) (Nat.le_add_right _ _))

theorem exists_least_nat {holds : Nat → Prop} (witness : ∃ n, holds n) :
    ∃ n, holds n ∧ ∀ m, holds m → n ≤ m := by
  classical
  obtain ⟨bound, accepted⟩ := witness
  induction bound using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m, m < n ∧ holds m
    · obtain ⟨m, before, valid⟩ := earlier
      exact ih m before valid
    · exact ⟨n, accepted, fun m valid => Nat.le_of_not_gt (fun before => earlier ⟨m, before, valid⟩)⟩

/-- A local scheduling proof needs source replay only for target steps
that spend no reductions. A new reduction check can decrease the budget
directly. Where replay takes zero source steps, the target phase decreases. -/
noncomputable def PreemptionCertificate.ofRelationalNonChargingReplay
    {target source : StepFn (State World)} (cert : PreemptionCertificate source)
    (related : State World → State World → Prop)
    (covered : ∀ targetState, ∃ sourceState, related targetState sourceState)
    (sameReds : ∀ {targetState sourceState}, related targetState sourceState →
      sourceState.process.reds = targetState.process.reds)
    (phase : State World → Nat) (limit : Nat) (phaseBound : ∀ state, phase state ≤ limit)
    (reductions : ∀ {before trace after}, target before = .next trace after →
      schedulerObs trace = none → after.process.reds ≤ before.process.reds)
    (replay : ∀ {before trace after sourceBefore}, target before = .next trace after →
      schedulerObs trace = none → after.process.reds = before.process.reds →
      related before sourceBefore →
      ∃ steps sourceAfter, related after sourceAfter ∧
        QuietRun (reductionMachine source cert.pointId cert.edges cert.checks)
          steps sourceBefore sourceAfter ∧ (steps = 0 → phase after < phase before)) :
    PreemptionCertificate target := by
  classical
  let sourceRank := cert.rank.rank ∘ cert.pointId
  let attainable (state : State World) (rank : Nat) :=
    ∃ origin, related state origin ∧ sourceRank origin = rank
  have existsRank (state : State World) : ∃ rank, attainable state rank := by
    obtain ⟨origin, rel⟩ := covered state
    exact ⟨sourceRank origin, origin, rel, rfl⟩
  let leastRank := fun state => exists_least_nat (existsRank state)
  let rank := fun state => Classical.choose (leastRank state)
  have least (state : State World) : attainable state (rank state) :=
    (Classical.choose_spec (leastRank state)).1
  have lower (state : State World) (origin : State World) (rel : related state origin) :
      rank state ≤ sourceRank origin :=
    (Classical.choose_spec (leastRank state)).2 _ ⟨origin, rel, rfl⟩
  let weight := limit + 1
  refine .ofBoundedRank (fun state => weight * rank state + phase state)
    (weight * cert.rankBound + limit) ?_ ?_
  · intro state
    obtain ⟨origin, _, atRank⟩ := least state
    have bounded : rank state ≤ cert.rankBound := atRank ▸ cert.rank.bounded (cert.pointId origin)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ bounded) (phaseBound state)
  · intro before trace after take quiet
    refine ⟨reductions take quiet, fun equal => ?_⟩
    obtain ⟨sourceBefore, relatedBefore, atRank⟩ := least before
    obtain ⟨steps, sourceAfter, relatedAfter, path, localProgress⟩ := replay take quiet equal relatedBefore
    have cost := (quietRun_cost cert.rank cert.contract path).2
    by_cases empty : steps = 0
    · subst steps
      have sameSource := quietRun_same_endpoint path
      have rankLe : rank after ≤ rank before := by
        rw [← atRank, sameSource]
        exact lower after sourceAfter relatedAfter
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left weight rankLe) (localProgress rfl)
    · change steps + (sourceAfter.process.reds * (cert.rankBound + 1) + sourceRank sourceAfter) ≤
        sourceBefore.process.reds * (cert.rankBound + 1) + sourceRank sourceBefore at cost
      rw [sameReds relatedBefore, sameReds relatedAfter, equal, atRank] at cost
      have nextRank := lower after sourceAfter relatedAfter
      have falls : rank after + 1 ≤ rank before := by omega
      have within : weight * rank after + phase after < weight * (rank after + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have bound := phaseBound after
        change weight * rank after + phase after < weight * rank after + (limit + 1)
        omega
      exact Nat.lt_of_lt_of_le within
        (Nat.le_trans (Nat.mul_le_mul_left weight falls) (Nat.le_add_right _ _))

/-- Transfer a source scheduler certificate through a relation that may
merge different source states. Replay is required from every related
source, including the one with the least rank. A target-only step must
decrease a bounded phase. -/
noncomputable def PreemptionCertificate.ofRelationalQuietReplay
    {target source : StepFn (State World)} (cert : PreemptionCertificate source)
    (related : State World → State World → Prop)
    (covered : ∀ targetState, ∃ sourceState, related targetState sourceState)
    (sameReds : ∀ {targetState sourceState}, related targetState sourceState →
      sourceState.process.reds = targetState.process.reds)
    (phase : State World → Nat) (limit : Nat) (phaseBound : ∀ state, phase state ≤ limit)
    (replay : ∀ {before trace after sourceBefore}, target before = .next trace after →
      schedulerObs trace = none → related before sourceBefore →
      ∃ steps sourceAfter, related after sourceAfter ∧
        QuietRun (reductionMachine source cert.pointId cert.edges cert.checks)
          steps sourceBefore sourceAfter ∧ (steps = 0 → phase after < phase before)) :
    PreemptionCertificate target :=
  .ofRelationalNonChargingReplay cert related covered sameReds phase limit phaseBound
    (by
      intro before trace after take quiet
      obtain ⟨origin, rel⟩ := covered before
      obtain ⟨_, next, nextRel, run, _⟩ := replay take quiet rel
      have spent : next.process.reds ≤ origin.process.reds :=
        (quietRun_cost cert.rank cert.contract run).1
      simpa only [sameReds rel, sameReds nextRel] using spent)
    (fun take quiet _ rel => replay take quiet rel)

/-- An optimization can change the representation and location of internal
states. It must start the simulation on each exported call and carry forward
the scheduler guarantee using a certificate for the transformed program. -/
structure ProgramPass where
  apply : FullSsa.Program → FullSsa.Program
  simulation : ∀ (runtime : Runtime World) (program : FullSsa.Program),
    program.RuntimeLinked runtime →
    StutteringSimulation (FullSsa.step runtime (apply program)) (FullSsa.step runtime program)
  exports : ∀ (program : FullSsa.Program) (call : ExportedCall),
    (call.entry (apply program)).isSome = (call.entry program).isSome
  signatures : ∀ program, funSignatures (apply program).funs = funSignatures program.funs
  atoms : ∀ program, (apply program).atomTable = program.atomTable
  initial : ∀ (runtime : Runtime World) (program : FullSsa.Program)
    (linked : program.RuntimeLinked runtime) (call : ExportedCall) (process : Process World) {target source : Point},
    call.ValidFor program →
    call.entry (apply program) = some target → call.entry program = some source →
    (simulation runtime program linked).related (State.initial target process call.args)
      (State.initial source process call.args)
  /-- A scheduling guarantee for each uninterrupted part of an activation.
  A whole-machine quiet bound also needs the starting stack depth or a
  runtime reduction contract for the return path. -/
  preemption : ∀ (runtime : Runtime World) (program : FullSsa.Program),
    program.RuntimeLinked runtime →
    PreemptionCertificate (reachableLocalStep runtime program) →
    PreemptionCertificate (reachableLocalStep runtime (apply program))

private theorem CertifiedPass.source_reachable (pass : CertifiedPass)
    {runtime : Runtime World} {program : FullSsa.Program}
    (exports : (pass.apply program).exports = program.exports)
    (funs : (pass.apply program).funs = program.funs)
    (exactStates : ∀ {target source : State World},
      (pass.simulation runtime program).related target source → target = source)
    {state} (reachable : ProgramReachable runtime (pass.apply program) state) :
    ProgramReachable runtime program state := by
  induction reachable with
  | entry call process point valid entry =>
    exact .entry call process point (by simpa only [ExportedCall.ValidFor, funs] using valid)
      (by simpa only [ExportedCall.entry, exports] using entry)
  | @next before after trace _ executed reached =>
    obtain ⟨n, trace, sourceAfter, runs, related, _, _⟩ :=
      (pass.simulation runtime program).continuing (pass.initial runtime program before) executed
    exact (exactStates related).symm ▸ reached.segment runs
  | @blocked before after trace _ executed reached =>
    obtain ⟨n, earlier, last, ready, sourceAfter, runs, blocked, related, _⟩ :=
      (pass.simulation runtime program).suspended (pass.initial runtime program before) executed
    exact (exactStates related).symm ▸ (reached.segment runs).blocked blocked

private theorem QuietRunRefines.reachable {runtime : Runtime World}
    {source target : FullSsa.Program}
    (global : QuietRunRefines (ssaLocalStep runtime target) (ssaLocalStep runtime source))
    (sourceReachable : ∀ {state}, ProgramReachable runtime target state → ProgramReachable runtime source state) :
    QuietRunRefines (reachableLocalStep runtime target) (reachableLocalStep runtime source) := by
  intro pointId edges checks n before after run
  cases n with
  | zero =>
    cases quietRun_same_endpoint run
    exact ⟨0, Nat.le_refl 0, .zero _⟩
  | succ n =>
    obtain ⟨next, first, _⟩ := quietRun_first run
    obtain ⟨trace, executed, seen⟩ := first
    have origin := sourceReachable (reachableLocalStep_next.mp executed).1
    obtain ⟨count, enough, replay⟩ :=
      global pointId edges checks (quietRun_unrestrict run)
    exact ⟨count, enough, origin.local_quiet_run replay⟩

noncomputable def CertifiedPass.toProgramPass (pass : CertifiedPass)
    (sameExports : ∀ program, (pass.apply program).exports = program.exports)
    (sameFuns : ∀ program, (pass.apply program).funs = program.funs)
    (sameAtoms : ∀ program, (pass.apply program).atomTable = program.atomTable)
    (quiet : ∀ {World} (runtime : Runtime World) (program : FullSsa.Program),
      QuietRunRefines (ssaLocalStep runtime (pass.apply program)) (ssaLocalStep runtime program))
    (exactStates : ∀ {World} (runtime : Runtime World) program {target source : State World},
      (pass.simulation runtime program).related target source → target = source) :
    ProgramPass where
  apply := pass.apply
  simulation := fun runtime program _ => pass.simulation runtime program
  exports := fun program call => by simp only [ExportedCall.entry, sameExports]
  signatures := fun program => congrArg funSignatures (sameFuns program)
  atoms := sameAtoms
  initial := by
    intro World runtime program _ call process target source _ ht hs
    have same : call.entry (pass.apply program) = call.entry program := by
      simp only [ExportedCall.entry, sameExports]
    rw [same, hs] at ht
    cases ht
    exact pass.initial runtime program _
  preemption := fun runtime program _ cert =>
    ((quiet runtime program).reachable
      (pass.source_reachable (sameExports program) (sameFuns program) (exactStates runtime program))).preemption cert

structure ProgramPipelineSound (runtime : Runtime World) (source target : FullSsa.Program) : Prop where
  exports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry source).isSome
  signatures : funSignatures target.funs = funSignatures source.funs
  atoms : target.atomTable = source.atomTable
  finite : source.RuntimeLinked runtime → ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor source → call.entry target = some t → call.entry source = some s →
    ObservableTraceRefines (executionTraces runtime target (State.initial t process call.args))
      (executionTraces runtime source (State.initial s process call.args))
  infinite : source.RuntimeLinked runtime → ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor source → call.entry target = some t → call.entry source = some s →
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source)
      (State.initial t process call.args) (State.initial s process call.args)
  preemption : source.RuntimeLinked runtime → PreemptionCertificate (reachableLocalStep runtime source) →
    Nonempty (PreemptionCertificate (reachableLocalStep runtime target))

theorem ProgramPass.sound (pass : ProgramPass) (runtime : Runtime World) (source : FullSsa.Program) :
    ProgramPipelineSound runtime source (pass.apply source) where
  exports := pass.exports source
  signatures := pass.signatures source
  atoms := pass.atoms source
  finite := by
    intro linked call process t s valid ht hs
    exact (pass.simulation runtime source linked).finite (pass.initial runtime source linked call process valid ht hs)
  infinite := by
    intro linked call process t s valid ht hs states events run
    exact (pass.simulation runtime source linked).infinite (pass.initial runtime source linked call process valid ht hs) run
  preemption := fun linked cert => ⟨pass.preemption runtime source linked cert⟩

theorem ProgramPipelineSound.refl (runtime : Runtime World) (program : FullSsa.Program) :
    ProgramPipelineSound runtime program program where
  exports := fun _ => rfl
  signatures := rfl
  atoms := rfl
  finite := by
    intro _ call process t s _ ht hs
    rw [ht] at hs
    cases hs
    exact TraceRefines.refl _
  infinite := by
    intro _ call process t s _ ht hs
    rw [ht] at hs
    cases hs
    exact InfiniteTraceRefines.refl _ _
  preemption := fun _ cert => ⟨cert⟩

private theorem intermediateEntry {middle target : FullSsa.Program} {call : ExportedCall}
    {t : Point} (ht : call.entry target = some t)
    (exports : (call.entry target).isSome = (call.entry middle).isSome) :
    ∃ m, call.entry middle = some m := by
  cases hm : call.entry middle with
  | none => simp [ht, hm] at exports
  | some m => exact ⟨m, rfl⟩

theorem ProgramPipelineSound.trans {runtime : Runtime World} {a b c : FullSsa.Program}
    (ab : ProgramPipelineSound runtime a b) (bc : ProgramPipelineSound runtime b c) :
    ProgramPipelineSound runtime a c where
  exports := fun call => (bc.exports call).trans (ab.exports call)
  signatures := bc.signatures.trans ab.signatures
  atoms := bc.atoms.trans ab.atoms
  finite := by
    intro linked call process t s valid ht hs
    obtain ⟨_, hm⟩ := intermediateEntry ht (bc.exports call)
    have midValid : call.ValidFor b := by
      simpa only [ExportedCall.ValidFor, ab.signatures] using valid
    have midLinked := FullSsa.Program.runtimeLinked_of_atoms ab.atoms linked
    exact TraceRefines.trans (bc.finite midLinked call process midValid ht hm)
      (ab.finite linked call process valid hm hs)
  infinite := by
    intro linked call process t s valid ht hs
    obtain ⟨_, hm⟩ := intermediateEntry ht (bc.exports call)
    have midValid : call.ValidFor b := by
      simpa only [ExportedCall.ValidFor, ab.signatures] using valid
    have midLinked := FullSsa.Program.runtimeLinked_of_atoms ab.atoms linked
    exact (bc.infinite midLinked call process midValid ht hm).trans
      (ab.infinite linked call process valid hm hs)
  preemption := by
    intro linked cert
    have midLinked := FullSsa.Program.runtimeLinked_of_atoms ab.atoms linked
    exact (ab.preemption linked cert).elim (bc.preemption midLinked)

def optimizePrograms (passes : List ProgramPass) (source : FullSsa.Program) : FullSsa.Program :=
  passes.foldl (fun program pass => pass.apply program) source

theorem optimizePrograms_sound (passes : List ProgramPass) (runtime : Runtime World)
    (source : FullSsa.Program) : ProgramPipelineSound runtime source (optimizePrograms passes source) := by
  induction passes generalizing source with
  | nil => exact ProgramPipelineSound.refl runtime source
  | cons pass rest ih => exact (pass.sound runtime source).trans (ih (pass.apply source))

end BeamcProofs.Opt.FullPassSound
