import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopSource

/-! End-to-end coverage of the loop example. After the entry, four paired
sites repeat forever: the forward jump onto the loop header (a jump and the
inserted check), the header's label, the header's fall-through onto block 3,
and the back jump onto the header (again a jump and the check). Each site
comes from the production lift through `placement`, `jumpLanding` and
`fallLanding`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop

open Spec FullMachine LiftGuard LiftReverse LiftMixed
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable Steps)
open BeamcProofs.Opt.FullPassSound (Segment eraseRuntimeEvents eraseRuntimeEvents_append)
open Aeneas Aeneas.Std beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Loop

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedLoopCoverage (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

variable {World : Type}

private theorem jumpRun (runtime : Runtime World) (state : State World) (pc : Nat) :
    ∃ trace next, FullMachine.jump runtime state pc = .next trace next ∧
      eraseRuntimeEvents trace = [] ∧ next.frame = (state.atPc pc).frame ∧
      next.stack = state.stack ∧ next.process = { state.process with reds := next.process.reds } := by
  unfold FullMachine.jump
  split
  · exact ⟨(state.charge runtime 1).1, (state.charge runtime 1).2.atPc pc, rfl,
      by simp only [State.charge, Spec.charge]; split <;> rfl, rfl, rfl, rfl⟩
  · exact ⟨[], state.atPc pc, rfl, rfl, rfl, rfl, by cases state; rfl⟩

/-- Every body instruction is a jump, so the source always steps. -/
theorem sourceStepAt {source : SourceProgram} (rows : LoopRows source) (runtime : Runtime World)
    {args : List FullVal} {s : State World} {pc : Nat} (at_ : s.frame = frameAt args pc)
    (lower : 2 ≤ pc) (upper : pc ≤ 6) :
    ∃ trace next, sourceStep runtime source s = .next trace next ∧
      eraseRuntimeEvents trace = [] ∧ next.frame = frameAt args (sourceNext pc) ∧
      next.stack = s.stack ∧ next.process = { s.process with reds := next.process.reds } := by
  have fetched : source.fetch s.frame.point = some (.reference (.jump (sourceNext pc))) := by
    rw [at_]
    exact rows pc lower upper
  obtain ⟨trace, next, ran, silent, frame, stack, process⟩ := jumpRun runtime s (sourceNext pc)
  refine ⟨trace, next, (source_fetch_reference runtime source s fetched).trans ran, silent, ?_, stack,
    process⟩
  rw [frame]
  change { s.frame with point := { s.frame.point with pc := sourceNext pc } } = _
  rw [at_]
  rfl

/-- A linked jump followed by a landing path, as one target segment. -/
private theorem landingSegment (runtime : Runtime World) {program : LiftSsaExt.Program} {t : State World}
    {dest : Nat} {landing : Frame} {count : Nat}
    (targetAt : program.fetch t.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) ⟨dest, []⟩ ⟨dest, []⟩))))
    (path : LandingPrefixAt program
      ((t.withRegs (([] : List (Nat × FullVal)).foldl (fun rs (slot, value) => rs.write slot value)
        t.frame.regs)).atPc dest).frame landing count) :
    ∃ trace expected, Segment (LiftSsaExt.step runtime program) t (count + 1) trace expected ∧
      expected.frame = landing ∧ expected.stack = t.stack := by
  have full : LandingPrefixAt program t.frame landing (count + 1) := .jump targetAt rfl path
  obtain ⟨trace, expected, ran, _, frame, stack, _⟩ := full.run runtime t rfl
  exact ⟨trace, expected, ran, frame, stack⟩

private theorem fetchAt (atoms : alloc.vec.Vec String) (args : List FullVal) (pc : Nat) :
    (target atoms).fetch (frameAt args pc).point = targetRows[pc]? :=
  targetFetch atoms pc

def pairSource : Nat → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | _ => 6

def pairTarget : Nat → Nat
  | 0 => 2
  | 1 | 2 => 4
  | _ => 5

/-- The four paired cursors of the loop. -/
def Paired (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (program : LiftSsaExt.Program) (args : List FullVal)
    (s t : State World) : Prop :=
  ∃ i, i < 4 ∧ s.frame = frameAt args (pairSource i) ∧ t.frame = frameAt args (pairTarget i) ∧
    s.stack = [] ∧ t.stack = [] ∧ StatesAgree core program s t

private theorem reachable_at {source : SourceProgram} (rows : LoopRows source) (runtime : Runtime World)
    {args : List FullVal} {start s : State World} {trace : Trace}
    (steps : Steps (sourceStep runtime source) start trace s)
    (first : ∃ pc, 3 ≤ pc ∧ pc ≤ 6 ∧ start.frame = frameAt args pc) :
    ∃ pc, 3 ≤ pc ∧ pc ≤ 6 ∧ s.frame = frameAt args pc := by
  induction steps with
  | refl => exact first
  | next ran _ ih =>
    obtain ⟨pc, lower, upper, at_⟩ := first
    obtain ⟨_, next, ran', _, frame, _, _⟩ := sourceStepAt rows runtime at_ (by omega) upper
    obtain ⟨_, rfl⟩ := TracedStep.next_deterministic ran ran'
    refine ih ⟨sourceNext pc, ?_, ?_, frame⟩ <;> interval_cases pc <;> decide

theorem coverage (plan : LiftPlan) (mc : ssa.program.ModCtx) (literals : plan.literals.val = [])
    {source : SourceProgram} (rows : LoopRows source) (runtime : Runtime World) (args : List FullVal)
    (s t : State World) (sAt : s.frame = frameAt args 3) (tAt : t.frame = frameAt args 2)
    (sStack : s.stack = []) (tStack : t.stack = []) (agrees : StatesAgree (core plan.ctx.atoms.names)
      (target plan.ctx.atoms.names) s t) :
    Nonempty (CoupledCoverage (core plan.ctx.atoms.names) runtime source (target plan.ctx.atoms.names) s t) := by
  let program := target plan.ctx.atoms.names
  refine ⟨CoupledCoverage.ofContinuingSites (Paired (core plan.ctx.atoms.names) program args)
    ⟨0, by decide, sAt, tAt, sStack, tStack, agrees⟩ ?_ (fun _ _ ⟨_, _, _, _, _, _, agreement⟩ => agreement)
    ?_ ?_⟩
  · intro u _ v _ m f callArgs mode modOperand funOperand operands targetMode reached _ _ fetched
    obtain ⟨_, steps⟩ := reached
    obtain ⟨pc, lower, upper, at_⟩ := reachable_at rows runtime steps ⟨3, by decide, by decide, sAt⟩
    rw [at_] at fetched
    change source.fetch ⟨31, pc⟩ = _ at fetched
    rw [rows pc (by omega) upper] at fetched
    cases fetched
  · rintro ⟨sf, ss, sp⟩ ⟨tf, ts, tp⟩ s' events _ _ ⟨i, inside, sFrame, tFrame, sS, tS, agreement⟩ step
    dsimp only at sFrame tFrame sS tS
    subst sFrame tFrame sS tS
    interval_cases i
    · obtain ⟨_, next, ran, _, nextFrame, nextStack, _⟩ :=
        sourceStepAt rows runtime (s := ⟨_, [], sp⟩) (pc := 3) rfl (by decide) (by decide)
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step ran
      obtain ⟨site, _⟩ := placement plan mc literals args .jump
      have path : LandingPrefixAt program (frameAt args 3) (frameAt args 4) 1 :=
        .check (fetchAt _ args 3) (.done _)
      obtain ⟨trace, expected, segment, expectedFrame, expectedStack⟩ :=
        landingSegment runtime (t := ⟨_, [], tp⟩) (fetchAt _ args 2) path
      exact ⟨1 + 1, trace, expected,
        .placed site (.jumpToLabel (rows 3 (by decide) (by decide)) (fetchAt _ args 2) rfl path
          (.inr (jumpLanding plan mc literals args .jump (.inl rfl)))),
        segment, fun agreed => ⟨1, by decide, nextFrame, expectedFrame, nextStack, expectedStack, agreed⟩⟩
    · obtain ⟨_, next, ran, _, nextFrame, nextStack, _⟩ :=
        sourceStepAt rows runtime (s := ⟨_, [], sp⟩) (pc := 4) rfl (by decide) (by decide)
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step ran
      exact ⟨0, [], _, .blockLabel (jumpLanding plan mc literals args .jump (.inl rfl))
          (rows 4 (by decide) (by decide)), .nil _,
        fun agreed => ⟨2, by decide, nextFrame, rfl, nextStack, rfl, agreed⟩⟩
    · obtain ⟨_, next, ran, _, nextFrame, nextStack, _⟩ :=
        sourceStepAt rows runtime (s := ⟨_, [], sp⟩) (pc := 5) rfl (by decide) (by decide)
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step ran
      obtain ⟨site, _⟩ := placement plan mc literals args .fall
      obtain ⟨landed, _⟩ := fallLanding plan mc literals args
      obtain ⟨trace, expected, segment, expectedFrame, expectedStack⟩ :=
        landingSegment runtime (t := ⟨_, [], tp⟩) (fetchAt _ args 4) (.done _)
      exact ⟨0 + 1, trace, expected,
        .placed site (.jumpToLabel (rows 5 (by decide) (by decide)) (fetchAt _ args 4) rfl (.done _)
          (.inl ⟨landed⟩)),
        segment, fun agreed => ⟨3, by decide, nextFrame, expectedFrame, nextStack, expectedStack, agreed⟩⟩
    · obtain ⟨_, next, ran, _, nextFrame, nextStack, _⟩ :=
        sourceStepAt rows runtime (s := ⟨_, [], sp⟩) (pc := 6) rfl (by decide) (by decide)
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step ran
      obtain ⟨site, _⟩ := placement plan mc literals args .back
      have path : LandingPrefixAt program (frameAt args 3) (frameAt args 4) 1 :=
        .check (fetchAt _ args 3) (.done _)
      obtain ⟨trace, expected, segment, expectedFrame, expectedStack⟩ :=
        landingSegment runtime (t := ⟨_, [], tp⟩) (fetchAt _ args 5) path
      exact ⟨1 + 1, trace, expected,
        .placed site (.jumpToLabel (rows 6 (by decide) (by decide)) (fetchAt _ args 5) rfl path
          (.inr (jumpLanding plan mc literals args .back (.inr rfl)))),
        segment, fun agreed => ⟨1, by decide, nextFrame, expectedFrame, nextStack, expectedStack, agreed⟩⟩
  · rintro u _ _ _ ⟨i, inside, uFrame, _⟩ never
    obtain ⟨_, _, ran, _⟩ := sourceStepAt rows runtime uFrame (by interval_cases i <;> decide)
      (by interval_cases i <;> decide)
    exact (never _ _ ran).elim

/-- The loop's entry: the source passes the function's label, the target its
entry check and jump, and from there the paired sites cover every step. -/
theorem alignment (plan : LiftPlan) (mc : ssa.program.ModCtx) (literals : plan.literals.val = [])
    {source : SourceProgram} (rows : LoopRows source) (runtime : Runtime World) (process : Process World)
    (args : List FullVal) :
    LiftOptimized.EntryAlignment (core plan.ctx.atoms.names) runtime source (target plan.ctx.atoms.names)
      (State.initial ⟨31, 2⟩ process args) (State.initial ⟨31, 0⟩ process args) := by
  obtain ⟨sourceTrace, s, sourceRan, sourceSilent, sourceFrame, sourceStack, sourceProcess⟩ :=
    sourceStepAt rows runtime (s := State.initial ⟨31, 2⟩ process args) (pc := 2) rfl (by decide) (by decide)
  have path : LandingPrefixAt (target plan.ctx.atoms.names) (frameAt args 0) (frameAt args 2) 2 :=
    .check (fetchAt _ args 0) (.jump (fetchAt _ args 1) rfl (.done _))
  obtain ⟨targetTrace, t, targetRan, targetSilent, targetFrame, targetStack, targetProcess⟩ :=
    path.run runtime (State.initial ⟨31, 0⟩ process args) rfl
  obtain ⟨site, _⟩ := placement plan mc literals args .jump
  have agrees : StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names) s t := by
    refine ⟨.inl ⟨?_⟩, ?_, ?_⟩
    · rw [sourceFrame, targetFrame]
      exact site
    · rw [sourceStack, targetStack]
      exact .nil
    · rw [sourceProcess, targetProcess]
      rfl
  exact ⟨s, t, 1, 2, sourceTrace, targetTrace, by simpa only [List.append_nil] using Segment.cons sourceRan (.nil _),
    sourceSilent, targetRan, targetSilent,
    coverage plan mc literals rows runtime args s t sourceFrame targetFrame sourceStack targetStack agrees⟩

/-- The same alignment for the source program the production frontend
projects from the loop module, canonicalized by the names the projection
returns. -/
theorem production_alignment (plan : LiftPlan) (mc : ssa.program.ModCtx) (literals : plan.literals.val = [])
    (modules : plan.prog.modules.val = [beamModule]) (ctx : plan.ctx.mods.val = [mc])
    (named : mc.mod_atom.val = 31) (runtime : Runtime World) (process : Process World) (args : List FullVal) :
    ∃ raw ids, LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      LiftOptimized.EntryAlignment (core plan.ctx.atoms.names) runtime (folded raw ids)
        (target plan.ctx.atoms.names) (State.initial ⟨31, 2⟩ process args) (State.initial ⟨31, 0⟩ process args) := by
  obtain ⟨raw, ids, projected, exported, rows⟩ := rawProjection plan mc modules ctx named
  exact ⟨raw, ids, projected, exported, alignment plan mc literals (foldedRows rows ids) runtime process args⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop
