import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations
import BeamcProofs.Sim.BeamToSsa.LiftEchoCompile
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureEmission
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites
import BeamcProofs.Sim.BeamToSsa.LiftResumable
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open LiftReverse LiftOptimized
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedEchoAlignment (n) : LiftMixed.ProgOf (echoCore n) := ⟨none⟩

def external : Exports := fun _ _ _ => .undefined

private theorem projectEcho_exists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (funIndex := none) (echoCore atoms) external).isSome = true := by
  with_unfolding_all rfl

def echoProgram (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) (echoCore atoms) external).get (projectEcho_exists atoms)

theorem projectEcho (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (funIndex := none) (echoCore atoms) external = some (echoProgram atoms) :=
  (Option.some_get _).symm

def echoRuntime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

def echoProcess : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
def echoSSAStart : State Unit := State.initial ⟨31, 0⟩ echoProcess [.int 27]

def echoSSAChecked : State Unit := (echoSSAStart.charge echoRuntime 1).2.advance

private def echoSSABody : State Unit :=
  (echoSSAChecked.withRegs (echoSSAChecked.frame.regs.write 2 (.int 27))).atPc 2

theorem echoSteps (atoms : alloc.vec.Vec String) :
    FullSsa.step echoRuntime (echoProgram atoms) echoSSAStart = .next [] echoSSAChecked ∧
      FullSsa.step echoRuntime (echoProgram atoms) echoSSAChecked = .next [] echoSSABody ∧
      FullSsa.step echoRuntime (echoProgram atoms) echoSSABody =
        .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

def echoSourceStart : State Unit := State.initial ⟨31, 2⟩ echoProcess [.int 27]
private def echoSourceBody : State Unit := echoSourceStart.atPc 3

private theorem echoRenamedStart (names : LiftSourceNames.ModuleNames) :
    LiftRename.state (LiftRename.forward names) echoSourceStart = echoSourceStart := by
  have regs : LiftRename.regs (LiftRename.forward names) echoSourceStart.frame.regs =
      echoSourceStart.frame.regs := by
    funext i
    cases i <;> rfl
  change { echoSourceStart with frame := { echoSourceStart.frame with
    regs := LiftRename.regs (LiftRename.forward names) echoSourceStart.frame.regs } } = _
  rw [regs]

private def EchoSourceRows (raw : SourceProgram) : Prop :=
  raw.fetch ⟨31, 2⟩ = some (.reference (.jump 3)) ∧
    raw.fetch ⟨31, 3⟩ = some (.reference (.ret (.reg 0)))

private theorem echoSourceSteps {source : SourceProgram} (rows : EchoSourceRows source) :
    sourceStep echoRuntime source echoSourceStart = .next [] echoSourceBody ∧
      sourceStep echoRuntime source echoSourceBody = .done [.evReturn (.int 27)] (.returned (.int 27)) :=
  ⟨(source_fetch_reference echoRuntime source echoSourceStart rows.1).trans rfl,
    (source_fetch_reference echoRuntime source echoSourceBody rows.2).trans rfl⟩

theorem reachable_done {World : Type} {step : State World → TracedStep (State World)}
    {start s : State World} {events : Trace} {final : Final}
    (done : step start = .done events final) (reachable : Reachable step start s) : s = start := by
  obtain ⟨_, path⟩ := reachable
  cases path with
  | refl => rfl
  | next first _ => rw [done] at first; cases first

theorem echoSourceCovered {raw : SourceProgram} (rows : EchoSourceRows raw)
    (ids : LiftSourceNames.ModuleNames) :
    ∀ s, Reachable (sourceStep echoRuntime raw) echoSourceStart s →
      ∀ ins, raw.fetch s.frame.point = some ins → LiftRename.SiteCondition ids echoRuntime s ins := by
  obtain ⟨first, last⟩ := echoSourceSteps rows
  intro s reached ins fetched
  obtain ⟨_, path⟩ := reached
  cases path with
  | refl =>
    change raw.fetch ⟨31, 2⟩ = some ins at fetched
    rw [rows.1] at fetched
    obtain rfl := Option.some.inj fetched
    exact ⟨by simp [LiftRename.sourceOperands, LiftRename.referenceOperands], trivial⟩
  | next step rest =>
    rw [first] at step
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj step
    obtain rfl := reachable_done last ⟨_, rest⟩
    change raw.fetch ⟨31, 3⟩ = some ins at fetched
    rw [rows.2] at fetched
    obtain rfl := Option.some.inj fetched
    exact ⟨by simp [LiftRename.sourceOperands, LiftRename.referenceOperands, LiftRename.LiteralFixed], trivial⟩

/-- The source the echo hop runs on: the projection's canonical modules with no closure tail
folded (`foldClosureTails` with no fold site), as `echoAlignment` states it. -/
def echoFolded (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames) : SourceProgram :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules ids raw)

private theorem echoFoldedRows {raw : SourceProgram} (rows : EchoSourceRows raw)
    (ids : LiftSourceNames.ModuleNames) : EchoSourceRows (echoFolded raw ids) := by
  have atLabel : (LiftSourceNames.canonicalModules ids raw).fetch ⟨31, 2⟩ =
      some (.reference (.jump 3)) := by
    rw [LiftSourceNames.canonical_fetch, rows.1]
    rfl
  have atReturn : (LiftSourceNames.canonicalModules ids raw).fetch ⟨31, 3⟩ =
      some (.reference (.ret (.reg 0))) := by
    rw [LiftSourceNames.canonical_fetch, rows.2]
    rfl
  exact ⟨LiftIndirect.folded_fetch atLabel, LiftIndirect.folded_fetch atReturn⟩

def echoTarget (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  .reference (echoProgram atoms)

theorem echoAlignment (atoms : alloc.vec.Vec String) (raw : SourceProgram)
    (ids : LiftSourceNames.ModuleNames) (rows : EchoSourceRows raw)
    (site : LiftMixed.FrameSite (echoCore atoms) echoSourceBody.frame echoSSABody.frame) :
    EntryAlignment (echoCore atoms) echoRuntime (echoFolded raw ids) (echoTarget atoms)
      (LiftRename.state (LiftRename.forward ids) echoSourceStart) echoSSAStart := by
  rw [echoRenamedStart]
  have foldedRows := echoFoldedRows rows ids
  obtain ⟨first, last⟩ := echoSourceSteps foldedRows
  obtain ⟨debit, jump, ret⟩ := echoSteps atoms
  have agree : LiftMixed.StatesAgree (echoCore atoms) (echoTarget atoms) echoSourceBody echoSSABody :=
    ⟨.inl site, .nil, rfl⟩
  refine ⟨echoSourceBody, echoSSABody, 1, 2, [], [], .cons first (.nil _), rfl,
    .cons debit (.cons jump (.nil _)), rfl, ?_⟩
  apply Nonempty.intro
  apply Coverage.couple (agreement := agree)
  refine ⟨?_, ?_⟩
  · intro s _ _ _ reached _ _ step
    obtain rfl := reachable_done last reached
    rw [last] at step
    cases step
  · intro s t reached targetReached _ _
    obtain rfl := reachable_done last reached
    have targetReturn :=
      (LiftSsaExt.step_reference echoRuntime (echoProgram atoms) echoSSABody).trans ret
    obtain rfl := reachable_done targetReturn targetReached
    rw [last]
    exact .done (.refl _) rfl ret rfl

def echoLink : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

theorem echoRawProjection (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (module : plan.prog.modules.val = [fixture])
    (ctx : plan.ctx.mods.val = [mc]) (named : mc.mod_atom.val = 31) :
    ∃ raw ids, LiftSourceNames.projectModules echoLink plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧ EchoSourceRows raw := by
  have map : LiftIndirect.closureNames fixture mc = [] := by with_unfolding_all rfl
  have row : LiftSourceNames.preparedModule echoLink plan (fun _ => []) 0 =
      (LiftGuard.projectSource echoLink fixture []).map fun source => (31, source, []) := by
    unfold LiftSourceNames.preparedModule
    rw [module, ctx]
    simp [named, map, show Frontend.atomId echoLink fixture 0 = some 31 from by with_unfolding_all rfl]
    cases projectSource echoLink fixture [] <;> rfl
  have rawModule : (LiftGuard.projectSource echoLink fixture []).isSome = true := by
    with_unfolding_all rfl
  have run : ∃ out, LiftSourceNames.projectModules echoLink plan (fun _ => []) = some out := by
    unfold LiftSourceNames.projectModules
    rw [module]
    obtain ⟨_, witness⟩ := Option.isSome_iff_exists.mp rawModule
    have okRow := row.trans (congrArg _ witness)
    simp [List.range_one, List.mapM, List.mapM.loop, okRow]
  obtain ⟨⟨raw, ids⟩, projected⟩ := run
  let source := (LiftGuard.projectSource echoLink fixture []).get rawModule
  have sourceProjected : LiftGuard.projectSource echoLink fixture [] = some source :=
    (Option.some_get _).symm
  obtain ⟨_, exports, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := fixture) (mc := mc) (source := source)
    (by rw [module]; rfl) (by rw [ctx]; rfl)
    (by rw [named]; with_unfolding_all rfl) sourceProjected
    (by simp [map]) (by simp [map])
  rw [named] at exports fetched
  refine ⟨raw, ids, projected, ?_, ?_⟩
  · rw [exports, (LiftSourceShadow.bifShadowed_false (link := echoLink) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f") (by with_unfolding_all rfl)
      (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel))]
    with_unfolding_all rfl
  · exact ⟨(fetched 2).trans (by with_unfolding_all rfl), (fetched 3).trans (by with_unfolding_all rfl)⟩


private theorem echoReturnReachable : LiftReachability.Reachable echoRawBlocks 2 :=
  .edge .entry ⟨echoRawEntry, vec [2#u32], 2#u32, rfl, echoEntrySuccessors, by simp [vec], rfl⟩

private theorem echoReachableRows (i : Nat) :
    LiftReachability.Reachable echoRawBlocks i ↔ i = 0 ∨ i = 2 := by
  constructor
  · intro reachable
    induction reachable with
    | entry => exact .inl rfl
    | @edge origin target _ edge ih =>
      obtain ⟨row, edges, id, lookup, successors, member, value⟩ := edge
      rcases ih with rfl | rfl
      · change some echoRawEntry = some row at lookup
        obtain rfl := Option.some.inj lookup.symm
        rw [echoEntrySuccessors] at successors
        obtain rfl := Result.ok_injective successors.symm
        change id ∈ [2#u32] at member
        obtain rfl := List.mem_singleton.mp member
        exact .inr value.symm
      · change some echoRawReturn = some row at lookup
        obtain rfl := Option.some.inj lookup.symm
        rw [echoReturnSuccessors] at successors
        obtain rfl := Result.ok_injective successors.symm
        change id ∈ [] at member
        cases member
  · rintro (rfl | rfl)
    · exact .entry
    · exact echoReturnReachable

private def echoVisited : alloc.vec.Vec U32 :=
  vec [0#u32, ssa.verify.NONE, 1#u32]

private theorem echoVisitedRows (i : Nat) :
    BeamcProofs.Ssa.marked echoVisited.val i ↔ LiftReachability.Reachable echoRawBlocks i := by
  rw [echoReachableRows]
  rcases i with _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, echoVisited, vec]

private theorem echoRegisterAgreement (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFrame.RegistersAgree (echoReturnCursor (echoLiftInput plan mc)) [0#u32]
      echoSourceBody.frame.regs echoSSABody.frame.regs := by
  constructor
  · intro i range id binding
    change i < 3 at range
    change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at binding
    rcases i with _ | _ | _ | i
    · obtain rfl := Option.some.inj (Option.some.inj binding.symm)
      with_unfolding_all rfl
    · cases binding
    · cases binding
    · omega
  · intro i range
    change i < 0 at range
    omega
  · intro i range id binding
    change i < 3 at range
    change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at binding
    rcases i with _ | _ | _ | i
    · with_unfolding_all rfl
    · cases binding
    · cases binding
    · omega
  · intro i range
    change i < 0 at range
    omega
  · intro i range
    change i < 0 at range
    omega
  · intro i range
    change i < 0 at range
    omega

theorem echoBodySite (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (emptyLiterals : plan.literals.val = []) :
    LiftMixed.FrameSite (echoCore plan.ctx.atoms.names) echoSourceBody.frame echoSSABody.frame := by
  obtain ⟨lifted, inputEq, emittedEq, emission⟩ := echoReturnEmission plan mc emptyLiterals
  let context := (Frontend.moduleContext echoLink fixture []).get (by with_unfolding_all rfl)
  let cursor := echoReturnCursor (echoLiftInput plan mc)
  let entry := echoFn.blocks.val[0]
  let ret := echoFn.blocks.val[1]
  refine ⟨{
    fn := echoFn
    lifted := lifted
    context := context
    block := 1#usize
    bytecode := 3#usize
    state := cursor
    base := 0
    offset := 0
    current := 2#u32
    dense := 1#u32
    original := echoRawReturn
    prefixRow := echoRawBefore
    row := ret
    entry := entry
    visited := echoVisited
    sameModule := by rw [inputEq]; with_unfolding_all rfl
    sourcePc := by with_unfolding_all rfl
    emission := emission
    active := rfl
    prefixAt := rfl
    originalAt := by rw [emittedEq]; rfl
    reachable := by rw [emittedEq]; exact echoReturnReachable
    visitedWidth := by rw [emittedEq]; rfl
    visitedRows := by rw [emittedEq]; exact echoVisitedRows
    rank := by with_unfolding_all rfl
    sourceMod := by with_unfolding_all rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := rfl
    entryAt := rfl
    instructionPrefix := List.nil_prefix
    widthLower := by decide
    widthUpper := by decide
    offsetEq := rfl
    targetPc := by with_unfolding_all rfl
    registers := echoRegisterAgreement plan mc
    registerWidth := ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := ⟨.nil, rfl, rfl⟩
    contextOrigin := fun _ h => nomatch h }⟩

def echoCall : ExportedCall := ⟨31, 32, [.int 27]⟩

theorem echoPlannedRow {plan : LiftPlan}
    (planned : lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])))
    (i : Usize) (f : ssa.SsaFunction) (localLits : alloc.vec.Vec ssa.LitNode)
    (atFunction : (vec [echoFn]).val[i.val]? = some f)
    (atLits : (vec [vec []]).val[i.val]? = some localLits) :
    lift_planned plan i = ok (.Ok (f, localLits)) := by
  have inside := (List.getElem?_eq_some_iff.mp atFunction).1
  change i.val < 1 at inside
  have value : i.val = 0 := by omega
  have index : i = 0#usize := UScalar.eq_of_val_eq value
  subst i
  change some echoFn = some f at atFunction
  change some (vec []) = some localLits at atLits
  obtain rfl := Option.some.inj atFunction
  obtain rfl := Option.some.inj atLits
  exact planned


theorem echoSequential {plan : LiftPlan}
    (prepared : lift_prepare input = ok (.Ok plan))
    (planned : lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])))
    (finished : lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names))) :
    lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prepared finished ?_ (echoPlannedRow planned)
  · intro i inside
    change i < 1 at inside
    obtain rfl : i = 0 := by omega
    simp [LiftAssembly.poolPrefix]

/-- **The lift hop from the echo entries** (R10 witness of `LiftResumable.ResumableCoverage`,
under the rows and the body site that `production_echo_resumableHop` discharges on the real lift):
the echo fixture's coupled coverage (`echoAlignment`, from the lifter's production rows) has no
suspension, so it is a resumable coverage. From the source entry `echoSourceStart` and the target
entry `echoSSAStart`, quiet prefixes reach an aligned pair from which the lifted echo function
refines its BEAM source as a `ResumableHop`. -/
theorem echoResumableHop (atoms : alloc.vec.Vec String) (raw : SourceProgram)
    (ids : LiftSourceNames.ModuleNames) (rows : EchoSourceRows raw)
    (site : LiftMixed.FrameSite (echoCore atoms) echoSourceBody.frame echoSSABody.frame) :
    ∃ s t ns nt sourceEvents targetEvents,
      Segment (sourceStep echoRuntime (echoFolded raw ids)) echoSourceStart ns sourceEvents s ∧
      eraseInternalEvents sourceEvents = [] ∧
      Segment (LiftSsaExt.step echoRuntime (echoTarget atoms)) echoSSAStart nt targetEvents t ∧
      eraseInternalEvents targetEvents = [] ∧
      Nonempty (BeamcProofs.Top.ResumableHop (LiftSsaExt.step echoRuntime (echoTarget atoms))
        (sourceStep echoRuntime (echoFolded raw ids)) t s) := by
  obtain ⟨s, t, ns, nt, sourceEvents, targetEvents, path, sourceQuiet, targetPath, targetQuiet,
    ⟨coverage⟩⟩ := echoAlignment atoms raw ids rows site
  rw [echoRenamedStart] at path
  obtain ⟨first, last⟩ := echoSourceSteps (echoFoldedRows rows ids)
  -- Every state reached from the start is the start or the body: neither suspends.
  have quiet : ∀ u, Reachable (sourceStep echoRuntime (echoFolded raw ids)) echoSourceStart u →
      ∀ events u', sourceStep echoRuntime (echoFolded raw ids) u ≠ .blocked events u' := by
    intro u reached events u' blocked
    obtain ⟨_, steps⟩ := reached
    cases steps with
    | refl => rw [first] at blocked; cases blocked
    | next step rest =>
      rw [first] at step
      obtain ⟨rfl, rfl⟩ := TracedStep.next.inj step
      obtain rfl := reachable_done last ⟨_, rest⟩
      rw [last] at blocked; cases blocked
  have segSteps : ∀ {a b : State Unit} {n : Nat} {tr : Trace},
      Segment (sourceStep echoRuntime (echoFolded raw ids)) a n tr b →
      Steps (sourceStep echoRuntime (echoFolded raw ids)) a tr b := by
    intro a b n tr seg
    induction seg with
    | nil => exact .refl _
    | cons first' _ ih => exact .next first' ih
  have toS := segSteps path
  refine ⟨s, t, ns, nt, sourceEvents, targetEvents, path, sourceQuiet, targetPath, targetQuiet,
    ⟨(LiftResumable.ResumableCoverage.ofNoSuspension coverage ?_).hop ⟨rfl, rfl⟩⟩⟩
  intro u reached
  obtain ⟨_, su⟩ := reached
  exact quiet u ⟨_, toS.append su⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
