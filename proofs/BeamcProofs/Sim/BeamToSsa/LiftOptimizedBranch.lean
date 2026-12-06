import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard LiftReverse LiftOptimized
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)

private def link : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false⟩
private def external : Exports := fun _ _ _ => .undefined
private def runtime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
private def call (hit : Bool) : ExportedCall := ⟨31, 32, [argument hit]⟩
private def sourceSelect : SourceSelect := ⟨.Exact, .reg 0, [(.lit (.int 0), 7)], 4⟩
private def labelPc (hit : Bool) : Nat := if hit then 7 else 4
private def writePc (hit : Bool) : Nat := if hit then 5 else 3
private def writeSlot (hit : Bool) : Nat := if hit then 5 else 4

private def sourceInstruction : Nat → SourceInstruction
  | 2 => .reference (.jump 3)
  | 3 => .select sourceSelect
  | 4 => .reference (.jump 5)
  | 5 => .reference (.exec .move [.lit (.int 9)] [0])
  | 7 => .reference (.jump 8)
  | 8 => .reference (.exec .move [.lit (.int 7)] [0])
  | _ => .reference (.ret (.reg 0))

private def SourceRows (source : SourceProgram) : Prop :=
  ∀ i, 2 ≤ i → i ≤ 9 → source.fetch ⟨31, i⟩ = some (sourceInstruction i)

private theorem rawProjection (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (modules : plan.prog.modules.val = [beamModule])
    (ctx : plan.ctx.mods.val = [mc]) (named : mc.mod_atom.val = 31) :
    ∃ raw ids, LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧ SourceRows raw := by
  have map : LiftIndirect.closureNames beamModule mc = [] := by with_unfolding_all rfl
  have row : LiftSourceNames.preparedModule link plan (fun _ => []) 0 =
      (LiftGuard.projectSource link beamModule []).map fun source => (31, source, []) := by
    unfold LiftSourceNames.preparedModule
    rw [modules, ctx]
    simp [named, map, show Frontend.atomId link beamModule 0 = some 31 from by with_unfolding_all rfl]
    cases projectSource link beamModule [] <;> rfl
  have rawModule : (LiftGuard.projectSource link beamModule []).isSome = true := by
    with_unfolding_all rfl
  have run : ∃ out, LiftSourceNames.projectModules link plan (fun _ => []) = some out := by
    unfold LiftSourceNames.projectModules
    rw [modules]
    obtain ⟨_, witness⟩ := Option.isSome_iff_exists.mp rawModule
    have okRow := row.trans (congrArg _ witness)
    simp [List.range_one, List.mapM, List.mapM.loop, okRow]
  obtain ⟨⟨raw, ids⟩, projected⟩ := run
  let source := (LiftGuard.projectSource link beamModule []).get rawModule
  have sourceProjected : LiftGuard.projectSource link beamModule [] = some source :=
    (Option.some_get _).symm
  obtain ⟨_, exports, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := beamModule) (mc := mc) (source := source)
    (by rw [modules]; rfl) (by rw [ctx]; rfl)
    (by rw [named]; with_unfolding_all rfl) sourceProjected
    (by simp [map]) (by simp [map])
  rw [named] at exports fetched
  refine ⟨raw, ids, projected, ?_, ?_⟩
  · rw [exports]
    with_unfolding_all rfl
  · intro i lower upper
    interval_cases i <;> exact (fetched _).trans (by with_unfolding_all rfl)

private def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

private theorem foldedRows {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) : SourceRows (folded raw names) := by
  intro i lower upper
  have canonical : (LiftSourceNames.canonicalModules names raw).fetch ⟨31, i⟩ =
      some (sourceInstruction i) := by
    rw [LiftSourceNames.canonical_fetch, rows i lower upper]
    interval_cases i <;> rfl
  have fetched := LiftIndirect.folded_fetch (selected := fun _ => false) canonical
  interval_cases i <;> exact fetched

private def sourceInitial (hit : Bool) (pc : Nat) : State Unit :=
  State.initial ⟨31, pc⟩ process [argument hit]

private def sourceMove (hit : Bool) : State Unit := sourceInitial hit (labelPc hit + 1)

private def beamState (hit : Bool) : Nat → State Unit
  | 0 => sourceInitial hit 2
  | 1 => sourceInitial hit 3
  | 2 => sourceInitial hit (labelPc hit)
  | 3 => sourceMove hit
  | _ => (sourceMove hit).advance.withRegs ((sourceMove hit).frame.regs.write 0 (.int (answer hit)))

private def ssaStart (hit : Bool) : State Unit := State.initial ⟨31, 0⟩ process [argument hit]
private def checked (hit : Bool) : State Unit := ((ssaStart hit).charge runtime 1).2.advance
private def entered (hit : Bool) : State Unit :=
  ((checked hit).withRegs ((checked hit).frame.regs.write 2 (argument hit))).atPc 2
private def chosen (hit : Bool) : State Unit := (entered hit).atPc (writePc hit)
private def written (hit : Bool) : State Unit :=
  (chosen hit).advance.withRegs ((chosen hit).frame.regs.write (writeSlot hit) (.int (answer hit)))

private def ssaState (hit : Bool) : Nat → State Unit
  | 0 => ssaStart hit
  | 1 => checked hit
  | 2 => entered hit
  | 3 => chosen hit
  | _ => written hit

private theorem sourceFetch {source : SourceProgram} (rows : SourceRows source) (hit : Bool) (i : Nat)
    (inside : i ≤ 4) :
    source.fetch (beamState hit i).frame.point = some (sourceInstruction (beamState hit i).frame.point.pc) := by
  cases hit <;> interval_cases i <;> exact rows _ (by decide) (by decide)

private theorem sourceSteps {source : SourceProgram} (rows : SourceRows source) (hit : Bool) :
    (∀ i < 4, sourceStep runtime source (beamState hit i) = .next [] (beamState hit (i + 1))) ∧
      sourceStep runtime source (beamState hit 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  constructor
  · intro i inside
    have fetched := sourceFetch rows hit i (by omega)
    interval_cases i
    · rw [source_fetch_reference runtime source _ fetched]
      rfl
    · rw [source_fetch_select runtime source _ fetched]
      cases hit <;> with_unfolding_all rfl
    · cases hit <;> rw [source_fetch_reference runtime source _ fetched] <;> rfl
    · cases hit <;> rw [source_fetch_reference runtime source _ fetched] <;> with_unfolding_all rfl
  · have fetched := sourceFetch rows hit 4 (by decide)
    cases hit <;> rw [source_fetch_reference runtime source _ fetched] <;> with_unfolding_all rfl

private theorem targetExists (atoms : alloc.vec.Vec String) :
    (LiftSsaExt.program (core atoms) external).isSome = true := by
  with_unfolding_all rfl

private def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  (LiftSsaExt.program (core atoms) external).get (targetExists atoms)

private theorem targetProjected (atoms : alloc.vec.Vec String) :
    LiftSsaExt.program (core atoms) external = some (target atoms) :=
  (Option.some_get _).symm

private def selectRows : List (FullVal × FullSsa.Edge) := [(.int 0, ⟨5, []⟩)]
private def defaultEdge : FullSsa.Edge := ⟨3, []⟩

private def targetRows : Array LiftSsaExt.Block :=
  let entry : FullSsa.Edge := ⟨2, [(2, .param 1)]⟩
  #[.reference (.control (.checkReductions 1)),
    .reference (.control (.condBr (.constant (.bool true)) entry entry)),
    .select .Exact (.param 3) selectRows defaultEdge,
    .reference (.prim ⟨.move, [.constant (.int 9)], [4], none⟩),
    .reference (.control (.retMany [.param 5])),
    .reference (.prim ⟨.move, [.constant (.int 7)], [5], none⟩),
    .reference (.control (.retMany [.param 6]))]

private theorem targetFetch (atoms : alloc.vec.Vec String) (m pc : Nat) :
    (target atoms).fetch ⟨m, pc⟩ = (if m = 31 then targetRows else #[])[pc]? := by
  change ((List.lookup m [(31, targetRows)]).getD #[])[pc]? = _
  by_cases same : m = 31
  · subst m
    rfl
  · have different : (m == 31) = false := beq_eq_false_iff_ne.mpr same
    simp [List.lookup, different, same]

private theorem targetSteps (atoms : alloc.vec.Vec String) (hit : Bool) :
    (∀ i < 4, LiftSsaExt.step runtime (target atoms) (ssaState hit i) = .next [] (ssaState hit (i + 1))) ∧
      LiftSsaExt.step runtime (target atoms) (ssaState hit 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  constructor
  · intro i inside
    cases hit <;> interval_cases i <;> with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl

private theorem representable (atoms : alloc.vec.Vec String) : LiftVertical.Representable (target atoms) := by
  rintro ⟨m, pc⟩ row fetched
  rw [targetFetch] at fetched
  by_cases same : m = 31
  · rw [ite_eq_left same] at fetched
    have within := (Array.getElem?_eq_some_iff.mp fetched).1
    change pc < 7 at within
    interval_cases pc <;> obtain rfl := Option.some.inj fetched.symm <;> rfl
  · rw [ite_eq_right same] at fetched
    cases fetched

private def tagStates (hit : Bool) : Site → State Unit × State Unit
  | .branch => (beamState hit 1, ssaState hit 2)
  | .defaultMove => (beamState false 3, ssaState false 3)
  | .defaultRet => (beamState false 4, ssaState false 4)
  | .hitMove => (beamState true 3, ssaState true 3)
  | .hitRet => (beamState true 4, ssaState true 4)

private def context : Frontend.Context :=
  (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)

private theorem placement (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) (tag : Site) :
    ∃ site : LiftMixed.FramePlacement (core plan.ctx.atoms.names)
      (tagStates hit tag).1.frame (tagStates hit tag).2.frame,
      site.state = tag.frameState plan mc ∧ site.block = tag.block ∧ site.bytecode = tag.index ∧
        site.context = context ∧ site.lifted.input.m = beamModule := by
  obtain ⟨lifted, inputEq, emittedEq, emission⟩ := emitted_sites plan mc literals
  refine ⟨{
    fn := function
    lifted := lifted
    context := context
    block := tag.block
    bytecode := tag.index
    state := tag.frameState plan mc
    base := 0
    offset := tag.offset
    current := tag.current
    dense := tag.dense
    original := tag.original
    prefixRow := tag.prefixRow
    row := tag.finalRow
    entry := function.blocks.val[0]
    visited := visited
    sameModule := by rw [inputEq]; with_unfolding_all rfl
    sourcePc := by cases tag <;> with_unfolding_all rfl
    emission := emission tag
    active := by cases tag <;> rfl
    prefixAt := by cases tag <;> rfl
    originalAt := by rw [emittedEq]; cases tag <;> rfl
    reachable := by
      rw [emittedEq, ← visitedRows]
      cases tag
      · change 1#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 3#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 3#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 2#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 2#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
    visitedWidth := by rw [emittedEq]; rfl
    visitedRows := by rw [emittedEq]; exact visitedRows
    rank := by cases tag <;> with_unfolding_all rfl
    sourceMod := by cases tag <;> with_unfolding_all rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := by cases tag <;> rfl
    entryAt := rfl
    instructionPrefix := by cases tag <;> first | exact List.nil_prefix | exact List.prefix_rfl
    widthLower := by cases tag <;> decide
    widthUpper := by cases tag <;> decide
    offsetEq := by cases tag <;> rfl
    targetPc := by cases tag <;> with_unfolding_all rfl
    registers := ?_
    registerWidth := by cases tag <;> exact ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := by cases tag <;> exact ⟨.nil, rfl, rfl⟩ }, rfl, rfl, rfl, rfl, ?_⟩
  swap
  · rw [inputEq]
  constructor
  · intro i range id binding
    have inside : i < 3 := by cases tag <;> exact range
    interval_cases i
    · cases tag
      all_goals
        first
        | obtain rfl := Option.some.inj (Option.some.inj binding.symm)
          cases hit <;> with_unfolding_all rfl
        | cases binding
    · cases tag <;> cases binding
    · cases tag <;> cases binding
  · intro i range
    have : i < 0 := by cases tag <;> exact range
    omega

private theorem pendingLabel (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) :
    LiftMixed.PendingBlockLabel (core plan.ctx.atoms.names) (beamState hit 2).frame (ssaState hit 3).frame := by
  cases hit
  · obtain ⟨site, st, b, ix, ctx, m⟩ := placement plan mc literals false .defaultMove
    refine ⟨site, 4#usize, ⟨1#u16, vec [.Unsigned 4#u64]⟩, ?_, ?_, ?_, ?_, rfl⟩
    · rw [st, b]; rfl
    · rw [ix]; rfl
    · rw [ctx]; with_unfolding_all rfl
    · rw [m]; rfl
  · obtain ⟨site, st, b, ix, ctx, m⟩ := placement plan mc literals true .hitMove
    refine ⟨site, 7#usize, ⟨1#u16, vec [.Unsigned 3#u64]⟩, ?_, ?_, ?_, ?_, rfl⟩
    · rw [st, b]; rfl
    · rw [ix]; rfl
    · rw [ctx]; with_unfolding_all rfl
    · rw [m]; rfl


private theorem reachable_index {step : State Unit → TracedStep (State Unit)} {states : Nat → State Unit}
    (continues : ∀ i < 4, step (states i) = .next [] (states (i + 1)))
    (stops : ∃ trace final, step (states 4) = .done trace final)
    {i : Nat} (bound : i ≤ 4) {s : State Unit} (reached : Reachable step (states i) s) :
    ∃ j, i ≤ j ∧ j ≤ 4 ∧ s = states j := by
  have follows {a b : State Unit} {trace : Trace} (path : Steps step a trace b) :
      ∀ n ≤ 4, a = states n → ∃ j, n ≤ j ∧ j ≤ 4 ∧ b = states j := by
    induction path with
    | refl => exact fun n hn same => ⟨n, Nat.le_refl _, hn, same⟩
    | next next _ ih =>
      intro n hn same
      rw [same] at next
      by_cases before : n < 4
      · rw [continues n before] at next
        obtain ⟨_, atNext⟩ := TracedStep.next.inj next
        obtain ⟨j, lower, upper, atEnd⟩ := ih (n + 1) (by omega) atNext.symm
        exact ⟨j, by omega, upper, atEnd⟩
      · obtain rfl : n = 4 := by omega
        obtain ⟨_, _, stop⟩ := stops
        rw [stop] at next
        cases next
  obtain ⟨_, path⟩ := reached
  exact follows path i bound rfl

private theorem renamedStart (names : LiftSourceNames.ModuleNames) (hit : Bool) :
    LiftRename.state (LiftRename.forward names) (beamState hit 0) = beamState hit 0 := by
  have regs : LiftRename.regs (LiftRename.forward names) (beamState hit 0).frame.regs =
      (beamState hit 0).frame.regs := by
    funext i
    cases i <;> cases hit <;> rfl
  change { beamState hit 0 with frame := { (beamState hit 0).frame with
    regs := LiftRename.regs (LiftRename.forward names) (beamState hit 0).frame.regs } } = _
  rw [regs]

private theorem sourceCovered {source : SourceProgram} (rows : SourceRows source)
    (names : LiftSourceNames.ModuleNames) (hit : Bool) :
    ∀ s, Reachable (sourceStep runtime source) (beamState hit 0) s →
      ∀ ins, source.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins := by
  obtain ⟨step, stop⟩ := sourceSteps rows hit
  intro s reached ins fetched
  obtain ⟨i, _, within, rfl⟩ := reachable_index step ⟨_, _, stop⟩ (by decide) reached
  rw [sourceFetch rows hit i within] at fetched
  obtain rfl := Option.some.inj fetched.symm
  cases hit <;> interval_cases i <;> constructor
  all_goals first
    | (solve | simp [beamState, sourceInitial, sourceMove, labelPc, sourceInstruction, sourceSelect,
        LiftRename.sourceOperands, LiftRename.referenceOperands])
    | trivial
    | exact ⟨.move, rfl, fun _ _ => LiftRename.PrimCompatible.move _ _ _ _ _⟩
    | intro v keys value read key member
      obtain rfl := Option.some.inj value.symm
      obtain rfl := Option.some.inj read.symm
      obtain rfl := List.mem_singleton.mp member
      rfl

private def pairedIndex : Nat → Nat
  | 1 => 2
  | 2 | 3 => 3
  | _ => 4

private theorem branchAgrees (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 4) :
    LiftMixed.StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names)
      (beamState hit i) (ssaState hit (pairedIndex i)) := by
  interval_cases i
  · obtain ⟨site, _⟩ := placement plan mc literals hit .branch
    exact ⟨.inl ⟨site⟩, .nil, rfl⟩
  · exact ⟨.inr (.inr (pendingLabel plan mc literals hit)), .nil, by cases hit <;> rfl⟩
  · cases hit
    · obtain ⟨site, _⟩ := placement plan mc literals false .defaultMove
      exact ⟨.inl ⟨site⟩, .nil, rfl⟩
    · obtain ⟨site, _⟩ := placement plan mc literals true .hitMove
      exact ⟨.inl ⟨site⟩, .nil, rfl⟩
  · cases hit
    · obtain ⟨site, _⟩ := placement plan mc literals false .defaultRet
      exact ⟨.inl ⟨site⟩, .nil, rfl⟩
    · obtain ⟨site, _⟩ := placement plan mc literals true .hitRet
      exact ⟨.inl ⟨site⟩, .nil, rfl⟩

private theorem branchAlignment (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (raw : SourceProgram)
    (names : LiftSourceNames.ModuleNames) (rows : SourceRows raw) (hit : Bool) :
    EntryAlignment (core plan.ctx.atoms.names) runtime (folded raw names) (target plan.ctx.atoms.names)
      (LiftRename.state (LiftRename.forward names) (beamState hit 0)) (ssaState hit 0) := by
  rw [renamedStart]
  have fetched := foldedRows rows names
  obtain ⟨beamNext, beamStop⟩ := sourceSteps fetched hit
  obtain ⟨ssaNext, ssaStop⟩ := targetSteps plan.ctx.atoms.names hit
  refine ⟨beamState hit 1, ssaState hit 2, 1, 2, [], [], .cons (beamNext 0 (by decide)) (.nil _), rfl,
    .cons (ssaNext 0 (by decide)) (.cons (ssaNext 1 (by decide)) (.nil _)), rfl, ⟨?_⟩⟩
  refine {
    related := fun s t => ∃ i, 1 ≤ i ∧ i ≤ 4 ∧ s = beamState hit i ∧ t = ssaState hit (pairedIndex i) ∧
      LiftMixed.StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names) s t
    initial := ⟨1, by decide, by decide, rfl, rfl, branchAgrees plan mc literals hit 1 (by decide) (by decide)⟩
    fallbackFree := ?_
    continuing := ?_
    stops := ?_ }
  · intro s _ _ _ _ _ _ _ _ _ reached _ atCall
    obtain ⟨i, lo, hi, rfl⟩ := reachable_index beamNext ⟨_, _, beamStop⟩ (by decide) reached
    rw [sourceFetch fetched hit i hi] at atCall
    cases hit <;> interval_cases i <;> cases atCall
  · rintro _ _ next events _ _ ⟨i, lo, hi, rfl, rfl, _⟩ takes
    have inside : i < 4 := by
      by_contra outside
      obtain rfl : i = 4 := by omega
      rw [beamStop] at takes
      cases takes
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj ((beamNext i inside).symm.trans takes)
    have related := branchAgrees plan mc literals hit (i + 1) (by omega) (by omega)
    have sourceStep := Steps.next (beamNext i inside) (.refl _)
    interval_cases i
    · have edge := ssaNext 2 (by decide)
      exact ⟨[], _, .ordinary sourceStep (Steps.next edge (.refl _)) rfl, .emitted (.single edge),
        2, by decide, by decide, rfl, rfl, related⟩
    · have advance : LiftMixed.SourceAdvance (folded raw names) (beamState hit 2) (beamState hit 3) :=
        ⟨⟨_, sourceFetch fetched hit 2 (by decide)⟩, by cases hit <;> rfl⟩
      exact ⟨[], _, .ordinary sourceStep (.refl _) rfl, .erased advance,
        3, by decide, by decide, rfl, rfl, related⟩
    · have edge := ssaNext 3 (by decide)
      exact ⟨[], _, .ordinary sourceStep (Steps.next edge (.refl _)) rfl, .emitted (.single edge),
        4, by decide, by decide, rfl, rfl, related⟩
  · rintro _ _ _ _ ⟨i, _, hi, rfl, rfl, agrees⟩ stopped
    have endIndex : i = 4 := by
      by_contra different
      exact stopped _ _ (beamNext i (by omega))
    subst i
    rw [beamStop]
    have retAt := sourceFetch fetched hit 4 (by decide)
    have returned := StopSite.return_exit agrees (LiftBranchTrace.Prefix.refl runtime _ _) (arg := .reg 0)
      (operand := .param (writeSlot hit + 1)) (v := .int (answer hit))
      (by cases hit <;> exact retAt) (by cases hit <;> rfl)
      (by cases hit <;> with_unfolding_all rfl) (by cases hit <;> rfl) rfl
    exact returned.2

private def layout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

private theorem plannedRow {plan : LiftPlan}
    (run : lift_planned plan 0#usize = ok (.Ok (function, vec []))) :
    ∀ (i : Usize) f localLits,
      (vec [function]).val[i.val]? = some f → (vec [vec []]).val[i.val]? = some localLits →
      lift_planned plan i = ok (.Ok (f, localLits)) := by
  intro i f localLits row pool
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp row
  change i.val < 1 at inside
  have value : i.val = 0 := by omega
  have zero : i = 0#usize := UScalar.eq_of_val_eq value
  subst i
  obtain rfl := Option.some.inj row.symm
  obtain rfl := Option.some.inj pool.symm
  exact run

private theorem sequential {plan : LiftPlan}
    (prepared : lift_prepare beamProgram = ok (.Ok plan))
    (planned : lift_planned plan 0#usize = ok (.Ok (function, vec [])))
    (finished : lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names))) :
    lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prepared finished ?_ (plannedRow planned)
  intro i inside
  change i < 1 at inside
  obtain rfl : i = 0 := by omega
  simp [LiftAssembly.poolPrefix]

private theorem standardSteps (atoms : alloc.vec.Vec String) (hit : Bool) :
    (∀ i < 4, FullSsa.step runtime (LiftVertical.project (target atoms)) (ssaState hit i) =
      .next [] (ssaState hit (i + 1))) ∧
      FullSsa.step runtime (LiftVertical.project (target atoms)) (ssaState hit 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  obtain ⟨next, done⟩ := targetSteps atoms hit
  exact ⟨fun _ inside => (LiftVertical.step_project (representable atoms) runtime _).symm.trans (next _ inside),
    (LiftVertical.step_project (representable atoms) runtime _).symm.trans done⟩

private def Selection (atoms : alloc.vec.Vec String) :=
  EndToEnd.TraceSelection (x86LTS LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.abi runtime
    (x86RedsBackend LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.costs
    (SsaToMach.FullTrace.step runtime (LiftVertical.project (target atoms)) layout)

private theorem checkedPipeline (atoms : alloc.vec.Vec String)
    {facts after : opt.facts.Facts} {out : ssa.SsaProgram} {lowered : LiftSsaExt.Program}
    (seed : opt.facts.Facts.all_any (core atoms) = ok facts)
    (run : opt.fold.canon_cmps (core atoms) 0#usize facts = ok (0#u32, out, after))
    (projected : LiftSsaExt.program out external = some lowered) :
    ProductionPipeline (fun _ => True) (LiftVertical.project (target atoms)) (LiftVertical.project lowered) := by
  obtain ⟨expected, _, before, compared⟩ := canon atoms
  have factEq := Result.ok_injective (seed.symm.trans before)
  subst expected
  have coreEq := congrArg (fun triple : U32 × ssa.SsaProgram × opt.facts.Facts => triple.2.1)
    (Result.ok_injective (run.symm.trans compared))
  dsimp only at coreEq
  subst out
  have lowerEq := Option.some.inj (projected.symm.trans (targetProjected atoms))
  subst lowered
  exact .single (.ofIdentity _ rfl)

/-- A single decoded x86 function follows both exits of the real BEAM
SELECT_VAL. Both production lifters, the extracted optimizer execution,
and the actual comparison, write and return paths enter the main theorem. -/
theorem production_branch_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames),
      lift_prepare beamProgram = ok (.Ok plan) ∧
      lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
      lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      LiftSsaExt.program (core plan.ctx.atoms.names) external = some (target plan.ctx.atoms.names) ∧
      LiftVertical.Representable (target plan.ctx.atoms.names) ∧
      (∃ facts next, opt.facts.Facts.all_any (core plan.ctx.atoms.names) = ok facts ∧
        opt.fold.canon_cmps (core plan.ctx.atoms.names) 0#usize facts =
          ok (0#u32, core plan.ctx.atoms.names, next)) ∧
      ∀ hit, ∃ selected : Selection plan.ctx.atoms.names,
        let native := LiftOptimizedBranchNative.state hit 0
        selected.represents (ssaState hit 0) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn (.int (answer hit))] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState hit 0)).1 =
          [.evReturn (.int (answer hit))]) ∧
        LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState hit 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (beamState hit 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward ids) original = visible := by
  obtain ⟨plan, mc, prepared, planned, finished, modules, contexts, named, names, literals⟩ := compiles
  obtain ⟨raw, ids, projected, exported, rows⟩ := rawProjection plan mc modules contexts named
  let atoms := plan.ctx.atoms.names
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have seq := sequential prepared planned finished
  obtain ⟨facts, nextFacts, allAny, optimized⟩ := canon atoms
  have pipeline := checkedPipeline atoms allAny optimized (targetProjected atoms)
  have linked : (LiftVertical.project (target atoms)).RuntimeLinked runtime := by
    right
    change atoms.val[25]? = some "erlang" ∧ atoms.val[33]? = some "load_nif"
    rw [show atoms.val = echoAtoms from names]
    exact ⟨rfl, rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward ids) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨plan, raw, ids, prepared, seq, planned, finished, projected, exported, targetProjected atoms,
    representable atoms, ⟨facts, nextFacts, allAny, optimized⟩, ?_⟩
  intro hit
  obtain ⟨steps, done⟩ := standardSteps atoms hit
  let selected := LiftOptimizedBranchNative.selection runtime _ layout hit (ssaState hit) steps done
  obtain ⟨initial, returns⟩ := LiftOptimizedBranchNative.selection_returns runtime _ layout hit (ssaState hit) steps done
  have called : (call hit).entry (LiftVertical.project (target atoms)) = some ⟨31, 0⟩ := by
    with_unfolding_all rfl
  have validCall : (call hit).ValidFor (LiftVertical.project (target atoms)) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    cases hit <;> exact .int _
  have aligned := branchAlignment plan mc literals raw ids rows hit
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call hit) (foldSites := fun _ => false) (process := process)
    prepared fits seq finished (plannedRow planned) (targetProjected atoms) projected pipeline
    trivial linked validCall called called selected initial (representable atoms) aligned compatible
    (sourceCovered rows ids hit)
  refine ⟨selected, initial, returns, ⟨5, ?_⟩, finite, infinite⟩
  obtain ⟨next, stop⟩ := sourceSteps rows hit
  simp only [TracedStep.run, next 0 (by decide), next 1 (by decide), next 2 (by decide), next 3 (by decide), stop,
    List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
