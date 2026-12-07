import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLabel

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
        site.context = context ∧ site.lifted.input.m = beamModule ∧
        site.fn = function ∧ site.visited = visited ∧ site.base = 0 ∧ site.entry = function.blocks.val[0] ∧
        site.lifted.emitted.blocks = blocks ∧
        site.lifted.input = ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
        ∀ other : Site, site.lifted.emitsIn other.block other.index (other.frameState plan mc) := by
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
    handlers := by cases tag <;> exact ⟨.nil, rfl, rfl⟩ }, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      emittedEq, inputEq, emission⟩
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

open scoped LiftOptimizedEcho.Fixture.Evaluation in
/-- The select's production edge lands on its destination label. The
destination block start, live registers and handler stack come from the
generic `FramePlacement.edge_label`; the fixture supplies the concrete rows. -/
private theorem pendingLabel (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) :
    LiftMixed.PendingBlockLabel (core plan.ctx.atoms.names) (beamState hit 2).frame (ssaState hit 3).frame := by
  obtain ⟨site, st, _, _, ctx, m, fn, vis, base, entry, emittedEq, inputEq, emission⟩ :=
    placement plan mc literals hit .branch
  have fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val := by
    rw [emittedEq]; with_unfolding_all decide
  have edge (dest : Usize) (inside : dest = 2#usize ∨ dest = 3#usize) :
      BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none 3#usize =
      ok (Aeneas.Std.core.result.Result.Ok (vec [])) := by
    rw [st, inputEq]
    rcases System.Platform.numBits_eq with bits | bits <;> rcases inside with rfl | rfl
    all_goals finish_lift_reduction
  cases hit
  · refine LiftMixed.FramePlacement.edge_label site (dest := 2#usize) (label := 4#usize) (id := 3#u32)
      (before := Site.defaultMove.prefixRow) (original := Site.defaultMove.original)
      (instruction := ⟨1#u16, vec [.Unsigned 4#u64]⟩) (writes := []) fits (edge 2#usize (.inl rfl)) (emission .defaultMove) (by rfl) rfl (by rfl) (by rfl) rfl
      (by rw [emittedEq]; rfl) ?_ (by rw [st]; rfl) ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩ (by decide) rfl
      (by rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [m]; rfl) rfl
      rfl rfl ?_ rfl rfl
    · rw [emittedEq, ← visitedRows]
      change 3#u32 ≠ ssa.verify.NONE
      with_unfolding_all decide
    · intro dense final rank row
      rw [vis] at rank
      obtain rfl : dense = 2#u32 := UScalar.eq_of_val_eq (by rw [rank]; with_unfolding_all rfl)
      rw [fn] at row
      obtain rfl := Option.some.inj (row.symm.trans rfl)
      rw [fn, base]
      with_unfolding_all rfl
  · refine LiftMixed.FramePlacement.edge_label site (dest := 3#usize) (label := 7#usize) (id := 4#u32)
      (before := Site.hitMove.prefixRow) (original := Site.hitMove.original)
      (instruction := ⟨1#u16, vec [.Unsigned 3#u64]⟩) (writes := []) fits (edge 3#usize (.inr rfl)) (emission .hitMove) (by rfl) rfl (by rfl) (by rfl) rfl
      (by rw [emittedEq]; rfl) ?_ (by rw [st]; rfl) ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩ (by decide) rfl
      (by rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [m]; rfl) rfl
      rfl rfl ?_ rfl rfl
    · rw [emittedEq, ← visitedRows]
      change 2#u32 ≠ ssa.verify.NONE
      with_unfolding_all decide
    · intro dense final rank row
      rw [vis] at rank
      obtain rfl : dense = 3#u32 := UScalar.eq_of_val_eq (by rw [rank]; with_unfolding_all rfl)
      rw [fn] at row
      obtain rfl := Option.some.inj (row.symm.trans rfl)
      rw [fn, base]
      with_unfolding_all rfl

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
  obtain ⟨i, _, within, rfl⟩ := reachable_index (fun i h => ⟨[], step i h⟩) ⟨_, _, stop⟩ (by decide) reached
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

private theorem branchEntryAgrees (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) :
    LiftMixed.StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names)
      (beamState hit 1) (ssaState hit 2) := by
  obtain ⟨site, _⟩ := placement plan mc literals hit .branch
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
  refine CoupledCoverage.ofContinuingSites
    (fun s t => ∃ i, 1 ≤ i ∧ i ≤ 4 ∧ s = beamState hit i ∧ t = ssaState hit (pairedIndex i) ∧
      LiftMixed.StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names) s t)
    ⟨1, by decide, by decide, rfl, rfl, branchEntryAgrees plan mc literals hit⟩
    ?_ (by rintro _ _ ⟨_, _, _, _, _, agrees⟩; exact agrees) ?_ ?_
  · intro s _ _ _ _ _ _ _ _ _ reached _ atCall
    obtain ⟨i, lo, hi, rfl⟩ := reachable_index (fun i h => ⟨[], beamNext i h⟩) ⟨_, _, beamStop⟩ (by decide) reached
    rw [sourceFetch fetched hit i hi] at atCall
    cases hit <;> interval_cases i <;> cases atCall
  · rintro _ _ next events _ _ ⟨i, lo, hi, rfl, rfl, _⟩ takes
    have inside : i < 4 := by
      by_contra outside
      obtain rfl : i = 4 := by omega
      rw [beamStop] at takes
      cases takes
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj ((beamNext i inside).symm.trans takes)
    interval_cases i
    · obtain ⟨current, _⟩ := placement plan mc literals hit .branch
      refine ⟨1, [], ssaState hit 3, .placed current ?_, .cons (ssaNext 2 (by decide)) (.nil _),
        fun agrees => ⟨2, by decide, by decide, rfl, rfl, agrees⟩⟩
      refine .selectToLabel (instruction := sourceSelect) (value := argument hit)
        (cases := [(.int 0, 7)]) (selector := .param 3) (targetCases := selectRows)
        (fallback := defaultEdge) (writes := []) (fetched 3 (by decide) (by decide)) ?_ rfl ?_ ?_
        (.cons rfl .nil) ?_ ?_
      · cases hit <;> rfl
      · with_unfolding_all rfl
      · cases hit <;> rfl
      · cases hit <;> with_unfolding_all rfl
      · cases hit <;> with_unfolding_all
          first | exact pendingLabel plan mc literals false | exact pendingLabel plan mc literals true
    · refine ⟨0, [], ssaState hit 3, .blockLabel (pendingLabel plan mc literals hit) ?_, .nil _,
        fun agrees => ⟨3, by decide, by decide, rfl, rfl, agrees⟩⟩
      cases hit
      · exact fetched 4 (by decide) (by decide)
      · exact fetched 7 (by decide) (by decide)
    · refine ⟨1, [], ssaState hit 4, ?_, .cons (ssaNext 3 (by decide)) (.nil _),
        fun agrees => ⟨4, by decide, by decide, rfl, rfl, agrees⟩⟩
      cases hit
      · obtain ⟨current, _⟩ := placement plan mc literals false .defaultMove
        obtain ⟨next, _⟩ := placement plan mc literals false .defaultRet
        exact .placed current (.literalMove (targetDst := 4) (fetched 5 (by decide) (by decide))
          (by with_unfolding_all rfl) ⟨next⟩)
      · obtain ⟨current, _⟩ := placement plan mc literals true .hitMove
        obtain ⟨next, _⟩ := placement plan mc literals true .hitRet
        exact .placed current (.literalMove (targetDst := 5) (fetched 8 (by decide) (by decide))
          (by with_unfolding_all rfl) ⟨next⟩)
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

private def compactedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [compacted] }

private theorem compactedProjectionExists (atoms : alloc.vec.Vec String) :
    (LiftSsaExt.program (compactedCore atoms) external).isSome = true := by
  with_unfolding_all rfl

private def compactedLift (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  (LiftSsaExt.program (compactedCore atoms) external).get (compactedProjectionExists atoms)

private def optimized (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  LiftVertical.project (compactedLift atoms)

private theorem compactedProjected (atoms : alloc.vec.Vec String) :
    LiftSsaExt.program (compactedCore atoms) external = some (compactedLift atoms) :=
  (Option.some_get _).symm

private def compactedRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)),
    .select .Exact (.param 1) [(.int 0, ⟨4, []⟩)] ⟨2, []⟩,
    .reference (.prim ⟨.move, [.constant (.int 9)], [4], none⟩),
    .reference (.control (.retMany [.param 5])),
    .reference (.prim ⟨.move, [.constant (.int 7)], [5], none⟩),
    .reference (.control (.retMany [.param 6]))]

private theorem compactedRepresentable (atoms : alloc.vec.Vec String) :
    LiftVertical.Representable (compactedLift atoms) := by
  rintro ⟨m, pc⟩ row fetched
  change ((List.lookup m [(31, compactedRows)]).getD #[])[pc]? = some row at fetched
  by_cases modulo : m = 31
  · subst m
    change compactedRows[pc]? = some row at fetched
    have inRange := (Array.getElem?_eq_some_iff.mp fetched).1
    change pc < 6 at inRange
    interval_cases pc <;> obtain rfl := Option.some.inj fetched.symm <;> rfl
  · have unequal : (m == 31) = false := beq_eq_false_iff_ne.mpr modulo
    simp [List.lookup, unequal] at fetched

private theorem optimizedDiffers (atoms : alloc.vec.Vec String) :
    optimized atoms ≠ LiftVertical.project (target atoms) := by
  intro same
  have rows := congrArg (fun p : FullSsa.Program => (p.blocks 31)[1]?) same
  have before : ((LiftVertical.project (target atoms)).blocks 31)[1]? =
      some (.control (.condBr (.constant (.bool true)) ⟨2, [(2, .param 1)]⟩ ⟨2, [(2, .param 1)]⟩)) := by
    with_unfolding_all rfl
  have after : ((optimized atoms).blocks 31)[1]? =
      some (.prim ⟨.requireComparison .neExact [], [.param 1, .constant (.int 0)], [], some 4⟩) := by
    with_unfolding_all rfl
  change ((optimized atoms).blocks 31)[1]? = ((LiftVertical.project (target atoms)).blocks 31)[1]? at rows
  rw [after, before] at rows
  cases rows

-- The extended projection shares reference export lookup even when a
-- SWITCH row requires the extended block representation.
local elab "branchLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private theorem branchExports (atoms : alloc.vec.Vec String) (m n arity : Nat) :
    let entry : Export := if m = 31 ∧ n = 32 ∧ arity = 1 then .function 0 else .undefined
    (LiftVertical.project (target atoms)).exports m n arity = entry ∧
      (optimized atoms).exports m n arity = entry := by
  dsimp only
  by_cases key : m = 31 ∧ n = 32 ∧ arity = 1
  · obtain ⟨rfl, rfl, rfl⟩ := key
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · have missing : ¬ ((31#u32).val = m ∧ (32#u32).val = n ∧ (1#u32).val = arity) :=
      fun ⟨hm, hn, ha⟩ => key ⟨hm.symm, hn.symm, ha.symm⟩
    have absent : (CoreToFullSsa.programLink (core atoms)).exportId m n arity = none := by
      rw [CoreToFullSsa.programLink_exportId]
      rw [show (core atoms).exports.val = [(31#u32, 32#u32, 1#u32, 0#u32)] from rfl]
      simp only [List.findSome?_cons, ite_eq_right missing, List.findSome?_nil]
    have absentAfter : (CoreToFullSsa.programLink (compactedCore atoms)).exportId m n arity = none := by
      rw [CoreToFullSsa.programLink_exportId] at absent ⊢
      exact absent
    simp only [key, ↓reduceIte]
    constructor
    · with_unfolding_all
        change (match (CoreToFullSsa.programLink (core atoms)).exportId m n arity with
          | some id => (((branchLowering% findEntry) ((branchLowering% moduleLayout) (core atoms) m) id).map
              Export.function).getD .undefined
          | none => external m n arity) = Export.undefined
      rw [absent]
      rfl
    · with_unfolding_all
        change (match (CoreToFullSsa.programLink (compactedCore atoms)).exportId m n arity with
          | some id => (((branchLowering% findEntry) ((branchLowering% moduleLayout) (compactedCore atoms) m) id).map
              Export.function).getD .undefined
          | none => external m n arity) = Export.undefined
      rw [absentAfter]
      rfl

private theorem branchEntryEq (atoms : alloc.vec.Vec String) (called : ExportedCall) :
    called.entry (optimized atoms) = called.entry (LiftVertical.project (target atoms)) := by
  obtain ⟨before, after⟩ := branchExports atoms called.modAtom called.funAtom called.args.length
  simp only [ExportedCall.entry, before, after]

private theorem branchEntryShape (atoms : alloc.vec.Vec String) {called : ExportedCall} {point : Point}
    (entry : called.entry (LiftVertical.project (target atoms)) = some point) :
    ∃ value, point = ⟨31, 0⟩ ∧ called.args = [value] := by
  unfold ExportedCall.entry at entry
  rw [(branchExports atoms called.modAtom called.funAtom called.args.length).1] at entry
  split at entry
  · by_cases key : called.modAtom = 31 ∧ called.funAtom = 32 ∧ called.args.length = 1
    · rw [ite_eq_left key] at entry
      obtain ⟨value, args⟩ := List.length_eq_one_iff.mp key.2.2
      cases entry
      exact ⟨value, by rw [key.1], args⟩
    · rw [ite_eq_right key] at entry
      cases entry
  · cases entry

private def branchStart {World} (process : Process World) (value : FullVal) : State World :=
  State.initial ⟨31, 0⟩ process [value]

private def branchCharged {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  (branchStart process value).charge runtime 1

private def branchChecked {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  let reds := (Spec.charge runtime.sliceReds process.reds 1).2
  (branchStart { process with reds } value).advance

private theorem branch_check {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :
    (branchCharged runtime process value).2.advance = branchChecked runtime process value := by
  unfold branchCharged branchChecked State.charge branchStart State.initial
  cases Spec.charge runtime.sliceReds process.reds 1
  rfl

private def branchEntered {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :
    State World :=
  let checked := branchChecked runtime process value
  (checked.withRegs (checked.frame.regs.write 2 value)).atPc 2

private def branchChosen {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (merged : Bool) (hit : Bool) : State World :=
  let before := if merged then branchChecked runtime process value else branchEntered runtime process value
  before.atPc (writePc hit - if merged then 1 else 0)

private def branchWritten {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (merged : Bool) (hit : Bool) : State World :=
  let before := branchChosen runtime process value merged hit
  before.advance.withRegs (before.frame.regs.write (writeSlot hit) (.int (answer hit)))

private def beforeState {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (hit : Bool) : Nat → State World
  | 0 => branchStart process value
  | 1 => branchChecked runtime process value
  | 2 => branchEntered runtime process value
  | 3 => branchChosen runtime process value false hit
  | _ => branchWritten runtime process value false hit

private def afterState {World} (runtime : Runtime World) (process : Process World) (value : FullVal)
    (hit : Bool) : Nat → State World
  | 0 => branchStart process value
  | 1 => branchChecked runtime process value
  | 2 => branchChosen runtime process value true hit
  | _ => branchWritten runtime process value true hit

private def compareRow (operand : FullSsa.Operand) (jumpTo : Nat) : FullSsa.PrimBlock :=
  ⟨.requireComparison .neExact [], [operand, .constant (.int 0)], [], some jumpTo⟩

private theorem comparison
    (runtime : Runtime World) (process : Process World) {value : FullVal} {hit : Bool}
    (sameTest : value.exactEq (.int 0) = hit) :
    ∀ m dest operand,
      (compareRow operand dest).op.eval runtime m process [value, .int 0] =
        if hit then .failed badarg process [] else .values [] process [] := by
  intro m dest operand
  cases hit
  · simp [compareRow, Spec.Prim.eval, Spec.Comparison.test, sameTest]
  · simp [compareRow, Spec.Prim.eval, Spec.Comparison.test, sameTest]
    rfl

private theorem beforeSteps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (hit : Bool) (sameTest : value.exactEq (.int 0) = hit) :
    let state := beforeState runtime process value hit
    let code := LiftVertical.project (target atoms)
    (∀ i < 4, FullSsa.step runtime code (state i) =
      .next (if i = 0 then (branchCharged runtime process value).1 else []) (state (i + 1))) ∧
      FullSsa.step runtime code (state 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  dsimp only
  constructor
  · intro i inside
    interval_cases i
    · change FullSsa.step runtime _ (branchStart process value) =
        .next (branchCharged runtime process value).1 (branchChecked runtime process value)
      rw [← branch_check]
      with_unfolding_all rfl
    · with_unfolding_all rfl
    · change FullSsa.execPrim runtime (branchEntered runtime process value) (compareRow (.param 3) 5) = _
      unfold FullSsa.execPrim
      have reads :
          (compareRow (.param 3) 5).args.mapM
            (FullSsa.Operand.read (branchEntered runtime process value).frame.regs) =
              some [value, .int 0] := by with_unfolding_all rfl
      rw [reads]
      dsimp only
      rw [comparison runtime _ sameTest]
      cases hit <;> with_unfolding_all rfl
    · cases hit <;> with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl

private theorem afterSteps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (hit : Bool) (sameTest : value.exactEq (.int 0) = hit) :
    let state := afterState runtime process value hit
    (∀ i < 3, FullSsa.step runtime (optimized atoms) (state i) =
      .next (if i = 0 then (branchCharged runtime process value).1 else []) (state (i + 1))) ∧
      FullSsa.step runtime (optimized atoms) (state 3) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  dsimp only
  constructor
  · intro i inside
    interval_cases i
    · change FullSsa.step runtime _ (branchStart process value) =
        .next (branchCharged runtime process value).1 (branchChecked runtime process value)
      rw [← branch_check]
      with_unfolding_all rfl
    · change FullSsa.execPrim runtime (branchChecked runtime process value) (compareRow (.param 1) 4) = _
      unfold FullSsa.execPrim
      have reads :
          (compareRow (.param 1) 4).args.mapM
            (FullSsa.Operand.read (branchChecked runtime process value).frame.regs) =
              some [value, .int 0] := by with_unfolding_all rfl
      rw [reads]
      dsimp only
      rw [comparison runtime _ sameTest]
      cases hit <;> with_unfolding_all rfl
    · cases hit <;> with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl

private def liveSlot : Nat → Option (Nat × Nat)
  | 0 | 1 => some (0, 0)
  | 2 => some (2, 0)
  | 4 => some (4, 4)
  | 6 => some (5, 5)
  | _ => none

private def branchRelocation : ProgramSimulation.Relocation where
  points p q := p.modAtom = q.modAtom ∧ q.pc = p.pc - (if p.pc ≤ 1 then 0 else 1)
  slots p _ slot := (liveSlot p.pc).bind fun (src, dst) => if slot = src then some dst else none
  injective := by
    intro p _ a b dst left right
    cases h : liveSlot p.pc with
    | none => simp [h] at left
    | some pair =>
      obtain ⟨x, y⟩ := pair
      simp only [h, Option.bind_some] at left right
      split at left <;> split at right <;> simp_all

private theorem oneBranchJoin (plan : MergeBlocks.Output function merged 1#u32) :
    ∃ edit : MergeBlocks.Join function.blocks plan.rows 0#usize plan.initial plan.table,
      edit.b = 1#usize ∧ edit.predecessor = function.blocks.val[0] ∧
      edit.successor = function.blocks.val[1] ∧ plan.preds.val[edit.b.val]? = some 1#u32 := by
  obtain ⟨a, edit, incoming⟩ := single_merge_history plan.history rfl
  have inside := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  change a.val < 4 at inside
  have first : a.val = 0 := by
    have indices : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases indices with h | h | h | h
    · exact h
    all_goals
      have row := edit.beforePred
      have edge := edit.jump
      rw [h] at row
      rw [← Option.some.inj row] at edge
      cases edge
  obtain rfl : a = 0#usize := UScalar.eq_of_val_eq first
  have predecessor : edit.predecessor = function.blocks.val[0] := (Option.some.inj edit.beforePred).symm
  have jump := edit.jump
  rw [predecessor] at jump
  have dest := congrArg UScalar.val (ssa.SsaTerm.Jump.inj jump).1
  rw [edit.indexVal] at dest
  have successor : edit.b = 1#usize := UScalar.eq_of_val_eq dest.symm
  have row := edit.beforeSucc
  rw [successor] at row
  exact ⟨edit, successor, predecessor, (Option.some.inj row).symm, incoming⟩

private def removedEntry (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output function merged 1#u32)
    (edit : MergeBlocks.Join function.blocks plan.rows 0#usize plan.initial plan.table)
    (pred : edit.predecessor = function.blocks.val[0]) (succ : edit.successor = function.blocks.val[1])
    (b : edit.b = 1#usize) (incoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    MergeBlocks.RemovedEdge plan (LiftVertical.project (target atoms)) (branchChecked runtime process value) := by
  have params : edit.successor.params = vec [1#u32] :=
    (congrArg ssa.SsaBlock.params succ).trans (by with_unfolding_all rfl)
  have args : edit.args = vec [0#u32] := by
    have jumped := edit.jump
    rw [pred] at jumped
    have exactJump : ssa.SsaTerm.Jump 1#u32 (vec [0#u32]) = .Jump (UScalar.cast .U32 edit.b) edit.args := jumped
    exact (ssa.SsaTerm.Jump.inj exactJump).2.symm
  exact
    { before := function.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
      oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
      prefixPlan := .refl _, suffixPlan := .refl _
      nonEntry := by rw [b]; decide
      oneIncoming := incoming, increment := by with_unfolding_all rfl
      f := function, rows := rfl, base := 0, entry := [0#u32], localEntry := fun _ => none
      point := by rw [pred]; with_unfolding_all rfl
      arity := by
        rw [params, args]
        rfl
      code := by rw [pred]; with_unfolding_all rfl
      values := [(2, value)]
      read := by
        rw [params, args]
        with_unfolding_all rfl }

private theorem branchSelectSite (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (hit : Bool) (sameTest : value.exactEq (.int 0) = hit) :
    ProgramSimulation.Site runtime (LiftVertical.project (target atoms)) (optimized atoms) branchRelocation
      (branchEntered runtime process value) (branchChecked runtime process value) := by
  let s := branchEntered runtime process value
  let t := branchChecked runtime process value
  have reads : (compareRow (.param 1) 4).args.mapM (FullSsa.Operand.read t.frame.regs) =
      some [value, .int 0] := by with_unfolding_all rfl
  have operands : List.Forall₂ (ProgramSimulation.OperandAgreement (branchRelocation.slots s.frame.point t.frame.point))
      (compareRow (.param 3) 5).args (compareRow (.param 1) 4).args :=
    .cons (.register rfl) (.cons (.constant _) .nil)
  cases hit
  · exact .primitive (before := compareRow (.param 3) 5) (after := compareRow (.param 1) 4)
      (results := []) (first := []) (last := [])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) operands reads
      (comparison runtime _ sameTest _ _ _) (comparison runtime _ sameTest _ _ _) rfl rfl
      ⟨rfl, rfl⟩ (fun _ _ equation => by cases equation) .nil rfl
  · exact .guard (before := compareRow (.param 3) 5) (after := compareRow (.param 1) 4)
      (first := []) (last := [])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) operands reads
      (comparison runtime _ sameTest _ _ _) (comparison runtime _ sameTest _ _ _) rfl rfl rfl rfl
      ⟨rfl, rfl⟩ (fun _ _ equation => by cases equation)

private def mergeIndex : Nat → Nat
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2
  | _ => 3

private theorem branchMergeLinks (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement branchRelocation (branchStart process value) (branchStart process value) ∧
    ∀ (plan : MergeBlocks.Output function merged 1#u32) s t,
      ProgramSimulation.PairedReachable (FullSsa.step runtime (LiftVertical.project (target atoms)))
        (FullSsa.step runtime (optimized atoms)) (branchStart process value) (branchStart process value) s t →
      ProgramSimulation.StateAgreement branchRelocation s t →
      MergeBlocks.Site runtime (LiftVertical.project (target atoms)) (optimized atoms) branchRelocation plan s t := by
  let start := branchStart process value
  have sameStart : ProgramSimulation.Registers (branchRelocation.slots start.frame.point start.frame.point)
      start.frame.regs start.frame.regs := by
    intro l r linked
    change (if l = 0 then some 0 else none) = some r at linked
    split at linked <;> simp_all
  refine ⟨⟨⟨⟨rfl, rfl⟩, sameStart, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩, ?_⟩
  intro plan s t paired related
  let hit := value.exactEq (.int 0)
  obtain ⟨before, beforeEnd⟩ := beforeSteps atoms runtime process value hit rfl
  obtain ⟨after, afterEnd⟩ := afterSteps atoms runtime process value hit rfl
  obtain ⟨i, _, iBound, rfl⟩ := reachable_index (fun i h => ⟨_, before i h⟩) ⟨_, _, beforeEnd⟩
    (Nat.zero_le _) paired.reachable.1
  obtain ⟨j, _, jBound, rfl⟩ := reachable_index (fun j h => ⟨_, after j h⟩) ⟨_, _, afterEnd⟩
    (Nat.zero_le _) paired.reachable.2
  have index : j = mergeIndex i := by
    have atPoint := related.frame.location.2
    have classify {b : Bool} :
        (afterState runtime process value b j).frame.point.pc =
          (beforeState runtime process value b i).frame.point.pc -
            (if (beforeState runtime process value b i).frame.point.pc ≤ 1 then 0 else 1) →
          j = mergeIndex i := by
      cases b <;> interval_cases i <;> interval_cases j <;>
        first | exact fun _ => rfl | intro bad; cases bad
    exact classify atPoint
  subst j
  interval_cases i
  · exact .unchanged (.reductions (by with_unfolding_all rfl) (by with_unfolding_all rfl)
      ⟨rfl, rfl⟩ sameStart)
  · obtain ⟨edit, b, pred, succ, inc⟩ := oneBranchJoin plan
    let removed := removedEntry atoms runtime process value plan edit pred succ b inc
    have entered : (removed.transfer runtime).2 = branchEntered runtime process value := by
      have destination : removed.edit.b.val = 1 := congrArg UScalar.val b
      simp only [MergeBlocks.RemovedEdge.transfer, destination]
      with_unfolding_all rfl
    let checked := branchChecked runtime process value
    have relatedAfter : ProgramSimulation.StateAgreement branchRelocation
        (branchEntered runtime process value) checked := by
      refine ⟨⟨⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
      intro l r linked
      change (if l = 2 then some 0 else none) = some r at linked
      split at linked
      · rename_i same
        obtain rfl := Option.some.inj linked.symm
        subst l
        with_unfolding_all rfl
      · cases linked
    have selected := branchSelectSite atoms runtime process value hit rfl
    exact .merged removed
      (Eq.mpr (congrArg (fun s => MergeBlocks.Site runtime (LiftVertical.project (target atoms))
        (optimized atoms) branchRelocation plan s checked) entered) (.unchanged selected))
      (Eq.mpr (congrArg (fun s => ProgramSimulation.StateAgreement branchRelocation s checked) entered)
        relatedAfter)
  · exact .unchanged (branchSelectSite atoms runtime process value hit rfl)
  · apply MergeBlocks.Site.unchanged
    cases direction : hit
    all_goals
      rw [direction] at related
      exact ProgramSimulation.Site.constant_move related (by with_unfolding_all rfl)
        (by with_unfolding_all rfl) ⟨rfl, rfl⟩ (by
          intro l r h
          change (if l = _ then some _ else none) = some r at h
          split at h
          · rename_i same
            obtain rfl := Option.some.inj h.symm
            subst l
            with_unfolding_all rfl
          · cases h) rfl
  · cases hit
    all_goals
      exact .unchanged (.returns (by with_unfolding_all rfl) (by with_unfolding_all rfl)
        (.cons (.register rfl) .nil))

private theorem optimizedReachable (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    {s : State World} (reached : ProgramReachable runtime (optimized atoms) s) :
    ∃ process value i, i ≤ 3 ∧ s = afterState runtime process value (value.exactEq (.int 0)) i := by
  induction reached with
  | entry called process point _ entry =>
    rw [branchEntryEq] at entry
    obtain ⟨value, rfl, args⟩ := branchEntryShape atoms entry
    rw [args]
    exact ⟨process, value, 0, by decide, rfl⟩
  | next _ take ih =>
    obtain ⟨process, value, i, bound, rfl⟩ := ih
    obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
    by_cases inside : i < 3
    · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic take (next i inside)
      exact ⟨process, value, i + 1, by omega, rfl⟩
    · obtain rfl : i = 3 := by omega
      rw [done] at take
      cases take
  | blocked _ stop ih =>
    obtain ⟨process, value, i, bound, rfl⟩ := ih
    obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
    by_cases inside : i < 3
    · rw [next i inside] at stop
      cases stop
    · obtain rfl : i = 3 := by omega
      rw [done] at stop
      cases stop

private theorem optimizedPreemption (atoms : alloc.vec.Vec String) (runtime : Runtime World) :
    Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimized atoms))) := by
  refine ⟨.ofBoundedRank (fun s => 6 - s.frame.point.pc) 6 (fun _ => Nat.sub_le ..) ?_⟩
  intro s events t took quiet
  obtain ⟨reachable, localStep⟩ := reachableLocalStep_next.mp took
  have take := (scopedStep_next.mp localStep).1
  obtain ⟨process, value, i, bound, rfl⟩ := optimizedReachable atoms runtime reachable
  obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
  by_cases inside : i < 3
  · obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic take (next i inside)
    interval_cases i
    · change FullTrace.schedulerObs (branchCharged runtime process value).1 = none at quiet
      have event : (branchCharged runtime process value).1 =
          (Spec.charge runtime.sliceReds process.reds 1).1 := by
        unfold branchCharged State.charge branchStart State.initial
        cases Spec.charge runtime.sliceReds process.reds 1
        rfl
      rw [event] at quiet
      by_cases yields : process.reds < 1
      · simp [Spec.charge, yields, yieldTrace, FullTrace.schedulerObs, FullTrace.yielded] at quiet
      · have rest : (Spec.charge runtime.sliceReds process.reds 1).2 = process.reds - 1 := by
          simp [Spec.charge, yields]
        change (Spec.charge runtime.sliceReds process.reds 1).2 ≤ process.reds ∧ _
        rw [rest]
        exact ⟨Nat.sub_le .., fun _ => (by decide : 5 < 6)⟩
    · cases value.exactEq (.int 0)
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 4 < 5)⟩
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 2 < 5)⟩
    · cases value.exactEq (.int 0)
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 3 < 4)⟩
      · exact ⟨Nat.le_refl _, fun _ => (by decide : 1 < 2)⟩
  · obtain rfl : i = 3 := by omega
    rw [done] at take
    cases take

private theorem optimizedTerminates (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) {states : Nat → State World} {events : Nat → Trace}
    (run : InfiniteRun (FullSsa.step runtime (optimized atoms)) (branchStart process value) states events) :
    False := by
  obtain ⟨next, done⟩ := afterSteps atoms runtime process value _ rfl
  have atIndex (i : Nat) (bound : i ≤ 3) :
      states i = afterState runtime process value (value.exactEq (.int 0)) i := by
    induction i with
    | zero => exact run.1
    | succ i ih =>
      have atStep := run.2 i
      rw [ih (by omega)] at atStep
      exact (TracedStep.next_deterministic atStep (next i (by omega))).2
  have impossible := run.2 3
  rw [atIndex 3 (by decide), done] at impossible
  cases impossible

private theorem branchMergeStage (atoms : alloc.vec.Vec String) :
    ProductionOptStage (fun _ => True) (LiftVertical.project (target atoms)) (optimized atoms) := by
  refine .ofMergeBlocks mergeProduction ⟨fun call => congrArg Option.isSome (branchEntryEq atoms call), ?_, ?_⟩
    ?_ ⟨?_, fun runtime _ _ _ => optimizedPreemption atoms runtime⟩
  · funext module index
    cases index with
    | zero =>
      by_cases here : module = 31
      · subst module; with_unfolding_all rfl
      · with_unfolding_all rfl
    | succ index => with_unfolding_all rfl
  · with_unfolding_all rfl
  · intro World runtime _ _ called process t s _ ht hs
    have point := Option.some.inj (ht.symm.trans ((branchEntryEq atoms called).trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := branchEntryShape atoms hs
    rw [args]
    obtain ⟨initial, covers⟩ := branchMergeLinks atoms runtime process value
    exact ⟨branchRelocation, initial, covers⟩
  · intro World runtime _ _ called process t s _ ht hs
    have point := Option.some.inj (ht.symm.trans ((branchEntryEq atoms called).trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := branchEntryShape atoms hs
    rw [args]
    intro states events run
    exact (optimizedTerminates atoms runtime process value run).elim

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


/-- The extracted merge substitutes the actual entry argument into the
comparison. Its compacted result changes the standard SSA program that runs
both returns of the same decoded x86 function. -/
theorem production_parameterized_branch_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames),
      lift_prepare beamProgram = ok (.Ok plan) ∧
      lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
      lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
      function.blocks.val[0].term = .Jump 1#u32 (vec [0#u32]) ∧
      LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      LiftSsaExt.program (core plan.ctx.atoms.names) external = some (target plan.ctx.atoms.names) ∧
      (∃ facts next, opt.facts.Facts.all_any (core plan.ctx.atoms.names) = ok facts ∧
        opt.fold.canon_cmps (core plan.ctx.atoms.names) 0#usize facts =
          ok (0#u32, core plan.ctx.atoms.names, next)) ∧
      opt.rewrite.merge_blocks function = ok (1#u32, merged) ∧
      opt.rewrite.remove_unreachable merged = ok compacted ∧
      LiftSsaExt.program (compactedCore plan.ctx.atoms.names) external = some (compactedLift plan.ctx.atoms.names) ∧
      LiftVertical.Representable (compactedLift plan.ctx.atoms.names) ∧
      optimized plan.ctx.atoms.names ≠ LiftVertical.project (target plan.ctx.atoms.names) ∧
      ProductionPipeline (fun _ => True) (LiftVertical.project (target plan.ctx.atoms.names))
        (optimized plan.ctx.atoms.names) ∧
      ∀ hit, ∃ selected : EndToEnd.TraceSelection
          (x86LTS LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.abi runtime
          (x86RedsBackend LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.costs
          (SsaToMach.FullTrace.step runtime (optimized plan.ctx.atoms.names) layout),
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
  obtain ⟨raw, ids, projected, _, rows⟩ := rawProjection plan mc modules contexts named
  let atoms := plan.ctx.atoms.names
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have seq := sequential prepared planned finished
  obtain ⟨facts, nextFacts, allAny, compared⟩ := canon atoms
  have pipeline := (checkedPipeline atoms allAny compared (targetProjected atoms)).append
    (.single (branchMergeStage atoms))
  have linked : (LiftVertical.project (target atoms)).RuntimeLinked runtime := by
    right
    change atoms.val[25]? = some "erlang" ∧ atoms.val[33]? = some "load_nif"
    rw [show atoms.val = echoAtoms from names]
    exact ⟨rfl, rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward ids) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨plan, raw, ids, prepared, seq, planned, finished, rfl, projected, targetProjected atoms,
    ⟨facts, nextFacts, allAny, compared⟩, mergeProduction, compactProduction,
    compactedProjected atoms, compactedRepresentable atoms,
    optimizedDiffers atoms, pipeline, ?_⟩
  intro hit
  have compare : (argument hit).exactEq (.int 0) = hit := by
    cases hit <;> with_unfolding_all rfl
  let states := afterState runtime process (argument hit) hit
  obtain ⟨steps, done⟩ := afterSteps atoms runtime process (argument hit) hit compare
  have quiet i (inside : i < 3) :
      FullSsa.step runtime (optimized atoms) (states i) = .next [] (states (i + 1)) := by
    rw [steps i inside]
    congr 1
    split <;> rfl
  let selected := LiftOptimizedBranchNative.mergedSelection runtime _ layout hit states quiet done
  obtain ⟨initial, returns⟩ :=
    LiftOptimizedBranchNative.merged_selection_returns runtime _ layout hit states quiet done
  have called : (call hit).entry (LiftVertical.project (target atoms)) = some ⟨31, 0⟩ := by
    with_unfolding_all rfl
  have optimizedCall := (branchEntryEq atoms (call hit)).trans called
  have validCall : (call hit).ValidFor (LiftVertical.project (target atoms)) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    cases hit <;> exact .int _
  have aligned := branchAlignment plan mc literals raw ids rows hit
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call hit) (foldSites := fun _ => false) (process := process)
    prepared fits seq finished (plannedRow planned) (targetProjected atoms) projected pipeline
    trivial linked validCall called optimizedCall selected initial (representable atoms) aligned compatible
    (sourceCovered rows ids hit)
  refine ⟨selected, initial, returns, ⟨5, ?_⟩, finite, infinite⟩
  obtain ⟨next, stop⟩ := sourceSteps rows hit
  simp only [TracedStep.run, next 0 (by decide), next 1 (by decide), next 2 (by decide), next 3 (by decide), stop,
    List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
