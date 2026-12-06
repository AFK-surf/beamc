import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open LiftReverse LiftOptimized
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

private def debitBytes : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def conditionalBytes : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def jumpBytes : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def returnBytes : List U8 := [195#u8]
private def echoBytes := debitBytes ++ conditionalBytes ++ jumpBytes ++ returnBytes

private def echoCPU : X86St :=
  ⟨0, fun i => if i = 0 then (encodeSmall 27).toBitVec else if i = 14 then 10 else 0, ⟨none, none, false, none, none⟩,
    fun addr => if addr = 0 then 16 else 0⟩

private def echoStart : EventState X86St Unit := ⟨echoCPU, ()⟩
private def echoMiddle : EventState X86St Unit := ⟨(echoCPU.alu .Sub 14 1).adv 10, ()⟩
private def echoReady : EventState X86St Unit := ⟨echoMiddle.cpu.adv 5, ()⟩
private def echoFinal : EventState X86St Unit := ⟨echoReady.cpu.ret, ()⟩

private def echoCosts (pc : Nat) : Option Nat := if pc = 0 then some 1 else none

private def echoAbi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun cpu value => cpu.pc = 16 ∧ cpu.r 0 = (encodeSmall 27).toBitVec ∧ value = .int 27
  otherEvent := fun _ _ _ _ _ => False

private abbrev EchoEdge (runtime : Runtime Unit) :=
  EventEdge (x86LTS echoBytes) echoAbi runtime (x86RedsBackend echoBytes) echoCosts

private theorem echoDebit (runtime : Runtime Unit) : EchoEdge runtime echoStart [] echoMiddle := by
  change EchoEdge runtime echoStart (yieldTrace false) echoMiddle
  apply EventEdge.reduction (cost := 1) rfl
  change X86Reduction echoBytes echoCPU 1 false echoMiddle.cpu
  refine ⟨debitBytes, conditionalBytes, 0x83, [1], 0, 0, 0, 0, by decide, rfl,
    ⟨[], conditionalBytes ++ jumpBytes ++ returnBytes, rfl, rfl⟩, ?_,
    ⟨debitBytes, jumpBytes ++ returnBytes, rfl, rfl⟩, ?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · exact .jccNot (n := 6) (cc := 14#8) (by decide) (by with_unfolding_all rfl)

private theorem echoBranch (runtime : Runtime Unit) : EchoEdge runtime echoMiddle [] echoReady := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, jumpBytes, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨debitBytes ++ conditionalBytes, returnBytes, rfl, rfl⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · exact .jmp (t := 15) (by rfl)

private theorem echoReturn (runtime : Runtime Unit) : EchoEdge runtime echoReady [] echoFinal := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, returnBytes, ⟨0, false, [0xC3], 0, none, []⟩,
    ⟨debitBytes ++ conditionalBytes ++ jumpBytes, [], rfl, rfl⟩, ?_, .ret⟩
  with_unfolding_all rfl

private theorem echoTerminal : EventFinal echoAbi echoFinal [.evReturn (.int 27)] (.returned (.int 27)) :=
  .returned ⟨by with_unfolding_all rfl, rfl, rfl⟩

private def echoLayout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

private theorem nativePc {a b : EventState X86St Unit} (h : a = b) : a.cpu.pc = b.cpu.pc :=
  congrArg (fun s => s.cpu.pc) h

private def echoSelection {runtime : Runtime Unit} {prog : FullSsa.Program}
    {entry middle ready : State Unit}
    (debit : FullSsa.step runtime prog entry = .next [] middle)
    (branch : FullSsa.step runtime prog middle = .next [] ready)
    (returns : FullSsa.step runtime prog ready = .done [.evReturn (.int 27)] (.returned (.int 27))) :
    EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi runtime (x86RedsBackend echoBytes)
      echoCosts (SsaToMach.FullTrace.step runtime prog echoLayout) where
  represents := fun s n =>
    (s = entry ∧ n = echoStart) ∨ (s = middle ∧ n = echoMiddle) ∨ (s = ready ∧ n = echoReady)
  group := fun before events after => events = [] ∧
    ((before = echoStart ∧ after = echoMiddle) ∨ (before = echoMiddle ∧ after = echoReady))
  stops := fun native events final => native = echoReady ∧ events = [.evReturn (.int 27)] ∧
    final = .returned (.int 27)
  groupPath := by
    rintro _ _ _ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .step (echoDebit runtime) (.refl _)
    · exact .step (echoBranch runtime) (.refl _)
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨echoFinal, [], _, .step (echoReturn runtime) (.refl _), echoTerminal, rfl⟩
  step := by
    rintro s _ _ _ linked ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases linked with ⟨rfl, _⟩ | ⟨_, bad⟩ | ⟨_, bad⟩
      · exact ⟨middle, [], by rw [SsaToMach.FullTrace.step_correct]; exact debit,
          .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · nomatch nativePc bad
      · nomatch nativePc bad
    · rcases linked with ⟨_, bad⟩ | ⟨rfl, _⟩ | ⟨_, bad⟩
      · nomatch nativePc bad
      · exact ⟨ready, [], by rw [SsaToMach.FullTrace.step_correct]; exact branch,
          .inr (.inr ⟨rfl, rfl⟩), rfl⟩
      · nomatch nativePc bad
  finish := by
    rintro s _ _ _ linked ⟨rfl, rfl, rfl⟩
    rcases linked with ⟨_, bad⟩ | ⟨_, bad⟩ | ⟨rfl, _⟩
    · nomatch nativePc bad
    · nomatch nativePc bad
    · exact ⟨_, by rw [SsaToMach.FullTrace.step_correct]; exact returns, rfl⟩

private def external : Exports := fun _ _ _ => .undefined

private theorem projectEcho_exists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (echoCore atoms) external).isSome = true := by
  with_unfolding_all rfl

private def echoProgram (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (echoCore atoms) external).get (projectEcho_exists atoms)

private theorem projectEcho (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (echoCore atoms) external = some (echoProgram atoms) :=
  (Option.some_get _).symm

private def echoRuntime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

private def echoProcess : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
private def echoSSAStart : State Unit := State.initial ⟨31, 0⟩ echoProcess [.int 27]

private def echoSSAChecked : State Unit := (echoSSAStart.charge echoRuntime 1).2.advance

private def echoSSABody : State Unit :=
  (echoSSAChecked.withRegs (echoSSAChecked.frame.regs.write 2 (.int 27))).atPc 2

private theorem echoSteps (atoms : alloc.vec.Vec String) :
    FullSsa.step echoRuntime (echoProgram atoms) echoSSAStart = .next [] echoSSAChecked ∧
      FullSsa.step echoRuntime (echoProgram atoms) echoSSAChecked = .next [] echoSSABody ∧
      FullSsa.step echoRuntime (echoProgram atoms) echoSSABody =
        .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

private def echoSourceStart : State Unit := State.initial ⟨31, 2⟩ echoProcess [.int 27]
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

private theorem reachable_done {World : Type} {step : State World → TracedStep (State World)}
    {start s : State World} {events : Trace} {final : Final}
    (done : step start = .done events final) (reachable : Reachable step start s) : s = start := by
  obtain ⟨_, path⟩ := reachable
  cases path with
  | refl => rfl
  | next first _ => rw [done] at first; cases first

private theorem echoSourceCovered {raw : SourceProgram} (rows : EchoSourceRows raw)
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

private def echoFolded (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames) : SourceProgram :=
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

private def echoTarget (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  .reference (echoProgram atoms)

private theorem echoAlignment (atoms : alloc.vec.Vec String) (raw : SourceProgram)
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
  refine ⟨?_, ?_, ?_⟩
  · intro s _ m f args mode _ _ _ _ reached _ fetched
    obtain rfl := reachable_done last reached
    change (echoFolded raw ids).fetch ⟨31, 3⟩ = _ at fetched
    rw [foldedRows.2] at fetched
    cases fetched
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

private def echoLink : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false⟩

private theorem echoRawProjection (plan : LiftPlan) (mc : ssa.program.ModCtx)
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
  · rw [exports]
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

private theorem echoBodySite (plan : LiftPlan) (mc : ssa.program.ModCtx)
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
    handlers := ⟨.nil, rfl, rfl⟩ }⟩

private def echoCall : ExportedCall := ⟨31, 32, [.int 27]⟩

private theorem echoPlannedRow {plan : LiftPlan}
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


private theorem echoSequential {plan : LiftPlan}
    (prepared : lift_prepare input = ok (.Ok plan))
    (planned : lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])))
    (finished : lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names))) :
    lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prepared finished ?_ (echoPlannedRow planned)
  · intro i inside
    change i < 1 at inside
    obtain rfl : i = 0 := by omega
    simp [LiftAssembly.poolPrefix]
private def echoMergedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [echoMergedFn] }

private theorem mergedProjectionExists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (echoMergedCore atoms) external).isSome = true := by
  with_unfolding_all rfl

private def echoMerged (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (echoMergedCore atoms) external).get (mergedProjectionExists atoms)

private theorem projectMerged (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (echoMergedCore atoms) external = some (echoMerged atoms) :=
  (Option.some_get _).symm

private theorem noProjectedExport {core : ssa.SsaProgram} {program : FullSsa.Program}
    (projected : CoreToFullSsa.program core external = some program) {m n a : Nat}
    (absent : (CoreToFullSsa.programLink core).exportId m n a = none) :
    program.exports m n a = .undefined := by
  unfold CoreToFullSsa.program at projected
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp projected
  obtain rfl := Option.some.inj result.symm
  simp only [absent, external]

private theorem echoExports (atoms : alloc.vec.Vec String) (m n a : Nat) :
    (echoProgram atoms).exports m n a =
      (if m = 31 ∧ n = 32 ∧ a = 1 then .function 0 else .undefined) ∧
    (echoMerged atoms).exports m n a =
      (if m = 31 ∧ n = 32 ∧ a = 1 then .function 0 else .undefined) := by
  by_cases matching : m = 31 ∧ n = 32 ∧ a = 1
  · obtain ⟨rfl, rfl, rfl⟩ := matching
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · have missing : ¬ ((31#u32).val = m ∧ (32#u32).val = n ∧ (1#u32).val = a) :=
      fun ⟨hm, hn, ha⟩ => matching ⟨hm.symm, hn.symm, ha.symm⟩
    have absent : (CoreToFullSsa.programLink (echoCore atoms)).exportId m n a = none := by
      rw [CoreToFullSsa.programLink_exportId]
      rw [show (echoCore atoms).exports.val = [(31#u32, 32#u32, 1#u32, 0#u32)] from rfl]
      simp only [List.findSome?_cons, ite_eq_right missing, List.findSome?_nil]
    have absentMerged : (CoreToFullSsa.programLink (echoMergedCore atoms)).exportId m n a = none := by
      rw [CoreToFullSsa.programLink_exportId] at absent ⊢
      exact absent
    simp only [matching, ↓reduceIte]
    exact ⟨noProjectedExport (projectEcho atoms) absent, noProjectedExport (projectMerged atoms) absentMerged⟩

private theorem mergedEntry (atoms : alloc.vec.Vec String) (call : ExportedCall) :
    call.entry (echoMerged atoms) = call.entry (echoProgram atoms) := by
  obtain ⟨source, target⟩ := echoExports atoms call.modAtom call.funAtom call.args.length
  simp only [ExportedCall.entry, source, target]

private theorem echoEntryShape (atoms : alloc.vec.Vec String) {call : ExportedCall} {p : Point}
    (entry : call.entry (echoProgram atoms) = some p) :
    ∃ v, p = ⟨31, 0⟩ ∧ call.args = [v] := by
  unfold ExportedCall.entry at entry
  rw [(echoExports atoms call.modAtom call.funAtom call.args.length).1] at entry
  split at entry
  · by_cases key : call.modAtom = 31 ∧ call.funAtom = 32 ∧ call.args.length = 1
    · rw [ite_eq_left key] at entry
      obtain ⟨v, args⟩ := List.length_eq_one_iff.mp key.2.2
      cases entry
      exact ⟨v, by rw [key.1], args⟩
    · rw [ite_eq_right key] at entry
      cases entry
  · cases entry

private theorem echoMergedSteps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    let start := State.initial ⟨31, 0⟩ process [v]
    let charged := start.charge runtime 1
    let checked := charged.2.advance
    let body := (checked.withRegs (checked.frame.regs.write 2 v)).atPc 2
    FullSsa.step runtime (echoMerged atoms) start = .next charged.1 checked ∧
    FullSsa.step runtime (echoMerged atoms) checked = .done [.evReturn v] (.returned v) ∧
    FullSsa.step runtime (echoProgram atoms) start = .next charged.1 checked ∧
    FullSsa.step runtime (echoProgram atoms) checked = .next [] body ∧
    FullSsa.step runtime (echoProgram atoms) body = .done [.evReturn v] (.returned v) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl⟩

private theorem echoMergeInfinite (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    let start := State.initial ⟨31, 0⟩ process [v]
    InfiniteTraceRefinesAt (FullSsa.step runtime (echoMerged atoms))
      (FullSsa.step runtime (echoProgram atoms)) start start := by
  dsimp only
  intro states events run
  obtain ⟨debit, returned, _⟩ := echoMergedSteps atoms runtime process v
  have first := (run.1 ▸ run.2 0)
  have checked := (TracedStep.next_deterministic first debit).2
  have second := run.2 1
  rw [checked, returned] at second
  cases second

private theorem merge_count_step {count next : U32} (increment : count + 1#u32 = ok next) :
    next.val = count.val + 1 := by
  have shape := UScalar.add_equiv count 1#u32
  rw [increment] at shape
  exact shape.2.1

private theorem merge_count_increases {preds : alloc.vec.Vec U32}
    {first last : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds first last) : first.2.1.val ≤ last.2.1.val := by
  induction history with
  | refl => rfl
  | join past edit nonEntry incoming increment ih =>
    have next := merge_count_step increment
    dsimp at ih ⊢
    omega

private theorem merge_unchanged {preds : alloc.vec.Vec U32}
    {first last : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds first last)
    (sameCount : first.2.1.val = last.2.1.val) : last = first := by
  cases history with
  | refl => rfl
  | join past edit nonEntry incoming increment =>
    have prior := merge_count_increases past
    have next := merge_count_step increment
    dsimp at sameCount prior
    omega

private theorem echoJoinHistory {preds : alloc.vec.Vec U32} {initial : alloc.vec.Vec ssa.ValId}
    {finish : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds (echoFn.blocks, 0#u32, initial) finish)
    (one : finish.2.1.val = 1) :
    ∃ edit : MergeBlocks.Join echoFn.blocks finish.1 0#usize initial finish.2.2,
      edit.b = 1#usize ∧ edit.predecessor = echoFn.blocks.val[0] ∧
      edit.successor = echoFn.blocks.val[1] ∧ preds.val[edit.b.val]? = some 1#u32 := by
  cases history with
  | refl => cases one
  | @join before after prior final old new a priorHistory edit nonEntry oneIncoming increment =>
    have add := merge_count_step increment
    change final.val = 1 at one
    have priorZero : prior.val = 0 := by omega
    have same := merge_unchanged priorHistory priorZero.symm
    obtain rfl := (Prod.mk.inj same).1
    obtain rfl := (Prod.mk.inj (Prod.mk.inj same).2).2
    have aRange := (List.getElem?_eq_some_iff.mp edit.beforePred).1
    change a.val < 2 at aRange
    have aZero : a.val = 0 := by
      by_contra different
      have one : a.val = 1 := by omega
      have pred := edit.beforePred
      rw [one] at pred
      change some echoFn.blocks.val[1] = some edit.predecessor at pred
      have term := edit.jump
      rw [← Option.some.inj pred] at term
      cases term
    obtain rfl : a = 0#usize := UScalar.eq_of_val_eq aZero
    have pred : edit.predecessor = echoFn.blocks.val[0] := (Option.some.inj edit.beforePred).symm
    have jump := edit.jump
    rw [pred] at jump
    have dest := congrArg UScalar.val (ssa.SsaTerm.Jump.inj jump).1
    rw [edit.indexVal] at dest
    have bOne : edit.b = 1#usize := UScalar.eq_of_val_eq dest.symm
    refine ⟨edit, bOne, pred, ?_, oneIncoming⟩
    have succ := edit.beforeSucc
    rw [bOne] at succ
    exact (Option.some.inj succ).symm

private def echoMergeLayout : ProgramSimulation.Relocation where
  points left right := left.modAtom = right.modAtom ∧
    ((left.pc = 0 ∧ right.pc = 0) ∨ (left.pc = 1 ∧ right.pc = 1) ∨
      (left.pc = 2 ∧ right.pc = 1))
  slots left _ slot := if slot = (if left.pc = 2 then 2 else 0) then some 0 else none
  injective := by
    intro left right a b dst ma mb
    split at ma <;> split at mb <;> simp_all

private theorem reachable_begin_or_after {World : Type} {step : State World → TracedStep (State World)}
    {start next s : State World} {events : Trace}
    (first : step start = .next events next) (reached : Reachable step start s) :
    s = start ∨ Reachable step next s := by
  obtain ⟨_, path⟩ := reached
  cases path with
  | refl => exact .inl rfl
  | next taken suffix =>
    obtain ⟨_, rfl⟩ := TracedStep.next_deterministic taken first
    exact .inr ⟨_, suffix⟩

private theorem echoMergeLinks (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    let start := State.initial ⟨31, 0⟩ process [v]
    ProgramSimulation.StateAgreement echoMergeLayout start start ∧
    ∀ (plan : MergeBlocks.Output echoFn echoMergedFn 1#u32) s t,
      ProgramSimulation.PairedReachable (FullSsa.step runtime (echoProgram atoms))
        (FullSsa.step runtime (echoMerged atoms)) start start s t →
      ProgramSimulation.StateAgreement echoMergeLayout s t →
      MergeBlocks.Site runtime (echoProgram atoms) (echoMerged atoms) echoMergeLayout plan s t := by
  let start := State.initial ⟨31, 0⟩ process [v]
  let checked := (start.charge runtime 1).2.advance
  let body := (checked.withRegs (checked.frame.regs.write 2 v)).atPc 2
  obtain ⟨debitTarget, returnTarget, debitSource, jumpSource, returnSource⟩ :=
    echoMergedSteps atoms runtime process v
  change FullSsa.step runtime (echoProgram atoms) start = .next _ checked at debitSource
  change FullSsa.step runtime (echoMerged atoms) start = .next _ checked at debitTarget
  change FullSsa.step runtime (echoProgram atoms) checked = .next [] body at jumpSource
  change FullSsa.step runtime (echoProgram atoms) body = _ at returnSource
  change FullSsa.step runtime (echoMerged atoms) checked = _ at returnTarget
  have initialRegs : ProgramSimulation.Registers (echoMergeLayout.slots start.frame.point start.frame.point)
      start.frame.regs start.frame.regs := by
    intro left right linked
    change (if left = 0 then some 0 else none) = some right at linked
    split at linked <;> simp_all
  refine ⟨⟨⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, initialRegs, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩, ?_⟩
  intro plan s t reachable related
  have returns : MergeBlocks.Site runtime (echoProgram atoms) (echoMerged atoms)
      echoMergeLayout plan body checked :=
    .unchanged (.returns (before := [.param 3]) (after := [.param 1])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil))
  rcases reachable_begin_or_after debitSource reachable.reachable.1 with rfl | sourceTail
  · rcases reachable_begin_or_after debitTarget reachable.reachable.2 with rfl | targetTail
    · exact .unchanged (.reductions (by with_unfolding_all rfl) (by with_unfolding_all rfl)
        ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩ initialRegs)
    · obtain rfl := reachable_done returnTarget targetTail
      exact False.elim (by have location := related.frame.location; simp [echoMergeLayout, start, checked,
        State.initial, State.charge, State.advance, State.atPc] at location)
  · rcases reachable_begin_or_after debitTarget reachable.reachable.2 with rfl | targetTail
    · rcases reachable_begin_or_after jumpSource sourceTail with rfl | postJump
      · exact False.elim (by have location := related.frame.location; simp [echoMergeLayout, start, checked,
          State.initial, State.charge, State.advance, State.atPc] at location)
      · obtain rfl := reachable_done returnSource postJump
        exact False.elim (by have location := related.frame.location; simp [echoMergeLayout, start, body, checked,
          State.initial, State.charge, State.advance, State.atPc, State.withRegs] at location)
    · obtain rfl := reachable_done returnTarget targetTail
      rcases reachable_begin_or_after jumpSource sourceTail with rfl | postJump
      · obtain ⟨edit, successor, predecessor, successorRow, oneIncoming⟩ := echoJoinHistory plan.history rfl
        let removed : MergeBlocks.RemovedEdge plan (echoProgram atoms) checked :=
          { before := echoFn.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
            oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
            prefixPlan := .refl _, suffixPlan := .refl _
            nonEntry := by rw [successor]; decide
            oneIncoming := oneIncoming, increment := by with_unfolding_all rfl
            f := echoFn, rows := rfl, base := 0, entry := [0#u32], localEntry := fun _ => none
            point := by rw [predecessor]; with_unfolding_all rfl
            arity := by
              rw [successorRow]
              have args := (ssa.SsaTerm.Jump.inj (predecessor ▸ edit.jump)).2
              rw [← args]
              rfl
            code := by rw [predecessor]; with_unfolding_all rfl
            values := [(2, v)]
            read := by
              rw [successorRow]
              have args := (ssa.SsaTerm.Jump.inj (predecessor ▸ edit.jump)).2
              rw [← args]
              with_unfolding_all rfl }
        have bodyAt : (removed.transfer runtime).2 = body := by
          unfold MergeBlocks.RemovedEdge.transfer
          simp [removed, successor]
          rfl
        apply MergeBlocks.Site.merged removed
        · rw [bodyAt]
          exact returns
        · rw [bodyAt]
          refine ⟨⟨⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩, ?_, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
          intro left right linked
          change (if left = 2 then some 0 else none) = some right at linked
          split at linked
          · rename_i atLeft
            obtain rfl := Option.some.inj linked.symm
            subst left
            with_unfolding_all rfl
          · cases linked
      · obtain rfl := reachable_done returnSource postJump
        exact returns

private theorem echoMergeStage (atoms : alloc.vec.Vec String) :
    ProductionOptStage (fun _ => True) (echoProgram atoms) (echoMerged atoms) := by
  refine .ofMergeBlocks echo_merge ⟨fun call => congrArg Option.isSome (mergedEntry atoms call), ?_, ?_⟩ ?_
    (.ofCoreLowering (projectMerged atoms) ?_)
  · rw [(CoreToFullSsa.program_tables (projectEcho atoms)).2,
          (CoreToFullSsa.program_tables (projectMerged atoms)).2]
    funext m index
    cases index with
    | zero =>
      by_cases isModule : m = 31
      · subst m; with_unfolding_all rfl
      · with_unfolding_all
          change (Option.map LocalFunEntry.signature (if 0 ≠ 0 ∨ 31 ≠ m then none else none)) =
            (Option.map LocalFunEntry.signature (if 0 ≠ 0 ∨ 31 ≠ m then none else none))
        rfl
    | succ index => with_unfolding_all rfl
  · with_unfolding_all rfl
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((mergedEntry atoms call).trans hs))
    subst t
    obtain ⟨v, rfl, args⟩ := echoEntryShape atoms hs
    rw [args]
    obtain ⟨initial, covered⟩ := echoMergeLinks atoms runtime process v
    exact ⟨echoMergeLayout, initial, covered⟩
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((mergedEntry atoms call).trans hs))
    subst t
    obtain ⟨v, rfl, args⟩ := echoEntryShape atoms hs
    rw [args]
    exact echoMergeInfinite atoms runtime process v

private theorem echoMergedDiffers (atoms : alloc.vec.Vec String) :
    echoMerged atoms ≠ echoProgram atoms := by
  intro same
  have rows := congrArg (fun p : FullSsa.Program => (p.blocks 31)[1]?) same
  cases rows


private def echoMergedSelection {atoms : alloc.vec.Vec String}
    (debit : FullSsa.step echoRuntime (echoMerged atoms) echoSSAStart = .next [] echoSSAChecked)
    (returns : FullSsa.step echoRuntime (echoMerged atoms) echoSSAChecked =
      .done [.evReturn (.int 27)] (.returned (.int 27))) :
    EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
      (x86RedsBackend echoBytes) echoCosts
      (SsaToMach.FullTrace.step echoRuntime (echoMerged atoms) echoLayout) where
  represents := fun s n =>
    (s = echoSSAStart ∧ n = echoStart) ∨ (s = echoSSAChecked ∧ n = echoMiddle)
  group := fun before events after => events = [] ∧ before = echoStart ∧ after = echoMiddle
  stops := fun native events final => native = echoMiddle ∧ events = [.evReturn (.int 27)] ∧
    final = .returned (.int 27)
  groupPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact .step (echoDebit echoRuntime) (.refl _)
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨echoFinal, [], _, .step (echoBranch echoRuntime) (.step (echoReturn echoRuntime) (.refl _)),
      echoTerminal, rfl⟩
  step := by
    rintro s _ _ _ related ⟨rfl, rfl, rfl⟩
    rcases related with ⟨rfl, _⟩ | ⟨_, impossible⟩
    · exact ⟨echoSSAChecked, [], (SsaToMach.FullTrace.step_correct _ _ _ _).trans debit,
        .inr ⟨rfl, rfl⟩, rfl⟩
    · nomatch nativePc impossible
  finish := by
    rintro s _ _ _ related ⟨rfl, rfl, rfl⟩
    rcases related with ⟨_, impossible⟩ | ⟨rfl, _⟩
    · nomatch nativePc impossible
    · exact ⟨_, (SsaToMach.FullTrace.step_correct _ _ _ _).trans returns, rfl⟩

/-- The extracted block merge changes the projected SSA while preserving
the decoded native return path and its raw-source refinement. -/
def MergedEchoWitness (atoms : alloc.vec.Vec String) (raw : SourceProgram)
    (ids : LiftSourceNames.ModuleNames) (target : LiftSsaExt.Program) : Prop :=
  opt.rewrite.merge_blocks echoFn = ok (1#u32, echoMergedFn) ∧
  CoreToFullSsa.program (echoMergedCore atoms) external = some (echoMerged atoms) ∧
  echoMerged atoms ≠ LiftVertical.project target ∧
  ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoMerged atoms) ∧
  ∃ selection : EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
      (x86RedsBackend echoBytes) echoCosts
      (SsaToMach.FullTrace.step echoRuntime (echoMerged atoms) echoLayout),
    selection.represents echoSSAStart echoStart ∧
    EndToEnd.SelectedTrace selection.group selection.stops echoStart [.evReturn (.int 27)] ∧
    LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selection.group selection.stops echoStart)
      (fun trace => ∃ fuel, (TracedStep.run (sourceStep echoRuntime raw) fuel echoSourceStart).1 = trace) ∧
    ∀ events, NativeCuts selection echoStart events →
      ∃ rawStates rawEvents, InfiniteRun (sourceStep echoRuntime raw) echoSourceStart rawStates rawEvents ∧
        ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
          LiftRename.trace (LiftRename.forward ids) original = visible

/-- The same exported identity function is lifted by both production entries,
traversed by comparison canonicalization, and selected to a decoded x86
reduction check, jump and return. The target returns the encoded argument,
and every selected finite trace is matched by the raw BEAM execution.
The second witness runs the extracted block merge after canonicalization. -/
theorem production_echo_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames)
      (target : LiftSsaExt.Program)
      (selection : EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
        (x86RedsBackend echoBytes) echoCosts
        (SsaToMach.FullTrace.step echoRuntime (echoProgram plan.ctx.atoms.names) echoLayout)),
      lift_prepare input = ok (.Ok plan) ∧
      lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])) ∧
      lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules echoLink plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      echoLink.names = plan.ctx.atoms.names.val ∧
      LiftSsaExt.program (echoCore plan.ctx.atoms.names) external = some target ∧
      LiftVertical.Representable target ∧ LiftVertical.project target = echoProgram plan.ctx.atoms.names ∧
      opt.facts.Facts.all_any (echoCore plan.ctx.atoms.names) = ok seedFacts ∧
      opt.fold.canon_cmps (echoCore plan.ctx.atoms.names) 0#usize seedFacts =
        ok (0#u32, echoCore plan.ctx.atoms.names, seedFacts) ∧
      ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoProgram plan.ctx.atoms.names) ∧
      echoCall.entry (echoProgram plan.ctx.atoms.names) = some ⟨31, 0⟩ ∧
      selection.represents echoSSAStart echoStart ∧
      EndToEnd.SelectedTrace selection.group selection.stops echoStart [.evReturn (.int 27)] ∧
      LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selection.group selection.stops echoStart)
        (fun trace => ∃ fuel, (TracedStep.run (sourceStep echoRuntime raw) fuel echoSourceStart).1 = trace) ∧
      (∀ events, NativeCuts selection echoStart events →
        ∃ rawStates rawEvents, InfiniteRun (sourceStep echoRuntime raw) echoSourceStart rawStates rawEvents ∧
          ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
            LiftRename.trace (LiftRename.forward ids) original = visible) ∧
      MergedEchoWitness plan.ctx.atoms.names raw ids target := by
  obtain ⟨plan, mc, prepared, planned, finished, moduleAt, ctx, named, names, literals⟩ := echoCompiles
  obtain ⟨raw, ids, projected, exported, sourceRows⟩ := echoRawProjection plan mc moduleAt ctx named
  let atoms := plan.ctx.atoms.names
  obtain ⟨debit, branch, returned⟩ := echoSteps atoms
  let target := echoTarget atoms
  have targetProjected : LiftSsaExt.program (echoCore atoms) external = some target :=
    LiftSsaExt.program_reference (projectEcho atoms)
  have representable : LiftVertical.Representable target :=
    LiftVertical.reference_representable _
  obtain ⟨allAny, optimized⟩ := echo_opt atoms
  have pipeline : ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoProgram atoms) :=
    .single (.ofCanonCmpsOnProjection _ optimized (projectEcho atoms) (projectEcho atoms))
  let selection := echoSelection debit branch returned
  have initial : selection.represents echoSSAStart echoStart := .inl ⟨rfl, rfl⟩
  have called : echoCall.entry (echoProgram atoms) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  have validCall : echoCall.ValidFor (echoProgram atoms) := by
    intro arg member
    obtain rfl : arg = .int 27 := List.mem_singleton.mp member
    exact .int 27
  have linked : (echoProgram atoms).RuntimeLinked echoRuntime := by
    right
    have table := (CoreToFullSsa.program_tables (projectEcho atoms)).1
    simp only [FullSsa.Program.LoaderAtomsAgree, table]
    change atoms.val[25]? = some "erlang" ∧ atoms.val[33]? = some "load_nif"
    rw [show atoms.val = echoAtoms from names]
    exact ⟨rfl, rfl⟩
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have sequential := echoSequential prepared planned finished
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward ids) echoRuntime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have aligned := echoAlignment atoms raw ids sourceRows (echoBodySite plan mc literals)
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := echoCall) (foldSites := fun _ => false) (process := echoProcess)
    prepared fits sequential finished (echoPlannedRow planned) targetProjected projected pipeline
    trivial linked validCall called called selection initial representable aligned compatible
    (echoSourceCovered sourceRows ids)
  refine ⟨plan, raw, ids, target, selection, prepared, sequential, planned, finished, projected, exported,
    names.symm, targetProjected, representable, rfl, allAny, optimized, pipeline, called, initial, ?_, finite,
    infinite, ?_⟩
  · exact .step (first := []) (t := echoMiddle) ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      (.step (first := []) (t := echoReady) ⟨rfl, .inr ⟨rfl, rfl⟩⟩
        (.final (final := .returned (.int 27)) ⟨rfl, rfl, rfl⟩))
  · have mergedPipeline := pipeline.append (.single (echoMergeStage atoms))
    obtain ⟨mergedDebit, mergedReturn, _⟩ := echoMergedSteps atoms echoRuntime echoProcess (.int 27)
    let selected := echoMergedSelection mergedDebit mergedReturn
    have started : selected.represents echoSSAStart echoStart := .inl ⟨rfl, rfl⟩
    have calledMerged := (mergedEntry atoms echoCall).trans called
    obtain ⟨_, _, finiteMerged, infiniteMerged⟩ := production_optimized_native_refines_raw
      (call := echoCall) (foldSites := fun _ => false) (process := echoProcess)
      prepared fits sequential finished (echoPlannedRow planned) targetProjected projected mergedPipeline
      trivial linked validCall called calledMerged selected started representable aligned compatible
      (echoSourceCovered sourceRows ids)
    refine ⟨echo_merge, projectMerged atoms, echoMergedDiffers atoms, mergedPipeline,
      selected, started, ?_, finiteMerged, infiniteMerged⟩
    exact .step (first := []) (t := echoMiddle) ⟨rfl, rfl, rfl⟩
      (.final (final := .returned (.int 27)) ⟨rfl, rfl, rfl⟩)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
