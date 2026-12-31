import BeamcProofs.Opt.FullPassSound.Fold.InstalledEntry
import BeamcProofs.Opt.FullPassSound.Fold.CheckedStepSound
import BeamcProofs.Opt.FullPassSound.Fold.CheckedCallEntry
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransitions
import BeamcProofs.Opt.FullPassSound.Fold.InstalledDirectWrites

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open FactsCheckProofs (Exec CallsOK)

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

/-- The current frame has one exact checked fact table or the all-Any
table assigned by the production downgrade path. -/
inductive InstalledFrame (core : ssa.SsaProgram) (facts : opt.facts.Facts)
    {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (fi : Usize) (table : alloc.vec.Vec witness.ValFact)
    (state : State World) : Prop where
  | accepted {defs : alloc.vec.Vec opt.cfg.DefSite} :
      CheckedFactTable core facts fi f table defs →
      Nonempty (CheckedActivation code table.deref defs.deref state) →
      InstalledFrame core facts code fi table state
  | downgraded :
      InterfProofs.bmem facts.accepted fi.val = false →
      (∀ fact ∈ table.val, fact = .Any) →
      InstalledFrame core facts code fi table state

/-- The checked function and its scoped facts move with the actual
activation; the original entry is kept for precisely this frame. -/
structure InstalledActivation (core : ssa.SsaProgram) (facts : opt.facts.Facts)
    (runtime : Runtime World) (program : Program) (state : State World) where
  fi : Usize
  fn : ssa.SsaFunction
  base : Nat
  code : ReferenceFunctionCode program fn base
  codeLink : code.link = CoreToFullSsa.programLink (funIndex := none) core
  codeResolve : code.resolve = fun _ => none
  placed : InstalledCodePlacement core fn base
  source : core.functions.val[fi.val]? = some fn
  live : FactLive core facts fi.val
  table : alloc.vec.Vec witness.ValFact
  stored : facts.vals.val[fi.val]? = some table
  initial : Process World
  args : List FullVal
  argumentWidth : FoldEntryShapes core → args.length = code.entry.params.val.length
  history : ReachableReferenceRun code.cfg runtime program initial args state.stack state
  checked : InstalledFrame core facts code fi table state
  returned : ssa.verify.verify_code fn = ok 0#u8 → instructionCount fn.blocks.val < 2 ^ 32 →
    ScopedCallReturns code facts.rets state.frame.point.pc state.frame.regs

theorem InstalledActivation.known {state : State World}
    (active : InstalledActivation core facts runtime program state) :
    ScopedFacts active.code active.table.deref state.frame.point.pc state.frame.regs := by
  cases active.checked with
  | accepted _ evidence =>
    obtain ⟨valid⟩ := evidence
    exact fun {_ _} => valid.known
  | downgraded _ allAny => exact fun {_ _} => ScopedFacts.any allAny

theorem InstalledActivation.instruction_calls {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts)
    {row : Nat} {block : ssa.SsaBlock} (atRow : active.fn.blocks.val[row]? = some block)
    (executed : Exec facts active.fi.val row) : CallsOK core active.fi.val block facts :=
  installed.calls_from active.live active.source atRow executed

theorem InstalledActivation.location {state : State World}
    (active : InstalledActivation core facts runtime program state) :
    ∃ b, (program.blocks state.currentModule)[state.frame.point.pc]? = some b ∧
      ReferenceInstructionAt active.code state.frame.point.pc b := by
  rw [active.history.run.functionRun.inModule]
  exact active.code.instruction_location (active.history.run.functionRun.inFunction active.code.closed)

theorem InstalledActivation.executable_row {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts) {site : Licm.SourcePoint active.fn}
    (located : site.pc active.base = state.frame.point.pc) : Exec facts active.fi.val site.row.val := by
  cases active.checked with
  | accepted check evidence =>
    obtain ⟨current⟩ := evidence
    have same := Licm.SourcePoint.pc_injective (located.trans current.pc.symm)
    rw [same]
    exact check.active_row current
  | downgraded rejected _ =>
    exact (installed.downgraded active.source active.stored rejected).2.2 _
      (List.getElem?_eq_some_iff.mp site.atRow).1

/-- The returned values are the values read at the validated source
return, in the same order used by the witness checker. -/
theorem InstalledActivation.return_facts {state : State World}
    (active : InstalledActivation core facts runtime program state)
    (installed : StableInstalledFacts core facts)
    {site : Licm.SourcePoint active.fn} {outputs : alloc.vec.Vec ssa.ValId} {values : List FullVal}
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (located : site.pc active.base = state.frame.point.pc)
    (atEnd : site.column = site.block.instrs.val.length)
    (atReturn : site.block.term = .Return outputs)
    (reads : (outputs.val.map (CoreToFullSsa.operand active.code.entry.params.val)).mapM
      (Operand.read state.frame.regs) = some values) :
    ReturnedFacts facts active.fi.val values := by
  cases active.checked with
  | downgraded rejected _ =>
    exact fun {_ _} => ReturnedFacts.any (installed.downgraded active.source active.stored rejected).2.1
  | accepted check evidence =>
    obtain ⟨current⟩ := evidence
    have same := Licm.SourcePoint.pc_injective (located.trans current.pc.symm)
    cases same
    have seen := check.active_row current
    obtain ⟨exec, execAt, marked⟩ := seen
    have actualMarked : InterfProofs.bmem check.bits current.point.row.val = true :=
      Option.some.inj (execAt.symm.trans check.bitRow) ▸ marked
    have term := (check.block current.point.atRow ((check.marks _).mpr actualMarked)).2.2
    have pc := located.symm
    rw [Licm.SourcePoint.pc, atEnd] at pc
    exact fun {_ _} => ScopedFacts.return_values verified fits edgesFit current.point.atRow pc
      atReturn active.stored active.known term reads

/-- Both runtime entry modes initialize the same active-frame invariant.
The caller supplies only the applicable arguments, not any future writes. -/
theorem installed_activation_entry {f : ssa.SsaFunction} {base : Nat} {fi : Usize}
    {code : ReferenceFunctionCode program f base} {table : alloc.vec.Vec witness.ValFact}
    {process : Process World} {args : List FullVal} {stack : List Continuation}
    (installed : StableInstalledFacts core facts)
    (located : core.functions.val[fi.val]? = some f)
    (stored : facts.vals.val[fi.val]? = some table) (live : FactLive core facts fi.val)
    (resolver : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (placed : InstalledCodePlacement core f base)
    (width : FoldEntryShapes core → args.length = code.entry.params.val.length)
    (seeds : ScopedFacts code table.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs) :
    ∃ active : InstalledActivation core facts runtime program
      { State.initial ⟨f.mod_atom.val, base⟩ process args with stack },
      active.fi = fi ∧ active.fn = f ∧ active.base = base ∧ active.initial = process ∧ active.args = args := by
  have checked : InstalledFrame core facts code fi table
      { State.initial ⟨f.mod_atom.val, base⟩ process args with stack } := by
    cases accepted : InterfProofs.bmem facts.accepted fi.val with
    | false => exact .downgraded accepted (installed.downgraded located stored accepted).1
    | true =>
      obtain ⟨defs, ⟨check⟩⟩ := installed.accepted live located stored accepted
      exact .accepted check (CheckedActivation.entry (defs := defs) seeds stack)
  exact ⟨⟨fi, f, base, code, link, resolver, placed, located, live, table, stored,
    process, args, width, .entry, checked, ScopedCallReturns.entry⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem installed_activation_root {call : ExportedCall} {process : Process World}
    {external : Exports} {point : Point}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (entered : call.entry program = some point) :
    Nonempty (InstalledActivation core facts runtime program (State.initial point process call.args)) := by
  obtain ⟨id, f, code, table, atFunction, stored, modEq, resolver, link, placed, live, named, seeds⟩ :=
    installed_export_root (process := process) built closed indexed installed entered
  let fi : Usize := UScalar.ofNatCore id.val (by
    have inside := (List.getElem?_eq_some_iff.mp atFunction).1
    scalar_tac)
  have same : (⟨f.mod_atom.val, point.pc⟩ : Point) = point := by cases point; simp_all
  have good : ScopedFacts code table.deref point.pc
      (State.initial ⟨f.mod_atom.val, point.pc⟩ process call.args).frame.regs := by
    rw [same]
    exact fun {_ _} => seeds
  obtain ⟨exactRoot, _⟩ := installed_activation_entry (runtime := runtime) (fi := fi) (stack := []) installed
    atFunction stored live resolver link placed (fun shapes => shapes.export_width named atFunction) good
  rw [same] at exactRoot
  exact ⟨exactRoot⟩

private theorem direct_instruction_is_nonlocal
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {failure : Option ssa.BlockId} {b : Block}
    (lowered : CoreToFullSsa.instr f base entry (.CallDirect dsts callee args failure) link = some b) :
    ssaLocalBlock b = false := by
  cases b with
  | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
  | prim body =>
    cases failure with
    | none =>
      obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp lowered
      cases impossible
    | some _ => cases lowered
  | control term =>
    obtain ⟨_, _, _, _, shape⟩ := checked_direct_instruction_code lowered
    cases term <;> first | rfl | cases shape

/-- The normal CFG step carries the installed facts in the same frame.
A direct call result can enter the frame only through the saved caller's
continuation, which this local step does not execute. -/
theorem InstalledActivation.local_step
    {before after : State World} {trace : Trace}
    (active : InstalledActivation core facts runtime program before)
    {external : Exports} (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (verified : ssa.verify.verify_code active.fn = ok 0#u8)
    (fits : instructionCount active.fn.blocks.val < 2 ^ 32)
    (rows : active.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments active.fn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (domain : ReferenceTransferInput active.code runtime active.fi core)
    (builtins : BifDestinationFacts active.code runtime active.fi)
    (float : ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
      active.fn.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
      FloatTestOperandIsBoxed active.code runtime row column args active.table)
    (reached : ProgramReachable runtime program before)
    (takes : ssaLocalStep runtime program before = .next trace after) :
    ∃ continued : InstalledActivation core facts runtime program after,
      continued.fi = active.fi ∧ continued.fn = active.fn ∧ continued.base = active.base := by
  have handlers := empty_reference_handlers built reached
  have next := scopedStep_next.mp takes
  obtain ⟨writes, transfer, edge⟩ := active.history.run.local_transfer active.code handlers.1 takes
  have observed : ReferenceBuiltinTransition runtime program before after :=
    fun _ _ _ => ⟨trace, next.1⟩
  have history := active.history.take reached transfer observed edge
  have keepStack : before.stack = after.stack := next.2.2.1
  have noDirect : DirectCallCommit active.code facts.rets before.frame.point.pc after.frame.regs := by
    intro row column block dsts args callee failure index dst result atRow atCall _ atPc _
    obtain ⟨actual, loaded, lowered⟩ := active.code.instruction_at atRow atCall
    have moduleAt : before.currentModule = active.fn.mod_atom.val := active.history.run.functionRun.inModule
    have sourceBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some actual := by
      rw [moduleAt, atPc]
      exact loaded
    have atLocal := next.2.1
    rw [ssaLocalPoint, sourceBlock, Option.any_some, direct_instruction_is_nonlocal lowered] at atLocal
    cases atLocal
  have returned : ScopedCallReturns active.code facts.rets after.frame.point.pc after.frame.regs :=
    ScopedCallReturns.move verified fits (active.returned verified fits)
      (active.history.run.functionRun.inFunction active.code.closed) edge transfer.registers.registers noDirect
  have checked : InstalledFrame core facts active.code active.fi active.table after := by
    cases active.checked with
    | downgraded notAccepted arbitrary => exact .downgraded notAccepted arbitrary
    | accepted check evidence =>
      obtain ⟨current⟩ := evidence
      refine .accepted check (current.move verified rows fits edgesFit check.definitions check.functionAt
        check.tableAt check.accepted check.walked check.block active.history.run edge transfer ?_)
      intro opcode found acceptedStep adjacent id value scope read
      refine ScopedFacts.commit_checked_instruction verified fits rows edgesFit found active.codeLink
        current.pc.symm adjacent active.history edge transfer observed reached (.next reached next.1)
        (fun {_ _} => current.known) check.tableFits
        (LocalDefinitionFacts.of_instr_ok acceptedStep check.functionAt check.tableAt check.accepted)
        domain builtins ?_ (fun eq => float current.point.atRow (eq ▸ found)) scope read
      intro dsts args callee failure index dst result same _ _ _
      obtain ⟨block, loaded, lowered⟩ := active.code.instruction_at current.point.atRow (same ▸ found)
      have inModule := active.history.run.functionRun.inModule
      have sourceBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some block := by
        rw [inModule, ← current.pc]
        exact loaded
      have atLocal := next.2.1
      rw [ssaLocalPoint, sourceBlock, Option.any_some, direct_instruction_is_nonlocal lowered] at atLocal
      cases atLocal
  refine ⟨{ active with history := ?_, checked, returned := fun _ _ => returned }, rfl, rfl, rfl⟩
  rw [← keepStack]
  exact history

end BeamcProofs.Opt.FullPassSound.Fold
