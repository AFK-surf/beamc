import BeamcProofs.Opt.Extracted.FactRootParameters
import BeamcProofs.Opt.Extracted.FactRows
import BeamcProofs.Opt.FullPassSound.Fold.CheckedStepSound
import BeamcProofs.Opt.FullPassSound.Fold.CheckedFactHistory
import BeamcProofs.Opt.FullPassSound.Fold.RederiveReference
import BeamcProofs.Opt.FullPassSound.Fold.InstalledEntry

namespace BeamcProofs.Opt.Extracted.FactSoundness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (BlockOK Exec valsOf)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcCore.Opt.NothrowProofs (cast_val)
open BeamcProofs.Ssa (cast_usize)
open BeamcProofs.Opt.FullPassSound (ExportedCall ProgramReachable)
open BeamcProofs.Opt.FullPassSound.Fold
open BeamcProofs.Opt.FullPassSound.Gvn
open Spec FullMachine FullSsa Extracted

variable {World : Type} {program : Program} {runtime : Runtime World} {f : ssa.SsaFunction} {base : Nat}

/-- Export the checked activation invariant in the value relation used
by Fold and Peephole. The handoff supplies the entry state of each
activation whose reads the consumer observes. -/
theorem runtime_value_facts {facts : opt.facts.Facts} {fi : Usize}
    {code : ReferenceFunctionCode program f base}
    (sound : ∀ {process : Process World} {args : List FullVal} {callers : List Continuation}
      {state : State World}, ProgramReachable runtime program state →
      ReachableReferenceRun code.cfg runtime program process args callers state →
      ∀ {id : ssa.ValId} {value : FullVal}, ReferenceValueInScope code id state.frame.point.pc →
        (CoreToFullSsa.operand code.entry.params.val id).read state.frame.regs = some value →
        FactsProofs.gamma (FactsCheckProofs.getP (valsOf facts fi.val) id) (factValue value)) :
    ValueFacts (ReferenceSlotValues code runtime fi) facts.vals := by
  intro fn index row fact value stored claim observed
  obtain ⟨rfl, id, _, _, _, _, rfl, reached, history, scope, read⟩ := observed
  have known := sound reached history scope read
  simpa only [FactsCheckProofs.valsOf, stored, Option.map_some, Option.getD_some,
    FactsCheckProofs.getP, List.getD_eq_getElem?_getD, claim] using known

/-- The production checker supplies the instruction, block and edge checks
for an accepted FullSsa activation. Its entry arguments and callee results
carry the interprocedural contracts; the remaining semantic hypotheses
describe the reference representation and external builtins. -/
theorem checked_runtime_history {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} (bounds : FactReadScope.IndexBounds p)
    (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts)
    {fi : Usize} (functionAt : p.functions.val[fi.val]? = some f)
    (live : FullPassSound.Fold.FactLive p facts fi.val)
    (accepted : bmem facts.accepted fi.val = true)
    (code : ReferenceFunctionCode program f base)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) p)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rowsFit : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (domain : ReferenceTransferInput code runtime fi p)
    (builtins : BifDestinationFacts code runtime fi)
    (returned : CallDestinationFacts code runtime fi facts.rets)
    (float : ∀ {run : opt.facts.CheckRun} {table : alloc.vec.Vec witness.ValFact},
      CheckerRun p w run facts → run.facts.vals.val[fi.val]? = some table →
      ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
        f.blocks.val[row]? = some block →
        block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
        FloatTestOperandIsBoxed code runtime row column args table) :
    ∃ (run : opt.facts.CheckRun) (table : alloc.vec.Vec witness.ValFact)
      (defs : alloc.vec.Vec opt.cfg.DefSite),
      CheckerRun p w run facts ∧
      run.facts.vals.val[fi.val]? = some table ∧ opt.cfg.def_sites f = ok defs ∧
      (FullPassSound.Fold.FactRoot p fi.val → ValueFacts (ReferenceSlotValues code runtime fi) facts.vals) ∧
      (∀ {process : Process World} {args : List FullVal} {callers : List Continuation}
        {state : State World},
        (FullPassSound.Fold.FactRoot p fi.val ∨ ScopedFacts code table.deref base
          (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs) →
        ProgramReachable runtime program state →
        ReachableReferenceRun code.cfg runtime program process args callers state →
        ∃ active : CheckedActivation code table.deref defs.deref state,
          Exec facts fi.val active.point.row.val ∧
          ScopedValues code
            (fun id value => FactsProofs.gamma (FactsCheckProofs.getP (valsOf facts fi.val) id) (factValue value))
            state.frame.point.pc state.frame.regs) := by
  obtain ⟨run, trace, stable, definitions, _, executable, acceptedEq, execEq, retsEq, weak, _⟩ :=
    before_cleanup bounds.functions checked
  have inRange := (List.getElem?_eq_some_iff.mp functionAt).1
  let id := UScalar.cast .U32 fi
  have idValue : id.val = fi.val := cast_val .U32 fi (inRange.le.trans bounds.functions)
  have visited : bmem run.live id.val = true := by
    rw [idValue]
    exact live_sound bounds wellFormed trace fi.val live
  have acceptedRound : bmem run.facts.accepted fi.val = true := by
    rw [← acceptedEq]
    exact accepted
  obtain ⟨defs, defAt, exactDef⟩ := definitions fi f inRange functionAt
  obtain ⟨actualDefs, actualAt, bitmap, bitmapAt, walked⟩ := executable fi.val f inRange functionAt acceptedRound
  cases Option.some.inj (actualAt.symm.trans defAt)
  have root : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have nonempty := (List.getElem?_eq_some_iff.mp root).1
  rcases walked with ⟨empty, _⟩ | ⟨table, atTable, walked⟩
  · omega
  have indexRoundtrip : UScalar.cast .Usize id = fi := UScalar.eq_of_val_eq ((cast_usize id).trans idValue)
  obtain ⟨checkedDefs, checkedAt, actualFunction, atFunction, blocks⟩ := stable id visited
  rw [idValue, defAt] at checkedAt
  cases (Option.some.inj checkedAt).symm
  rw [indexRoundtrip, functionAt] at atFunction
  cases (Option.some.inj atFunction).symm
  have checkedBlocks {row : Nat} {block : ssa.SsaBlock}
      (atRow : f.blocks.val[row]? = some block) (seen : bmem bitmap row = true) :
      BlockOK p fi.val block defs.deref run.facts := by
    obtain ⟨inside, current⟩ := List.getElem?_eq_some_iff.mp atRow
    have marked : Exec run.facts (UScalar.cast .Usize id).val row := by
      rw [indexRoundtrip]
      exact ⟨bitmap, bitmapAt, seen⟩
    have proof := blocks row inside marked
    rw [indexRoundtrip, current] at proof
    exact proof.2 acceptedRound
  have factRows := FactRows.checker_rows bounds.functions trace
  have fits := bounds.instructions f (List.mem_of_getElem? functionAt)
  have histories :
      ∀ {process : Process World} {args : List FullVal} {callers : List Continuation}
        {state : State World},
        (FullPassSound.Fold.FactRoot p fi.val ∨ ScopedFacts code table.deref base
          (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs) →
        ProgramReachable runtime program state →
        ReachableReferenceRun code.cfg runtime program process args callers state →
        ∃ active : CheckedActivation code table.deref defs.deref state,
          Exec facts fi.val active.point.row.val ∧
          ScopedValues code
            (fun id value => FactsProofs.gamma (FactsCheckProofs.getP (valsOf facts fi.val) id) (factValue value))
            state.frame.point.pc state.frame.regs := by
    intro process args callers state initial reached history
    have entry : ScopedFacts code table.deref base
        (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs := by
      rcases initial with root | known
      · intro id value scope _
        have claim := (FactRootParameters.checker_root_parameters bounds.functions trace root functionAt
          (by simpa only [List.head?_eq_getElem?] using code.entryRead)
          id (reference_entry_parameter scope)).1
        rw [FactsCheckProofs.deref_val]
        simpa only [FactsCheckProofs.valsOf, atTable, Option.map_some, Option.getD_some] using
          (show FactsProofs.gamma (FactsCheckProofs.getP (valsOf run.facts fi.val) id) (factValue value) by
            rw [claim]
            trivial)
      · exact known
    have carries : Nonempty (CheckedActivation code table.deref defs.deref state) := by
      induction history with
      | entry => exact CheckedActivation.entry entry _
      | take prior beforeReached transfer observed edge ih =>
        obtain ⟨active⟩ := ih beforeReached
        exact active.move verified rowsFit fits edgesFit exactDef functionAt atTable acceptedRound
          walked checkedBlocks prior.run edge transfer
          (by
            intro opcode atOpcode instruction adjacent id value scope read
            refine ScopedFacts.commit_checked_instruction verified fits rowsFit edgesFit atOpcode link
              active.pc.symm adjacent prior edge transfer observed beforeReached reached
              (fun {_ _} => active.known)
              (fun fact hf => let ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hf; factRows.ranges.1 atTable hidx)
              (LocalDefinitionFacts.of_instr_ok instruction functionAt atTable acceptedRound)
              domain builtins ?_ (fun eq => float trace atTable active.point.atRow (eq ▸ atOpcode)) scope read
            intro _ _ callee _ index dst result shape destination visible loaded
            rw [← retsEq]
            exact returned active.point.atRow (shape ▸ atOpcode) destination
              ⟨rfl, dst, _, _, _, _, rfl, reached, prior.take beforeReached transfer observed edge,
                visible, loaded⟩)
    obtain ⟨active⟩ := carries
    refine ⟨active, ⟨bitmap, ?_, walked.covers nonempty active.executable⟩, ?_⟩
    · rw [execEq]
      exact bitmapAt
    · intro reg value scope read
      rcases FactReadScope.weaker_read weak fi.val reg with same | any
      · rw [same]
        simpa only [FactsCheckProofs.valsOf, atTable, Option.map_some, Option.getD_some, BeamcProofs.Ssa.deref_val]
          using active.known scope read
      · rw [any]
        trivial
  refine ⟨run, table, defs, trace, atTable, exactDef, ?_, histories⟩
  intro root
  apply runtime_value_facts
  intro process args callers state reached history id value scope read
  obtain ⟨_, _, known⟩ := histories (.inl root) reached history
  exact known scope read


/-- The actual direct-call and direct-tail-call checks establish the
accepted callee's scoped parameter facts from the caller's operand facts. -/
theorem runtime_direct_entry {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {caller callee : U32} {row : Usize} {block : ssa.SsaBlock}
    {g : ssa.SsaFunction} {called : Nat}
    {callerCode : ReferenceFunctionCode program f base} {calleeCode : ReferenceFunctionCode program g called}
    {state : State World} {process : Process World}
    {arguments : alloc.vec.Vec ssa.ValId} {args : List FullVal}
    {callerFacts calleeFacts : alloc.vec.Vec witness.ValFact}
    (bounds : FactReadScope.IndexBounds p)
    (wellFormed : opt.wf.check_program p = ok (.Ok ())) (checked : opt.facts.check p w = ok facts)
    (live : FullPassSound.Fold.FactLive p facts caller.val)
    (functionAt : p.functions.val[caller.val]? = some f)
    (blockAt : f.blocks.val[row.val]? = some block)
    (executable : Exec facts caller.val row.val)
    (call : (∃ dsts fail, .CallDirect dsts callee arguments fail ∈ block.instrs.val) ∨
      block.term = .TailCallDirect callee arguments)
    (calleeAt : p.functions.val[callee.val]? = some g)
    (accepted : bmem facts.accepted callee.val = true)
    (callerAt : facts.vals.val[caller.val]? = some callerFacts)
    (calleeFactsAt : facts.vals.val[callee.val]? = some calleeFacts)
    (known : ScopedFacts callerCode callerFacts.deref state.frame.point.pc state.frame.regs)
    (scopes : ∀ id ∈ arguments.val, ReferenceValueInScope callerCode id state.frame.point.pc)
    (reads : (arguments.val.map (CoreToFullSsa.operand callerCode.entry.params.val)).mapM
      (Operand.read state.frame.regs) = some args) :
    ScopedFacts calleeCode calleeFacts.deref called
      (State.initial ⟨g.mod_atom.val, called⟩ process args).frame.regs := by
  have inside := (List.getElem?_eq_some_iff.mp calleeAt).1
  have proved := (live_block_sound bounds wellFormed checked live functionAt blockAt executable).1
  have params : FactsCheckProofs.ParamsOK p callee.val arguments.val (valsOf facts caller.val) facts := by
    rcases call with ⟨dsts, fail, member⟩ | tail
    · obtain ⟨index, valid, found⟩ := List.mem_iff_getElem.mp member
      exact proved.1 index valid dsts callee arguments fail found inside accepted
    · exact proved.2 callee arguments tail inside accepted
  apply ScopedFacts.enter_checked_call known scopes reads calleeAt calleeFactsAt
  simpa only [FactsCheckProofs.valsOf, callerAt, Option.map_some, Option.getD_some] using params

/-- A real return in an accepted, executable block of a live function
satisfies the returned table's contract, using the activation's scoped
operand facts. -/
theorem runtime_return_facts {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {id : U32} {row : Usize} {block : ssa.SsaBlock}
    {code : ReferenceFunctionCode program f base} {state : State World}
    {outputs : alloc.vec.Vec ssa.ValId} {results : List FullVal} {values : alloc.vec.Vec witness.ValFact}
    (bounds : FactReadScope.IndexBounds p) (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts)
    (live : FullPassSound.Fold.FactLive p facts id.val)
    (functionAt : p.functions.val[id.val]? = some f)
    (blockAt : f.blocks.val[row.val]? = some block)
    (executable : Exec facts id.val row.val) (accepted : bmem facts.accepted id.val = true)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (atPc : state.frame.point.pc = CoreToFullSsa.blockPc f base row.val + block.instrs.val.length)
    (terminator : block.term = .Return outputs)
    (factsAt : facts.vals.val[id.val]? = some values)
    (known : ScopedFacts code values.deref state.frame.point.pc state.frame.regs)
    (reads : (outputs.val.map (CoreToFullSsa.operand code.entry.params.val)).mapM
      (Operand.read state.frame.regs) = some results) :
    ReturnedFacts facts id.val results := by
  obtain ⟨_, _, localSound⟩ := (live_block_sound bounds wellFormed checked live functionAt blockAt executable).2 accepted
  exact known.return_values verified (bounds.instructions f (List.mem_of_getElem? functionAt))
    edgesFit blockAt atPc terminator factsAt localSound.2.2 reads

/-- A verified source function's ID is its actual index in the program. -/
theorem program_function_indices {core : ssa.SsaProgram}
    (bounds : FactReadScope.IndexBounds core)
    (structural : opt.wf.check_program core = ok (.Ok ()))
    {i : Nat} {fn : ssa.SsaFunction} (atIndex : core.functions.val[i]? = some fn) :
    fn.id.val = i := by
  have inside := (List.getElem?_eq_some_iff.mp atIndex).1
  have fits := vector_index_fits inside
  let index : Usize := UScalar.ofNatCore i fits
  have value : index.val = i := UScalar.ofNatCore_val_eq fits
  have found : core.functions.val[index.val]? = some fn := by rwa [value]
  have id := (WellFormed.program_function_checks structural found).id
  rw [id, cast_val .U32 index (by rw [value]; exact inside.le.trans bounds.functions), value]

/-- An actual FullSsa export entry names a checked production root. The
function-index correspondence follows from the production structural check. -/
theorem exported_runtime_live {core : ssa.SsaProgram} {external : Exports}
    {facts : opt.facts.Facts} {w : Slice witness.FuncFactsWitness} {run : opt.facts.CheckRun}
    {call : ExportedCall} {point : Point}
    (bounds : FactReadScope.IndexBounds core)
    (structural : opt.wf.check_program core = ok (.Ok ()))
    (actual : CheckerRun core w run facts)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (entered : call.entry program = some point) :
    ∃ (id : ssa.FuncId) (fn : ssa.SsaFunction) (code : ReferenceFunctionCode program fn point.pc),
      core.functions.val[id.val]? = some fn ∧ fn.mod_atom.val = point.modAtom ∧
      code.link = CoreToFullSsa.programLink (funIndex := none) core ∧
      (CoreToFullSsa.programLink (funIndex := none) core).exportId call.modAtom call.funAtom call.args.length = some id ∧
      FullPassSound.Fold.FactLive core facts id.val ∧ bmem run.live id.val = true := by
  unfold ExportedCall.entry at entered
  split at entered
  swap
  · cases entered
  cases resolved : program.exports call.modAtom call.funAtom call.args.length <;> rw [resolved] at entered
  all_goals try solve | cases entered
  case function entry =>
    cases Option.some.inj entered
    obtain ⟨id, fn, code, named, found, moduleAt, _, linked, _, root⟩ :=
      fold_export_code built closed (program_function_indices bounds structural) resolved
    have live : FullPassSound.Fold.FactLive core facts id.val :=
      .root (List.getElem?_eq_some_iff.mp found).1 root
    exact ⟨id, fn, code, found, moduleAt, linked, named, live,
      live_sound bounds structural actual id.val live⟩

end BeamcProofs.Opt.Extracted.FactSoundness
