import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveTransfer
import BeamcProofs.Opt.FullPassSound.Fold.InlineBifOutcome
import BeamcProofs.Opt.FullPassSound.ProgramPassUnder

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn Extracted

/-- The inline BIF contract: a call of a function the extracted builtin table identifies as an
inline BIF has the reference outcome `inlineBifOutcome`, success and error alike (OTP 29.1.2).
This is a trusted assumption about `beamrt` (part of `TCB-ORACLE`: `runtime.invokeBif` is
faithful), and the premise `validRuntime` of the optimizer stage theorems (`All12/Decode.lean`,
`All12/Native.lean`). `scripts/specfuzz/inlinebif.sh` checks `inlineBifOutcome` itself against
OTP (see `InlineBifOutcome.lean`); this contract also assumes `beamrt` agrees with it. Only the
successful values have a consumer: Fold's fact transfer reads them through
`inlineBifOutcome_result`; no proof consumes the error outcomes yet. -/
def BuiltinReturns (atoms : Slice String) : ProgramPassContract :=
  fun runtime => ∀ {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32}
    {arity : Usize} {arguments : List FullVal} {world nextWorld} {outcome : BifOutcome},
    opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic) →
    arity.val = arguments.length →
    runtime.invokeBif world (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments) =
      (outcome, nextWorld) →
    outcome = inlineBifOutcome intrinsic arguments

/-- The key `(module, function, arity, intrinsic)` of a request the builtin table identifies as
an inline BIF. -/
def InlineBifKey (atoms : Slice String) (request : BifRequest)
    (key : U32 × U32 × Usize × ssa.InlineBif) : Prop :=
  key.1.val = request.modAtom ∧ key.2.1.val = request.funAtom ∧
    key.2.2.1.val = request.args.length ∧
    opt.fold.inline_bif_of atoms key.1 key.2.1 key.2.2.1 = ok (some key.2.2.2)

/-- An oracle that answers every inline BIF call with its reference outcome (the intrinsic is
the one the builtin table gives for the request; other calls are unconstrained by the contract).
It does not depend on the world. -/
noncomputable def inlineBifOracle (atoms : Slice String) : BifOracle World := fun world request =>
  (inlineBifOutcome
    (@Classical.epsilon _ ⟨(0#u32, 0#u32, 0#usize, .Element)⟩ (InlineBifKey atoms request)).2.2.2
    request.args, world)

theorem inlineBifOracle_at {atoms : Slice String} {callerAtoms : CallerSensitiveAtoms}
    {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32} {arity : Usize}
    {arguments : List FullVal} (world : World)
    (selected : opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic))
    (width : arity.val = arguments.length) :
    inlineBifOracle atoms world (BifRequest.at callerAtoms caller moduleName.val functionName.val arguments) =
      (inlineBifOutcome intrinsic arguments, world) := by
  let request := BifRequest.at callerAtoms caller moduleName.val functionName.val arguments
  have found : ∃ key, InlineBifKey atoms request key :=
    ⟨(moduleName, functionName, arity, intrinsic), rfl, rfl, width, selected⟩
  obtain ⟨moduleAt, functionAt, arityAt, chosen⟩ :=
    @Classical.epsilon_spec _ (InlineBifKey atoms request) found
  change _ = moduleName.val at moduleAt
  change _ = functionName.val at functionAt
  change _ = arguments.length at arityAt
  rw [UScalar.eq_of_val_eq moduleAt, UScalar.eq_of_val_eq functionAt,
    UScalar.eq_of_val_eq (arityAt.trans width.symm), selected] at chosen
  show (inlineBifOutcome _ arguments, world) = _
  rw [← Option.some.inj (Aeneas.Std.Result.ok_injective chosen)]

/-- R10 for the contract: every atom table has a runtime that satisfies it, one whose oracle is
`inlineBifOracle`. -/
theorem BuiltinReturns.of_inlineBifOracle {atoms : Slice String} {runtime : Runtime World}
    (oracle : runtime.invokeBif = inlineBifOracle atoms) : BuiltinReturns atoms runtime := by
  intro intrinsic caller moduleName functionName arity arguments world nextWorld outcome selected width ran
  rw [oracle, inlineBifOracle_at world selected width] at ran
  exact (Prod.mk.inj ran).1.symm

theorem BuiltinReturns.callBif {atoms : Slice String} {runtime : Runtime World}
    (contract : BuiltinReturns atoms runtime)
    {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32}
    {arity : Usize} {arguments : List FullVal} {before after : Process World} {value : FullVal} {event : Event}
    (builtin : opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic))
    (width : arity.val = arguments.length)
    (returns : runtime.callBif before caller moduleName.val functionName.val arguments = (.returned value, after, event)) :
    BifCallResult intrinsic arguments value := by
  have outcomeAt : (runtime.invokeBif before.world
      (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments)).1 = .returned value :=
    congrArg Prod.fst returns
  cases ran : runtime.invokeBif before.world
      (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments) with
  | mk outcome world =>
    have observed : outcome = .returned value := (congrArg Prod.fst ran).symm.trans outcomeAt
    exact inlineBifOutcome_result ((contract builtin width ran).symm.trans observed)

/-- A normally completing, linked builtin writes the value certified
by the oracle contract into the saved destination of the actual call. -/
theorem BuiltinReturns.loaded_step {atoms : Slice String} {runtime : Runtime World}
    (contract : BuiltinReturns atoms runtime)
    {intrinsic : ssa.InlineBif} {moduleName functionName : U32} {arity : Usize}
    {program : Program} {before after : State World} {trace : Trace} {operands : List Operand} {dst : Nat}
    (builtin : opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic))
    (width : arity.val = operands.length)
    (resolved : program.exports moduleName.val functionName.val arity.val = .builtin)
    (handlers : NoReferenceHandlers before)
    (loaded : (program.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.callImport moduleName.val functionName.val operands (.keep dst))))
    (ran : step runtime program before = .next trace after) :
    ∃ values value,
      operands.mapM (Operand.read before.frame.regs) = some values ∧
      after.frame.regs dst = some value ∧
      BifCallResult intrinsic values value := by
  rw [step, loaded] at ran
  change execTerm runtime program before (.callImport moduleName.val functionName.val operands (.keep dst)) = _ at ran
  cases read : operands.mapM (Operand.read before.frame.regs) with
  | none =>
    simp only [execTerm, read] at ran
    cases ran
  | some values =>
    have argsWidth := width.trans (List.mapM_eq_some_iff_forall₂.mp read).length_eq
    simp only [execTerm, read, callExt, invokeExport, ← argsWidth, resolved] at ran
    let charged := (before.charge runtime 1).2
    cases returns : runtime.callBif charged.process charged.currentModule moduleName.val functionName.val values with
    | mk outcome response =>
      obtain ⟨process, event⟩ := response
      change (let (outcome, process, event) :=
          runtime.callBif charged.process charged.currentModule moduleName.val functionName.val values
        ((match outcome with
          | .returned value => TracedStep.next [] ({charged with process}.advance.withRegs (charged.frame.regs.write dst value))
          | .raised exception => ({charged with process} : State World).raise exception).prepend [event]).prepend
          (before.charge runtime 1).1) = .next trace after at ran
      rw [returns] at ran
      cases outcome with
      | returned value =>
        obtain ⟨_, rfl⟩ := TracedStep.next.inj ran
        exact ⟨values, value, rfl, by simp [State.withRegs, RegFile.write], contract.callBif builtin argsWidth returns⟩
      | raised exception =>
        have noRaise : ({charged with process} : State World).raise exception =
            .done [.evExit exception] (.exited exception) := by
          exact unwind_empty_handlers process exception
            (show charged.frame.handlers = [] from handlers.1)
            (show ∀ saved ∈ charged.stack, saved.frame.handlers = [] ∧ saved.callHandler = none from handlers.2)
        dsimp only at ran
        rw [noRaise] at ran
        cases ran

/-- The machine selector gives the informative inline BIFs a
single boxed destination. The generic CoreSSA WF check only bounds its
index. Other inline BIFs supply no result fact to Fold. -/
def BuiltinFactResultSlots (input : ssa.SsaProgram) : Prop :=
  ∀ {f : ssa.SsaFunction} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {intrinsic : ssa.InlineBif} {m n : U32} {fail : Option ssa.BlockId},
    f ∈ input.functions.val → block ∈ f.blocks.val →
    .Prim dsts (.Bif intrinsic m n) args fail ∈ block.instrs.val →
    UsesBuiltinResultFact intrinsic →
    ∃ dst, dsts.val = [dst] ∧ f.val_types.val[dst.val]? = some .Term

/-- The production intrinsic registry selects the matching builtin for
the actual reachable imports whose result facts Fold uses. -/
def BuiltinFactImports (atoms : Slice String)
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (_code : ReferenceFunctionCode program f base) (runtime : Runtime World) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {intrinsic : ssa.InlineBif} {m n : U32} {dst : ssa.ValId} {before : State World},
    f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts (.Bif intrinsic m n) args none) →
    dsts.val = [dst] → UsesBuiltinResultFact intrinsic →
    ProgramReachable runtime program before → before.currentModule = f.mod_atom.val →
    before.frame.point.pc = CoreToFullSsa.blockPc f base row + column →
    opt.fold.inline_bif_of atoms m n args.len = ok (some intrinsic) ∧
      program.exports m.val n.val args.val.length = .builtin

private theorem instruction_result_with_prior {program : Program} {f : ssa.SsaFunction}
    {base row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {id : ssa.ValId}
    {runtime : Runtime World} {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (code : ReferenceFunctionCode program f base)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rowAt : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[column]? = some instruction)
    (defines : id ∈ verifierDestinations instruction)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers state)
    (inScope : ReferenceValueInScope code id state.frame.point.pc)
    (accept : Option FullVal → Prop)
    (validWrite : ∀ {before after : State World},
      ReachableReferenceRun code.cfg runtime program initial args callers before →
      ProgramReachable runtime program before → before.currentModule = f.mod_atom.val →
      before.frame.point.pc = CoreToFullSsa.blockPc f base row + column →
      ReferenceBuiltinTransition runtime program before after →
      accept (after.frame.regs (CoreToFullSsa.slot code.entry.params.val id))) :
    accept (state.frame.regs (CoreToFullSsa.slot code.entry.params.val id)) := by
  let continuation := CoreToFullSsa.blockPc f base row + (column + 1)
  have site : ReferenceWriteSite f base id continuation :=
    ReferenceWriteSite.instruction rowAt atInstruction defines
  have aboveEntry : base < continuation :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨writer, written, dominates⟩ := inScope
  rw [written.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) site] at dominates
  have permanent : PathAvoids (CfgSuccessor code.cfg) continuation base state.frame.point.pc → False :=
    dominates.elim (fun atEntry => (Nat.ne_of_gt aboveEntry atEntry).elim) (fun impossible => impossible)
  clear dominates
  induction history with
  | entry => exact (permanent .refl).elim
  | @take before after writes prior reachable transfer observed edge ih =>
    have previous := prior.run.functionRun.inFunction code.closed
    by_cases definedNow : after.frame.point.pc = continuation
    · have exactEdge : code.cfg.edge before.frame.point.pc (CoreToFullSsa.blockPc f base row + (column + 1)) writes :=
        by simpa only [definedNow] using edge
      have executed := code.instruction_predecessor rowAt (List.getElem?_eq_some_iff.mp atInstruction).1
        previous exactEdge
      exact validWrite prior reachable prior.run.functionRun.inModule executed observed
    · have unchanged := transfer.registers.registers.unchanged (CoreToFullSsa.slot code.entry.params.val id) (fun write =>
        definedNow (code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits site previous edge write))
      rw [unchanged]
      exact ih (fun route => permanent (route.tail ⟨⟨writes, edge⟩, definedNow⟩))

/-- The returned oracle value reaches the original result register through
the last actual import execution in this activation. -/
theorem BuiltinReturns.destination_facts {atoms : Slice String}
    {program : Program} {f : ssa.SsaFunction} {base : Nat} {runtime : Runtime World} {fi : Usize}
    (contract : BuiltinReturns atoms runtime)
    (code : ReferenceFunctionCode program f base)
    (translated : ∃ input external, CoreToFullSsa.program input external = some program)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (imports : BuiltinFactImports atoms code runtime) :
    BifDestinationFacts code runtime fi := by
  intro row column block dsts args intrinsic m n fail dst rowAt atInstruction single
  by_cases used : UsesBuiltinResultFact intrinsic
  swap
  · have htriv : ∀ argVals value, BifCallResult intrinsic argVals value := by
      intro argVals value
      cases intrinsic <;> first | exact True.intro | exact (used True.intro).elim
    exact ⟨fun _ => ⟨[], htriv _ _, fun _ h => by cases h⟩, fun h => (used h).elim⟩
  obtain ⟨compiled, loaded, lowers⟩ := code.instruction_at rowAt atInstruction
  cases fail with
  | some exit => cases lowers
  | none =>
    let operands := args.val.map (CoreToFullSsa.operand code.entry.params.val)
    let register := CoreToFullSsa.slot code.entry.params.val dst
    have call : compiled = .control (.callImport m.val n.val operands (.keep register)) := by
      simp only [CoreToFullSsa.instr, single] at lowers
      exact (Option.some.inj lowers).symm
    subst compiled
    have stepCall : ∀ {before after : State World},
        ProgramReachable runtime program before →
        before.currentModule = f.mod_atom.val →
        before.frame.point.pc = CoreToFullSsa.blockPc f base row + column →
        ReferenceBuiltinTransition runtime program before after →
        ∃ argVals returned,
          operands.mapM (Operand.read before.frame.regs) = some argVals ∧
          after.frame.regs register = some returned ∧
          BifCallResult intrinsic argVals returned := by
      intro before after reachable moduleAt pc observed
      obtain ⟨registered, resolves⟩ := imports rowAt atInstruction single used reachable moduleAt pc
      have width : args.len.val = operands.length := by simp [operands]
      have dispatch : program.exports m.val n.val operands.length = .builtin := by
        simpa only [operands, List.length_map] using resolves
      have callAt : (program.blocks before.currentModule)[before.frame.point.pc]? =
          some (.control (.callImport m.val n.val operands (.keep register))) := by rwa [moduleAt, pc]
      obtain ⟨trace, stepped⟩ := observed callAt dispatch
      obtain ⟨input, external, lowered⟩ := translated
      have noHandlers := empty_reference_handlers lowered reachable
      exact contract.loaded_step registered width
        (by rw [width]; exact dispatch) noHandlers callAt stepped
    constructor
    · intro value realizes
      obtain ⟨_, seenId, process, inputs, callers, current, indexAt, _, history, available, read⟩ := realizes
      have seen : seenId = dst := UScalar.eq_of_val_eq indexAt
      subst seenId
      have defines : dst ∈ verifierDestinations (.Prim dsts (.Bif intrinsic m n) args none) := by
        simp only [verifierDestinations, single, List.mem_cons_self]
      have atResult := instruction_result_with_prior code verified fits rowAt atInstruction defines history available
        (fun result => ∃ argVals returned, result = some returned ∧ BifCallResult intrinsic argVals returned ∧
          ∀ {j : Nat} {arg : ssa.ValId} {argVal : FullVal},
            args.val[j]? = some arg → argVals[j]? = some argVal →
            ReferenceSlotValues code runtime fi fi.val arg.val argVal) (by
          intro before after prior reachable moduleAt pc observed
          obtain ⟨argVals, returned, hmapM, hreg, hcall⟩ := stepCall reachable moduleAt pc observed
          refine ⟨argVals, returned, hreg, hcall, ?_⟩
          intro j arg argVal harg hval
          have hargMem : arg ∈ args.val := List.mem_of_getElem? harg
          have hargScope : ReferenceValueInScope code arg before.frame.point.pc := by
            rw [pc]
            exact code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit rowAt atInstruction lowers
              (by simp [Compaction.blockOperands, controlOperands, operands]; exact ⟨arg, hargMem, rfl⟩)
          have hargRead : (CoreToFullSsa.operand code.entry.params.val arg).read before.frame.regs = some argVal := by
            have hforall := List.mapM_eq_some_iff_forall₂.mp hmapM
            have hrel := List.forall₂_iff_get.mp hforall
            have hjLt : j < operands.length := by
              simp only [operands, List.length_map]; exact (List.getElem?_eq_some_iff.mp harg).1
            have hjLt2 : j < argVals.length := hrel.1 ▸ hjLt
            have hgetOp : operands[j] = CoreToFullSsa.operand code.entry.params.val arg := by
              simp [operands, List.getElem_map, (List.getElem?_eq_some_iff.mp harg).2]
            have hgetVal : argVals[j] = argVal := (List.getElem?_eq_some_iff.mp hval).2
            have hstep := hrel.2 j hjLt hjLt2
            simpa only [List.get_eq_getElem, hgetOp, hgetVal] using hstep
          exact ⟨rfl, arg, process, inputs, callers, before, rfl, reachable, prior, hargScope, hargRead⟩)
      obtain ⟨argVals, returned, known, valid, hargs⟩ := atResult
      change current.frame.regs register = some value at read
      exact ⟨argVals, (Option.some.inj (known.symm.trans read)) ▸ valid, hargs⟩
    · intro before after value _ reachable moduleAt pc observed read
      obtain ⟨argVals, returned, hmapM, hreg, hcall⟩ := stepCall reachable moduleAt pc observed
      change after.frame.regs register = some value at read
      exact ⟨argVals, hmapM, (Option.some.inj (hreg.symm.trans read)) ▸ hcall⟩

end BeamcProofs.Opt.FullPassSound.Fold
