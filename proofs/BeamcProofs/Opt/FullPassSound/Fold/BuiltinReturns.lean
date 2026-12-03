import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveTransfer
import BeamcProofs.Opt.FullPassSound.ProgramPassUnder

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn Extracted

/-- Successful oracle calls satisfy the return classes used by Fold's fact
transfer. The extracted builtin table identifies each contracted function. -/
def BuiltinReturns (atoms : Slice String) : ProgramPassContract :=
  fun runtime => ∀ {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32}
    {arity : Usize} {arguments : List FullVal} {world nextWorld} {value : FullVal},
    opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic) →
    arity.val = arguments.length →
    runtime.invokeBif world (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments) =
      (.returned value, nextWorld) →
    BifFactResult intrinsic value

theorem BuiltinReturns.callBif {atoms : Slice String} {runtime : Runtime World}
    (contract : BuiltinReturns atoms runtime)
    {intrinsic : ssa.InlineBif} {caller : Nat} {moduleName functionName : U32}
    {arity : Usize} {arguments : List FullVal} {before after : Process World} {value : FullVal} {event : Event}
    (builtin : opt.fold.inline_bif_of atoms moduleName functionName arity = ok (some intrinsic))
    (width : arity.val = arguments.length)
    (returns : runtime.callBif before caller moduleName.val functionName.val arguments = (.returned value, after, event)) :
    BifFactResult intrinsic value := by
  have outcomeAt : (runtime.invokeBif before.world
      (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments)).1 = .returned value :=
    congrArg Prod.fst returns
  cases ran : runtime.invokeBif before.world
      (BifRequest.at runtime.atoms caller moduleName.val functionName.val arguments) with
  | mk outcome world =>
    have observed : outcome = .returned value := (congrArg Prod.fst ran).symm.trans outcomeAt
    exact contract builtin width (observed ▸ ran)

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
    ∃ value, after.frame.regs dst = some value ∧ BifFactResult intrinsic value := by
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
        exact ⟨value, by simp [State.withRegs, RegFile.write], contract.callBif builtin argsWidth returns⟩
      | raised exception =>
        have noRaise : ({charged with process} : State World).raise exception =
            .done [.evExit exception] (.exited exception) := by
          exact unwind_empty_handlers process exception
            (show charged.frame.handlers = [] from handlers.1)
            (show ∀ saved ∈ charged.stack, saved.frame.handlers = [] from handlers.2)
        dsimp only at ran
        rw [noRaise] at ran
        cases ran

/-- Exactly the tags whose production fact transfer depends on the
successful returned value's class. -/
def UsesBuiltinResultFact : ssa.InlineBif → Prop
  | .TupleSize | .ByteSize | .BitSize | .MathSqrt => True
  | _ => False

/-- The machine selector gives the four informative inline BIFs a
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

/-- The returned oracle value reaches the original result register through
the last actual import execution in this activation. -/
theorem BuiltinReturns.destination_facts {atoms : Slice String}
    {program : Program} {f : ssa.SsaFunction} {base : Nat} {runtime : Runtime World} {fi : Usize}
    (contract : BuiltinReturns atoms runtime)
    (code : ReferenceFunctionCode program f base)
    (translated : ∃ input external, CoreToFullSsa.program input external = some program)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (imports : BuiltinFactImports atoms code runtime) :
    BifDestinationFacts code runtime fi := by
  intro row column block dsts args intrinsic m n fail dst value rowAt atInstruction single realizes
  by_cases used : UsesBuiltinResultFact intrinsic
  swap
  · cases intrinsic <;> first | exact True.intro | exact (used True.intro).elim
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
    obtain ⟨_, seenId, process, inputs, callers, current, indexAt, _, history, available, read⟩ := realizes
    have seen : seenId = dst := UScalar.eq_of_val_eq indexAt
    subst seenId
    have defines : dst ∈ verifierDestinations (.Prim dsts (.Bif intrinsic m n) args none) := by
      simp only [verifierDestinations, single, List.mem_cons_self]
    have atResult := history.instruction_result code verified fits rowAt atInstruction defines available
      (fun result => ∃ returned, result = some returned ∧ BifFactResult intrinsic returned) (by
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
          (by rw [width]; exact dispatch) noHandlers callAt stepped)
    obtain ⟨returned, known, valid⟩ := atResult
    change current.frame.regs register = some value at read
    exact (Option.some.inj (known.symm.trans read)) ▸ valid

end BeamcProofs.Opt.FullPassSound.Fold
