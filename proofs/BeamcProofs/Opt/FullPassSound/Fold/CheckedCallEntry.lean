import BeamcProofs.Opt.FullPassSound.Fold.CheckedEntryFacts
import BeamcProofs.Opt.FullPassSound.Gvn.DirectOrigins

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (ParamsOK)

def DirectCallCode (caller callee pc functionName : Nat) (operands : List Operand)
    (mode : CallMode) : Term → Prop
  | .callDirect destination args callMode =>
    callee = caller ∧ destination = pc ∧ args = operands ∧ callMode = mode
  | .callWorker destination _ args callMode =>
    callee = caller ∧ destination = pc ∧ args = operands ∧ callMode = mode
  | .callImport m n args callMode =>
    m = callee ∧ n = functionName ∧ args = operands ∧ callMode = mode
  | _ => False

local elab "bridgeHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private theorem direct_call_decoded {caller : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {id : ssa.FuncId} {arguments : List ssa.ValId} {mode : CallMode} {actual : Term}
    (compiled : (bridgeHelper% directCall) caller entry link id arguments mode = some actual) :
    ∃ (callee : ssa.SsaFunction) (pc : Nat), link.callee id = some (callee, pc) ∧
      callee.param_types.val.length = arguments.length ∧
      DirectCallCode caller callee.mod_atom.val pc callee.fun_atom.val
        (arguments.map (operand entry)) mode actual := by
  change (link.callee id).bind _ = _ at compiled
  obtain ⟨⟨callee, pc⟩, resolved, body⟩ := Option.bind_eq_some_iff.mp compiled
  change (if callee.param_types.val.length ≠ arguments.length then none else _) = _ at body
  split at body
  · cases body
  rename_i arity
  refine ⟨callee, pc, resolved, Classical.not_not.mp arity, ?_⟩
  let returnsMatch := match mode with
    | .keep _ => callee.ret_types.val.length == 1
    | .keepMany dsts => callee.ret_types.val.length == dsts.length
    | .tail => true
  change (if !returnsMatch then none else _) = some actual at body
  split at body
  · cases body
  cases conv : callee.conv
  all_goals simp only [conv] at body
  case Boxed =>
    split at body
    · rename_i same
      cases Option.some.inj body
      exact ⟨same, rfl, rfl, rfl⟩
    · split at body
      · cases Option.some.inj body
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases body
  case UnboxedWorker =>
    split at body
    · cases body
    · rename_i same
      obtain ⟨params, _, translated⟩ := Option.bind_eq_some_iff.mp body
      cases Option.some.inj translated
      exact ⟨Classical.not_not.mp same, rfl, rfl, rfl⟩

/-- A CoreSSA direct instruction is identified by its actual callee and
argument list, including the imported form for a cross-module call. -/
theorem checked_direct_instruction_code {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {id : ssa.FuncId}
    {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} {actual : Term}
    (compiled : CoreToFullSsa.instr f base entry (.CallDirect dsts id args fail) link = some (.control actual)) :
    ∃ (callee : ssa.SsaFunction) (pc : Nat), link.callee id = some (callee, pc) ∧
      callee.param_types.val.length = args.val.length ∧
      DirectCallCode f.mod_atom.val callee.mod_atom.val pc callee.fun_atom.val
        (args.val.map (operand entry)) (.keepMany (dsts.val.map (slot entry))) actual := by
  cases fail
  · obtain ⟨decoded, runs, equal⟩ := Option.map_eq_some_iff.mp compiled
    cases Block.control.inj equal
    exact direct_call_decoded runs
  · cases compiled

/-- A direct tail call uses the same argument binding in tail mode. -/
theorem checked_direct_tail_code {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {id : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {actual : Term}
    (compiled : CoreToFullSsa.term f base entry (fun _ => none) (.TailCallDirect id args) link = some actual) :
    ∃ (callee : ssa.SsaFunction) (pc : Nat), link.callee id = some (callee, pc) ∧
      callee.param_types.val.length = args.val.length ∧
      DirectCallCode f.mod_atom.val callee.mod_atom.val pc callee.fun_atom.val
        (args.val.map (operand entry)) .tail actual := by
  cases callee : link.callee id with
  | none => simp [CoreToFullSsa.term, callee] at compiled
  | some resolved =>
    have decoded : (bridgeHelper% directCall) f.mod_atom.val entry link id args.val .tail = some actual := by
      simpa only [CoreToFullSsa.term, callee] using compiled
    obtain ⟨calleeFn, pc, same, arity, shape⟩ := direct_call_decoded decoded
    exact ⟨calleeFn, pc, callee.symm.trans same, arity, shape⟩

end BeamcProofs.Opt.FullPassSound.Fold
