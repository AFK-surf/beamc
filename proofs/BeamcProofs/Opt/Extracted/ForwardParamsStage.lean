import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
import BeamcProofs.Opt.Extracted.ForwardParamsShape
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace ForwardParams

/-- A lowered entry whose forward edge copies an argument into the
block parameter that is returned. After forwarding, the return reads
the argument directly. The check concerns only code and table indices. -/
private structure ReturnPath (source target : Program) (entry : Point) where
  destination : Nat
  argument : Nat
  parameterSlot : Nat
  forward : entry.pc < destination
  beforeJump : (source.blocks entry.modAtom)[entry.pc]? =
    some (.control (.condBr (.constant (.bool true))
      ⟨destination, [(parameterSlot, .param (argument + 1))]⟩
      ⟨destination, [(parameterSlot, .param (argument + 1))]⟩))
  afterJump : (target.blocks entry.modAtom)[entry.pc]? =
    some (.control (.condBr (.constant (.bool true)) ⟨destination, []⟩ ⟨destination, []⟩))
  beforeReturn : (source.blocks entry.modAtom)[destination]? =
    some (.control (.retMany [.param (parameterSlot + 1)]))
  afterReturn : (target.blocks entry.modAtom)[destination]? =
    some (.control (.retMany [.param (argument + 1)]))

private structure ReturnPaths (source target : Program) : Prop where
  exports : target.exports = source.exports
  signatures : funSignatures target.funs = funSignatures source.funs
  atoms : target.atomTable = source.atomTable
  atExport : ∀ {m n arity pc}, source.exports m n arity = .function pc →
    ∃ path : ReturnPath source target ⟨m, pc⟩, path.argument < arity

variable {source target : Program} {entry : Point} {World : Type}

private def ReturnPath.beforeMiddle (path : ReturnPath source target entry)
    (process : Process World) (args : List FullVal) (value : FullVal) : State World :=
  let s := State.initial entry process args
  (s.withRegs (s.frame.regs.write path.parameterSlot value)).atPc path.destination

private def ReturnPath.afterMiddle (path : ReturnPath source target entry)
    (process : Process World) (args : List FullVal) : State World :=
  (State.initial entry process args).atPc path.destination

private theorem ReturnPath.before_start (path : ReturnPath source target entry)
    (runtime : Runtime World) (process : Process World) {args : List FullVal} {value : FullVal}
    (read : args[path.argument]? = some value) :
    step runtime source (State.initial entry process args) =
      .next [] (path.beforeMiddle process args value) := by
  simp [step, State.currentModule, path.beforeJump, exec, execTerm, execEdge, Operand.read, State.initial, State.withRegs,
    ReturnPath.beforeMiddle, jump, Nat.not_le.mpr path.forward, read]

private theorem ReturnPath.after_start (path : ReturnPath source target entry)
    (runtime : Runtime World) (process : Process World) (args : List FullVal) :
    step runtime target (State.initial entry process args) =
      .next [] (path.afterMiddle process args) := by
  simp [step, State.currentModule, path.afterJump, exec, execTerm, execEdge, Operand.read, State.initial, State.withRegs,
    ReturnPath.afterMiddle, jump, Nat.not_le.mpr path.forward]

private theorem ReturnPath.before_finish (path : ReturnPath source target entry)
    (runtime : Runtime World) (process : Process World) (args : List FullVal) (value : FullVal) :
    step runtime source (path.beforeMiddle process args value) =
      .done [.evReturn value] (.returned value) := by
  simp [step, State.currentModule, path.beforeReturn, exec, execTerm, Operand.read, ReturnPath.beforeMiddle, State.initial, State.withRegs,
    State.atPc, RegFile.write, returnValues]

private theorem ReturnPath.after_finish (path : ReturnPath source target entry)
    (runtime : Runtime World) (process : Process World) {args : List FullVal} {value : FullVal}
    (read : args[path.argument]? = some value) :
    step runtime target (path.afterMiddle process args) =
      .done [.evReturn value] (.returned value) := by
  simp [step, State.currentModule, path.afterReturn, exec, execTerm, Operand.read, ReturnPath.afterMiddle, State.initial, State.atPc,
    returnValues, read]

private inductive Related (source target : Program) : State World → State World → Prop
  | entry (path : ReturnPath source target point) (process : Process World)
      (read : args[path.argument]? = some value) :
      Related source target (State.initial point process args) (State.initial point process args)
  | middle (path : ReturnPath source target point) (process : Process World)
      (read : args[path.argument]? = some value) :
      Related source target (path.afterMiddle process args) (path.beforeMiddle process args value)

private def simulation (runtime : Runtime World) (source target : Program) :
    StutteringSimulation (step runtime target) (step runtime source) where
  related := Related source target
  rank := fun _ _ => 0
  continuing := by
    intro t s related trace t' ran
    cases related with
    | entry path process read =>
      rw [path.after_start] at ran
      cases ran
      exact ⟨1, [], _, Segment.cons (path.before_start runtime process read) (Segment.nil _),
        .middle path process read, rfl, by decide⟩
    | middle path process read =>
      rw [path.after_finish runtime process read] at ran
      cases ran
  finished := by
    intro t s related trace final ran
    cases related with
    | entry path process read =>
      rw [path.after_start] at ran
      cases ran
    | middle path process read =>
      rw [path.after_finish runtime process read] at ran
      cases ran
      exact ⟨0, [], _, _, Segment.nil _, path.before_finish runtime process _ _, rfl⟩
  suspended := by
    intro t s related trace t' ran
    cases related with
    | entry path process read =>
      rw [path.after_start] at ran
      cases ran
    | middle path process read =>
      rw [path.after_finish runtime process read] at ran
      cases ran

private theorem ReturnPaths.sound {output : ssa.SsaProgram} {external : Exports}
    (paths : ReturnPaths source target) (after : CoreToFullSsa.program output external = some target)
    (runtime : Runtime World) : ProgramPipelineSound runtime source target := by
  have entry_eq (call : ExportedCall) : call.entry target = call.entry source := by
    simp only [ExportedCall.entry, paths.exports]
  refine ProgramPipelineSound.ofSimulation (fun call => congrArg Option.isSome (entry_eq call))
    paths.signatures paths.atoms (fun _ => simulation runtime source target) ?_
    (fun _ _ => Gvn.reference_preemption after runtime)
  intro _ call process t s _ targetAt sourceAt
  rw [entry_eq call, sourceAt] at targetAt
  cases targetAt
  unfold ExportedCall.entry at sourceAt
  split at sourceAt
  · split at sourceAt
    next pc found =>
      cases sourceAt
      obtain ⟨path, fits⟩ := paths.atExport found
      exact .entry path process (List.getElem?_eq_getElem fits)
    contradiction
  · contradiction

def noExternal : Exports := fun _ _ _ => .undefined

private def stageFunction (exportName : U32) (edited : Bool) : ssa.SsaFunction :=
  if edited then forwardedFunction exportName else originalFunction exportName

private def loweredProgram (atoms : alloc.vec.Vec String) (exportName : U32) (edited : Bool) : Program :=
  (CoreToFullSsa.program (singleFunctionProgram atoms exportName (stageFunction exportName edited))
    noExternal).get (by cases edited <;> rfl)

private abbrev loweredOriginal (atoms : alloc.vec.Vec String) (exportName : U32) :=
  loweredProgram atoms exportName false

private abbrev loweredForwarded (atoms : alloc.vec.Vec String) (exportName : U32) :=
  loweredProgram atoms exportName true

private theorem lowered_eq (atoms : alloc.vec.Vec String) (exportName : U32) (edited : Bool) :
    CoreToFullSsa.program (singleFunctionProgram atoms exportName (stageFunction exportName edited))
      noExternal = some (loweredProgram atoms exportName edited) := (Option.some_get _).symm

private theorem lowered_exports (atoms : alloc.vec.Vec String) (exportName : U32) (edited : Bool)
    (m n arity : Nat) : (loweredProgram atoms exportName edited).exports m n arity =
      if m = 0 ∧ n = exportName.val ∧ arity = 1 then .function 0 else .undefined := by
  have row : (singleFunctionProgram atoms exportName (stageFunction exportName edited)).exports.val =
      [(0#u32, exportName, 1#u32, 0#u32)] := rfl
  rw [reference_export_table (lowered_eq atoms exportName edited)]
  dsimp only
  rw [CoreToFullSsa.programLink_exportId, row]
  by_cases yes : m = 0 ∧ n = exportName.val ∧ arity = 1
  · obtain ⟨rfl, rfl, rfl⟩ := yes
    have modVal : (0#u32).val = 0 := rfl
    have arityVal : (1#u32).val = 1 := rfl
    simp only [List.findSome?_cons, modVal, arityVal, and_self, ite_true]
    cases edited <;> rfl
  · have no : ¬((0#u32).val = m ∧ exportName.val = n ∧ (1#u32).val = arity) :=
      fun ⟨hm, hn, ha⟩ => yes ⟨hm.symm, hn.symm, ha.symm⟩
    simp only [List.findSome?_cons, no, ite_false, List.findSome?_nil, noExternal, yes]

private theorem lowered_funs (atoms : alloc.vec.Vec String) (exportName : U32) (edited : Bool) :
    (loweredProgram atoms exportName edited).funs = fun _ _ => none := by
  funext m i
  rw [(CoreToFullSsa.program_tables (lowered_eq atoms exportName edited)).2]
  change (do
    let f ← [stageFunction exportName edited][i]?
    if f.id.val ≠ i ∨ f.mod_atom.val ≠ m then none else _) = none
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst m
      cases edited <;> rfl
    · cases edited <;> simp [stageFunction, forwardedFunction, originalFunction, hm]
  | succ _ => rfl

private def loweredPath (atoms : alloc.vec.Vec String) (exportName : U32) :
    ReturnPath (loweredOriginal atoms exportName) (loweredForwarded atoms exportName) ⟨0, 0⟩ where
  destination := 1
  argument := 0
  parameterSlot := 2
  forward := by decide
  beforeJump := rfl
  afterJump := rfl
  beforeReturn := rfl
  afterReturn := rfl

private theorem lowered_paths (atoms : alloc.vec.Vec String) (exportName : U32) :
    ReturnPaths (loweredOriginal atoms exportName) (loweredForwarded atoms exportName) where
  exports := by
    funext m n arity
    rw [lowered_exports, lowered_exports]
  signatures := congrArg funSignatures ((lowered_funs atoms exportName true).trans
    (lowered_funs atoms exportName false).symm)
  atoms := rfl
  atExport := by
    intro m n arity pc found
    rw [lowered_exports] at found
    split at found
    · rename_i shape
      obtain ⟨rfl, rfl, rfl⟩ := shape
      cases found
      exact ⟨loweredPath atoms exportName, Nat.zero_lt_one⟩
    · contradiction

/-- Identify both endpoint lowerings from the same checked source shape and
the result of the extracted pipeline. -/
private theorem written_program {atoms : alloc.vec.Vec String} {exportName : U32}
    {input : ssa.SsaProgram} {fi : Usize} {original updated : ssa.SsaFunction}
    {count : U32} {source target : Program}
    (shape : input = singleFunctionProgram atoms exportName (originalFunction exportName))
    (selected : input.functions.val[fi.val]? = some original)
    (run : opt.rewrite.forward_single_pred_params original = ok (count, updated))
    (before : CoreToFullSsa.program input noExternal = some source)
    (after : CoreToFullSsa.program {input with functions := input.functions.set fi updated}
      noExternal = some target) :
    source = loweredOriginal atoms exportName ∧ target = loweredForwarded atoms exportName := by
  subst input
  change [originalFunction exportName][fi.val]? = some original at selected
  have index : fi.val = 0 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    change fi.val < 1 at inside
    omega
  have first : fi = 0#usize := UScalar.eq_of_val_eq index
  subst fi
  have same : originalFunction exportName = original := Option.some.inj selected
  subst original
  have output := production_result run
  subst updated
  change CoreToFullSsa.program (singleFunctionProgram atoms exportName (forwardedFunction exportName))
    noExternal = some target at after
  exact ⟨Option.some.inj (before.symm.trans (lowered_eq atoms exportName false)),
    Option.some.inj (after.symm.trans (lowered_eq atoms exportName true))⟩

end ForwardParams

/-- Certify the actual extracted forward-to-return writeback using only
its input shape and the two production lowerings. -/
theorem ProductionOptStage.ofForwardParamsVerified {contract : ProgramPassContract}
    {input : ssa.SsaProgram} {fi : Usize} {original updated : ssa.SsaFunction} {count : U32}
    {atoms : alloc.vec.Vec String} {exportName : U32} {source target : Program}
    (shape : input = ForwardParams.singleFunctionProgram atoms exportName (ForwardParams.originalFunction exportName))
    (selected : input.functions.val[fi.val]? = some original)
    (run : opt.rewrite.forward_single_pred_params original = ok (count, updated))
    (before : CoreToFullSsa.program input ForwardParams.noExternal = some source)
    (after : CoreToFullSsa.program {input with functions := input.functions.set fi updated}
      ForwardParams.noExternal = some target) :
    ProductionOptStage contract source target := by
  obtain ⟨rfl, rfl⟩ := ForwardParams.written_program shape selected run before after
  exact ⟨fun runtime _ => (ForwardParams.lowered_paths atoms exportName).sound after runtime⟩

end BeamcProofs.Opt.FullPassSound
