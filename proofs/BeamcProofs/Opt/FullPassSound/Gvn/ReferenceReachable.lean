import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open RowCompaction
open Extracted.CoreToFullSsa (blockPc)

private def identityEdit {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (located : core.functions.val[index.val]? = some f) : FunctionEdit core core index := by
  have same : core.functions.set index f = core.functions := by
    obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp located
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq, ← found, List.set_getElem_self inside]
  exact ⟨f, f, located, by rw [same], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => true, rfl,
    fun {row block} read => ⟨block, read, (position_all_retained _ _ (fun _ _ => rfl)).symm⟩⟩

private theorem identityEdit_retains {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (located : core.functions.val[index.val]? = some f) (base modulePc pc : Nat) :
    (identityEdit located).keepPc base modulePc pc = true := by
  have allRows (rows : List ssa.SsaBlock) (n : Nat) :
      RowCompaction.keepRows (fun _ _ => true) rows n = true := by
    induction rows generalizing n with
    | nil => rfl
    | cons head rest ih => simp only [RowCompaction.keepRows, ih, ite_self]
  simp [FunctionEdit.keepPc, identityEdit, allRows]

private theorem identityEdit_layout {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (located : core.functions.val[index.val]? = some f) : (identityEdit located).pcLayout = fun _ => id := by
  funext m pc
  exact position_all_retained _ _ (fun i _ => identityEdit_retains located _ m i)

def identityReference {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    {external : Exports} {program : Program}
    (located : core.functions.val[index.val]? = some f)
    (translated : CoreToFullSsa.program (funIndex := none) core external = some program)
    (exports : ReferenceExternalEntries core external) :
    LinkedReference (identityEdit located) program program where
  external := external
  sourceTranslation := translated
  targetTranslation := by
    rw [identityEdit_layout]
    have same : PcLayout.exports (fun _ => id) external = external := by
      funext m n a
      unfold PcLayout.exports
      cases external m n a <;> rfl
    rwa [same]
  externalEntries := exports
  closureRelocation := by
    rw [identityEdit_layout]
    funext m n
    unfold PcLayout.closures
    cases (CoreToFullSsa.programLink (funIndex := none) core).funs m n <;> rfl
  maskAt := fun _ _ => false

open Lean Elab Tactic in
local elab "unfold_rewrite_control" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident, id_eq, List.map_id]))

private theorem rewrite_identity (block : Block) : rewriteBlock id id block = block := by
  have edgeIdentity (edge : Edge) :
      (⟨edge.target, edge.arguments.map fun (slot, value) => (slot, value)⟩ : Edge) = edge := by
    cases edge
    simp [show (fun pair : Nat × Operand => (pair.1, pair.2)) = id from funext fun p => by cases p; rfl]
  cases block
  · rename_i body
    cases body
    simp [rewriteBlock]
  · rename_i term
    cases term <;> unfold_rewrite_control
    rw [edgeIdentity, edgeIdentity]
  · rename_i body
    exact rewriteBlock_id_id (.ext body)

/-- Reachability supplies the execution history of the current reference
activation. Reusing the identity edit retains the actual calls and returns. -/
theorem reference_related_to_self {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    {external : Exports} {program : Program} {runtime : Runtime World}
    (located : core.functions.val[index.val]? = some f)
    (translated : CoreToFullSsa.program (funIndex := none) core external = some program)
    (externalEntries : ReferenceExternalEntries core external)
    {state : State World} (reachable : ProgramReachable runtime program state) :
    RelatedExecution (identityReference located translated externalEntries) runtime state state := by
  let linked := identityReference located translated externalEntries
  change RelatedExecution linked runtime state state
  induction reachable with
  | entry call process point valid found => exact linked.initial call process valid found found
  | next reached takes ih =>
    obtain ⟨_, active, masks, callers, same⟩ := ih
    obtain ⟨block, read, position⟩ := active.location
    have fits := reference_code_shape translated read
    have current := active.history.functionRun.inModule
    change _ = active.originalFunction.mod_atom.val at current
    have direct : DirectEntry core _ block := position.direct_entry active.originalLink active.originalResolve
    rw [← current] at direct
    have exactMatch := retained_exec_matches active reached callers same
      (empty_reference_handlers translated reached) read fits direct
      (identityEdit_retains located _ _ _) id (fun _ _ => rfl)
    rw [identityEdit_layout, rewrite_identity] at exactMatch
    rw [step, read] at takes
    change exec runtime program _ block = _ at takes
    simp only [takes] at exactMatch
    cases exactMatch
    exact ⟨.next reached (by rw [step, read]; exact takes), ‹_›⟩
  | blocked _ blocked _ =>
    exact (Licm.reference_step_unblocked translated blocked).elim

/-- Every prefix of the current activation comes from global reachability,
including the prefix saved before a resumed call. -/
theorem reachable_reference_history {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    {external : Exports} {program : Program} {runtime : Runtime World} {base : Nat}
    (located : core.functions.val[index.val]? = some f)
    (translated : CoreToFullSsa.program (funIndex := none) core external = some program)
    (externalEntries : ReferenceExternalEntries core external)
    (code : ReferenceFunctionCode program f base)
    (linked : code.link = CoreToFullSsa.programLink (funIndex := none) core) (resolve : code.resolve = fun _ => none)
    (baseAt : ((core.functions.val.take index.val).filter
      fun candidate => candidate.mod_atom.val == f.mod_atom.val).foldl
        (fun pc candidate => blockPc candidate pc candidate.blocks.val.length) 0 = base)
    {state : State World} (reachable : ProgramReachable runtime program state)
    (moduleAt : state.currentModule = f.mod_atom.val)
    (inside : base ≤ state.frame.point.pc ∧
      state.frame.point.pc < blockPc f base f.blocks.val.length) :
    ∃ initial args, ReachableReferenceRun code.cfg runtime program initial args state.stack state := by
  change (identityEdit located).referenceBase = base at baseAt
  subst base
  obtain ⟨_, active, _, _, _⟩ := reference_related_to_self located translated externalEntries reachable
  have isSelected : active.start = ⟨f.mod_atom.val, (identityEdit located).referenceBase⟩ := by
    obtain ⟨original, updated, atBase, moved, before, after, placed, beforeResolve, afterResolve,
      beforeLink, afterLink, process, args, history⟩ := active
    have inModule := history.run.functionRun.inModule
    change state.currentModule = original.mod_atom.val at inModule
    have sameModule := inModule.symm.trans moduleAt
    have within := history.run.functionRun.inFunction before.closed
    change atBase ≤ state.frame.point.pc ∧ state.frame.point.pc < atBase + before.compiled.size at within
    rw [← before.end_pc] at within
    cases placed with
    | otherModule different => exact (different sameModule).elim
    | before prior =>
      change _ ≤ (identityEdit located).referenceBase at prior
      exact (Nat.not_lt_of_ge (prior.trans inside.1) within.2).elim
    | after _ later =>
      change blockPc f (identityEdit located).referenceBase f.blocks.val.length ≤ atBase at later
      exact (Nat.not_lt_of_ge (later.trans within.1) inside.2).elim
    | selected => rfl
  exact active.selected_reachable_run code resolve linked isSelected

/-- A reachable instruction in a function's interval belongs to that
function's current activation, including after a resumed call. -/
theorem reachable_reference_run {core : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    {external : Exports} {program : Program} {runtime : Runtime World} {base : Nat}
    (located : core.functions.val[index.val]? = some f)
    (translated : CoreToFullSsa.program (funIndex := none) core external = some program)
    (externalEntries : ReferenceExternalEntries core external)
    (code : ReferenceFunctionCode program f base)
    (linked : code.link = CoreToFullSsa.programLink (funIndex := none) core) (resolve : code.resolve = fun _ => none)
    (baseAt : ((core.functions.val.take index.val).filter
      fun candidate => candidate.mod_atom.val == f.mod_atom.val).foldl
        (fun pc candidate => blockPc candidate pc candidate.blocks.val.length) 0 = base)
    {state : State World} (reachable : ProgramReachable runtime program state)
    (moduleAt : state.currentModule = f.mod_atom.val)
    (inside : base ≤ state.frame.point.pc ∧
      state.frame.point.pc < blockPc f base f.blocks.val.length) :
    ∃ initial args, ReferenceRun code.cfg runtime program initial args state.stack state := by
  obtain ⟨initial, args, history⟩ := reachable_reference_history located translated externalEntries
    code linked resolve baseAt reachable moduleAt inside
  exact ⟨initial, args, history.run⟩

end BeamcProofs.Opt.FullPassSound.Gvn
