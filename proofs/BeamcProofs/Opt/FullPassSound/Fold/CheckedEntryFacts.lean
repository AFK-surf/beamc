import BeamcProofs.Opt.FullPassSound.Fold.FactsLinkage
import BeamcProofs.Opt.FullPassSound.Fold.CheckedCallFacts
import BeamcProofs.Opt.FullPassSound.Fold.ScopedFacts
import BeamcProofs.Opt.FullPassSound.Fold.ParameterEdges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open FactsCheckProofs (getP)

theorem reference_entry_parameter {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {id : ssa.ValId}
    (scope : ReferenceValueInScope code id base) : id ∈ code.entry.params.val := by
  obtain ⟨writer, defined, dominates⟩ := scope
  have atBase := dominates.resolve_right (fun noPath => noPath .refl)
  subst writer
  obtain ⟨row, offset, block, dsts, atRow, location, member, pc⟩ := defined
  cases row with
  | zero =>
    have entryAt : f.blocks.val[0]? = some code.entry := by
      simpa only [List.head?_eq_getElem?] using code.entryRead
    cases Option.some.inj (atRow.symm.trans entryAt)
    have zero : offset = 0 := by simp [CoreToFullSsa.blockPc] at pc; omega
    subst offset
    change some code.entry.params.val = some dsts at location
    exact (Option.some.inj location).symm ▸ member
  | succ row =>
    have later := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.succ_pos row)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).1)
    change base < CoreToFullSsa.blockPc f base (row + 1) at later
    omega

theorem ScopedFacts.initial {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {values : Slice witness.ValFact}
    {args : List FullVal} (count : args.length = code.entry.params.val.length)
    (parameters : ∀ {index : Nat} {param : ssa.ValId} {value : FullVal},
      code.entry.params.val[index]? = some param → args[index]? = some value →
      FactsProofs.gamma (getP values.val param) (factValue value))
    (process : Process World) :
    ScopedFacts code values base (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs := by
  intro id value _ read
  change args[slot code.entry.params.val id]? = some value at read
  unfold slot at read
  cases location : code.entry.params.val.idxOf? id with
  | none =>
    rw [location] at read
    have outside : args.length ≤ code.entry.params.val.length + id.val := by omega
    rw [List.getElem?_eq_none_iff.mpr outside] at read
    cases read
  | some index =>
    rw [location] at read
    obtain ⟨inside, found, _⟩ := List.idxOf?_eq_some_iff.mp location
    exact parameters (List.getElem?_eq_some_iff.mpr ⟨inside, found⟩) read

/-- A direct call establishes the callee's entry facts by the extracted
checker comparison for the actual arguments. -/
theorem ScopedFacts.enter_checked_call
    {core : ssa.SsaProgram} {facts : opt.facts.Facts} {callee : Nat}
    {program : Program} {f g : ssa.SsaFunction} {base called : Nat}
    {callerCode : ReferenceFunctionCode program f base} {calleeCode : ReferenceFunctionCode program g called}
    {state : State World} {process : Process World}
    {callerFacts calleeFacts : alloc.vec.Vec witness.ValFact}
    {arguments : List ssa.ValId} {args : List FullVal}
    (known : ScopedFacts callerCode callerFacts.deref state.frame.point.pc state.frame.regs)
    (scopes : ∀ id ∈ arguments, ReferenceValueInScope callerCode id state.frame.point.pc)
    (reads : (arguments.map (operand callerCode.entry.params.val)).mapM (Operand.read state.frame.regs) = some args)
    (entry : core.functions.val[callee]? = some g)
    (tableAt : facts.vals.val[callee]? = some calleeFacts)
    (checked : FactsCheckProofs.ParamsOK core callee arguments callerFacts.val facts) :
    ScopedFacts calleeCode calleeFacts.deref called
      (State.initial ⟨g.mod_atom.val, called⟩ process args).frame.regs := by
  have first := calleeCode.entryRead
  rw [List.head?_eq_getElem?] at first
  have checkedCopy := checked
  obtain ⟨calleeFunction, block, fAt, blockAt, width, _⟩ := checkedCopy
  cases Option.some.inj (fAt.symm.trans entry)
  cases Option.some.inj (blockAt.symm.trans first)
  have argCount := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
  rw [List.length_map] at argCount
  refine fun {_ _} scope read =>
    ScopedFacts.initial (values := calleeFacts.deref) (argCount.symm.trans width.symm) ?_ process scope read
  intro index param value paramAt valueAt
  have inside : index < arguments.length := width ▸ (List.getElem?_eq_some_iff.mp paramAt).1
  let id := arguments[index]
  have atId : arguments[index]? = some id := List.getElem?_eq_getElem inside
  have atOperand : (arguments.map (operand callerCode.entry.params.val))[index]? =
      some (operand callerCode.entry.params.val id) := by rw [List.getElem?_map, atId, Option.map_some]
  have observed := argument_read_at reads atOperand valueAt
  have sound := known (scopes id (List.mem_of_getElem? atId)) observed
  rw [BeamcProofs.Ssa.deref_val] at sound ⊢
  exact checked_parameter_value checked entry first tableAt atId paramAt sound

/-- A member of the declared export table has unrestricted incoming facts,
as required by production witness installation for address-taken entries. -/
def ExportParameterClaims (core : ssa.SsaProgram) (facts : opt.facts.Facts) : Prop :=
  ∀ {m n a : U32} {id : ssa.FuncId} {f : ssa.SsaFunction} {entry : ssa.SsaBlock},
    (m, n, a, id) ∈ core.exports.val →
    core.functions.val[id.val]? = some f → f.blocks.val[0]? = some entry →
    ∀ slot ∈ entry.params.val, getP (FactsCheckProofs.valsOf facts id.val) slot = .Any

/-- The external entry facts follow from the exact export declaration and
the corresponding unrestricted parameter claims. -/
theorem ScopedFacts.enter_declared_export
    {core : ssa.SsaProgram} {external : Exports} {facts : opt.facts.Facts}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {m n a : Nat} {id : ssa.FuncId}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (claims : ExportParameterClaims core facts)
    (resolved : program.exports m n a = .function base)
    (named : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id)
    (atFunction : core.functions.val[id.val]? = some f)
    {table : alloc.vec.Vec witness.ValFact} (stored : facts.vals.val[id.val]? = some table)
    {args : List FullVal} (process : Process World) :
    ScopedFacts code table.deref base (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs := by
  obtain ⟨_, _, _, declaredId, declared, _, _, _, selected⟩ :=
    fold_linked_export_declared built closed resolved
  cases Option.some.inj (selected.symm.trans named)
  have atEntry := code.entryRead
  rw [List.head?_eq_getElem?] at atEntry
  intro parameter value scope _
  have claim := claims declared atFunction atEntry parameter (reference_entry_parameter scope)
  simp only [FactsCheckProofs.valsOf, stored, Option.map_some, Option.getD_some] at claim
  rw [BeamcProofs.Ssa.deref_val, claim]
  trivial

end BeamcProofs.Opt.FullPassSound.Fold
