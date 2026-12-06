import BeamcProofs.Sim.BeamToSsa.LiftRelocMore

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted

-- The registry is a disjunction of equalities and existential witnesses from
-- finite, non-recursive types. Search for a witness, then let the kernel
-- check the resulting constructor proof.
open Lean Meta in
private partial def opcodeWitnesses (type : Expr) : MetaM (Array Expr) := do
  let .const decl levels := type.getAppFn | throwError "expected an opcode witness type"
  let info ← getConstInfoInduct decl
  if info.numIndices != 0 || info.isRec then
    throwError "expected a non-recursive opcode witness type"
  let mut values := #[]
  for ctorName in info.ctors do
    let ctor ← getConstInfoCtor ctorName
    let mut choices := #[mkAppN (mkConst ctorName levels) type.getAppArgs]
    for _ in [:ctor.numFields] do
      let mut next := #[]
      for choice in choices do
        let .forallE _ domain _ _ ← whnf (← inferType choice)
          | throwError "expected an opcode witness field"
        for field in ← opcodeWitnesses domain do
          next := next.push (mkApp choice field)
      choices := next
    values := values ++ choices
  return values

open Lean Meta in
private partial def findOpcodeWitness (claim : Expr) : MetaM (Option Expr) := do
  let claim ← withTransparency .all <| whnf claim
  if let some (_, left, right) := claim.eq? then
    if ← withTransparency .all <| isDefEq left right then
      return some (← mkEqRefl left)
    return none
  if claim.isAppOfArity ``Or 2 then
    let left := claim.appFn!.appArg!
    let right := claim.appArg!
    if let some proof ← findOpcodeWitness left then
      return some (← mkAppOptM ``Or.inl #[left, right, proof])
    if let some proof ← findOpcodeWitness right then
      return some (← mkAppOptM ``Or.inr #[left, right, proof])
    return none
  if claim.isAppOfArity ``Exists 2 then
    let type := claim.appFn!.appArg!
    let predicate := claim.appArg!
    for witness in ← opcodeWitnesses type do
      if let some proof ← findOpcodeWitness (predicate.beta #[witness]) then
        return some (← mkAppOptM ``Exists.intro #[type, predicate, witness, proof])
    return none
  throwError "expected a finite opcode registry clause"

private theorem exclude_dispatch_tag {opcode tag : BitVec 16}
    (uncovered : ¬ RelocatedOpcode (⟨opcode⟩ : U16))
    (covered : RelocatedOpcode (⟨tag⟩ : U16)) : opcode ≠ tag :=
  fun eq => uncovered (eq.symm ▸ covered)

-- Follow the false branches of the actual extracted matcher. Each skipped
-- arm requires its own checked registry proof. Rewriting only the head
-- avoids reducing the large emission bodies of those arms.
open Lean Meta in
private partial def excludeDispatchArms (uncovered term : Expr) : MetaM (Expr × Expr) := do
  unless term.getAppFn.isConstOf ``dite do
    return (term, ← mkEqRefl term)
  let #[resultType, condition, decision, selected, otherwise] := term.getAppArgs
    | throwError "expected a fully applied opcode branch"
  let some (_, _, tag) := condition.eq? | throwError "expected an opcode comparison"
  let opcode := mkApp2 (mkConst ``Aeneas.Std.UScalar.mk) (mkConst ``Aeneas.Std.UScalarTy.U16) tag
  let some covered ← findOpcodeWitness (← mkAppM ``RelocatedOpcode #[opcode])
    | throwError "opcode {opcode} is missing from the relocation registry"
  let denied ← mkAppM ``exclude_dispatch_tag #[uncovered, covered]
  let step ← mkAppOptM ``dite_eq_right #[condition, decision, denied, resultType, selected, otherwise]
  let (fallback, rest) ← excludeDispatchArms uncovered (otherwise.beta #[denied])
  return (fallback, ← mkEqTrans step rest)

open Lean Meta Elab Tactic in
local elab "beamc_expose_default " run:ident " using " uncovered:ident " as " fallback:ident : tactic =>
  withMainContext do
    let goal ← getMainGoal
    let dispatch ← getFVarId run
    let missing ← getFVarId uncovered
    let some (_, left, right) := (← dispatch.getType).eq? | throwError "expected a dispatch equation"
    let head ← withTransparency .all <| whnf left
    let .const matcher _ := head.getAppFn | throwError "expected the extracted instruction matcher"
    let expanded ← deltaExpand head (· == matcher)
    let branches ← withTransparency .all <| withCanUnfoldPred
      (fun _ info => pure (info.name != ``dite && info.name != ``Aeneas.Std.bind && info.name != ``Bind.bind)) <|
        whnf expanded
    unless branches.getAppFn.isConstOf ``dite do
      throwError "expected the opcode branches of the extracted matcher"
    let (terminal, proof) ← excludeDispatchArms (.fvar missing) branches
    let result ← mkEqTrans (← mkEqSymm proof) (.fvar dispatch)
    let (_, goal) ← goal.note fallback.getId result (some (← mkEq terminal right))
    replaceMainGoal [goal]

set_option maxHeartbeats 3000000 in
/-- Every successful production dispatch selects a proved opcode. The
unsupported branch either fails during lookup or produces a compile error. -/
theorem successful_dispatch_opcode {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize} (found : input.m.code.val[index.val]? = some ins)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) : RelocatedOpcode ins.opcode := by
  rcases ins with ⟨⟨opcode⟩, args⟩
  by_contra uncovered
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index _ found
  rw [FnLift.lift_instr, indexed, bind_ok] at run
  beamc_expose_default run using uncovered as fallback
  simp only [lift, bind_ok] at fallback
  obtain ⟨_, _, fallback⟩ := (bind_eq_ok _ _ _).mp fallback
  obtain ⟨_, _, fallback⟩ := (bind_eq_ok _ _ _).mp fallback
  obtain ⟨_, _, fallback⟩ := (bind_eq_ok _ _ _).mp fallback
  obtain ⟨_, _, fallback⟩ := (bind_eq_ok _ _ _).mp fallback
  obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp fallback
  cases (Prod.mk.inj (Result.ok_injective impossible)).1

/-- After covering the final list loops, the compatibility premise follows
from successful production dispatch alone. -/
theorem remaining_dispatch_relocated {input shiftedInput : LiftInput} {base delta : U32} :
    RemainingDispatchRelocated input shiftedInput base delta := by
  intro _ _ _ _ _ _ _ _ _ found uncovered _ run _
  exact (uncovered (successful_dispatch_opcode found run)).elim

/-- All paired successful dispatches at any U16 opcode relocate. The actual
unsupported branch cannot produce a successful dispatch. -/
theorem dispatch_relocated {input shiftedInput : LiftInput} {base delta : U32}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (extra : input.extra = shiftedInput.extra) (atoms : input.atoms = shiftedInput.atoms)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state k root, FnLift.lit_root state input k = ok root → root.val < base.val) :
    DispatchRelocated input shiftedInput base delta :=
  dispatch_relocated_of_remaining sameCode sameContext extra atoms pool prepared remaining_dispatch_relocated

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
