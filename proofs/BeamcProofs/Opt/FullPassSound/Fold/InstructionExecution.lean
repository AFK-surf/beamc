import BeamcProofs.Opt.FullPassSound.Fold.LocalRewrite
import BeamcProofs.Opt.FullPassSound.Fold.FactMaterialization
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand slot SingletonResult singletonValue)
open FactsProofs (gamma)

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

local elab "unfoldCoreLowering " helper:ident " at " hyp:ident : tactic => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let declaration := Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId hyp)

theorem fold_destination_lowering {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {old : ssa.SsaInstr} {dst : ssa.ValId} {code : Block}
    (writes : foldDestination old = some dst)
    (compiled : CoreToFullSsa.instr f base entry old link = some code) :
    ∃ body, code = .prim body ∧ body.replacements = [slot entry dst] := by
  cases old <;> simp only [foldDestination, Option.some.injEq, reduceCtorEq] at writes
  all_goals subst dst
  all_goals simp only [CoreToFullSsa.instr] at compiled
  case CmpEq | CmpLt =>
    split at compiled
    · obtain ⟨_, _, lowered⟩ := Option.map_eq_some_iff.mp compiled
      exact ⟨_, lowered.symm, rfl⟩
    · cases compiled
  all_goals try
    exact ⟨_, (Option.some.inj compiled).symm, rfl⟩
  all_goals
    obtain ⟨exit, located, translated⟩ := Option.bind_eq_some_iff.mp compiled
    exact ⟨_, (Option.some.inj translated).symm, rfl⟩

private theorem fold_result_destination {fn : ssa.SsaFunction} {fi : Usize} {facts : opt.facts.Facts}
    {old new : ssa.SsaInstr} (run : opt.fold.fold_instr fn fi facts old = ok (some new)) :
    ∃ dst, foldDestination old = some dst ∧
      (foldDestination new = some dst ∨ ∃ fact, ConstantFromFact dst fact new) := by
  unfold opt.fold.fold_instr at run
  rw [bind_eq_ok] at run
  obtain ⟨check, tested, run⟩ := run
  cases check with
  | none =>
    obtain ⟨dst, fact, writes, _, constant⟩ := materialize_constant_sound run
    exact ⟨dst, writes, .inr ⟨fact, constant⟩⟩
  | some changed =>
    have proof := without_overflow_sound tested
    change Std.bind (opt.fold.materialize_constant fn fi facts changed) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨constant, didMaterialize, ended⟩ := run
    cases constant with
    | none =>
      have same : changed = new := Option.some.inj (Result.ok_injective ended)
      subst new
      cases proof <;> exact ⟨_, rfl, .inl rfl⟩
    | some literal =>
      have same : literal = new := Option.some.inj (Result.ok_injective ended)
      subst literal
      obtain ⟨dst, fact, changedWrites, _, defined⟩ := materialize_constant_sound didMaterialize
      have sourceWrites : foldDestination old = foldDestination changed := by cases proof <;> rfl
      exact ⟨dst, sourceWrites.trans changedWrites, .inr ⟨fact, defined⟩⟩

private theorem constant_is_primitive {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instruction : ssa.SsaInstr} {dst : ssa.ValId}
    {fact : witness.ValFact} {code : Block}
    (constant : ConstantFromFact dst fact instruction)
    (compiled : CoreToFullSsa.instr f base entry instruction link = some code) :
    ∃ body, code = .prim body := by
  cases instruction <;> try exact False.elim constant
  case ConstAtom =>
    exact ⟨_, (Option.some.inj compiled).symm⟩
  case ConstSmall =>
    simp only [CoreToFullSsa.instr] at compiled
    obtain ⟨value, known, translated⟩ := Option.bind_eq_some_iff.mp compiled
    exact ⟨_, (Option.some.inj translated).symm⟩

private theorem fold_instruction_ignores_link {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {instruction : ssa.SsaInstr} {dst : ssa.ValId}
    (shape : foldDestination instruction = some dst ∨
      ∃ fact, ConstantFromFact dst fact instruction) :
    CoreToFullSsa.instr f base entry instruction link = CoreToFullSsa.instr f base entry instruction := by
  rcases shape with writes | ⟨fact, constant⟩
  · cases instruction <;> first | rfl | contradiction
  · cases instruction <;> first | rfl | exact False.elim constant

/-- A compatible, successful singleton definition gives the exact value
and write used by the reference certificate. -/
theorem singleton_result_of_values {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {instruction : ssa.SsaInstr}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : PrimBlock}
    {runtime : Runtime World} {state : State World}
    (compiled : CoreToFullSsa.instr f base entry instruction link = some (.prim body))
    (evaluated : ∀ dst fact expected, foldDestination instruction = some dst →
      opt.facts.Facts.val facts fi dst = ok fact → singletonValue f dst fact = some expected →
      ∃ args value, body.args.mapM (Operand.read state.frame.regs) = some args ∧
        body.op.eval runtime state.currentModule state.process args = .values [value] state.process [] ∧
        MaterializationRep f dst value ∧ gamma fact (factValue value)) :
    SingletonResult runtime state f fi facts entry instruction body := by
  intro dst fact expected writes stored singleton
  obtain ⟨args, value, read, eval, rep, valid⟩ := evaluated dst fact expected writes stored singleton
  obtain ⟨primitive, equality, writesAt⟩ := fold_destination_lowering writes compiled
  cases Block.prim.inj equality
  exact ⟨writesAt, args, read, (singleton_from_fact singleton rep valid) ▸ eval⟩

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

private theorem arithmetic_unreachable_failure (runtime : Runtime World) (state : State World)
    {f base entry op dst lhs rhs fail sourceBody targetBody}
    (before : (coreLowering% arith) f base entry op dst lhs rhs (some fail) = some (.prim sourceBody))
    (after : (coreLowering% arith) f base entry op dst lhs rhs none = some (.prim targetBody))
    (safe : PrimitiveCannotFail runtime state sourceBody) :
    execPrim runtime state targetBody = execPrim runtime state sourceBody := by
  unfoldCoreLowering arith at before
  unfoldCoreLowering arith at after
  cases exit : (coreLowering% continuation) f base (some fail) with
  | none => simp [exit] at before
  | some exitPc =>
    rw [exit] at before
    cases Block.prim.inj (Option.some.inj before)
    cases Block.prim.inj (Option.some.inj after)
    simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_false, ite_true] at safe ⊢
    split
    · rename_i h
      simp only [h, ite_true] at safe ⊢
      exact remove_unreachable_failure_wrap rfl safe
    · rename_i h
      simp only [h, Bool.false_eq_true, ite_false] at safe ⊢
      exact remove_unreachable_failure_boxed (by cases op <;> rfl) rfl safe

/-- The actual folded instruction has the same reference transition after
relocation when its reachable operands and results realize the facts. -/
theorem LinkedFold.fold_instruction_step (lowered : LinkedFold run source target)
    {runtime : Runtime World} {state : State World} {old new : ssa.SsaInstr}
    {before after : Block}
    (rewrite : FoldedInstruction input.atom_table.deref final fi run.original old new)
    (sourceCode : CoreToFullSsa.instr lowered.edit.original lowered.edit.referenceBase
      lowered.code.original.entry.params.val old (CoreToFullSsa.programLink (funIndex := none) input) = some before)
    (targetCode : CoreToFullSsa.instr lowered.edit.updated lowered.edit.referenceBase
      lowered.code.original.entry.params.val new (CoreToFullSsa.programLink (funIndex := none) output) = some after)
    (safe : ∀ body, rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id before =
      .prim body → ClearedOverflow fi final old new →
      PrimitiveCannotFail runtime state body)
    (singleton : ∀ (body : PrimBlock) (dst : ssa.ValId) (fact : witness.ValFact) (value : FullVal),
      rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id before = .prim body →
      foldDestination old = some dst →
      opt.facts.Facts.val final fi dst = ok fact →
      ConstantFromFact dst fact new →
      singletonValue lowered.edit.updated dst fact = some value →
      ∃ args, body.args.mapM (Operand.read state.frame.regs) = some args ∧
        body.op.eval runtime state.currentModule state.process args = .values [value] state.process []) :
    exec runtime target state after =
      exec runtime target state (rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val)
        id before) := by
  rcases lowered.linked_rule rewrite with ⟨result, edited, same⟩ | inlined
  swap
  · rw [inline_bif_reference_lowering inlined] at targetCode
    rw [lowered.unchanged_instruction sourceCode targetCode]
  cases result with
  | none =>
    change new = old at same
    subst new
    rw [lowered.unchanged_instruction sourceCode targetCode]
  | some replacement =>
    change new = replacement at same
    subst replacement
    let moved := rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val) id before
    have beforeInTarget : CoreToFullSsa.instr lowered.edit.updated lowered.edit.referenceBase
        lowered.code.original.entry.params.val old (CoreToFullSsa.programLink (funIndex := none) output) = some moved := by
      rw [lowered.relocation.instruction, sourceCode]
      rfl
    obtain ⟨dst, writes, targetWrites⟩ := fold_result_destination edited
    obtain ⟨body, beforeEq, _⟩ := fold_destination_lowering writes beforeInTarget
    have shape : ∃ modified, after = .prim modified := by
      rcases targetWrites with confirmed | ⟨_, constant⟩
      · obtain ⟨modified, afterEq, _⟩ := fold_destination_lowering confirmed targetCode
        exact ⟨modified, afterEq⟩
      · exact constant_is_primitive constant targetCode
    obtain ⟨modified, rfl⟩ := shape
    rw [beforeEq] at beforeInTarget
    have noSourceLink := fold_instruction_ignores_link (f := lowered.edit.updated)
      (base := lowered.edit.referenceBase) (entry := lowered.code.original.entry.params.val)
      (link := CoreToFullSsa.programLink (funIndex := none) output) (.inl writes)
    have noTargetLink := fold_instruction_ignores_link (f := lowered.edit.updated)
      (base := lowered.edit.referenceBase) (entry := lowered.code.original.entry.params.val)
      (link := CoreToFullSsa.programLink (funIndex := none) output) targetWrites
    rw [noSourceLink] at beforeInTarget
    rw [noTargetLink] at targetCode
    change execPrim runtime state modified = exec runtime target state moved
    rw [beforeEq]
    cases (coreLowering% fold_rewrite) edited with
    | edge guard =>
      have nonfailure := safe body beforeEq guard
      cases guard <;>
        exact arithmetic_unreachable_failure runtime state beforeInTarget targetCode nonfailure
    | constant dst fact definition stored materialized =>
      obtain ⟨value, constantValue, translated⟩ :=
        (coreLowering% constant_translation) materialized targetCode
      obtain ⟨args, read, eval⟩ := singleton body dst fact value beforeEq definition stored materialized constantValue
      obtain ⟨original, shape, output⟩ := fold_destination_lowering definition beforeInTarget
      cases Block.prim.inj shape
      cases Block.prim.inj translated
      exact materialize_primitive_value read eval output


/-- Materialization, overflow removal and builtin inlining preserve the
source destination slots in their original order. -/
theorem FoldedInstruction.destinations {atoms : Slice String} {facts : opt.facts.Facts}
    {fi : Usize} {f : ssa.SsaFunction} {old new : ssa.SsaInstr}
    (folded : FoldedInstruction atoms facts fi f old new) :
    Gvn.verifierDestinations old = Gvn.verifierDestinations new := by
  have singleton {opcode : ssa.SsaInstr} {dst : ssa.ValId} (found : foldDestination opcode = some dst) :
      Gvn.verifierDestinations opcode = [dst] := by
    cases opcode <;> simp_all [foldDestination, Gvn.verifierDestinations]
  obtain ⟨intrinsic, replacement, inlined, rewritten, made⟩ := folded
  have oldSlots : Gvn.verifierDestinations old = Gvn.verifierDestinations (intrinsic.getD old) := by
    cases intrinsic with
    | none => rfl
    | some next =>
      obtain ⟨dst, m, n, args, fail, builtin, results, rfl, _, stored, rfl⟩ := inline_bif_shape inlined
      exact stored.symm
  rw [oldSlots, made]
  cases replacement with
  | none => rfl
  | some next =>
    obtain ⟨dst, found, defined | ⟨fact, constant⟩⟩ := fold_result_destination rewritten
    · exact (singleton found).trans (singleton defined).symm
    · rw [singleton found]
      cases next <;> simp only [ConstantFromFact, Option.getD_some, Gvn.verifierDestinations] at constant ⊢
      all_goals rw [constant.1]

end BeamcProofs.Opt.FullPassSound.Fold
