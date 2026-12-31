import BeamcProofs.Opt.FullPassSound.Fold.BranchPrune
import BeamcProofs.Opt.FullPassSound.Fold.LocalRewrite

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

private theorem prune_jump {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {target : U32} {args : alloc.vec.Vec ssa.ValId}
    {result : Option ssa.SsaTerm}
    (run : opt.fold.prune_term f defs vals (.Jump target args) = ok result) : result = none := by
  simp only [opt.fold.prune_term, opt.ir.term_arms] at run
  rw [bind_eq_ok] at run
  obtain ⟨arms, push, run⟩ := run
  have contents := push_ok _ _ _ push
  have size : arms.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    change arms.val.length = 1
    rw [contents]
    rfl
  simp only [size, ite_eq_left (show (1#usize : Usize) < 2#usize by decide)] at run
  exact (Result.ok_injective run).symm

/-- An actually taken branch arm is feasible under the actual Fold facts.
The read is in the same register file used to execute the relocated code. -/
def BranchFeasible (staged : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (facts : Slice witness.ValFact) (entry : List ssa.ValId) (registers : RegFile)
    (old : ssa.SsaTerm) : Prop :=
  ∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
    old = .Branch cond yes ys no ns →
    ∃ value : Bool,
      (operand entry cond).read registers = some (.bool value) ∧
      ∀ r, opt.facts.refine_arm staged defs facts old
        (if value then opt.ir.ARM_THEN else opt.ir.ARM_ELSE) = ok r → r.feasible = true

theorem lower_reference_branch {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {resolve : ssa.FuncId → Option Nat} {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId}
    {actual : Term}
    (lowered : CoreToFullSsa.term f base entry resolve (.Branch cond yes ys no ns) link = some actual) :
    ∃ left right,
      CoreToFullSsa.edge f base entry yes ys.val = some left ∧
      CoreToFullSsa.edge f base entry no ns.val = some right ∧
      actual = .condBr (operand entry cond) left right := by
  simp only [CoreToFullSsa.term] at lowered
  generalize left : CoreToFullSsa.edge f base entry yes ys.val = leftEdge at lowered
  cases leftEdge with
  | none => cases lowered
  | some first =>
    change (do
      let next ← CoreToFullSsa.edge f base entry no ns.val
      some (Term.condBr (operand entry cond) first next)) = some actual at lowered
    generalize right : CoreToFullSsa.edge f base entry no ns.val = rightEdge at lowered
    cases rightEdge with
    | none => cases lowered
    | some second => exact ⟨first, second, rfl, rfl, (Option.some.inj lowered).symm⟩

/-- On the lowered reference code, the production branch pruning executes
the same chosen edge and charges the same reductions. -/
theorem LinkedFold.pruned_step (lowered : LinkedFold run source target)
    {runtime : Runtime World} {compared : State World} {staged : ssa.SsaFunction}
    {values : Slice witness.ValFact} {old : ssa.SsaTerm} {pruned : Option ssa.SsaTerm} {before after : Term}
    (runPrune : opt.fold.prune_term staged run.definitions.deref values old = ok pruned)
    (branch : pruned ≠ none → BranchFeasible staged run.definitions.deref values lowered.code.original.entry.params.val
      compared.frame.regs old)
    (sourceCode : CoreToFullSsa.term lowered.edit.original lowered.edit.referenceBase
      lowered.code.original.entry.params.val (fun _ => none) old (CoreToFullSsa.programLink (funIndex := none) input) = some before)
    (targetCode : CoreToFullSsa.term lowered.edit.updated lowered.edit.referenceBase
      lowered.code.original.entry.params.val (fun _ => none) (pruned.getD old)
      (CoreToFullSsa.programLink (funIndex := none) output) = some after) :
    exec runtime target compared (.control after) =
      exec runtime target compared (rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val)
        id (.control before)) := by
  have unchanged (noPrune : pruned = none) :
      exec runtime target compared (.control after) =
        exec runtime target compared (rewriteBlock (lowered.edit.pcLayout lowered.edit.original.mod_atom.val)
          id (.control before)) := by
    subst pruned
    rw [lowered.unchanged_terminator sourceCode targetCode]
  cases old <;> try (exact unchanged (by simpa [opt.fold.prune_term, opt.ir.term_arms] using runPrune.symm))
  case Jump destination args => exact unchanged (prune_jump runPrune)
  case Switch => cases sourceCode
  case Branch condition yes ys no ns =>
    cases prune_branch runPrune with
    | unchanged => exact unchanged rfl
    | zero positive negative impossibleYes impossibleNo =>
      obtain ⟨value, _, feasible⟩ := branch (by intro absent; cases absent) rfl
      cases value
      · have holds := feasible _ negative
        rw [impossibleNo] at holds
        cases holds
      · have holds := feasible _ positive
        rw [impossibleYes] at holds
        cases holds
    | one selected positive negative canYes canNo =>
      obtain ⟨value, read, feasible⟩ := branch (by intro absent; cases absent) rfl
      have equal : value = selected := by
        cases value <;> cases selected <;> try rfl
        · have holds := feasible _ negative
          rw [canNo] at holds
          cases holds
        · have holds := feasible _ positive
          rw [canYes] at holds
          cases holds
      rw [← equal] at targetCode
      have moved := lowered.relocation.terminator lowered.code.original.entry.params.val
        (.Branch condition yes ys no ns)
      rw [sourceCode, Option.map_some, Option.map_some] at moved
      cases translated : CoreToFullSsa.term lowered.edit.updated lowered.edit.referenceBase
        lowered.code.original.entry.params.val (fun _ => none) (.Branch condition yes ys no ns)
        (CoreToFullSsa.programLink (funIndex := none) output) with
      | none =>
        rw [translated] at moved
        cases moved
      | some candidate =>
        rw [translated, Option.map_some] at moved
        have equation := Option.some.inj moved
        obtain ⟨yesEdge, noEdge, yesCode, noCode, rfl⟩ := lower_reference_branch translated
        rw [← equation]
        have collapsed := collapse_reference_branch (runtime := runtime) (p := target)
          (yes := yesEdge) (no := noEdge) read
        cases value
        · simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, CoreToFullSsa.term, noCode] at targetCode
          obtain rfl := (Option.some.inj targetCode).symm
          exact collapsed
        · simp only [Option.getD_some, ite_true, CoreToFullSsa.term, yesCode] at targetCode
          obtain rfl := (Option.some.inj targetCode).symm
          exact collapsed

end BeamcProofs.Opt.FullPassSound.Fold
