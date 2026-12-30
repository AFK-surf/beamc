import BeamcProofs.Opt.Extracted.FactStaticReplay
import BeamcProofs.Opt.FullPassSound.Fold.BuiltinReturns

/-!
# `NO-APPLY-FACT-NOT-THREADED`, optimizer half: callees not apply from the export names (G7)

`CalleesNotApply runtime p` (no linked export of `p` is `erlang:apply/2,3` to the runtime) holds
for every runtime whose atom table is `names` once no export of `p` is *named*
`erlang:apply/2,3` in `names` (`CalleesNotApply.of_names`, through `Runtime.isApply_false_of_names`).
Under the inline-BIF contract `BuiltinReturns atoms` (`runtime.atomNames = atoms`) this gives the
optimizer stages' `ContractCalleesNotApply` from a fact about the program alone
(`ContractCalleesNotApply.of_names`): the lifter's `visible_exports` drops a program's own
`erlang:apply/2,3` export (#1649, `core_exports_not_shadowed`).
-/

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcProofs.Spec

/-- No export of `p` is named `erlang:apply/2,3` in the atom table `names`. -/
def ExportsNotApplyNamed (names : List String) (p : ssa.SsaProgram) : Prop :=
  ∀ e ∈ p.exports.val,
    ¬ (names[e.1.val]? = some "erlang" ∧ names[e.2.1.val]? = some "apply" ∧
      (e.2.2.1.val = 2 ∨ e.2.2.1.val = 3))

theorem CalleesNotApply.of_names {World : Type} {runtime : Runtime World} {names : List String}
    (agree : runtime.atomNames = names) {core : ssa.SsaProgram}
    (off : ExportsNotApplyNamed names core) : CalleesNotApply runtime core := by
  intro m n k id found
  rw [Extracted.CoreToFullSsa.programLink_exportId] at found
  obtain ⟨e, member, hit⟩ := List.exists_of_findSome?_eq_some found
  by_cases hm : e.1.val = m ∧ e.2.1.val = n ∧ e.2.2.1.val = k
  · obtain ⟨rfl, rfl, rfl⟩ := hm
    exact Runtime.isApply_false_of_names agree (off e member)
  · simp [hm] at hit

/-- **The optimizer stages' callee premise** under the inline-BIF contract, from the export
names alone. -/
theorem ContractCalleesNotApply.of_names {atoms : Slice String} {p : ssa.SsaProgram}
    (off : ExportsNotApplyNamed atoms.val p) :
    ContractCalleesNotApply (BuiltinReturns atoms) p :=
  fun _ contract => CalleesNotApply.of_names contract off

/-- The callee premise under the contract "the runtime's atom table is `names`" (a stage that
only knows the linked program's atom table). -/
theorem ContractCalleesNotApply.of_atomNames {names : List String} {p : ssa.SsaProgram}
    (off : ExportsNotApplyNamed names p) :
    ContractCalleesNotApply (fun runtime => runtime.atomNames = names) p :=
  fun _ agree => CalleesNotApply.of_names agree off

/-! ## One fact on the optimizer input, carried through the passes

The optimizer passes never add an export name: each pass output's exports are, name by name,
exports of its input (`ExportsWithin`; a relocating pass changes only the `FuncId`). So the
callee premise of every intermediate program follows from one fact on the optimizer's input,
`ExportsNotApplyUnder contract p`. -/

/-- Every export of `q` has the module, function and arity of an export of `p`. -/
def ExportsWithin (q p : ssa.SsaProgram) : Prop :=
  ∀ e ∈ q.exports.val, ∃ e' ∈ p.exports.val, e'.1 = e.1 ∧ e'.2.1 = e.2.1 ∧ e'.2.2.1 = e.2.2.1

theorem ExportsWithin.refl (p : ssa.SsaProgram) : ExportsWithin p p :=
  fun e member => ⟨e, member, rfl, rfl, rfl⟩

theorem ExportsWithin.trans {r q p : ssa.SsaProgram} (rq : ExportsWithin r q)
    (qp : ExportsWithin q p) : ExportsWithin r p := by
  intro e member
  obtain ⟨e', member', h1, h2, h3⟩ := rq e member
  obtain ⟨e'', member'', g1, g2, g3⟩ := qp e' member'
  exact ⟨e'', member'', g1.trans h1, g2.trans h2, g3.trans h3⟩

theorem ExportsWithin.of_eq {q p : ssa.SsaProgram} (same : q.exports = p.exports) :
    ExportsWithin q p := by
  intro e member
  rw [same] at member
  exact ⟨e, member, rfl, rfl, rfl⟩

/-- A pass that rewrote only the function vector. -/
theorem ExportsWithin.of_functions {q p : ssa.SsaProgram}
    (hmeta : q = { p with functions := q.functions }) : ExportsWithin q p :=
  .of_eq (by rw [hmeta])

/-- **The callee fact on one program** (`NO-APPLY-FACT-NOT-THREADED`, optimizer half): under the
pass contract, no export of `p` is named `erlang:apply/2,3` in the runtime's atom table. The
optimizer stages read it on their own inputs through `ExportsWithin`. -/
def ExportsNotApplyUnder (contract : ProgramPassContract) (p : ssa.SsaProgram) : Prop :=
  ∀ {World : Type} (runtime : Runtime World), contract runtime →
    ExportsNotApplyNamed runtime.atomNames p

theorem ExportsNotApplyUnder.callees {contract : ProgramPassContract} {p : ssa.SsaProgram}
    (off : ExportsNotApplyUnder contract p) : ContractCalleesNotApply contract p :=
  fun runtime valid => CalleesNotApply.of_names rfl (off runtime valid)

theorem ExportsNotApplyUnder.within {contract : ProgramPassContract} {p q : ssa.SsaProgram}
    (off : ExportsNotApplyUnder contract p) (kept : ExportsWithin q p) :
    ExportsNotApplyUnder contract q := by
  intro World runtime valid e member named
  obtain ⟨e', member', h1, h2, h3⟩ := kept e member
  rw [← h1, ← h2, ← h3] at named
  exact off runtime valid e' member' named

/-- Under the inline-BIF contract the fact is about the program and its atom table alone. -/
theorem ExportsNotApplyUnder.of_names {atoms : Slice String} {p : ssa.SsaProgram}
    (off : ExportsNotApplyNamed atoms.val p) : ExportsNotApplyUnder (BuiltinReturns atoms) p := by
  intro World runtime agree
  have agree : runtime.atomNames = atoms.val := agree
  rw [agree]
  exact off

/-- A program whose exports all have arity other than 2 and 3 meets it under every contract. -/
theorem ExportsNotApplyUnder.of_arity {contract : ProgramPassContract} {p : ssa.SsaProgram}
    (off : ∀ e ∈ p.exports.val, e.2.2.1.val ≠ 2 ∧ e.2.2.1.val ≠ 3) :
    ExportsNotApplyUnder contract p := by
  intro World runtime _ e member named
  obtain ⟨two, three⟩ := off e member
  rcases named.2.2 with h | h
  · exact two h
  · exact three h

end BeamcProofs.Opt.FullPassSound.Fold
