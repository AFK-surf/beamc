import BeamcProofs.Opt.Extracted.FactStackRuntime

/-!
# Route B cut invariants (G4): facts a certificate may assume

A cut certificate lists facts of `f` values (`CutInv.facts`) that the symbolic check may use
(`opt_verify::cut::Fact`). Each is checked against the row `opt.facts.check` computes for that
value in the stage input (`facts.vals`): `validate_cut` accepts `(v, kind, arg)` only when
`factAdmits (row of v) kind arg`. `fact_assume` shows the row's fact holds of `f`'s value at
every reachable state where the value is in scope: it is `runtime_program_facts`, the
soundness of the program-wide checker that Fold's production branch uses, read at one state.
Its one semantic premise is the whole `RuntimeReplayInputs` (as on the production branch);
`cert_fact_holds` then turns the row's fact into the certificate's.

`factValue` maps the raw `I64` / `F64` registers to the same classes as the boxed terms, so a
fact says nothing about the representation: a consumer that unboxes reads the shape from the
cut relation (`σF v = some (.int n)`), and `fixnum_of_int` gives the range.
-/

namespace BeamcProofs.RouteB.Cut

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (ProgramReachable)
open BeamcProofs.Opt.FullPassSound.Fold
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted
open CoreToFullSsa (operand)
open FactsProofs (gamma)

/-- The row of `f`'s value `id` in the checker table holds at every reachable state of `f`'s
reference code where `id` is in scope. -/
theorem fact_assume {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {external : Exports} {program : Program} {runtime : Runtime World}
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts)
    (built : CoreToFullSsa.program p external = some program)
    (closed : FoldExternalEntries p external)
    (inputs : FactSoundness.RuntimeReplayInputs p w facts runtime program)
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    (found : p.functions.val[fi.val]? = some f)
    (placed : InstalledCodePlacement p f base) (resolver : code.resolve = fun _ => none)
    (link : code.link = CoreToFullSsa.programLink p)
    {table : alloc.vec.Vec witness.ValFact} (row : facts.vals.val[fi.val]? = some table)
    {id : ssa.ValId} {fact : witness.ValFact} (listed : table.val[id.val]? = some fact)
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (reached : ProgramReachable runtime program state)
    (run : ReachableReferenceRun code.cfg runtime program initial args callers state)
    (scope : ReferenceValueInScope code id state.frame.point.pc)
    {value : FullVal} (read : (operand code.entry.params.val id).read state.frame.regs = some value) :
    gamma fact (factValue value) :=
  (FactSoundness.runtime_program_facts bounds structural checked built closed inputs found placed
    resolver link).2 row listed ⟨rfl, id, initial, args, callers, state, rfl, reached, run, scope, read⟩

/-- `opt_verify::cut::FACT_FIXNUM`: the value is an integer in the fixnum range. -/
def FACT_FIXNUM : Nat := 1
/-- `opt_verify::cut::FACT_TUPLE_ARITY`: the value is a tuple of arity `arg`. -/
def FACT_TUPLE_ARITY : Nat := 2

/-- What a certificate fact `(kind, arg)` claims of a value. -/
def FactHolds (kind arg : Nat) (value : FullVal) : Prop :=
  if kind = FACT_FIXNUM then ∃ n, factValue value = .int n ∧ fixMin ≤ n ∧ n ≤ fixMax
  else if kind = FACT_TUPLE_ARITY then ∃ es : List FullVal, value = .tuple es ∧ es.length = arg
  else False

/-- The check `validate_cut` makes of a certificate fact against the checker's row. -/
def factAdmits (row : witness.ValFact) (kind arg : Nat) : Bool :=
  match row with
  | .SmallInt lo hi => kind == FACT_FIXNUM && decide (fixMin ≤ lo.val) && decide (hi.val ≤ fixMax)
  | .Tuple n => kind == FACT_TUPLE_ARITY && n.val == arg
  | _ => false

theorem cert_fact_holds {row : witness.ValFact} {kind arg : Nat} {value : FullVal}
    (admits : factAdmits row kind arg = true) (holds : gamma row (factValue value)) :
    FactHolds kind arg value := by
  cases row with
  | SmallInt lo hi =>
    simp only [factAdmits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
    obtain ⟨⟨rfl, lo'⟩, hi'⟩ := admits
    simp only [FactHolds]
    cases h : factValue value with
    | int z =>
      rw [h] at holds
      exact ⟨z, rfl, by simp only [gamma] at holds; omega, by simp only [gamma] at holds; omega⟩
    | _ => rw [h] at holds; simp only [gamma] at holds
  | Tuple n =>
    simp only [factAdmits, Bool.and_eq_true, beq_iff_eq] at admits
    obtain ⟨rfl, rfl⟩ := admits
    simp only [FactHolds, FACT_TUPLE_ARITY, FACT_FIXNUM, if_neg (by decide : ¬ (2 : Nat) = 1),
      if_pos rfl]
    cases value with
    | tuple es => exact ⟨es, rfl, by simpa only [factValue, gamma] using holds⟩
    | i64 x => simp only [factValue, gamma] at holds
    | f64 b => simp only [factValue, gamma] at holds
    | bool b => cases b <;> simp only [factValue, gamma] at holds
    | _ => simp only [factValue, gamma] at holds
  | _ => revert admits; simp [factAdmits]

/-- A fixnum fact on an integer term bounds the integer. -/
theorem fixnum_of_int {arg : Nat} {n : Int} (holds : FactHolds FACT_FIXNUM arg (.int n)) :
    fixMin ≤ n ∧ n ≤ fixMax := by
  simp only [FactHolds, if_pos rfl, factValue, FactsProofs.V.int.injEq] at holds
  obtain ⟨_, rfl, lo, hi⟩ := holds
  exact ⟨lo, hi⟩

end BeamcProofs.RouteB.Cut
