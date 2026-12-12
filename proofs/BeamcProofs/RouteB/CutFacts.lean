import BeamcProofs.Opt.Extracted.FactStackRuntime
import BeamcProofs.RouteB.CutValExpr

/-!
# Route B cut invariants (G4): facts a certificate may assume

A cut certificate lists facts of `f` values (`CutInv.facts : Vec<(u32, ValFact)>`) that the
symbolic check may use. `validate_cut` accepts `(u, fact)` only when `fact` equals the row
`opt.facts.check` computes for `u` in the stage input (`facts.vals`). `fact_assume` shows that
row holds of `f`'s value at every reachable state where the value is in scope: it is
`runtime_program_facts`, the soundness of the program-wide checker that Fold's production
branch uses, read at one state. Its one semantic premise is the whole `RuntimeReplayInputs` (as
on the production branch). `fixnum_of_fact` / `float_of_fact` / `tupleField_of_fact` read the
shapes the consumers need, and `unbox*_fail_unreachable` discharge `PathEnd::Infeasible`.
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

/-! ## What a certificate fact gives

`CutInv.facts` lists `(u, fact)` with `fact` exactly `f`'s checker row for `u` (`validate_cut`
compares them for equality, `cut.rs` at `f65ade95`), so `fact_assume` gives `gamma fact` of
`u`'s value. The consumers need three shapes: a fixnum `SmallInt lo hi` within
`fixMin ≤ lo`, `hi ≤ fixMax`; `Float`; `Tuple n` with `n > k` for `TupleField(u, k)`. `u`'s value
is a term (its type is `Term`, `RegsTyped`): `factValue` also maps raw `I64` / `F64` registers
to `int` / `float`, which the `term` premises exclude. -/

/-- A fixnum row on a term: the term is an integer in the fixnum range. -/
theorem fixnum_of_fact {lo hi : I64} {w : FullVal} (holds : gamma (.SmallInt lo hi) (factValue w))
    (lo' : fixMin ≤ lo.val) (hi' : hi.val ≤ fixMax) (term : ∀ x, w ≠ .i64 x) :
    ∃ n, w = .int n ∧ fixMin ≤ n ∧ n ≤ fixMax := by
  cases w <;> simp only [factValue, gamma] at holds
  case int n => exact ⟨n, rfl, by omega, by omega⟩
  case i64 x => exact absurd rfl (term x)
  case bool b => cases b <;> simp only [factValue, gamma] at holds

/-- A `Float` row on a term: the term is a float. -/
theorem float_of_fact {w : FullVal} (holds : gamma .Float (factValue w)) (term : ∀ b, w ≠ .f64 b) :
    ∃ b, w = .floatBits b := by
  cases w <;> simp only [factValue, gamma] at holds
  case floatBits b => exact ⟨b, rfl⟩
  case f64 b => exact absurd rfl (term b)
  case bool b => cases b <;> simp only [factValue, gamma] at holds

/-- A `Tuple n` row with `k < n`: the value is a tuple whose field `k` exists. -/
theorem tupleField_of_fact {n : U32} {k : Nat} {w : FullVal} (holds : gamma (.Tuple n) (factValue w))
    (field : k < n.val) : ∃ es : List FullVal, w = .tuple es ∧ es.length = n.val ∧ (es[k]?).isSome := by
  cases w <;> simp only [factValue, gamma] at holds
  case tuple es => exact ⟨es, rfl, holds, by simp [holds, field]⟩
  case bool b => cases b <;> simp only [factValue, gamma] at holds

/-! ## `PathEnd::Infeasible`: an unbox's failure arm is unreachable

`unbox` gives `UnboxI64 { src, fail }` / `FloatUnbox` a failure edge to `Unreachable`; a `g`
path ending on that arm is certified `Infeasible` (`REJECT_INFEASIBLE = 25` otherwise). The
failing row's source is `f`'s value `u` at the start cut, whose fact the certificate carries
(`fact_assume`), so the row cannot fail. -/

theorem unboxI64_fail_unreachable (runtime : Runtime World) (caller : Nat) (process : Process World)
    {lo hi : I64} {w : FullVal} (holds : gamma (.SmallInt lo hi) (factValue w))
    (lo' : fixMin ≤ lo.val) (hi' : hi.val ≤ fixMax) (term : ∀ x, w ≠ .i64 x) :
    ∀ exc next events, Prim.eval runtime caller process .unboxI64 [w] ≠ .failed exc next events := by
  intro exc next events failed
  obtain ⟨n, rfl, nlo, nhi⟩ := fixnum_of_fact holds lo' hi' term
  have := unboxI64_step runtime caller process (c := ⟨fun _ => some (.int n), fun _ => none, []⟩)
    (v := 0) rfl
  simp only [ValExpr.denote, Option.bind_eq_bind, Option.bind_some, unboxI64Val,
    if_pos (And.intro nlo nhi)] at this
  rw [this] at failed; cases failed

theorem unboxF64_fail_unreachable (runtime : Runtime World) (caller : Nat) (process : Process World)
    {w : FullVal} (holds : gamma .Float (factValue w)) (term : ∀ b, w ≠ .f64 b) :
    ∀ exc next events, Prim.eval runtime caller process .floatUnbox [w] ≠ .failed exc next events := by
  intro exc next events failed
  obtain ⟨b, rfl⟩ := float_of_fact holds term
  rw [(unboxF64_step runtime caller process (c := ⟨fun _ => some (.floatBits b), fun _ => none, []⟩)
    (v := 0) rfl).2] at failed
  cases failed

end BeamcProofs.RouteB.Cut
