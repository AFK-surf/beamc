import BeamcProofs.Spec.FullSsaSpec

/-! # A program that calls no closure steps the same whatever its closure table

`FUNINDEX-TOP` (D review): with the FunT index table, the reference translation's closure table
(`Program.funs`) is the FunT's; without it, it is empty. The only row that reads `funs` is a closure
call (`callClosure`, directly or as a `caughtCall`); `makeFun` builds the value without reading it.
So on code with no closure call, two programs that agree on code and exports step alike
(`step_funs_irrelevant`). -/

namespace BeamcProofs.Spec.FullSsa

open FullMachine

/-- A row that reads the closure table: a closure call, plain or caught. -/
def Block.callsClosure : Block → Bool
  | .control (.callClosure ..) => true
  | .ext (.caughtCall (.callClosure ..) _) => true
  | _ => false

/-- No row of the program reads its closure table. -/
def Program.NoClosureCall (p : Program) : Prop :=
  ∀ (m pc : Nat) (block : Block), (p.blocks m)[pc]? = some block → block.callsClosure = false

/-- A control row other than a closure call reads only the export table. -/
theorem execTerm_funs_irrelevant {World : Type} (runtime : Runtime World) {p q : Program}
    (s : State World) {term : Term} (notClosure : ∀ f args mode, term ≠ .callClosure f args mode)
    (exports : p.exports = q.exports) :
    execTerm runtime p s term = execTerm runtime q s term := by
  cases term
  case callClosure f args mode => exact absurd rfl (notClosure f args mode)
  all_goals simp only [execTerm, exports]

/-- **One step**: two programs with the same code and exports step alike from a row that is not a
closure call. -/
theorem exec_funs_irrelevant {World : Type} (runtime : Runtime World) {p q : Program}
    (s : State World) {block : Block} (notClosure : block.callsClosure = false)
    (exports : p.exports = q.exports) :
    exec runtime p s block = exec runtime q s block := by
  cases block with
  | prim body => rfl
  | control term =>
    simp only [exec]
    apply execTerm_funs_irrelevant runtime s _ exports
    rintro f args mode rfl
    simp [Block.callsClosure] at notClosure
  | ext body =>
    simp only [exec]
    cases body
    case caughtCall call handler =>
      simp only [execExt]
      rw [execTerm_funs_irrelevant runtime _ (term := call) ?_ exports]
      rintro f args mode rfl
      simp [Block.callsClosure] at notClosure
    all_goals simp only [execExt]

/-- **`step_funs_irrelevant`** (`FUNINDEX-TOP`): a program with no closure call steps as any program
with the same code and exports, whatever their closure tables. -/
theorem step_funs_irrelevant {World : Type} (runtime : Runtime World) {p q : Program}
    (noCall : p.NoClosureCall) (blocks : p.blocks = q.blocks) (exports : p.exports = q.exports) :
    step runtime p = step runtime q := by
  unfold Program.NoClosureCall at noCall
  funext s
  unfold step
  rw [← blocks]
  cases h : (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => rfl
  | some block => exact exec_funs_irrelevant runtime s (noCall _ _ _ h) exports

/-- Programs that differ only in their closure tables have the same code. -/
theorem noClosureCall_congr {p q : Program} (blocks : p.blocks = q.blocks) :
    p.NoClosureCall ↔ q.NoClosureCall := by
  simp only [Program.NoClosureCall, blocks]

end BeamcProofs.Spec.FullSsa
