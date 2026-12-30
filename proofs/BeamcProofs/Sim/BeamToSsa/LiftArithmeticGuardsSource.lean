import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsFixture
import BeamcProofs.Sim.BeamToSsa.LiftClosureTrace
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Spec FullMachine BeamcCore.Opt BeamcCore.Lift

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 600000

-- `cbv` must not decide `intFits` on a symbolic integer: its bound is `2 ^ 4194240`.
attribute [local cbv_opaque] intFits

def linkage : Frontend.Linkage := ⟨atoms.val, ClosureCall.linkage.builtin, fun _ => none, fun _ => 0⟩

private theorem source_some (table : ssa.atoms.AtomTable) :
    (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).isSome = true := by
  with_unfolding_all rfl

def decoded (table : ssa.atoms.AtomTable) : LiftGuard.SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals).get
    (source_some table)

theorem source_projected (table : ssa.atoms.AtomTable) :
    LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) :=
  (Option.some_get (source_some table)).symm

theorem source_entry (table : ssa.atoms.AtomTable) : (decoded table).1.tables.exports 31 32 2 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule (ClosureCall.literals 0)).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 2) (m := beamModule) (mc := moduleContext)
    (source_projected table) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 2) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceAdd : FullBeam.Instr := .exec .add [.reg 0, .reg 1] [2]
def sourceSub : FullBeam.Instr := .exec .sub [.reg 0, .reg 1] [3]
def sourceMul : FullBeam.Instr := .exec .mul [.reg 0, .reg 1] [4]
def sourceLt : FullBeam.Instr := .exec (.requireComparison .lt atoms.val) [.reg 0, .lit (.int 0)] [] (some 9)
def sourceGe : FullBeam.Instr := .exec (.requireComparison .ge atoms.val) [.reg 1, .lit (.int 0)] [] (some 13)
def sourceEq : FullBeam.Instr := .exec .requireExact [.reg 0, .lit (.int 0)] [] (some 17)

private def referenceRows : Array FullBeam.Instr :=
  let info := FullBeam.Instr.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)
  let ret := FullBeam.Instr.ret (.reg 0)
  let move := fun reg => FullBeam.Instr.exec .move [.reg reg] [0]
  #[.jump 1, info, .jump 3, sourceAdd, sourceSub, sourceMul, sourceLt, move 2, ret,
    .jump 10, sourceGe, move 3, ret, .jump 14, sourceEq, move 2, ret, .jump 18, move 4, ret, .jump 21]

private def sourceRows : Array LiftGuard.SourceInstruction := referenceRows.map .reference

private def sourceCode : LiftGuard.SourceProgram → Array LiftGuard.SourceInstruction
  | .reference p => (p.code 31).map .reference
  | .extended _ code => code 31

private theorem projected_rows (table : ssa.atoms.AtomTable) : sourceCode (decoded table).1 = sourceRows := by
  with_unfolding_all rfl

private theorem source_fetch (table : ssa.atoms.AtomTable) (pc : Nat) :
    (decoded table).1.fetch ⟨31, pc⟩ = sourceRows[pc]? := by
  rw [← projected_rows table]
  generalize (decoded table).1 = p
  cases p <;> simp [LiftGuard.SourceProgram.fetch, sourceCode]

theorem source_sites (table : ssa.atoms.AtomTable) :
    (decoded table).1.fetch ⟨31, 3⟩ = some (.reference sourceAdd) ∧
    (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourceSub) ∧
    (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourceMul) ∧
    (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceLt) ∧
    (decoded table).1.fetch ⟨31, 10⟩ = some (.reference sourceGe) ∧
    (decoded table).1.fetch ⟨31, 14⟩ = some (.reference sourceEq) := by
  with_unfolding_all
    exact ⟨source_fetch table 3, source_fetch table 4, source_fetch table 5, source_fetch table 6,
      source_fetch table 10, source_fetch table 14⟩

abbrev Step := State Unit → TracedStep (State Unit)
abbrev Run := Trace × Option (Final ⊕ State Unit)

def initial (pc : Nat) (left right : FullVal) : State Unit :=
  State.initial ⟨31, pc⟩ ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩ [left, right]

def returned (value : Int) : Run := ([.evReturn (.int value)], some (.inl (.returned (.int value))))

def badarith : Exception := ⟨.error, .atom atomBadarith, .nil⟩

def rejected : Run := ([.evExit badarith], some (.inl (.exited badarith)))

def NonNumeric : FullVal → Prop
  | .int _ | .floatBits _ => False
  | _ => True

theorem add_rejects (process : Process Unit) (left right : FullVal)
    (nonNumeric : NonNumeric left ∨ NonNumeric right) :
    Prim.eval ClosureCall.runtime 31 process .add [left, right] = .failed badarith process [] := by
  have bad : numberDouble left = none ∨ numberDouble right = none := by
    rcases nonNumeric with leftBad | rightBad
    · left
      cases left <;> first | rfl | cases leftBad
    · right
      cases right <;> first | rfl | cases rightBad
  have eval := Prim.eval_boxedPrim ClosureCall.runtime 31 process .add left right
  rw [mixedArithmetic_none_of_nonNumber bad] at eval
  exact eval

def negative (value : Int) : Bool := decide (value < 0)
def nonnegativeValue (value : Int) : Bool := decide (0 ≤ value)
def isZero (value : Int) : Bool := value == 0

def selected (left right : Int) : Int :=
  if negative left then left + right
  else if nonnegativeValue right then left - right
  else if isZero left then left + right
  else left * right

theorem test_lt (names : List String) (n : Int) :
    Comparison.test names (.int n) (.int 0) .lt = some (negative n) := by
  change some (compare n 0 == .lt) = _
  by_cases h : n < 0
  · simp [negative, Int.compare_eq_lt.mpr h, h]
  · have cmp : compare n 0 ≠ .lt := fun eq => h (Int.compare_eq_lt.mp eq)
    cases order : compare n 0 <;> simp_all [negative]

theorem test_ge (names : List String) (n : Int) :
    Comparison.test names (.int n) (.int 0) .ge = some (nonnegativeValue n) := by
  change some (compare n 0 != .lt) = _
  by_cases negative : n < 0
  · simp [nonnegativeValue, Int.compare_eq_lt.mpr negative, show ¬ 0 ≤ n by omega]
  · have cmp : compare n 0 ≠ .lt := fun h => negative (Int.compare_eq_lt.mp h)
    simp [nonnegativeValue, bne_iff_ne, cmp, show 0 ≤ n by omega]

theorem test_eq (n : Int) : (FullVal.int n).exactEq (.int 0) = isZero n := by rw [FullVal.exactEq, isZero]

/-- Observe the three computed results before any comparison guard chooses
a return path. The checkpoint must be a continuing state with no event. -/
def resultsView (run : Run) (slots : List Nat) : Trace × Option (Point × List (Option FullVal)) :=
  (run.1, match run.2 with
    | some (.inr state) => some (state.frame.point, slots.map state.frame.regs)
    | _ => none)

def outputs (left right : Int) : List (Option FullVal) :=
  [some (.int (left + right)), some (.int (left - right)), some (.int (left * right))]

def sourceStep (table : ssa.atoms.AtomTable) : Step := LiftGuard.sourceStep ClosureCall.runtime (decoded table).1

private def sourceTables (table : ssa.atoms.AtomTable) : FullBeam.Program := (decoded table).1.tables

section
attribute [local cbv_opaque] sourceStep sourceTables Comparison.test FullVal.exactEq negative nonnegativeValue isZero Int.add Int.sub Int.mul
attribute [local cbv_eval] test_lt test_ge test_eq

@[local cbv_eval] private theorem step_at_module (table : ssa.atoms.AtomTable)
    (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process Unit) :
    sourceStep table ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ =
    match referenceRows[pc]? with
    | none => .stuck
    | some ins => FullBeam.exec ClosureCall.runtime (sourceTables table) ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩ ins := by
  have fetch := source_fetch table pc
  simp only [sourceRows, Array.getElem?_map] at fetch
  cases row : referenceRows[pc]? with
  | some ins =>
    rw [row] at fetch
    exact LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 _ fetch
  | none =>
    rw [row] at fetch
    change (decoded table).1.fetch ⟨31, pc⟩ = none at fetch
    unfold sourceStep
    generalize (decoded table).1 = program at fetch ⊢
    cases program with
    | reference tables =>
      have absent : (tables.code 31)[pc]? = none := Option.map_eq_none_iff.mp fetch
      simp only [LiftGuard.sourceStep, FullBeam.step, State.currentModule, absent]
    | extended tables code =>
      change (code 31)[pc]? = none at fetch
      simp only [LiftGuard.sourceStep, State.currentModule, fetch]

/-- The three results are integer terms. A larger result raises `system_limit`
(`Spec.arithOutcome`), so this fixture states the returns only under this premise. -/
def ResultsFit (left right : Int) : Prop :=
  intFits (left + right) = true ∧ intFits (left - right) = true ∧ intFits (left * right) = true

private def afterArith (left right : Int) : State Unit :=
  let s := (initial 2 (.int left) (.int right)).atPc 6
  s.withRegs (((s.frame.regs.write 2 (.int (left + right))).write 3 (.int (left - right))).write
    4 (.int (left * right)))

private theorem arith_prefix (table : ssa.atoms.AtomTable) (left right : Int) (fits : ResultsFit left right)
    (fuel : Nat) :
    TracedStep.run (sourceStep table) (fuel + 4) (initial 2 (.int left) (.int right)) =
      TracedStep.run (sourceStep table) fuel (afterArith left right) := by
  obtain ⟨fitsAdd, fitsSub, fitsMul⟩ := fits
  -- `cbv` leaves the operations as `Int.add`, `Int.sub` and `Int.mul`.
  have fitsAddRaw : intFits (left.add right) = true := fitsAdd
  have fitsSubRaw : intFits (left.sub right) = true := fitsSub
  have fitsMulRaw : intFits (left.mul right) = true := fitsMul
  conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals try simp only [fitsAddRaw, fitsSubRaw, fitsMulRaw, fitsAdd, fitsSub, fitsMul, ↓reduceIte]
  all_goals try conv_lhs => cbv
  all_goals conv_rhs => cbv
  all_goals with_unfolding_all rfl

theorem source_results (table : ssa.atoms.AtomTable) (left right : Int) (fits : ResultsFit left right) :
    resultsView (TracedStep.run (sourceStep table) 4 (initial 2 (.int left) (.int right))) [2, 3, 4] =
      ([], some (⟨31, 6⟩, outputs left right)) := by
  rw [arith_prefix table left right fits 0]
  rfl

private theorem returns_lt (table : ssa.atoms.AtomTable) (left right : Int) (lt : negative left = true) :
    TracedStep.run (sourceStep table) 8 (afterArith left right) = returned (left + right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_ge (table : ssa.atoms.AtomTable) (left right : Int) (lt : negative left = false) (ge : nonnegativeValue right = true) :
    TracedStep.run (sourceStep table) 8 (afterArith left right) = returned (left - right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [ge, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_eq (table : ssa.atoms.AtomTable) (left right : Int) (lt : negative left = false) (ge : nonnegativeValue right = false) (eq : isZero left = true) :
    TracedStep.run (sourceStep table) 8 (afterArith left right) = returned (left + right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [ge, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [eq, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem returns_remaining (table : ssa.atoms.AtomTable) (left right : Int) (lt : negative left = false) (ge : nonnegativeValue right = false) (eq : isZero left = false) :
    TracedStep.run (sourceStep table) 8 (afterArith left right) = returned (left * right) := by
  conv_lhs => cbv
  simp only [lt, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [ge, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  simp only [eq, Bool.false_eq_true, ite_false, ite_true]
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem source_returns (table : ssa.atoms.AtomTable) (left right : Int) (fits : ResultsFit left right) :
    TracedStep.run (sourceStep table) 12 (initial 2 (.int left) (.int right)) = returned (selected left right) := by
  rw [arith_prefix table left right fits 8]
  cases lt : negative left with
  | true => simpa only [selected, lt, ite_true] using returns_lt table left right lt
  | false =>
    cases ge : nonnegativeValue right with
    | true => simpa only [selected, lt, ge, Bool.false_eq_true, ite_false, ite_true] using returns_ge table left right lt ge
    | false =>
      cases eq : isZero left with
      | true => simpa only [selected, lt, ge, eq, Bool.false_eq_true, ite_false, ite_true] using returns_eq table left right lt ge eq
      | false => simpa only [selected, lt, ge, eq, Bool.false_eq_true, ite_false] using returns_remaining table left right lt ge eq

theorem source_bad (table : ssa.atoms.AtomTable) (left right : FullVal)
    (nonNumeric : NonNumeric left ∨ NonNumeric right) :
    TracedStep.run (sourceStep table) 2 (initial 2 left right) = rejected := by
  let before := (initial 2 left right).atPc 3
  have fetched : (decoded table).1.fetch (initial 2 left right).frame.point =
      some (.reference (.jump 3)) := (source_fetch table 2).trans (by with_unfolding_all rfl)
  have jump : sourceStep table (initial 2 left right) = .next [] before :=
    LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 _ fetched
  have fault : sourceStep table before = .done [.evExit badarith] (.exited badarith) := by
    have atAdd : (decoded table).1.fetch before.frame.point = some (.reference sourceAdd) :=
      (source_fetch table 3).trans (by with_unfolding_all rfl)
    rw [sourceStep, LiftGuard.source_fetch_reference ClosureCall.runtime (decoded table).1 before atAdd]
    have read : ([.reg 0, .reg 1] : List FullBeam.Src).mapM
        (FullBeam.Src.read before.frame.regs) = some [left, right] := rfl
    have moduleId : before.currentModule = 31 := rfl
    simp only [sourceAdd, FullBeam.exec, read, moduleId, add_rejects before.process left right nonNumeric]
    simp [before, initial, State.initial, State.atPc, State.raise, unwind, TracedStep.prepend]
  simp only [TracedStep.run, jump, fault, List.nil_append, rejected]

end

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
