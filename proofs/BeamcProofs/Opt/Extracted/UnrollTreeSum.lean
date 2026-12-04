import BeamcProofs.Opt.Extracted.UnrollSimulation
import BeamcProofs.Opt.Extracted.SpecLoopSimulation

namespace BeamcProofs.Opt.Extracted.UnrollTreeSum

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val push_ok spec_iff_ok vidx_ok)
open BeamcProofs.Spec FullSsa FullMachine
open UnrollEmission

structure Addition where
  dst : ssa.ValId
  lhs : ssa.ValId
  rhs : ssa.ValId

def Addition.instr (exit : Option ssa.BlockId) (a : Addition) : ssa.SsaInstr :=
  .Add a.dst a.lhs a.rhs exit

def Addition.holds (value : ssa.ValId → Int) (a : Addition) : Prop :=
  value a.dst = value a.lhs + value a.rhs

def total (value : ssa.ValId → Int) (ids : List ssa.ValId) : Int :=
  (ids.map value).sum

/-- The live frontier consists of the completed pairs and the unconsumed
part of the previous level, in emission order. -/
private def LevelProgress (exit : Option ssa.BlockId) (original : Code) (level : Values)
    (current : Code) (next : Values) (cursor : Usize) : Prop :=
  ∃ adds : List Addition, current.val = original.val ++ adds.map (Addition.instr exit) ∧
    ∀ value, (∀ a ∈ adds, a.holds value) →
      total value (next.val ++ level.val.drop cursor.val) = total value level.val

private theorem level_progress {f g : ssa.SsaFunction} {original current : Code}
    {exit : Option ssa.BlockId} {level next : Values} {cursor : Usize} {capacity : Usize}
    (run : opt.spec.tree_sum_loop0_loop0 f original exit level
        (alloc.vec.Vec.with_capacity _ capacity) 0#usize = ok (g, current, next, cursor)) :
    LevelProgress exit original level current next cursor ∧ level.val.length ≤ cursor.val + 1 := by
  unfold opt.spec.tree_sum_loop0_loop0 at run
  refine loop_partial _
    (fun (_, code, pending, k) => LevelProgress exit original level code pending k)
    (fun (_, code, pending, k) => LevelProgress exit original level code pending k ∧
      level.val.length ≤ k.val + 1) ?_ _ ?_ _ run
  · rintro ⟨fn, code, pending, k⟩ prior
    constructor
    · rintro ⟨fn', code', pending', k'⟩ stop
      simp only [opt.spec.tree_sum_loop0_loop0.body] at stop
      obtain ⟨j, incremented, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i endOfPairs
        cases Result.ok_injective stop
        refine ⟨prior, ?_⟩
        rw [← add1_ok _ _ incremented]
        exact Nat.le_of_not_gt endOfPairs
    · rintro ⟨fn', code', pending', k'⟩ step
      simp only [opt.spec.tree_sum_loop0_loop0.body] at step
      obtain ⟨j, incremented, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨⟨dst, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨left, leftAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨right, rightAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, added, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, extended, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        obtain ⟨leftIn, rfl⟩ := vidx_ok _ _ _ leftAt
        obtain ⟨rightIn, rfl⟩ := vidx_ok _ _ _ rightAt
        obtain ⟨old, oldCode, oldTotal⟩ := prior
        let add : Addition := ⟨dst, level.val[k.val], level.val[j.val]⟩
        refine ⟨old ++ [add], ?_, ?_⟩
        · rw [push_ok _ _ _ added, oldCode, List.map_append, List.append_assoc]
          rfl
        · intro value succeeds
          have before := oldTotal value fun a member => succeeds a (List.mem_append_left _ member)
          have computed := succeeds add (by simp)
          have nextIndex := UScalar.add_equiv k 2#usize
          rw [advanced] at nextIndex
          have jVal := add1_ok _ _ incremented
          have two := nextIndex.2.1
          change _ = k.val + 2 at two
          have frontier : level.val.drop k.val =
              level.val[k.val] :: level.val[j.val] :: level.val.drop k'.val := by
            rw [List.drop_eq_getElem_cons leftIn, ← jVal, List.drop_eq_getElem_cons rightIn]
            have last : j.val + 1 = k'.val := by omega
            rw [last]
          rw [frontier] at before
          simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at before ⊢
          rw [push_ok _ _ _ extended, List.map_append, List.sum_append]
          change value dst = value level.val[k.val] + value level.val[j.val] at computed
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, computed]
          omega
      · cases Result.ok_injective step
  · refine ⟨[], ?_, ?_⟩
    · simp
    · intro value _
      have empty : (alloc.vec.Vec.with_capacity ssa.ValId capacity).val = [] := rfl
      simp [empty]

private def SumProgress (exit : Option ssa.BlockId) (initial : Code) (inputs : Values)
    (code : Code) (level : Values) : Prop :=
  ∃ adds : List Addition, code.val = initial.val ++ adds.map (Addition.instr exit) ∧
    ∀ value, (∀ a ∈ adds, a.holds value) → total value level.val = total value inputs.val

private theorem tree_progress {f g : ssa.SsaFunction} {initial final : Code}
    {exit : Option ssa.BlockId} {inputs output : Values}
    (run : opt.spec.tree_sum_loop0 f initial exit inputs = ok (g, final, output)) :
    SumProgress exit initial inputs final output ∧ output.val.length ≤ 1 := by
  unfold opt.spec.tree_sum_loop0 at run
  refine loop_partial _ (fun (_, code, level) => SumProgress exit initial inputs code level)
    (fun (_, code, level) => SumProgress exit initial inputs code level ∧ level.val.length ≤ 1)
    ?_ _ ?_ _ run
  · rintro ⟨fn, code, level⟩ prior
    constructor
    · rintro ⟨fn', code', level'⟩ stop
      simp only [opt.spec.tree_sum_loop0.body] at stop
      split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨⟨reduced, instructions, next, k⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        change (if k < level.len then do
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) level k
          let next' ← alloc.vec.Vec.push next v
          ok (cont (reduced, instructions, next'))
        else ok (cont (reduced, instructions, next))) = _ at stop
        split at stop
        · simp [bind_eq_ok] at stop
        · cases Result.ok_injective stop
      · rename_i one
        cases Result.ok_injective stop
        exact ⟨prior, Nat.le_of_not_gt one⟩
    · rintro ⟨fn', code', level'⟩ step
      simp only [opt.spec.tree_sum_loop0.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨reduced, instructions, next, k⟩, paired, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨pairs, pairedCode, pairedTotal⟩, endOfPairs⟩ := level_progress paired
        obtain ⟨previous, previousCode, previousTotal⟩ := prior
        have preserves : ∀ (output : Values), output.val = next.val ++ level.val.drop k.val →
            SumProgress exit initial inputs instructions output := by
          intro output remaining
          refine ⟨previous ++ pairs, ?_, ?_⟩
          · rw [pairedCode, previousCode, List.map_append, List.append_assoc]
          · intro value holds
            rw [remaining, pairedTotal value (fun a member => holds a (List.mem_append_right _ member))]
            exact previousTotal value (fun a member => holds a (List.mem_append_left _ member))
        change (if k < level.len then do
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) level k
          let next' ← alloc.vec.Vec.push next v
          ok (cont (reduced, instructions, next'))
        else ok (cont (reduced, instructions, next))) = _ at step
        split at step
        · obtain ⟨_, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
          apply preserves
          rw [push_ok _ _ _ pushed, List.drop_eq_getElem_cons inside, List.drop_eq_nil_of_le endOfPairs]
        · rename_i exhausted
          cases Result.ok_injective step
          apply preserves
          rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt exhausted), List.append_nil]
      · cases Result.ok_injective step
  · exact ⟨[], by simp, fun _ _ => rfl⟩

/-- The extracted emitter appends only the pairwise additions, all with
the selected optional side exit. The returned slot denotes the sum of the
input slots on every successful interpretation of that emitted suffix. -/
theorem tree_sum_emits {f g : ssa.SsaFunction} {initial final : Code}
    {exit : Option ssa.BlockId} {inputs : Slice ssa.ValId} {out : ssa.ValId}
    (run : opt.spec.tree_sum f initial inputs exit = ok (out, g, final)) :
    ∃ adds : List Addition, final.val = initial.val ++ adds.map (Addition.instr exit) ∧
      ∀ value, (∀ a ∈ adds, a.holds value) → value out = total value inputs.val := by
  unfold opt.spec.tree_sum at run
  obtain ⟨leaves, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, level⟩, paired, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, found, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨_, cloned', same⟩ := (spec_iff_ok _ _).mp
    (alloc.slice.Slice.to_vec_spec ssa.ValId.Insts.CoreCloneClone inputs (fun _ _ => rfl))
  cases Result.ok_injective (cloned'.symm.trans cloned)
  obtain ⟨⟨adds, instructions, math⟩, width⟩ := tree_progress paired
  have atZero := Specret.read_row found
  have shape : level.val = [out] := by
    cases h : level.val with
    | nil => simp [h] at atZero
    | cons first rest =>
      have empty : rest = [] := by
        simp only [h, List.length_cons] at width
        exact List.length_eq_zero_iff.mp (by omega)
      simp [h] at atZero
      simp [atZero, empty]
  refine ⟨adds, instructions, ?_⟩
  intro value actually
  have equal := math value actually
  have leavesShape : inputs.val = leaves.val := congrArg Slice.val same
  rw [← leavesShape, shape] at equal
  simpa [total] using equal

/-- The emitted index is assigned back to the loop-carried slot only after
the tree sum and the final checked add have been appended. -/
theorem reduction_row {f g : ssa.SsaFunction} {hp params cur back : Values}
    {red : alloc.vec.Vec Usize} {rows : alloc.vec.Vec Values}
    {exits : alloc.vec.Vec (Option ssa.BlockId)} {code final : Code}
    {q next : Usize} {site : Usize} {inputs : Values} {initial : ssa.ValId}
    {exit : ssa.BlockId}
    (inRange : q < hp.len) (active : site ≠ core.num.Usize.MAX)
    (siteAt : red.val[q.val]? = some site) (inputsAt : rows.val[q.val]? = some inputs)
    (nonempty : alloc.vec.Vec.is_empty inputs = ok false)
    (exitAt : exits.val[q.val]? = some (some exit))
    (initialAt : params.val[q.val]? = some initial)
    (run : opt.spec.unroll_one_loop6.body hp red params rows exits f q cur code =
      ok (cont (g, next, back, final))) :
    ∃ (sum dst : ssa.ValId) (adds : List Addition),
      final.val = code.val ++ (adds ++ [Addition.mk dst initial sum]).map (Addition.instr (some exit)) ∧
      back.val[q.val]? = some dst ∧
      ∀ value, (∀ a ∈ adds ++ [Addition.mk dst initial sum], a.holds value) →
        value dst = value initial + total value inputs.val := by
  simp only [opt.spec.unroll_one_loop6.body, ite_eq_left inRange] at run
  obtain ⟨id, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have same := Option.some.inj ((Specret.read_row read).symm.trans siteAt)
  subst id
  have selected : (site != core.num.Usize.MAX) = true := by simp [active]
  simp only [selected, ite_true] at run
  obtain ⟨⟨_, _, _⟩, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨actual, read, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  have same := Option.some.inj ((Specret.read_row read).symm.trans inputsAt)
  subst actual
  simp only [nonempty, bind_ok, Bool.false_eq_true, ite_false] at emitted
  obtain ⟨xs, copied, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  have same := Result.ok_injective ((MergeBlocks.clone_vals inputs).symm.trans copied)
  subst xs
  obtain ⟨actualExit, read, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  have same := Option.some.inj ((Specret.read_row read).symm.trans exitAt)
  subst actualExit
  obtain ⟨⟨sum, _, _⟩, tree, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨⟨dst, _⟩, _, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨source, read, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  have same := Option.some.inj ((Specret.read_row read).symm.trans initialAt)
  subst source
  obtain ⟨_, pushed, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  obtain ⟨⟨_, _⟩, opened, emitted⟩ := (bind_eq_ok _ _ _).mp emitted
  cases Result.ok_injective emitted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨adds, layout, sumValue⟩ := tree_sum_emits tree
  refine ⟨sum, dst, adds, ?_, Specret.written_row opened, ?_⟩
  · rw [push_ok _ _ _ pushed, layout, List.map_append, List.append_assoc]
    rfl
  · intro value holds
    have finish := holds ⟨dst, initial, sum⟩ (by simp)
    change value dst = value initial + value sum at finish
    rw [finish, sumValue value (fun a mem => holds a (List.mem_append_left _ mem))]
    simp only [deref_val]

abbrev fitsI64 (n : Int) : Prop :=
  Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt

private theorem toInt_exact {n : Int} (fits : fitsI64 n) :
    (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · simpa [Int64.size, Int64.toInt_minValue] using fits.1
  · have upper := fits.2
    simp only [Int64.size, Int64.toInt_maxValue] at upper ⊢
    omega

/-- Successful evaluation of the checked primitive entails the equation
used for each emitted addition in the tree certificate. -/
theorem successful_add {World : Type} (runtime : Runtime World) (caller : Nat)
    (process : Process World) {a b result : Int64}
    (ran : Prim.eval runtime caller process (.checkedI64 .add) [.i64 a, .i64 b] =
        .values [.i64 result] process) :
    result.toInt = a.toInt + b.toInt := by
  change (if fitsI64 (a.toInt + b.toInt) then
      PrimOutcome.values [.i64 (Int64.ofInt (a.toInt + b.toInt))] process
    else PrimOutcome.failed _ process) = _ at ran
  split at ran
  · rename_i fits
    simp only [PrimOutcome.values.injEq, List.cons.injEq, FullVal.i64.injEq, and_true] at ran
    rw [← ran, toInt_exact fits]
  · cases ran

/-- A scalar fast path or the generic replay computes the same sum under
arbitrary-precision integer addition, including an intermediate bignum. -/
theorem sequential_total (initial : Int) (values : List Int) :
    values.foldl (· + ·) initial = initial + values.sum := by
  induction values generalizing initial with
  | nil => simp
  | cons a tail ih => simp [ih, Int.add_assoc]

/-- The source prefix may overflow while every grouped operation fits. -/
theorem scalar_only_overflow :
    ¬ fitsI64 (Int64.maxValue.toInt + 1) ∧
    fitsI64 ((1 : Int) + (-1)) ∧ fitsI64 0 ∧
    fitsI64 (Int64.maxValue.toInt + ((1 : Int) + (-1) + (0 + 0))) := by decide

/-- A tree pair may overflow even though all scalar prefixes fit. -/
theorem grouped_only_overflow :
    let minimum := Int64.minValue.toInt
    let maximum := Int64.maxValue.toInt
    fitsI64 (minimum + maximum) ∧ fitsI64 (minimum + maximum + maximum) ∧
      ¬ fitsI64 (maximum + maximum) := by decide

/-- The checked addition's actual FullSsa failure transition enters the
same installed deoptimization PC without a result write. -/
theorem overflow_edge {World : Type} {runtime : Runtime World} {program : Program}
    {s : State World} (entry : List ssa.ValId) (a : Addition) (deopt : Nat)
    {left right : Int64}
    (code : CoreToFullSsa.codeAt program s =
      some (.prim ⟨.checkedI64 .add, [CoreToFullSsa.operand entry a.lhs,
        CoreToFullSsa.operand entry a.rhs], [CoreToFullSsa.slot entry a.dst], some deopt⟩))
    (readLeft : (CoreToFullSsa.operand entry a.lhs).read s.frame.regs = some (.i64 left))
    (readRight : (CoreToFullSsa.operand entry a.rhs).read s.frame.regs = some (.i64 right))
    (overflow : ¬ fitsI64 (left.toInt + right.toInt)) :
    Specret.ReplayStep runtime program s (SpecLoop.recoveryState runtime s deopt) :=
  SpecLoop.overflow_step code readLeft readRight overflow

/-- The generic recovery does ordinary FullSsa integer addition, carrying
the full integer between successive instructions. -/
inductive BoxedSum (runtime : Runtime World) (caller : Nat) :
    Process World → Int → List Int64 → Int → Prop where
  | nil {process initial} : BoxedSum runtime caller process initial [] initial
  | next {process initial x xs updated total} :
      Prim.eval runtime caller process .add [.int initial, .int x.toInt] =
        .values [.int updated] process →
      BoxedSum runtime caller process updated xs total →
      BoxedSum runtime caller process initial (x :: xs) total

theorem BoxedSum.exact {runtime : Runtime World} {caller : Nat} {process : Process World}
    {initial output : Int} {inputs : List Int64}
    (evaluated : BoxedSum runtime caller process initial inputs output) :
    output = initial + (inputs.map Int64.toInt).sum := by
  induction evaluated with
  | nil => simp
  | @next initial x xs updated output ran _ ih =>
    change PrimOutcome.values [.int (initial + x.toInt)] process = _ at ran
    simp only [PrimOutcome.values.injEq, List.cons.injEq, FullVal.int.injEq, and_true] at ran
    rw [ih, ← ran]
    simp [Int.add_assoc]

theorem BoxedSum.run (runtime : Runtime World) (caller : Nat) (process : Process World)
    (initial : Int) (inputs : List Int64) :
    BoxedSum runtime caller process initial inputs (initial + (inputs.map Int64.toInt).sum) := by
  induction inputs generalizing initial with
  | nil => simpa using (BoxedSum.nil (runtime := runtime) (caller := caller) (process := process)
      (initial := initial))
  | cons x xs ih =>
    simpa [Int.add_assoc] using BoxedSum.next (x := x) (runtime := runtime) (caller := caller)
      (process := process) (initial := initial) (updated := initial + x.toInt)
      rfl (ih (initial + x.toInt))

/-- The sequential schedule either commits a checked prefix or executes
the original generic arithmetic at its first overflow. -/
inductive ScalarSum (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Int64 → List Int64 → Int → Prop where
  | nil {initial} : ScalarSum runtime caller process initial [] initial.toInt
  | next {initial x xs updated total} :
      Prim.eval runtime caller process (.checkedI64 .add) [.i64 initial, .i64 x] =
        .values [.i64 updated] process →
      ScalarSum runtime caller process updated xs total →
      ScalarSum runtime caller process initial (x :: xs) total
  | overflow {initial x xs total exception} :
      Prim.eval runtime caller process (.checkedI64 .add) [.i64 initial, .i64 x] =
        .failed exception process →
      BoxedSum runtime caller process initial.toInt (x :: xs) total →
      ScalarSum runtime caller process initial (x :: xs) total

theorem ScalarSum.exact {runtime : Runtime World} {caller : Nat} {process : Process World}
    {initial : Int64} {output : Int} {inputs : List Int64}
    (evaluated : ScalarSum runtime caller process initial inputs output) :
    output = initial.toInt + (inputs.map Int64.toInt).sum := by
  induction evaluated with
  | nil => simp
  | next ran _ ih =>
    rw [ih, successful_add runtime caller process ran]
    simp [Int.add_assoc]
  | overflow _ replay => exact replay.exact

/-- Agreement uses the values read by the scalar and grouped executions. A
target overflow restarts the boxed computation from the original accumulator. -/
theorem fallback_value {runtime : Runtime World} {caller : Nat} {source restored : Process World}
    {initial : Int64} {inputs : List Int64} {scalar replayed : Int}
    (original : ScalarSum runtime caller source initial inputs scalar)
    (restart : BoxedSum runtime caller restored initial.toInt inputs replayed) :
    replayed = scalar :=
  restart.exact.trans original.exact.symm

end BeamcProofs.Opt.Extracted.UnrollTreeSum
