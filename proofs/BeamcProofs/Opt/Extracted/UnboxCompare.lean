import BeamcProofs.Opt.Extracted.UnboxRewrite
import BeamcProofs.Opt.Extracted.UnboxShadows

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Functions Instructions Values read_row open_row written_row)
open BeamcCore.Opt.NothrowProofs (resize_ok)

private theorem pair_layout {lhs rhs : ssa.ValId} {out : Values} (run : opt.unbox.pair lhs rhs = ok out) :
    out.val = [lhs, rhs] := by
  simp only [opt.unbox.pair] at run
  obtain ⟨left, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨pair, resized, shape⟩ := resize_ok ssa.ValId.Insts.CoreCloneClone left 2#usize rhs rfl
  have same := Result.ok_injective (run.symm.trans resized)
  cases same
  have leftShape : left.val = [lhs] := push_ok _ _ _ pushed
  rw [shape, leftShape]
  rfl

structure ComparisonCandidate (kinds : Slice opt.unbox.FKind) (cf : opt.util.BitSet)
    (facts : opt.facts.Facts) (fi : Usize) (instruction : ssa.SsaInstr) (op : ssa.CmpOp) (left right result : ssa.ValId) where
  operands : Values
  destinations : Values
  row : instruction = .Prim destinations (.Cmp op) operands none
  order : op = .Lt ∨ op = .Ge
  leftAt : operands.val[0]? = some left
  rightAt : operands.val[1]? = some right
  output : destinations.val[0]? = some result
  leftFloat : opt.util.BitSet.contains cf (UScalar.cast .Usize left) = ok true ∨
    opt.facts.Facts.val facts fi left = ok .Float
  rightFloat : opt.util.BitSet.contains cf (UScalar.cast .Usize right) = ok true ∨
    opt.facts.Facts.val facts fi right = ok .Float
  box : (∃ raw, kinds.val[left.val]? = some (.Box raw)) ∨
    (∃ raw, kinds.val[right.val]? = some (.Box raw))

set_option maxHeartbeats 1000000 in
theorem comparison_candidate {kinds : Slice opt.unbox.FKind} {cf : opt.util.BitSet}
    {facts : opt.facts.Facts} {fi : Usize} {instruction : ssa.SsaInstr} {op : ssa.CmpOp}
    {left right result : ssa.ValId}
    (run : opt.unbox.float_cmp_operands instruction kinds cf facts fi = ok (some (op, left, right, result))) :
    Nonempty (ComparisonCandidate kinds cf facts fi instruction op left right result) := by
  cases instruction
  all_goals try solve | cases Result.ok_injective run
  rename_i dsts primitive args target
  cases primitive
  all_goals try solve | cases Result.ok_injective run
  rename_i comparison
  cases target with
  | some _ => cases Result.ok_injective run
  | none =>
    cases comparison <;> simp (config := { maxSteps := 50000 }) [opt.unbox.float_cmp_operands,
      ssa.CmpOp.Insts.CoreCmpPartialEqCmpOp.eq, ssa.CmpOp.read_discriminant] at run
    all_goals
      have complete {x y out : ssa.ValId} {c : ssa.CmpOp}
          (order : c = .Lt ∨ c = .Ge)
          (readLeft : args.val[0]? = some x) (readRight : args.val[1]? = some y)
          (xf : opt.unbox.certain_float cf facts fi x = ok true) (yf : opt.unbox.certain_float cf facts fi y = ok true)
          (profit : (∃ raw, kinds.val[x.val]? = some (.Box raw)) ∨ (∃ raw, kinds.val[y.val]? = some (.Box raw)))
          (readDst : dsts.val[0]? = some out)
          (done : ok (some (c, x, y, out)) = ok (some (op, left, right, result))) :
          Nonempty (ComparisonCandidate kinds cf facts fi (.Prim dsts (.Cmp c) args none) op left right result) := by
        cases Option.some.inj (Result.ok_injective done)
        exact ⟨⟨args, dsts, rfl, order, readLeft, readRight, readDst, certain_float_sound xf,
          certain_float_sound yf, profit⟩⟩
      split at run
      swap
      · cases Result.ok_injective run
      split at run
      swap
      · cases Result.ok_injective run
      obtain ⟨x, srcLeft, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨px, xf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases px <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      · cases Result.ok_injective run
      obtain ⟨y, srcRight, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨py, yf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      · cases Result.ok_injective run
      obtain ⟨bx, boxLeft, run⟩ := (bind_eq_ok _ _ _).mp run
      cases bx <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      · obtain ⟨by', boxRight, run⟩ := (bind_eq_ok _ _ _).mp run
        cases by' <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
        · cases Result.ok_injective run
        obtain ⟨out, dst, run⟩ := (bind_eq_ok _ _ _).mp run
        exact complete (by first | exact .inl rfl | exact .inr rfl) (read_row srcLeft) (read_row srcRight)
          xf yf (.inr (is_box_kind_sound boxRight)) (read_row dst) run
      · obtain ⟨out, dst, run⟩ := (bind_eq_ok _ _ _).mp run
        exact complete (by first | exact .inl rfl | exact .inr rfl) (read_row srcLeft) (read_row srcRight)
          xf yf (.inl (is_box_kind_sound boxLeft)) (read_row dst) run

structure ComparisonEdit (fi : Usize) (before after : Instructions) (facts next : opt.facts.Facts)
    (prior updated : Functions) (op : ssa.CmpOp) (left right result : ssa.ValId) where
  lhs : ssa.ValId
  rhs : ssa.ValId
  source : ssa.SsaFunction
  sourceAt : prior.val[fi.val]? = some source
  first : ssa.SsaFunction
  second : ssa.SsaFunction
  firstFacts : opt.facts.Facts
  rawLeft : opt.rewrite.new_val source facts fi .F64 .Float = ok (lhs, first, firstFacts)
  rawRight : opt.rewrite.new_val first firstFacts fi .F64 .Float = ok (rhs, second, next)
  installed : updated.val[fi.val]? = some second
  emitted : ∃ dx ax dy ay d both : Values, dx.val = [lhs] ∧ ax.val = [left] ∧ dy.val = [rhs] ∧
    ay.val = [right] ∧ d.val = [result] ∧ both.val = [lhs, rhs] ∧
    after.val = before.val ++ [.Prim dx .FloatUnbox ax none, .Prim dy .FloatUnbox ay none,
      .Prim d (.FloatCmp op) both none]

/-- The separate comparison pass emits two unboxes and a machine
comparison, and records both fresh raw values as Float. -/
theorem comparison_emission {old before after : Instructions} {fi i j : Usize}
    {kinds : Kinds} {cf : opt.util.BitSet} {facts next : opt.facts.Facts} {prior updated : Functions}
    {count count' : U32} {instruction : ssa.SsaInstr} {op : ssa.CmpOp} {left right result : ssa.ValId}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) old i = ok instruction)
    (eligible : opt.unbox.float_cmp_operands instruction kinds.deref cf facts fi = ok (some (op, left, right, result)))
    (run : opt.unbox.unbox_float_cmp_loop0_loop1.body fi kinds cf old prior facts count before i =
      ok (.cont (updated, next, count', after, j))) :
    Nonempty (ComparisonEdit fi before after facts next prior updated op left right result) := by
  simp only [opt.unbox.unbox_float_cmp_loop0_loop1.body, read, eligible, bind_ok] at run
  split at run
  · obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨⟨source, _⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨⟨lhs, first, firstFacts⟩, rawLeft, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨⟨rhs, second, _⟩, rawRight, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨dx, dxRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨ax, axRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, pushedL, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨dy, dyRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨ay, ayRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, pushedR, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨d, dRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨both, bothRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, emitted, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
    cases Result.ok_injective edit
    refine ⟨⟨lhs, rhs, source, (open_row opened).1, first, second, firstFacts, rawLeft, rawRight, written_row opened, ?_⟩⟩
    refine ⟨dx, ax, dy, ay, d, both, singleton_layout dxRead, singleton_layout axRead, singleton_layout dyRead,
      singleton_layout ayRead, singleton_layout dRead, pair_layout bothRead, ?_⟩
    rw [push_ok _ _ _ emitted, push_ok _ _ _ pushedR, push_ok _ _ _ pushedL, List.append_assoc, List.append_assoc]
    rfl
  · cases Result.ok_injective run

theorem comparison_production {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_float_cmp p fi facts = ok (count, q, next)) :
    ∃ original kinds cf, p.functions.val[fi.val]? = some original ∧
      opt.unbox.float_kinds original p.literals.deref = ok (kinds, cf) ∧
      opt.unbox.unbox_float_cmp_loop0 p.functions fi facts kinds cf original.blocks.len 0#u32 0#usize =
        ok (q.functions, next, count) ∧ q = {p with functions := q.functions} := by
  simp only [opt.unbox.unbox_float_cmp] at run
  obtain ⟨original, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨kinds, cf⟩, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨original, kinds, cf, read_row read, classified, scan, rfl⟩

end BeamcProofs.Opt.Extracted.Unbox
