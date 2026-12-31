import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.Extracted.Gvn
import BeamcProofs.Opt.Nothrow.Summary
import BeamcProofs.Opt.FullPassSound.Gvn
import BeamcProofs.Opt.FullPassSound.Fold.DomBranches

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Extracted.CoreToFullSsa (instr literalTable programLink slot step_literal)

private def sortedOperands (left right : ssa.ValId) : Std.U64 × Std.U64 :=
  if left ≤ right then (UScalar.cast .U64 left, UScalar.cast .U64 right)
  else (UScalar.cast .U64 right, UScalar.cast .U64 left)

private theorem production_sortedOperands (left right : ssa.ValId) :
    opt.gvn.ordered left right = ok (sortedOperands left right) := by
  by_cases forward : left ≤ right <;> simp [opt.gvn.ordered, sortedOperands, forward, lift]

def typeTestCode : ssa.TypeTest → Std.U64
  | .Integer => 1#u64
  | .Float => 2#u64
  | .Number => 3#u64
  | .Atom => 4#u64
  | .Pid => 5#u64
  | .Reference => 6#u64
  | .Port => 7#u64
  | .Nil => 8#u64
  | .Binary => 9#u64
  | .Bitstring => 10#u64
  | .List => 11#u64
  | .NonEmptyList => 12#u64
  | .Tuple => 13#u64
  | .Map => 14#u64
  | .Function => 15#u64
  | .Boolean => 16#u64
  | .AnyNativeRecord => 17#u64

private theorem u64_add_one_ok {x y : Std.U64} (hxy : x.val + 1 = y.val) :
    (x + 1#u64 : Result Std.U64) = ok y := by
  have h := UScalar.add_spec (x := x) (y := 1#u64) (by scalar_tac)
  cases hadd : (x + 1#u64 : Result Std.U64) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = x.val + (1#u64).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_div).mp h).elim

theorem production_type_test_code (t : ssa.TypeTest) :
    opt.gvn.type_test_code t = ok (typeTestCode t) := by
  cases t <;> simp only [opt.gvn.type_test_code, ssa.type_test_code, typeTestCode, lift, bind_ok] <;>
    exact u64_add_one_ok (by scalar_tac)

/-- The operation and operands of an instruction recognized by production
GVN. Destination representation and failure destinations are handled by the
type and success-edge parts of the simulation. -/
def keyOperands (i : ssa.SsaInstr) : Option (Std.U8 × Std.U64 × Std.U64) :=
  match i with
  | .ConstSmall _ n => some (1#u8, IScalar.hcast .U64 n, 0#u64)
  | .ConstAtom _ atom => some (2#u8, UScalar.cast .U64 atom, 0#u64)
  | .ConstNil _ => some (3#u8, 0#u64, 0#u64)
  | .ConstFloatBits _ bits => some (4#u8, bits, 0#u64)
  | .UnboxI64 _ src _ => some (6#u8, UScalar.cast .U64 src, 0#u64)
  | .Add _ left right _ => some (7#u8, sortedOperands left right)
  | .Sub _ left right _ => some (8#u8, UScalar.cast .U64 left, UScalar.cast .U64 right)
  | .Mul _ left right _ => some (9#u8, sortedOperands left right)
  | .IntDiv _ left right _ => some (10#u8, UScalar.cast .U64 left, UScalar.cast .U64 right)
  | .IntRem _ left right _ => some (11#u8, UScalar.cast .U64 left, UScalar.cast .U64 right)
  | .CmpEq _ left right => some (12#u8, sortedOperands left right)
  | .CmpLt _ left right => some (13#u8, UScalar.cast .U64 left, UScalar.cast .U64 right)
  | .TupleGet _ tuple field => some (14#u8, UScalar.cast .U64 tuple, UScalar.cast .U64 field)
  | .ConsHead _ list => some (15#u8, UScalar.cast .U64 list, 0#u64)
  | .ConsTail _ list => some (16#u8, UScalar.cast .U64 list, 0#u64)
  | .ConstLiteral _ literal => some (17#u8, UScalar.cast .U64 literal, 0#u64)
  | .Prim dsts (.TypeTest tt) args none =>
    if dsts.val.length = 1 then
      match args.val with
      | [arg] => some (18#u8, UScalar.cast .U64 arg, typeTestCode tt)
      | _ => none
    else none
  | .Prim dsts (.TestArity ar) args none =>
    if dsts.val.length = 1 then
      match args.val with
      | [arg] => some (19#u8, UScalar.cast .U64 arg, UScalar.cast .U64 ar)
      | _ => none
    else none
  | .Prim dsts .FloatUnbox args none =>
    if dsts.val.length = 1 then
      match args.val with
      | [arg] => some (20#u8, UScalar.cast .U64 arg, 0#u64)
      | _ => none
    else none
  | .Prim dsts .FloatFromTerm args _ =>
    if dsts.val.length = 1 then
      match args.val with
      | [arg] => some (21#u8, UScalar.cast .U64 arg, 0#u64)
      | _ => none
    else none
  | _ => none

private theorem vec_len_eq_one_iff {α : Type} (v : alloc.vec.Vec α) :
    v.len = 1#usize ↔ v.val.length = 1 := by
  constructor
  · intro h
    have := congrArg UScalar.val h
    simpa [alloc.vec.Vec.len] using this
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len] using h

private theorem vec_index_zero_singleton {α : Type} {v : alloc.vec.Vec α} {x : α}
    (hlen : v.val.length = 1)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok x) :
    v.val = [x] := by
  obtain ⟨_, hval⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  cases hv : v.val with
  | nil => simp [hv] at hlen
  | cons a t =>
    cases t with
    | nil =>
      simp only [hv, List.getElem_cons_zero] at hval
      simp [hval]
    | cons _ _ => simp [hv] at hlen

private theorem usize_zero_add_one : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
  have h := UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac)
  cases hadd : (0#usize + 1#usize : Result Usize) with
  | ret r =>
    rw [hadd] at h
    have hv : r.val = (0#usize).val + (1#usize).val := (Aeneas.Std.WP.spec_ok r).mp h
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_vis e f).mp h).elim
  | div =>
    rw [hadd] at h
    exact ((Aeneas.Std.WP.spec_div).mp h).elim

theorem push_all_singleton {dsts : alloc.vec.Vec ssa.ValId} {d : ssa.ValId}
    {defs : alloc.vec.Vec ssa.ValId} (h : dsts.val = [d]) :
    opt.ir.push_all defs dsts.deref = alloc.vec.Vec.push defs d := by
  unfold opt.ir.push_all opt.ir.push_all_loop
  rw [loop.eq_1]
  have lenEq : Slice.len dsts.deref = 1#usize := by
    apply UScalar.eq_of_val_eq
    simpa [BeamcProofs.Ssa.deref_val, h]
  have idx0 : Slice.index_usize dsts.deref 0#usize = ok d := by
    simp [Slice.index_usize, BeamcProofs.Ssa.deref_val, h]
  have lt01 : (0#usize : Usize) < 1#usize := by decide
  have add01 : (0#usize : Usize) + 1#usize = ok 1#usize := usize_zero_add_one
  have nlt11 : ¬ (1#usize : Usize) < 1#usize := by decide
  simp only [opt.ir.push_all_loop.body, lenEq, lt01, ite_true, idx0, bind_ok]
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · simp only [bind_ok, add01]
    rw [loop.eq_1]
    simp only [opt.ir.push_all_loop.body, lenEq, nlt11, ite_false, bind_ok]
  · simp only [bind_fail]

/-- A production key fixes the instruction's operation, ordered inputs and
literal data, including for checked operations. -/
theorem production_key_components {types : Slice ssa.ValType} {instruction : ssa.SsaInstr}
    {key : opt.gvn.Key} {destination : ssa.ValId}
    (actual : opt.gvn.key_of types instruction = ok (some (key, destination))) :
    keyOperands instruction = some (key.op, key.a, key.b) ∧
      opt.gvn.tc types destination = ok key.ty := by
  cases instruction <;>
    simp only [opt.gvn.key_of, Extracted.Gvn.exit_code_eq, production_sortedOperands,
      production_type_test_code, keyOperands, lift, bind_ok, bind_eq_ok] at actual ⊢
  case Prim dsts po args fail1 =>
    cases po <;> dsimp only at actual ⊢
    all_goals
      first
      | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, destination) :=
          Result.ok_injective actual
        cases impossible
      | (cases fail1 <;> dsimp only at actual ⊢
         · split at actual
           · split at actual
             · rename_i hdl hal
               rw [bind_eq_ok] at actual; obtain ⟨vi, hvi, actual⟩ := actual
               rw [bind_eq_ok] at actual; obtain ⟨i3, hi3, actual⟩ := actual
               rw [bind_eq_ok] at actual; obtain ⟨vi1, hvi1, actual⟩ := actual
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
               have hdl' := (vec_len_eq_one_iff dsts).mp hdl
               have hal' := (vec_len_eq_one_iff args).mp hal
               have hargs := vec_index_zero_singleton hal' hvi1
               simp [hdl', hargs, hi3]
             · cases Result.ok_injective actual
           · cases Result.ok_injective actual
         · cases Result.ok_injective actual)
      | (split at actual
         · split at actual
           · rename_i hdl hal
             rw [bind_eq_ok] at actual; obtain ⟨vi, hvi, actual⟩ := actual
             rw [bind_eq_ok] at actual; obtain ⟨i3, hi3, actual⟩ := actual
             rw [bind_eq_ok] at actual; obtain ⟨vi1, hvi1, actual⟩ := actual
             obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
             have hdl' := (vec_len_eq_one_iff dsts).mp hdl
             have hal' := (vec_len_eq_one_iff args).mp hal
             have hargs := vec_index_zero_singleton hal' hvi1
             simp [hdl', hargs, hi3]
           · cases Result.ok_injective actual
         · cases Result.ok_injective actual)
  all_goals
    first
    | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, destination) :=
        Result.ok_injective actual
      cases impossible
    | try
        generalize sortedOperands _ _ = inputs at actual ⊢
        rcases inputs with ⟨low, high⟩
        change Std.bind (opt.gvn.tc types _) _ = _ at actual
        rw [bind_eq_ok] at actual
      obtain ⟨code, checked, actual⟩ := actual
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
      exact ⟨rfl, checked⟩

/-- Every keyed instruction defines the destination recorded by its production key. -/
theorem production_key_destination {types : Slice ssa.ValType} {instruction : ssa.SsaInstr}
    {key : opt.gvn.Key} {destination : ssa.ValId} {defs : alloc.vec.Vec ssa.ValId}
    (actual : opt.gvn.key_of types instruction = ok (some (key, destination))) :
    opt.ir.instr_defs instruction defs = alloc.vec.Vec.push defs destination := by
  cases instruction <;>
    simp only [opt.gvn.key_of, Extracted.Gvn.exit_code_eq, production_type_test_code, lift,
      bind_ok, bind_eq_ok] at actual
  case Prim dsts po args fail1 =>
    cases po <;> dsimp only at actual
    all_goals
      first
      | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, destination) :=
          Result.ok_injective actual
        cases impossible
      | (cases fail1 <;> dsimp only at actual
         · split at actual
           · split at actual
             · rename_i hdl _
               rw [bind_eq_ok] at actual; obtain ⟨vi, hvi, actual⟩ := actual
               rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
               rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
               obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
               have hdsts := vec_index_zero_singleton ((vec_len_eq_one_iff dsts).mp hdl) hvi
               simpa only [opt.ir.instr_defs] using push_all_singleton hdsts
             · cases Result.ok_injective actual
           · cases Result.ok_injective actual
         · cases Result.ok_injective actual)
      | (split at actual
         · split at actual
           · rename_i hdl _
             rw [bind_eq_ok] at actual; obtain ⟨vi, hvi, actual⟩ := actual
             rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
             rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
             obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
             have hdsts := vec_index_zero_singleton ((vec_len_eq_one_iff dsts).mp hdl) hvi
             simpa only [opt.ir.instr_defs] using push_all_singleton hdsts
           · cases Result.ok_injective actual
         · cases Result.ok_injective actual)
  all_goals
    first
    | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, destination) :=
        Result.ok_injective actual
      cases impossible
    | try
        obtain ⟨⟨low, high⟩, _, actual⟩ := actual
        change Std.bind (opt.gvn.tc types _) _ = _ at actual
        rw [bind_eq_ok] at actual
      obtain ⟨_, _, equation⟩ := actual
      have same := congrArg Prod.snd (Option.some.inj (Result.ok_injective equation))
      cases same
      rfl

theorem production_keys_same_operands {types : Slice ssa.ValType} {first second : ssa.SsaInstr}
    {key : opt.gvn.Key} {firstDestination secondDestination : ssa.ValId}
    (left : opt.gvn.key_of types first = ok (some (key, firstDestination)))
    (right : opt.gvn.key_of types second = ok (some (key, secondDestination))) :
    keyOperands first = keyOperands second :=
  (production_key_components left).1.trans (production_key_components right).1.symm

/-- The exit component of a production key: whether a checked `Add`, `Sub`,
`Mul`, or `FloatFromTerm` has an overflow/failure exit, `0` for every other keyed instruction. -/
def keyExit (i : ssa.SsaInstr) : Std.U64 :=
  match i with
  | .Add _ _ _ exit | .Sub _ _ _ exit | .Mul _ _ _ exit => Extracted.Gvn.exitCode exit
  | .Prim dsts .FloatFromTerm args exit =>
    if dsts.val.length = 1 ∧ args.val.length = 1 then Extracted.Gvn.exitCode exit else 0#u64
  | _ => 0#u64

theorem production_key_exit {types : Slice ssa.ValType} {instruction : ssa.SsaInstr}
    {key : opt.gvn.Key} {destination : ssa.ValId}
    (actual : opt.gvn.key_of types instruction = ok (some (key, destination))) :
    key.c = keyExit instruction := by
  cases instruction <;>
    simp only [opt.gvn.key_of, Extracted.Gvn.exit_code_eq, production_sortedOperands,
      production_type_test_code, keyExit, lift, bind_ok, bind_eq_ok] at actual ⊢
  case Prim dsts po args fail1 =>
    cases po <;> dsimp only at actual ⊢
    all_goals
      first
      | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, destination) :=
          Result.ok_injective actual
        cases impossible
      | (cases fail1 <;> dsimp only at actual ⊢
         · split at actual
           · split at actual
             · rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
               rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
               rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
               rfl
             · cases Result.ok_injective actual
           · cases Result.ok_injective actual
         · cases Result.ok_injective actual)
      | (split at actual
         · split at actual
           · rename_i hdl hal
             rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
             rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
             rw [bind_eq_ok] at actual; obtain ⟨_, _, actual⟩ := actual
             obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
             have hdl' := (vec_len_eq_one_iff dsts).mp hdl
             have hal' := (vec_len_eq_one_iff args).mp hal
             simp [hdl', hal']
           · cases Result.ok_injective actual
         · cases Result.ok_injective actual)
  all_goals
    first
    | have impossible : (none : Option (opt.gvn.Key × ssa.ValId)) = some (key, destination) :=
        Result.ok_injective actual
      cases impossible
    | try
        generalize sortedOperands _ _ = inputs at actual
        rcases inputs with ⟨low, high⟩
        change Std.bind (opt.gvn.tc types _) _ = _ at actual
        rw [bind_eq_ok] at actual
      obtain ⟨_, _, actual⟩ := actual
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective actual))
      rfl

/-- Equal production keys of two checked operations of the same kind agree on
whether each has an overflow exit. -/
theorem production_keys_same_exit {types : Slice ssa.ValType} {first second : ssa.SsaInstr}
    {key : opt.gvn.Key} {firstDestination secondDestination : ssa.ValId}
    (left : opt.gvn.key_of types first = ok (some (key, firstDestination)))
    (right : opt.gvn.key_of types second = ok (some (key, secondDestination))) :
    keyExit first = keyExit second :=
  (production_key_exit left).symm.trans (production_key_exit right)

private theorem same_type_code {first second : ssa.ValType}
    (same : opt.gvn.ty_code first = opt.gvn.ty_code second) : first = second := by
  cases first <;> cases second <;> first
  | rfl
  | have impossible := Result.ok_injective same
    exact (by decide : ¬ _ = _) impossible |>.elim

/-- Equal production keys encode the type in both destination slots. -/
theorem production_key_result_slots {types : Slice ssa.ValType}
    {first second : ssa.SsaInstr} {key : opt.gvn.Key} {dst dst' : ssa.ValId}
    (left : opt.gvn.key_of types first = ok (some (key, dst)))
    (right : opt.gvn.key_of types second = ok (some (key, dst'))) :
    types.val[dst.val]? = types.val[dst'.val]? := by
  obtain ⟨a, foundA, codeA⟩ := Extracted.Gvn.key_type_matches_destination left
  obtain ⟨b, foundB, codeB⟩ := Extracted.Gvn.key_type_matches_destination right
  rw [foundA, foundB, same_type_code (codeA.trans codeB.symm)]

/-- The type table gives both destinations of an equal key the same type. -/
theorem production_keys_same_result_type {types : Slice ssa.ValType}
    {first second : ssa.SsaInstr} {key : opt.gvn.Key}
    {dst dst' : ssa.ValId} {ty ty' : ssa.ValType}
    (atFirst : types.val[dst.val]? = some ty) (atSecond : types.val[dst'.val]? = some ty')
    (left : opt.gvn.key_of types first = ok (some (key, dst)))
    (right : opt.gvn.key_of types second = ok (some (key, dst'))) :
    ty = ty' :=
  Option.some.inj (atFirst.symm.trans ((production_key_result_slots left right).trans atSecond))

private theorem widen_id (id : ssa.ValId) :
    (UScalar.cast .U64 id).val = id.val := by simp

private theorem ordered_ids {left right : ssa.ValId} {low high : Std.U64}
    (ordered : opt.gvn.ordered left right = ok (low, high)) :
    (low.val = left.val ∧ high.val = right.val) ∨
      (low.val = right.val ∧ high.val = left.val) := by
  by_cases ascending : left ≤ right
  · have pair : (UScalar.cast .U64 left, UScalar.cast .U64 right) = (low, high) := by
      apply Result.ok_injective
      simpa [opt.gvn.ordered, ascending, lift] using ordered
    cases pair
    exact .inl ⟨widen_id left, widen_id right⟩
  · have pair : (UScalar.cast .U64 right, UScalar.cast .U64 left) = (low, high) := by
      apply Result.ok_injective
      simpa [opt.gvn.ordered, ascending, lift] using ordered
    cases pair
    exact .inr ⟨widen_id right, widen_id left⟩

private theorem ordered_same_inputs {left right left' right' : ssa.ValId} {low high : Std.U64}
    (first : opt.gvn.ordered left right = ok (low, high))
    (second : opt.gvn.ordered left' right' = ok (low, high)) :
    (left = left' ∧ right = right') ∨ (left = right' ∧ right = left') := by
  rcases ordered_ids first with ⟨l, r⟩ | ⟨r, l⟩ <;>
    rcases ordered_ids second with ⟨l', r'⟩ | ⟨r', l'⟩
  · exact .inl ⟨UScalar.eq_of_val_eq (l.symm.trans l'), UScalar.eq_of_val_eq (r.symm.trans r')⟩
  · exact .inr ⟨UScalar.eq_of_val_eq (l.symm.trans r'), UScalar.eq_of_val_eq (r.symm.trans l')⟩
  · exact .inr ⟨UScalar.eq_of_val_eq (l.symm.trans r'), UScalar.eq_of_val_eq (r.symm.trans l')⟩
  · exact .inl ⟨UScalar.eq_of_val_eq (l.symm.trans l'), UScalar.eq_of_val_eq (r.symm.trans r')⟩

private theorem ordered_key_operands {types : Slice ssa.ValType} {tag : Std.U8}
    {dst left right : ssa.ValId} {code : Result Std.U64} {key : opt.gvn.Key}
    (numbered : (do
      let (a, b) ← opt.gvn.ordered left right
      let ty ← opt.gvn.tc types dst
      let c ← code
      ok (some (({ op := tag, ty, a, b, c } : opt.gvn.Key), dst))) =
        ok (some (key, dst))) :
    opt.gvn.ordered left right = ok (key.a, key.b) := by
  rw [bind_eq_ok] at numbered
  obtain ⟨⟨low, high⟩, ordered, numbered⟩ := numbered
  change Std.bind (opt.gvn.tc types dst) _ = _ at numbered
  rw [bind_eq_ok] at numbered
  obtain ⟨ty, _, numbered⟩ := numbered
  rw [bind_eq_ok] at numbered
  obtain ⟨c, _, matched⟩ := numbered
  have same : ({ op := tag, ty, a := low, b := high, c } : opt.gvn.Key) = key :=
    congrArg Prod.fst (Option.some.inj (Result.ok_injective matched))
  subst key
  exact ordered

private theorem ordered_plain_key_operands {types : Slice ssa.ValType} {tag : Std.U8}
    {dst left right : ssa.ValId} {key : opt.gvn.Key}
    (numbered : (do
      let (a, b) ← opt.gvn.ordered left right
      let ty ← opt.gvn.tc types dst
      ok (some (({ op := tag, ty, a, b, c := 0#u64 } : opt.gvn.Key), dst))) =
        ok (some (key, dst))) :
    opt.gvn.ordered left right = ok (key.a, key.b) := by
  rw [bind_eq_ok] at numbered
  obtain ⟨⟨low, high⟩, ordered, numbered⟩ := numbered
  change Std.bind (opt.gvn.tc types dst) _ = _ at numbered
  rw [bind_eq_ok] at numbered
  obtain ⟨ty, _, matched⟩ := numbered
  have same : ({ op := tag, ty, a := low, b := high, c := 0#u64 } : opt.gvn.Key) = key :=
    congrArg Prod.fst (Option.some.inj (Result.ok_injective matched))
  subst key
  exact ordered

private theorem add_key_operands {types : Slice ssa.ValType} {dst left right : ssa.ValId}
    {failure : Option ssa.BlockId} {key : opt.gvn.Key}
    (numbered : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst))) :
    opt.gvn.ordered left right = ok (key.a, key.b) :=
  ordered_key_operands (types := types) (tag := 7#u8) (dst := dst)
    (code := opt.gvn.exit_code failure) numbered

/-- Two additions that produce the same key in the extracted Rust pass
compute the same boxed value for any environment of their typed SSA inputs. -/
theorem production_add_key_agrees {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {failure failure' : Option ssa.BlockId}
    {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.Add dst' left' right' failure') = ok (some (key, dst')))
    (runtime : Runtime World) (modAtom : Nat) (process : Process World) (values : ssa.ValId → Int) :
    Prim.eval runtime modAtom process .add [.int (values left), .int (values right)] =
      Prim.eval runtime modAtom process .add [.int (values left'), .int (values right')] := by
  rcases ordered_same_inputs (add_key_operands first) (add_key_operands second) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (boxed_add_mul_operand_order runtime modAtom process _ _).1

/-- Equality of the actual multiplication keys lets the retained operation
reuse the previous result, including when the operands appear in reverse order. -/
theorem production_mul_key_agrees {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {failure failure' : Option ssa.BlockId}
    {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.Mul dst left right failure) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.Mul dst' left' right' failure') = ok (some (key, dst')))
    (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (value : ssa.ValId → Int) (raw : ssa.ValId → Int64) :
    Prim.eval runtime modAtom process .mul [.int (value left), .int (value right)] =
      Prim.eval runtime modAtom process .mul [.int (value left'), .int (value right')] ∧
    Prim.eval runtime modAtom process (.checkedI64 .mul) [.i64 (raw left), .i64 (raw right)] =
      Prim.eval runtime modAtom process (.checkedI64 .mul) [.i64 (raw left'), .i64 (raw right')] := by
  have same := ordered_same_inputs
    (ordered_key_operands (types := types) (tag := 9#u8) (dst := dst)
      (code := opt.gvn.exit_code failure) first)
    (ordered_key_operands (types := types) (tag := 9#u8) (dst := dst')
      (code := opt.gvn.exit_code failure') second)
  rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(boxed_add_mul_operand_order runtime modAtom process _ _).2,
      checked_add_mul_operand_order runtime modAtom process .mul _ _ (.inr rfl)⟩

theorem production_checked_add_key_agrees {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {failure failure' : Option ssa.BlockId}
    {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.Add dst' left' right' failure') = ok (some (key, dst')))
    (runtime : Runtime World) (modAtom : Nat) (process : Process World) (raw : ssa.ValId → Int64) :
    Prim.eval runtime modAtom process (.checkedI64 .add) [.i64 (raw left), .i64 (raw right)] =
      Prim.eval runtime modAtom process (.checkedI64 .add) [.i64 (raw left'), .i64 (raw right')] := by
  rcases ordered_same_inputs (add_key_operands first) (add_key_operands second) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact checked_add_mul_operand_order runtime modAtom process .add _ _ (.inl rfl)

theorem production_raw_equality_key_agrees {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.CmpEq dst left right) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.CmpEq dst' left' right') = ok (some (key, dst')))
    (runtime : Runtime World) (modAtom : Nat) (process : Process World) (raw : ssa.ValId → Int64) :
    Prim.eval runtime modAtom process .cmpI64Eq [.i64 (raw left), .i64 (raw right)] =
      Prim.eval runtime modAtom process .cmpI64Eq [.i64 (raw left'), .i64 (raw right')] := by
  have same := ordered_same_inputs
    (ordered_plain_key_operands (types := types) (tag := 12#u8) (dst := dst) first)
    (ordered_plain_key_operands (types := types) (tag := 12#u8) (dst := dst') second)
  rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact raw_eq_operand_order runtime modAtom process _ _

/-- The boxed-add path of the production key can drop its duplicate
instruction once the live representative still holds the earlier result. -/
theorem production_erase_boxed_add {types : Slice ssa.ValType}
    {dst dst' left right left' right' : ssa.ValId} {failure failure' : Option ssa.BlockId}
    {key : opt.gvn.Key}
    (first : opt.gvn.key_of types (.Add dst left right failure) = ok (some (key, dst)))
    (second : opt.gvn.key_of types (.Add dst' left' right' failure') = ok (some (key, dst')))
    (runtime : Runtime World) (state : State World) (entry : List ssa.ValId) (exit : Option Nat)
    (values : ssa.ValId → Int)
    (leftRead : (Extracted.CoreToFullSsa.operand entry left').read state.frame.regs =
      some (.int (values left')))
    (rightRead : (Extracted.CoreToFullSsa.operand entry right').read state.frame.regs =
      some (.int (values right')))
    (cached : state.frame.regs (Extracted.CoreToFullSsa.slot entry dst) = some (.int result))
    (evaluated : Prim.eval runtime state.currentModule state.process .add
      [.int (values left), .int (values right)] = .values [.int result] state.process []) :
    let redundant := Extracted.CoreToFullSsa.slot entry dst'
    let representative := Extracted.CoreToFullSsa.slot entry dst
    execPrim runtime state ⟨.add, [Extracted.CoreToFullSsa.operand entry left',
        Extracted.CoreToFullSsa.operand entry right'], [redundant], exit⟩ =
      .next [] (state.advance.withRegs (restoreAlias state.frame.regs redundant representative)) := by
  apply erase_duplicate runtime state _ _ _ _ _ rfl
  exact ⟨⟨[.int (values left'), .int (values right')], .int result, state.process,
    by simp [leftRead, rightRead], cached,
    (production_add_key_agrees first second runtime state.currentModule state.process values).symm.trans
      evaluated⟩⟩

/-- The production availability test uses the segment following a side exit
as the definition point. A same-segment use requires the same block, and
requires strict instruction order when the definition has no side exit. -/
theorem production_instruction_availability {segments : opt.cfg.SegCfg} {f : ssa.SsaFunction}
    {defBlock defIndex useBlock useIndex : Std.U32}
    (available : segments.available f (.Instr defBlock defIndex) useBlock useIndex = ok true) :
    ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr) (failure : Option ssa.BlockId)
      (instructionSegment definitionSegment useSegment : Std.U32),
      segments.point_seg useBlock useIndex = ok useSegment ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        f.blocks (UScalar.cast .Usize defBlock) = ok block ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs (UScalar.cast .Usize defIndex) = ok instruction ∧
      opt.ir.instr_side_exit instruction = ok failure ∧
      segments.instr_seg (UScalar.cast .Usize defBlock) defIndex = ok instructionSegment ∧
      (if failure.isSome then instructionSegment + 1#u32 else ok instructionSegment) = ok definitionSegment ∧
      ((definitionSegment = useSegment ∧ defBlock = useBlock ∧ (failure.isSome ∨ defIndex < useIndex)) ∨
        (definitionSegment ≠ useSegment ∧ segments.dominates (UScalar.cast .Usize definitionSegment)
          (UScalar.cast .Usize useSegment) = ok true)) := by
  simp only [opt.cfg.SegCfg.available, lift, bind_ok, bind_eq_ok] at available
  obtain ⟨useSegment, used, block, blockRead, instruction, instructionRead,
    failure, sideExit, instructionSegment, segmentRead,
    definitionSegment, definitionAt, checked⟩ := available
  refine ⟨block, instruction, failure, instructionSegment, definitionSegment, useSegment,
    used, blockRead, instructionRead, sideExit, segmentRead, definitionAt, ?_⟩
  by_cases sameSegment : definitionSegment = useSegment
  · simp only [sameSegment, ite_true] at checked
    by_cases sameBlock : defBlock = useBlock
    · simp only [sameBlock, ite_true] at checked
      refine .inl ⟨sameSegment, sameBlock, ?_⟩
      by_cases side : failure.isSome
      · exact .inl side
      · change (if failure.isSome then ok true else ok (decide (defIndex < useIndex))) = ok true at checked
        rw [ite_eq_right side] at checked
        exact .inr (of_decide_eq_true (Result.ok_injective checked))
    · simp [sameBlock] at checked
  · exact .inr ⟨sameSegment, by simpa only [ite_eq_right sameSegment, lift, bind_ok] using checked⟩

/-- The extracted test checks that both segments were numbered and that
the use's preorder lies in the definition's inclusive dominance interval. -/
theorem production_segment_dominance {segments : opt.cfg.SegCfg} {definition use : Std.Usize}
    (checked : segments.dominates definition use = ok true) :
    ∃ first current last : Std.U32,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.dom_pre definition = ok first ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.dom_pre use = ok current ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        segments.dom_last definition = ok last ∧
      first ≠ opt.cfg.NONE ∧ current ≠ opt.cfg.NONE ∧ first ≤ current ∧ current ≤ last := by
  rw [opt.cfg.SegCfg.dominates, bind_eq_ok] at checked
  obtain ⟨first, firstRead, checked⟩ := checked
  by_cases missingDefinition : first = opt.cfg.NONE
  · simp [missingDefinition] at checked
  rw [ite_eq_right missingDefinition, bind_eq_ok] at checked
  obtain ⟨current, currentRead, checked⟩ := checked
  by_cases missingUse : current = opt.cfg.NONE
  · simp [missingUse] at checked
  rw [ite_eq_right missingUse] at checked
  by_cases ordered : first ≤ current
  · rw [ite_eq_left ordered, bind_eq_ok] at checked
    obtain ⟨last, lastRead, checked⟩ := checked
    exact ⟨first, current, last, firstRead, currentRead, lastRead, missingDefinition, missingUse,
      ordered, of_decide_eq_true (Result.ok_injective checked)⟩
  · simp [ordered] at checked

/-- A new table entry records its actual patched instruction at the scan position. -/
def InsertedScanEntry (f : ssa.SsaFunction) (blocks : alloc.vec.Vec ssa.SsaBlock)
    (blockIndex instrIndex : Std.Usize) (entry : opt.gvn.Entry) : Prop :=
  entry.block = UScalar.cast .U32 blockIndex ∧ entry.idx = UScalar.cast .U32 instrIndex ∧
    ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks blockIndex = ok block ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) block.instrs instrIndex = ok instruction ∧
      opt.gvn.key_of f.val_types.deref instruction = ok (some (entry.key, entry.val))

/-- Each real scan iteration either preserves the alias table or replaces just
the destination row with the representative selected by the actual probe. -/
theorem production_scan_alias_update {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (run : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount f.blocks
      table entries aliases removed gone instrIndex =
        ok (cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex))) :
    (nextAliases = aliases ∧ nextRemoved = removed ∧
      ∀ entry ∈ nextEntries.val, entry ∈ entries.val ∨ InsertedScanEntry f blocks blockIndex instrIndex entry) ∨
      ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr) (key : opt.gvn.Key) (dst : ssa.ValId),
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks blockIndex =
          ok block ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) block.instrs instrIndex =
          ok instruction ∧
        opt.gvn.key_of f.val_types.deref instruction = ok (some (key, dst)) ∧
        ∃ entry ∈ entries.val, entry.key = key ∧
          segments.available { f with blocks } (.Instr entry.block entry.idx)
            (UScalar.cast .U32 blockIndex) (UScalar.cast .U32 instrIndex) = ok true ∧
          nextAliases = aliases.set (UScalar.cast .Usize dst) entry.val ∧
          nextAliases.val[dst.val]? = some entry.val ∧
          nextRemoved ≠ removed ∧ nextEntries = entries ∧
          ∃ marks : alloc.vec.Vec Bool, nextGone.val[blockIndex.val]? = some marks ∧
            marks.val[instrIndex.val]? = some true := by
  simp only [opt.gvn.gvn_loop2_loop0.body] at run
  split at run
  · rw [bind_eq_ok] at run
    obtain ⟨⟨before, setBlock⟩, _, run⟩ := run
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
      before.instrs instrIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨original, setInstruction⟩, _, run⟩ := run
    change Std.bind (opt.ir.instr_subst_uses original aliases.deref) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨rewritten, _, run⟩ := run
    let patched := setBlock { before with instrs := setInstruction rewritten }
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      patched blockIndex) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨block, blockRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨instruction, instructionRead, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨numbered, numberedBy, run⟩ := run
    cases numbered with
    | none =>
      rw [bind_eq_ok] at run
      obtain ⟨_, _, run⟩ := run
      simp at run
      obtain ⟨_, _, sameEntries, sameAliases, sameCount, _, _⟩ := run
      exact .inl ⟨sameAliases.symm, sameCount.symm,
        fun entry member => .inl (sameEntries.symm ▸ member)⟩
    | some pair =>
      obtain ⟨key, dst⟩ := pair
      change Std.bind (opt.gvn.hash key) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨hash, _, run⟩ := run
      simp only [lift, bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨mask, _, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨slot, found⟩, probe, run⟩ := run
      cases found with
      | none =>
        change Std.bind _ _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨⟨_, insertedEntries, insertedAliases, insertedCount, _⟩, inserted, run⟩ := run
        change Std.bind (instrIndex + 1#usize) _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨_, _, run⟩ := run
        simp at run
        obtain ⟨rfl, _, entriesMatch, aliasesMatch, countMatch, _, _⟩ := run
        simp only [bind_eq_ok] at inserted
        obtain ⟨written, pushed, ⟨_, put⟩, _, result⟩ := inserted
        simp at result
        obtain ⟨_, entriesEq, aliasesEq, countEq, _⟩ := result
        refine .inl ⟨aliasesMatch.symm.trans aliasesEq.symm, countMatch.symm.trans countEq.symm, ?_⟩
        intro entry member
        rw [← entriesMatch, ← entriesEq, BeamcProofs.Ssa.push_ok _ _ _ pushed, List.mem_append] at member
        rcases member with earlier | added
        · exact .inl earlier
        · have same := List.mem_singleton.mp added
          subst entry
          exact .inr ⟨rfl, rfl, block, instruction, blockRead, instructionRead, numberedBy⟩
      | some representative =>
        change opt.gvn.gvn_loop2_loop0_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types patched f.val_types segments capacity table entries
          blockIndex instrIndex key _ none true = ok (slot, some representative) at probe
        obtain ⟨entry, member, represented, keyMatches, available⟩ :=
          Extracted.Gvn.probe_replacement (f := { f with blocks := patched }) probe
        change Std.bind _ _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨⟨afterTable, afterEntries, afterAliases, afterRemoved, afterGone⟩, writes, run⟩ := run
        change Std.bind (instrIndex + 1#usize) _ = _ at run
        rw [bind_eq_ok] at run
        obtain ⟨_, _, run⟩ := run
        simp at run
        obtain ⟨rfl, _, entriesEq, rfl, removedEq, rfl, _⟩ := run
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
          aliases (UScalar.cast .Usize dst)) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨previous, putAlias⟩, aliasRead, writes⟩ := writes
        obtain ⟨aliasIndex, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ previous putAlias aliasRead
        change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Bool))
          gone blockIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨oldMarks, _, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨empty, _, writes⟩ := writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨updatedAliases, rows⟩, allocated, writes⟩ := writes
        have setAlias : updatedAliases = aliases.set (UScalar.cast .Usize dst) representative := by
          cases empty <;> simp [bind_eq_ok] at allocated
          all_goals aesop
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Bool))
          rows blockIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨row, putRow⟩, rowRead, writes⟩ := writes
        obtain ⟨rowIndex, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ row putRow rowRead
        change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          row instrIndex) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨⟨flag, putFlag⟩, flagRead, writes⟩ := writes
        obtain ⟨flagIndex, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ flag putFlag flagRead
        change Std.bind (removed + 1#u32) _ = _ at writes
        rw [bind_eq_ok] at writes
        obtain ⟨nextCount, incremented, writes⟩ := writes
        simp at writes
        obtain ⟨_, insertedEntries, rfl, countEq, rfl⟩ := writes
        have advances := UScalar.add_equiv removed 1#u32
        rw [incremented] at advances
        simp at advances
        have changed : nextCount ≠ removed := by
          intro same
          have count := congrArg UScalar.val same
          have increment : nextCount.val = removed.val + 1 := by simpa using advances.2.1
          omega
        refine .inr ⟨block, instruction, key, dst, blockRead, instructionRead, numberedBy,
          entry, member, keyMatches, available, represented ▸ setAlias, ?_, (countEq.trans removedEq) ▸ changed,
          entriesEq.symm.trans insertedEntries.symm, row.set instrIndex true, ?_, ?_⟩
        · have indexVal : (UScalar.cast .Usize dst).val = dst.val := by simp
          rw [← indexVal, setAlias, alloc.vec.Vec.set_val_eq, List.getElem?_set_self aliasIndex, represented]
        · simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self rowIndex]
        · simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self flagIndex]
  · simp at run

/-- When the actual per-instruction Rust loop increments the deletion count,
its retained table supplies an equal key and an available representative. -/
theorem production_removal_uses_available_entry {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {capacity blockIndex instrCount instrIndex nextIndex : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {gone nextGone : alloc.vec.Vec (alloc.vec.Vec Bool)} {blocks : alloc.vec.Vec ssa.SsaBlock}
    (run : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity blockIndex instrCount f.blocks
      table entries aliases removed gone instrIndex =
        ok (cont (blocks, nextTable, nextEntries, nextAliases, nextRemoved, nextGone, nextIndex)))
    (deleted : nextRemoved ≠ removed) :
    ∃ (block : ssa.SsaBlock) (instruction : ssa.SsaInstr) (key : opt.gvn.Key) (dst : ssa.ValId),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks blockIndex =
        ok block ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) block.instrs instrIndex =
        ok instruction ∧
      opt.gvn.key_of f.val_types.deref instruction = ok (some (key, dst)) ∧
      ∃ entry ∈ entries.val, entry.key = key ∧
        segments.available { f with blocks } (.Instr entry.block entry.idx)
          (UScalar.cast .U32 blockIndex) (UScalar.cast .U32 instrIndex) = ok true ∧
        nextAliases.val[dst.val]? = some entry.val ∧
        ∃ marks : alloc.vec.Vec Bool, nextGone.val[blockIndex.val]? = some marks ∧
          marks.val[instrIndex.val]? = some true := by
  rcases production_scan_alias_update run with ⟨_, same, _⟩ |
    ⟨block, instruction, key, dst, readsBlock, readsInstruction, numbered,
      entry, member, sameKey, available, _, readAlias, _, _, marks, readMarks, marked⟩
  · exact (deleted same).elim
  · exact ⟨block, instruction, key, dst, readsBlock, readsInstruction, numbered,
      entry, member, sameKey, available, readAlias, marks, readMarks, marked⟩

private def functionParts (f : ssa.SsaFunction) :=
  (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types, f.blocks, f.val_types)

private theorem substitute_loop_frame {f : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    {start : Std.Usize} {output}
    (actual : opt.rewrite.apply_subst_loop0 f aliases start = ok output) :
    ∃ blocks, output = functionParts { f with blocks } := by
  unfold opt.rewrite.apply_subst_loop0 at actual
  refine Extracted.loop_partial
    (fun (current, index) => opt.rewrite.apply_subst_loop0.body aliases current index)
    (fun (current, _) => ∃ blocks, current = { f with blocks })
    (fun parts => ∃ blocks, parts = functionParts { f with blocks })
    ?_ _ ⟨_, rfl⟩ _ actual
  rintro ⟨current, index⟩ ⟨blocks, rfl⟩
  constructor
  · intro result step
    simp only [opt.rewrite.apply_subst_loop0.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · simp at step
      subst result
      exact ⟨blocks, rfl⟩
  · intro result step
    simp only [opt.rewrite.apply_subst_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨body, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨block, put⟩, _, step⟩ := step
      change Std.bind (opt.ir.term_subst_uses block.term aliases) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨term, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨next, _, step⟩ := step
      simp at step
      subst result
      exact ⟨_, rfl⟩
    · simp at step

/-- The compiler's use substitution updates the block bodies and leaves
all fields used for export and worker entry matching intact. -/
theorem production_substitution_preserves_function {f updated : ssa.SsaFunction}
    {aliases resolved : Slice ssa.ValId}
    (actual : opt.rewrite.apply_subst f aliases = ok (updated, resolved)) :
    ∃ blocks, updated = { f with blocks } := by
  unfold opt.rewrite.apply_subst at actual
  rw [bind_eq_ok] at actual
  obtain ⟨substitution, _, actual⟩ := actual
  rw [bind_eq_ok] at actual
  obtain ⟨parts, loop, actual⟩ := actual
  obtain ⟨blocks, same⟩ := substitute_loop_frame loop
  subst parts
  exact ⟨blocks, (congrArg Prod.fst (Result.ok_injective actual)).symm⟩

private theorem gvn_count_keeps_function (f : ssa.SsaFunction) {output}
    (actual : opt.gvn.gvn_loop0 f 0#usize 0#usize = ok output) :
    ∃ total, output =
      (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
        f.blocks, f.val_types, total) := by
  unfold opt.gvn.gvn_loop0 at actual
  refine Extracted.loop_partial (fun (total, index) => opt.gvn.gvn_loop0.body f total index)
    (fun _ => True) (fun parts => ∃ total, parts =
      (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv, f.param_types, f.ret_types,
        f.blocks, f.val_types, total)) ?_ _ trivial _ actual
  rintro ⟨total, index⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro result step
  simp only [opt.gvn.gvn_loop0.body] at step
  split at step
  · simp [bind_eq_ok] at step
  · simp at step
    subst result
    exact ⟨total, rfl⟩

/-- Inputs and outputs at the three phases of one extracted GVN execution.
The scan operates on the original locations. The deletion bitmap then drives
compaction, and substitution resolves remaining uses. -/
structure GvnExecution (input optimized : ssa.SsaProgram) (fi : Std.Usize) (removed : Std.U32) where
  original : ssa.SsaFunction
  afterSubst : ssa.SsaFunction
  updated : ssa.SsaFunction
  domFolded : Std.U32
  orderedBlocks : alloc.vec.Vec Std.U32
  segments : opt.cfg.SegCfg
  capacity : Std.Usize
  initialTable : alloc.vec.Vec Std.U32
  initialAliases : alloc.vec.Vec ssa.ValId
  initialMarks : alloc.vec.Vec (alloc.vec.Vec Bool)
  scanned : alloc.vec.Vec ssa.SsaBlock
  compacted : alloc.vec.Vec ssa.SsaBlock
  aliases : alloc.vec.Vec ssa.ValId
  marks : alloc.vec.Vec (alloc.vec.Vec Bool)
  resolved : Slice ssa.ValId
  sourceAt : input.functions.val[fi.val]? = some original
  blockOrder : opt.cfg.rpo original = ok orderedBlocks
  segmentGraph : opt.cfg.build_seg original = ok segments
  initializeAliases : opt.rewrite.identity_subst original.val_types.len = ok initialAliases
  initializeMarks : alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneBool)
    (alloc.vec.Vec.new (alloc.vec.Vec Bool)) original.blocks.len (alloc.vec.Vec.new Bool) = ok initialMarks
  scan : opt.gvn.gvn_loop2 original.id original.mod_atom original.fun_atom original.arity
    original.conv original.param_types original.ret_types original.blocks original.val_types
    orderedBlocks segments capacity initialTable (alloc.vec.Vec.new opt.gvn.Entry)
    initialAliases 0#u32 initialMarks 0#usize = ok (scanned, aliases, removed, marks)
  compaction : opt.gvn.gvn_loop3 scanned marks 0#usize = ok compacted
  substitution : opt.rewrite.apply_subst { original with blocks := compacted } aliases.slice =
    ok (afterSubst, resolved)
  domBranches : opt.fold.fold_dom_branches afterSubst = ok (domFolded, updated)
  output : optimized = { input with functions := input.functions.set fi updated }

theorem production_gvn_execution {input optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} (actual : opt.gvn.gvn input fi = ok (removed, optimized)) :
    Nonempty (GvnExecution input optimized fi removed) := by
  unfold opt.gvn.gvn at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨original, put⟩, lookup, actual⟩ := actual
  obtain ⟨inside, atFunction, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ lookup
  change Std.bind (opt.cfg.rpo original) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨rpo, ordered, actual⟩ := actual
  change Std.bind (opt.cfg.build_seg original) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨segments, segmented, actual⟩ := actual
  change Std.bind (opt.gvn.gvn_loop0 original 0#usize 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨parts, counted, actual⟩ := actual
  obtain ⟨total, sameParts⟩ := gvn_count_keeps_function original counted
  subst parts
  change Std.bind (opt.gvn.gvn_loop1 16#usize total) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨capacity, _, actual⟩ := actual
  change Std.bind (alloc.vec.Vec.resize core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) capacity 0#u32) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨table, _, actual⟩ := actual
  change Std.bind (opt.rewrite.identity_subst original.val_types.len) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨aliases, identity, actual⟩ := actual
  change Std.bind (alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneBool)
    (alloc.vec.Vec.new (alloc.vec.Vec Bool)) original.blocks.len (alloc.vec.Vec.new Bool)) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨gone, initialized, actual⟩ := actual
  change Std.bind (opt.gvn.gvn_loop2 original.id original.mod_atom original.fun_atom original.arity
    original.conv original.param_types original.ret_types original.blocks original.val_types
    rpo segments capacity table (alloc.vec.Vec.new _) aliases 0#u32 gone 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨substituted, aliases', count, gone'⟩, scanned, actual⟩ := actual
  change Std.bind (opt.gvn.gvn_loop3 substituted gone' 0#usize) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨compacted, compactedOK, actual⟩ := actual
  change Std.bind (lift aliases'.deref_mut) _ = _ at actual
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at actual
  change Std.bind (opt.rewrite.apply_subst { original with blocks := compacted } aliases'.slice) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨afterSubst, resolved⟩, applied, actual⟩ := actual
  change Std.bind (opt.fold.fold_dom_branches afterSubst) _ = _ at actual
  rw [bind_eq_ok] at actual
  obtain ⟨⟨domFolded, updated⟩, domRun, actual⟩ := actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective actual)
  exact ⟨⟨original, afterSubst, updated, domFolded, rpo, segments, capacity, table, aliases, gone,
    substituted, compacted, aliases', gone', resolved,
    (List.getElem?_eq_getElem inside).trans (congrArg some atFunction.symm),
    ordered, segmented, identity, initialized, scanned, compactedOK, applied, domRun, rfl⟩⟩

/-- A successful production GVN run changes the blocks at one function
index. Its ID, module, arity, ABI and value types remain those of the input. -/
theorem production_gvn_preserves_function {input optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} (actual : opt.gvn.gvn input fi = ok (removed, optimized)) :
    ∃ original blocks, input.functions.val[fi.val]? = some original ∧
      optimized = { input with functions := input.functions.set fi { original with blocks } } := by
  obtain ⟨execution⟩ := production_gvn_execution actual
  obtain ⟨blocks, sameSubst⟩ := production_substitution_preserves_function execution.substitution
  have sameDom := (Fold.fold_dom_branches_spec execution.domBranches).1
  have sameFunction : execution.updated = { execution.original with blocks := execution.updated.blocks } := by
    cases h : execution.updated
    rw [h] at sameDom
    dsimp only at sameDom
    rw [sameSubst] at sameDom
    cases sameDom
    rfl
  exact ⟨execution.original, execution.updated.blocks, execution.sourceAt, execution.output.trans
    (congrArg (fun f => { input with functions := input.functions.set fi f }) sameFunction)⟩

/-- Run the extracted Rust GVN and translate both programs. Builtin
linkage is preserved independently of the location of surviving code. -/
theorem production_preserves_linkage {core optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} {externals : Exports} {source target : Program}
    (actual : opt.gvn.gvn core fi = ok (removed, optimized))
    (before : Extracted.CoreToFullSsa.program (funIndex := none) core externals = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized externals = some target) :
    target.atomTable = source.atomTable := by
  obtain ⟨_, rfl⟩ := Extracted.Gvn.gvn_program_frame actual
  exact (Extracted.CoreToFullSsa.program_tables after).1.trans
    (Extracted.CoreToFullSsa.program_tables before).1.symm

/-- Equal production GVN keys identify the same slot in the literal arena. -/
theorem production_literal_key_agrees {types : Slice ssa.ValType} {key : opt.gvn.Key}
    {representative duplicate : ssa.ValId} {first second : Std.U32}
    (original : opt.gvn.key_of types (.ConstLiteral representative first) = ok (some (key, representative)))
    (redundant : opt.gvn.key_of types (.ConstLiteral duplicate second) = ok (some (key, duplicate))) :
    first = second := by
  have same := production_keys_same_operands original redundant
  have widened := congrArg UScalar.val (Prod.mk.inj (Prod.mk.inj (Option.some.inj same)).2).1
  exact UScalar.eq_of_val_eq (by simpa using widened)

/-- The extracted GVN changes blocks and retains the decoded literal arena. -/
theorem production_gvn_literal_table {core optimized : ssa.SsaProgram} {fi : Std.Usize}
    {removed : Std.U32} (actual : opt.gvn.gvn core fi = ok (removed, optimized)) :
    literalTable optimized = literalTable core := by
  obtain ⟨_, _, _, rfl⟩ := production_gvn_preserves_function actual
  exact Extracted.CoreToFullSsa.literalTable_congr rfl

/-- A translated duplicate literal can be replayed from the cached representative.
The key and the original program's arena determine exactly the same value. -/
theorem production_literal_duplicate_step (runtime : Runtime World) (code : Program) (state : State World)
    {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {representative duplicate : ssa.ValId} {first second : Std.U32} {key : opt.gvn.Key} {body : Block}
    (repKey : opt.gvn.key_of f.val_types.deref (.ConstLiteral representative first) =
      ok (some (key, representative)))
    (dupKey : opt.gvn.key_of f.val_types.deref (.ConstLiteral duplicate second) =
      ok (some (key, duplicate)))
    (translated : instr f base entry (.ConstLiteral duplicate second) (programLink (funIndex := none) core) = some body)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry (.ConstLiteral duplicate second) (programLink (funIndex := none) core))
    (cached : ∀ value, (literalTable core)[first.val]? = some (some value) →
      state.frame.regs (slot entry representative) = some value) :
    step runtime code state = .next []
      (state.advance.withRegs (restoreAlias state.frame.regs (slot entry duplicate) (slot entry representative))) := by
  obtain rfl := production_literal_key_agrees repKey dupKey
  obtain ⟨value, found, executed⟩ := step_literal runtime code state translated placed
  have representativeValue := cached value found
  rw [executed]
  congr 2
  funext register
  by_cases atDuplicate : register = slot entry duplicate
  · simp [RegFile.write, restoreAlias, atDuplicate, representativeValue]
  · simp [RegFile.write, restoreAlias, atDuplicate, Ne.symm atDuplicate]

end BeamcProofs.Opt.FullPassSound.Gvn
