import BeamcProofs.Opt.FullPassSound.All12.SpecLoopPrepCbv

namespace BeamcProofs.Opt.FullPassSound.SpecLoopRound1Cbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopPrepCbv

/-! # Wave 3.6y Staged Optimizer Evaluation (Part 2: `scalar_round 1` — `spec_loops = 1`, `boxes_sunk = 1`, `gvn_removed = 1`) -/

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6yR1Bits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6yR1BitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def w6yR1CloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6yR1CloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6yR1CloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    w6yR1CloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6yR1CloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6yR1CloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6yR1SliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6yR1CloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6yR1CloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem w6yR1ExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (w6yR1CloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, w6yR1CloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem w6yR1PureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6yR1BindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6yR1MonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6yR1UsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6yR1U32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6yR1ScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6yR1ScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6yR1IntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6yR1IntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem w6yR1IsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yR1I64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yR1I32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yR1I16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yR1I8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yR1I128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem w6yR1UsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yR1U64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yR1U32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yR1U16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yR1U8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yR1U128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem w6yR1IScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem w6yR1UScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem w6yR1OptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem w6yR1OptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

/-- Intermediate `fn 0` right after `opt.scalar_spec` in Round 1 (`spec_loops = 1`),
before `opt.scalar_post` runs `gvn` (`gvn_removed = 1`) and `sink_boxes` (`boxes_sunk = 1`). -/
private def bumpR1Spec0Fn0 : ssa.SsaFunction :=
  { bumpRound1Fn0 with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 2#u32 1#i64,
              .ConstSmall 5#u32 1#i64,
              .UnboxI64 11#u32 0#u32 6#u32,
              .ConstSmall 13#u32 1#i64 ] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.from [11#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [8#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .BoxI64 1#u32 8#u32,
              .RedsCheck 1#u32,
              .UnboxI64 4#u32 1#u32 4#u32,
              .Add 9#u32 8#u32 13#u32 (some 5#u32),
              .BoxI64 3#u32 9#u32,
              .CmpEq 6#u32 4#u32 5#u32 ] (by scalar_tac)
          term := .Branch 6#u32 3#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [9#u32] (by scalar_tac)) },
        { id := 4#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.Add 7#u32 1#u32 2#u32 none] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [7#u32] (by scalar_tac)) },
        { id := 5#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.BoxI64 10#u32 8#u32] (by scalar_tac)
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [10#u32, 2#u32, 5#u32] (by scalar_tac)) },
        { id := 6#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .TailCallDirect 1#u32 (alloc.vec.Vec.from [0#u32, 2#u32, 5#u32] (by scalar_tac)) } ] (by scalar_tac) }

/-- Intermediate `OptRun` right after `opt.scalar_spec` on `fn 0` in Round 1. -/
private def bumpRunR1AfterSpec0 : opt.OptRun :=
  { bumpRunAfterRound1 with
    p := { bumpBeforeProg with functions := alloc.vec.Vec.from [bumpR1Spec0Fn0, bumpAfterFn1] (by scalar_tac) }
    st := { bumpExpectedStats with gvn_removed := 0#u32, boxes_sunk := 0#u32 } }

private theorem bumpR1_pre0 :
    opt.scalar_pre bumpRunAfterRound0.p bumpRunAfterRound0.fx 0#usize bumpRunAfterRound0.st =
      ok (bumpRunAfterRound0.p, bumpRunAfterRound0.fx, bumpRunAfterRound0.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_spec0 :
    opt.scalar_spec bumpRunAfterRound0 0#usize = ok bumpRunR1AfterSpec0 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_post0 :
    opt.scalar_post bumpRunR1AfterSpec0.p bumpRunR1AfterSpec0.fx 0#usize bumpRunR1AfterSpec0.st =
      ok (bumpRunAfterRound1.p, bumpRunAfterRound1.fx, bumpRunAfterRound1.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bumpR1_pre1 :
    opt.scalar_pre bumpRunAfterRound1.p bumpRunAfterRound1.fx 1#usize bumpRunAfterRound1.st =
      ok (bumpRunAfterRound1.p, bumpRunAfterRound1.fx, bumpRunAfterRound1.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_spec1 :
    opt.scalar_spec bumpRunAfterRound1 1#usize = ok bumpRunAfterRound1 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem bumpR1_post1 :
    opt.scalar_post bumpRunAfterRound1.p bumpRunAfterRound1.fx 1#usize bumpRunAfterRound1.st =
      ok (bumpRunAfterRound1.p, bumpRunAfterRound1.fx, bumpRunAfterRound1.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_end :
    opt.opt_end_round bumpRunAfterRound1 1#u32 = ok bumpRunAfterRound1 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_add0 : 0#usize + 1#usize = ok 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_add1 : 1#usize + 1#usize = ok 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_len0 : alloc.vec.Vec.len bumpRunAfterRound0.p.functions = 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_len1 : alloc.vec.Vec.len bumpRunAfterRound1.p.functions = 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR1_lt01 : (0#usize < 1#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR1_lt12 : (1#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR1_not_lt22 : ¬ (2#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

/-- `scalar_round 1` on `bumpRunAfterRound0`: fires `opt.spec.spec_loops`
(`spec_loops = 1`, cloning generic `Term` resume worker `fn 1` with overflow deopt
block `b5` and preheader deopt block `b6`), `opt.sink.sink_boxes` (`boxes_sunk = 1`,
sinking `BoxI64 3 9` into exit block `b2`), and `opt.gvn` (`gvn_removed = 1`). -/
theorem bumpRound1_eval :
    opt.scalar_round bumpRunAfterRound0 1#u32 = ok bumpRunAfterRound1 := by
  have hstep0 : opt.scalar_round_loop.body 1#u32 bumpRunAfterRound0 0#usize =
      ok (ControlFlow.cont (bumpRunAfterRound1, 1#usize)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR1_len0, bumpR1_lt01, ↓reduceIte, bumpR1_pre0, Aeneas.Std.bind_ok]
    change (do
      let run1 ← opt.scalar_spec bumpRunAfterRound0 0#usize
      let (sp1, f1, os1) ← opt.scalar_post run1.p run1.fx 0#usize run1.st
      let i2 ← 0#usize + 1#usize
      ok (ControlFlow.cont ({ run1 with p := sp1, fx := f1, st := os1 }, i2))) = _
    simp only [bind_tc_eq, bumpR1_spec0, Aeneas.Std.bind_ok, bumpR1_post0, bumpR1_add0]
    rfl
  have hstep1 : opt.scalar_round_loop.body 1#u32 bumpRunAfterRound1 1#usize =
      ok (ControlFlow.cont (bumpRunAfterRound1, 2#usize)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR1_len1, bumpR1_lt12, ↓reduceIte, bumpR1_pre1, Aeneas.Std.bind_ok]
    change (do
      let run1 ← opt.scalar_spec bumpRunAfterRound1 1#usize
      let (sp1, f1, os1) ← opt.scalar_post run1.p run1.fx 1#usize run1.st
      let i2 ← 1#usize + 1#usize
      ok (ControlFlow.cont ({ run1 with p := sp1, fx := f1, st := os1 }, i2))) = _
    simp only [bind_tc_eq, bumpR1_spec1, Aeneas.Std.bind_ok, bumpR1_post1, bumpR1_add1]
  have hstep2 : opt.scalar_round_loop.body 1#u32 bumpRunAfterRound1 2#usize =
      ok (ControlFlow.done (bumpRunAfterRound1.p.atom_table, bumpRunAfterRound1.p.functions,
        bumpRunAfterRound1.p.exports, bumpRunAfterRound1.p.literals, bumpRunAfterRound1.p.on_load,
        bumpRunAfterRound1.p.records, bumpRunAfterRound1.fx, bumpRunAfterRound1.st,
        bumpRunAfterRound1.origin, bumpRunAfterRound1.input_bad, bumpRunAfterRound1.keys,
        bumpRunAfterRound1.specs, bumpRunAfterRound1.no_spec, bumpRunAfterRound1.fell_back,
        bumpRunAfterRound1.empty)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR1_len1, bumpR1_not_lt22, ↓reduceIte]
  unfold opt.scalar_round opt.scalar_round_loop
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep0, Aeneas.Std.bind_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep1, Aeneas.Std.bind_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep2, Aeneas.Std.bind_ok]
  exact bumpR1_end

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SpecLoopRound1Cbv
