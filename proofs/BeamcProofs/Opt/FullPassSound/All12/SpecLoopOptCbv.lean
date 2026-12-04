import BeamcProofs.Opt.FullPassSound.All12.SpecLoopRound1Cbv

namespace BeamcProofs.Opt.FullPassSound.SpecLoopOptCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopPrepCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopRound1Cbv

/-! # Wave 3.6y Staged Optimizer Evaluation (Part 3: `scalar_round 2`, `opt_finish`, & Full Assembly) -/

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6yOptBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6yOptBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def w6yOptCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6yOptCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6yOptCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    w6yOptCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6yOptCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6yOptCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6yOptSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6yOptCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6yOptCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem w6yOptExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (w6yOptCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, w6yOptCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem w6yOptPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6yOptBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6yOptMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6yOptUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6yOptU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6yOptScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6yOptScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6yOptIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6yOptIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem w6yOptScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem w6yOptIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yOptI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yOptI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yOptI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yOptI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yOptI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem w6yOptUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6yOptU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6yOptU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6yOptU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6yOptU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6yOptU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem w6yOptIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem w6yOptUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem w6yOptOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem w6yOptOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

private theorem bumpR2_pre0 :
    opt.scalar_pre bumpRunAfterRound1.p bumpRunAfterRound1.fx 0#usize bumpRunAfterRound1.st =
      ok (bumpRunAfterRound2.p, bumpRunAfterRound2.fx, bumpRunAfterRound2.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_post0 :
    opt.scalar_post bumpRunAfterRound2.p bumpRunAfterRound2.fx 0#usize bumpRunAfterRound2.st =
      ok (bumpRunAfterRound2.p, bumpRunAfterRound2.fx, bumpRunAfterRound2.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_pre1 :
    opt.scalar_pre bumpRunAfterRound2.p bumpRunAfterRound2.fx 1#usize bumpRunAfterRound2.st =
      ok (bumpRunAfterRound2.p, bumpRunAfterRound2.fx, bumpRunAfterRound2.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_post1 :
    opt.scalar_post bumpRunAfterRound2.p bumpRunAfterRound2.fx 1#usize bumpRunAfterRound2.st =
      ok (bumpRunAfterRound2.p, bumpRunAfterRound2.fx, bumpRunAfterRound2.st) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_end :
    opt.opt_end_round bumpRunAfterRound2 2#u32 = ok bumpRunAfterRound2 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_add0 : 0#usize + 1#usize = ok 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_add1 : 1#usize + 1#usize = ok 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_len1 : alloc.vec.Vec.len bumpRunAfterRound1.p.functions = 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_len2 : alloc.vec.Vec.len bumpRunAfterRound2.p.functions = 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpR2_lt02 : (0#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR2_lt12 : (1#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR2_not_lt22 : ¬ (2#usize < 2#usize) := by
  rcases System.Platform.numBits_eq with h | h <;> decide

private theorem bumpR2_ne21 : ¬ (2#u32 = 1#u32) := by decide

private theorem bumpRound2_eval :
    opt.scalar_round bumpRunAfterRound1 2#u32 = ok bumpRunAfterRound2 := by
  have hstep0 : opt.scalar_round_loop.body 2#u32 bumpRunAfterRound1 0#usize =
      ok (ControlFlow.cont (bumpRunAfterRound2, 1#usize)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR2_len1, bumpR2_lt02, ↓reduceIte, bumpR2_pre0, Aeneas.Std.bind_ok, bumpR2_ne21]
    change (do
      let (sp1, f1, os1) ← opt.scalar_post bumpRunAfterRound2.p bumpRunAfterRound2.fx 0#usize bumpRunAfterRound2.st
      let i2 ← 0#usize + 1#usize
      ok (ControlFlow.cont ({ bumpRunAfterRound2 with p := sp1, fx := f1, st := os1 }, i2))) = _
    simp only [bind_tc_eq, bumpR2_post0, Aeneas.Std.bind_ok, bumpR2_add0]
  have hstep1 : opt.scalar_round_loop.body 2#u32 bumpRunAfterRound2 1#usize =
      ok (ControlFlow.cont (bumpRunAfterRound2, 2#usize)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR2_len2, bumpR2_lt12, ↓reduceIte, bumpR2_pre1, Aeneas.Std.bind_ok, bumpR2_ne21]
    change (do
      let (sp1, f1, os1) ← opt.scalar_post bumpRunAfterRound2.p bumpRunAfterRound2.fx 1#usize bumpRunAfterRound2.st
      let i2 ← 1#usize + 1#usize
      ok (ControlFlow.cont ({ bumpRunAfterRound2 with p := sp1, fx := f1, st := os1 }, i2))) = _
    simp only [bind_tc_eq, bumpR2_post1, Aeneas.Std.bind_ok, bumpR2_add1]
  have hstep2 : opt.scalar_round_loop.body 2#u32 bumpRunAfterRound2 2#usize =
      ok (ControlFlow.done (bumpRunAfterRound2.p.atom_table, bumpRunAfterRound2.p.functions,
        bumpRunAfterRound2.p.exports, bumpRunAfterRound2.p.literals, bumpRunAfterRound2.p.on_load,
        bumpRunAfterRound2.p.records, bumpRunAfterRound2.fx, bumpRunAfterRound2.st,
        bumpRunAfterRound2.origin, bumpRunAfterRound2.input_bad, bumpRunAfterRound2.keys,
        bumpRunAfterRound2.specs, bumpRunAfterRound2.no_spec, bumpRunAfterRound2.fell_back,
        bumpRunAfterRound2.empty)) := by
    unfold opt.scalar_round_loop.body
    simp only [bumpR2_len2, bumpR2_not_lt22, ↓reduceIte]
  unfold opt.scalar_round opt.scalar_round_loop
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep0, Aeneas.Std.bind_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep1, Aeneas.Std.bind_ok]
  rw [Aeneas.Std.loop.eq_1]
  simp only [hstep2, Aeneas.Std.bind_ok]
  exact bumpR2_end

private theorem bumpFinish_eval :
    opt.opt_finish bumpRunAfterRound2 bumpBeforeProg emptyProgramWitness =
      ok (bumpAfterProg, bumpExpectedStats) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpScalarLoop_step (run1 run2 : opt.OptRun) (r r' : U32)
    (hlt : r < 3#u32) (hround : opt.scalar_round run1 r = ok run2) (hadd : r + 1#u32 = ok r') :
    opt.optimize_program_with_stats_loop run1 r = opt.optimize_program_with_stats_loop run2 r' := by
  unfold opt.optimize_program_with_stats_loop
  rw [Aeneas.Std.loop.eq_1]
  simp only [opt.optimize_program_with_stats_loop.body, w6yOptScalarRounds, hlt, ↓reduceIte,
    hround, hadd, Aeneas.Std.bind_ok]

private theorem bumpScalarLoop_eval :
    opt.optimize_program_with_stats_loop bumpRunAfterPrep 0#u32 = ok bumpRunAfterRound2 := by
  rw [bumpScalarLoop_step bumpRunAfterPrep bumpRunAfterRound0 0#u32 1#u32 (by decide) bumpRound0_eval (by cbv)]
  rw [bumpScalarLoop_step bumpRunAfterRound0 bumpRunAfterRound1 1#u32 2#u32 (by decide) bumpRound1_eval (by cbv)]
  rw [bumpScalarLoop_step bumpRunAfterRound1 bumpRunAfterRound2 2#u32 3#u32 (by decide) bumpRound2_eval (by cbv)]
  unfold opt.optimize_program_with_stats_loop
  rw [Aeneas.Std.loop.eq_1]
  have hnot : ¬ (3#u32 < 3#u32) := by decide
  simp only [opt.optimize_program_with_stats_loop.body, w6yOptScalarRounds, hnot, ↓reduceIte,
    Aeneas.Std.bind_ok]

/-- Real Aeneas-extracted parameter-free `opt.optimize_program_with_stats`
evaluated on `bumpBeforeProg` + `emptyProgramWitness`: triggers
`spec_loops = 1#u32`, `boxes_sunk = 1#u32`, `licm_hoisted = 2#u32`,
`gvn_removed = 1#u32`, and `fell_back = false`, assembled from the staged
`cbv` lemmas above. -/
theorem bumpOpt_withStats_eval :
    opt.optimize_program_with_stats bumpBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (bumpAfterProg, bumpExpectedStats)) := by
  unfold opt.optimize_program_with_stats
  have hstage := bumpStage1_eval
  obtain ⟨r, hr, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
  rw [hr, Aeneas.Std.bind_ok]
  obtain ⟨cf, hcf, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
  rw [hcf, Aeneas.Std.bind_ok]
  cases cf with
  | Break _ => simp at hstage
  | Continue val =>
    obtain ⟨v1, h1, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
    obtain ⟨v2, h2, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
    obtain ⟨v3, h3, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
    obtain ⟨v4, h4, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
    obtain ⟨v5, h5, hstage⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
    obtain ⟨v6, h6, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstage
    simp only [h1, h2, h3, h4, h5, h6, h7, Aeneas.Std.bind_ok, bumpRoundsEnabled_eval, ite_true,
      bumpScalarLoop_eval, bumpFinish_eval]

/-- Corollary for `opt.optimize_program` on `bumpBeforeProg` + `emptyProgramWitness`. -/
theorem bumpOpt_eval :
    opt.optimize_program bumpBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok bumpAfterProg) :=
  optimize_program_with_stats_ok_implies_optimize_program_ok bumpOpt_withStats_eval

end CbvEvals

end BeamcProofs.Opt.FullPassSound.SpecLoopOptCbv
