import BeamcProofs.Opt.FullPassSound.All12.LicmCheckedFactsCbv

namespace BeamcProofs.Opt.FullPassSound.LicmOptCbv

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
open BeamcProofs.Opt.FullPassSound.LicmCheckedFactsCbv

/-! # Wave 3.6x Staged `opt.optimize_program_with_stats` (`tco` + `licm`) `cbv` Evaluation

Evaluates the real parameter-free Aeneas-extracted top-level optimizer
`opt.optimize_program_with_stats ret15BeforeProg emptyProgramWitness` in five
compact, independently type-checked stages (`opt_begin..opt_prepare_rounds`,
`scalar_round 0`, `scalar_round 1`, `scalar_round 2`, and `opt_finish`),
assembling `ret15Opt_withStats_eval` (`tco_loops = 1`, `licm_hoisted = 1`,
`fell_back = false`) cleanly with low memory and fast CI build time. -/

/-- `m:ret15/1` after `opt_inline_tco` and `opt_prepare_rounds` (`tco_loops = 1`),
before `opt.licm` hoists `ConstSmall 1 15` and `ConstSmall 3 1` out of loop header `b3`. -/
def ret15PrepFn : ssa.SsaFunction :=
  { ret15BeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [5#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 3#u32 (alloc.vec.Vec.from [5#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Jump 3#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .RedsCheck 1#u32,
              .ConstSmall 1#u32 15#i64,
              .UnboxI64 2#u32 0#u32 2#u32,
              .ConstSmall 3#u32 1#i64,
              .CmpEq 4#u32 2#u32 3#u32 ] (by scalar_tac)
          term := .Branch 4#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .I64, .I64, .Bool, .Term] (by scalar_tac) }

/-- `m:ret15/1` after `scalar_round 0`: `opt.licm` has hoisted `ConstSmall 1 15`
and `ConstSmall 3 1` from loop header `b3` into preheader `b0` (`licm_hoisted = 2`).
Fixed point for rounds 1 and 2. -/
def ret15Round0Fn : ssa.SsaFunction :=
  { ret15BeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [5#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 1#u32 15#i64,
              .ConstSmall 3#u32 1#i64 ] (by scalar_tac)
          term := .Jump 3#u32 (alloc.vec.Vec.from [5#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Jump 3#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 3#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .RedsCheck 1#u32,
              .UnboxI64 2#u32 0#u32 2#u32,
              .CmpEq 4#u32 2#u32 3#u32 ] (by scalar_tac)
          term := .Branch 4#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .I64, .I64, .Bool, .Term] (by scalar_tac) }

/-- Intermediate `OptRun` state immediately after `opt_prepare_rounds`. -/
def ret15RunAfterPrep : opt.OptRun :=
  { p := { ret15BeforeProg with functions := alloc.vec.Vec.from [ret15PrepFn] (by scalar_tac) }
    fx :=
      { vals := alloc.vec.Vec.from
          [alloc.vec.Vec.from
            [.Any, .SmallInt 15#i64 15#i64,
             .SmallInt (-576460752303423488)#i64 576460752303423487#i64,
             .SmallInt 1#i64 1#i64, .Boolean, .Any] (by scalar_tac)] (by scalar_tac)
        rets := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any] (by scalar_tac)] (by scalar_tac)
        exec := alloc.vec.Vec.from [{ words := alloc.vec.Vec.from [15#u64] (by scalar_tac) }] (by scalar_tac)
        accepted := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) } }
    st := { ret15ExpectedStats with licm_hoisted := 0#u32 }
    origin := alloc.vec.Vec.from [0#u32] (by scalar_tac)
    input_bad := { words := alloc.vec.Vec.from [0#u64] (by scalar_tac) }
    keys := alloc.vec.Vec.new _
    specs := alloc.vec.Vec.new _
    no_spec := { words := alloc.vec.Vec.from [0#u64, 0#u64] (by scalar_tac) }
    fell_back := false
    empty := false }

/-- Intermediate `OptRun` state after `scalar_round 0` (`licm_hoisted = 2`),
which is also a fixed point of `scalar_round 1` and `scalar_round 2`. -/
def ret15RunAfterRound0 : opt.OptRun :=
  { ret15RunAfterPrep with
    p := { ret15BeforeProg with functions := alloc.vec.Vec.from [ret15Round0Fn] (by scalar_tac) }
    st := ret15ExpectedStats }

section CbvEvals

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveW6xOptBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6xOptBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def w6xOptCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (w6xOptCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem w6xOptCloneList_eq {T : Type} (c : T → Result T) (l : List T) :
    w6xOptCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [w6xOptCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [w6xOptCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem w6xOptSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (w6xOptCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, w6xOptCloneList_eq, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]

@[local cbv_eval] private theorem w6xOptExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (w6xOptCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, w6xOptCloneList_eq, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl

@[local cbv_eval] private theorem w6xOptPureEq {α : Type} (x : α) : (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem w6xOptBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem w6xOptMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem w6xOptUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem w6xOptU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem w6xOptScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem w6xOptScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem w6xOptIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem w6xOptIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem w6xOptScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem w6xOptIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6xOptI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6xOptI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6xOptI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6xOptI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6xOptI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem w6xOptUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem w6xOptU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem w6xOptU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem w6xOptU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem w6xOptU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem w6xOptU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem w6xOptIScalarDecEq (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem w6xOptUScalarDecEq (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem w6xOptOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem w6xOptOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by simp [Aeneas.Std.Option.ofResult]

private theorem ret15Stage1_eval :
    (do
      let r ← opt.opt_begin ret15BeforeProg emptyProgramWitness
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let val1 ← opt.opt_fold val
        let val2 ← opt.opt_checkpoint val1
        let val3 ← opt.opt_inline_tco val2
        let val4 ← opt.opt_checkpoint val3
        let val5 ← opt.opt_sroa_dualabi val4 emptyProgramWitness
        let val6 ← opt.opt_checkpoint val5
        opt.opt_prepare_rounds val6
      | core.ops.control_flow.ControlFlow.Break _ => fail .panic) = ok ret15RunAfterPrep := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem ret15Round0_eval :
    opt.scalar_round ret15RunAfterPrep 0#u32 = ok ret15RunAfterRound0 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem ret15Round1_eval :
    opt.scalar_round ret15RunAfterRound0 1#u32 = ok ret15RunAfterRound0 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem ret15Round2_eval :
    opt.scalar_round ret15RunAfterRound0 2#u32 = ok ret15RunAfterRound0 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem ret15Finish_eval :
    opt.opt_finish ret15RunAfterRound0 ret15BeforeProg emptyProgramWitness =
      ok (ret15AfterProg, ret15ExpectedStats) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem ret15RoundsEnabled_eval :
    opt.rounds_enabled ret15RunAfterPrep = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem ret15ScalarLoop_step (run1 run2 : opt.OptRun) (r r' : U32)
    (hlt : r < 3#u32) (hround : opt.scalar_round run1 r = ok run2) (hadd : r + 1#u32 = ok r') :
    opt.optimize_program_with_stats_loop run1 r = opt.optimize_program_with_stats_loop run2 r' := by
  unfold opt.optimize_program_with_stats_loop
  rw [Aeneas.Std.loop.eq_1]
  simp only [opt.optimize_program_with_stats_loop.body, w6xOptScalarRounds, hlt, ↓reduceIte,
    hround, hadd, Aeneas.Std.bind_ok]

private theorem ret15ScalarLoop_eval :
    opt.optimize_program_with_stats_loop ret15RunAfterPrep 0#u32 = ok ret15RunAfterRound0 := by
  rw [ret15ScalarLoop_step ret15RunAfterPrep ret15RunAfterRound0 0#u32 1#u32 (by decide) ret15Round0_eval (by cbv)]
  rw [ret15ScalarLoop_step ret15RunAfterRound0 ret15RunAfterRound0 1#u32 2#u32 (by decide) ret15Round1_eval (by cbv)]
  rw [ret15ScalarLoop_step ret15RunAfterRound0 ret15RunAfterRound0 2#u32 3#u32 (by decide) ret15Round2_eval (by cbv)]
  unfold opt.optimize_program_with_stats_loop
  rw [Aeneas.Std.loop.eq_1]
  have hnot : ¬ (3#u32 < 3#u32) := by decide
  simp only [opt.optimize_program_with_stats_loop.body, w6xOptScalarRounds, hnot, ↓reduceIte,
    Aeneas.Std.bind_ok]

/-- Real Aeneas-extracted parameter-free `opt.optimize_program_with_stats`
evaluated on `ret15BeforeProg` + `emptyProgramWitness`: triggers
`tco_loops = 1#u32` and `licm_hoisted = 1#u32` with `fell_back = false`,
assembled from the five staged `cbv` lemmas above. -/
theorem ret15Opt_withStats_eval :
    opt.optimize_program_with_stats ret15BeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (ret15AfterProg, ret15ExpectedStats)) := by
  unfold opt.optimize_program_with_stats
  have hstage := ret15Stage1_eval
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
    simp only [h1, h2, h3, h4, h5, h6, h7, Aeneas.Std.bind_ok, ret15RoundsEnabled_eval, ite_true,
      ret15ScalarLoop_eval, ret15Finish_eval]

/-- Corollary for `opt.optimize_program` on `ret15BeforeProg` + `emptyProgramWitness`. -/
theorem ret15Opt_eval :
    opt.optimize_program ret15BeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok ret15AfterProg) :=
  optimize_program_with_stats_ok_implies_optimize_program_ok ret15Opt_withStats_eval

end CbvEvals

end BeamcProofs.Opt.FullPassSound.LicmOptCbv
