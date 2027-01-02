import BeamcProofs.CertCheck.SegprodOrigin
import BeamcProofs.CertCheck.SegprodEvent

/-!
# A refused runtime or function call has a nonzero code (OPEN-SIDE, SEGPROD, P4)

`walk` and `run_tasks` keep a refusal in `err` and return it when `err != 0`. So on a produced segment a recorded call
was refused with code 0 at most (`SegprodLinkWalk.NoErr`), and `one_op` refuses a `CallRt` other than `Raise`, a
`GrowStack` and a `CallFunc` with an `ERR_*` constant, none of them 0: `one_op_nz_CallRt`, `one_op_nz_GrowStack`,
`one_op_nz_CallFunc`. Hence no event step's call was refused (`EventTgt.rt_step`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- A refusal's code is not 0. -/
abbrev ErrNZ {T : Type} (r : core.result.Result T U16) : Prop := ∀ e, r = .Err e → e ≠ 0#u16

theorem errNZ_err {T : Type} {c : U16} (h : c ≠ 0#u16) : ErrNZ (.Err c : core.result.Result T U16) := by
  intro e he
  cases he
  exact h

/-- `?` hands the code on. -/
theorem ErrNZ.residual {S T : Type} {r : core.result.Result S U16} {res : core.result.Result Never U16}
    {r' : core.result.Result T U16}
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Break res))
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame U16) res = ok r') (n : ErrNZ r) : ErrNZ r' := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
    cases Result.ok_injective hb
  | Err c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
    have e := Result.ok_injective hb
    simp only [core.ops.control_flow.ControlFlow.Break.injEq] at e
    subst e
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have ev : c = v := Result.ok_injective hv
    subst ev
    rw [← Result.ok_injective h]
    exact errNZ_err (n _ rfl)

set_option hygiene false in
/-- A leaf of a peeled body: `Ok`, an `ERR_*` constant, a callee's `?`, or a callee's result. -/
macro "nz_leaf" : tactic => `(tactic| (
  first
    | (have e := ok_fst h
       subst e)
    | (have e := Result.ok_injective h
       subst e)
  first
    | (intro _ h0
       cases h0
       done)
    | exact ErrNZ.residual (by assumption) (by assumption) (by assumption)
    | assumption
    | (refine errNZ_err fun h0 => ?_
       have h1 := congrArg UScalar.val h0
       simp [mach_verify.segprod.ERR_SEGMENT_SIZE, mach_verify.segprod.ERR_ARGS_BEYOND_X,
         mach_verify.segprod.ERR_RETS_IN_CTX, mach_verify.segprod.ERR_DIRECT_BIF_KEY,
         mach_verify.segprod.ERR_DIRECT_BIF_ID, mach_verify.segprod.ERR_DIRECT_BIF_ATOM,
         mach_verify.segprod.ERR_DIRECT_BIF_ADMIT,
         mach_verify.segprod.ERR_GC_ROOTS, mach_verify.segprod.ERR_CALLRT,
         mach_verify.segprod.ERR_BIFCMP_EXACT, mach_verify.segprod.ERR_PACKED_MFA,
         mach_verify.segprod.ERR_PACKED_MFA_TAIL, mach_verify.segprod.ERR_PACKED_MFA_NONTAIL,
         mach_verify.segprod.ERR_FRAME, mach_verify.segprod.ERR_CALLIND_UNRESOLVED,
         mach_verify.segprod.ERR_NATIVE_THUNK, mach_verify.segprod.ERR_CALLEE_UNKNOWN,
         mach_verify.segprod.ERR_ARITH_CHECK, mach_verify.segprod.ERR_MISSING_LABEL,
         mach_verify.segprod.ERR_APPLY_ROOTS] at h1
       done)))

set_option hygiene false in
/-- Peel a body, with what is known of each callee's result. -/
macro "nz_auto" : tactic => `(tactic| (
  repeat' (first
    | nz_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (first
         | (have hz := push_step_nz hx)
         | (have hz := push_end_nz hx)
         | (have hz := push_rt_clobbers_nz hx)
         | (have hz := xreg_words_nz hx)
         | (have hz := arg_words_nz hx)
         | (have hz := ret_regs_nz hx)
         | (have hz := direct_bif_fun_nz hx)
         | (have hz := call_bif_direct_nz hx)
         | (have hz := prim_query_call_nz hx)
         | (have hz := arith_call_nz hx)
         | (have hz := rt_row_call_nz hx)
         | (have hz := apply_mfa_tail_nz hx)
         | (have hz := apply_words_nz hx)
         | (have hz := apply_mfa_call_nz hx)
         | skip)
       (try simp only [uncurry_eq] at h2)
       (try simp only at h2)
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

theorem push_step_nz {p : Prod'} {kind : StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    {x : core.result.Result U32 U16 × Prod'} (hx : mach_verify.segprod.push_step p kind ws = ok x) : ErrNZ x.1 := by
  obtain ⟨r, p'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.push_step at h
  nz_auto

theorem push_end_nz {p : Prod'} {e : opt_verify.seg.SegEnd} {x : core.result.Result U32 U16 × Prod'}
    (hx : mach_verify.segprod.push_end p e = ok x) : ErrNZ x.1 := by
  obtain ⟨r, p'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.push_end at h
  nz_auto

theorem push_rt_clobbers_nz {p : Prod'} {first prev : U32} {keep : Slice U32}
    {x : core.result.Result Unit U16 × Prod' × U32 × U32}
    (hx : mach_verify.segprod.push_rt_clobbers p first prev keep = ok x) : ErrNZ x.1 := by
  obtain ⟨r, p', f, v⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.push_rt_clobbers at h
  nz_auto

theorem xreg_words_nz {ar : XA} {n : U32} {x : core.result.Result (alloc.vec.Vec U32) U16 × XA}
    (hx : mach_verify.segprod.xreg_words ar n = ok x) : ErrNZ x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.xreg_words at h
  nz_auto

theorem arg_words_nz {p : Prod'} {ar : XA} {n : U32} {sp : I64}
    {x : core.result.Result (alloc.vec.Vec U32) U16 × XA}
    (hx : mach_verify.segprod.arg_words p ar n sp = ok x) : ErrNZ x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.arg_words at h
  nz_auto

theorem ret_regs_nz {p : Prod'} {n : U32} {x : core.result.Result (alloc.vec.Vec U32) U16}
    (hx : mach_verify.segprod.ret_regs p n = ok x) : ErrNZ x := by
  have h := hx
  clear hx
  unfold mach_verify.segprod.ret_regs at h
  nz_auto

theorem direct_bif_fun_nz {atoms : Slice String} {key : U32} {x : core.result.Result (U32 × U32 × U8) U16}
    (hx : mach_verify.segprod.direct_bif_fun atoms key = ok x) : ErrNZ x := by
  have h := hx
  clear hx
  unfold mach_verify.segprod.direct_bif_fun at h
  nz_auto

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_nz {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {atoms : Slice String} {ar : XA}
    {pos : Usize} {s : I64} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok x) : ErrNZ x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.call_bif_direct at h
  nz_auto

set_option maxHeartbeats 1000000 in
theorem prim_query_call_nz {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec U64}
    {n : U32} {bo : Bool} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : ErrNZ x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.prim_query_call at h
  nz_auto

set_option maxHeartbeats 1000000 in
theorem arith_call_nz {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.arith_call p mf ar pos s row = ok x) : ErrNZ x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.arith_call at h
  nz_auto

set_option maxHeartbeats 2000000 in
theorem rt_row_call_nz {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × Prod' × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : ErrNZ x.1 := by
  unfold mach_verify.segprod.rt_row_call at hx
  obtain ⟨nt, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases o with
  | none => cases Result.ok_injective hx; dsimp only; exact errNZ_err (by simp [mach_verify.segprod.ERR_CALLRT])
  | some r =>
  dsimp only at hx
  obtain ⟨na, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at hx; cases Result.ok_injective hx; dsimp only; exact errNZ_err (by simp [mach_verify.segprod.ERR_CALLRT])
  rw [if_neg hbar] at hx
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at hx
    obtain ⟨b, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_cases hb : b = true
    · rw [if_pos hb] at hx; cases Result.ok_injective hx; dsimp only; exact errNZ_err (by simp [mach_verify.segprod.ERR_CALLRT])
    rw [if_neg hb] at hx
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at hx; cases Result.ok_injective hx; dsimp only; exact errNZ_err (by simp [mach_verify.segprod.ERR_CALLRT])
    rw [if_neg hna0] at hx
    try dsimp only at hx
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at hx; cases Result.ok_injective hx; dsimp only; exact errNZ_err (by simp [mach_verify.segprod.ERR_CALLRT])
    rw [if_neg hlen] at hx
    cases hr : r.result with
    | Own | Resolver =>
      rw [hr] at hx; cases Result.ok_injective hx; dsimp only; exact errNZ_err (by simp [mach_verify.segprod.ERR_CALLRT])
    | Fresh | PrimDispatch =>
      rw [hr] at hx
      have h := hx
      clear hx
      nz_auto
    | Arith =>
      rw [hr] at hx
      obtain ⟨⟨r2, ar1⟩, har, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx
      exact arith_call_nz har
  · rw [if_neg hsus] at hx
    have h := hx
    clear hx
    nz_auto

theorem apply_words_nz {p : Prod'} {ar : XA} {lead : Usize} {n : U32} {s : I64}
    {x : core.result.Result (alloc.vec.Vec U32) U16 × XA}
    (hx : mach_verify.segprod.apply_words p ar lead n s = ok x) : ErrNZ x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_words at h
  nz_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_call`** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`) is refused with an `ERR_*` constant only. -/
theorem apply_mfa_call_nz {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.apply_call p mf ar pos s op lead = ok x) : ErrNZ x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_call at h
  nz_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) is refused with an `ERR_*` constant only. -/
theorem apply_mfa_tail_nz {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {first prev : U32} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA × U32 × U32}
    (hx : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok x) : ErrNZ x.1 := by
  obtain ⟨r, p', ar', first', prev'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_tail at h
  nz_auto

section Ops
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
  {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
  {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
  {r : core.result.Result mach_verify.segprod.Op U16}

set_option maxHeartbeats 2000000 in
/-- A refused `CallRt` other than `Raise`. -/
theorem one_op_nz_CallRt {sym : beamc_core.mach.RtSym} {k} (hs : sym ≠ .Raise)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ErrNZ r := by
  unfold mach_verify.segprod.one_op at h
  cases sym with
  | Raise => exact absurd rfl hs
  | BsStartMatch | BsMatch =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    intro c hr h0
    subst h0
    have body : ∀ {r}, (do
      let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
      let (ms, ar1) ← mach_verify.segprod.reg p ar i sp
      if (match sym with | .BsMatch => true | _ => false) then do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let o ← mach_verify.segprod.const_before mf pos i1
        match o with
        | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
        | some c1 => do
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
          let o1 ← mach_verify.segprod.const_before mf pos i2
          match o1 with
          | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
          | some f => do
            let imm ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) c1
            let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 3#usize
            let o2 ← mach_verify.segprod.const_before mf pos i3
            let (ar2, imm1, args) ←
              match o2 with
              | none => do
                let (i4, ar3) ← mach_verify.segprod.reg p ar1 i3 sp
                let args1 ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i4
                ok (ar3, imm, args1)
              | some bits => do
                let imm2 ← alloc.vec.Vec.push imm bits
                ok (ar1, imm2, alloc.vec.Vec.new U32)
            let imm2 ← alloc.vec.Vec.push imm1 f
            let args1 ← alloc.vec.Vec.push args ms
            let cret ← lift (UScalar.cast .U32 p.ri.cret)
            let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
            let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
            if (match sym with | .BsMatch => true | _ => false) then do
              let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos sp
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier (match sym with | .BsMatch => mach_verify.segprod.B_BS_MATCH | _ => mach_verify.segprod.B_BS_START) imm2 args1 roots) ws1), ar4)
            else
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier (match sym with | .BsMatch => mach_verify.segprod.B_BS_MATCH | _ => mach_verify.segprod.B_BS_START) imm2 args1
                  (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)
      else do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let (i2, ar2) ← mach_verify.segprod.reg p ar1 i1 sp
        let args ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i2
        let args1 ← alloc.vec.Vec.push args ms
        let cret ← lift (UScalar.cast .U32 p.ri.cret)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
        let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
        if (match sym with | .BsMatch => true | _ => false) then do
          let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos sp
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier (match sym with | .BsMatch => mach_verify.segprod.B_BS_MATCH | _ => mach_verify.segprod.B_BS_START) (alloc.vec.Vec.new U64) args1 roots) ws1), ar4)
        else
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier (match sym with | .BsMatch => mach_verify.segprod.B_BS_MATCH | _ => mach_verify.segprod.B_BS_START) (alloc.vec.Vec.new U64) args1
              (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)) = ok (r, ar') → r = .Err 0#u16 → False := by
      intro r hb he
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      all_goals first
        | (simp only [Bool.false_eq_true, ↓reduceIte] at hb
           obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans he))
        | (simp only [↓reduceIte] at hb
           obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           obtain ⟨o, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
           cases o with
           | none =>
             have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
             exact absurd (core.result.Result.Err.inj (e'.1.trans he)) (by unfold mach_verify.segprod.ERR_CALLRT; decide)
           | some c1 =>
             obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
             obtain ⟨o1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
             cases o1 with
             | none =>
               have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
               exact absurd (core.result.Result.Err.inj (e'.1.trans he)) (by unfold mach_verify.segprod.ERR_CALLRT; decide)
             | some f =>
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
               have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans he))
    unfold mach_verify.segprod.bs_call at h1
    split at h1
    · split at h1
      · have e' := Result.ok_injective h1; simp only [Prod.mk.injEq] at e'
        exact absurd (core.result.Result.Err.inj (e'.1.trans hr)) (by unfold mach_verify.segprod.ERR_CALLRT; decide)
      · exact body h1 hr
    · exact body h1 hr
  | _ =>
    try simp only at h
    nz_auto

set_option maxHeartbeats 1000000 in
/-- A refused `GrowStack`. -/
theorem one_op_nz_GrowStack {n}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack n) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ErrNZ r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  nz_auto

/-- **`packed_export_call`** refuses with a nonzero code only. -/
private theorem packed_export_call_nz {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) :
    ErrNZ r := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h1 : i ≥ Slice.len atoms
  · rw [if_pos h1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact errNZ_err (by simp [mach_verify.segprod.ERR_PACKED_MFA_NONTAIL, mach_verify.segprod.ERR_APPLY_ROOTS])
  rw [if_neg h1] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h2 : i2 ≥ Slice.len atoms
  · rw [if_pos h2] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact errNZ_err (by simp [mach_verify.segprod.ERR_PACKED_MFA_NONTAIL, mach_verify.segprod.ERR_APPLY_ROOTS])
  rw [if_neg h2] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact errNZ_err (by simp [mach_verify.segprod.ERR_PACKED_MFA_NONTAIL, mach_verify.segprod.ERR_APPLY_ROOTS])
  rw [if_neg hb] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact errNZ_err (by simp [mach_verify.segprod.ERR_PACKED_MFA_NONTAIL, mach_verify.segprod.ERR_APPLY_ROOTS])
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  swap
  · rw [if_neg hb1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact errNZ_err (by simp [mach_verify.segprod.ERR_PACKED_MFA_NONTAIL, mach_verify.segprod.ERR_APPLY_ROOTS])
  rw [if_pos hb1] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rx, ar3x⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]; exact nofun
  | Break residual =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.1]
    exact (xreg_words_nz hx).residual hcf hr1

set_option maxHeartbeats 3000000 in
/-- A refused `CallFunc`. -/
theorem one_op_nz_CallFunc {f n}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc f n) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ErrNZ r := by
  unfold mach_verify.segprod.one_op at h
  simp (config := {maxSteps := 2000000}) only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : f = t1
  · rw [ite_eq_left e1] at h
    nz_auto
  rw [ite_eq_right e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : f = t2
  · rw [ite_eq_left e2] at h
    obtain ⟨a1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok1 with
    | none => nz_leaf
    | some k =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨tb, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases tb
      · rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h; nz_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            rw [← e.1]
            exact packed_export_call_nz (p' := x.2.1) (ar' := x.2.2) hx
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar1⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
            have hzn := xreg_words_nz hxr
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
              have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzn
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; nz_leaf
      · rw [ite_eq_left rfl] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h; nz_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have tail_ret_nz : ∀ {p2 p' : mach_verify.segprod.Prod} {r0 : U32} {ar3 : XA}
              {first1 val1 : U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
              {r : core.result.Result mach_verify.segprod.Op U16},
              (do
                let n1 ← certcheck_mach.in_reg r0
                let (v1, ar4) ← ssa_sym.sym.Arena.intern ar3 n1
                let v2 ← mach_verify.segprod.one v1
                let (r2, p3) ← mach_verify.segprod.push_end p2 (opt_verify.seg.SegEnd.Return v2)
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let (p4, first2) ← mach_verify.segprod.link p3 first1 val1 val2
                  ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p4, ar4, sp, onPath, first2, val1, sub)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    mach_verify.segprod.Op (core.convert.FromSame U16) residual
                  ok (r3, p3, ar4, sp, onPath, first1, val1, sub)) = ok (r, p', ar', sp', onPath', first', prev', sub') →
              ErrNZ r := by
            intro p2 p' r0 ar3 first1 val1 sub r hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨r2, p3⟩, hr2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            have hzn := push_end_nz hr2
            obtain ⟨cf2, hcf2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            cases r2 with
            | Err e =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨_, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
              have e1 := ok_fst hr; subst e1
              exact ErrNZ.residual rfl hfr hzn
            | Ok val2 =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
              have e1 := ok_fst hr; subst e1; intro _ h0; cases h0
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b3
            · rw [ite_eq_right Bool.false_ne_true] at h; nz_leaf
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨xr, ar3⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
              have hzn := xreg_words_nz hxr
              obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              cases xr with
              | Err e =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzn
              | Ok val =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
                have hzp := push_step_nz hp1
                obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
                cases r1 with
                | Err e =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzp
                | Ok val1 =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  cases mo with
                  | FrameExit frame =>
                    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                    have hzs := push_step_nz hr2
                    obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                    cases r2 with
                    | Err e =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                      have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzs
                    | Ok val2 =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                      exact tail_ret_nz h
                  | _ => exact tail_ret_nz h
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar3⟩, hxr, h⟩ := (bind_eq_ok _ _ _).mp h
            have hzn := xreg_words_nz hxr
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
              have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzn
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
              have hzp := push_step_nz hp1
              obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
              cases r1 with
              | Err e =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzp
              | Ok val1 =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases mo with
                | FrameExit frame =>
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                  have hzs := push_step_nz hr2
                  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                  cases r2 with
                  | Err e =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                    have e1 := ok_fst h; subst e1; exact ErrNZ.residual rfl hfr hzs
                  | Ok val2 =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    exact tail_ret_nz h
                | _ => exact tail_ret_nz h
  · rw [ite_eq_right e2] at h
    nz_auto

end Ops

end BeamcProofs.CertCheck.SegprodTrace
