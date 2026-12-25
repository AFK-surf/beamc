import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.Sim.F0.CertBridgeFunc

/-!
# E2 T6, the inline Gc ops (P3)

`segprod`'s `one_op` arms for an inline collection point (`segprod.rs` `one_op`, `GrowStack` and
`CallRt Yield | GcAlloc`; `CallRt GrowStack` is a runtime row call since #1737): one clobber step (`push_rt_clobbers`) and then one
`Gc{sp, roots: gc_roots(..), kept: [], room: 0}` step with no writes. This file states what those
arms produce and what `gc_roots` builds:

* `one_op_growStack`, `one_op_callRtGc`: the arms' outputs;
* `gc_roots_refused`: at a point `segprod` does not place a collection (`Framed`,
  `collects_where_framed`), or with a safepoint index out of range, the roots are `[Reg NONE]`
  (refused by `check_segment`);
* `gc_roots_args`: a stack growth (`NONE`) at offset 0 has the argument registers as roots, the
  arena unchanged;
* `gc_roots_row`: with a safepoint row, every root is a CSR named by a `PhysReg` entry, a stack
  slot `sp_node(sp + off)` (width 8) for a `StackSlot` entry, or `Reg NONE` (an out-of-range
  `PhysReg` entry; refused by `check_segment`, `opt_verify/seg.rs`; here a named premise).
-/

namespace BeamcProofs.CertCheck.SegprodGcInline

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok add1_ok)
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live

/-! ## The arms -/

/-- **`GrowStack`** (inline): the clobber step for the non-argument caller-saved registers, then
`Gc{NONE, gc_roots(NONE), [], 0}` with no writes. -/
theorem one_op_growStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ args roots, mach_verify.segprod.arg_regs p = ok args ∧
      mach_verify.segprod.push_rt_clobbers p first prev (alloc.vec.Vec.deref args) =
        ok (.Ok (), p', first', prev') ∧
      mach_verify.segprod.gc_roots p' mf ar opt_verify.seg.NONE sp = ok (roots, ar') ∧
      kind = .Gc opt_verify.seg.NONE roots (alloc.vec.Vec.new _) 0#u32 ∧ ws.val = [] ∧
      sp' = sp ∧ onPath' = onPath ∧ sub' = sub := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨args, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, p1, f1, pv1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf; subst hcf'
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf; subst hcf'
    simp only at h
    obtain ⟨⟨roots, ar1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨args, roots, ha, hc, hg, rfl, rfl, rfl, rfl, rfl⟩

/-- The runtime symbols whose inline call `segprod` reads as a `Gc` step. -/
def GcSym : beamc_core.mach.RtSym → Prop
  | .Yield | .GcAlloc => True
  | _ => False

/-- **`CallRt Yield | GcAlloc`** (inline): the clobber step for every caller-saved
register, then `Gc{safepoint, gc_roots(safepoint), [], 0}` with no writes. -/
theorem one_op_callRtGc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {sym : beamc_core.mach.RtSym} {safepoint : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hs : GcSym sym)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym safepoint) pos sp start onPath
      first prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ (keep : Slice U32) (roots : alloc.vec.Vec opt_verify.seg.Loc), keep.val = [] ∧
      mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p', first', prev') ∧
      mach_verify.segprod.gc_roots p' mf ar safepoint sp = ok (roots, ar') ∧
      kind = .Gc safepoint roots (alloc.vec.Vec.new _) 0#u32 ∧ ws.val = [] ∧
      sp' = sp ∧ onPath' = onPath ∧ sub' = sub := by
  unfold mach_verify.segprod.one_op at h
  cases sym <;> simp only [GcSym] at hs <;> simp only at h
  -- `Yield` / `GcAlloc` first refuse a call with no safepoint row (`ERR_GC_ROOTS`).
  case' Yield | GcAlloc =>
    split at h
    · simp at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
  all_goals
    obtain ⟨s, hs', h⟩ := (bind_eq_ok _ _ _).mp h
    have es : s.val = [] := by
      rw [← Result.ok_injective hs']; rfl
    obtain ⟨⟨r, p1, f1, pv1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have hcf' := Result.ok_injective hcf; subst hcf'
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have hcf' := Result.ok_injective hcf; subst hcf'
      simp only at h
      obtain ⟨⟨roots, ar1⟩, hg, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨s, roots, es, hc, hg, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `gc_roots` -/

/-- The argument registers as root locations. -/
def argLocs (p : mach_verify.segprod.Prod) : List opt_verify.seg.Loc :=
  p.ri.args.val.map (fun r => .Reg (UScalar.cast .U32 r))

/-- The loop over the argument registers (`gc_roots`' loops 0 and 1 have this body). -/
theorem args_loop_spec (p : mach_verify.segprod.Prod)
    (body : alloc.vec.Vec opt_verify.seg.Loc × Usize →
      Result (ControlFlow (alloc.vec.Vec opt_verify.seg.Loc × Usize) (alloc.vec.Vec opt_verify.seg.Loc)))
    (hb : ∀ roots i, body (roots, i) = (do
      let i1 := alloc.vec.Vec.len p.ri.args
      if i < i1
      then
        let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.ri.args i
        let i3 ← lift (UScalar.cast .U32 i2)
        let roots1 ← alloc.vec.Vec.push roots (opt_verify.seg.Loc.Reg i3)
        let i4 ← i + 1#usize
        ok (ControlFlow.cont (roots1, i4))
      else ok (ControlFlow.done roots)))
    {y : alloc.vec.Vec opt_verify.seg.Loc}
    (h : loop body (alloc.vec.Vec.new opt_verify.seg.Loc, 0#usize) = ok y) :
    y.val = argLocs p := by
  refine loop_ind body (fun x => p.ri.args.val.length - x.2.val)
    (fun x => x.1.val = (p.ri.args.val.take x.2.val).map (fun r => .Reg (UScalar.cast .U32 r)) ∧
      x.2.val ≤ p.ri.args.val.length)
    (fun y => y.val = argLocs p) ?_ _ _ ⟨by simp, by simp⟩ h
  rintro ⟨roots, i⟩ ⟨hr, hi⟩
  simp only at hr hi ⊢
  rw [hb]
  constructor
  · intro y hy
    simp only [alloc.vec.Vec.len] at hy
    split at hy
    · simp only [bind_eq_ok] at hy
      obtain ⟨_, _, _, _, _, _, _, _, hy⟩ := hy
      simp at hy
    · rename_i hn
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have : i.val = p.ri.args.val.length := by
        have : ¬ i.val < p.ri.args.val.length := by simpa using hn
        omega
      rw [hr, this, List.take_length]; rfl
  · intro x' hx
    simp only [alloc.vec.Vec.len] at hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < p.ri.args.val.length := by simpa using hlt
      obtain ⟨i2, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ h2
      obtain ⟨i3, h3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have e3 : i3 = UScalar.cast .U32 p.ri.args.val[i.val] := (Result.ok_injective h3).symm
      subst e3
      obtain ⟨r1, h4, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i4, h5, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e4 := add1_ok _ _ h5
      refine ⟨⟨?_, by simp only; omega⟩, by simp only; omega⟩
      simp only
      rw [Ssa.push_ok _ _ _ h4, hr, e4, List.take_succ_eq_append_getElem hlt', List.map_append]
      rfl
    · simp at hx

theorem cast_usize_u32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have hb : x.val < 2 ^ 32 := by scalar_tac
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega

/-- **Where `segprod` places a collection** (`collects_where_framed`, SEGPROD-GROW-UNENTERED): a
stack growth (`NONE`) at stack offset 0, every other collection inside the frame of a function
that has one. Elsewhere `gc_roots` gives `[Reg NONE]`, which `check_segment` refuses. -/
def Framed (mf : BeamcCore.Mach.mach.PhysMachFunction) (safepoint : U32) (sp : I64) : Prop :=
  if safepoint = opt_verify.seg.NONE then sp = 0#i64 else (sp ≠ 0#i64 ∨ mf.frame_size = 0#u32)

theorem cwf_true {mf : BeamcCore.Mach.mach.PhysMachFunction} {safepoint : U32} {sp : I64}
    (hf : Framed mf safepoint sp) :
    mach_verify.segprod.collects_where_framed mf safepoint sp = ok true := by
  unfold mach_verify.segprod.collects_where_framed
  unfold Framed at hf
  by_cases h0 : safepoint = opt_verify.seg.NONE
  · rw [if_pos h0] at hf ⊢; simp [hf]
  · rw [if_neg h0] at hf ⊢
    by_cases h1 : sp = 0#i64
    · have h2 := hf.resolve_left (not_not.mpr h1); simp [h1, h2]
    · simp [h1]

theorem cwf_false {mf : BeamcCore.Mach.mach.PhysMachFunction} {safepoint : U32} {sp : I64}
    (hf : ¬ Framed mf safepoint sp) :
    mach_verify.segprod.collects_where_framed mf safepoint sp = ok false := by
  unfold mach_verify.segprod.collects_where_framed
  unfold Framed at hf
  by_cases h0 : safepoint = opt_verify.seg.NONE
  · rw [if_pos h0] at hf ⊢; simp [hf]
  · rw [if_neg h0] at hf ⊢
    simp only [not_or, not_not] at hf
    simp [hf.1, hf.2]

/-- **A refused collection point** (not `Framed`, or a safepoint index out of range): the roots
are `[Reg NONE]` (refused by `check_segment`), the arena is unchanged. -/
theorem gc_roots_refused {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar'))
    (hn : ¬ Framed mf safepoint sp ∨
      (safepoint ≠ opt_verify.seg.NONE ∧ mf.safepoints.val.length ≤ safepoint.val)) :
    roots.val = [.Reg opt_verify.seg.NONE] ∧ ar' = ar := by
  unfold mach_verify.segprod.gc_roots at h
  by_cases hf : Framed mf safepoint sp
  · have ho := hn.resolve_left (not_not.mpr hf)
    rw [cwf_true hf] at h
    simp only [bind_ok] at h
    rw [if_pos trivial, if_pos (by simpa [bne_iff_ne] using ho.1)] at h
    simp only [lift, bind_ok] at h
    rw [if_pos (by simp only [GE.ge, UScalar.le_equiv, cast_usize_u32, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)] at h
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨by rw [Ssa.push_ok _ _ _ hr]; rfl, rfl⟩
  · rw [cwf_false hf] at h
    simp only [bind_ok] at h
    rw [if_neg (by simp)] at h
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨by rw [Ssa.push_ok _ _ _ hr]; rfl, rfl⟩

/-- **A stack growth at offset 0**: the roots are the argument registers, the arena is
unchanged. -/
theorem gc_roots_args {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar opt_verify.seg.NONE sp = ok (roots, ar'))
    (hsp : sp = 0#i64) :
    roots.val = argLocs p ∧ ar' = ar := by
  have hf : Framed mf opt_verify.seg.NONE sp := by simp [Framed, hsp]
  unfold mach_verify.segprod.gc_roots at h
  rw [cwf_true hf] at h
  simp only [bind_ok] at h
  rw [if_pos trivial, if_neg (by simp), if_pos trivial] at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨args_loop_spec p _ (fun _ _ => rfl) hr, rfl⟩

/-- **What one root of a safepoint row is** (`gc_roots`' loop 2, `ar` the arena after it):
* `Reg NONE` (a `PhysReg` entry outside `X86_CSR`);
* the CSR `X86_CSR[i]` for a `PhysReg` entry `i`;
* `Mem(a, 8)` for a `StackSlot` entry `off`, `a = sp_node(sp + off)` interned before `ar`. -/
def RootOf (sp : I64) (rs : List beamc_core.abi.StackMapRoot) (ar : XA) :
    opt_verify.seg.Loc → Prop
  | .Reg r => r = opt_verify.seg.NONE ∨
      ∃ x ∈ rs, x.loc_kind = .PhysReg ∧ 0 ≤ x.reg_or_slot.val ∧
        ([3, 5, 12] : List Nat)[x.reg_or_slot.val.toNat]? = some r.val
  | .Mem a w => w = 8#u8 ∧ ∃ x ∈ rs, x.loc_kind = .StackSlot ∧ 0 ≤ x.reg_or_slot.val ∧
      ∃ off ar0 ar0', sp + IScalar.cast .I64 x.reg_or_slot = ok off ∧
        mach_verify.segprod.sp_node ar0 off = ok (a, ar0') ∧
        BeamcProofs.CertCheck.AddSound.Grows ar0' ar
  | _ => False

theorem rootOf_grows {sp : I64} {rs : List beamc_core.abi.StackMapRoot} {ar ar' : XA}
    (g : BeamcProofs.CertCheck.AddSound.Grows ar ar') {l : opt_verify.seg.Loc}
    (h : RootOf sp rs ar l) : RootOf sp rs ar' l := by
  cases l with
  | Mem a w =>
    obtain ⟨hw, x, hx, hk, h0, off, ar0, ar0', h1, h2, g0⟩ := h
    exact ⟨hw, x, hx, hk, h0, off, ar0, ar0', h1, h2, grows_trans g0 g⟩
  | Reg r => exact h
  | _ => exact h

theorem x86_csr_val : mach.X86_CSR.val = [3#u8, 5#u8, 12#u8] := by
  simp [mach.X86_CSR, Std.Array.make]

theorem csr_idx (k : Nat) (h : k < mach.X86_CSR.val.length) :
    ([3, 5, 12] : List Nat)[k]? = some (UScalar.cast .U32 (mach.X86_CSR.val[k])).val := by
  have hk : k < 3 := by rw [x86_csr_val] at h; simpa using h
  interval_cases k <;> simp [mach.X86_CSR, Std.Array.make]

theorem aidx_ok {α} {n : Usize} (v : Std.Array α n) (i : Std.Usize) (x : α)
    (h : Std.Array.index_usize v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Std.Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc
      have : v.val[i.val]? = none := List.getElem?_eq_none (by omega)
      simp_all
    refine ⟨hi, ?_⟩
    have : v.val[i.val]? = some y := by simpa using hy
    simp [List.getElem?_eq_getElem hi] at this; exact this.symm

/-- One entry of a safepoint row (`gc_roots`' loop 2 body, the `match` on the entry's kind). -/
theorem root_step {sp : I64} {rs : List beamc_core.abi.StackMapRoot} {x : beamc_core.abi.StackMapRoot}
    (hx : x ∈ rs) {ar ar2 : XA} {rts rts2 : alloc.vec.Vec opt_verify.seg.Loc}
    (h : (match x.loc_kind with
      | beamc_core.abi.GcLocKind.PhysReg =>
        do
        let idx ← lift (IScalar.cast .I64 x.reg_or_slot)
        let v ←
          if idx >= 0#i64
          then
            do
            let i2 ← lift (IScalar.hcast .Usize idx)
            let s ← lift (Array.to_slice mach.X86_CSR)
            let i3 := Slice.len s
            if i2 < i3
            then
              let i4 ← lift (IScalar.hcast .Usize idx)
              let i5 ← Array.index_usize mach.X86_CSR i4
              let i6 ← lift (UScalar.cast .U32 i5)
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg i6)
            else
              alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
                opt_verify.seg.NONE)
          else
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
        ok (ar, v)
      | beamc_core.abi.GcLocKind.StackSlot =>
        do
        let i2 ← lift (IScalar.cast .I64 x.reg_or_slot)
        if i2 < 0#i64
        then
          let roots2 ←
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Reg
              opt_verify.seg.NONE)
          ok (ar, roots2)
        else
          let i3 ← lift (IScalar.cast .I64 x.reg_or_slot)
          let i4 ← sp + i3
          let (a, ar2) ← mach_verify.segprod.sp_node ar i4
          let roots2 ←
            alloc.vec.Vec.push rts (opt_verify.seg.Loc.Mem a 8#u8)
          ok (ar2, roots2)
      | beamc_core.abi.GcLocKind.SavedCsrMask => ok (ar, rts)) = ok (ar2, rts2)) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar2 ∧
      ∀ l ∈ rts2.val, l ∈ rts.val ∨ RootOf sp rs ar2 l := by
  cases hk : x.loc_kind <;> rw [hk] at h <;> simp only [lift, bind_ok] at h
  · -- PhysReg
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨grows_refl' _, ?_⟩
    have hval : (IScalar.cast .I64 x.reg_or_slot).val = x.reg_or_slot.val :=
      IScalar.val_mod_pow_greater_numBits _ _ (by decide)
    by_cases hc : IScalar.cast .I64 x.reg_or_slot ≥ 0#i64
    · rw [if_pos hc] at hv
      simp only [lift, bind_ok, Slice.len] at hv
      have h0 : 0 ≤ x.reg_or_slot.val := by
        have : (0 : Int) ≤ (IScalar.cast .I64 x.reg_or_slot).val := by
          have := hc; simp only [GE.ge, IScalar.le_equiv] at this; simpa using this
        omega
      have hu : (IScalar.hcast .Usize (IScalar.cast .I64 x.reg_or_slot)).val =
          x.reg_or_slot.val.toNat := by
        rw [IScalar.hcast_val_eq, hval]
        have := x.reg_or_slot.hBounds
        rw [Int.emod_eq_of_lt h0 (by
          rcases System.Platform.numBits_eq with e | e <;>
            simp [UScalarTy.numBits, IScalarTy.numBits, e] at this ⊢ <;> omega)]
      split at hv
      · rename_i hlt
        obtain ⟨i5, h5, hv⟩ := (bind_eq_ok _ _ _).mp hv
        obtain ⟨hi5, rfl⟩ := aidx_ok _ _ _ h5
        intro l hl
        rw [Ssa.push_ok _ _ _ hv] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact .inl hl
        · right
          simp only [List.mem_singleton] at hl
          subst hl
          refine .inr ⟨x, hx, hk, h0, ?_⟩
          rw [← hu]
          exact csr_idx _ hi5
      · intro l hl
        rw [Ssa.push_ok _ _ _ hv] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact .inl hl
        · simp only [List.mem_singleton] at hl; subst hl; exact .inr (.inl rfl)
    · rw [if_neg hc] at hv
      intro l hl
      rw [Ssa.push_ok _ _ _ hv] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl hl
      · simp only [List.mem_singleton] at hl; subst hl; exact .inr (.inl rfl)
  · -- StackSlot
    split at h
    · -- a negative offset: `Reg NONE` (refused by `check_segment`)
      obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨grows_refl' _, fun l hl => ?_⟩
      rw [Ssa.push_ok _ _ _ hr2] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl hl
      · simp only [List.mem_singleton] at hl; subst hl; exact .inr (.inl rfl)
    · rename_i hc
      have h0 : 0 ≤ x.reg_or_slot.val := by
        have hval : (IScalar.cast .I64 x.reg_or_slot).val = x.reg_or_slot.val :=
          IScalar.val_mod_pow_greater_numBits _ _ (by decide)
        have : ¬ (IScalar.cast .I64 x.reg_or_slot).val < 0 := by
          intro hn; apply hc; simp only [IScalar.lt_equiv]; simpa using hn
        omega
      obtain ⟨i3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨(sp_node_at ha).1, fun l hl => ?_⟩
      rw [Ssa.push_ok _ _ _ hr2] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl hl
      · simp only [List.mem_singleton] at hl
        subst hl
        exact .inr ⟨rfl, x, hx, hk, h0, i3, ar, _, h3, ha, grows_refl' _⟩
  · -- SavedCsrMask
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨grows_refl' _, fun l hl => .inl hl⟩

/-- **A safepoint row**: every root is a `RootOf` the row, and the arena only grows. -/
theorem gc_roots_row {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar'))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    (hf : Framed mf safepoint sp) :
    BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
      ∀ l ∈ roots.val, RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar' l := by
  unfold mach_verify.segprod.gc_roots at h
  rw [cwf_true hf] at h
  simp only [bind_ok] at h
  rw [if_pos trivial, if_pos (by simpa [bne_iff_ne] using hn)] at h
  simp only [lift, bind_ok] at h
  rw [if_neg (by simp only [GE.ge, UScalar.le_equiv, cast_usize_u32, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)] at h
  rw [if_neg hn] at h
  obtain ⟨ms, hms, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, hms'⟩ := vidx_ok _ _ _ hms
  have ems : ms = mf.safepoints.val[safepoint.val] := by
    rw [hms']; congr 1; exact cast_usize_u32 _
  rw [← ems]
  generalize ms.roots = rs at h ⊢
  unfold mach_verify.segprod.gc_roots_loop1 at h
  refine loop_ind _ (fun x => rs.val.length - x.2.2.val)
    (fun x => BeamcProofs.CertCheck.AddSound.Grows ar x.1 ∧
      (∀ l ∈ x.2.1.val, RootOf sp rs.val x.1 l))
    (fun y => BeamcProofs.CertCheck.AddSound.Grows ar y.2 ∧ ∀ l ∈ y.1.val, RootOf sp rs.val y.2 l)
    ?_ _ _ ⟨grows_refl' ar, by simp⟩ h
  rintro ⟨ar1, rts, i⟩ ⟨g1, hr⟩
  dsimp only
  unfold mach_verify.segprod.gc_roots_loop1.body
  simp only [alloc.vec.Vec.len]
  constructor
  · intro y hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact ⟨g1, hr⟩
  · intro x' hx
    split at hx
    · rename_i hlt
      obtain ⟨r, hrr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hrr
      have hmem : rs.val[i.val] ∈ rs.val := List.getElem_mem hil
      obtain ⟨⟨ar2, rts2⟩, h2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e2 := add1_ok _ _ hi2
      obtain ⟨g2, hnew⟩ := root_step hmem h2
      refine ⟨⟨grows_trans g1 g2, fun l hl => ?_⟩, by simp only; omega⟩
      rcases hnew l hl with hl | hl
      · exact rootOf_grows g2 (hr l hl)
      · exact hl
    · simp at hx


/-! ## The roots are machine roots

At an inline `CallRt` with a safepoint row, `MfIn` (the program's function `g` is `mf`) makes the
row the program's StackMap row of the call returning to `pc + 1`, so each `RootOf` names a machine
root of the current frame: a `PhysReg` entry `i` the CSR `X86_CSR[i]` (= `Arch.x86.csrs[i]`), a
`StackSlot` entry `off ≥ 0` the slot `SP + off`. Two entry shapes have no machine root, and
`gc_roots` makes `Reg(NONE)` for both: an out-of-range `PhysReg` entry and a negative `StackSlot`
offset (so a `RootOf` slot has `off ≥ 0`, `gc_roots_row`). `check_segment` refuses a `Reg(NONE)`
root (`opt_verify/seg.rs` `roots_ok`): `roots_ok_noNone` gives `Reg NONE ∉ roots` from its
acceptance. -/

section Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (MfIn rootsAfterMf rootAbs rootRaw)

/-- **`check_segment`'s root check refuses `Reg(NONE)`** (`roots_ok`: every root names a
register): an accepted root list has no `Reg NONE`. -/
theorem roots_ok_noNone {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {locs : Slice opt_verify.seg.Loc}
    (h : opt_verify.seg.roots_ok ar locs = ok true) :
    opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ locs.val := by
  unfold opt_verify.seg.roots_ok opt_verify.seg.roots_ok_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Bool × Usize) => opt_verify.seg.roots_ok_loop.body ar locs x.1 x.2)
    (fun x => x.1 = true → ∀ j (hj : j < x.2.val) (hj' : j < locs.val.length),
      locs.val[j] ≠ opt_verify.seg.Loc.Reg opt_verify.seg.NONE)
    (fun y => y = true → ∀ j (hj : j < locs.val.length),
      locs.val[j] ≠ opt_verify.seg.Loc.Reg opt_verify.seg.NONE)
    (by
      rintro ⟨g, i⟩ ⟨g', i'⟩ I step
      dsimp only at I ⊢
      unfold opt_verify.seg.roots_ok_loop.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        split at step
        · rename_i hg
          obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨g1, hg1, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have ei := BeamcProofs.Ssa.add1_ok _ _ hi2
          obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hl
          intro hg1t j hj hj'
          rw [ei] at hj
          rcases Nat.lt_or_ge j i.val with hj2 | hj2
          · exact I hg j hj2 hj'
          · have : j = i.val := by omega
            subst this
            split at hg1
            · intro heq
              rw [heq] at hg1
              simp only [opt_verify.seg.reg_named, bne_self_eq_false] at hg1
              rw [← Result.ok_injective hg1] at hg1t; cases hg1t
            · rw [← Result.ok_injective hg1] at hg1t; cases hg1t
        · have e := Result.ok_injective step
          simp at e
      · have e := Result.ok_injective step
        simp at e)
    (by
      rintro ⟨g, i⟩ y I step
      dsimp only at I ⊢
      unfold opt_verify.seg.roots_ok_loop.body at step
      dsimp only at step
      split at step
      · split at step
        · obtain ⟨l, hl, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨g1, hg1, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp at e
        · rename_i hg
          have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          subst e
          intro hy; exact absurd hy hg
      · rename_i hge
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hy j hj
        have : ¬ i.val < locs.val.length := by simpa [Slice.len] using hge
        exact I hy j (by omega) hj)
  have hall := post _ _ (fun _ j hj => by simp at hj) h rfl
  intro hm
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  exact hall j hj he

theorem x86_csrs : Arch.x86.csrs = [3, 5, 12] := rfl

/-- The StackMap row of an inline `CallRt` with a row is the program's. -/
theorem stackRoots_callRt {P : Prog} {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P g mf) {pc : Nat} {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length) :
    P.stackRoots g (pc + 1) =
      some ((mf.safepoints.val[safepoint.val]).roots.val.filterMap (rootAbs Arch.x86.csrs)) := by
  apply hin.roots
  have hv : safepoint.val ≠ 2 ^ 32 - 1 := by
    intro e; apply hn; apply UScalar.eq_of_val_eq; rw [seg_none_val, e]; rfl
  simp only [rootsAfterMf, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hop, hv,
    List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some]

/-- **A root register is a machine root** (`GcSite.rootReg`'s shape, for `RootOf`), from the StackMap row
after the op. -/
theorem rootOf_reg_row {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {rs : List beamc_core.abi.StackMapRoot}
    (row : (P.stackRoots s.func (s.m.pc + 1)).getD [] = rs.filterMap (rootAbs Arch.x86.csrs))
    {sp : I64} {ar : XA} {r : U32}
    (hr : RootOf sp rs ar (.Reg r))
    (hne : r ≠ opt_verify.seg.NONE) :
    Loc.reg r.val ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  rcases hr with h | ⟨x, hx, hk, h0, hi⟩
  · exact absurd h hne
  simp only [machRoots, List.mem_append, List.mem_map]
  refine .inl (.inl (.inl ⟨FLoc.reg r.val, ?_, rfl⟩))
  rw [row, List.mem_filterMap]
  refine ⟨x, hx, ?_⟩
  simp only [rootAbs, rootRaw, if_pos h0, hk, x86_csrs, hi, Option.map_some]

/-- `rootOf_reg_row` at a `CallRt`. -/
theorem rootOf_reg_mach {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf) {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {sp : I64} {ar : XA} {r : U32}
    (hr : RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar (.Reg r))
    (hne : r ≠ opt_verify.seg.NONE) :
    Loc.reg r.val ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written :=
  rootOf_reg_row (by rw [stackRoots_callRt hin hop hn hl, Option.getD_some]) hr hne

/-- **A root slot is a machine root**: `RootOf`'s `Mem(a, 8)` is the slot `SP + off` of the
current frame, and `a`'s offset from `SpEntry` is the producer's `sp` plus `off`. -/
theorem rootOf_mem_row {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {rs : List beamc_core.abi.StackMapRoot}
    (row : (P.stackRoots s.func (s.m.pc + 1)).getD [] = rs.filterMap (rootAbs Arch.x86.csrs))
    {sp : I64} {ar : XA} {a : U32} {w : U8}
    (hr : RootOf sp rs ar (.Mem a w)) :
    w = 8#u8 ∧ ∃ (off : Nat) (o : I64) (ar0 ar0' : XA),
      mach_verify.segprod.sp_node ar0 o = ok (a, ar0') ∧
      BeamcProofs.CertCheck.AddSound.Grows ar0' ar ∧
      o.bv = sp.bv + BitVec.ofNat 64 off ∧
      Loc.slot (s.m.regs Arch.x86.spReg + BitVec.ofNat 64 off) ∈
        machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  obtain ⟨hw, x, hx, hk, h0, o, ar0, ar0', ho, hsn, g⟩ := hr
  refine ⟨hw, x.reg_or_slot.val.toNat, o, ar0, ar0', hsn, g, ?_, ?_⟩
  · have hb : IScalar.bv o = IScalar.bv sp + IScalar.bv (IScalar.cast .I64 x.reg_or_slot) :=
      (i64_add ho).2
    have hB := x.reg_or_slot.hBounds
    simp only [I64.bv]
    rw [hb, IScalar.cast_bv_eq]
    congr 1
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    have hv : x.reg_or_slot.bv.toInt = x.reg_or_slot.val := rfl
    rw [hv, BitVec.toInt_eq_toNat_cond]
    simp only [IScalarTy.numBits] at hB ⊢
    simp only [BitVec.toNat_ofNat]
    have hlt : x.reg_or_slot.val.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    split <;> omega
  · simp only [machRoots, List.mem_append, List.mem_map]
    refine .inl (.inl (.inl ⟨FLoc.slot x.reg_or_slot.val.toNat, ?_, rfl⟩))
    rw [row, List.mem_filterMap]
    exact ⟨x, hx, by simp only [rootAbs, rootRaw, if_pos h0, hk]⟩

/-- `rootOf_mem_row` at a `CallRt`. -/
theorem rootOf_mem_mach {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf)
    {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {sp : I64} {ar : XA} {a : U32} {w : U8}
    (hr : RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar (.Mem a w)) :
    w = 8#u8 ∧ ∃ (off : Nat) (o : I64) (ar0 ar0' : XA),
      mach_verify.segprod.sp_node ar0 o = ok (a, ar0') ∧
      BeamcProofs.CertCheck.AddSound.Grows ar0' ar ∧
      o.bv = sp.bv + BitVec.ofNat 64 off ∧
      Loc.slot (s.m.regs Arch.x86.spReg + BitVec.ofNat 64 off) ∈
        machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written :=
  rootOf_mem_row (by rw [stackRoots_callRt hin hop hn hl, Option.getD_some]) hr

/-! ## `loc_in` and the clauses of `GcSite.move` -/

theorem loc_eq_reg_true {l : opt_verify.seg.Loc} {r : U32}
    (h : opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq l (.Reg r) = ok true) : l = .Reg r := by
  cases l <;>
    simp [opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq, read_discriminant,
      opt_verify.seg.Loc.read_discriminant, lift, core.cmp.impls.PartialEqU32.eq] at h ⊢ <;>
    first | exact h | (subst h; rfl) | simp_all

/-- **`loc_in` finds only a member.** -/
theorem loc_in_reg {ls : Slice opt_verify.seg.Loc} {r : U32}
    (h : certcheck_mach.loc_in ls (.Reg r) = ok true) : opt_verify.seg.Loc.Reg r ∈ ls.val := by
  unfold certcheck_mach.loc_in certcheck_mach.loc_in_loop at h
  refine loop_ind _ (fun x => ls.val.length - x.2.val)
    (fun x => x.1 = true → opt_verify.seg.Loc.Reg r ∈ ls.val)
    (fun y => y = true → opt_verify.seg.Loc.Reg r ∈ ls.val) ?_ _ _ (by simp) h rfl
  rintro ⟨found, i⟩ hi
  dsimp only at hi ⊢
  unfold certcheck_mach.loc_in_loop.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this; exact hi
  · intro x' hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < ls.val.length := by simpa [Slice.len] using hlt
      obtain ⟨l1, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h1
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e2 := add1_ok _ _ hi2
      refine ⟨fun hf => ?_, by simp only; omega⟩
      dsimp only at hf
      cases b with
      | true =>
        rw [← loc_eq_reg_true hb]; exact List.getElem_mem hil
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hf1
        rw [← Result.ok_injective hf1] at hf; exact hi hf
    · simp at hx

/-- **`GcSite.move` (a), the slot clause, for one `RootOf` slot**: in a checker arena `T`
extending the producer's (well-formed, no overflow, small) and any valuation `ρ` of it, the slot
address `evalC` computes is a machine root, given the stack pointer is `SpEntry + sp` (the
producer's `PinInv`). -/
theorem rootOf_slot_row {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {rs : List beamc_core.abi.StackMapRoot}
    (row : (P.stackRoots s.func (s.m.pc + 1)).getD [] = rs.filterMap (rootAbs Arch.x86.csrs))
    {sp : I64} {ar : XA} {a : U32} {w : U8}
    (hr : RootOf sp rs ar (.Mem a w))
    {T : XA} (wf : WFC T) (pre : ar.nodes.val <+: T.nodes.val) (no : ar.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena T) E ρ) (R : Reads)
    (pin : s.m.regs Arch.x86.spReg = E.spEntry + sp.bv) :
    Loc.slot (BeamcProofs.CertCheck.EvalStable.evalC (wArena T) E ρ R a.val) ∈
      machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  obtain ⟨-, off, o, ar0, ar0', hsn, g, hbv, hmem⟩ :=
    rootOf_mem_row (abi := abi) (liveX := liveX) (written := written) row hr
  obtain ⟨-, hat⟩ := sp_node_at hsn
  have no0 : ar0'.overflow = false := ovf_of_grows g no
  obtain ⟨hAT, hval⟩ := hat T wf (g.1.trans pre) no0
  have hlt : a.val < T.nodes.val.length := by
    have := arith_lt hAT; simpa [wArena] using this
  have hw := arith_writes (R := R) pv hAT a rfl (ne_none_of_lt hlt sm)
  have he : BeamcProofs.CertCheck.EvalStable.evalC (wArena T) E ρ R a.val = ρ a.val :=
    hw.eval pv
  rw [he, hval E ρ pv sm, hbv, ← add_assoc, ← pin]
  exact hmem

/-- `rootOf_slot_row` at a `CallRt`. -/
theorem rootOf_slot_evalC {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf)
    {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {sp : I64} {ar : XA} {a : U32} {w : U8}
    (hr : RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar (.Mem a w))
    {T : XA} (wf : WFC T) (pre : ar.nodes.val <+: T.nodes.val) (no : ar.overflow = false)
    (sm : T.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena T) E ρ) (R : Reads)
    (pin : s.m.regs Arch.x86.spReg = E.spEntry + sp.bv) :
    Loc.slot (BeamcProofs.CertCheck.EvalStable.evalC (wArena T) E ρ R a.val) ∈
      machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written :=
  rootOf_slot_row (by rw [stackRoots_callRt hin hop hn hl, Option.getD_some])
    hr wf pre no sm pv R pin

/-- **`GcSite.move` (b), the register clause, for `GrowStack`**: the roots are the argument
registers, and a row that keeps every argument register keeps each root's word. -/
theorem argLocs_kept {p : mach_verify.segprod.Prod} {roots : Slice opt_verify.seg.Loc}
    (hroots : roots.val = argLocs p) {regs regs' : Nat → BitVec 64} {keeps : List Nat}
    (hargs : ∀ r ∈ p.ri.args.val, r.val ∈ keeps) (kept : ∀ r ∈ keeps, regs' r = regs r) :
    ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true → regs' r.val = regs r.val := by
  intro r h
  have hm := loc_in_reg h
  rw [hroots, argLocs, List.mem_map] at hm
  obtain ⟨x, hx, e⟩ := hm
  simp only [opt_verify.seg.Loc.Reg.injEq] at e
  subst e
  have : (UScalar.cast .U32 x).val = x.val := by simp
  rw [this]
  exact kept _ (hargs x hx)

/-- `GrowStack`'s roots have no slot (the (b) slot clause holds vacuously). -/
theorem argLocs_no_mem {p : mach_verify.segprod.Prod} {roots : Slice opt_verify.seg.Loc}
    (hroots : roots.val = argLocs p) {ad : U32} {w : U8} :
    opt_verify.seg.Loc.Mem ad w ∉ roots.val := by
  rw [hroots, argLocs, List.mem_map]
  rintro ⟨x, -, e⟩
  cases e

/-- **`GcSite.move` (a), the register clause** (`Reg NONE` excluded as a named premise:
`check_segment` refuses it in the Rust, not yet derived here). -/
theorem rootOf_reg_loc_in_row {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {rs : List beamc_core.abi.StackMapRoot}
    (row : (P.stackRoots s.func (s.m.pc + 1)).getD [] = rs.filterMap (rootAbs Arch.x86.csrs))
    {sp : I64} {ar : XA} {roots : Slice opt_verify.seg.Loc}
    (hall : ∀ l ∈ roots.val, RootOf sp rs ar l)
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val) :
    ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      Loc.reg r.val ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written := by
  intro r h
  have hm := loc_in_reg h
  have hne : r ≠ opt_verify.seg.NONE := by rintro rfl; exact noNone hm
  exact rootOf_reg_row row (hall _ hm) hne

/-- `rootOf_reg_loc_in_row` at a `CallRt`. -/
theorem rootOf_reg_loc_in {W : Type} {abi : Abi} {P : Prog} {s : State W} {liveX : Nat}
    {written : CtxField → Bool} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P s.func mf) {sym : beamc_core.mach.RtSym} {safepoint : U32}
    (hop : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    {sp : I64} {ar : XA} {roots : Slice opt_verify.seg.Loc}
    (hall : ∀ l ∈ roots.val, RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar l)
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val) :
    ∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
      Loc.reg r.val ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) liveX written :=
  rootOf_reg_loc_in_row (by rw [stackRoots_callRt hin hop hn hl, Option.getD_some])
    hall noNone

end Mach


/-! ## The E2 T6 inline lemmas (producer side) -/

/-- **E2 T6, inline `GrowStack`**: one `Gc{NONE, roots, [], 0}` step with no writes; the arena
and the stack offset are unchanged. At stack offset 0 the roots are the argument registers (with
`argLocs_kept` and `argLocs_no_mem` this is `GcSite.move` (b)); anywhere else (after `FrameEnter`,
SEGPROD-GROW-UNENTERED) they are `[Reg NONE]`, which `check_segment` refuses. -/
theorem e2_gcGrow {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ roots : alloc.vec.Vec opt_verify.seg.Loc,
      kind = .Gc opt_verify.seg.NONE roots (alloc.vec.Vec.new _) 0#u32 ∧ ws.val = [] ∧
      ar' = ar ∧ sp' = sp ∧ (sp = 0#i64 → roots.val = argLocs p') ∧
      (sp ≠ 0#i64 → roots.val = [.Reg opt_verify.seg.NONE]) := by
  obtain ⟨-, roots, -, -, hg, hk, hw, hs, -, -⟩ := one_op_growStack h
  by_cases h0 : sp = 0#i64
  · obtain ⟨hr, ha⟩ := gc_roots_args hg h0
    exact ⟨roots, hk, hw, ha, hs, fun _ => hr, fun h1 => absurd h0 h1⟩
  · obtain ⟨hr, ha⟩ := gc_roots_refused hg (.inl (by simp [Framed, h0]))
    exact ⟨roots, hk, hw, ha, hs, fun h1 => absurd h1 h0, fun _ => hr⟩

/-- **E2 T6, inline `CallRt Yield | GcAlloc`**: one `Gc{safepoint, roots, [], 0}`
step with no writes; the arena only grows, the stack offset is unchanged. With no safepoint row
(`NONE`) at offset 0 the roots are the argument registers (as for a growth); placed where `segprod`
places a collection (`Framed`) with a safepoint row, every root is a `RootOf` the row (`GcSite.move`
(a) through `rootOf_reg_loc_in` / `rootOf_slot_evalC`); a point not `Framed`, or a safepoint index out of range, has `[Reg NONE]`, which
`check_segment` refuses. -/
theorem e2_gcCallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {sym : beamc_core.mach.RtSym} {safepoint : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hs : GcSym sym)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym safepoint) pos sp start onPath
      first prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ roots : alloc.vec.Vec opt_verify.seg.Loc,
      kind = .Gc safepoint roots (alloc.vec.Vec.new _) 0#u32 ∧ ws.val = [] ∧ sp' = sp ∧
      BeamcProofs.CertCheck.AddSound.Grows ar ar' ∧
      (safepoint = opt_verify.seg.NONE → sp = 0#i64 → roots.val = argLocs p') ∧
      (∀ hl : safepoint.val < mf.safepoints.val.length, safepoint ≠ opt_verify.seg.NONE →
        Framed mf safepoint sp →
        ∀ l ∈ roots.val, RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar' l) ∧
      (¬ Framed mf safepoint sp ∨
          (safepoint ≠ opt_verify.seg.NONE ∧ mf.safepoints.val.length ≤ safepoint.val) →
        roots.val = [.Reg opt_verify.seg.NONE] ∧ ar' = ar) := by
  obtain ⟨-, roots, -, -, hg, hk, hw, hsp, -, -⟩ := one_op_callRtGc hs h
  refine ⟨roots, hk, hw, hsp, ?_, fun hn h0 => by subst hn; exact (gc_roots_args hg h0).1,
    fun hl hn hf => (gc_roots_row hg hn hl hf).2, fun hn => gc_roots_refused hg hn⟩
  by_cases hf : Framed mf safepoint sp
  · by_cases hn : safepoint = opt_verify.seg.NONE
    · subst hn
      have h0 : sp = 0#i64 := by simpa [Framed] using hf
      obtain ⟨-, rfl⟩ := gc_roots_args hg h0; exact grows_refl' _
    · by_cases hl : safepoint.val < mf.safepoints.val.length
      · exact (gc_roots_row hg hn hl hf).1
      · obtain ⟨-, rfl⟩ := gc_roots_refused hg (.inr ⟨hn, by omega⟩); exact grows_refl' _
  · obtain ⟨-, rfl⟩ := gc_roots_refused hg (.inl hf); exact grows_refl' _

end BeamcProofs.CertCheck.SegprodGcInline
