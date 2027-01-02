import BeamcProofs.CertCheck.ArithFrom
import BeamcProofs.CertCheck.BarNcWalk
import BeamcProofs.CertCheck.BarrierRow
import BeamcProofs.RouteB.Checker.BarTgtRun
import BeamcProofs.RouteB.Checker.CallResume
import BeamcProofs.RouteB.Checker.RtOutFunArity
import BeamcProofs.RouteB.Checker.RtOutRun

/-!
# `BsStartMatch` and `BsMatch` on the run (`RouteB/Checker/RtOutBs`)

At a `.rtcall` step whose call is `CallRt BsStartMatch` (`barrier = B_BS_START`, `collects = false`) or
`CallRt BsMatch` (`barrier = B_BS_MATCH`, `collects = true`), the machine calls `mach_verify.segprod.bs_call`
on the 32-byte `BsMatchState` stack slot at `arg 1`.

- `bsStart_row_full` / `bsMatch_row_full`: the rows in `RT_ENTRIES`.
- `NotBsStart` / `notBsStart_func` / `notBsStart_of_ne` / `bsStart_of_not_notBsStart`: predicate for `RtcallClause`.
- `bsStart_step` / `bsMatch_step`: producer step shape from `mach_verify.segprod.bs_call`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutBs

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarrierRow (BsStartRow BsMatchRow rt_row_bsStartMatch rt_row_bsMatch)
open BeamcProofs.CertCheck.SegprodTrace (Inv NoErr Call bs_call_bar_op)
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch heapView)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

/-! ## Predicate for `RtcallClause` -/

/-- **The producer's call is not `CallRt .BsStartMatch`.** -/
def NotBsStart {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (cl : Call mf sigs atoms) : Prop :=
  ∀ n, cl.op ≠ .CallRt .BsStartMatch n

theorem notBsStart_func {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {f n : U32} (h : cl.op = .CallFunc f n) : NotBsStart cl := by
  intro _ h'; rw [h] at h'; cases h'

theorem notBsStart_of_ne {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {cl : Call mf sigs atoms} {s : beamc_core.mach.RtSym} {n : U32}
    (h : cl.op = .CallRt s n) (hs : s ≠ .BsStartMatch) : NotBsStart cl := by
  intro _ h'; rw [h] at h'; cases h'; exact hs rfl

/-- `¬ NotBsStart cl` unpacks to `cl.op = .CallRt .BsStartMatch n0`. -/
theorem bsStart_of_not_notBsStart {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {cl : Call mf sigs atoms} (h : ¬ NotBsStart cl) :
    ∃ n0, cl.op = .CallRt .BsStartMatch n0 := by
  by_contra hno
  exact h fun n0 h1 => hno ⟨n0, h1⟩

/-! ## Table rows -/

/-- `BsStartMatch` in `RT_ENTRIES`: `kind = .RtBs`, `collects = false`, `suspends = false`. -/
theorem bsStart_row_full :
    ∃ e, mach_verify.linear.table.rt_row .BsStartMatch = ok (some e) ∧ BsStartRow e :=
  rt_row_bsStartMatch

/-- `BsMatch` in `RT_ENTRIES`: `kind = .RtBs`, `collects = true`, `suspends = false`. -/
theorem bsMatch_row_full :
    ∃ e, mach_verify.linear.table.rt_row .BsMatch = ok (some e) ∧ BsMatchRow e :=
  rt_row_bsMatch

/-! ## Producer steps -/

/-- A `CallRt .BsStartMatch` step in `one_op` yields a `B_BS_START` barrier from `bs_call`. -/
theorem bsStart_step {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos start : Usize} {sp sp' : I64} {on_path on_path' : alloc.vec.Vec U32}
    {first first' prev prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {n0 : U32} {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsStartMatch n0) pos sp start on_path first prev sub =
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws),
        p', ar', sp', on_path', first', prev', sub')) :
    b = mach_verify.segprod.B_BS_START ∧
      mach_verify.segprod.bs_call p mf ar pos sp mach_verify.segprod.B_BS_START false =
        ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws), ar') := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨r0, a1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨bs_call_bar_op h1, h1⟩

/-- A `CallRt .BsMatch` step in `one_op` yields a `B_BS_MATCH` barrier from `bs_call`. -/
theorem bsMatch_step {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos start : Usize} {sp sp' : I64} {on_path on_path' : alloc.vec.Vec U32}
    {first first' prev prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {n0 : U32} {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsMatch n0) pos sp start on_path first prev sub =
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws),
        p', ar', sp', on_path', first', prev', sub')) :
    b = mach_verify.segprod.B_BS_MATCH ∧
      mach_verify.segprod.bs_call p mf ar pos sp mach_verify.segprod.B_BS_MATCH true =
        ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws), ar') := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨r0, a1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨bs_call_bar_op h1, h1⟩

/-- Unpack `mach_verify.segprod.bs_call` when `collects = false` (`B_BS_START`). -/
theorem bs_call_nc_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {sp : I64} {op : U32}
    {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.bs_call p mf ar pos sp op false =
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws), ar')) :
    b = op ∧ imm.val = [] ∧ roots.val = [] ∧
      ∃ r1 r2 nMs nBin ar1 ar2,
        p.ri.args.val[1]? = some r1 ∧
        p.ri.args.val[2]? = some r2 ∧
        mach_verify.segprod.reg p ar r1 sp = ok (nMs, ar1) ∧
        mach_verify.segprod.reg p ar1 r2 sp = ok (nBin, ar2) ∧
        args.val = [nBin, nMs] ∧
        mach_verify.segprod.call_clobbers p ar2
          (Array.make 1#usize [UScalar.cast .U32 p.ri.cret] (by simp)).to_slice = ok (ws, ar') := by
  have hcore :
      (do
        let r1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
        let (nMs, ar1) ← mach_verify.segprod.reg p ar r1 sp
        let r2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let (nBin, ar2) ← mach_verify.segprod.reg p ar1 r2 sp
        let args1 ← (alloc.vec.Vec.new U32).push nBin
        let args2 ← args1.push nMs
        let c0 ← lift (UScalar.cast UScalarTy.U32 p.ri.cret)
        let s1 ← lift (Array.make 1#usize [c0] (by simp)).to_slice
        let (ws0, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
        ok ((core.result.Result.Ok
          (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args2
              (alloc.vec.Vec.new opt_verify.seg.Loc)) ws0) : core.result.Result mach_verify.segprod.Op U16), ar3)) =
        ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws) : core.result.Result mach_verify.segprod.Op U16), ar') := by
    unfold mach_verify.segprod.bs_call at h
    split at h
    · split at h
      · exact absurd (Result.ok_injective h) (by simp)
      · simpa only [Bool.false_eq_true, ↓reduceIte] using h
    · simpa only [Bool.false_eq_true, ↓reduceIte] using h
  obtain ⟨r1, hr1, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨⟨nMs, ar1⟩, hreg1, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨r2, hr2, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨⟨nBin, ar2⟩, hreg2, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨args1, hargs1, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨args2, hargs2, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨c0, hc0, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨s1, hs1, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  obtain ⟨⟨ws0, ar3⟩, hcc, hcore⟩ := (bind_eq_ok _ _ _).mp hcore
  have e := Result.ok_injective hcore
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
    opt_verify.seg.StepKind.Barrier.injEq] at e
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := e
  have hval1 : args1.val = [nBin] := by
    have := BeamcProofs.CertCheck.ArenaOk.vec_push_val hargs1
    simpa [alloc.vec.Vec.new] using this
  have hval2 : args2.val = [nBin, nMs] := by
    rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hargs2, hval1]
    rfl
  have hcr : c0 = UScalar.cast .U32 p.ri.cret := by
    unfold lift at hc0; exact (Result.ok_injective hc0).symm
  subst hcr
  have hs1' : s1 = (Array.make 1#usize [UScalar.cast .U32 p.ri.cret] (by simp)).to_slice := by
    unfold lift at hs1; exact (Result.ok_injective hs1).symm
  subst hs1'
  have hv_idx : ∀ {v : alloc.vec.Vec U8} {i : Usize} {x : U8},
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) v i = ok x →
      v.val[i.val]? = some x := by
    intro v i x hi
    obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok v i x hi
    exact List.getElem?_eq_getElem hlt
  exact ⟨rfl, rfl, rfl, r1, r2, nMs, nBin, ar1, ar2, hv_idx hr1, hv_idx hr2, hreg1, hreg2, hval2, hcc⟩

/-! ## `atomTrue` / `atomFalse` facts -/

/-- `ATOM_TRUE` (`(1 << 6) | 0x0B = 75`) encoded in `bs_start_bo_row` matches `MachEv.atomTrue`. -/
theorem atomTrue_val : ((1#u64).bv <<< 6 ||| (0x0B#u64).bv).toNat = 75 := by decide

/-- `ATOM_TRUE` is distinct from `TERM_THE_NON_VALUE`. -/
theorem atomTrue_ne_theNonValue : MachEv.atomTrue ≠ MachEv.theNonValue := by
  unfold MachEv.atomTrue MachEv.theNonValue; decide

/-- `ATOM_FALSE` is distinct from `MachEv.atomTrue`. -/
theorem atomFalse_ne_atomTrue : MachEv.atomFalse ≠ MachEv.atomTrue := by
  unfold MachEv.atomFalse MachEv.atomTrue; decide

/-! ## Non-collecting `B_BS_START` barrier facts -/

/-- `B_BS_START` is not a collecting barrier (`collects = false` in `RT_ENTRIES`). -/
theorem bsStart_barrier_collects_false :
    certcheck_mach.barrier_collects mach_verify.segprod.B_BS_START = ok false := by
  obtain ⟨e, he, er⟩ := bsStart_row_full
  unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row
  have h1 : mach_verify.segprod.B_BS_START ≠ mach_verify.segprod.B_BIFCMP := by
    unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_BIFCMP; decide
  have h2 : mach_verify.segprod.B_BS_START ≠ mach_verify.segprod.B_ADD := by
    unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_ADD; decide
  have h3 : mach_verify.segprod.B_BS_START ≠ mach_verify.segprod.B_SUB := by
    unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_SUB; decide
  have h4 : mach_verify.segprod.B_BS_START ≠ mach_verify.segprod.B_MUL := by
    unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_MUL; decide
  simp [h1, h2, h3, h4, he, er.collects]

/-- On `B_BS_START`, `cret = atomTrue` iff the source operand is a bitstring or match context
(directly from the tightened `MachEv.RowSem.holds .bsStartMatch`). -/
theorem bsStart_holds_iff {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {rt : BeamcProofs.Spec.Runtime World}
    {s s' : MachEv.State World} {tr : BeamcProofs.Spec.Trace} {w₁ : World}
    (h : MachEv.RowSem.holds arch abi prog rt .bsStartMatch s tr w₁ s') :
    tr = [] ∧ w₁ = s.proc.world ∧
    (s'.m.regs arch.retReg = MachEv.atomTrue ∨ s'.m.regs arch.retReg = MachEv.atomFalse) ∧
    (∀ v, FullRepr (heapView arch prog s) (arch.arg s.m 2) v →
      (s'.m.regs arch.retReg = MachEv.atomTrue ↔ ((∃ b, v = .bitstring b) ∨ (∃ a, v = .matchCtx a)))) := by
  obtain ⟨htr, hw, -, -, -, -, hor, hiff, -, -⟩ := h
  exact ⟨htr, hw, hor, hiff⟩

/-- `bs_call` (`collects = false`) only writes `cret`. -/
theorem bsStart_onlyPlaces {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {p : mach_verify.segprod.Prod} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hcc : mach_verify.segprod.call_clobbers p ar2
      (Array.make 1#usize [UScalar.cast .U32 p.ri.cret] (by simp)).to_slice = ok (ws, ar')) :
    BeamcProofs.CertCheck.BarRetReg.OnlyPlaces (BeamcProofs.RouteB.Checker.MachInv.wArena ar)
      (fun q => q = .reg p.ri.cret.val) ws.val := by
  have oR := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
  intro w hw hv
  obtain ⟨r, hr, hl⟩ := oR w hw hv
  have hr' : r = UScalar.cast .U32 p.ri.cret := by
    simpa [Std.Array.make, Array.to_slice] using hr
  subst hr'
  exact ⟨.reg p.ri.cret.val, rfl, UScalar.cast .U32 p.ri.cret, by rw [hl],
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)⟩

/-- At a non-collecting `B_BS_START` barrier, `tgt_event` preserves `tags` and `sizes` (`FactsKept`). -/
theorem bsStart_factsKept (R0 : BeamcProofs.SsaSym.W.Reads)
    {seg : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {psT ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {a : opt_verify.seg.SymStep} {immA : alloc.vec.Vec U64}
    {argsA : alloc.vec.Vec U32} {rootsA : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : seg.steps.val[step.val]? = some a)
    (hkA : a.kind = .Barrier mach_verify.segprod.B_BS_START immA argsA rootsA)
    (hte : certcheck_mach.path_check.tgt_event ar seg st psT cur
      (.Barrier step mach_verify.segprod.B_BS_START imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hsrt : BeamcProofs.CertCheck.RegFile.Sorted st.regs.val) :
    BeamcProofs.CertCheck.FactDefs.FactsKept st st2 := by
  obtain ⟨vals, ar1, res, terms, bp⟩ := BeamcProofs.CertCheck.EventBarrier.barParts_of hte
  obtain ⟨st1', hfin, cs', hcs'⟩ := bp.2.2.2.1
  obtain ⟨stp', ws, c0, arA, stA, stN, v0, st3, hs, hg, hst2, -, wi, ⟨v1, -, hst2_eq⟩, -⟩ :=
    BeamcProofs.CertCheck.FinishBarrier.finish_barrier_spec hfin
      (fun _ _ _ _ _ _ hg => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R0 hg hsrt)
  obtain rfl : a = stp' := Option.some.inj (hstp.symm.trans hs)
  obtain ⟨-, -, estA⟩ := BeamcProofs.CertCheck.BarResPin.barrierGc_nc hg
    fun op1 imm1 args1 roots1 k1 => by rw [hkA] at k1; cases k1; exact bsStart_barrier_collects_false
  obtain ⟨Tnk, hTnk⟩ := hst2
  obtain ⟨ie, ve, -, -, estN⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hTnk.2
  obtain ⟨-, est3, -⟩ := wi
  have ht : st2.tags = st.tags := by
    rw [hcs']; dsimp only
    rw [hst2_eq]; dsimp only
    rw [est3]; dsimp only
    rw [estN]; dsimp only
    exact congrArg certcheck_mach.MState.tags estA
  have hz : st2.sizes = st.sizes := by
    rw [hcs']; dsimp only
    rw [hst2_eq]; dsimp only
    rw [est3]; dsimp only
    rw [estN]; dsimp only
    exact congrArg certcheck_mach.MState.sizes estA
  exact .of_eq ⟨ht, hz⟩

/-! ## Source-side `execPrim .bsStartMatch` -/

/-- Source `execPrim .bsStartMatch` succeeds silently when the operand is a bitstring. -/
theorem bsStart_exec_bitstring (rt : BeamcProofs.Spec.Runtime World)
    (s : BeamcProofs.Spec.FullMachine.State World) (op : BeamcProofs.Spec.FullSsa.Operand)
    (dst : Nat) (failBlk : Option Nat)
    (slice : BeamcProofs.Spec.BitSlice)
    (hread : op.read s.frame.regs = some (.bitstring slice)) :
    BeamcProofs.Spec.FullSsa.execPrim rt s ⟨.bsStartMatch, [op], [dst], failBlk⟩ =
      .next [] ({ s with process := { s.process with heap := s.process.heap.push ⟨slice, 0⟩ } }.advance.withRegs
        (s.frame.regs.write dst (.matchCtx s.process.heap.size))) := by
  simp [BeamcProofs.Spec.FullSsa.execPrim, hread, BeamcProofs.Spec.Prim.eval,
    BeamcProofs.Spec.FullSsa.bindResults]

/-- Source `execPrim .bsStartMatch` succeeds silently when the operand is a live match context. -/
theorem bsStart_exec_matchCtx (rt : BeamcProofs.Spec.Runtime World)
    (s : BeamcProofs.Spec.FullMachine.State World) (op : BeamcProofs.Spec.FullSsa.Operand)
    (dst : Nat) (failBlk : Option Nat)
    (addr : Nat) (ctx : BeamcProofs.Spec.MatchCtx)
    (hread : op.read s.frame.regs = some (.matchCtx addr))
    (hctx : s.process.heap[addr]? = some ctx) :
    BeamcProofs.Spec.FullSsa.execPrim rt s ⟨.bsStartMatch, [op], [dst], failBlk⟩ =
      .next [] (s.advance.withRegs (s.frame.regs.write dst (.matchCtx addr))) := by
  have hev : BeamcProofs.Spec.Prim.eval rt s.currentModule s.process .bsStartMatch [.matchCtx addr] =
      .values [.matchCtx addr] s.process [] := by
    simp [BeamcProofs.Spec.Prim.eval]
    change (s.process.heap[addr]?.map (addr, ·)) ≠ none
    simp [hctx]
  simp [BeamcProofs.Spec.FullSsa.execPrim, hread, hev, BeamcProofs.Spec.FullSsa.bindResults]

/-- Source `execPrim .bsStartMatch` jumps silently to `failBlk` when the operand is neither a
bitstring nor a live match context. -/
theorem bsStart_exec_fail (rt : BeamcProofs.Spec.Runtime World)
    (s : BeamcProofs.Spec.FullMachine.State World) (op : BeamcProofs.Spec.FullSsa.Operand)
    (dst target : Nat) (v : BeamcProofs.Spec.FullVal)
    (hread : op.read s.frame.regs = some v)
    (hnbs : ∀ slice, v ≠ .bitstring slice)
    (hnctx : ∀ addr, v = .matchCtx addr → s.process.heap[addr]? = none) :
    BeamcProofs.Spec.FullSsa.execPrim rt s ⟨.bsStartMatch, [op], [dst], some target⟩ =
      BeamcProofs.Spec.FullMachine.jump rt s target := by
  have hev : BeamcProofs.Spec.Prim.eval rt s.currentModule s.process .bsStartMatch [v] =
      .failed BeamcProofs.Spec.FullMachine.badarg s.process [] := by
    cases v with
    | bitstring slice => exact absurd rfl (hnbs slice)
    | matchCtx addr =>
      have hc := hnctx addr rfl
      change (if (s.process.heap[addr]?.map (addr, ·)).isSome then
        BeamcProofs.Spec.PrimOutcome.values [.matchCtx addr] s.process
      else BeamcProofs.Spec.PrimOutcome.failed BeamcProofs.Spec.FullMachine.badarg s.process) = _
      simp [hc]
    | _ => rfl
  simp [BeamcProofs.Spec.FullSsa.execPrim, hread, hev, BeamcProofs.Spec.TracedStep.prepend]
  cases BeamcProofs.Spec.FullMachine.jump rt s target <;> rfl

/-- `BsStartMatch` has `fail_sentinel = none` (`result = .Own`), so `rt_exc_value` is always `false`. -/
theorem bsStart_rt_exc_false (p : mach_verify.segprod.Prod)
    (mf : BeamcCore.Mach.mach.PhysMachFunction) (atPos : Usize) (k : U64) :
    mach_verify.segprod.rt_exc_value p mf atPos .BsStartMatch k = ok false := by
  unfold mach_verify.segprod.rt_exc_value
  have e0 : abi_names.native_thunk.NativeThunk.from_rt .BsStartMatch = ok .BsStartMatch := by
    unfold abi_names.native_thunk.NativeThunk.from_rt; rfl
  rw [e0]
  simp only [bind_ok]
  obtain ⟨e, he, er⟩ := bsStart_row_full
  have hrf : e.result = .Own ∧ e.fail_sentinel = none := by
    obtain ⟨a, hA, hlen, hne, h15, ⟨e16, h16, r16⟩, ⟨e17, h17, r17⟩, ⟨e18, h18, r18⟩, -⟩ :=
      BeamcProofs.CertCheck.BarrierRow.rt_entries_bifCmp
    have h18_eq := BeamcProofs.CertCheck.BarrierRow.rt_row_scan hA hlen
      (.inr (.inr (.inr (.inl rfl)))) (by omega) h18 r18.key (fun j hj => by
        rcases Nat.lt_or_ge j 15 with h | h
        · obtain ⟨ej, hej, -, -, -, hj', -, -⟩ := hne j h; exact ⟨ej, hej, hj'⟩
        · obtain rfl | rfl | rfl : j = 15 ∨ j = 16 ∨ j = 17 := by omega
          · exact ⟨_, h15, by simp [BeamcProofs.CertCheck.BarrierRow.bifCmpRow]⟩
          · exact ⟨_, h16, by rw [r16.key]; simp⟩
          · exact ⟨_, h17, by rw [r17.key]; simp⟩)
    have : e = e18 := Option.some.inj (Result.ok_injective (he.symm.trans h18_eq))
    subst this
    have c1 : mach_verify.linear.table.CTX_EXC_CLASS = ok 64#u16 := by
      unfold mach_verify.linear.table.CTX_EXC_CLASS; rfl
    have c2 : mach_verify.linear.table.CTX_EXC_REASON = ok 128#u16 := by
      unfold mach_verify.linear.table.CTX_EXC_REASON; rfl
    have c3 : mach_verify.linear.table.CTX_EXC_TRACE = ok 256#u16 := by
      unfold mach_verify.linear.table.CTX_EXC_TRACE; rfl
    have s4 : (1#u16 <<< 4#i32 : Result Std.U16) = ok 16#u16 := rfl
    have s1 : (1#u16 <<< 1#i32 : Result Std.U16) = ok 2#u16 := rfl
    unfold mach_verify.linear.table.RT_ENTRIES at hA
    simp only [mach_verify.linear.table.CTX_EXC, mach_verify.linear.table.CTX_STACK_LIMIT,
      mach_verify.linear.table.CTX_SAVED_SP, c1, c2, c3, s4, s1, lift, bind_ok] at hA
    have hA' := Result.ok_injective hA
    subst hA'
    simp only [Array.make] at h18
    have := Option.some.inj h18
    subst this
    exact ⟨rfl, rfl⟩
  rw [he]
  simp only [bind_ok, hrf.1, hrf.2]
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    read_discriminant]
  exact congrArg ok (decide_eq_false (by intro h; have := congrArg IScalar.val h; simp at this))

/-- Returning from `CallRt .BsStartMatch` never lands at an exception-check failure (`AtFail`). -/
theorem bsStart_not_atFail {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {g : Nat} {s : MachEv.State World}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {n0 : U32}
    (hcop : cl.op = .CallRt .BsStartMatch n0)
    (hri : cl.pB.ri = (P.W g).p0.ri)
    (fE : s.func = g) (pE : s.m.pc = cl.pos.val + 1) :
    ¬ BeamcProofs.RouteB.Checker.MacroBounds.AtFail P s := by
  rintro ⟨-, q, l', im', K, hpc, -, -⟩
  rw [fE] at K
  have hq : q = cl.pos := by
    apply UScalar.eq_of_val_eq
    rw [pE] at hpc
    omega
  subst hq
  obtain ⟨im'', k'', -, -, hexc⟩ := K.cmp
  have hres := hexc cl.pB hri (fun r n h => by rw [cl.atOp, hcop] at h; cases h)
  unfold mach_verify.segprod.call_exc_value at hres
  obtain ⟨mo, hmo, hres⟩ := (bind_eq_ok _ _ _).mp hres
  have hmo_eq : mo = .CallRt .BsStartMatch n0 := by
    obtain ⟨lt', h2'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
    have h0 := List.getElem?_eq_getElem lt'
    rw [← h2', cl.atOp] at h0
    exact (Option.some.inj h0).symm.trans hcop
  subst hmo_eq
  rw [bsStart_rt_exc_false] at hres
  exact absurd (Result.ok_injective hres) (by decide)

/-- `sp_args B_BS_START = ok 1#usize` (the 32-byte `BsMatchState` stack slot is passed last). -/
theorem bsStart_sp_args_one :
    certcheck_mach.sp_args mach_verify.segprod.B_BS_START = ok 1#usize := by
  unfold certcheck_mach.sp_args
  have h1 : mach_verify.segprod.B_BS_START ≠ mach_verify.segprod.B_ADD := by
    unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_ADD; decide
  have h2 : mach_verify.segprod.B_BS_START ≠ mach_verify.segprod.B_SUB := by
    unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_SUB; decide
  simp [h1, h2]

/-- `MachEv.atomTrue` equals `BitVec.ofNat 64 75` (matching `bs_start_bo_row`). -/
theorem atomTrue_eq_ofNat75 : MachEv.atomTrue = BitVec.ofNat 64 75 := by
  unfold MachEv.atomTrue; decide

/-- `MachEv.atomTrue` represents `.atom 1` in any heap view. -/
theorem atomTrue_laneRepr {view : HeapView} :
    LaneRepr view .Term MachEv.atomTrue (.atom 1) := by
  have heq : MachEv.atomTrue = BitVec.ofNat 64 (BeamcProofs.Spec.encodeAtom 1).toNat := by
    unfold MachEv.atomTrue BeamcProofs.Spec.encodeAtom; decide
  rw [heq]
  exact fullRepr_atom (by decide)

/-- `MachEv.atomFalse` represents `.atom 0` in any heap view. -/
theorem atomFalse_laneRepr {view : HeapView} :
    LaneRepr view .Term MachEv.atomFalse (.atom 0) := by
  have heq : MachEv.atomFalse = BitVec.ofNat 64 (BeamcProofs.Spec.encodeAtom 0).toNat := by
    unfold MachEv.atomFalse BeamcProofs.Spec.encodeAtom; decide
  rw [heq]
  exact fullRepr_atom (by decide)

/-- Any return word of `BsStartMatch` represents a `.Term` (`atomTrue` or `atomFalse`). -/
theorem bsStart_ret_laneRepr {view : HeapView} {w : BitVec 64}
    (h : w = MachEv.atomTrue ∨ w = MachEv.atomFalse) :
    ∃ v, LaneRepr view .Term w v := by
  rcases h with rfl | rfl
  · exact ⟨.atom 1, atomTrue_laneRepr⟩
  · exact ⟨.atom 0, atomFalse_laneRepr⟩

/-! ## Stack invariant across `CallRt .BsStartMatch` -/

/-- `StackR` is preserved across a `CallRt .BsStartMatch` step (`collects = false`, `suspends = false`). -/
theorem stack_bsStart {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : BeamcProofs.SsaSym.Sigs}
    {R : BeamcProofs.RouteB.Checker.CutWhole.WRun P BeamcProofs.Sim.F0.AbiWitness.abiReal}
    (S : BeamcProofs.RouteB.Checker.WholeStep.ProgStat P BeamcProofs.Sim.F0.AbiWitness.abiReal row sigs)
    (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : BeamcProofs.RouteB.Checker.RunGuard.CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat}
    (ht : t = BeamcProofs.RouteB.Checker.MidState.movePc t0 q)
    (here : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep t)
    (here' : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep t')
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next)
    (sem : (P.tbl.row cal).sem = .bsStartMatch)
    {tr : BeamcProofs.Spec.Trace}
    (sat : MachEv.RowSat P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog P.runtime
      P.tbl.signals (P.tbl.row cal) t tr t')
    {ks : List (BeamcProofs.RouteB.Checker.CutWhole.Kont World)}
    {σs σ' : BeamcProofs.Spec.FullMachine.State World}
    (stack : BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row ks σs t0)
    (pk : BeamcProofs.SsaSym.Ext.ProcKeep σs σ')
    (nc : σs.frame.caught = none) :
    BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh, hd⟩ := stack
  have cb := BeamcProofs.RouteB.Checker.CallContract.rowSat_callBack sat next here.extra
  have ahead1 : BeamcProofs.CertCheck.WorldAhead.Ahead P.runtime P.arch P.prog σs t :=
    BeamcProofs.RouteB.Checker.AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  have nc' : σ'.frame.caught = none := by
    cases e : σ'.frame.caught with
    | none => rfl
    | some x => exact absurd (pk.caught x e) (by rw [nc]; nofun)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_, .of_none nc' (hd.clear.of_eq pk.stack)⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine BeamcProofs.RouteB.Checker.CalleeRun.stackK_keep sk pk.stack fr fun a site ka => ?_
    have ka' : BeamcProofs.RouteB.Checker.CalleeRun.Kept P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog a t := by
      rw [ht]
      exact BeamcProofs.RouteB.Checker.AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact BeamcProofs.RouteB.Checker.KeptStep.kept_row cs.run cs.probe
      (BeamcProofs.RouteB.Checker.StoreRun.tblFacts_of S x86)
      (BeamcProofs.RouteB.Checker.StoreRun.limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine BeamcProofs.CertCheck.WorldAhead.Ahead.row (signals := P.tbl.signals)
      (fun h => by rw [htbl] at h; exact h) ahead1 sat (by rw [sem]; rfl) (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    exact BeamcProofs.CertCheck.WorldAhead.effect_of_quiet pk hh.2.1
  · rw [fn']
    exact rc
  · exact nh.keep pk.handlers pk.stack

/-- The `BsStartMatch` row in `P.tbl` (`collects = false`, `resumes = .next`, `sem = .bsStartMatch`). -/
theorem bsStart_row_abi {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : BeamcProofs.SsaSym.Sigs}
    (S : BeamcProofs.RouteB.Checker.WholeStep.ProgStat P BeamcProofs.Sim.F0.AbiWitness.abiReal row sigs) :
    (P.tbl.row (.rt .BsStartMatch)).collects = false ∧
    (P.tbl.row (.rt .BsStartMatch)).resumes = .next ∧
    (P.tbl.row (.rt .BsStartMatch)).sem = .bsStartMatch ∧
    (P.tbl.row (.rt .BsStartMatch)).mayExit = false := by
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  rw [htbl]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `EntryCsr` is preserved across a `CallRt .BsStartMatch` step (`collects = false`,
and the 32-byte `BsMatchState` slot lies strictly below the saved-CSR area). -/
theorem entry_bsStart {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : BeamcProofs.SsaSym.Sigs}
    {R : BeamcProofs.RouteB.Checker.CutWhole.WRun P BeamcProofs.Sim.F0.AbiWitness.abiReal}
    (S : BeamcProofs.RouteB.Checker.WholeStep.ProgStat P BeamcProofs.Sim.F0.AbiWitness.abiReal row sigs)
    (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : BeamcProofs.RouteB.Checker.RunGuard.CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat}
    (ht : t = BeamcProofs.RouteB.Checker.MidState.movePc t0 q)
    (here : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep t)
    {tr : BeamcProofs.Spec.Trace} {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next)
    (sat : MachEv.RowSat P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog P.runtime
      P.tbl.signals (P.tbl.row cal) t tr t')
    {eC : Nat → BitVec 64}
    (homes : ∀ r ∈ P.arch.csrs, BeamcProofs.RouteB.Checker.Callee.homeCsr P.arch P.prog t r = eC r)
    (keep : (P.tbl.row cal).collects = false → ∀ r ∈ Arch.x86.csrs,
      BeamcProofs.RouteB.Checker.Callee.homeCsr Arch.x86 P.prog t' r =
        BeamcProofs.RouteB.Checker.Callee.homeCsr Arch.x86 P.prog t r)
    {ks : List (BeamcProofs.RouteB.Checker.CutWhole.Kont World)}
    {σs : BeamcProofs.Spec.FullMachine.State World}
    (stack : BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row ks σs t0)
    (ent : BeamcProofs.RouteB.Checker.CutWhole.EntryCsr P BeamcProofs.Sim.F0.AbiWitness.abiReal eC ks t0) :
    BeamcProofs.RouteB.Checker.CutWhole.EntryCsr P BeamcProofs.Sim.F0.AbiWitness.abiReal
      (BeamcProofs.RouteB.Checker.Callee.homeCsr P.arch P.prog t') ks t' :=
  BeamcProofs.RouteB.Checker.GcRun.entry_inline S x86 cs ht here hcal next sat homes keep stack.2.1 ent

/-! ## Non-collecting `B_BS_START` barrier coherence -/

/-- `M.frame` for `B_BS_START` holds vacuously: `args.val = [nBin, nMs]` has length 2, so `args.val[2]? = none`. -/
theorem bsStart_frameWords_vacuous {P : BeamcProofs.SsaSym.W.WEnv → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R R' : BeamcProofs.SsaSym.W.Reads}
    {spW : BitVec 64} {args : Slice U32} {nBin nMs : U32}
    (hargs : args.val = [nBin, nMs])
    (hfw : BeamcProofs.CertCheck.BarNcState.FrameWords P Zn R R' spW)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} :
    ∃ spW0, BeamcProofs.CertCheck.BarNcState.FrameWords P Zn R R' spW0 ∧
      ∀ (A : BeamcCore.Opt.ssa_sym.sym.Arena) E ρ φ, ar.nodes.val <+: A.nodes.val →
        BeamcProofs.CertCheck.Walk.Facts A →
        BeamcProofs.CertCheck.Coh.Coh Zn R A st E ρ φ → P E →
        ∀ i1 sb sk, args.val[2]? = some i1 → certcheck_mach.base_off A i1 = ok (sb, sk) →
          A.nodes.val[sb.val]? = some .SpEntry → spW0 = E.spEntry + sk.bv :=
  ⟨spW, hfw, fun _ _ _ _ _ _ _ _ _ _ _ h2 => by simp [hargs] at h2⟩

/-- `CallTgt`'s non-collecting barrier coherence (`CohAtP` + `FactsKept`) for `B_BS_START`. -/
theorem bsStart_bar_nc {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {eC : Nat → BitVec 64} {pin : BeamcProofs.CertCheck.CutWalk.EntryPin} {c : Nat}
    {ma : BeamcProofs.SsaSym.W.Openings} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {σs : BeamcProofs.Spec.FullMachine.State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : BeamcProofs.CertCheck.CutWalk.Accepted X pi ci ar0 w0)
    (ct : BeamcProofs.CertCheck.CutWalk.PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length)
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : BeamcProofs.CertCheck.CutWalk.TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {step : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (X.segs.val[ci.val]'hsg)
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]'hpc).g_arms) y
      (ar, st, cur, .Barrier step mach_verify.segprod.B_BS_START imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (X.segs.val[ci.val]'hsg) st psT cur
      (.Barrier step mach_verify.segprod.B_BS_START imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    (uq2 : BeamcProofs.CertCheck.Walk.ValUniq ar2)
    (sia2 : BeamcProofs.CertCheck.Walk.InArena (ar2, st2))
    {stp : opt_verify.seg.SymStep} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : (X.segs.val[ci.val]'hsg).steps.val[step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BS_START imm' args' ro)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena}
    (chk : opt_verify.seg.check_segment arC (X.segs.val[ci.val]'hsg) = ok true)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    (gcs : st2.epoch ∈ ps'.gc_epochs.val)
    {R R' : BeamcProofs.SsaSym.W.Reads} (memR : R'.mem = σt'.m.mem)
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → U64 → Nat → BeamcProofs.SsaSym.W.Reads}
    {H : Nat → HeapView} (hRR : RR ar0 w0 (i + 1) = R')
    (hH : H (i + 1) = heapView X.arch X.prog σt')
    {rets : List U32} (onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, R'.reg q.val = MachEv.atomTrue ∨ R'.reg q.val = MachEv.atomFalse)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term)
    (noF0 : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (ba0 : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (pf0 : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1))
    (al0 : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (vo : BeamcProofs.CertCheck.CutWalk.ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0
      (BeamcProofs.CertCheck.RetWord.pwOf X RR H ci pi ar0 w0) y psT vn npin)
    (coh : BeamcProofs.CertCheck.Walk.CohAtP
      (BeamcProofs.CertCheck.CutWalk.CutEnvV X eC pin ma Zn npin y psT) Zn R
      (heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st))
    (M : BeamcProofs.CertCheck.BarNcWalk.NcMach X σt σt' R R'
      (BeamcProofs.CertCheck.CutWalk.CutEnvV X eC pin ma Zn npin y psT) stp
      (alloc.vec.Vec.deref args') ar st Zn Zn') :
    (∃ fz mv, BeamcProofs.CertCheck.Walk.CohAtP
        (BeamcProofs.CertCheck.CutWalk.CutEnvV X eC pin ma Zn'
          (BeamcProofs.CertCheck.CutWalk.barPin ps' npin fz st2 R' mv)
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
        Zn' R' (heapView X.arch X.prog σt') cm ma
        (BeamcProofs.CertCheck.CutWalk.excVn psT ps' npin vn) fz ps'.lits (ar2, st2) ∧
      (∀ x w, npin x = some w → fz x = some w) ∧
      (∀ x w, mv x = some w → npin x = none → fz x = some w)) ∧
    BeamcProofs.CertCheck.FactDefs.FactsKept st st2 := by
  refine ⟨BeamcProofs.CertCheck.BarNcWalk.coh_barrier_nc BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
    hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk bsStart_barrier_collects_false bsStart_sp_args_one
    chk off sees memOpen gcs memR hRR hH onlyR
    (fun q hq => .inl (bsStart_ret_laneRepr (retW q hq)))
    resTy noF0 ba0 pf0 al0 vo coh M,
    bsStart_factsKept R hstp hk hte coh.1.1⟩

/-- A `barrier_key` for `.Prim ds .BsStartMatch pa (some t)` has key `B_BS_START`. -/
theorem bsStart_barrier_key_op {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : U32}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .BsStartMatch pa (some t)) = ok (some key)) :
    key.1 = certcheck_mach.path_check.B_BS_START := by
  have ho_none : ∀ {o1}, certcheck_mach.path_check.prim_query_key .BsStartMatch = ok o1 → o1 = none := by
    intro o1 ho1
    unfold certcheck_mach.path_check.prim_query_key at ho1
    obtain ⟨⟨code, k⟩, hk, ho1⟩ := (bind_eq_ok _ _ _).mp ho1
    obtain ⟨o2, ho2, ho1⟩ := (bind_eq_ok _ _ _).mp ho1
    cases o2 with
    | none => exact (Result.ok_injective ho1).symm
    | some row =>
      have hpro := BeamcProofs.SsaSym.Ext.prim_row_ok ho2 row rfl
      unfold encode.prim_key at hk
      obtain ⟨⟨c2, p2⟩, hser, hk⟩ := (bind_eq_ok _ _ _).mp hk
      obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
      obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
      obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
      have ec : c2 = code := (Prod.mk.inj (Result.ok_injective hk)).1
      subst ec
      have hadm := BeamcProofs.SsaSym.Ext.serialize_prim_admitted hser
      rcases hpro.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
      · cases hadm.1 hc
      · cases hadm.2.1 hc
      · obtain ⟨_, _, _, h⟩ := hadm.2.2.1 hc; cases h
      · cases hadm.2.2.2.1 hc
      · cases hadm.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.2.2.1 hc
      · cases hadm.2.2.2.2.2.2.2.2 hc
  unfold certcheck_mach.path_check.barrier_key at hkey
  simp only [bind_ok, ↓reduceIte, core.option.Option.is_some, core.option.Option.is_none] at hkey
  split at hkey
  · split at hkey
    · obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
      have e := Option.some.inj (Result.ok_injective hkey); rw [← e]
    · obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
      split at hkey
      · obtain ⟨o1, ho1, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
        have := ho_none ho1; subst this; simp at hkey
      · simp at hkey
  · obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
    split at hkey
    · obtain ⟨o1, ho1, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
      have := ho_none ho1; subst this; simp at hkey
    · simp at hkey

/-- Conversely, `barrier_key ins = ok (some key)` with `key.1 = B_BS_START` means `ins` is
`.Prim ds .BsStartMatch pa (some t)` with 1 dest, 1 arg, empty `imm`, and `key.2.2.val = pa.val`. -/
theorem bsStart_barrier_key_inv {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    (hop : key.1 = certcheck_mach.path_check.B_BS_START) :
    ∃ ds d pa src t, ins = .Prim ds .BsStartMatch pa (some t) ∧
      ds.val = [d] ∧ pa.val = [src] ∧ key.2.1.val = [] ∧ key.2.2.val = pa.val := by
  have ne_bif : certcheck_mach.path_check.B_CALL_BIF ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_CALL_BIF certcheck_mach.path_check.B_BS_START; decide
  have ne_direct : certcheck_mach.path_check.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_BS_START; decide
  have ne_apply : certcheck_mach.path_check.B_CALL_APPLY ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_BS_START; decide
  have ne_fun : certcheck_mach.path_check.B_CALL_FUN ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_CALL_FUN certcheck_mach.path_check.B_BS_START; decide
  have ne_prim : certcheck_mach.path_check.B_PRIM ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_BS_START; decide
  have ne_send : certcheck_mach.path_check.B_SEND ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_BS_START; decide
  have ne_mf : certcheck_mach.path_check.B_MAKE_FUN ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_BS_START; decide
  have ne_add : certcheck_mach.path_check.B_ADD ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_ADD certcheck_mach.path_check.B_BS_START; decide
  have ne_sub : certcheck_mach.path_check.B_SUB ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_SUB certcheck_mach.path_check.B_BS_START; decide
  have ne_mul : certcheck_mach.path_check.B_MUL ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_MUL certcheck_mach.path_check.B_BS_START; decide
  have ne_bm : certcheck_mach.path_check.B_BS_MATCH ≠ certcheck_mach.path_check.B_BS_START := by
    unfold certcheck_mach.path_check.B_BS_MATCH certcheck_mach.path_check.B_BS_START; decide
  have hcl : ∀ {v w : alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
      alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone v = ok w → w.val = v.val := by
    intro v w hw
    have : alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone v = ok v :=
      BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl) v
    rw [Result.ok_injective (hw.symm.trans this)]
  cases ins with
  | Add _ _ _ _ | Sub _ _ _ _ | Mul _ _ _ _ | CallDirect _ _ _ _ | CallBif _ _ _ _ _
  | CallApply _ _ _ _ _ | Send _ _ _ _ | MakeFun _ _ _ | CallFun _ _ _ _ =>
    exfalso
    unfold certcheck_mach.path_check.barrier_key at hkey
    first
      | (obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey;
         first
           | (have := Option.some.inj (Result.ok_injective hkey); rw [← this] at hop; exact absurd hop (by assumption))
           | (obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey;
              first
                | (have := Option.some.inj (Result.ok_injective hkey); rw [← this] at hop; exact absurd hop (by assumption))
                | (obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey;
                   have := Option.some.inj (Result.ok_injective hkey); rw [← this] at hop; exact absurd hop (by assumption))))
  | Prim ds pop pa fl =>
    have tail_ne : ∀ (ht : (do
        let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) pop (alloc.vec.Vec.deref pa)
          (core.option.Option.is_some fl)
        if b = true then do
          let o1 ← certcheck_mach.path_check.prim_query_key pop
          match o1 with
          | none => ok none
          | some imm => do
            let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pa
            ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
        else ok none) = ok (some key)), False := by
      intro ht
      obtain ⟨b, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
      split at ht
      · obtain ⟨o1, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
        cases o1 with
        | none => simp at ht
        | some imm =>
          obtain ⟨v, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
          have e := Option.some.inj (Result.ok_injective ht)
          rw [← e] at hop
          exact ne_prim hop
      · simp at ht
    unfold certcheck_mach.path_check.barrier_key at hkey
    dsimp only at hkey
    by_cases hpop : pop = .BsStartMatch
    · subst hpop
      simp only [bind_ok, ↓reduceIte] at hkey
      by_cases hd : alloc.vec.Vec.len ds = 1#usize
      · simp only [hd, ↓reduceIte] at hkey
        by_cases hp : alloc.vec.Vec.len pa = 1#usize
        · simp only [hp, ↓reduceIte] at hkey
          cases fl with
          | none =>
            simp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at hkey
            exact (tail_ne hkey).elim
          | some t =>
            simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hkey
            obtain ⟨v, hv, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
            have e := Option.some.inj (Result.ok_injective hkey)
            subst e
            have hdl : ds.val.length = 1 := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val hd
            have hpl : pa.val.length = 1 := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val hp
            rcases hdv : ds.val with _ | ⟨d, _ | _⟩
            · simp [hdv] at hdl
            · rcases hpv : pa.val with _ | ⟨src, _ | _⟩
              · simp [hpv] at hpl
              · exact ⟨ds, d, pa, src, t, rfl, hdv, hpv, rfl, hcl hv⟩
              · simp [hpv] at hpl
            · simp [hdv] at hdl
        · exfalso
          simp only [hp, ↓reduceIte] at hkey
          exact tail_ne hkey
      · exfalso
        simp only [hd, ↓reduceIte] at hkey
        exact tail_ne hkey
    · exfalso
      obtain ⟨b, hb, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
      have hbf : b = false := by
        cases pop <;> first | exact absurd rfl hpop | exact (Result.ok_injective hb).symm
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte] at hkey
      obtain ⟨b2, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hkey
        exact tail_ne hkey
      · simp only [↓reduceIte] at hkey
        split at hkey
        · split at hkey
          · split at hkey
            · obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
              obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
              obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
              obtain ⟨_, -, hkey⟩ := (bind_eq_ok _ _ _).mp hkey
              have e := Option.some.inj (Result.ok_injective hkey)
              rw [← e] at hop
              exact ne_bm hop
            · exact tail_ne hkey
          · exact tail_ne hkey
        · exact tail_ne hkey
  | _ =>
    exfalso
    unfold certcheck_mach.path_check.barrier_key at hkey
    simp at hkey

/-- 2×2 dichotomy at `bs_start_bo_row`: either `takes` agrees with `ret ≠ ATOM_TRUE`
(`false`/`atomTrue` or `true`/`atomFalse`), or `takes` disagrees and triggers `SrcOff`. -/
theorem bsStart_bo_dichotomy {w : BitVec 64} {takes : Bool}
    (hw : w = MachEv.atomTrue ∨ w = MachEv.atomFalse) :
    (takes = false ∧ w = MachEv.atomTrue) ∨
    (takes = true ∧ w = MachEv.atomFalse) ∨
    (takes ≠ decide (w ≠ BitVec.ofNat 64 75)) := by
  cases takes <;> rcases hw with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inr (by rw [← atomTrue_eq_ofNat75]; simp [atomFalse_ne_atomTrue]))
  · exact .inr (.inr (by rw [← atomTrue_eq_ofNat75]; simp))
  · exact .inr (.inl ⟨rfl, rfl⟩)

/-- `B_BS_START` is distinct from `B_PRIM`, `B_CALL_APPLY`, and `B_BS_MATCH`. -/
theorem bsStart_ne_other_bars :
    certcheck_mach.path_check.B_BS_START ≠ certcheck_mach.path_check.B_PRIM ∧
    certcheck_mach.path_check.B_BS_START ≠ certcheck_mach.path_check.B_CALL_APPLY ∧
    certcheck_mach.path_check.B_BS_START ≠ certcheck_mach.path_check.B_BS_MATCH := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold certcheck_mach.path_check.B_BS_START;
     try unfold certcheck_mach.path_check.B_PRIM;
     try unfold certcheck_mach.path_check.B_CALL_APPLY;
     try unfold certcheck_mach.path_check.B_BS_MATCH;
     decide)

/-- On `B_BS_START`, `is_prim_branch_only` is always `false`. -/
theorem bsStart_is_prim_bo_false (handler : U32) :
    certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_BS_START handler = ok false := by
  unfold certcheck_mach.path_check.is_prim_branch_only
  simp [bsStart_ne_other_bars.1]

/-- On `B_BS_START`, `is_bs_start_branch_only` is `true` iff `handler ≠ NONE`. -/
theorem bsStart_is_bs_start_bo (handler : U32) (hne : handler ≠ ssa_sym.sym.NONE) :
    certcheck_mach.path_check.is_bs_start_branch_only certcheck_mach.path_check.B_BS_START handler = ok true := by
  unfold certcheck_mach.path_check.is_bs_start_branch_only
  simp [bne_iff_ne, hne]

/-- An accepted `bs_start_bo_row` call (`Next` or `Left`) always has `res.val.length = 1`. -/
theorem bsStart_bo_row_res0 {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {takes : Bool} {work w' : U64}
    {out : certcheck_mach.path_check.RowOut}
    (h : certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler takes work = ok (out, ar', ps', w'))
    (hv : out = .Left handler (alloc.vec.Vec.new U32) ∨ out = .Next) :
    ∃ flag, res.val[0]? = some flag := by
  unfold certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rcases hv with h' | h' <;> simp [h'] at e
  · have hl1 : res.val.length = 1 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hlen
      simpa [Slice.len] using congrArg UScalar.val hlen
    rcases hrv : res.val with _ | ⟨flag, _ | _⟩
    · simp [hrv] at hl1
    · exact ⟨flag, rfl⟩
    · simp [hrv] at hl1

/-- From the tightened `RowSem.holds .bsStartMatch`, `retReg = atomTrue` means the represented
source operand is a bitstring or match context, and `retReg = atomFalse` means it is neither. -/
theorem bsStart_fullRepr_agree {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {rt : BeamcProofs.Spec.Runtime World}
    {s s' : MachEv.State World} {tr : BeamcProofs.Spec.Trace} {w₁ : World}
    {v : BeamcProofs.Spec.FullVal}
    (h : MachEv.RowSem.holds arch abi prog rt .bsStartMatch s tr w₁ s')
    (hv : FullRepr (heapView arch prog s) (arch.arg s.m 2) v) :
    (s'.m.regs arch.retReg = MachEv.atomTrue →
      (∃ slice, v = .bitstring slice) ∨ (∃ addr, v = .matchCtx addr)) ∧
    (s'.m.regs arch.retReg = MachEv.atomFalse →
      (∀ slice, v ≠ .bitstring slice) ∧ (∀ addr, v ≠ .matchCtx addr)) := by
  have hiff := (bsStart_holds_iff h).2.2.2 v hv
  refine ⟨fun ht => hiff.mp ht, fun hf => ?_⟩
  have hne : s'.m.regs arch.retReg ≠ MachEv.atomTrue := by rw [hf]; exact atomFalse_ne_atomTrue
  refine ⟨fun slice hs => hne (hiff.mpr (.inl ⟨slice, hs⟩)),
          fun addr ha => hne (hiff.mpr (.inr ⟨addr, ha⟩))⟩

/-- `bs_call` (`collects = false`) produces `args = [nBin, nMs]` with `sp_args = 1`
leaving `[nBin]` as the single source operand. -/
theorem bsStart_args_drop_sp {args : alloc.vec.Vec U32} {nBin nMs : U32}
    (hargs : args.val = [nBin, nMs]) :
    args.val.length = 2 ∧ args.val[0]? = some nBin ∧ args.val[1]? = some nMs ∧
    args.val[2]? = none ∧ args.val.take (args.val.length - 1) = [nBin] := by
  simp [hargs]

/-- At a `.Prim ds .BsStartMatch pa (some fail)` row, `FullSsa.step` runs `exec` on
`.prim ⟨.bsStartMatch, [operand entry src], [slot entry d], ex⟩`. -/
theorem bsStart_src_step_of_row {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {σ : BeamcProofs.Spec.FullMachine.State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {d src : BeamcCore.Opt.ssa.ValId} {fail : BeamcCore.Opt.ssa.BlockId}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .BsStartMatch pa (some fail)))
    (hd : ds.val = [d]) (hpa : pa.val = [src])
    (hnoExc : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base fail = none) :
    ∃ ex, BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation X.f X.base (some fail) = some ex ∧
      BeamcProofs.Spec.FullSsa.step X.runtime X.code σ =
        BeamcProofs.Spec.FullSsa.exec X.runtime X.code σ
          (.prim ⟨.bsStartMatch,
           [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src],
           [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d],
           ex⟩) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
    hnoExc, Bind.bind, Option.bind, hd, hpa] at lowered
  cases hc : BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation X.f X.base (some fail) with
  | none => rw [hc] at lowered; cases lowered
  | some ex =>
    rw [hc] at lowered
    have heq := Option.some.inj lowered
    subst heq
    refine ⟨ex, rfl, ?_⟩
    exact BeamcProofs.SsaSym.Ext.step_at (by rw [md, pc]; exact hcode k _ hrw)

/-- `EventStep.BarTgt` for a non-collecting `B_BS_START` barrier (`bsStart_bar_nc` packaged into
the non-collecting `.inr` disjunct of `BarTgt`). -/
theorem bsStart_barTgt {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {eC eC' : Nat → BitVec 64} {pin : BeamcProofs.CertCheck.CutWalk.EntryPin} {c : Nat}
    {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    {ma : BeamcProofs.SsaSym.W.Openings} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {σs : BeamcProofs.Spec.FullMachine.State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : BeamcProofs.CertCheck.CutWalk.Accepted X pi ci ar0 w0)
    (ct : BeamcProofs.CertCheck.CutWalk.PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length)
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : BeamcProofs.CertCheck.CutWalk.TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {step : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (X.segs.val[ci.val]'hsg)
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]'hpc).g_arms) y
      (ar, st, cur, .Barrier step mach_verify.segprod.B_BS_START imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (X.segs.val[ci.val]'hsg) st psT cur
      (.Barrier step mach_verify.segprod.B_BS_START imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : BeamcProofs.CertCheck.Walk.Facts ar2)
    (uq2 : BeamcProofs.CertCheck.Walk.ValUniq ar2)
    (sia2 : BeamcProofs.CertCheck.Walk.InArena (ar2, st2))
    {stp : opt_verify.seg.SymStep} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : (X.segs.val[ci.val]'hsg).steps.val[step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BS_START imm' args' ro)
    {arC : BeamcCore.Opt.ssa_sym.sym.Arena}
    (chk : opt_verify.seg.check_segment arC (X.segs.val[ci.val]'hsg) = ok true)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    (gcs : st2.epoch ∈ ps'.gc_epochs.val)
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → U64 → Nat → BeamcProofs.SsaSym.W.Reads}
    {H : Nat → HeapView}
    (seenA : BeamcProofs.CertCheck.CutWalk.seen X W ci σt y = σt)
    (seenB : BeamcProofs.CertCheck.CutWalk.seen X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) = σt')
    (hRR : RR ar0 w0 (i + 1) = BeamcProofs.SsaSym.W.Reads.ofState σt'.m)
    (hH : H (i + 1) = heapView X.arch X.prog σt')
    {rets : List U32} (onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, σt'.m.regs q.val = MachEv.atomTrue ∨ σt'.m.regs q.val = MachEv.atomFalse)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term)
    (noF0 : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (ba0 : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (pf0 : BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1))
    (al0 : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (hview_le : (heapView X.arch X.prog σt).Le (heapView X.arch X.prog σt'))
    (htrim_le : ∀ m m', ma y.2.1.epoch.val = some m → ma st2.epoch.val = some m' →
      (BeamcProofs.CertCheck.MovedWords.trim (heapView X.arch X.prog σt) m).Le
        (BeamcProofs.CertCheck.MovedWords.trim (heapView X.arch X.prog σt') m'))
    (hM : ∀ Zn, BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      ∃ Zn', BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
        ∀ (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
          (npin : Nat → Option (BitVec 64)), BeamcProofs.CertCheck.BarNcWalk.NcMach X σt σt'
          (BeamcProofs.SsaSym.W.Reads.ofState σt.m) (BeamcProofs.SsaSym.W.Reads.ofState σt'.m)
          (BeamcProofs.CertCheck.CutWalk.CutEnvV X eC pin ma Zn npin y psT) stp
          (alloc.vec.Vec.deref args') ar st Zn Zn')
    (heC_eq : eC' = eC) :
    BeamcProofs.CertCheck.CutWalk.BarTgt
      (BeamcProofs.CertCheck.CutWalk.ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0
        (BeamcProofs.CertCheck.RetWord.pwOf X RR H ci pi ar0 w0) y psT)
      X eC eC' pin W ci cm ma σt σt' (X.segs.val[ci.val]'hsg) y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  subst heC_eq
  intro Zn vn npin vo coh zin
  rw [seenA] at coh
  obtain ⟨Zn', zin', hnc⟩ := hM Zn zin
  obtain ⟨⟨fz, mv, coh', hnp, hmv⟩, fk⟩ :=
    bsStart_bar_nc hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk chk off sees memOpen gcs rfl hRR hH
      onlyR retW resTy noF0 ba0 pf0 al0 vo coh (hnc vn npin)
  refine ⟨Zn', fz, mv, .inr ?_, zin'⟩
  rw [seenB]
  exact ⟨coh', hnp, hmv, fk, fun m m' hm hm' => ⟨hview_le, htrim_le m m' hm hm'⟩⟩

/-- When `bs_start_bo_row` takes the `Next` arm (`takes = false`), `ps'` keeps `env` and
`readable` unchanged and the source writes `dst` with a match context without disturbing any
previously-bound SSA value (`∀ v, v.val = d.val → ...`). -/
theorem envDenote_bsStart_next {ar ar' : BeamcProofs.SsaSym.Arena} {E : BeamcProofs.SsaSym.Env}
    {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ps ps' : certcheck_mach.path_check.P} {regs : BeamcProofs.Spec.FullMachine.RegFile}
    {b k : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {d : BeamcCore.Opt.ssa.ValId} {fail : BeamcCore.Opt.ssa.BlockId}
    {v : BeamcProofs.Spec.FullVal}
    (env : BeamcProofs.SsaSym.Ext.EnvDenote ar E f entry ps regs (b, k))
    (pre : ar <+: ar')
    (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.Prim ds .BsStartMatch pa (some fail)))
    (hd : ds.val = [d])
    (keep : BeamcProofs.SsaSym.Ext.envOf ps' = BeamcProofs.SsaSym.Ext.envOf ps)
    (read : ps'.readable = ps.readable)
    (hslot : ∀ (w : BeamcCore.Opt.ssa.ValId),
      BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry w =
      BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d → w = d)
    (hd_none : (BeamcProofs.SsaSym.Ext.envOf ps)[d.val]? = some BeamcProofs.SsaSym.NONE →
      ps.readable.val[d.val]? ≠ some true)
    (hd_not_live : ∀ i, (BeamcProofs.SsaSym.Ext.envOf ps)[d.val]? = some i → i = BeamcProofs.SsaSym.NONE)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f) :
    BeamcProofs.SsaSym.Ext.EnvDenote ar' E f entry ps'
      (regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d) v) (b, k + 1) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := BeamcProofs.SsaSym.Ext.envDenote_prefix env pre
  have hwr : ∀ (w : BeamcCore.Opt.ssa.ValId), w ≠ d →
      (regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d) v)
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry w) =
      regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry w) := by
    intro w hne
    have hsne : BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry w ≠
        BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d := fun heq => hne (hslot w heq)
    simp only [BeamcProofs.Spec.FullMachine.RegFile.write, if_neg hsne.symm]
  refine ⟨fun w j hw nj => ?_, fun w hw r => ?_, ?_,
    fun w j hw nj => e4 w j (keep ▸ hw) nj,
    fun w j hw nj => ?_⟩
  · have hwd : w ≠ d := by
      intro heq; subst heq; exact nj (hd_not_live j (keep ▸ hw))
    rw [hwr w hwd]
    exact e1 w j (keep ▸ hw) nj
  · have hwd : w ≠ d := by
      intro heq; subst heq; exact hd_none (keep ▸ hw) (read ▸ r)
    rw [hwr w hwd]
    exact e2 w (keep ▸ hw) (read ▸ r)
  · intro blk' ins' w n mb mi hr dom
    by_cases hwd : w = d
    · subst hwd
      obtain ⟨bi, hbi, ebi⟩ := List.getElem_of_mem mb
      obtain ⟨ki, hki, eki⟩ := List.getElem_of_mem mi
      have d1 : BeamcProofs.Opt.Extracted.SinkLayout.Defines f w b (some k) :=
        ⟨blk, .Prim ds .BsStartMatch pa (some fail), hb, hk, by
          simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd]⟩
      have d2 : BeamcProofs.Opt.Extracted.SinkLayout.Defines f w bi (some ki) :=
        ⟨blk', ins', by rw [List.getElem?_eq_getElem hbi, ebi],
          by rw [List.getElem?_eq_getElem hki, eki],
          BeamcProofs.SsaSym.Ext.recipe_dst_mem hr⟩
      obtain ⟨rfl, hkk⟩ := BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq d1 d2
      cases hkk
      have e1' : blk' = blk := by
        rw [← ebi]; rw [List.getElem?_eq_getElem hbi] at hb; exact Option.some.inj hb
      subst e1'
      have e2' : ins' = .Prim ds .BsStartMatch pa (some fail) := by
        rw [← eki]; rw [List.getElem?_eq_getElem hki] at hk; exact Option.some.inj hk
      subst e2'
      simp [BeamcProofs.SsaSym.Ext.baseRecipe, hd] at hr
    · rcases BeamcProofs.SsaSym.Ext.defDominates_back hb hk dom with mem | back
      · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, hd] at mem
        exact absurd mem hwd
      · rw [hwr w hwd]
        exact e3 blk' ins' w n mb mi hr back
  · have hwd : w ≠ d := by
      intro heq; subst heq; exact nj (hd_not_live j (keep ▸ hw))
    rw [hwr w hwd]
    exact e5 w j (keep ▸ hw) nj

/-- `bs_start_bo_row` returning `.Next` (`takes = false`) only advances `next_dec`
(leaving `env`, `readable`, `bars`, `next_bar`, `next_pair`, `lit_at`, `decided` unchanged)
and never overflows `ar'`. -/
theorem bsStart_bo_row_next_facts {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {w w' : U64}
    (h : certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler false w =
      ok (.Next, ar', ps', w')) :
    ar'.overflow = false ∧
    BeamcProofs.SsaSym.Ext.envOf ps' = BeamcProofs.SsaSym.Ext.envOf ps ∧
    ps'.readable = ps.readable ∧
    ps'.bars = ps.bars ∧
    ps'.next_bar = ps.next_bar ∧
    ps'.next_pair = ps.next_pair ∧
    ps'.lit_at = ps.lit_at ∧
    ps'.decided = ps.decided ∧
    (∃ n, ps' = { ps with next_dec := n }) := by
  have bad : ∀ {c : U8} {b : BeamcCore.Opt.ssa_sym.sym.Arena} {p : certcheck_mach.path_check.P} {d : U64},
      ok (certcheck_mach.path_check.RowOut.Bad c, b, p, d) ≠
        ok (certcheck_mach.path_check.RowOut.Next, ar', ps', w') := fun e => by
    have e := Result.ok_injective e; simp at e
  unfold certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h; exact absurd h bad
  rw [if_neg hlen] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ar2.overflow = true then _ else _) = _ at h
  by_cases hov2 : ar2.overflow = true
  · rw [ite_eq_left hov2] at h; exact absurd h bad
  rw [ite_eq_right hov2] at h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact absurd h bad
  | some x =>
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | false => exact absurd h bad
    | true =>
      obtain ⟨⟨just, ar3, w1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if ar3.overflow = true then _ else _) = _ at h
      by_cases hov3 : ar3.overflow = true
      · rw [ite_eq_left hov3] at h; exact absurd h bad
      rw [ite_eq_right hov3] at h
      cases just with
      | false => exact absurd h bad
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, rfl⟩ := e
        obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
        exact ⟨by simpa using hov3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, n, rfl⟩

/-- `bs_start_bo_row` returning `.Left handler []` (`takes = true`) only advances `next_dec`
and runs `clear_defs` on `defs` (leaving `bars`, `next_bar`, `next_pair`, `lit_at`, `decided`
unchanged) and never overflows `ar'`. -/
theorem bsStart_bo_row_taken_facts {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {w w' : U64}
    (h : certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler true w =
      ok (.Left handler (alloc.vec.Vec.new U32), ar', ps', w')) :
    ar'.overflow = false ∧
    ∃ ps1 n, ps1 = { ps with next_dec := n } ∧
      certcheck_mach.path_check.clear_defs ps1 defs = ok ps' ∧
      BeamcProofs.SsaSym.Ext.Cleared ps1 ps' := by
  have bad : ∀ {c : U8} {b : BeamcCore.Opt.ssa_sym.sym.Arena} {p : certcheck_mach.path_check.P} {d : U64},
      ok (certcheck_mach.path_check.RowOut.Bad c, b, p, d) ≠
        ok (certcheck_mach.path_check.RowOut.Left handler (alloc.vec.Vec.new U32), ar', ps', w') := fun e => by
    have e := Result.ok_injective e; simp at e
  unfold certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h; exact absurd h bad
  rw [if_neg hlen] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ar2.overflow = true then _ else _) = _ at h
  by_cases hov2 : ar2.overflow = true
  · rw [ite_eq_left hov2] at h; exact absurd h bad
  rw [ite_eq_right hov2] at h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact absurd h bad
  | some x =>
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | false => exact absurd h bad
    | true =>
      obtain ⟨⟨just, ar3, w1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if ar3.overflow = true then _ else _) = _ at h
      by_cases hov3 : ar3.overflow = true
      · rw [ite_eq_left hov3] at h; exact absurd h bad
      rw [ite_eq_right hov3] at h
      cases just with
      | false => exact absurd h bad
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨ps2, hcd, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, rfl⟩ := e
        obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
        exact ⟨by simpa using hov3, _, n, rfl, hcd, BeamcProofs.SsaSym.Ext.clear_defs_ok hcd⟩

/-- When `bsStartMatch` returns `atomTrue` on a represented value `v`, `FullSsa.execPrim` steps
silently to `(b, k + 1)` writing a match context into `slot entry d`. -/
theorem bsStart_src_hit_step {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {σ : BeamcProofs.Spec.FullMachine.State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {d src : BeamcCore.Opt.ssa.ValId} {fail : BeamcCore.Opt.ssa.BlockId}
    {v : BeamcProofs.Spec.FullVal}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .BsStartMatch pa (some fail)))
    (hd : ds.val = [d]) (hpa : pa.val = [src])
    (hnoExc : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base fail = none)
    (hread : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src).read σ.frame.regs = some v)
    (hsrc_ok : (∃ slice, v = .bitstring slice) ∨
      (∃ addr, v = .matchCtx addr ∧ σ.process.heap[addr]? ≠ none)) :
    ∃ σ' vctx,
      BeamcProofs.Spec.FullSsa.step X.runtime X.code σ = .next [] σ' ∧
      σ'.currentModule = X.m ∧
      σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + (k + 1) ∧
      σ'.frame.regs = σ.frame.regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d) vctx ∧
      BeamcProofs.SsaSym.Ext.ProcKeep σ σ' ∧
      σ'.frame.caught = σ.frame.caught := by
  obtain ⟨ex, -, hstep⟩ := bsStart_src_step_of_row rows hb md pc hk hd hpa hnoExc
  rcases hsrc_ok with ⟨slice, rfl⟩ | ⟨addr, rfl, hne⟩
  · have he := bsStart_exec_bitstring X.runtime σ
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d) ex slice hread
    refine ⟨{ σ with process := { σ.process with heap := σ.process.heap.push ⟨slice, 0⟩ } }.advance.withRegs
        (σ.frame.regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d)
          (.matchCtx σ.process.heap.size)),
      .matchCtx σ.process.heap.size, ?_, md, ?_, rfl, ?_, rfl⟩
    · simpa [BeamcProofs.Spec.FullSsa.exec] using hstep.trans he
    · simp [BeamcProofs.Spec.FullMachine.State.advance, BeamcProofs.Spec.FullMachine.State.withRegs,
        BeamcProofs.Spec.FullMachine.State.atPc, pc, Nat.add_assoc]
    · exact ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩
  · obtain ⟨ctx, hctx⟩ := Option.ne_none_iff_exists'.mp hne
    have he := bsStart_exec_matchCtx X.runtime σ
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d) ex addr ctx hread hctx
    refine ⟨σ.advance.withRegs
        (σ.frame.regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d) (.matchCtx addr)),
      .matchCtx addr, ?_, md, ?_, rfl, ?_, rfl⟩
    · simpa [BeamcProofs.Spec.FullSsa.exec] using hstep.trans he
    · simp [BeamcProofs.Spec.FullMachine.State.advance, BeamcProofs.Spec.FullMachine.State.withRegs,
        BeamcProofs.Spec.FullMachine.State.atPc, pc, Nat.add_assoc]
    · exact ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩

/-- When `bsStartMatch` returns `atomFalse` on a represented value `v`, `FullSsa.execPrim` jumps
to the failure target `ex` via `FullMachine.jump`. -/
theorem bsStart_src_miss_step {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {σ : BeamcProofs.Spec.FullMachine.State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {d src : BeamcCore.Opt.ssa.ValId} {fail : BeamcCore.Opt.ssa.BlockId}
    {v : BeamcProofs.Spec.FullVal}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .BsStartMatch pa (some fail)))
    (hd : ds.val = [d]) (hpa : pa.val = [src])
    (hnoExc : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base fail = none)
    (hread : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src).read σ.frame.regs = some v)
    (hnbs : ∀ slice, v ≠ .bitstring slice)
    (hnctx : ∀ addr, v = .matchCtx addr → σ.process.heap[addr]? = none) :
    ∃ target,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation X.f X.base (some fail) = some (some target) ∧
      BeamcProofs.Spec.FullSsa.step X.runtime X.code σ =
        BeamcProofs.Spec.FullMachine.jump X.runtime σ target := by
  obtain ⟨ex, hc, hstep⟩ := bsStart_src_step_of_row rows hb md pc hk hd hpa hnoExc
  cases ex with
  | none =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation, Bind.bind, Option.bind] at hc
    cases hfb : X.f.blocks.val[fail.val]? with
    | none => rw [hfb] at hc; cases hc
    | some fb =>
      rw [hfb] at hc
      split at hc <;> simp at hc
  | some target =>
    refine ⟨target, hc, ?_⟩
    have he := bsStart_exec_fail X.runtime σ
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d) target v hread hnbs hnctx
    simpa [BeamcProofs.Spec.FullSsa.exec] using hstep.trans he

/-- `SrcPart` preservation for `bs_start_bo_row` returning `.Next` (`takes = false`), given the
hit-branch step and the prefix-monotone invariants (`ValLinkV`, `VnIn`, `DeadIsMapGet`, `PendVal`,
`EpsOk`). -/
theorem bsStart_srcPart_next_of {X : BeamcProofs.CertCheck.CutWalk.CutCtx World} {c : Nat}
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {psT ps' : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat} {rv : U32 → BeamcProofs.Spec.FullVal → Prop}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : U64}
    {b k : Nat} {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS : certcheck_mach.path_check.P}
    {Es : BeamcProofs.SsaSym.Env} {σs' σp : BeamcProofs.Spec.FullMachine.State World}
    (hlag : BeamcProofs.CertCheck.CutWalk.Lag X pi (BeamcProofs.CertCheck.CutWalk.cutBlock X c)
      arS0 psS0 wS0 b k arS psS σs' σp)
    (hsync : BeamcProofs.CertCheck.CutWalk.SrcSync X pi (BeamcProofs.CertCheck.CutWalk.cutBlock X c)
      arS0 psS0 wS0 b k arS psS)
    (hnp : psS.next_pair.val = ps'.bars.val.length)
    (hmd : σp.currentModule = X.m)
    (hpc : σp.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (henv : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS
      σp.frame.regs (b, k))
    (hEnvT : BeamcProofs.SsaSym.EnvTyped X.f Es)
    (hlit : Es.literal = X.link.literal)
    (hnames : X.SrcNames Es)
    (hlink : BeamcProofs.CertCheck.CutWalk.ValLinkV arS arS vn Es ∧
      BeamcProofs.CertCheck.CutWalk.VnIn arS vn)
    (hdead : BeamcProofs.CertCheck.CutWalk.DeadIsMapGet arS psS ps' vn Es)
    (hpend : BeamcProofs.CertCheck.PendPin.PendVal pw arS ps' vn Es)
    (heps : BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es arS psS ep)
    (hreach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k))
    (hsafe : BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step X.runtime X.code) σp) :
    (∃ b' k' arS' psS', ∃ (Es' : BeamcProofs.SsaSym.Env) (σp' : BeamcProofs.Spec.FullMachine.State World),
      BeamcProofs.CertCheck.CutWalk.Lag X pi (BeamcProofs.CertCheck.CutWalk.cutBlock X c)
        arS0 psS0 wS0 b' k' arS' psS' σs' σp' ∧
      BeamcProofs.CertCheck.CutWalk.SrcSync X pi (BeamcProofs.CertCheck.CutWalk.cutBlock X c)
        arS0 psS0 wS0 b' k' arS' psS' ∧
      psS'.next_pair.val = ps'.bars.val.length ∧
      σp'.currentModule = X.m ∧
      σp'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b' + k' ∧
      BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS') Es' X.f X.entry psS'
        σp'.frame.regs (b', k') ∧
      BeamcProofs.SsaSym.EnvTyped X.f Es' ∧ Es'.literal = X.link.literal ∧ X.SrcNames Es' ∧
      (BeamcProofs.CertCheck.CutWalk.ValLinkV arS' arS' vn Es' ∧
        BeamcProofs.CertCheck.CutWalk.VnIn arS' vn) ∧
      BeamcProofs.CertCheck.CutWalk.DeadIsMapGet arS' psS' ps' vn Es' ∧
      BeamcProofs.CertCheck.PendPin.PendVal pw arS' ps' vn Es' ∧
      BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es' arS' psS' ep ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b', k') ∧
      BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step X.runtime X.code) σp') ∨
    BeamcProofs.CertCheck.CutWalk.SrcLeft X c σs' pi ci arS0 psS0 wS0 ps' vn pw ep rv :=
  .inl ⟨b, k, arS, psS, Es, σp, hlag, hsync, hnp, hmd, hpc, henv, hEnvT, hlit, hnames,
    hlink, hdead, hpend, heps, hreach, hsafe⟩

/-- Appending a `B_BS_START` barrier preserves `DeadIsMapGet` (since `B_BS_START ≠ B_PRIM`). -/
theorem bsStart_deadIsMapGet_prefix {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS psS' psT ps' : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {Es : BeamcProofs.SsaSym.Env}
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (hbars : psT.bars.val <+: ps'.bars.val)
    (hvin : BeamcProofs.CertCheck.CutWalk.VnIn ar vn)
    (hdead : BeamcProofs.CertCheck.CutWalk.DeadIsMapGet ar psS psT vn Es) :
    BeamcProofs.CertCheck.CutWalk.DeadIsMapGet ar' psS' ps' vn Es := by
  intro i t v hd hvn
  have hlt : i < ar.nodes.val.length := hvin i (t, v) hvn
  have hi_eq : ar'.nodes.val[i]? = ar.nodes.val[i]? := by
    rw [List.getElem?_eq_getElem hlt]
    exact BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hlt)
  have hd_old : BeamcProofs.RouteB.Cut.Word.DeadRaw ar Es i t v := by
    obtain ⟨ht, hv, hn⟩ := hd
    refine ⟨ht, hv, ?_⟩
    rcases hn with ⟨u', hu', h⟩ | ⟨k', hk', h⟩
    · exact .inl ⟨u', hi_eq ▸ hu', h⟩
    · exact .inr ⟨k', hi_eq ▸ hk', h⟩
  obtain ⟨hmg, hnov⟩ := hdead i t v hd_old hvn
  refine ⟨?_, fun u hu => hnov u (hi_eq ▸ hu)⟩
  obtain ⟨bar, hmem, hop, himm, r, hr, heq⟩ := hmg
  exact ⟨bar, hbars.subset hmem, hop, himm, r, hr, heq⟩

/-- Prefix-monotonicity of `ValLinkV` and `VnIn` when `ar.nodes.val <+: ar'.nodes.val`. -/
theorem bsStart_valLinkV_prefix {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {Es : BeamcProofs.SsaSym.Env}
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (hlink : BeamcProofs.CertCheck.CutWalk.ValLinkV ar ar vn Es)
    (hvin : BeamcProofs.CertCheck.CutWalk.VnIn ar vn) :
    BeamcProofs.CertCheck.CutWalk.ValLinkV ar' ar' vn Es ∧
    BeamcProofs.CertCheck.CutWalk.VnIn ar' vn := by
  refine ⟨fun i t v _ hvn => ?_, fun i x hvn => Nat.lt_of_lt_of_le (hvin i x hvn) pre.length_le⟩
  have hlt : i < ar.nodes.val.length := hvin i (t, v) hvn
  rcases hlink i t v hlt hvn with hd | hdead
  · left
    have hlen : i < (BeamcProofs.SsaSym.Ext.absArena ar).length := by
      simpa [BeamcProofs.SsaSym.Ext.absArena] using hlt
    have hpreA : BeamcProofs.SsaSym.Ext.absArena ar <+: BeamcProofs.SsaSym.Ext.absArena ar' := by
      simpa [BeamcProofs.SsaSym.Ext.absArena] using pre.map _
    rwa [BeamcProofs.SsaSym.denote_prefix Es hpreA i hlen]
  · right
    obtain ⟨ht, hv, h2⟩ := hdead
    refine ⟨ht, hv, ?_⟩
    rcases h2 with ⟨u, hu, he⟩ | ⟨k, hk, he⟩
    · exact .inl ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hu, he⟩
    · exact .inr ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk, he⟩

/-- Machine-side execution across a `CallRt .BsStartMatch` step: the table row runs without
collecting, returns `atomTrue` or `atomFalse` in `retReg` matching `FullRepr`, does not hit
`AtFail`, lands at `cl.pos + 1`, and preserves `StackR`, `EntryCsr`, and `Pend`. -/
theorem bsStart_machine_half
    {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : BeamcProofs.SsaSym.Sigs}
    {R : BeamcProofs.RouteB.Checker.CutWhole.WRun P BeamcProofs.Sim.F0.AbiWitness.abiReal}
    (S : BeamcProofs.RouteB.Checker.WholeStep.ProgStat P BeamcProofs.Sim.F0.AbiWitness.abiReal row sigs)
    (r : BeamcProofs.RouteB.Checker.WholeStep.RunStat R)
    {g : Nat} (hg : g < P.nfun)
    {dep : Nat → Nat → Bool}
    (here : ∀ m, BeamcProofs.Top.InLen R.T.len m →
      (R.T.st m).outcome = .running → BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (BeamcProofs.RouteB.Checker.CutWhole.semM P BeamcProofs.Sim.F0.AbiWitness.abiReal).Ev}
    (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    {eC : Nat → BitVec 64} {pin : BeamcProofs.CertCheck.CutWalk.EntryPin}
    {σs : BeamcProofs.Spec.FullMachine.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : BeamcProofs.RouteB.Checker.CPath} (hp : p ∈ P.paths g)
    (hx : BeamcProofs.RouteB.Checker.Extends p c π i)
    {ks : List (BeamcProofs.RouteB.Checker.CutWhole.Kont World)}
    (stack : BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row ks σs (R.T.st k.1))
    {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : BeamcProofs.RouteB.Checker.RtcallClause.RtAt P g pin (R.T.st k.1) ci y cl)
    (hnbs : ¬ NotBsStart cl) (he : k.2 = R.E k.1) :
    ∃ (n0 : U32) (tr : BeamcProofs.Spec.Trace) (j : Nat) (w₁ : World),
      cl.op = .CallRt .BsStartMatch n0 ∧
      P.prog.opAt g cl.pos.val = some (.CallRt .BsStartMatch n0) ∧
      P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .BsStartMatch) ∧
      P.tbl.calleeAt P.prog (R.T.st j).func (R.T.st j).m.pc = some (.rt .BsStartMatch) ∧
      tr = [] ∧
      k' = (k'.1, 0) ∧
      (R.T.st k'.1).func = g ∧
      (R.T.st k'.1).m.pc = cl.pos.val + 1 ∧
      (R.T.st k'.1).outcome = .running ∧
      ((R.T.st k'.1).m.regs P.arch.retReg = MachEv.atomTrue ∨
       (R.T.st k'.1).m.regs P.arch.retReg = MachEv.atomFalse) ∧
      MachEv.RowSat P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog P.runtime P.tbl.signals
        (P.tbl.row (.rt .BsStartMatch)) (R.T.st j) tr (R.T.st k'.1) ∧
      MachEv.RowSem.holds P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog P.runtime .bsStartMatch
        (BeamcProofs.RouteB.Checker.MidState.movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) ∧
      ev = tr := by
  have F := S.fn g hg
  obtain ⟨-, -, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨-, -, -, -⟩ := BeamcProofs.RouteB.Checker.StayRunsOf.macro_at r hop he
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  obtain ⟨n0, hcop⟩ := bsStart_of_not_notBsStart hnbs
  obtain ⟨-, next, sem, _⟩ := bsStart_row_abi S
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .BsStartMatch n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .BsStartMatch) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, -, hk', hinj, hsj, hcal', sat, hev⟩ :=
    BeamcProofs.RouteB.Checker.GcRun.row_run S r hg hop he br A.pos A.call hcal
      (by rintro (h | h | h) <;> cases h)
  have hereS : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep
      (BeamcProofs.RouteB.Checker.MidState.movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := BeamcProofs.RouteB.Checker.CallContract.rowSat_callBack sat next hereS.extra
  have hsat := sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat
  rw [sem] at hh
  obtain ⟨htr, -, hret01, -⟩ := bsStart_holds_iff hh
  exact ⟨n0, tr, j, w₁, hcop, hopP, hcal, by rw [hsj]; exact hcal', htr, by rw [hk'],
    cb.func.trans fk, cb.pc, cb.running, hret01, by rw [hsj]; exact hsat, hh, hev⟩

/-- `bsStart` lands at `cl.pos + 1` on the run (`Landed`, `ATrav`, `EntryCsr`, `Pend`). -/
theorem bsStart_landed_bundle
    {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : BeamcProofs.SsaSym.Sigs}
    {R : BeamcProofs.RouteB.Checker.CutWhole.WRun P BeamcProofs.Sim.F0.AbiWitness.abiReal}
    (S : BeamcProofs.RouteB.Checker.WholeStep.ProgStat P BeamcProofs.Sim.F0.AbiWitness.abiReal row sigs)
    (r : BeamcProofs.RouteB.Checker.WholeStep.RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : BeamcProofs.RouteB.Checker.RunGuard.CodeStatic P.prog P.tbl dep fl)
    {c k0 i : Nat} {k k' : Nat × Nat}
    {ev : List (BeamcProofs.RouteB.Checker.CutWhole.semM P BeamcProofs.Sim.F0.AbiWitness.abiReal).Ev}
    (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : BeamcProofs.CertCheck.CutChecked.EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : BeamcProofs.CertCheck.CutWalk.EntryPin}
    {σs : BeamcProofs.Spec.FullMachine.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : BeamcProofs.RouteB.Checker.CPath} (hp : p ∈ P.paths g)
    (hx : BeamcProofs.RouteB.Checker.Extends p c π i) (hl : i + 1 < p.shape.len)
    (arm : BeamcProofs.CertCheck.CutChecked.OnArm (P.X g) eC pin c π i p (R.T.st k.1))
    {ks : List (BeamcProofs.RouteB.Checker.CutWhole.Kont World)}
    (stack : BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row ks σs (R.T.st k.1))
    (ent : BeamcProofs.RouteB.Checker.CutWhole.EntryCsr P BeamcProofs.Sim.F0.AbiWitness.abiReal eC ks (R.T.st k.1))
    (pend : BeamcProofs.RouteB.Checker.CutWhole.Pend P R ks k.1)
    {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : BeamcProofs.RouteB.Checker.RtcallClause.RtAt P g pin (R.T.st k.1) ci y cl)
    {n0 : U32} (hcop : cl.op = .CallRt .BsStartMatch n0)
    (hri : cl.pB.ri = (P.W g).p0.ri)
    (he : k.2 = R.E k.1) {j : Nat} {tr : BeamcProofs.Spec.Trace}
    (hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .BsStartMatch))
    (hcal' : P.tbl.calleeAt P.prog (R.T.st j).func (R.T.st j).m.pc = some (.rt .BsStartMatch))
    (hopP : P.prog.opAt g cl.pos.val = some (.CallRt .BsStartMatch n0))
    (hk' : k' = (k'.1, 0))
    (fE : (R.T.st k'.1).func = g) (pE : (R.T.st k'.1).m.pc = cl.pos.val + 1)
    (sat : MachEv.RowSat P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog P.runtime P.tbl.signals
      (P.tbl.row (.rt .BsStartMatch)) (R.T.st j) tr (R.T.st k'.1))
    (hsj : R.T.st j = BeamcProofs.RouteB.Checker.MidState.movePc (R.T.st k.1) cl.pos.val)
    (hereS : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep (R.T.st j))
    (homes : ∀ q ∈ P.arch.csrs, BeamcProofs.RouteB.Checker.Callee.homeCsr P.arch P.prog (R.T.st k.1) q = eC q)
    (keep : ∀ q ∈ Arch.x86.csrs,
      BeamcProofs.RouteB.Checker.Callee.homeCsr Arch.x86 P.prog (R.T.st k'.1) q =
        BeamcProofs.RouteB.Checker.Callee.homeCsr Arch.x86 P.prog (R.T.st j) q)
    (next_of : ∀ land : BeamcProofs.RouteB.Checker.RtcallClause.Landed R g k k',
      (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      BeamcProofs.CertCheck.CutChecked.EmptyPos (P.X g) (P.W g) R.Cut c (BeamcProofs.RouteB.Checker.push π i (p.choice i)) (i + 1) k') :
    BeamcProofs.RouteB.Checker.RtcallClause.Landed R g k k' ∧
    R.ATrav k0 (i + 1) (k'.1, 0) ∧
    BeamcProofs.RouteB.Checker.CutWhole.EntryCsr P BeamcProofs.Sim.F0.AbiWitness.abiReal
      (BeamcProofs.RouteB.Checker.Callee.homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) ∧
    BeamcProofs.RouteB.Checker.CutWhole.Pend P R ks k'.1 ∧
    ((¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      BeamcProofs.CertCheck.CutChecked.EmptyPos (P.X g) (P.W g) R.Cut c (BeamcProofs.RouteB.Checker.push π i (p.choice i)) (i + 1) k') := by
  have F := S.fn g hg
  obtain ⟨-, -, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ⟨_, next, sem, _⟩ := bsStart_row_abi S
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have cb := BeamcProofs.RouteB.Checker.CallContract.rowSat_callBack sat next hereS.extra
  have nf := bsStart_not_atFail hcop hri fE pE
  have land : BeamcProofs.RouteB.Checker.RtcallClause.Landed R g k k' :=
    BeamcProofs.RouteB.Checker.RtcallClause.landed_next r.B r.frames r.pc S.thunk F.table S.shared
      (BeamcProofs.RouteB.Checker.BranchHopOf.cutLabels_of (S.facts g hg) F.entry)
      hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
      (fun j' _ h => by
        rintro ⟨cal, h1, -, h2, -⟩
        rw [h] at h1 h2
        rw [hsj] at hcal'
        cases Option.some.inj (hcal'.symm.trans h1)
        rw [sem] at h2
        rcases h2 with h2 | ⟨_, _, ho, hy⟩
        · cases h2
        · have ho : P.prog.opAt (R.T.st k.1).func cl.pos.val = _ := ho
          rw [fk, hopP] at ho
          cases ho
          rcases hy with e | e | e | e <;> cases e)
      (fun sp h => by rw [hcop] at h; cases h) nf
  have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
    rw [← hk']
    exact BeamcProofs.RouteB.Checker.StayRunsOf.atrav_next S r hg hop trav ep hI hp hx hl arm he
      ⟨land.stub, land.func, land.prop, land.window⟩ fk (by rw [cb.frames, hsj])
  have nx := next_of land
  have ent' := entry_bsStart S x86 cs hsj hereS hcal' next sat
    (fun q hq => by rw [hsj]; exact homes q hq) (fun _ => keep) stack ent
  have pend' : BeamcProofs.RouteB.Checker.CutWhole.Pend P R ks k'.1 := by
    obtain ⟨th, un, ex, htbl⟩ := S.tbl
    exact BeamcProofs.RouteB.Checker.Pending.pend_hop (BeamcProofs.RouteB.Checker.Pending.noRestart htbl)
      r.B hop nx.1.2.1.ge pend
  exact ⟨land, trav', ent', pend', nx⟩

/-- Final `StepArm.resume_arm` wrapper producing the exact `StepFacts.bsStart` conclusion. -/
theorem out_bsStart_finish
    {P : BeamcProofs.RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow}
    {R : BeamcProofs.RouteB.Checker.CutWhole.WRun P BeamcProofs.Sim.F0.AbiWitness.abiReal}
    {g c k0 i : Nat} {k k' : Nat × Nat} {π : Nat → Nat}
    {ev : List (BeamcProofs.RouteB.Checker.CutWhole.semM P BeamcProofs.Sim.F0.AbiWitness.abiReal).Ev}
    {pin : BeamcProofs.CertCheck.CutWalk.EntryPin}
    {p : BeamcProofs.RouteB.Checker.CPath}
    {ks : List (BeamcProofs.RouteB.Checker.CutWhole.Kont World)}
    {σs σs' : BeamcProofs.Spec.FullMachine.State World} {trS' : BeamcProofs.Spec.Trace}
    (hg : g < P.nfun) (hp : p ∈ P.paths g) (hx : BeamcProofs.RouteB.Checker.Extends p c π i)
    (hk : P.kind g p i = .rtcall) (trav : R.Trav g c k0 i k)
    (hop : R.T.hop R.B R.E k ev k')
    (nx : (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
      BeamcProofs.CertCheck.CutChecked.EmptyPos (P.X g) (P.W g) R.Cut c
        (BeamcProofs.RouteB.Checker.push π i (p.choice i)) (i + 1) k')
    (hI' : BeamcProofs.CertCheck.CutWalk.Inv (P.X g)
      (BeamcProofs.RouteB.Checker.Callee.homeCsr P.arch P.prog (R.T.st k'.1)) pin
      (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
      (BeamcProofs.RouteB.Checker.push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1))
    (stack' : BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row ks σs' (R.T.st k'.1))
    (ent' : BeamcProofs.RouteB.Checker.CutWhole.EntryCsr P BeamcProofs.Sim.F0.AbiWitness.abiReal
      (BeamcProofs.RouteB.Checker.Callee.homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1))
    (pend' : BeamcProofs.RouteB.Checker.CutWhole.Pend P R ks k'.1)
    (hleft : BeamcProofs.CertCheck.CutWalk.LeftNone (P.X g) c
      (BeamcProofs.RouteB.Checker.push π i (p.choice i)) (i + 1))
    (hplus : (BeamcProofs.RouteB.Checker.CutWhole.semW P BeamcProofs.Sim.F0.AbiWitness.abiReal R).SrcPlus σs trS' σs')
    (her : (BeamcProofs.RouteB.Checker.CutWhole.semW P BeamcProofs.Sim.F0.AbiWitness.abiReal R).erase trS' =
      (BeamcProofs.RouteB.Checker.CutWhole.semW P BeamcProofs.Sim.F0.AbiWitness.abiReal R).erase ev)
    (hsafe : BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step P.runtime P.code) σs) :
    ∃ σs'' evs,
      (BeamcProofs.RouteB.Checker.CutWhole.semW P BeamcProofs.Sim.F0.AbiWitness.abiReal R).erase evs =
        (BeamcProofs.RouteB.Checker.CutWhole.semW P BeamcProofs.Sim.F0.AbiWitness.abiReal R).erase ev ∧
      (BeamcProofs.RouteB.Checker.CutWhole.semW P BeamcProofs.Sim.F0.AbiWitness.abiReal R).SrcPlus σs evs σs'' ∧
      (BeamcProofs.RouteB.Checker.CutWhole.wholeChecked P BeamcProofs.Sim.F0.AbiWitness.abiReal R
        (BeamcProofs.RouteB.Checker.StackRun.StackR P BeamcProofs.Sim.F0.AbiWitness.abiReal R row)).Contract
        (BeamcProofs.RouteB.Checker.CutWhole.wc (.resume g c (BeamcProofs.RouteB.Checker.CutWhole.chOf p (i + 1)))) σs'' k' :=
  ⟨σs', trS', her, hplus,
    BeamcProofs.RouteB.Checker.StepArm.resume_arm hg hp hx hk trav hop nx hI' ⟨stack', ent', pend'⟩ hleft
      (BeamcProofs.RouteB.Checker.CutWhole.safeFrom_of_srcPlus hsafe hplus)⟩

/-- At a `bs_start_bo_row` `.Next` step (`takes = false`), when `retReg = atomTrue` the source
steps silently to `(b, k + 1)` and preserves `EnvDenote`, `ValLinkV`, `VnIn`, `DeadIsMapGet`,
and `PendVal` (using `bsStart_src_hit_step`, `envDenote_bsStart_next`, `bsStart_bo_row_next_facts`,
`bsStart_valLinkV_prefix`, `bsStart_deadIsMapGet_prefix`, and `PendVal.of_push`). -/
theorem bsStart_next_bundle {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {σ : BeamcProofs.Spec.FullMachine.State World}
    {arS arS' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS psS' psT ps' : certcheck_mach.path_check.P}
    {Es : BeamcProofs.SsaSym.Env}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pw : BeamcProofs.CertCheck.PendPin.Rets}
    {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {d src : BeamcCore.Opt.ssa.ValId} {fail : BeamcCore.Opt.ssa.BlockId}
    {v : BeamcProofs.Spec.FullVal}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {w w' : U64}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .BsStartMatch pa (some fail)))
    (hd : ds.val = [d]) (hpa : pa.val = [src])
    (hnoExc : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base fail = none)
    (hread : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry src).read σ.frame.regs = some v)
    (hsrc_ok : (∃ slice, v = .bitstring slice) ∨
      (∃ addr, v = .matchCtx addr ∧ σ.process.heap[addr]? ≠ none))
    (hbo : certcheck_mach.path_check.bs_start_bo_row arS psS px defs res handler false w =
      ok (.Next, arS', psS', w'))
    (pre : arS.nodes.val <+: arS'.nodes.val)
    (hbars : psT.bars.val <+: ps'.bars.val)
    (hbr_eq : ps'.bar_res = psT.bar_res)
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS
      σ.frame.regs (b, k))
    (hslot : ∀ (u : BeamcCore.Opt.ssa.ValId),
      BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry u =
      BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d → u = d)
    (hd_none : (BeamcProofs.SsaSym.Ext.envOf psS)[d.val]? = some BeamcProofs.SsaSym.NONE →
      psS.readable.val[d.val]? ≠ some true)
    (hd_not_live : ∀ i, (BeamcProofs.SsaSym.Ext.envOf psS)[d.val]? = some i → i = BeamcProofs.SsaSym.NONE)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs X.f)
    (hlink : BeamcProofs.CertCheck.CutWalk.ValLinkV arS arS vn Es)
    (hvin : BeamcProofs.CertCheck.CutWalk.VnIn arS vn)
    (hdead : BeamcProofs.CertCheck.CutWalk.DeadIsMapGet arS psS psT vn Es)
    (hpend : BeamcProofs.CertCheck.PendPin.PendVal pw arS psT vn Es) :
    ∃ σ' vctx,
      BeamcProofs.Spec.FullSsa.step X.runtime X.code σ = .next [] σ' ∧
      σ'.currentModule = X.m ∧
      σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + (k + 1) ∧
      σ'.frame.regs = σ.frame.regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry d) vctx ∧
      BeamcProofs.SsaSym.Ext.ProcKeep σ σ' ∧
      σ'.frame.caught = σ.frame.caught ∧
      BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS') Es X.f X.entry psS'
        σ'.frame.regs (b, k + 1) ∧
      (BeamcProofs.CertCheck.CutWalk.ValLinkV arS' arS' vn Es ∧
        BeamcProofs.CertCheck.CutWalk.VnIn arS' vn) ∧
      BeamcProofs.CertCheck.CutWalk.DeadIsMapGet arS' psS' ps' vn Es ∧
      BeamcProofs.CertCheck.PendPin.PendVal pw arS' ps' vn Es := by
  obtain ⟨_, henv_eq, hread_eq, -, -, -, -, -, -, -⟩ := bsStart_bo_row_next_facts hbo
  obtain ⟨σ', vctx, hstep, hmd', hpc', hregs', hpk, hcaught⟩ :=
    bsStart_src_hit_step rows hb md pc hk hd hpa hnoExc hread hsrc_ok
  have hpreA : BeamcProofs.SsaSym.Ext.absArena arS <+: BeamcProofs.SsaSym.Ext.absArena arS' := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using pre.map _
  have henv' := envDenote_bsStart_next (v := vctx) env hpreA hb hk hd henv_eq hread_eq hslot hd_none hd_not_live uniq
  rw [← hregs'] at henv'
  exact ⟨σ', vctx, hstep, hmd', hpc', hregs', hpk, hcaught, henv',
    bsStart_valLinkV_prefix pre hlink hvin,
    bsStart_deadIsMapGet_prefix pre hbars hvin hdead,
    BeamcProofs.CertCheck.PendPin.PendVal.of_push hpend pre hbr_eq (fun b hb => hbars.subset hb)⟩

/-- `bs_start_bo_row` returning `.Next` (`takes = false`) preserves `EpsOk` along `ar <+: ar'`
(since `lit_at` and `decided` are unchanged, and `next_dec` only advances). -/
theorem bsStart_epsOk_next {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {w w' : U64} {e : Nat}
    (hbo : certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler false w =
      ok (.Next, ar', ps', w'))
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (heps : BeamcProofs.RouteB.Cut.Word.EpsOk S f V ar ps e)
    (hno_new : BeamcProofs.SsaSym.Ext.NewDec (BeamcProofs.SsaSym.Ext.absArena ar') V ps ps')
    (hext : ∀ step0 lit0 pol0 ep,
      certcheck_mach.path_check.lit_ep_of ps step0 = ok (some (lit0, pol0, ep)) → ep.val < e →
      BeamcProofs.RouteB.Cut.Word.EpochOk S f V ar' ps' ep) :
    BeamcProofs.RouteB.Cut.Word.EpsOk S f V ar' ps' e := by
  obtain ⟨_, -, -, -, -, -, hlit_eq, -, -, -⟩ := bsStart_bo_row_next_facts hbo
  have hpreA : BeamcProofs.SsaSym.Ext.absArena ar <+: BeamcProofs.SsaSym.Ext.absArena ar' := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using pre.map _
  refine ⟨(heps.1.«prefix» hpreA).dec hno_new, fun step0 lit0 pol0 ep hle hlt => ?_⟩
  have hle' : certcheck_mach.path_check.lit_ep_of ps step0 = ok (some (lit0, pol0, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, hlit_eq]
  exact hext step0 lit0 pol0 ep hle' hlt

/-- `bs_start_bo_row` returning `.Left handler []` (`takes = true`) preserves `EnvDenote`
on the cleared environment (`envDenote_cleared` + `bsStart_bo_row_taken_facts`). -/
theorem bsStart_envDenote_taken {ar ar' : BeamcProofs.SsaSym.Arena} {E : BeamcProofs.SsaSym.Env}
    {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {arS arS' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × U32)} {res : Slice U32}
    {handler : U32} {w w' : U64}
    {regs : BeamcProofs.Spec.FullMachine.RegFile} {pos : Nat × Nat}
    (hbo : certcheck_mach.path_check.bs_start_bo_row arS ps px defs res handler true w =
      ok (.Left handler (alloc.vec.Vec.new U32), arS', ps', w'))
    (env : BeamcProofs.SsaSym.Ext.EnvDenote ar E f entry ps regs pos)
    (pre : ar <+: ar') :
    BeamcProofs.SsaSym.Ext.EnvDenote ar' E f entry ps' regs pos := by
  obtain ⟨_, ps1, n, rfl, -, hcl⟩ := bsStart_bo_row_taken_facts hbo
  have env1 : BeamcProofs.SsaSym.Ext.EnvDenote ar' E f entry { ps with next_dec := n } regs pos :=
    BeamcProofs.SsaSym.Ext.envDenote_prefix env pre
  exact BeamcProofs.SsaSym.Ext.envDenote_cleared env1 hcl

/-- `FullRepr` has no `.matchCtx` constructor, so any represented value is never a match context. -/
theorem fullRepr_ne_matchCtx {view : HeapView} {w : BitVec 64} {v : BeamcProofs.Spec.FullVal}
    (hv : FullRepr view w v) (addr : Nat) : v ≠ .matchCtx addr := by
  intro heq; subst heq
  cases hv with
  | legacy hl _ =>
    obtain ⟨old, -, ho⟩ := hl
    cases old <;> cases ho
  | entity _ _ he => cases he

/-- Combining `bsStart_fullRepr_agree` with `fullRepr_ne_matchCtx`: on a `FullRepr`-represented
source operand, `retReg = atomTrue` implies `∃ slice, v = .bitstring slice`, and
`retReg = atomFalse` discharges both `bsStart_src_miss_step` premises directly. -/
theorem bsStart_fullRepr_bitstring_iff {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {rt : BeamcProofs.Spec.Runtime World}
    {s s' : MachEv.State World} {tr : BeamcProofs.Spec.Trace} {w₁ : World}
    {v : BeamcProofs.Spec.FullVal}
    (h : MachEv.RowSem.holds arch abi prog rt .bsStartMatch s tr w₁ s')
    (hv : FullRepr (heapView arch prog s) (arch.arg s.m 2) v) :
    (s'.m.regs arch.retReg = MachEv.atomTrue → ∃ slice, v = .bitstring slice) ∧
    (s'.m.regs arch.retReg = MachEv.atomFalse →
      (∀ slice, v ≠ .bitstring slice) ∧ (∀ addr, v = .matchCtx addr → False)) := by
  obtain ⟨ht, hf⟩ := bsStart_fullRepr_agree h hv
  refine ⟨fun h1 => ?_, fun h2 => ⟨(hf h2).1, fun addr ha => fullRepr_ne_matchCtx hv addr ha⟩⟩
  rcases ht h1 with hbs | ⟨addr, ha⟩
  · exact hbs
  · exact absurd ha (fullRepr_ne_matchCtx hv addr)

/-- At a `CallRt .BsStartMatch` step, `bs_call` yields a `B_BS_START` barrier with `imm = []`,
`roots = []`, `args = [nBin, nMs]`, and `args.take (args.length - 1) = [nBin]`. -/
theorem bsStart_call_shape
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos start : Usize} {sp sp' : I64} {on_path on_path' : alloc.vec.Vec U32}
    {first first' prev prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {n0 b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsStartMatch n0) pos sp start on_path first prev sub =
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws),
        p', ar', sp', on_path', first', prev', sub')) :
    b = mach_verify.segprod.B_BS_START ∧
    imm.val = [] ∧
    roots.val = [] ∧
    ∃ (r1 r2 : U8) (nMs nBin : U32) (ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena),
      args.val = [nBin, nMs] ∧
      args.val.take (args.val.length - 1) = [nBin] := by
  obtain ⟨rfl, hbs⟩ := bsStart_step h
  obtain ⟨_, himm, hroots, r1, r2, nMs, nBin, ar1, ar2, _, _, _, _, hargs, -⟩ := bs_call_nc_spec hbs
  exact ⟨rfl, himm, hroots, r1, r2, nMs, nBin, ar1, ar2, hargs, (bsStart_args_drop_sp hargs).2.2.2.2⟩

end BeamcProofs.RouteB.Checker.RtOutBs
