import BeamcProofs.RouteB.Checker.PrimStep
import BeamcProofs.RouteB.Checker.RaiseFrom
import BeamcProofs.RouteB.Checker.RtOutMakeFun

/-!
# What a primitive's call did, on the run (`StepFacts.out` at `Prim`; EXC-RAW)

At a `.rtcall` step whose call is `CallRt Prim` the producer took one of the two exception primitives
(`PrimStep.prim_step`), and the source, some signal fetches behind, is at the same one's row (`prim_pair`).

`prim_site`: at a `ReRaise` the machine's row and the source's raise the same exception, of the class of the raw stack
trace both read, with the reason both read and no trace. That is `RtcallClause.PrimSite`. What is left of the
source's step is the unwinding of that exception from its own state (`reRaise_source`).

Named premise: `PrimOk`, what the image says of each accepted call: the word it passes names the primitive the producer
read off the descriptor, and what follows a failure is a propagation code.

The consumer is `StepsOwed.steps_owed`.
-/

namespace BeamcProofs.RouteB.Checker.RtOutPrim

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (WordIs bar_pair bar_pair_gen)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.BarTgtRun (barrier_at)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at)
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode Loads)
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.PrimStep
open BeamcProofs.RouteB.Checker.RtOutRun (cast64_inj)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.E2 (LineRun Straight)
open BeamcProofs.Sim.MachEv (heapView xWord)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep RowsAt RawId step_at safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The premise -/

/-- **What the image says of one accepted primitive call** `cl` of function `g`, of the code `code`: on every straight
run of the function's own code into the call the descriptor argument names that primitive, and the count argument is the
count
the producer read; and after the call the check
against `0` leads into a propagation code that loads the non-value. -/
structure PrimCall (P : WProg World) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (code : U32)
    (key : alloc.vec.Vec U64) :
    Prop where
  desc : ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
    ∀ (ms : Nat → MState), LineRun (P.W g).mf.ops.val ms j cl.pos.val →
      (ms cl.pos.val).env = P.prog.consts g →
      P.prog.primOf (P.arch.arg (ms cl.pos.val) 1).toNat = some code.val
  count : ∀ (r2 : U8) (k : U64), (P.W g).p0.ri.args.val[2]? = some r2 →
    mach_verify.segprod.count_before (P.W g).mf cl.pos r2 = ok (some k) →
    ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
      ∀ (ms : Nat → MState), LineRun (P.W g).mf.ops.val ms j cl.pos.val → P.arch.arg (ms cl.pos.val) 2 = k.bv
  prop : (∃ (l : U32) (imm : I32), BeamcProofs.RouteB.Checker.RetSiteOf.CheckAt (P.W g).p0 (P.W g).mf cl.pos l ∧
      (P.W g).mf.ops.val[cl.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret imm) ∧ imm.bv.signExtend 64 = 0) →
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), P.prog.funcs[g]? = some ops ∧ pcs.length ∈ P.ulens ∧
    PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧ Loads ops pcs 0 ∧
    ∃ r imm, ops[cl.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  updatePayload : ∀ sz idxs ip,
    BeamcCore.CertCheck.encode.prim_key (.UpdateRecord sz idxs ip) = ok (code, key) →
    ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
      ∀ (ms : Nat → MState), LineRun (P.W g).mf.ops.val ms j cl.pos.val →
        (ms cl.pos.val).env = P.prog.consts g →
        P.prog.primUpdateRecordOf (P.arch.arg (ms cl.pos.val) 1).toNat = some (sz.val, idxs.val.map (·.val))
  floatArithPayload : ∀ fop codeNat,
    BeamcCore.CertCheck.encode.prim_key (.FloatArith fop) = ok (code, key) →
    BeamcCore.CertCheck.ssa.float_op_code fop = ok codeNat →
    ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
      ∀ (ms : Nat → MState), LineRun (P.W g).mf.ops.val ms j cl.pos.val →
        (ms cl.pos.val).env = P.prog.consts g →
        P.prog.primFloatArithOf (P.arch.arg (ms cl.pos.val) 1).toNat = some codeNat.val

/-- **The image's primitives are the producer's** (named premise, of the program): `PrimCall` at every `Prim` call the
producer accepted, of the code whose key its barrier has; `prop` additionally asks for the check against `0` the
producer required (present for every `XRegs` row, absent for `Query` rows such as `IsFunctionArity`). -/
def PrimOk (P : WProg World) : Prop :=
  ∀ g, g < P.nfun → ∀ ci m (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci m = some cl →
    ∀ n0, cl.op = .CallRt .Prim n0 → ∀ (code : U32) (key : alloc.vec.Vec U64) (r1 : U8),
      (P.W g).p0.ri.args.val[1]? = some r1 →
      mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (code, key)) →
      PrimCall P g cl code key

/-! ## The source's row -/

section Source
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World}
  {ds args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}

theorem step_floatFromTerm (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .FloatFromTerm args none)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.floatFromTerm, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .prim ⟨.floatFromTerm, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
    have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry
        (.Prim ds .FloatFromTerm args none) X.link
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k) =
        some (.prim ⟨.floatFromTerm, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
    exact Option.some.inj (lowered.symm.trans h)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

theorem step_floatUnbox (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .FloatUnbox args none)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.floatUnbox, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .prim ⟨.floatUnbox, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
    have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry
        (.Prim ds .FloatUnbox args none) X.link
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k) =
        some (.prim ⟨.floatUnbox, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
    exact Option.some.inj (lowered.symm.trans h)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

theorem step_floatArith (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    {fop : BeamcCore.Opt.ssa.FloatOp} (hns : fop ≠ .Sqrt)
    (hk : sb.instrs.val[k]? = some (.Prim ds (.FloatArith fop) args none)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨match fop with
       | .Add => .floatArith .add
       | .Sub => .floatArith .sub
       | .Mul => .floatArith .mul
       | .Div => .floatArith .div
       | .Neg => .floatNegate
       | .Sqrt => .floatNegate,
       args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  cases fop with
  | Sqrt => exact absurd rfl hns
  | Add =>
    have e : rw' = .prim ⟨.floatArith .add, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      exact Option.some.inj lowered.symm
    rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]; rfl
  | Sub =>
    have e : rw' = .prim ⟨.floatArith .sub, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      exact Option.some.inj lowered.symm
    rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]; rfl
  | Mul =>
    have e : rw' = .prim ⟨.floatArith .mul, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      exact Option.some.inj lowered.symm
    rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]; rfl
  | Div =>
    have e : rw' = .prim ⟨.floatArith .div, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      exact Option.some.inj lowered.symm
    rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]; rfl
  | Neg =>
    have e : rw' = .prim ⟨.floatNegate, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      exact Option.some.inj lowered.symm
    rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]; rfl

theorem step_updateRecord (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    {sz : U32} {idxs : alloc.vec.Vec U32} {ip : Bool}
    (hk : sb.instrs.val[k]? = some (.Prim ds (.UpdateRecord sz idxs ip) args none)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.updateRecord sz.val (idxs.val.map (·.val)), args.val.map (operand X.entry),
        ds.val.map (slot X.entry), none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .prim ⟨.updateRecord sz.val (idxs.val.map (·.val)), args.val.map (operand X.entry),
      ds.val.map (slot X.entry), none⟩ := by
    have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry
        (.Prim ds (.UpdateRecord sz idxs ip) args none) X.link
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k) =
        some (.prim ⟨.updateRecord sz.val (idxs.val.map (·.val)), args.val.map (operand X.entry),
          ds.val.map (slot X.entry), none⟩) := by
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure]
    exact Option.some.inj (lowered.symm.trans h)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- The source's code at a `ReRaise` row. -/
theorem step_reRaise (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
    (md : σ.currentModule = X.m) (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .ReRaise args none)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have e : rw' = .prim ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩ := by
    have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry (.Prim ds .ReRaise args none)
        X.link (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeAt X.f X.base X.entry sb k) =
        some (.prim ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩) := rfl
    exact Option.some.inj (lowered.symm.trans h)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- **`ReRaise` with no handler anywhere** ends the run with the exception of the raw stack trace's class. -/
theorem reRaise_ends {cls : ExcClass} {reason : FullVal}
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩)
    (reads : (args.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) =
      some [.rawStacktrace cls .nil, reason]) (hn : NoHandlers σ) :
    BeamcProofs.Top.stepEnds (low X.runtime X.code) σ ([] ++ [.evExit ⟨cls, reason, .nil⟩])
      (.exited ⟨cls, reason, .nil⟩) := by
  have h : FullSsa.step X.runtime X.code σ = .done [.evExit ⟨cls, reason, .nil⟩] (.exited ⟨cls, reason, .nil⟩) := by
    have ev : Prim.reRaise.eval X.runtime σ.currentModule σ.process [.rawStacktrace cls .nil, reason] =
        .failed ⟨cls, reason, .nil⟩ σ.process [] := rfl
    rw [hs]
    simp only [FullSsa.execPrim, reads, ev, State.raise, unwind_noHandler σ.stack σ.frame hn.1 hn.2]
    first | done | rfl
  show BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ = _
  exact BeamcProofs.Top.resumeStep_done h

/-- **`ReRaise`** unwinds from its own state, with no trace (STEP-RAISED). -/
theorem reRaise_from {cls : ExcClass} {reason : FullVal}
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩)
    (reads : (args.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) =
      some [.rawStacktrace cls .nil, reason]) (clear : σ.frame.handlers = []) :
    RaiseFrom.RaisesFrom X.runtime X.code σ [] ⟨cls, reason, .nil⟩ σ := by
  have ev : Prim.reRaise.eval X.runtime σ.currentModule σ.process [.rawStacktrace cls .nil, reason] =
      .failed ⟨cls, reason, .nil⟩ σ.process [] := rfl
  refine RaiseFrom.low_of_unwind (pr := σ.process) ?_ clear
  rw [hs]
  simp only [FullSsa.execPrim, reads, ev, State.raise]

/-- **At a `ReRaise` row the frame holds no exception**: the row is neither a check nor a landing. -/
theorem free_reRaise (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Prim ds .ReRaise args none))
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  obtain ⟨row, r, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at rows hb hk
  have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
  have h : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry (.Prim ds .ReRaise args none)
      X.link r = some (.prim ⟨.reRaise, args.val.map (operand X.entry), ds.val.map (slot X.entry), none⟩) := rfl
  obtain rfl := Option.some.inj (h2.symm.trans h)
  refine pos.none_at_row at_ ?_ ?_ ?_
  · intro h
    cases h
  · intro _ _ h
    cases h
  · intro _ h
    cases h

end Source

/-! ## The walk at the call -/

/-- `classAtom` names the class. -/
theorem classAtom_inj {a b : ExcClass} (h : Beam.classAtom a = Beam.classAtom b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Beam.classAtom] at h)

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **The source at a primitive's row**, `σ1`, and what the machine's first x registers hold of the values it reads. -/
structure SrcPrim (P : WProg World) (mabi : MachEv.Abi) (g : Nat) (σ1 : State World) (σt : MachEv.State World)
    (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) : Prop where
  rows : RowsAt (P.X g).names (P.X g).code (P.X g).m (P.X g).f (P.X g).base (P.X g).entry (P.X g).link b
  hb : (P.X g).f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.Prim ds pop us none)
  md : σ1.currentModule = (P.X g).m
  pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k
  raw : BeamcProofs.SsaSym.Ext.RawFlow (P.X g).f
  words : ∀ vs, BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term →
    (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
    ∀ (j : Nat) u v, us.val[j]? = some u → vs[j]? = some v →
      WordIs (P.X g) u (heapView (P.X g).arch (P.X g).prog σt) (xWord mabi σt j) v
  dty : ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .Term
  uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs (P.X g).f

/-- **The source at a float primitive's row** (24/25/27), `σ1`, whose destination is `.F64`. -/
structure SrcFloatPrim (P : WProg World) (mabi : MachEv.Abi) (g : Nat) (σ1 : State World) (σt : MachEv.State World)
    (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) : Prop where
  rows : RowsAt (P.X g).names (P.X g).code (P.X g).m (P.X g).f (P.X g).base (P.X g).entry (P.X g).link b
  hb : (P.X g).f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.Prim ds pop us none)
  md : σ1.currentModule = (P.X g).m
  pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k
  raw : BeamcProofs.SsaSym.Ext.RawFlow (P.X g).f
  wordsTerm : ∀ vs, BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term →
    (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
    ∀ (j : Nat) u v, us.val[j]? = some u → vs[j]? = some v →
      WordIs (P.X g) u (heapView (P.X g).arch (P.X g).prog σt) (xWord mabi σt j) v
  wordsF64 : ∀ vs, BeamcProofs.SsaSym.AllTy (P.X g).f us.val .F64 →
    (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
    ∀ (j : Nat) u v, us.val[j]? = some u → vs[j]? = some v →
      ∃ bits : UInt64, v = .f64 bits ∧ xWord mabi σt j = BitVec.ofNat 64 bits.toNat
  dty : ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .F64
  uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs (P.X g).f

/-- **Both sides at a float primitive's call** (24/25/27, `.F64` destination lane). -/
theorem prim_float_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hA : Accepted (P.X g) pi ci ar0 w0) (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT)
    (seenA : seen (P.X g) (P.W g) ci σt y = σt) (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl)
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {a : SymStep} {code nr n : U32} {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[y.2.2.1.step.val]? = some a)
    (B : PrimStep (P.W g) cl a code nr n immB xs ro)
    (hF : code = 24#u32 ∨ code = 25#u32 ∨ code = 27#u32) :
    ∃ (σ1 : State World) (tr1 : Trace) (b k : Nat)
      (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧ ProcKeep σs σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcFloatPrim P mabi g σ1 σt b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 24#u32 ∧ pop = .FloatFromTerm ∧
          BeamcCore.CertCheck.encode.prim_key .FloatFromTerm = ok (code, immB) ∧ ds.val.length = 1) ∨
        (code = 25#u32 ∧ pop = .FloatUnbox ∧
          BeamcCore.CertCheck.encode.prim_key .FloatUnbox = ok (code, immB) ∧ ds.val.length = 1) ∨
        (code = 27#u32 ∧ (∃ fop, fop ≠ .Sqrt ∧ pop = .FloatArith fop ∧
          BeamcCore.CertCheck.encode.prim_key (.FloatArith fop) = ok (code, immB)) ∧ ds.val.length = 1)) ∧
      ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .F64) ∧
        ResNamed ar psT ps' step := by
  have F := S.fn g hg
  obtain ⟨eA, -⟩ := S.shared g hg
  obtain ⟨ar1, hxw, gr⟩ := B.words
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha B.kind
  have hlen : args.val.length = n.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits hA ht).trans (iter_grow hi (good_of_event hte)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id hb
    exact h
  obtain ⟨r1, -, hdesc⟩ := B.desc
  obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
  obtain ⟨σ1, tr1, run, -, pk, md, stop, safe, arms⟩ :=
    bar_pair_gen R0 CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)
      (by rw [hopE]; unfold mach_verify.segprod.B_MUL; decide)
      (by rw [hopE]; unfold mach_verify.segprod.B_CALL_DIRECT; decide)
      (by
        rintro ⟨-, h0, h2⟩
        have hhead := prim_key_head hpk'
        rw [← hii, List.getElem?_eq_getElem h0] at hhead
        have e0 := Option.some.inj hhead
        rw [e0] at h2
        rcases hF with rfl | rfl | rfl <;> exact absurd h2 (by decide))
      hb seenA fa nnv
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn fa.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) fa.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, resTy, nmd, fin, finW, -, -, finWF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  rotate_left
  · rcases e with e | e
    · exact absurd (e.symm.trans hopE) key_ne_prim.2.1
    · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨ds, pop, us, fl, code', rfl, hkus, hpk, hfl, hcase⟩ := key_prim r.hkey (hbop.symm.trans hopE)
  have ec : code' = code := by
    have h1 := prim_key_head hpk
    have h2 := prim_key_head hpk'
    rw [← hbimm, hii, h2] at h1
    exact cast64_inj (Option.some.inj h1).symm
  subst ec
  have cc := BeamcProofs.SsaSym.Ext.prim_key_admitted hpk
  have h24_25_27 : pop = .FloatFromTerm ∨ pop = .FloatUnbox ∨ (∃ fop, fop ≠ .Sqrt ∧ pop = .FloatArith fop) := by
    rcases hF with h | h | h
    · exact .inl (cc.2.2.2.2.2.2.2.2.2.1 h)
    · exact .inr (.inl (cc.2.2.2.2.2.2.2.2.2.2.1 h))
    · exact .inr (.inr (cc.2.2.2.2.2.2.2.2.2.2.2.2 h))
  have hfl0 : fl = none := by
    rcases hfl with h | ⟨e, -⟩
    · exact h
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
  subst hfl0
  have hflt : (pop = .FloatFromTerm ∧ ds.val.length = 1) ∨
      (pop = .FloatUnbox ∧ ds.val.length = 1) ∨
      ((∃ fop, fop ≠ .Sqrt ∧ pop = .FloatArith fop) ∧ ds.val.length = 1) := by
    rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, _, e⟩, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | h | h | ⟨e, -⟩ | h | ⟨e, -⟩
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · exact .inl h
    · exact .inr (.inl h)
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
    · exact .inr (.inr h)
    · rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h'.symm.trans e
  have dty : ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .F64 := by
    intro d hd
    have ty : BeamcProofs.SsaSym.PrimTyped (P.X g).f pop ds.val us.val :=
      (F.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
    rcases hflt with ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨fop, -, e⟩, -⟩
    · rw [e] at ty; obtain ⟨-, d0, heq, hty⟩ := ty; rw [heq] at hd; rw [List.mem_singleton.mp hd]; exact hty
    · rw [e] at ty; obtain ⟨-, d0, heq, hty⟩ := ty; rw [heq] at hd; rw [List.mem_singleton.mp hd]; exact hty
    · rw [e] at ty; obtain ⟨-, d0, heq, hty⟩ := ty; rw [heq] at hd; rw [List.mem_singleton.mp hd]; exact hty
  refine ⟨σ1, tr1, b, k, sb, ds, pop, us, run, pk, stop, safe,
    ⟨r.code, r.hb, r.hk, md, r.pc, r.raw,
      fun vs ty reads => by
        have h := finW vs (fun _ h => by rw [hkus] at h; exact h) (by rw [hkus]; exact ty) (by rw [hkus]; exact reads)
        rw [hkus] at h
        exact h,
      fun vs ty reads => by
        have nraw : ∀ u ∈ key.2.2.val, ¬ RawId (P.X g).f u := by
          intro u hu
          rw [hkus] at hu
          exact r.raw.row sb (List.mem_of_getElem? r.hb) _ (List.mem_of_getElem? r.hk)
            (by intro _ _ _ h; cases h; rcases h24_25_27 with h' | h' | ⟨_, _, h'⟩ <;> cases h') u
            (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using hu)
        have h := finWF vs (fun _ h => by rw [hkus] at h; exact h) nraw (by rw [hkus]; exact ty) (by rw [hkus]; exact reads)
        rw [hkus] at h
        exact h,
      dty, r.uniq⟩,
    by rw [← hkus, ← klen]; exact hlen, ?_,
    fun tr ct no =>
      have notMapMG : ∀ ds' pa' tf',
          BeamcCore.Opt.ssa.SsaInstr.Prim ds pop us none ≠ .Prim ds' .MapGetElements pa' (some tf') := by
        rintro _ _ _ h; cases h
      ⟨resTy notMapMG (T := .F64) dty (F.fwd ci hs) tr ct no, nmd notMapMG (F.fwd ci hs) tr ct no⟩⟩
  rcases hF with h | h | h
  · refine .inl ⟨h, cc.2.2.2.2.2.2.2.2.2.1 h, ?_, ?_⟩
    · have e := cc.2.2.2.2.2.2.2.2.2.1 h
      rw [← e]
      have ek : key.2.1 = immB := alloc.vec.Vec.ext _ _ (hbimm.symm.trans hii)
      rwa [← ek]
    · rcases hflt with ⟨-, l⟩ | ⟨e, -⟩ | ⟨⟨_, _, e⟩, -⟩
      · exact l
      · cases (cc.2.2.2.2.2.2.2.2.2.1 h).symm.trans e
      · cases (cc.2.2.2.2.2.2.2.2.2.1 h).symm.trans e
  · refine .inr (.inl ⟨h, cc.2.2.2.2.2.2.2.2.2.2.1 h, ?_, ?_⟩)
    · have e := cc.2.2.2.2.2.2.2.2.2.2.1 h
      rw [← e]
      have ek : key.2.1 = immB := alloc.vec.Vec.ext _ _ (hbimm.symm.trans hii)
      rwa [← ek]
    · rcases hflt with ⟨e, -⟩ | ⟨-, l⟩ | ⟨⟨_, _, e⟩, -⟩
      · cases (cc.2.2.2.2.2.2.2.2.2.2.1 h).symm.trans e
      · exact l
      · cases (cc.2.2.2.2.2.2.2.2.2.2.1 h).symm.trans e
  · refine .inr (.inr ⟨h, ?_, ?_⟩)
    · obtain ⟨fop, hns, e⟩ := cc.2.2.2.2.2.2.2.2.2.2.2.2 h
      refine ⟨fop, hns, e, ?_⟩
      rw [← e]
      have ek : key.2.1 = immB := alloc.vec.Vec.ext _ _ (hbimm.symm.trans hii)
      rwa [← ek]
    · rcases hflt with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, l⟩
      · obtain ⟨_, _, hu⟩ := cc.2.2.2.2.2.2.2.2.2.2.2.2 h; cases hu.symm.trans e
      · obtain ⟨_, _, hu⟩ := cc.2.2.2.2.2.2.2.2.2.2.2.2 h; cases hu.symm.trans e
      · exact l

/-- **Both sides at an exception primitive's call** (10/18/22, SAME-REQUEST), where the walk's invariant holds. -/
theorem prim_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hA : Accepted (P.X g) pi ci ar0 w0) (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT)
    (seenA : seen (P.X g) (P.W g) ci σt y = σt) (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl)
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {a : SymStep} {code nr n : U32} {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[y.2.2.1.step.val]? = some a)
    (B : PrimStep (P.W g) cl a code nr n immB xs ro)
    (hnotF : code ≠ 24#u32 ∧ code ≠ 25#u32 ∧ code ≠ 27#u32) :
    ∃ (σ1 : State World) (tr1 : Trace) (b k : Nat)
      (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧ ProcKeep σs σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcPrim P mabi g σ1 σt b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 10#u32 ∧ (∃ sz idxs ip, pop = .UpdateRecord sz idxs ip ∧
          BeamcCore.CertCheck.encode.prim_key (.UpdateRecord sz idxs ip) = ok (code, immB)) ∧ ds.val.length = 1) ∨
        (code = 18#u32 ∧ pop = .GetException ∧ ds.val.length = 3) ∨
        (code = 22#u32 ∧ pop = .ReRaise ∧ ds.val.length = 0)) ∧
      -- the barrier's results are the paired values, terms
      ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
        ResNamed ar psT ps' step := by
  have F := S.fn g hg
  obtain ⟨eA, -⟩ := S.shared g hg

  obtain ⟨ar1, hxw, gr⟩ := B.words
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha B.kind
  have hlen : args.val.length = n.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits hA ht).trans (iter_grow hi (good_of_event hte)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id hb
    exact h
  -- one key, so one code (and not MapGetElements = 11)
  obtain ⟨r1, -, hdesc⟩ := B.desc
  obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
  have notMap : op = certcheck_mach.path_check.B_PRIM → imm.val[0]? ≠ some 11#u64 := by
    intro _ h11
    have h1 := prim_key_head hpk'
    rw [← hii, h11] at h1
    have ec11 : code = 11#u32 := cast64_inj (Option.some.inj h1).symm
    rcases B.row with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at ec11 <;> cases ec11
  obtain ⟨σ1, tr1, run, -, pk, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)
      (by
        rw [hopE]
        unfold mach_verify.segprod.B_MUL
        decide)
      (by
        rw [hopE]
        unfold mach_verify.segprod.B_CALL_DIRECT
        decide)
      (by
        rintro ⟨-, h0, h2⟩
        obtain ⟨r1, -, hdesc⟩ := B.desc
        obtain ⟨_, _, pd, -, -, -, hpk, -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
        have hhead := prim_key_head hpk
        rw [← hii, List.getElem?_eq_getElem h0] at hhead
        have e0 := Option.some.inj hhead
        rw [e0] at h2
        rcases B.row with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd h2 (by decide))
      (fun e => absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide))
      hb seenA fa nnv
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn fa.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) fa.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, resTy, nmd, fin, finW, -, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  rotate_left
  · exact absurd (e.symm.trans hopE) key_ne_prim.2.1
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨ds, pop, us, fl, code', rfl, hkus, hpk, hfl, hcase⟩ := key_prim r.hkey (hbop.symm.trans hopE)
  -- one key, so one code
  obtain ⟨r1, -, hdesc⟩ := B.desc
  obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
  have ec : code' = code := by
    have h1 := prim_key_head hpk
    have h2 := prim_key_head hpk'
    rw [← hbimm, hii, h2] at h1
    exact cast64_inj (Option.some.inj h1).symm
  subst ec
  have cc := BeamcProofs.SsaSym.Ext.prim_key_exc hpk
  have h10_18_22 : (∃ sz idxs ip, pop = .UpdateRecord sz idxs ip) ∨ pop = .GetException ∨ pop = .ReRaise := by
    rcases B.row with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl (cc.1 h)
    · exact .inr (.inl (cc.2.1 h))
    · exact .inr (.inr (cc.2.2 h))
    · exact absurd h hnotF.1
    · exact absurd h hnotF.2.1
    · exact absurd h hnotF.2.2
  have hfl0 : fl = none := by
    rcases hfl with h | ⟨e, -⟩
    · exact h
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
  subst hfl0
  have hexc : ((∃ sz idxs ip, pop = .UpdateRecord sz idxs ip) ∧ ds.val.length = 1) ∨
      (pop = .GetException ∧ ds.val.length = 3) ∨ (pop = .ReRaise ∧ ds.val.length = 0) := by
    rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ | h | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | h | h | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, e⟩, -⟩ | ⟨e, -⟩
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · exact .inl h
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
    · rcases h10_18_22 with ⟨_, _, _, h'⟩ | h' | h' <;> cases h'.symm.trans e
  have dty : ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .Term := by
    intro d hd
    rcases hexc with ⟨⟨sz, idxs, ip, e⟩, -⟩ | ⟨e, -⟩ | ⟨-, l⟩
    · have ty : BeamcProofs.SsaSym.PrimTyped (P.X g).f pop ds.val us.val :=
        (F.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
      rw [e] at ty
      have h : ds.val.length = 1 ∧ BeamcProofs.SsaSym.AllTy (P.X g).f ds.val .Term := ty.2
      exact h.2 d hd
    · have ty : BeamcProofs.SsaSym.PrimTyped (P.X g).f pop ds.val us.val :=
        (F.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
      rw [e] at ty
      have h : ds.val.length = 3 ∧ BeamcProofs.SsaSym.AllTy (P.X g).f ds.val .Term := ty.2
      exact h.2 d hd
    · rw [List.length_eq_zero_iff.mp l] at hd
      cases hd
  refine ⟨σ1, tr1, b, k, sb, ds, pop, us, run, pk, stop, safe,
    ⟨r.code, r.hb, r.hk, md, r.pc, r.raw, fun vs ty reads => ?_, dty, r.uniq⟩,
    by rw [← hkus, ← klen]; exact hlen, ?_,
    fun tr ct no =>
      have notMapMG : ∀ ds' pa' tf',
          BeamcCore.Opt.ssa.SsaInstr.Prim ds pop us none ≠ .Prim ds' .MapGetElements pa' (some tf') := by
        rintro _ _ _ h
        cases h
      ⟨resTy notMapMG (T := .Term) dty (F.fwd ci hs) tr ct no, nmd notMapMG (F.fwd ci hs) tr ct no⟩⟩
  · have h := finW vs (fun _ h => by rw [hkus] at h; exact h) (by rw [hkus]; exact ty) (by rw [hkus]; exact reads)
    rw [hkus] at h
    exact h
  · -- the code is the primitive's
    have cc := BeamcProofs.SsaSym.Ext.prim_key_exc hpk
    rcases B.row with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · refine .inl ⟨h, ?_, ?_⟩
      · obtain ⟨sz, idxs, ip, e⟩ := cc.1 h
        refine ⟨sz, idxs, ip, e, ?_⟩
        rw [← e]
        have ek : key.2.1 = immB := alloc.vec.Vec.ext _ _ (hbimm.symm.trans hii)
        rwa [← ek]
      · rcases hexc with ⟨-, l⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact l
        · obtain ⟨_, _, _, hu⟩ := cc.1 h; cases hu.symm.trans e
        · obtain ⟨_, _, _, hu⟩ := cc.1 h; cases hu.symm.trans e
    · refine .inr (.inl ⟨h, cc.2.1 h, ?_⟩)
      rcases hexc with ⟨⟨_, _, _, e⟩, -⟩ | ⟨-, l⟩ | ⟨e, -⟩
      · cases (cc.2.1 h).symm.trans e
      · exact l
      · cases (cc.2.1 h).symm.trans e
    · refine .inr (.inr ⟨h, cc.2.2 h, ?_⟩)
      rcases hexc with ⟨⟨_, _, _, e⟩, -⟩ | ⟨e, -⟩ | ⟨-, l⟩
      · cases (cc.2.2 h).symm.trans e
      · cases (cc.2.2 h).symm.trans e
      · exact l
    · exact absurd h hnotF.1
    · exact absurd h hnotF.2.1
    · exact absurd h hnotF.2.2

/-- **The source at a map primitive's row**, `σ1` (allowing a failure edge `fl` for `MapGetElements`). -/
structure SrcMapPrim (P : WProg World) (mabi : MachEv.Abi) (g : Nat) (σ1 : State World) (σt : MachEv.State World)
    (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (fl : Option BeamcCore.Opt.ssa.BlockId) : Prop where
  rows : RowsAt (P.X g).names (P.X g).code (P.X g).m (P.X g).f (P.X g).base (P.X g).entry (P.X g).link b
  hb : (P.X g).f.blocks.val[b]? = some sb
  hk : sb.instrs.val[k]? = some (.Prim ds pop us fl)
  md : σ1.currentModule = (P.X g).m
  pc : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k
  raw : BeamcProofs.SsaSym.Ext.RawFlow (P.X g).f
  words : ∀ vs, BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term →
    (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
    ∀ (j : Nat) u v, us.val[j]? = some u → vs[j]? = some v →
      WordIs (P.X g) u (heapView (P.X g).arch (P.X g).prog σt) (xWord mabi σt j) v
  uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs (P.X g).f
  nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge (P.X g).f (P.X g).base (.Prim ds pop us fl)

/-- **Both sides at a map primitive's call** (8/11/12/13, SAME-REQUEST). -/
theorem map_prim_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hA : Accepted (P.X g) pi ci ar0 w0) (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT)
    (seenA : seen (P.X g) (P.W g) ci σt y = σt) (fa : Facts ar)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (hc : (P.W g).C ci y.2.2.1.step.val = some cl)
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {a : SymStep} {code n : U32} {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (ha : ((P.X g).segs.val[ci.val]'hs).steps.val[y.2.2.1.step.val]? = some a)
    (B : MapPrimStep (P.W g) cl a code n immB xs ro) :
    ∃ (σ1 : State World) (tr1 : Trace) (b k : Nat)
      (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (fl : Option BeamcCore.Opt.ssa.BlockId),
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧ ProcKeep σs σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcMapPrim P mabi g σ1 σt b k sb ds pop us fl ∧ us.val.length = n.val ∧
      ((code = 8#u32 ∧ pop = .HasMapFields ∧ ds.val.length = 1) ∨
        (code = 11#u32 ∧ pop = .MapGetElements ∧ 2 ≤ us.val.length ∧ ds.val.length = us.val.length - 1) ∨
        (code = 12#u32 ∧ pop = .MapPutAssoc ∧ ds.val.length = 1) ∨
        (code = 13#u32 ∧ pop = .MapPutExact ∧ ds.val.length = 1)) ∧
      (fl = none ∨ (pop = .MapGetElements ∧ ∃ h, fl = some h)) ∧
      (BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term ∧
        ((pop = .MapPutAssoc ∨ pop = .MapPutExact) → us.val.length % 2 = 1) ∧
        (pop = .HasMapFields → ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .Bool)) ∧
      ((code = 8#u32 ∨ code = 12#u32 ∨ code = 13#u32 ∨ (code = 11#u32 ∧ fl = none)) →
        ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) →
            (P.X g).f.val_types.val[u.val]? = some (if code = 8#u32 then .Bool else .Term)) ∧
        ResNamed ar psT ps' step) ∧
      (pop = .MapGetElements → ∀ tr, PathTrace (P.X g) pi ci tr → ar2.overflow = false →
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
        bar.results.val.length = (if fl.isSome then ds.val.length + 1 else ds.val.length) ∧
        (fl.isSome = true →
          ((∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2.val = bar.results.val) ∧
            ∃ (ss : Std.U32) (b0 k0 : Std.Usize),
              (∀ px, (P.X g).cert.paths.val[pi.val]? = some px →
                px.pairs.val[psT.bars.val.length]? = some (step, ss)) ∧
              certcheck_mach.path_check.src_row_at (P.X g).f (P.X g).cert.cut.paths.val[pi.val] ss =
                ok (some (b0, k0, false))) ∨
          (∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2.val = []))) ∧
      (∀ px ss b0 k0,
        (P.X g).cert.paths.val[pi.val]? = some px →
        px.pairs.val[psT.bars.val.length]? = some (step, ss) →
        certcheck_mach.path_check.src_row_at (P.X g).f (P.X g).cert.cut.paths.val[pi.val] ss =
          ok (some (b0, k0, false)) →
        b0.val = b ∧ k0.val = k) := by
  have F := S.fn g hg
  obtain ⟨eA, -⟩ := S.shared g hg
  obtain ⟨ar1, hxw, gr⟩ := B.words
  have hxl := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).1
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha B.kind
  have hlen : args.val.length = n.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits hA ht).trans (iter_grow hi (good_of_event hte)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id hb
    exact h
  obtain ⟨r1, -, hdesc⟩ := B.desc
  obtain ⟨_, _, _, -, -, -, hpk', -⟩ := BeamcProofs.RouteB.E2.prim_desc_before_sound hdesc
  obtain ⟨σ1, tr1, run, -, pk, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith
          mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)
      (by
        rw [hopE]
        unfold mach_verify.segprod.B_MUL
        decide)
      (by
        rw [hopE]
        unfold mach_verify.segprod.B_CALL_DIRECT
        decide)
      (by
        rintro ⟨-, h0, h2⟩
        have hhead := prim_key_head hpk'
        rw [← hii, List.getElem?_eq_getElem h0] at hhead
        have e0 := Option.some.inj hhead
        rw [e0] at h2
        rcases B.row with h | h | h | h <;> (rw [h] at h2; exact absurd h2 (by decide)))
      (fun e => absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide))
      hb seenA fa nnv
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8)
      (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn fa.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) fa.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, resTy, nmd, fin, finW, resLen, pairRow⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  swap
  · exact absurd (e.symm.trans hopE) key_ne_prim.2.1
  swap
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  swap
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  swap
  · exact absurd (e.symm.trans hopE) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨ds, pop, us, fl, code', rfl, hkus, hpk, hfl, hcase⟩ := key_prim r.hkey (hbop.symm.trans hopE)
  have ec : code' = code := by
    have h1 := prim_key_head hpk
    have h2 := prim_key_head hpk'
    rw [← hbimm, hii, h2] at h1
    exact cast64_inj (Option.some.inj h1).symm
  subst ec
  have cc := BeamcProofs.SsaSym.Ext.prim_key_admitted hpk
  have hmap : (code' = 8#u32 ∧ pop = .HasMapFields ∧ ds.val.length = 1) ∨
      (code' = 11#u32 ∧ pop = .MapGetElements ∧ 2 ≤ us.val.length ∧ ds.val.length = us.val.length - 1) ∨
      (code' = 12#u32 ∧ pop = .MapPutAssoc ∧ ds.val.length = 1) ∨
      (code' = 13#u32 ∧ pop = .MapPutExact ∧ ds.val.length = 1) := by
    rcases B.row with rfl | rfl | rfl | rfl
    · have ep := cc.2.1 rfl
      rcases hcase with ⟨e, -⟩ | ⟨-, l⟩ | ⟨⟨_, _, _, e⟩, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, e⟩, -⟩ | ⟨e, -⟩
      · cases ep.symm.trans e
      · exact .inl ⟨rfl, ep, l⟩
      all_goals cases ep.symm.trans e
    · have ep := cc.2.2.2.1 rfl
      rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, _, e⟩, -⟩ | ⟨-, l1, l2⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, e⟩, -⟩ | ⟨e, -⟩
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · exact .inr (.inl ⟨rfl, ep, l1, l2⟩)
      all_goals cases ep.symm.trans e
    · have ep := cc.2.2.2.2.1 rfl
      rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, _, e⟩, -⟩ | ⟨e, -⟩ | ⟨-, l⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, e⟩, -⟩ | ⟨e, -⟩
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · exact .inr (.inr (.inl ⟨rfl, ep, l⟩))
      all_goals cases ep.symm.trans e
    · have ep := cc.2.2.2.2.2.1 rfl
      rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, _, e⟩, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, l⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨⟨_, _, e⟩, -⟩ | ⟨e, -⟩
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · cases ep.symm.trans e
      · exact .inr (.inr (.inr ⟨rfl, ep, l⟩))
      all_goals cases ep.symm.trans e
  refine ⟨σ1, tr1, b, k, sb, ds, pop, us, fl, run, pk, stop, safe,
    ⟨r.code, r.hb, r.hk, md, r.pc, r.raw, fun vs ty reads => ?_, r.uniq, r.mapNc ds pop us fl rfl⟩,
    by rw [← hkus, ← klen]; exact hlen, hmap, hfl,
    r.mapOk ds pop us fl rfl (by rcases hmap with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> simp [hp]), ?_⟩
  · have h := finW vs (fun _ h => by rw [hkus] at h; exact h) (by rw [hkus]; exact ty) (by rw [hkus]; exact reads)
    rw [hkus] at h
    exact h
  · refine ⟨fun hc81213 => ?_, fun hpop tr ct no bar hbT => ?_, pairRow⟩
    · have notMapMG : ∀ ds' pa' tf',
          BeamcCore.Opt.ssa.SsaInstr.Prim ds pop us fl ≠ .Prim ds' .MapGetElements pa' (some tf') := by
        rintro ds' pa' tf' h
        cases h
        rcases hc81213 with rfl | rfl | rfl | ⟨rfl, hflN⟩
        · have ep := cc.2.1 rfl; cases ep
        · have ep := cc.2.2.2.2.1 rfl; cases ep
        · have ep := cc.2.2.2.2.2.1 rfl; cases ep
        · cases hflN
      have hmapOk := r.mapOk ds pop us fl rfl (by rcases hmap with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> simp [hp])
      have dty : ∀ d ∈ ds.val,
          (P.X g).f.val_types.val[d.val]? = some (if code' = 8#u32 then .Bool else .Term) := by
        intro d hd
        have ty : BeamcProofs.SsaSym.PrimTyped (P.X g).f pop ds.val us.val :=
          (F.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
        rcases hc81213 with rfl | rfl | rfl | ⟨rfl, -⟩
        · rw [if_pos rfl]; exact hmapOk.2.2 (cc.2.1 rfl) d hd
        · have ep := cc.2.2.2.2.1 rfl
          rw [ep] at ty
          rw [if_neg (by decide : (12#u32) ≠ 8#u32)]; exact ty.2.2 d hd
        · have ep := cc.2.2.2.2.2.1 rfl
          rw [ep] at ty
          rw [if_neg (by decide : (13#u32) ≠ 8#u32)]; exact ty.2.2 d hd
        · have ep := cc.2.2.2.1 rfl
          rw [ep] at ty
          rw [if_neg (by decide : (11#u32) ≠ 8#u32)]; exact ty.2.2 d hd
      exact fun tr ct no => ⟨resTy notMapMG (T := if code' = 8#u32 then .Bool else .Term) dty (F.fwd ci hs) tr ct no,
        nmd notMapMG (F.fwd ci hs) tr ct no⟩
    · subst hpop
      exact resLen ds us fl rfl (F.fwd ci hs) tr ct no bar hbT

/-- **Both sides at a float primitive's call** (24/25/27, `.F64` destination lane). -/
theorem prim_float_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {a : SymStep} {code nr n : U32} {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a)
    (B : PrimStep (P.W g) cl a code nr n immB xs ro)
    (hF : code = 24#u32 ∨ code = 25#u32 ∨ code = 27#u32) :
    ∃ (σ1 : State World) (tr1 : Trace) (b k : Nat)
      (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcFloatPrim P mabi g σ1 σt b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 24#u32 ∧ pop = .FloatFromTerm ∧
          BeamcCore.CertCheck.encode.prim_key .FloatFromTerm = ok (code, immB) ∧ ds.val.length = 1) ∨
        (code = 25#u32 ∧ pop = .FloatUnbox ∧
          BeamcCore.CertCheck.encode.prim_key .FloatUnbox = ok (code, immB) ∧ ds.val.length = 1) ∨
        (code = 27#u32 ∧ (∃ fop, fop ≠ .Sqrt ∧ pop = .FloatArith fop ∧
          BeamcCore.CertCheck.encode.prim_key (.FloatArith fop) = ok (code, immB)) ∧ ds.val.length = 1)) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .F64) ∧
        ResNamed ar psT ps' step := by
  obtain ⟨σ1, tr1, b, k, sb, ds, pop, us, h1, -, h2, h3, h4, h5, h6, h7⟩ :=
    prim_float_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body (bar_at H).2.1 H.facts H.noNew H.call hop nfa al8 hnc
      ha B hF
  exact ⟨σ1, tr1, b, k, sb, ds, pop, us, h1, h2, h3, h4, h5, h6,
    h7 _ H.path.2.2.1 H.facts2.2.2.1⟩

/-- **Both sides at an exception primitive's call** (SAME-REQUEST): the barrier's step, and the source at its row of
the same primitive, with as many operands. -/
theorem prim_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n0 : U32} (hop : cl.op = .CallRt .Prim n0)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    {a : SymStep} {code nr n : U32} {immB : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a)
    (B : PrimStep (P.W g) cl a code nr n immB xs ro)
    (hnotF : code ≠ 24#u32 ∧ code ≠ 25#u32 ∧ code ≠ 27#u32) :
    ∃ (σ1 : State World) (tr1 : Trace) (b k : Nat)
      (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
      (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcPrim P mabi g σ1 σt b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 10#u32 ∧ (∃ sz idxs ip, pop = .UpdateRecord sz idxs ip ∧
          BeamcCore.CertCheck.encode.prim_key (.UpdateRecord sz idxs ip) = ok (code, immB)) ∧ ds.val.length = 1) ∨
        (code = 18#u32 ∧ pop = .GetException ∧ ds.val.length = 3) ∨
        (code = 22#u32 ∧ pop = .ReRaise ∧ ds.val.length = 0)) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
        ResNamed ar psT ps' step := by
  obtain ⟨σ1, tr1, b, k, sb, ds, pop, us, h1, -, h2, h3, h4, h5, h6, h7⟩ :=
    prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body (bar_at H).2.1 H.facts H.noNew H.call hop nfa al8 hnc
      ha B hnotF
  exact ⟨σ1, tr1, b, k, sb, ds, pop, us, h1, h2, h3, h4, h5, h6,
    h7 _ H.path.2.2.1 H.facts2.2.2.1⟩

/-- **At a `ReRaise` the source reads a raw stack trace and a reason**, and the first two x registers hold that trace's
tuple and the reason. -/
theorem reRaise_args (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {σ1 : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (Q : SrcPrim P mabi g σ1 σt b k sb ds .ReRaise us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) :
    ∃ cls reason, us.val.length = 2 ∧
      (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
        some [.rawStacktrace cls .nil, reason] ∧
      MachEv.RawTrace (heapView P.arch P.prog σt) (MachEv.ctxWord mabi σt (.xReg 0)) cls ∧
      FullRepr (heapView P.arch P.prog σt) (MachEv.ctxWord mabi σt (.xReg 1)) reason := by
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨tv, rv, eus, ht, hr, tyT, tyR⟩ :=
    Q.raw.reraise sb (List.mem_of_getElem? Q.hb) ds us none (List.mem_of_getElem? Q.hk)
  have hstep := step_reRaise Q.rows Q.hb Q.md Q.pc Q.hk
  obtain ⟨vs, reads⟩ : ∃ vs, (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
      some vs := by
    cases h : (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      refine absurd ?_ (safeFrom_now safe)
      rw [hstep]
      simp only [FullSsa.execPrim, h]
  have len : vs.length = 2 := by
    rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1, eus]
    rfl
  obtain ⟨v0, v1, rfl⟩ := List.length_eq_two.mp len
  have ty : BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term := by
    rw [eus]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact tyT
    · obtain rfl := List.mem_singleton.mp hv
      exact tyR
  obtain ⟨y0, -, w0, f0⟩ := Q.words _ ty reads 0 tv v0 (by rw [eus]; rfl) rfl
  obtain ⟨y1, w1, -, f1⟩ := Q.words _ ty reads 1 rv v1 (by rw [eus]; rfl) rfl
  obtain ⟨cls, rest, h0, h0', hrest⟩ := w0 ht
  cases Option.some.inj h0
  cases Option.some.inj h0'
  obtain rfl := w1 hr
  have xr : 16 ≤ mabi.xRegs := S.call.xr
  rw [eA, eP, MachEv.xWord_lt (i := 0) (by omega)] at f0
  rw [eA, eP, MachEv.xWord_lt (i := 1) (by omega)] at f1
  refine ⟨cls, y1, by rw [eus]; rfl, reads, ⟨rest, hrest, ?_⟩, f1⟩
  have em : (P.X g).rawMark = P.prog.literals.rawMark := by
    show (P.X g).prog.literals.rawMark = _
    rw [eP]
  rw [em] at f0
  exact f0

/-- **At an `UpdateRecord` the source reads a tuple and `idxs.length` values**, matching the first
`1 + idxs.length` x registers. -/
theorem updateRecord_args (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {σ1 : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {sz : U32} {idxs : alloc.vec.Vec U32} {ip : Bool}
    (Q : SrcPrim P mabi g σ1 σt b k sb ds (.UpdateRecord sz idxs ip) us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    (ty : BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term)
    (hlen : us.val.length = 1 + idxs.val.length) (hxr : us.val.length ≤ mabi.xRegs) :
    ∃ (t : FullVal) (vals : List FullVal),
      vals.length = idxs.val.length ∧
      (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some (t :: vals) ∧
      FullRepr (heapView P.arch P.prog σt) (MachEv.ctxWord mabi σt (.xReg 0)) t ∧
      ∀ j (hj : j < vals.length),
        FullRepr (heapView P.arch P.prog σt) (MachEv.ctxWord mabi σt (.xReg (1 + j))) vals[j] := by
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  have hstep := step_updateRecord Q.rows Q.hb Q.md Q.pc Q.hk
  obtain ⟨vs, reads⟩ : ∃ vs, (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) =
      some vs := by
    cases h : (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      refine absurd ?_ (safeFrom_now safe)
      rw [hstep]
      simp only [FullSsa.execPrim, h]
  have vlen : vs.length = us.val.length := (BeamcProofs.CertCheck.SameArgs.reads_at reads).1
  cases vs with
  | nil => simp [hlen] at vlen
  | cons t vals =>
    have valsLen : vals.length = idxs.val.length := by simp at vlen; omega
    have wordAt : ∀ j (hj : j < (t :: vals).length),
        FullRepr (heapView P.arch P.prog σt) (MachEv.ctxWord mabi σt (.xReg j)) (t :: vals)[j] := by
      intro j hj
      have hju : j < us.val.length := by omega
      obtain ⟨y, hy⟩ : ∃ y, us.val[j]? = some y := ⟨us.val[j], List.getElem?_eq_getElem hju⟩
      have hv : (t :: vals)[j]? = some (t :: vals)[j] := List.getElem?_eq_getElem hj
      obtain ⟨y', w1, -, f'⟩ := Q.words _ ty reads j y (t :: vals)[j] hy hv
      have hnr : ¬ RawId (P.X g).f y :=
        Q.raw.row sb (List.mem_of_getElem? Q.hb) _ (List.mem_of_getElem? Q.hk)
          (by intro _ _ _ h; cases h) y (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using List.mem_of_getElem? hy)
      obtain rfl := w1 hnr
      rw [eA, eP, MachEv.xWord_lt (i := j) (by omega)] at f'
      exact f'
    exact ⟨t, vals, valsLen, reads, wordAt 0 (by simp), fun j hj => by
      have h := wordAt (j + 1) (by simp; omega)
      simpa [Nat.add_comm] using h⟩

/-- **The row at a `ReRaise` raises what the source raises.** `named`: the descriptor argument names `ReRaise`. -/
theorem reRaise_raises (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {σ1 : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (Q : SrcPrim P mabi g σ1 σt b k sb ds .ReRaise us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) (hn : RaiseLand.StackLand P.code σ1)
    (named : P.prog.primOf (P.arch.arg σt.m 1).toNat = some 22) :
    RowRaises P mabi (P.tbl.row (.rt .Prim)) σ1 σt := by
  obtain ⟨-, -, -, e4, e5, -⟩ := S.shared g hg
  have sem : (P.tbl.row (.rt .Prim)).sem = .prim := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  obtain ⟨cls, reason, -, reads, ⟨rest, -, f0⟩, f1⟩ := reRaise_args S hg Q safe
  refine ⟨by rw [sem]; nofun, fun tr σt' sat => ?_⟩
  unfold MachEv.RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := sat
  rw [sem] at hh
  unfold MachEv.RowSem.holds at hh
  obtain ⟨htr, -, ⟨h, -⟩ | ⟨-, -, cls', reason', ⟨rest', -, r0⟩, r1, hret, exc⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hh
  · exact absurd (named.symm.trans h) (by simp [MachEv.primGetException])
  case inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primIsFunctionArity])
  case inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primHasMapFields])
  case inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primMapGetElements])
  case inr.inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primMapPutAssoc])
  case inr.inr.inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primMapPutExact])
  case inr.inr.inr.inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primUpdateRecord])
  case inr.inr.inr.inr.inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primNifStart])
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primFloatFromTerm])
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact absurd (named.symm.trans h) (by simp [MachEv.primFloatUnbox])
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr => exact absurd (named.symm.trans h) (by simp [MachEv.primFloatArith])
  have e0 := FullRepr.functional r0 f0
  simp only [FullVal.tuple.injEq, List.cons.injEq, FullVal.atom.injEq] at e0
  obtain rfl := classAtom_inj e0.2.1
  obtain rfl := FullRepr.functional r1 f1
  refine ⟨hret, _, [], σ1, by rw [htr], ?_, exc⟩
  have h := reRaise_from (step_reRaise Q.rows Q.hb Q.md Q.pc Q.hk) reads hn.frame
  rwa [e4, e5] at h

/-- **What is left of the source's step at a `ReRaise`**: the unwinding of the exception it raises from its own state,
whose frame holds none. -/
theorem reRaise_source (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {σ1 : State World} {b k : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (Q : SrcPrim P mabi g σ1 σt b k sb ds .ReRaise us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) (clear : σ1.frame.handlers = [])
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σ1) :
    σ1.frame.caught = none ∧
      ∃ e, RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 ∧ e.stacktrace = .nil := by
  obtain ⟨-, -, -, e4, e5, -⟩ := S.shared g hg
  obtain ⟨cls, reason, -, reads, -⟩ := reRaise_args S hg Q safe
  have h := reRaise_from (step_reRaise Q.rows Q.hb Q.md Q.pc Q.hk) reads clear
  rw [e4, e5] at h
  exact ⟨free_reRaise Q.rows Q.hb Q.md Q.pc Q.hk (by rw [e5]; exact pos), _, h, rfl⟩

/-- **At a `GetException` the source's frame holds an exception**, and the row reads no value. -/
theorem getException_held {σ1 : State World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} (Q : SrcPrim P mabi g σ1 σt b k sb ds .GetException us)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) :
    us.val = [] ∧ ∃ h e, σ1.frame.caught = some (h, e) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := Q.rows
  obtain rfl : sb = blk := Option.some.inj (Q.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ Q.hk
  have empty : us.val = [] := by
    cases h : us.val with
    | nil => rfl
    | cons u l =>
      exfalso
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveWithOperands,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primExt, h] at lowered
  refine ⟨empty, ?_⟩
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt_landing .tryHandler ds us empty] at lowered
  obtain rfl := Option.some.inj lowered
  cases h : σ1.frame.caught with
  | some x => exact ⟨x.1, x.2, rfl⟩
  | none =>
    refine absurd ?_ (safeFrom_now safe)
    rw [step_at (by rw [Q.md, Q.pc]; exact hcode k _ hrw)]
    simp only [FullSsa.exec, FullSsa.execExt, h]

end Here

/-! ## The call -/

section Run
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutUnwind (PropSite RetSite StepAt)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.GcRun (row_run)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp retSite_of NextOk)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RtOutRun (bar_here)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (macro_at)
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top (InLen)

variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a primitive's call is**: a `ReRaise`, which raised (`PrimSite`), the source with the unwinding from
its own state left (`reRaise_source`), or a `GetException`, the source at its row. -/
theorem prim_site (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) {g : Nat} (hg : g < P.nfun)
    (nx : ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val])
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    (PO : PrimOk P) {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    {ks : List (Kont World)} (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n0 : U32} (hcop : cl.op = .CallRt .Prim n0)
    (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (nns : BeamcProofs.RouteB.Checker.CallResume.NotNifStart cl) :
    (PrimSite P abiReal R (movePc (R.T.st k.1) cl.pos.val) σ1 ∧ σ1.frame.caught = none ∧
        ∃ e, RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e σ1 ∧ e.stacktrace = .nil) ∨
      (∃ b kb sb ds us, SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds .GetException us ∧
        ds.val.length = 3) ∨
      (∃ sz idxs ip b kb sb ds us,
        SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds (.UpdateRecord sz idxs ip) us ∧
        ds.val.length = 1) ∨
      (∃ (a : SymStep) (code nr n : U32) (immB : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
        (ro : alloc.vec.Vec opt_verify.seg.Loc) (b kb : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
        (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
        PrimStep (P.W g) cl a code nr n immB xs ro ∧
        SrcFloatPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us ∧ us.val.length = n.val ∧
        ((code = 24#u32 ∧ pop = .FloatFromTerm ∧
            BeamcCore.CertCheck.encode.prim_key .FloatFromTerm = ok (code, immB) ∧ ds.val.length = 1) ∨
          (code = 25#u32 ∧ pop = .FloatUnbox ∧
            BeamcCore.CertCheck.encode.prim_key .FloatUnbox = ok (code, immB) ∧ ds.val.length = 1) ∨
          (code = 27#u32 ∧ (∃ fop, fop ≠ .Sqrt ∧ pop = .FloatArith fop ∧
            BeamcCore.CertCheck.encode.prim_key (.FloatArith fop) = ok (code, immB)) ∧ ds.val.length = 1))) ∨
      ∃ (a : SymStep) (code n : U32) (immB : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
        (ro : alloc.vec.Vec opt_verify.seg.Loc) (b kb : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
        (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (pop : BeamcCore.Opt.ssa.PrimOp)
        (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (fl : Option BeamcCore.Opt.ssa.BlockId),
        MapPrimStep (P.W g) cl a code n immB xs ro ∧
        SrcMapPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us fl ∧ us.val.length = n.val ∧
        ((code = 8#u32 ∧ pop = .HasMapFields ∧ ds.val.length = 1) ∨
          (code = 11#u32 ∧ pop = .MapGetElements ∧ 2 ≤ us.val.length ∧ ds.val.length = us.val.length - 1) ∨
          (code = 12#u32 ∧ pop = .MapPutAssoc ∧ ds.val.length = 1) ∨
          (code = 13#u32 ∧ pop = .MapPutExact ∧ ds.val.length = 1)) ∧
        (fl = none ∨ (pop = .MapGetElements ∧ ∃ h, fl = some h)) ∧
        BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term ∧
        (pop = .HasMapFields → ∀ d ∈ ds.val, (P.X g).f.val_types.val[d.val]? = some .Bool) := by
  have F := S.fn g hg
  obtain ⟨-, -, -, -, -, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ops : CallOp cl.op := .inl ⟨.Prim, n0, hcop, .inr trivial⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Prim n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Prim) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, -, hinj, hsj, -, -, -⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  -- both sides at the call
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨_, a, ha⟩ := barrier_at H.iter
  rcases prim_step (F.table.inv ci0 H.hs) (F.table.noErr ci0 H.hs) H.call hcop ha
    (fun r1 key hr1 hd => nfa n0 r1 key hcop hr1 hd)
    (fun r1 key hr1 hd => nns n0 r1 key hcop hr1 hd) with
    ⟨code, nr, n, immB, xs, ro, B⟩ | ⟨code, n, immB, xs, ro, B⟩
  swap
  · -- map primitive (8/11/12/13)
    obtain ⟨σ1', tr1', b, kb, sb, ds, pop, us, fl, run', -, stop', -, Q, hlen, hmap, hfl, hmapOk, -⟩ :=
      map_prim_core R0 S hg H.path.2.1 H.tgt H.hpc H.hs H.iter H.event H.body (bar_at H).2.1 H.facts H.noNew H.call
        hcop (r.mem k.1 hin).al8 (by
        have hm := r.mem k.1 hin
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha B
    obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
    rw [eσ] at Q
    have Q : SrcMapPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us fl :=
      ⟨Q.rows, Q.hb, Q.hk, Q.md, Q.pc, Q.raw, Q.words, Q.uniq, Q.nc⟩
    exact .inr (.inr (.inr (.inr ⟨a, code, n, immB, xs, ro, b, kb, sb, ds, pop, us, fl, B, Q, hlen, hmap, hfl, hmapOk.1, hmapOk.2.2⟩)))
  by_cases hF : code = 24#u32 ∨ code = 25#u32 ∨ code = 27#u32
  · obtain ⟨σ1', tr1', b, kb, sb, ds, pop, us, run', stop', _, Q, hlen, hflt, -⟩ :=
      prim_float_pair R0 S hg H hcop nfa (r.mem k.1 hin).al8 (by
          have hm := r.mem k.1 hin
          exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha B hF
    obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
    rw [eσ] at Q
    have Q : SrcFloatPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us :=
      ⟨Q.rows, Q.hb, Q.hk, Q.md, Q.pc, Q.raw, Q.wordsTerm, Q.wordsF64, Q.dty, Q.uniq⟩
    exact .inr (.inr (.inr (.inl ⟨a, code, nr, n, immB, xs, ro, b, kb, sb, ds, pop, us, B, Q, hlen, hflt⟩)))
  have hnotF : code ≠ 24#u32 ∧ code ≠ 25#u32 ∧ code ≠ 27#u32 := by
    refine ⟨fun h => hF (.inl h), fun h => hF (.inr (.inl h)), fun h => hF (.inr (.inr h))⟩
  obtain ⟨σ1', tr1', b, kb, sb, ds, pop, us, run', stop', safe, Q, -, hcase, -⟩ :=
    prim_pair R0 S hg H hcop nfa (r.mem k.1 hin).al8 (by
        have hm := r.mem k.1 hin
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) ha B hnotF
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at safe Q
  have Q : SrcPrim P abiReal g σ1 (movePc (R.T.st k.1) cl.pos.val) b kb sb ds pop us :=
    ⟨Q.rows, Q.hb, Q.hk, Q.md, Q.pc, Q.raw, Q.words, Q.dty, Q.uniq⟩
  rcases hcase with ⟨-, ⟨sz, idxs, ip, rfl, -⟩, h1⟩ | ⟨-, rfl, h3⟩ | ⟨rfl, rfl, -⟩
  · exact .inr (.inr (.inl ⟨sz, idxs, ip, b, kb, sb, ds, us, Q, h1⟩))
  · exact .inr (.inl ⟨b, kb, sb, ds, us, Q, h3⟩)
  -- a `ReRaise`
  have nh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
  refine .inl ⟨?_, reRaise_source S hg Q safe nh1.frame (pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)⟩
  obtain ⟨r1, hr1, hdesc⟩ := B.desc
  obtain ⟨l, imm, K, o1, i1, e1, e2⟩ := B.check
  have hz : imm.bv.signExtend 64 = 0 := (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl
  have C := PO g hg ci _ cl A.call n0 hcop 22#u32 immB r1 hr1 hdesc
  have named : P.prog.primOf (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some 22 := by
    obtain ⟨j0, hj0, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := j)
      (fun q hq => R.T.step q (hinj.le (by omega))) init (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk)
      (S.facts g hg).code (congrArg (fun s => s.m.pc) hsj) hj0.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (cs.run.noPoll_at_of (op := cl.op) (by simp [MachEv.Prog.opAt, (S.facts g hg).code, cl.atOp]) (by rw [hcop]; simp))
    rw [hsj] at hm henv
    have d := main ms lr (by rw [← hm]; exact henv)
    rw [← hm] at d
    exact d
  have hopS : P.prog.opAt (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
      some (.CallRt .Prim n0) := by
    rw [ft]
    exact hopP
  have st : StepAt P g cl.pos.val := by
    obtain ⟨hs, a', _, _, _, _, ha', -⟩ := A.bar
    exact ⟨hg, ci, hs, _, cl, (List.getElem?_eq_some_iff.mp ha').1, A.call, rfl, fun l h => by
      rw [hcop] at h
      cases h⟩
  refine ⟨⟨n0, hopS⟩, ?_, fun m hm e h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  · obtain ⟨op, ho, hs⟩ := r.stub m hm h
    have ho' : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some op := ho
    rw [e, hopS] at ho'
    cases ho'
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := C.prop ⟨l, imm, K, o1, hz⟩
    refine ⟨ops, pcs, ⟨h2, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
    · show P.prog.funcs[(R.T.st k.1).func]? = some ops
      rw [fk]
      exact h1
    · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs
      rw [fk]
      exact h3
    · exact callers k.1 cl.pos.val (.rt .Prim) hin (by rw [fk]; exact hcal) (fun h => h)
  · show RetSite P (R.T.st k.1).func (cl.pos.val + 1)
    rw [fk]
    exact retSite_of F.table hg nx K cl.atOp ops st
  · exact reRaise_raises S hg Q safe nh1 named

end Run

end BeamcProofs.RouteB.Checker.RtOutPrim
