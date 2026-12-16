import BeamcProofs.CertCheck.CutStart
import BeamcProofs.CertCheck.SrcTrace

/-! # The cut walk invariant (LV, CUT-SWITCH `Checked.Inv`)

`Inv X entryCsr pin c π i σs σt`: for **every accepted path** of cut `c` that made the choices `π`
before its step `i` (its arm trace `tr`, rule 3), the run's walk state at index `i` is coherent
with the two states:

* tgt: the target walk after `i` iterations (`WalkRun`, from the run's `StartRun` and
  `paired_results`) satisfies V2's `CohAtE` with the reads of `σt.m`, the entry CSRs being
  `entryCsr`, the entry stack pointer and `ctx` word those of `pin`, its heap view below `σt`'s
  (`HeapView.Le`; the view itself changes at each collection, so only the contract pins it);
* src: the src walk of the same run has reached the row boundary after the barrier pairs the tgt
  walk recorded so far (`SrcSync`), whose environment denotes `σs`'s registers (`EnvDenote`, P2),
  is typed, linked to the tgt valuation (`ValLink`), satisfies the decision invariant `Ok` (B3),
  and `σs` is at that row (`PReach`, `SafeFrom`).

As the contract, it quantifies over runs: each path reruns the walk in its own arena, and, as the
contract, it assumes `Facts` of the run's arena (`arena_facts_ok` checks the final arena of one
`check_mach` run; its prefixes inherit it, an arbitrary accepted start arena does not). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc Link)
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Checker.MachInv

variable {World : Type}

/-- Certificate path `pi`, started at cut `ci`, is accepted from arena `ar0` and work `w0`. -/
def Accepted (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) : Prop :=
  ∃ ar' w', certcheck_mach.path_check.path ar0 X.f X.segs X.cert pi ci X.bifs X.abi w0 =
    ok (opt_verify.VALID, ar', w')

/-- The path's arm trace (rule 3, `ArmsReach.ArmRun`): its step index and choice per step. -/
def PathTrace (X : CutCtx World) (pi ci : Std.Usize) (tr : List (Nat × Nat)) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length),
    ArmRun X.segs.val[ci.val] 0 (X.cert.cut.paths.val[pi.val]).g_arms.val tr

/-- The walk's starting `P` (`path`'s literal record). -/
def startP (env : alloc.vec.Vec Std.U32) (rd : alloc.vec.Vec Bool) (lits : certcheck_word.Lits)
    (bf : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize))
    (br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)) : certcheck_mach.path_check.P :=
  { env := env, readable := rd, lits := lits,
    lit_at := alloc.vec.Vec.new (Std.U32 × Std.U32 × Bool × Std.U32),
    bars := alloc.vec.Vec.new certcheck_mach.path_check.Bar,
    next_bar := 0#usize, next_pair := 0#usize, next_dec := 0#usize, step := 0#u32,
    epoch := 0#u32, bifs := bf, mem := alloc.vec.Vec.new (Std.U32 × Std.U8 × Std.U32),
    heap := ssa_sym.sym.NONE, heap0 := ssa_sym.sym.NONE, bar_res := br }

/-- **The tgt walk of path `pi` from `(ar0, w0)` at index `i`**: state `y` and record `psT` after
`i` walk iterations from the run's start (`StartRun`, then `paired_results`). -/
def TgtAt (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (i : Nat) (y : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length),
  ∃ w1 ar3 st env rd ar4 br bf,
    StartRun X.f X.cert X.abi ci.val ar0 w0 w1 ar3 st env rd lits ∧
    certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok (some br, ar4) ∧
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
    WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      (ar4, st, { step := 0#u32, choice := 0#u32 },
        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
      (startP env rd lits bf br) i y psT

/-- **The src walk's start in path `pi`'s run from `(ar0, w0)`**: `path` runs the tgt walk to its end
(`path_loop2`), reads the heap register twice and starts `src_walk` from the end's `P` with the
tgt epoch, memory and heap words. -/
def SrcStart (X : CutCtx World) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P)
    (wS0 : Std.U64) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hs : ci.val < X.segs.val.length),
  ∃ w1 ar3 st env rd lits ar4 br bf ar5 st3 ps cur tend mem ar6 st4 heap st5 heap0 st0,
    StartRun X.f X.cert X.abi ci.val ar0 w0 w1 ar3 st env rd lits ∧
    certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok (some br, ar4) ∧
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
    certcheck_mach.path_check.path_loop2 ar4 w1 X.cert.cut.paths.val[pi.val] X.segs.val[ci.val] st
      opt_verify.VALID (startP env rd lits bf br) { step := 0#u32, choice := 0#u32 } none true =
      ok (ar5, wS0, X.cert.cut.paths.val[pi.val], st3, opt_verify.VALID, ps, cur, tend) ∧
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U8 × Std.U32)) st3.mem = ok mem ∧
    (if X.abi.heap_reg = ssa_sym.sym.NONE then Result.ok (ar5, st3, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar5 st3 X.abi.heap_reg
        Result.ok (ar8, st5, i8)) = Result.ok (ar6, st4, heap) ∧
    certcheck_mach.MState.new = Result.ok st0 ∧
    (if X.abi.heap_reg = ssa_sym.sym.NONE then Result.ok (ar6, st4, ssa_sym.sym.NONE)
      else do
        let v17 ← alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32)) st4.epoch_regs
        let (i9, ar9, _) ← certcheck_mach.reg_get ar6 { st0 with regs := v17 } X.abi.heap_reg
        Result.ok (ar9, st4, i9)) = Result.ok (arS0, st5, heap0) ∧
    psS0 = { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0 }

/-- **The src walk of path `pi` at a row boundary**: after `src_walk`'s start `(arS0, psS0, wS0)`
(the run's, from `path`), blocks `0 … bi-1` and rows `0 … k-1` of block `bi`, in state
`(arS, psS)`. -/
def SrcSync (X : CutCtx World) (pi : Std.Usize) (b0 : Nat) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64) (b k : Nat)
    (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P) : Prop :=
  ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length),
    -- a path without src blocks: the src stays at row `0` of the start cut's block
    (X.cert.cut.paths.val[pi.val].f_blocks.val = [] ∧ b = b0 ∧ k = 0 ∧ arS = arS0 ∧ psS = psS0) ∨
    ∃ arB psB wB out bi,
      Relation.ReflTransGen
        (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
        (arS0, psS0, wS0, certcheck_mach.path_check.SrcOut.Bad certcheck.CC_END, 0#usize, true)
        (arB, psB, wB, out, bi, true) ∧
      (X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val]?.map (·.val)) = some b ∧
      -- at the block's start
      ((k = 0 ∧ arS = arB ∧ psS = psB) ∨
      -- or after its rows `0 … k-1`
       ∃ wS kk, ∃ (sb : BeamcCore.Opt.ssa.SsaBlock), ∃ arm fr bu,
        bu.val = b ∧ X.f.blocks.val[b]? = some sb ∧
        X.cert.cut.paths.val[pi.val].f_arms.val[bi.val]? = some arm ∧
        opt_verify.cut.failure_row sb arm = ok fr ∧
        Relation.ReflTransGen
          (ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)))
          (arB, psB, wB, 0#usize, none) (arS, psS, wS, kk, none) ∧ kk.val = k)

/-- **The src side of `Inv`** for path `pi`'s run from `(ar0, w0)` whose tgt walk recorded the barrier
pairs of `psT`, the tgt valuation `Ew`: the src walk is at the row boundary after those pairs, its
environment denotes `σs`'s registers, and the value nodes' tgt meanings are their src denotations
(`ValLink` over the src arena, which extends every tgt arena of the run). -/
abbrev SrcPart (X : CutCtx World) (c : Nat) (σs : State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (psT : certcheck_mach.path_check.P)
    (Ew : WEnv) : Prop :=
  ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
    ∃ b k arS psS, ∃ (Es : Env),
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      psS.next_pair.val = psT.bars.val.length ∧
      σs.currentModule = X.m ∧ σs.frame.point.pc = blockPc X.f X.base b + k ∧
      BeamcProofs.SsaSym.Ext.EnvDenote (absArena arS) Es X.f X.entry psS σs.frame.regs (b, k) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ Es.names = X.names.names ∧
      ValLink arS arS Ew Es ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs

/-- **`Inv`'s conclusion at one walk state** `y` (record `psT`, literals `lits`) of path `pi`. -/
abbrev InvBody (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P)
    (lits : certcheck_word.Lits) : Prop :=
  ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (Ew : WEnv) (ρ : Nat → BitVec 64)
    (φ : Nat → FlagState),
    CohAtE Zn (Reads.ofState σt.m) lits (y.1, y.2.1) Ew ρ φ ∧
    Ew.csr = (fun r => some (entryCsr r)) ∧ Ew.spEntry = pin.sp ∧ Ew.ctx = pin.ctx ∧
    Ew.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ∧
    SrcPart X c σs pi ci ar0 w0 psT Ew

/-- The antecedents of `Inv` for path `pi` at index `i`. -/
abbrev InvPath (X : CutCtx World) (c : Nat) (π : Nat → Nat) (i : Nat) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (tr : List (Nat × Nat)) : Prop :=
  ci.val = c ∧ Accepted X pi ci ar0 w0 ∧ PathTrace X pi ci tr ∧ i < tr.length ∧
    ∀ j < i, choiceAt tr j = π j

/-- **The cut walk invariant.** -/
def Inv (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat) (π : Nat → Nat) (i : Nat)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ pi ci ar0 w0 tr, ci.val = c → Accepted X pi ci ar0 w0 → PathTrace X pi ci tr →
    i < tr.length → (∀ j < i, choiceAt tr j = π j) →
    ∀ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits →
      BeamcProofs.CertCheck.Walk.Facts y.1 → y.2.2.2.2 = true →
      InvBody X entryCsr pin c σs σt pi ci ar0 w0 y psT lits

end BeamcProofs.CertCheck.CutWalk
