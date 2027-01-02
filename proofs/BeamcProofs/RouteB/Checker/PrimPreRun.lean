import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.RtOutFunArity
import BeamcProofs.RouteB.Checker.RtOutNifStart
import BeamcProofs.RouteB.Checker.RtOutPrim

/-!
# A primitive's call has its row's domain (GUARD-PRE's `prim`; EXC-RAW)

`GuardPreRun.RtPre` at `CallRt Prim` (`rtPre_prim`): where a followed run calls it, `RowSem.pre .prim` holds.

* **the pair** (`prim_here`): the machine is at the walk's current call (`CmpOperandsRun.current_rt`), whose barrier the
  target walk takes (`GuardPreRun.barrier_next`), and the source runs silently to the same primitive's row
  (`RtOutPrim.prim_core`);
* **`GetException`**: the source is not stuck there, so its frame holds an exception; the silent run gained none, and
  what the frame holds is what the machine has pending (`CaughtPos.Held`, `HeapMovesRun.here_held`);
* **`ReRaise`**: the first two x registers hold the raw stack trace and the reason the source reads
  (`RtOutPrim.reRaise_args`);
* **the registers and the image**: `RtOutPrim.PrimOk`, a named premise of the program.

The consumer is `StepsOwed`'s `RtOps.rtPre_of`, at a `Prim` call.
-/

namespace BeamcProofs.RouteB.Checker.PrimPreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CaughtPos (Held)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CmpOperandsRun (current_rt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (barrier_next)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBodyAt here_held)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.PrimStep
open BeamcProofs.RouteB.Checker.RtOutPrim
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.E2 (LineRun Straight)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (heapView)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ProcKeep step_at safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand blockPc)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **A safe map primitive row** reads its operands (and for `HasMapFields`/`MapGetElements`, at least one). -/
private theorem mapPrim_safe_args {P : WProg World} {mabi : MachEv.Abi} {g : Nat} {σ1 : State World}
    {s : MachEv.State World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {pop : BeamcCore.Opt.ssa.PrimOp}
    {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fl : Option BeamcCore.Opt.ssa.BlockId}
    (Q : SrcMapPrim P mabi g σ1 s b k sb ds pop us fl)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    (hmap : pop = .HasMapFields ∨ pop = .MapGetElements ∨ pop = .MapPutAssoc ∨ pop = .MapPutExact) :
    ∃ vs, (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs ∧
      ((pop = .HasMapFields ∨ pop = .MapGetElements) → vs ≠ []) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := Q.rows
  obtain rfl : sb = blk := Option.some.inj (Q.hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ Q.hk
  have hst : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
      FullSsa.exec (P.X g).runtime (P.X g).code σ1 rw' :=
    BeamcProofs.SsaSym.Ext.step_at (by rw [Q.md, Q.pc]; exact hcode k rw' hrw)
  have hshape : ∃ (ep : FullSsa.ExtPrim) (writes : List Nat) (failure : Option Nat),
      rw' = BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock (P.X g).f (P.X g).base ep
        (us.val.map (operand (P.X g).entry)) writes fl failure ∧
      ((pop = .HasMapFields ∧ ∃ boxed, ep = .test .hasMapFields boxed) ∨
       (pop = .MapGetElements ∧ ep = .reference .getMapElements) ∨
       (pop = .MapPutAssoc ∧ ep = .reference .putMapAssoc) ∨
       (pop = .MapPutExact ∧ ep = .reference .putMapExact)) := by
    rcases hmap with rfl | rfl | rfl | rfl
    · unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.testPrim, Option.bind_eq_bind, Option.bind_none,
        Option.bind_some, pure] at lowered
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at lowered
      obtain ⟨boxed, _, failure, _, h⟩ := lowered
      exact ⟨.test .hasMapFields boxed, _, failure, h.symm, .inl ⟨rfl, boxed, rfl⟩⟩
    all_goals
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
        Option.bind_eq_bind, Option.bind_some, pure,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure] at lowered
      split at lowered
      · rename_i body hb
        rw [Option.bind_eq_some_iff] at hb
        obtain ⟨failure, _, hf⟩ := hb
        simp only [Option.some.injEq] at hf lowered
        have hbody := FullSsa.Block.prim.inj hf
        rw [← hbody] at lowered
        first
        | exact ⟨.reference .getMapElements, _, failure, lowered.symm, .inr (.inl ⟨rfl, rfl⟩)⟩
        | exact ⟨.reference .putMapAssoc, _, failure, lowered.symm, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
        | exact ⟨.reference .putMapExact, _, failure, lowered.symm, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
      · rename_i other ne hb
        rw [Option.bind_eq_some_iff] at hb
        obtain ⟨_, _, hf⟩ := hb
        simp only [Option.some.injEq] at hf
        exact absurd hf.symm (ne _)
      · rename_i hb
        simp only [Option.bind_eq_none_iff] at hb
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveWithOperands,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.prim, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, pure] at lowered
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at lowered
        obtain ⟨_, _, failure, hcont, -⟩ := lowered
        exact absurd (hb failure hcont) (by simp)
  obtain ⟨ep, writes, failure, hrw_eq, hep⟩ := hshape
  have stuck_of_reads_none :
      ∀ (hnone : (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = none), False := by
    intro hnone
    refine absurd ?_ (safeFrom_now safe)
    rw [hst, hrw_eq]
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
    split
    · simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, hnone]
    · rcases hep with ⟨_, boxed, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec, FullSsa.execExt,
          FullSsa.execExtPrimitive, FullSsa.execPrim, hnone]
  cases hreads : (us.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
  | none => exact absurd hreads stuck_of_reads_none
  | some vs =>
    refine ⟨vs, rfl, fun hhg hnil => ?_⟩
    subst hnil
    refine absurd ?_ (safeFrom_now safe)
    rw [hst, hrw_eq]
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock
    have heval_has : Prim.hasMapFields.eval (P.X g).runtime σ1.currentModule σ1.process [] = .malformed := rfl
    have heval_get : Prim.getMapElements.eval (P.X g).runtime σ1.currentModule σ1.process [] = .malformed := rfl
    rcases hep with ⟨h, boxed, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · split <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec, FullSsa.execExt,
        FullSsa.execExtPrimitive, hreads, FullSsa.ExtPrim.eval, heval_has]
    · split <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive, FullSsa.exec, FullSsa.execExt,
        FullSsa.execExtPrimitive, FullSsa.execPrim, hreads, FullSsa.ExtPrim.eval, heval_get]
    · rcases hhg with h' | h' <;> cases h.symm.trans h'
    · rcases hhg with h' | h' <;> cases h.symm.trans h'

/-- **At a primitive's call of a followed run**: the walk's current call `cl`, the producer's step, and the source, some
silent rows on, at its row of the same primitive. -/
theorem prim_here {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g : Nat}
    {s : MachEv.State World} {σs : State World} (S : ProgStat P mabi row sigs) (h : AtBodyAt P g s σs)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .Prim k0)) :
    (∃ (ci : Usize) (m : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (code nr n : U32)
      (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc) (σ1 : State World)
      (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      s.func = g ∧ (P.W g).C ci m = some cl ∧ cl.op = .CallRt .Prim k0 ∧ s.m.pc = cl.pos.val ∧
      PrimStep (P.W g) cl a code nr n key xs ro ∧ ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcPrim P mabi g σ1 s b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 10#u32 ∧ (∃ sz idxs ip, pop = .UpdateRecord sz idxs ip ∧
          BeamcCore.CertCheck.encode.prim_key (.UpdateRecord sz idxs ip) = ok (code, key)) ∧ ds.val.length = 1) ∨
        (code = 18#u32 ∧ pop = .GetException ∧ ds.val.length = 3) ∨
        (code = 22#u32 ∧ pop = .ReRaise ∧ ds.val.length = 0) ∨
        (code = 23#u32 ∧ (∃ cls, pop = .Raise cls ∧
          BeamcCore.CertCheck.encode.prim_key (.Raise cls) = ok (23#u32, key)) ∧ ds.val.length = 0) ∨
        (code = 48#u32 ∧ (∃ u segs, pop = .BsCreateBin u segs ∧
          BeamcCore.CertCheck.encode.prim_key (.BsCreateBin u segs) = ok (code, key)) ∧ ds.val.length = 1))) ∨
    (∃ (ci : Usize) (m : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (code n : U32)
      (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc) (σ1 : State World)
      (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (fl : Option BeamcCore.Opt.ssa.BlockId),
      s.func = g ∧ (P.W g).C ci m = some cl ∧ cl.op = .CallRt .Prim k0 ∧ s.m.pc = cl.pos.val ∧
      MapPrimStep (P.W g) cl a code n key xs ro ∧ ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcMapPrim P mabi g σ1 s b k sb ds pop us fl ∧ us.val.length = n.val ∧
      ((code = 8#u32 ∧ pop = .HasMapFields ∧ ds.val.length = 1) ∨
        (code = 11#u32 ∧ pop = .MapGetElements ∧ 2 ≤ us.val.length ∧ ds.val.length = us.val.length - 1) ∨
        (code = 12#u32 ∧ pop = .MapPutAssoc ∧ ds.val.length = 1) ∨
        (code = 13#u32 ∧ pop = .MapPutExact ∧ ds.val.length = 1)) ∧
      (BeamcProofs.SsaSym.AllTy (P.X g).f us.val .Term ∧
        ((pop = .MapPutAssoc ∨ pop = .MapPutExact) → us.val.length % 2 = 1))) ∨
    (∃ (ci : Usize) (m : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (n : U32)
      (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (r1 : U8) (fv av : FullVal),
      s.func = g ∧ (P.W g).C ci m = some cl ∧ cl.op = .CallRt .Prim k0 ∧ s.m.pc = cl.pos.val ∧
      cl.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (2#u32, key)) ∧
      PrimQueryStep (P.W g) cl a n key xs ro ∧
      FullRepr (heapView P.arch P.prog s) (MachEv.xWord mabi s 0) fv ∧
      FullRepr (heapView P.arch P.prog s) (MachEv.xWord mabi s 1) av) ∨
    (∃ (ci : Usize) (m : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (n : U32)
      (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (r1 : U8) (mv fv av : FullVal),
      s.func = g ∧ (P.W g).C ci m = some cl ∧ cl.op = .CallRt .Prim k0 ∧ s.m.pc = cl.pos.val ∧
      cl.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.prim_desc_before (P.W g).mf cl.pos r1 = ok (some (49#u32, key)) ∧
      PrimNifQueryStep (P.W g) cl a n key xs ro ∧
      FullRepr (heapView P.arch P.prog s) (MachEv.xWord mabi s 0) mv ∧
      FullRepr (heapView P.arch P.prog s) (MachEv.xWord mabi s 1) fv ∧
      FullRepr (heapView P.arch P.prog s) (MachEv.xWord mabi s 2) av) := by
  obtain ⟨hg, eC, pin, c0, cm, ma, pw, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  have F := S.facts g hg
  have SF := S.fn g hg
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, hp, -, hseen, -, -⟩ :=
    current_rt (sym := .Prim) (k := k0) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  set a := ((P.X g).segs.val[ci.val]'hs).steps.val[y.2.2.1.step.val]'hlt
  by_cases hfa : ∃ r1 key, c.pB.ri.args.val[1]? = some r1 ∧
      mach_verify.segprod.prim_desc_before (P.W g).mf c.pos r1 = ok (some (2#u32, key))
  · obtain ⟨r1, key, hr1, hdesc⟩ := hfa
    obtain ⟨n, xs, ro, B⟩ := prim_query_step I (SF.table.noErr ci hs) hc hcop ha hr1 hdesc
    have hB0ne : (7#u32 : U32) ≠ mach_verify.segprod.B_BIFCMP := by unfold mach_verify.segprod.B_BIFCMP; decide
    obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, -⟩ :=
      barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha B.kind hB0ne
    obtain ⟨a', n', xs', ro', _, _, _, _, _, _, _, _, _, _, fv, av, ha', B', -, -, -, -, -, -, -, -, -, -, -, -,
        -, hfv, hav, -⟩ :=
      BeamcProofs.RouteB.Checker.RtOutFunArity.prim_query_core (Reads.ofState s.m) S hg hA ht hpc hs hi hte hb hseen
        fa nnv hc hcop hr1 hdesc al8 hnc
    exact .inr (.inr (.inl ⟨ci, _, _, a', n', key, xs', ro', r1, fv, av, tp.1.trans F.func, hc, hcop, hp, hr1, hdesc, B',
      hfv, hav⟩))
  · have nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity c :=
      fun _ r1 key _ hr1 hdesc => hfa ⟨r1, key, hr1, hdesc⟩
    have nfa_step := fun r1 key hr1 hdesc => hfa ⟨r1, key, hr1, hdesc⟩
    by_cases hns : ∃ r1 key, c.pB.ri.args.val[1]? = some r1 ∧
        mach_verify.segprod.prim_desc_before (P.W g).mf c.pos r1 = ok (some (49#u32, key))
    · obtain ⟨r1, key, hr1, hdesc⟩ := hns
      obtain ⟨n, xs, ro, B⟩ := prim_nif_query_step I (SF.table.noErr ci hs) hc hcop ha hr1 hdesc
      have hB0ne : (7#u32 : U32) ≠ mach_verify.segprod.B_BIFCMP := by unfold mach_verify.segprod.B_BIFCMP; decide
      obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, -⟩ :=
        barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha B.kind hB0ne
      obtain ⟨a', n', xs', ro', _, _, _, _, _, _, _, _, _, _, _, mv, fv, av, ha', B', -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, hmv, hfv, hav, -⟩ :=
        BeamcProofs.RouteB.Checker.RtOutNifStart.prim_nif_core (Reads.ofState s.m) S hg hA ht hpc hs hi hte hb hseen
          fa nnv hc hcop hr1 hdesc al8 hnc
      exact .inr (.inr (.inr ⟨ci, _, _, a', n', key, xs', ro', r1, mv, fv, av, tp.1.trans F.func, hc, hcop, hp, hr1,
        hdesc, B', hmv, hfv, hav⟩))
    · have nns_step := fun r1 key hr1 hdesc => hns ⟨r1, key, hr1, hdesc⟩
      rcases prim_step I (SF.table.noErr ci hs) hc hcop ha nfa_step nns_step with
        ⟨code, nr, n, key, xs, ro, B⟩ | ⟨code, n, key, xs, ro, B⟩
      · have hB0ne : (7#u32 : U32) ≠ mach_verify.segprod.B_BIFCMP := by unfold mach_verify.segprod.B_BIFCMP; decide
        obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, -⟩ :=
          barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha B.kind hB0ne
        obtain ⟨σ1, tr1, b, k, sb, ds, pop, us, -, pk, -, safe, Q, len, hcase, -⟩ :=
          prim_core (Reads.ofState s.m) S hg hA ht hpc hs hi hte hb hseen fa nnv hc hcop nfa al8 hnc ha B
        exact .inl ⟨ci, _, c, a, code, nr, n, key, xs, ro, σ1, b, k, sb, ds, pop, us, tp.1.trans F.func, hc, hcop, hp,
          B, pk, safe, Q, len, hcase⟩
      · have hB0ne : (7#u32 : U32) ≠ mach_verify.segprod.B_BIFCMP := by unfold mach_verify.segprod.B_BIFCMP; decide
        obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, -⟩ :=
          barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha B.kind hB0ne
        obtain ⟨σ1, tr1, b, k, sb, ds, pop, us, fl, -, pk, -, safe, Q, len, hmap, -, hmo, -⟩ :=
          map_prim_core (Reads.ofState s.m) S hg hA ht hpc hs hi hte hb hseen fa nnv hc hcop al8 hnc ha B
        exact .inr (.inl ⟨ci, _, c, a, code, n, key, xs, ro, σ1, b, k, sb, ds, pop, us, fl, tp.1.trans F.func, hc,
          hcop, hp, B, pk, safe, Q, len, hmap, hmo.1, hmo.2.1⟩)

/-- **GUARD-PRE at `CallRt Prim`** (`GuardPreRun.RtPre` for that symbol): at every primitive call of a followed run the
row's domain holds: a pending exception at `GetException`, a raw stack trace and a reason at `ReRaise`, and
`xArgsRepr` with in-bounds arity at map primitives (`HasMapFields`, `MapGetElements`, `MapPutAssoc`, `MapPutExact`).
Used by `RtOps.rtPre_of`. -/
theorem rtPre_prim {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
    {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) (PO : PrimOk P)
    {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .Prim)) :
    (P.tbl.row (.rt .Prim)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .Prim k) := by
    have h := hc
    unfold MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym k e
      cases h
      exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = n := by omega
      exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  rcases here_held b S hin (Nat.le_refl n) runs H nS nW with ⟨g, σs, body, held⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  obtain ⟨sem, next⟩ : (P.tbl.row (.rt .Prim)).sem = .prim ∧ (P.tbl.row (.rt .Prim)).resumes = .next := by
    obtain ⟨_, _, _, tbl⟩ := S.tbl
    rw [tbl]
    exact ⟨rfl, rfl⟩
  have hg := body.1
  have F := S.facts g hg
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  rcases prim_here S body (memHere_run b n hin (so.mem n hin)).al8
    (by
      have hm := memHere_run b n hin (so.mem n hin)
      exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) hop with
    ⟨ci, m, cl, a, code, nr, n1, key, xs, ro, σ1, bb, kb, sb, ds, pop, us, hf, hC, hcop, hp, B, pk, safe, Q, len,
      hcase⟩ |
    ⟨ci, m, cl, a, code, n1, key, xs, ro, σ1, bb, kb, sb, ds, pop, us, fl, hf, hC, hcop, hp, B, pk, safe, Q, len,
      hmap, hmo⟩ |
    ⟨ci, m, cl, a, n1, key, xs, ro, r1, fv, av, hf, hC, hcop, hp, hr1, hdesc, B, hfv, hav⟩ |
    ⟨ci, m, cl, a, n1, key, xs, ro, r1, mv, fv, av, hf, hC, hcop, hp, hr1, hdesc, B, hmv, hfv, hav⟩
  · -- exception / UpdateRecord primitives (10 / 18 / 22)
    obtain ⟨r1, hr1, hdesc⟩ := B.desc
    obtain ⟨r2, cnt, hr2, hcnt, small, en⟩ := B.count
    obtain ⟨l, imm, K, o1, i1, e1, e2⟩ := B.check
    have C := PO g hg ci m cl hC k hcop code key r1 hr1 hdesc
    have line : ∀ j, j < cl.pos.val → Straight (P.W g).mf.ops.val j cl.pos.val →
        ∃ ms : Nat → MState, LineRun (P.W g).mf.ops.val ms j cl.pos.val ∧ (τ.st n).m = ms cl.pos.val ∧
          (τ.st n).m.env = P.prog.consts g := fun j hj str =>
      BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
        (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hf F.code hp hj.le str
        (fun l h => by
          rw [cl.atOp, hcop] at h
          cases h)
        (fun cal h => by
          rw [hf, hp] at hc
          obtain rfl := Option.some.inj (hc.symm.trans h)
          rw [next]
          exact fun e => by cases e)
    have named : P.prog.primOf (P.arch.arg (τ.st n).m 1).toNat = some code.val := by
      obtain ⟨j, hj, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := line j hj str
      rw [hm] at henv ⊢
      exact main ms lr henv
    have count : P.arch.arg (τ.st n).m 2 = cnt.bv := by
      obtain ⟨j, hj, str, main⟩ := C.count r2 cnt hr2 hcnt
      obtain ⟨ms, lr, hm, -⟩ := line j hj str
      rw [hm]
      exact main ms lr
    have hn1 : n1.val = cnt.val := by
      rw [en]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have counted : ∀ j : Nat, us.val.length = j → j < 2 ^ 64 → P.arch.arg (τ.st n).m 2 = BitVec.ofNat 64 j := by
      intro j hj _
      rw [count]
      apply BitVec.eq_of_toNat_eq
      have h : cnt.bv.toNat = cnt.val := rfl
      rw [h, BitVec.toNat_ofNat]
      omega
    rw [← x86, sem]
    rcases hcase with ⟨rfl, ⟨sz, idxs, ip, rfl, hpk⟩, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, ⟨cls, rfl, hkey_cls⟩, -⟩ | ⟨rfl, ⟨u, segs, rfl, hpk⟩, -⟩
    · obtain ⟨hlen', hbd, ty⟩ :=
        Q.raw.updateRecord sb (List.mem_of_getElem? Q.hb) ds sz idxs ip us none (List.mem_of_getElem? Q.hk)
      obtain ⟨j, hj, str, main⟩ := C.updatePayload sz idxs ip hpk
      obtain ⟨ms, lr, hm, henv⟩ := line j hj str
      rw [hm] at henv
      have hpay := main ms lr henv
      rw [← hm] at hpay
      have hcnt' : (P.arch.arg (τ.st n).m 2).toNat = cnt.val := by
        rw [count]; rfl
      have hxr : us.val.length ≤ abiReal.xRegs := by
        obtain ⟨ar1, hxw, -⟩ := B.words
        have hn16 : n1.val ≤ 16 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).2.1
        have hx := S.call.xr
        omega
      obtain ⟨t, vals, valsLen, -, ht, hvals⟩ := updateRecord_args S hg Q safe ty hlen' hxr
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨named, sz.val, idxs.val.map (·.val), hpay, ?_, ?_, t, vals, ?_, ht, ?_⟩)))))))
      · intro i hi
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hi
        exact hbd idx hidx
      · simpa [List.length_map] using by omega
      · simpa [List.length_map] using valsLen
      · intro k hk
        simpa [List.length_map] using hvals k hk
    · obtain ⟨empty, hd, e, he⟩ := getException_held Q safe
      refine Or.inl ⟨named, counted 0 (by rw [empty]; rfl) (by omega), e, ?_⟩
      exact held.link.1 hd e (pk.caught _ he)
    · obtain ⟨cls, reason, two, -, raw, val⟩ := reRaise_args S hg Q safe
      exact Or.inr (Or.inl ⟨named, counted 2 two (by omega), cls, reason, raw, val⟩)
    · obtain ⟨ec, rvId, reason, hrv, hdec, -, val⟩ := raise_args S hg Q safe
      have classed : P.prog.primRaiseClass (P.arch.arg (τ.st n).m 1).toNat = some cls.bv := by
        obtain ⟨j, hj, str, main⟩ := C.raiseClass cls rfl ⟨r1, key, hr1, hdesc, hkey_cls⟩
        obtain ⟨ms, lr, hm, henv⟩ := line j hj str
        rw [hm] at henv ⊢
        exact main ms lr henv
      have hexc_cls : abiReal.excClassOf cls.bv = some ec := by
        have := S.exc hdec
        simpa [BitVec.ofNat_eq_ofNat, UScalar.bv] using this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨named, counted 1 (by rw [hrv]; rfl) (by omega), ec, reason, ⟨cls.bv, classed, hexc_cls⟩, val⟩)))))))))
    · -- BsCreateBin (48)
      obtain ⟨hssa_len, ty⟩ := Q.raw.bsCreateBin sb (List.mem_of_getElem? Q.hb) ds u segs us none (List.mem_of_getElem? Q.hk)
      obtain ⟨blk, rws, hb', hbe, hcode⟩ := Q.rows
      obtain rfl : sb = blk := Option.some.inj (Q.hb.symm.trans hb')
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', hrw, lowered⟩ := fwd kb _ Q.hk
      have hcb_extract : ∃ bsSegs ops,
          ((segs.val.mapM BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment = some bsSegs ∧
              ops = us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) ∨
            BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf segs.val
              (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) = some (bsSegs, ops)) ∧
          rw' = .prim ⟨.bsCreateBin bsSegs, ops,
            ds.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry), none⟩ := by
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.instr,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.prim,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveWithOperands,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.primExt,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.boxResult,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
          Option.bind_eq_bind, Option.bind_none, Option.map_eq_map] at lowered
        cases hm : segs.val.mapM BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment with
        | some bsSegs =>
          simp only [hm, Option.map_some, Option.bind_some, Option.pure_def, Option.some.injEq] at lowered
          exact ⟨bsSegs, us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry),
            .inl ⟨rfl, rfl⟩, lowered.symm⟩
        | none =>
          simp only [hm, Option.map_none] at lowered
          cases hcb : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf segs.val
              (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) with
          | none => simp [hcb] at lowered
          | some pr =>
            obtain ⟨bsSegs, ops⟩ := pr
            simp only [hcb, Option.bind_some, Option.pure_def, Option.some.injEq] at lowered
            exact ⟨bsSegs, ops, .inr rfl, lowered.symm⟩
      obtain ⟨bsSegs, ops, hcb, erw'⟩ := hcb_extract
      have hmapM : segs.val.mapM (fun seg => match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment seg with
          | some op => some op
          | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment seg) = some bsSegs := by
        rcases hcb with ⟨hm, -⟩ | hcb
        · have haux : ∀ (ss : List BeamcCore.Opt.ssa.BsSegment) bs,
              ss.mapM BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment = some bs →
              ss.mapM (fun seg => match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment seg with
                | some op => some op
                | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment seg) = some bs := by
            intro ss
            induction ss with
            | nil => intro bs h; exact h
            | cons s tl ih =>
              intro bs h
              rw [List.mapM_cons] at h ⊢
              cases hcs : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s with
              | none => simp [hcs] at h
              | some op =>
                have hutf : BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment s = none := by
                  cases hsk : s.kind <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment,
                    BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment, hsk] at hcs ⊢
                simp only [hcs, hutf, Option.bind_some] at h ⊢
                cases htl : tl.mapM BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment with
                | none => simp [htl] at h
                | some bs' =>
                  simp only [hcs, htl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                  subst h
                  simp [ih bs' htl]
          exact haux segs.val bsSegs hm
        · have haux : ∀ (ss : List BeamcCore.Opt.ssa.BsSegment) (xs : List FullSsa.Operand) bs ops,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf ss xs = some (bs, ops) →
              ss.mapM (fun seg => match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment seg with
                | some op => some op
                | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment seg) = some bs := by
            intro ss
            induction ss with
            | nil =>
              intro xs bs ops h
              cases xs <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf] at h
              rcases h with ⟨rfl, rfl⟩; rfl
            | cons s tl ih =>
              intro xs bs ops h
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf at h
              dsimp only at h
              cases hsk : s.kind <;> rw [hsk] at h
              case String =>
                cases hcs : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s with
                | none => simp [hcs] at h
                | some op =>
                  simp only [hcs, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
                  cases htl : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf tl xs with
                  | none => simp [htl] at h
                  | some pr =>
                    simp only [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hutf : BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment s = none := by
                      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment, hsk]
                    simp [List.mapM_cons, hutf, hcs, ih _ _ _ htl]
              all_goals
                cases xs with
                | nil => simp at h
                | cons v xs1 =>
                  cases xs1 with
                  | nil => simp at h
                  | cons sz xs2 =>
                    simp only [Option.bind_eq_bind] at h
                    cases hutf : BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment s with
                    | some op =>
                      simp only [hutf, Option.bind_some] at h
                      cases htl : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf tl xs2 with
                      | none => simp [htl] at h
                      | some pr =>
                        simp only [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp [List.mapM_cons, hutf, ih _ _ _ htl]
                    | none =>
                      simp only [hutf] at h
                      cases hcs : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s with
                      | none => simp [hcs] at h
                      | some op =>
                        simp only [hcs, Option.map_some, Option.bind_some] at h
                        cases htl : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf tl xs2 with
                        | none => simp [htl] at h
                        | some pr =>
                          simp only [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          simp [List.mapM_cons, hutf, hcs, ih _ _ _ htl]
          exact haux segs.val _ bsSegs ops hcb
      obtain ⟨j, hj, str, main⟩ := C.bsCreateBinPayload u segs bsSegs hpk hmapM
      obtain ⟨ms, lr, hm, henv⟩ := line j hj str
      rw [hm] at henv
      have hpay := main ms lr henv
      rw [← hm] at hpay
      have hstep : FullSsa.step (P.X g).runtime (P.X g).code σ1 =
          FullSsa.execPrim (P.X g).runtime σ1 ⟨.bsCreateBin bsSegs, ops,
            ds.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry), none⟩ := by
        rw [step_at (by rw [Q.md, Q.pc]; exact hcode kb rw' hrw), erw']; rfl
      obtain ⟨args, hargs⟩ : ∃ args, ops.mapM (FullSsa.Operand.read σ1.frame.regs) = some args := by
        cases h : ops.mapM (FullSsa.Operand.read σ1.frame.regs) with
        | some args => exact ⟨args, rfl⟩
        | none =>
          refine absurd ?_ (safeFrom_now safe)
          rw [hstep]; simp [FullSsa.execPrim, h]
      have hxr : us.val.length ≤ abiReal.xRegs := by
        obtain ⟨ar1, hxw, -⟩ := B.words
        have hn16 : n1.val ≤ 16 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw).2.1
        have hx := S.call.xr
        omega
      have hn_le_xMax : (P.arch.arg (τ.st n).m 2).toNat ≤ abiReal.xMax := by
        have hcnt' : (P.arch.arg (τ.st n).m 2).toNat = cnt.val := by rw [count]; rfl
        have := abiReal.xRegs_le
        omega
      have harity_eq : BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity segs.val = MachEv.bsCreateBinArity bsSegs := by
        have haux : ∀ (ss : List BeamcCore.Opt.ssa.BsSegment) bs,
            ss.mapM (fun seg => match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment seg with
              | some op => some op
              | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment seg) = some bs →
            BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity ss = MachEv.bsCreateBinArity bs := by
          intro ss
          induction ss with
          | nil => intro bs h; simp at h; subst h; rfl
          | cons s tl ih =>
            intro bs h
            rw [List.mapM_cons] at h
            cases hop : (match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment s with
              | some op => some op
              | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s) with
            | none => simp [hop] at h
            | some op =>
              simp only [hop, Option.bind_eq_bind, Option.bind_some] at h
              cases htl : tl.mapM (fun seg => match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment seg with
                | some op => some op
                | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment seg) with
              | none => simp [htl] at h
              | some bs' =>
                simp only [hop, htl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                subst h
                have hrec := ih bs' htl
                cases hsk : s.kind
                case String =>
                  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment,
                    BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment, hsk] at hop
                  split at hop
                  · cases hop; simpa [BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity,
                      MachEv.bsCreateBinArity, hsk] using hrec
                  · cases hop
                all_goals
                  simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment,
                    BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment, hsk] at hop
                  cases hop
                  simp [BeamcProofs.SsaSym.Ext.bsCreateBinSsaArity, MachEv.bsCreateBinArity, hsk, hrec]
        exact haux segs.val bsSegs hmapM
      have hus_arity : us.val.length = MachEv.bsCreateBinArity bsSegs := hssa_len.trans harity_eq
      have hpair : MachEv.bsCreateBinXArgs P.arch abiReal P.prog (τ.st n) bsSegs 0 args := by
        have hword : ∀ (j : Nat) (u : BeamcCore.Opt.ssa.ValId) (v : FullVal),
            us.val[j]? = some u →
            FullSsa.Operand.read σ1.frame.regs
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry u) = some v →
            FullRepr (heapView P.arch P.prog (τ.st n)) (MachEv.ctxWord abiReal (τ.st n) (.xReg j)) v := by
          intro j u v hu hx
          obtain ⟨y', w1, -, f'⟩ := Q.wordAt ty j u v hu hx
          have hnr : ¬ BeamcProofs.SsaSym.Ext.RawId (P.X g).f u :=
            Q.raw.row sb (List.mem_of_getElem? Q.hb) _ (List.mem_of_getElem? Q.hk)
              (by intro _ _ _ h; cases h) u (by simpa [BeamcProofs.SsaSym.Ext.symOperands,
                BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands] using List.mem_of_getElem? hu)
          obtain rfl := w1 hnr
          have hju : j < us.val.length := (List.getElem?_eq_some_iff.mp hu).1
          obtain ⟨eA, eP, -⟩ := S.shared g hg
          rw [eA, eP, MachEv.xWord_lt (i := j) (by omega)] at f'
          exact f'
        rcases hcb with ⟨hm, rfl⟩ | hcb
        · have haux : ∀ (ss : List BeamcCore.Opt.ssa.BsSegment) (bs : List BeamcProofs.Spec.BinSegment)
              (xs : List BeamcCore.Opt.ssa.ValId) (vs : List FullVal) (off : Nat),
              ss.mapM BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment = some bs →
              (xs.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM
                (FullSsa.Operand.read σ1.frame.regs) = some vs →
              xs.length = MachEv.bsCreateBinArity bs →
              (∀ j u, xs[j]? = some u → us.val[off + j]? = some u) →
              MachEv.bsCreateBinXArgs P.arch abiReal P.prog (τ.st n) bs off vs := by
            intro ss
            induction ss with
            | nil =>
              intro bs xs vs off h hr hlen _
              simp at h; subst h
              cases xs with
              | nil => simp at hr; subst hr; trivial
              | cons _ _ => simp [MachEv.bsCreateBinArity] at hlen
            | cons s tl ih =>
              intro bs xs vs off h hr hlen hsub
              rw [List.mapM_cons] at h
              cases hcs : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s with
              | none => simp [hcs] at h
              | some op =>
                simp only [hcs, Option.bind_some] at h
                cases htl : tl.mapM BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment with
                | none => simp [htl] at h
                | some bs' =>
                  simp only [hcs, htl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                  subst h
                  cases hsk : s.kind
                  case String =>
                    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment, hsk] at hcs
                    split at hcs <;> cases hcs
                    exact ih bs' xs vs off htl hr hlen hsub
                  case Utf8 | Utf16 | Utf32 =>
                    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment, hsk] at hcs
                  all_goals
                    have hop_cs : (∃ su en, op = .integer su en) ∨ (∃ su, op = .bits su) ∨
                        (∃ su en, op = .float su en) := by
                      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment, hsk] at hcs
                      first
                      | exact .inl ⟨_, _, hcs.symm⟩
                      | exact .inr (.inr ⟨_, _, hcs.symm⟩)
                      | exact .inr (.inl ⟨_, hcs.symm⟩)
                    have hlen_step : xs.length = 2 + MachEv.bsCreateBinArity bs' := by
                      rcases hop_cs with ⟨su, en, rfl⟩ | ⟨su, rfl⟩ | ⟨su, en, rfl⟩ <;>
                        simpa [MachEv.bsCreateBinArity] using hlen
                    cases xs with
                    | nil => simp at hlen_step
                    | cons u1 xs1 =>
                      cases xs1 with
                      | nil => simp at hlen_step; omega
                      | cons u2 xs2 =>
                        simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind] at hr
                        cases h1 : FullSsa.Operand.read σ1.frame.regs
                            (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry u1) with
                        | none => simp [h1] at hr
                        | some v1 =>
                          simp only [h1, Option.bind_some] at hr
                          cases h2 : FullSsa.Operand.read σ1.frame.regs
                              (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry u2) with
                          | none => simp [h2] at hr
                          | some v2 =>
                            simp only [h2, Option.bind_some] at hr
                            cases h3 : (xs2.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM
                                (FullSsa.Operand.read σ1.frame.regs) with
                            | none => simp [h3] at hr
                            | some vs' =>
                              simp only [h3, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
                              subst hr
                              have hsub' : ∀ j u, xs2[j]? = some u → us.val[off + 2 + j]? = some u := by
                                intro j u hj
                                have := hsub (j + 2) u (by simpa using hj)
                                rwa [show off + (j + 2) = off + 2 + j by omega] at this
                              have hargs' := ih bs' xs2 vs' (off + 2) htl h3 (by simp at hlen_step; omega) hsub'
                              have hw1 := hword off u1 v1 (by simpa using hsub 0 u1 rfl) h1
                              have hw2 := hword (off + 1) u2 v2 (by simpa using hsub 1 u2 rfl) h2
                              rcases hop_cs with ⟨su, en, rfl⟩ | ⟨su, rfl⟩ | ⟨su, en, rfl⟩ <;> exact ⟨hw1, hw2, hargs'⟩
          exact haux segs.val bsSegs us.val args 0 hm hargs hus_arity (fun j u h => by simpa using h)
        · have haux : ∀ (ss : List BeamcCore.Opt.ssa.BsSegment) (xs : List BeamcCore.Opt.ssa.ValId)
              (bs : List BeamcProofs.Spec.BinSegment) (ops1 : List FullSsa.Operand) (vs : List FullVal) (off : Nat),
              BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf ss
                (xs.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) = some (bs, ops1) →
              ops1.mapM (FullSsa.Operand.read σ1.frame.regs) = some vs →
              (∀ j u, xs[j]? = some u → us.val[off + j]? = some u) →
              MachEv.bsCreateBinXArgs P.arch abiReal P.prog (τ.st n) bs off vs := by
            intro ss
            induction ss with
            | nil =>
              intro xs bs ops1 vs off h hr _
              cases xs with
              | nil =>
                simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf] at h
                rcases h with ⟨rfl, rfl⟩
                simp at hr; subst hr
                trivial
              | cons _ _ =>
                simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf] at h
            | cons s tl ih =>
              intro xs bs ops1 vs off h hr hsub
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf at h
              dsimp only at h
              cases hsk : s.kind <;> rw [hsk] at h
              case String =>
                cases hcs : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s with
                | none => simp [hcs] at h
                | some op =>
                  simp only [hcs, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
                  cases htl : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf tl
                      (xs.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) with
                  | none => simp [htl] at h
                  | some pr =>
                    obtain ⟨bs', ops'⟩ := pr
                    simp only [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp only [List.nil_append] at hr
                    have hop_str : ∃ bytes, op = .string bytes := by
                      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment at hcs
                      rw [hsk] at hcs
                      dsimp only at hcs
                      split at hcs
                      · exact ⟨_, (Option.some.inj hcs).symm⟩
                      · cases hcs
                    obtain ⟨bytes, rfl⟩ := hop_str
                    exact ih xs bs' ops' vs off htl hr hsub
              all_goals
                cases xs with
                | nil => simp at h
                | cons u1 xs1 =>
                  cases xs1 with
                  | nil => simp at h
                  | cons u2 xs2 =>
                    simp only [List.map_cons, Option.bind_eq_bind] at h
                    cases hutf : BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment s with
                    | some op =>
                      simp only [hutf, Option.bind_some] at h
                      cases htl : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf tl
                          (xs2.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) with
                      | none => simp [htl] at h
                      | some pr =>
                        obtain ⟨bs', ops'⟩ := pr
                        simp only [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp only [List.singleton_append, List.mapM_cons, Option.bind_eq_bind] at hr
                        cases h1 : FullSsa.Operand.read σ1.frame.regs
                            (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry u1) with
                        | none => simp [h1] at hr
                        | some v1 =>
                          simp only [h1, Option.bind_some] at hr
                          cases h2 : ops'.mapM (FullSsa.Operand.read σ1.frame.regs) with
                          | none => simp [h2] at hr
                          | some vs' =>
                            simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
                            subst hr
                            have hsub' : ∀ j u, xs2[j]? = some u → us.val[off + 2 + j]? = some u := by
                              intro j u hj
                              have := hsub (j + 2) u (by simpa using hj)
                              rwa [show off + (j + 2) = off + 2 + j by omega] at this
                            have hargs' := ih xs2 bs' ops' vs' (off + 2) htl h2 hsub'
                            have hw1 := hword off u1 v1 (by simpa using hsub 0 u1 rfl) h1
                            have hop_utf : op = .utf8 ∨ (∃ en, op = .utf16 en) ∨ (∃ en, op = .utf32 en) := by
                              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment at hutf
                              rw [hsk] at hutf
                              simp at hutf
                              (try first
                                | exact .inl hutf.symm
                                | exact .inr (.inl ⟨_, hutf.symm⟩)
                                | exact .inr (.inr ⟨_, hutf.symm⟩))
                            rcases hop_utf with rfl | ⟨en, rfl⟩ | ⟨en, rfl⟩ <;> exact ⟨hw1, hargs'⟩
                    | none =>
                      simp only [hutf] at h
                      cases hcs : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment s with
                      | none => simp [hcs] at h
                      | some op =>
                        simp only [hcs, Option.map_some, Option.bind_some] at h
                        cases htl : BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinWithUtf tl
                            (xs2.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)) with
                        | none => simp [htl] at h
                        | some pr =>
                          obtain ⟨bs', ops'⟩ := pr
                          simp only [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          simp only [List.cons_append, List.nil_append, List.mapM_cons, Option.bind_eq_bind] at hr
                          cases h1 : FullSsa.Operand.read σ1.frame.regs
                              (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry u1) with
                          | none => simp [h1] at hr
                          | some v1 =>
                            simp only [h1, Option.bind_some] at hr
                            cases h2 : FullSsa.Operand.read σ1.frame.regs
                                (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry u2) with
                            | none => simp [h2] at hr
                            | some v2 =>
                              simp only [h2, Option.bind_some] at hr
                              cases h3 : ops'.mapM (FullSsa.Operand.read σ1.frame.regs) with
                              | none => simp [h3] at hr
                              | some vs' =>
                                simp only [h3, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
                                subst hr
                                have hsub' : ∀ j u, xs2[j]? = some u → us.val[off + 2 + j]? = some u := by
                                  intro j u hj
                                  have := hsub (j + 2) u (by simpa using hj)
                                  rwa [show off + (j + 2) = off + 2 + j by omega] at this
                                have hargs' := ih xs2 bs' ops' vs' (off + 2) htl h3 hsub'
                                have hw1 := hword off u1 v1 (by simpa using hsub 0 u1 rfl) h1
                                have hw2 := hword (off + 1) u2 v2 (by simpa using hsub 1 u2 rfl) h2
                                have hop_cs : (∃ su en, op = .integer su en) ∨ (∃ su, op = .bits su) ∨
                                    (∃ su en, op = .float su en) := by
                                  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment at hcs
                                  rw [hsk] at hcs
                                  simp at hcs
                                  (try first
                                    | exact .inl ⟨_, _, hcs.symm⟩
                                    | exact .inr (.inr ⟨_, _, hcs.symm⟩)
                                    | exact .inr (.inl ⟨_, hcs.symm⟩))
                                rcases hop_cs with ⟨su, en, rfl⟩ | ⟨su, rfl⟩ | ⟨su, en, rfl⟩ <;> exact ⟨hw1, hw2, hargs'⟩
          exact haux segs.val us.val bsSegs ops args 0 hcb hargs (fun j u h => by simpa using h)
      have hcnt' : (P.arch.arg (τ.st n).m 2).toNat = cnt.val := by rw [count]; rfl
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (.inl
        ⟨named, hn_le_xMax, bsSegs, args, hpay, ?_, hpair⟩)))))))))
      omega
  · -- map primitives (8 / 11 / 12 / 13)
    obtain ⟨r1, hr1, hdesc⟩ := B.desc
    obtain ⟨r2, cnt, hr2, hcnt, hcnt_cond⟩ := B.count
    obtain ⟨ar1, hxw, -⟩ := B.words
    have hn_le_xRegs : n1.val ≤ abiReal.xRegs := by
      have hle := xreg_words_ok_le hxw
      have hctx : abi.CTX_X_REG_COUNT.val = abiReal.xRegs := by unfold abi.CTX_X_REG_COUNT abiReal; rfl
      omega
    have hn_le_xMax : n1.val ≤ abiReal.xMax := le_trans hn_le_xRegs abiReal.xRegs_le
    have C := PO g hg ci m cl hC k hcop code key r1 hr1 hdesc
    have line : ∀ j, j < cl.pos.val → Straight (P.W g).mf.ops.val j cl.pos.val →
        ∃ ms : Nat → MState, LineRun (P.W g).mf.ops.val ms j cl.pos.val ∧ (τ.st n).m = ms cl.pos.val ∧
          (τ.st n).m.env = P.prog.consts g := fun j hj str =>
      BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
        (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hf F.code hp hj.le str
        (fun l h => by
          rw [cl.atOp, hcop] at h
          cases h)
        (fun cal h => by
          rw [hf, hp] at hc
          obtain rfl := Option.some.inj (hc.symm.trans h)
          rw [next]
          exact fun e => by cases e)
    have named : P.prog.primOf (P.arch.arg (τ.st n).m 1).toNat = some code.val := by
      obtain ⟨j, hj, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := line j hj str
      rw [hm] at henv ⊢
      exact main ms lr henv
    have count : (P.arch.arg (τ.st n).m 2).toNat = cnt.val := by
      obtain ⟨j, hj, str, main⟩ := C.count r2 cnt hr2 hcnt
      obtain ⟨ms, lr, hm, -⟩ := line j hj str
      rw [hm]
      rw [main ms lr]
      rfl
    have hpop : pop = .HasMapFields ∨ pop = .MapGetElements ∨ pop = .MapPutAssoc ∨ pop = .MapPutExact := by
      rcases hmap with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    obtain ⟨allTy, hodd⟩ := hmo
    obtain ⟨vs, reads, hne⟩ := mapPrim_safe_args Q safe hpop
    have hlen_vs : vs.length = n1.val := by
      rw [(BeamcProofs.CertCheck.SameArgs.reads_at reads).1, len]
    have hxargs_ex : ∃ ys, MachEv.xArgsRepr P.arch abiReal P.prog (τ.st n) n1.val ys := by
      obtain ⟨eA, eP, -⟩ := S.shared g hg
      have hall : ∀ (j : Nat), j < n1.val → ∃ y,
          FullRepr (heapView P.arch P.prog (τ.st n)) (MachEv.ctxWord abiReal (τ.st n) (.xReg j)) y := by
        intro j hj
        have hj_us : j < us.val.length := by omega
        have hj_vs : j < vs.length := by omega
        obtain ⟨y, -, -, hf⟩ := Q.words vs allTy reads j us.val[j] vs[j]
          (List.getElem?_eq_getElem hj_us) (List.getElem?_eq_getElem hj_vs)
        rw [eA, eP, MachEv.xWord_lt (i := j) (by omega)] at hf
        exact ⟨y, hf⟩
      refine ⟨(List.range n1.val).map (fun j =>
        if h : j < n1.val then Classical.choose (hall j h) else .nil), ?_⟩
      unfold MachEv.xArgsRepr MachEv.ArgsRepr
      refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj1 hj2 => ?_⟩
      have hj : j < n1.val := by simpa using hj1
      have hspec := Classical.choose_spec (hall j hj)
      simpa [hj] using hspec
    obtain ⟨ys, hxargs⟩ := hxargs_ex
    rw [← x86, sem]
    rcases hmap with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hge2, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · -- HasMapFields (8)
      simp only [show (8#u32 : U32) = 11#u32 ↔ False by decide, ↓reduceIte] at hcnt_cond
      have hn1 : n1.val = cnt.val := by
        rw [hcnt_cond.2]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have hge1 : 1 ≤ n1.val := by
        have := hne (.inl rfl)
        cases hvs : vs with
        | nil => exact absurd hvs this
        | cons _ _ => rw [hvs] at hlen_vs; simp at hlen_vs; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨named, by rw [count, ← hn1]; exact ⟨hge1, hn_le_xMax, ys, hxargs⟩⟩)))
    · -- MapGetElements (11)
      simp only [↓reduceIte] at hcnt_cond
      have hmod : (P.arch.arg (τ.st n).m 2).toNat % MachEv.primBranchOnlyFlag = n1.val := by
        rw [count]
        simpa [MachEv.primBranchOnlyFlag] using hcnt_cond.1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨named, by rw [hmod]; exact ⟨hcnt_cond.2.1, hn_le_xMax, ys, hxargs⟩⟩))))
    · -- MapPutAssoc (12)
      simp only [show (12#u32 : U32) = 11#u32 ↔ False by decide, ↓reduceIte] at hcnt_cond
      have hn1 : n1.val = cnt.val := by
        rw [hcnt_cond.2]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have ho : n1.val % 2 = 1 := by rw [← len]; exact hodd (.inl rfl)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨named, by rw [count, ← hn1]; exact ⟨by omega, hn_le_xMax, ho, ys, hxargs⟩⟩)))))
    · -- MapPutExact (13)
      simp only [show (13#u32 : U32) = 11#u32 ↔ False by decide, ↓reduceIte] at hcnt_cond
      have hn1 : n1.val = cnt.val := by
        rw [hcnt_cond.2]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have ho : n1.val % 2 = 1 := by rw [← len]; exact hodd (.inr rfl)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨named, by rw [count, ← hn1]; exact ⟨by omega, hn_le_xMax, ho, ys, hxargs⟩⟩))))))
  · -- query primitive (`IsFunctionArity`, 2)
    obtain ⟨r1', hr1', hdesc'⟩ := B.desc
    obtain ⟨r2, cnt, hr2, hcnt, small, en⟩ := B.count
    have C := PO g hg ci m cl hC k hcop (2#u32) key r1' hr1' hdesc'
    have line : ∀ j, j < cl.pos.val → Straight (P.W g).mf.ops.val j cl.pos.val →
        ∃ ms : Nat → MState, LineRun (P.W g).mf.ops.val ms j cl.pos.val ∧ (τ.st n).m = ms cl.pos.val ∧
          (τ.st n).m.env = P.prog.consts g := fun j hj str =>
      BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
        (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hf F.code hp hj.le str
        (fun l h => by
          rw [cl.atOp, hcop] at h
          cases h)
        (fun cal h => by
          rw [hf, hp] at hc
          obtain rfl := Option.some.inj (hc.symm.trans h)
          rw [next]
          exact fun e => by cases e)
    have named : P.prog.primOf (P.arch.arg (τ.st n).m 1).toNat = some MachEv.primIsFunctionArity := by
      obtain ⟨j, hj, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := line j hj str
      rw [hm] at henv ⊢
      exact main ms lr henv
    have count : P.arch.arg (τ.st n).m 2 = 2 := by
      obtain ⟨j, hj, str, main⟩ := C.count r2 cnt hr2 hcnt
      obtain ⟨ms, lr, hm, -⟩ := line j hj str
      rw [hm, main ms lr]
      apply BitVec.eq_of_toNat_eq
      change cnt.val = 2
      have h1 : n1.val = cnt.val := by
        rw [en]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have h2 : n1.val = 2 := by rw [B.two]; rfl
      omega
    rw [MachEv.xWord_lt (i := 0) (show 0 < abiReal.xRegs by unfold abiReal; decide)] at hfv
    rw [MachEv.xWord_lt (i := 1) (show 1 < abiReal.xRegs by unfold abiReal; decide)] at hav
    rw [← x86, sem]
    exact Or.inr (Or.inr (Or.inl ⟨named, count, fv, av, hfv, hav⟩))
  · -- query primitive (`NifStart`, 49)
    obtain ⟨r1', hr1', hdesc'⟩ := B.desc
    obtain ⟨r2, cnt, hr2, hcnt, small, en⟩ := B.count
    have C := PO g hg ci m cl hC k hcop (49#u32) key r1' hr1' hdesc'
    have line : ∀ j, j < cl.pos.val → Straight (P.W g).mf.ops.val j cl.pos.val →
        ∃ ms : Nat → MState, LineRun (P.W g).mf.ops.val ms j cl.pos.val ∧ (τ.st n).m = ms cl.pos.val ∧
          (τ.st n).m.env = P.prog.consts g := fun j hj str =>
      BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
        (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hf F.code hp hj.le str
        (fun l h => by
          rw [cl.atOp, hcop] at h
          cases h)
        (fun cal h => by
          rw [hf, hp] at hc
          obtain rfl := Option.some.inj (hc.symm.trans h)
          rw [next]
          exact fun e => by cases e)
    have named : P.prog.primOf (P.arch.arg (τ.st n).m 1).toNat = some MachEv.primNifStart := by
      obtain ⟨j, hj, str, main⟩ := C.desc
      obtain ⟨ms, lr, hm, henv⟩ := line j hj str
      rw [hm] at henv ⊢
      exact main ms lr henv
    have count : P.arch.arg (τ.st n).m 2 = 3 := by
      obtain ⟨j, hj, str, main⟩ := C.count r2 cnt hr2 hcnt
      obtain ⟨ms, lr, hm, -⟩ := line j hj str
      rw [hm, main ms lr]
      apply BitVec.eq_of_toNat_eq
      change cnt.val = 3
      have h1 : n1.val = cnt.val := by
        rw [en]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have h2 : n1.val = 3 := by rw [B.three]; rfl
      omega
    rw [MachEv.xWord_lt (i := 0) (show 0 < abiReal.xRegs by unfold abiReal; decide)] at hmv
    rw [MachEv.xWord_lt (i := 1) (show 1 < abiReal.xRegs by unfold abiReal; decide)] at hfv
    rw [MachEv.xWord_lt (i := 2) (show 2 < abiReal.xRegs by unfold abiReal; decide)] at hav
    rw [← x86, sem]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨named, count, mv, fv, av, hmv, hfv, hav⟩))))))))

end BeamcProofs.RouteB.Checker.PrimPreRun
