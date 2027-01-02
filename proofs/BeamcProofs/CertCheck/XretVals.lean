import BeamcProofs.CertCheck.CallReturned
import BeamcProofs.CertCheck.CutHopTgt
import BeamcProofs.CertCheck.RetVals
import BeamcProofs.CertCheck.TailFirst

/-!
# The values at a tail resolver's exit (CUT-P-ENDS; LV)

A resolver's call the producer reads as a tail call (`TailRes`) ends its segment with a `Return` of the
return register, read with the frame popped (`xret_end_at`); the machine is at the call's `TailJmpInd` (`xret_at`). The
walk reads the resolver's result in that register, where the machine still has it in `x_regs[0]` (`CutInv.seen`). So the
values the source returns there are the ones `x_regs[0]`'s word represents (`xret_vals`, by `RetVals.exit_vals`), and
that word is what the jump to `beamc_xret` hands the caller. The consumer is `StepW`'s `.ret` clause (`XretClause`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.XretVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.RetVals
open BeamcProofs.CertCheck.RetWords
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.SsaSym (Env EnvTyped WfTyped Sigs)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (ResVia Quiet ProcKeep)
open BeamcProofs.Spec FullMachine

variable {World : Type} {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
  {σt : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
  {cl : Call W.mf W.sigs W.atoms}

/-- **The machine at a tail resolver's `End`**: at the call's `TailJmpInd`, the frame popped. -/
theorem xret_at (hT : TgtPc X W pin ci σt y) (hc : W.C ci y.2.2.1.step.val = some cl) (tl : TailRes W cl)
    (last : y.2.2.1.step.val = cl.pB.steps.val.length + 2) :
    σt.m.pc = cl.pos.val + 4 ∧ σt.m.regs cl.pB.ri.ctx.val = pin.ctx ∧
      σt.m.regs cl.pB.ri.sp.val = @HAdd.hAdd (BitVec 64) (BitVec 64) (BitVec 64) _ pin.sp (0#i64).bv := by
  obtain ⟨-, -, c1, d, -, -, hc1, pos, hctx, hsp, -⟩ := hT
  rw [hc] at hc1
  cases hc1
  rcases pos with ⟨-, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h1, h2⟩⟩ | ⟨⟨-, ⟨_, _, hj⟩, -⟩ | ⟨-, ⟨_, _, hj⟩, -⟩, -⟩
  · have := h tl
    omega
  · omega
  · obtain rfl : d = 0#i64 := IScalar.eq_of_val_eq (by simpa using h2)
    exact ⟨h1, hctx, hsp⟩
  · exact absurd hj (tl.2.1.ne_jcc _ _)
  · exact absurd hj (tl.2.1.ne_jcc _ _)

/-- **At a tail resolver's `End` the walk ends in the `Return` of the return register**, read at offset 0. -/
theorem xret_end_at {arms : Slice U32} {arE : BeamcCore.Opt.ssa_sym.sym.Arena} {stE : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {stp : U32} {e : opt_verify.seg.SegEnd} (hs : ci.val < X.segs.val.length)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (hc : W.C ci y.2.2.1.step.val = some cl) (tl : TailRes W cl)
    (last : y.2.2.1.step.val = cl.pB.steps.val.length + 2) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val] arms y (arE, stE, cur, .End stp e, false)) {r : U8}
    (hr : cl.pB.ri.rets.val[0]? = some r) (nctx : r ≠ cl.pB.ri.ctx) (nsp : r ≠ cl.pB.ri.sp) :
    ∃ xs vals : alloc.vec.Vec U32, e = .Return vals ∧
      (∀ j (hj : j < xs.val.length), LocRun cl.pB [r] 0#i64 cl.arA j xs.val[j]) ∧ Grows cl.arA W.arF ∧
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (vals, arE, stE) ∧
      ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE := by
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy last ⊢
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, ⟨a, ha, -⟩, e0, hend, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.body_end hi rfl
  obtain ⟨hdone, hop⟩ := tailCall_of_tailRes tl
  have heq := cl.eq
  rw [hdone] at heq
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, vs, r8, nd, v, _, _, e1, _, _, _, _, ar4, -, -, -, hr0, -, -, -, hnd, hint, hvs,
    -, -, hev, -, -, -, -, hends⟩ := BeamcProofs.RouteB.E2.one_op_tailRes hop heq
  rw [hr] at hr0
  cases hr0
  have hij : e1 = cury.step := UScalar.eq_of_val_eq (hev.trans last.symm)
  subst hij
  have he := BeamcProofs.CertCheck.SegEnds.end_of_call_mem en hc (j := cury.step) (e := .Return vs)
    (by rw [hends]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have h0 := Result.ok_injective (hend.symm.trans he)
  cases h0
  obtain ⟨vals, h1, h2, h3⟩ := resolveEnd_return hres
  have gr : Grows cl.arA W.arF := by
    obtain ⟨c1, hc1, o, -⟩ := I.get cury.step.val a ha
    rw [hc] at hc1
    cases hc1
    cases o with
    | stepped hr' _ _ _ => rw [hdone] at hr'; cases hr'
    | inCall _ _ _ pre => exact pre
  refine ⟨vs, vals, h1, fun j hj => ?_, gr, h2, h3⟩
  have hl : vs.val.length = 1 := by rw [hvs]; rfl
  obtain rfl : j = 0 := by omega
  have hv0 : vs.val[0] = v := by simp [hvs]
  rw [hv0]
  refine .inl ⟨Nat.zero_lt_one, ar4, cl.arA, ?_, BeamcProofs.CertCheck.AddSound.grows_refl _⟩
  show mach_verify.segprod.reg cl.pB ar4 r 0#i64 = ok (v, cl.arA)
  unfold mach_verify.segprod.reg
  rw [if_neg nctx, if_neg nsp]
  simp only [lift, bind_ok, hnd]
  exact hint

/-- **At a tail resolver's exit the source returns the values that the word the walk reads there represents**
(`tailResult`). `rets0`: the producer's first return register is the architecture's and none of its pinned ones; `one`:
at most one result (`RetChain`); `pre`: the walk's arena extends the producer's (ON-ARM). -/
theorem xret_vals {c : Nat} {pi : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32} {e : opt_verify.seg.SegEnd} (R : Reads)
    (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (hy : y.2.2.2.2 = true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val) (hT : TgtPc X W pin ci σt y)
    (hc : W.C ci y.2.2.1.step.val = some cl) (tl : TailRes W cl)
    (last : y.2.2.1.step.val = cl.pB.steps.val.length + 2)
    (rets0 : ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = X.arch.retReg ∧ r ≠ cl.pB.ri.ctx ∧ r ≠ cl.pB.ri.sp)
    {sigs : Sigs} (wf : WfTyped sigs X.f) (one : X.f.ret_types.val.length ≤ 1)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace) (vs : List FullVal),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧
      FullSsa.step X.runtime X.code σ1 = returnValues σ1 vs ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      List.Forall₂ (fun t v => BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) t
        (tailResult X σt) v) X.f.ret_types.val vs ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨r, hr, hr', nctx, nsp⟩ := rets0
  obtain ⟨xs, vals, rfl, runs, gr, hres, nn⟩ := xret_end_at hsg I en hc tl last hy hi hr nctx nsp
  obtain ⟨-, hctx, hsp⟩ := xret_at hT hc tl last
  refine exit_vals R gcG hA ht hpc hsg hi hb nl fa lk lf stat hreg hret al8 hnc
    (fun arS0 st4 psS0 ρ preY er fa0 ec h0 => ?_) wf one csrs
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy) fa).1
  have ne : ∀ {q : U8}, r ≠ q → q.val ≠ X.arch.retReg := fun h e =>
    h (UScalar.eq_of_val_eq (hr'.trans e.symm))
  obtain ⟨-, regs⟩ := end_regs R runs gr hres nn ia no (pre.trans preY) er fa0 ec
    ((seen_reg (ne nctx)).trans hctx) ((seen_reg (ne nsp)).trans hsp)
  rw [regs 0 h0 Nat.zero_lt_one]
  show (seen X W ci σt y).m.regs r.val = _
  rw [hr']
  exact seen_tailRet hc tl (by omega)

end BeamcProofs.CertCheck.XretVals
