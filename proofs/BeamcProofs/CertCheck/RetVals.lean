import BeamcProofs.CertCheck.CsrWords
import BeamcProofs.CertCheck.RetAt
import BeamcProofs.SsaSym.Typed

/-!
# The values at a path's `Ret` (CUT-P-ENDS; LV)

Where the machine stands at a `Ret` with the source in the function (no tail BIF waits), the source runs silently to its
`Return` and gives back values that the machine's return register represents, each in the lane of the function's result
type (`ret_vals`): the walk's end is the `Return` of the register's word (`RetAt.ret_end_at`, `end_regs`), `exit_ok`
compared it with the source's node (`PathWords.path_exit`), and the node's lane is the operand's type, which
`check_function` made the function's result type (`WfTyped`). At most one value: a call has at most one destination
(`CutWhole.ResTys`, `RetChain`). `exit_vals` is the part a tail resolver's exit shares (`XretVals`). The consumer is
`StepW`'s `.ret` clause (`RetRepr`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RetVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.RetWords
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.ExitWords (WordsRepr ExitMatch)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym (Env EnvTyped denote TyIs WfTyped Sigs)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet absTermSym ProcKeep)
open BeamcProofs.Spec FullMachine

/-- **The words represent typed values**: `words` are the target's, `ss` the source's nodes, of the operands `us`. -/
theorem repr_typed {f : BeamcCore.Opt.ssa.SsaFunction} {Es : Env} {arT arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ρ : Nat → BitVec 64} {hv : BeamcProofs.Sim.HeapView} {us : List BeamcCore.Opt.ssa.ValId} {ss words : List U32}
    {ts : List BeamcCore.Opt.ssa.ValType} {vs : List FullVal}
    (ty : NodesTyped f Es (absArena arT) us (ss.map (·.val))) (tys : List.Forall₂ (TyIs f) us ts)
    (den : List.Forall₂ (fun s v => denote (absArena arT) Es s = some v) (ss.map (·.val)) vs)
    (le : absArena arT <+: absArena arF) (wr : WordsRepr Es arF ρ hv ss words) :
    words.length = ts.length ∧ vs.length = ts.length ∧
      ∀ j (h1 : j < ts.length) (h2 : j < words.length) (h3 : j < vs.length),
        BeamcProofs.Sim.LaneRepr hv ts[j] (ρ words[j].val) vs[j] := by
  obtain ⟨l1, t1⟩ := List.forall₂_iff_get.mp ty
  obtain ⟨l2, t2⟩ := List.forall₂_iff_get.mp tys
  obtain ⟨l3, t3⟩ := List.forall₂_iff_get.mp den
  rw [List.length_map] at l1 l3
  have l4 := wr.1
  refine ⟨by omega, by omega, fun j h1 h2 h3 => ?_⟩
  have hs : j < ss.length := by omega
  have hu : j < us.length := by omega
  have d := t3 j (by rw [List.length_map]; exact hs) h3
  have v := t1 j hu (by rw [List.length_map]; exact hs) _ _ (t2 j hu h1) d
  simp only [List.get_eq_getElem, List.getElem_map] at d v
  have r := wr.2 j hs h2 _ ((BeamcProofs.SsaSym.denote_prefix Es le _ (BeamcProofs.SsaSym.Ext.denote_lt d)).trans d)
  rw [v.1] at r
  exact r

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}
  {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32}
  {e : opt_verify.seg.SegEnd}

/-- **Where the target walk ends in no edge and no raise the source walk exits**, and `exit_ok` accepted the pair. -/
theorem walk_exit (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    (ne : ∀ b a, e ≠ .Edge b a) (nr : ∀ k r, e ≠ .Raise k r) :
    ∃ (hpx : pi.val < X.cert.paths.val.length) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psS0 : certcheck_mach.path_check.P) (wS0 : U64) (ts : ssa_sym.ssa.TermSym)
      (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (psE : certcheck_mach.path_check.P) (wE : U64)
      (arF : BeamcCore.Opt.ssa_sym.sym.Arena) (wF : U64),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (.Exit ts, arE, psE, wE) ∧
      certcheck_mach.path_check.exit_ok arE psE ts e wE = ok (opt_verify.VALID, arF, wF) ∧ EndFacts X.f X.linked arF ∧
      ExitCsr X pi ci ar0 w0 e ts := by
  obtain ⟨_, hpx, arS0, psS0, wS0, fo, arE, psE, wE, e', hs, hwalk, hte, hp, hcsr, -⟩ := src_walk_end hA
  obtain rfl := hte.of_iter ht hpc hsg hi
  cases fo with
  | Bad x =>
    exfalso
    obtain ⟨_, _, arS0', psS0', wS0', fo', arE', psE', wE', hs', hwalk', hbad, -⟩ := src_walk_of_accepted hA
    obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
    have ew := Result.ok_injective (hwalk.symm.trans hwalk')
    simp only [Prod.mk.injEq] at ew
    obtain ⟨rfl, -⟩ := ew
    have := hbad x rfl
    subst this
    exact src_walk_nv hwalk rfl
  | Edge t a => obtain ⟨b, a', h⟩ := hp; exact absurd h (ne _ _)
  | Raise k r =>
    obtain ⟨_, _, h, -⟩ := hp
    obtain ⟨_, _, _, _, _, _, _, h, -⟩ := BeamcProofs.RouteB.Checker.ExitWords.raise_ok_run h
    exact absurd h (nr _ _)
  | Exit ts =>
    obtain ⟨arF, wF, h, hF⟩ := hp
    exact ⟨hpx, arS0, psS0, wS0, ts, arE, psE, wE, arF, wF, hs, hwalk, h, hF, hcsr ts rfl⟩

/-- **At a path's `Return` the source returns the values the word `w` represents**, where the walk's end returns nodes
whose first holds `w` (`hw`, in the end checks' valuation). `one`: at most one result (`RetChain`). -/
theorem exit_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length) {vals : alloc.vec.Vec U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp (.Return vals), false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) {w : BitVec 64}
    (hw : ∀ (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (st4 : certcheck_mach.MState) (psS0 : certcheck_mach.path_check.P)
      (ρ : Nat → BitVec 64), y.1.nodes.val <+: ar.nodes.val → EndRead X.abi.heap_reg ar st arS0 st4 psS0 → Facts arS0 →
      EndCoh (AtEntry pin) (Reads.ofState (seen X W ci σt y).m) arS0 st4 ρ →
      ∀ h0 : 0 < vals.val.length, ρ vals.val[0].val = w)
    {sigs : Sigs} (wf : WfTyped sigs X.f) (one : X.f.ret_types.val.length ≤ 1)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace) (vs : List FullVal),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧
      FullSsa.step X.runtime X.code σ1 = returnValues σ1 vs ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      List.Forall₂ (fun t v => BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) t w v)
        X.f.ret_types.val vs ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨hpx, arS0, psS0, wS0, ts, arE, psE, wE, arF, wF, hs, hwalk, hex, fF, hcsr⟩ :=
    walk_exit hA ht hpc hsg hi (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨npin, Es, arT, σ1, tr, t, st4, E, ρ, envT, run, er1, pk, hstep, safe, frT, finE, preF, sound, ety, er, ev, ec,
    hm⟩ := path_exit R gcG hA ht hpc hsg hi hb nl fa lk lf stat hs hpx hwalk hex fF hreg hret al8 hnc
  cases hm with
  | @ret ss _ wr =>
    obtain ⟨svals, den, hrv⟩ := src_return hstep safe sound
    obtain ⟨b, sb, hsb, -, hety⟩ := ety
    obtain ⟨us, ss', hterm, hss, ty⟩ : ∃ us ss', sb.term = .Return us ∧ ssa_sym.ssa.TermSym.Return ss = .Return ss' ∧
        NodesTyped X.f Es (absArena arT) us.val (ss'.val.map (·.val)) := by
      rcases hety with h | ⟨_, _, _, _, h, -⟩ | ⟨-, h⟩
      · exact h
      · cases h
      · cases h
    cases hss
    have tys : List.Forall₂ (TyIs X.f) us.val X.f.ret_types.val := by
      have h := (wf.2 b sb hsb).2
      rw [hterm] at h
      exact h
    have leT : absArena arT <+: absArena arF := (frT.2 finE.1 (by have := finE.2.1; omega)).trans preF
    obtain ⟨l1, l2, key⟩ := repr_typed ty tys den leT wr
    have g0 : Fr arS0 arF := (PathGrows.gt_src_walk _ hwalk).trans (PathGrows.gt_exit_ok _ hex)
    have fa0 : Facts arS0 := (PathGrows.endFacts_down g0 fF).1
    have bdF : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
      simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    refine ⟨σ1, tr, svals, run, er1, pk, hrv, safe, ?_, fun r hr => ?_⟩
    swap
    · obtain ⟨hr3, hne⟩ := csrs r hr
      rw [← seen_reg (W := W) (ci := ci) (y := y) (σ := σt) hne]
      exact CsrWords.exit_csrs R gcG ht hpc hsg hi hcsr (.inl ⟨_, rfl⟩) er fa0
        (BeamcProofs.SsaSym.Ext.ext_prefix (g0.2 fF.1.2.2.1 bdF)) ev hr3
    obtain ⟨-, -, -, -, preY, -⟩ := src_end_st R gcG ht hs hpc hsg hi
    refine List.forall₂_iff_get.mpr ⟨l2.symm, fun j h1 h2 => ?_⟩
    obtain rfl : j = 0 := by omega
    have h3 : 0 < vals.val.length := by omega
    have k := key 0 h1 h3 h2
    rw [hw arS0 st4 psS0 ρ preY er fa0 ec h3] at k
    exact k

/-- **At the machine's `Ret` the source returns the values the return register represents.** `rets0`: the producer's
first return register is the architecture's (its register roles, `regs_of`); `pre`: the walk's arena extends the
producer's (ON-ARM). -/
theorem ret_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (hy : y.2.2.2.2 = true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val) (hT : TgtPc X W pin ci σt y)
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some cl) (hop : cl.op = .Ret)
    (rets0 : ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = X.arch.retReg)
    {sigs : Sigs} (wf : WfTyped sigs X.f) (one : X.f.ret_types.val.length ≤ 1)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace) (vs : List FullVal),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧
      FullSsa.step X.runtime X.code σ1 = returnValues σ1 vs ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      List.Forall₂ (fun t v => BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) t
        (σt.m.regs X.arch.retReg) v) X.f.ret_types.val vs ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨xs, vals, rfl, hrw, gr, hres, nn⟩ := ret_end_at hsg I en hc hop hy hi
  obtain ⟨hseen, hctx, hsp⟩ := endOp_at hT hc (.inl hop)
  refine exit_vals R gcG hA ht hpc hsg hi hb nl fa lk lf stat hreg hret al8 hnc
    (fun arS0 st4 psS0 ρ preY er fa0 ec h0 => ?_) wf one csrs
  rw [hseen] at ec
  obtain ⟨-, runs⟩ := retWords_runs hrw
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy) fa).1
  obtain ⟨-, regs⟩ := end_regs R runs gr hres nn ia no (pre.trans preY) er fa0 ec hctx hsp
  obtain ⟨r, hr, hr'⟩ := rets0
  obtain ⟨hr0, hr⟩ := List.getElem?_eq_some_iff.mp hr
  rw [regs 0 h0 hr0, hr, hr']

end BeamcProofs.CertCheck.RetVals
