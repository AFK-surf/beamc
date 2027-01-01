import BeamcProofs.CertCheck.EdgeEnd
import BeamcProofs.CertCheck.LeftAt
import BeamcProofs.CertCheck.RetVals
import BeamcProofs.CertCheck.StartGrows
import BeamcProofs.CertCheck.XretVals
import BeamcProofs.CertCheck.SrcOff

/-!
# The word a tail BIF's caller gets back (CUT-P-ENDS, TAIL-BIF-LAST; LV)

Where the source waits at a `TailCallBif` (`LeftAt`), the target returns at its path's `End`. The accepted source walk's
exit is the `Return` of the call's `Fresh` result node `r` (`SrcLeft`), and `exit_ok` compared its word with the node
the end returns. A word rule answers for a `Fresh` node only with the node itself, and only while it is alive
(`vword_fresh`). So the end returns `r`, whose word represents the builtin's answer (`LeftWord`): `left_vals`, for the
word `w` the end's first location holds. `left_ret_vals` is at a `Ret` (`w` is the return register), `left_xret_vals`
at a tail resolver's exit (`w` is `x_regs[0]`). The consumer is `StepL`'s `.ret` clause (`LeftArm.left_return`,
`left_stop`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Cut.Wexpand

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- A `Fresh` node of `T` is expanded to itself, and is in `alive` (once the arena has grown into `T`). -/
def FreshSelf (T : Arena) (alive : Slice U32) (ar : Arena) (x r : U32) : Prop :=
  Grows ar T → (∃ k, T.nodes.val[x.val]? = some (.Fresh k)) → r = x ∧ x ∈ alive.val

/-- **Every row keeps `FreshSelf`.** -/
theorem row_fresh {T : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {epoch : U32} :
    RowSound lits alive epoch (FreshSelf T alive) := by
  intro ar memo top r ar' h
  refine ⟨row_grows h, fun hr _ _ gT ⟨k, hk⟩ => ?_⟩
  have g := (row_grows h).trans gT
  unfold certcheck_word.row at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hnT : T.nodes.val[top.val]? = some n1 := prefix_get g.1 (BeamcProofs.CertCheck.ArenaOk.get_ok hn1)
  rw [hk] at hnT
  cases hnT
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  exact ⟨(alive_leaf_cases hi).resolve_right hr, alive_leaf_mem hi hr⟩

/-- **An accepted expansion of a `Fresh` node is that node, alive.** -/
theorem wexpand_fresh {ar ar1 : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {n w ep : U32}
    {work work1 : U64} (h : certcheck_word.wexpand ar lits alive n ep work = ok (w, ar1, work1))
    (hw : w ≠ ssa_sym.sym.NONE) (hn : ∃ k, ar1.nodes.val[n.val]? = some (.Fresh k)) : w = n ∧ n ∈ alive.val :=
  (wexpand_sound_of (Good := FreshSelf ar1 alive) (fun _ _ _ _ g x g' => x (g.trans g')) row_fresh h).2 hw
    (Grows.refl _) hn

end BeamcProofs.RouteB.Cut.Wexpand

namespace BeamcProofs.CertCheck.LeftVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EdgeEnd (bound_of)
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.RetVals (walk_exit)
open BeamcProofs.CertCheck.RetWords
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.CertCheck.XretVals (xret_at xret_end_at)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.ExitFrame (fr_down)
open BeamcProofs.RouteB.Checker.ExitWords (exit_ok_run exit_word_ok_run words_equal_runs)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ext_prefix)
open BeamcProofs.Spec FullMachine

/-- `alloc_word` has no word for a `Fresh` node. -/
theorem alloc_word_fresh {ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {v d w u : U32}
    {k k1 : U64} (h : certcheck_mach.path_check.alloc_word ar ps v d k = ok (w, a1, k1))
    (hv : ar.nodes.val[v.val]? = some (.Fresh u)) : w = ssa_sym.sym.NONE := by
  have none_of : ∀ {b : BeamcCore.Opt.ssa_sym.sym.Arena} {c : U64},
      ok (ssa_sym.sym.NONE, b, c) = ok (w, a1, k1) → w = ssa_sym.sym.NONE :=
    fun h => by have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.1.symm
  unfold certcheck_mach.path_check.alloc_word at h
  by_cases c1 : d > 64#u32
  · rw [if_pos c1] at h; exact none_of h
  rw [if_neg c1] at h
  by_cases c2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos c2] at h; exact none_of h
  rw [if_neg c2] at h
  by_cases c3 : ps.heap0 = ssa_sym.sym.NONE
  · rw [if_pos c3] at h; exact none_of h
  rw [if_neg c3] at h
  by_cases c4 : ps.room <= 0#i64
  · rw [if_pos c4] at h; exact none_of h
  rw [if_neg c4] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  rw [hv] at this
  cases this
  exact none_of h

/-- **The last epoch's word of a `Fresh` node is the node itself, alive there.** -/
theorem vword_fresh {a a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {v w u : U32}
    {k k1 : U64} (h : certcheck_mach.path_check.vword a ps v k = ok (w, a1, k1)) (ne : w ≠ ssa_sym.sym.NONE)
    (hv : a.nodes.val[v.val]? = some (.Fresh u)) :
    w = v ∧ ∃ alv, certcheck_mach.path_check.alive_at ps ps.epoch = ok alv ∧ v ∈ alv.val := by
  unfold certcheck_mach.path_check.vword certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, hal, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  replace h : (if (w0 != ssa_sym.sym.NONE) = true then ok (w0, arW, workW)
    else if ps.epoch = ps.epoch then certcheck_mach.path_check.alloc_word arW ps v 0#u32 workW
      else ok (ssa_sym.sym.NONE, arW, workW)) = ok (w, a1, k1) := h
  have hvW : arW.nodes.val[v.val]? = some (.Fresh u) :=
    BeamcProofs.RouteB.Cut.Wexpand.prefix_get (BeamcProofs.CertCheck.StartGrows.wexpand_grows hw).1 hv
  by_cases h0 : w0 = ssa_sym.sym.NONE
  · subst h0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd (alloc_word_fresh h hvW) ne
  · rw [if_pos (by simpa using h0)] at h
    cases Result.ok_injective h
    obtain ⟨rfl, hm⟩ := BeamcProofs.RouteB.Cut.Wexpand.wexpand_fresh hw h0 ⟨u, hvW⟩
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hm
    exact ⟨rfl, alive, hal, hm⟩

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}
  {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32}
  {e : opt_verify.seg.SegEnd}

/-- **At the path's `Return` the word it returns represents the answer of the builtin the source waits at.** `hw` is
`RetVals.exit_vals`': the end's first node holds `w`. -/
theorem left_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length) {vals : alloc.vec.Vec U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp (.Return vals), false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (L : LeftAt X c pi ci ar0 w0 psT.bars.val.length) (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) {w : BitVec 64}
    (hw : ∀ (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (st4 : certcheck_mach.MState) (psS0 : certcheck_mach.path_check.P)
      (ρ : Nat → BitVec 64), y.1.nodes.val <+: ar.nodes.val → EndRead X.abi.heap_reg ar st arS0 st4 psS0 → Facts arS0 →
      EndCoh (AtEntry pin) (Reads.ofState (seen X W ci σt y).m) arS0 st4 ρ →
      ∀ h0 : 0 < vals.val.length, ρ vals.val[0].val = w)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs ∧
      SrcLeaves X σs (BeamcProofs.Sim.FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) w) ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨hpx, arS0, psS0, wS0, ts, arE, psE, wE, arF, wF, hs, hwalk, hex, fF, hcsr⟩ :=
    walk_exit hA ht hpc hsg hi (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R ht hpc hsg hi (.inl ⟨_, _, rfl⟩) src
  obtain ⟨_, _, _, _, arS, _, _, _, _, _, rs, r, Es, -, -, -, hrs, -, -, -, -, -, -, -, ⟨k, hk⟩, gone, envT,
    hlit, ⟨link, vin⟩, hnd, -, -, safe, hnames, -, hend, -⟩ := srcPart_left hA L hs src
  obtain ⟨h1, rfl, henvE, hreadE⟩ := hend hpc _ _ _ _ hwalk
  cases h1
  have nb : ∀ e, certcheck_mach.path_check.SrcOut.Exit (.Return rs) ≠ .Bad e := fun _ h => by cases h
  have g : Fr arE arF := PathGrows.gt_exit_ok _ hex
  have nov := fF.1.2.2.1
  have bd := bound_of fF
  obtain ⟨st4, E, ρ, er, ev, ec, -⟩ := path_val R gcG ht hpc hsg hi coh zin al mvi lk lf hs hwalk nb
    rfl g fF envT hlit hnames link vin (fun i u t v hu hv hd => ((hnd i t v hd hv).2 u hu).elim) hreg hret al8 hnc
  -- the epoch of the end's words is the walk's
  obtain ⟨_, -, hepS, -, preY, nn, -⟩ := src_end_st R gcG ht hs hpc hsg hi
  obtain ⟨hlog, -, -, -⟩ := end_epochs R ht hs hpc hsg hi
  have g0 : Fr arS0 arF := (PathGrows.gt_src_walk _ hwalk).trans g
  have fa0 : Facts arS0 := (PathGrows.endFacts_down g0 fF).1
  obtain ⟨-, -, cs⟩ := coh_end_st (Reads.ofState (seen X W ci σt y).m) hi er fa0 nn
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh
  have hep : st.epoch = y.2.1.epoch := er.step.1.2.2.2.2.1.symm.trans cs.2.2.2.2.1
  have held := src_walk_held hwalk nb
  -- the one word compared
  cases exit_ok_run hex with
  | ret hrun =>
    obtain ⟨-, hl, runs⟩ := words_equal_runs hrun
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hl runs
    have hl : rs.val.length = vals.val.length := hl
    have h0 : 0 < rs.val.length := by rw [hrs]; exact Nat.zero_lt_one
    obtain ⟨_, hv0, a0, a1, w1, w2, f0, run, f1⟩ := runs 0 h0
    have hv0 : 0 < vals.val.length := hv0
    have run : certcheck_mach.path_check.exit_word_ok a0 psE rs.val[0] vals.val[0] w1 = ok (true, a1, w2) := run
    have hr0 : rs.val[0] = r := by simp [hrs]
    rw [hr0] at run
    have f0F : Fr a0 arF := (BeamcProofs.RouteB.Checker.ExitFrame.gt_exit_word_ok _ run).trans f1
    obtain ⟨nov0, p0⟩ := fr_down f0F nov bd
    have pE := f0.2 nov0 (lt_of_le_of_lt p0.length_le bd)
    -- a call's result has no moved word
    obtain ⟨run, ne⟩ : certcheck_mach.path_check.vword a0 psE r w1 = ok (vals.val[0], a1, w2) ∧
        vals.val[0] ≠ ssa_sym.sym.NONE := by
      rcases exit_word_ok_run run with h | ⟨aW, wW, fW, hm⟩
      · exact h
      · obtain ⟨novW, pW⟩ := fr_down ((BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is _ hm).trans f1) nov bd
        have pW0 := fW.2 novW (lt_of_le_of_lt pW.length_le bd)
        exact absurd (BeamcProofs.RouteB.Cut.Wexpand.prefix_get (ext_prefix (pE.trans pW0)) hk)
          ((BeamcProofs.RouteB.Checker.MovedFrame.moved_is_leaf hm).2.2 _).2
    obtain ⟨hw0, alv, halv, hm⟩ := vword_fresh run ne
      (BeamcProofs.RouteB.Cut.Wexpand.prefix_get (ext_prefix pE) hk)
    have epE : psE.epoch = y.2.1.epoch :=
      ((congrArg (fun x => x.2.1) held).trans hepS).trans hep
    have alE : psT.alive = psE.alive :=
      ((congrArg (fun x => x.1.2.2.2.2.1) held).trans (congrArg (fun x => x.2.2.2.2.1) hlog)).symm
    refine ⟨safe, gone.imp fun v hrv => ?_, fun q hq => ?_⟩
    swap
    · obtain ⟨hq3, hne⟩ := csrs q hq
      rw [← seen_reg (W := W) (ci := ci) (y := y) (σ := σt) hne]
      exact CsrWords.exit_csrs R gcG ht hpc hsg hi hcsr (.inl ⟨_, rfl⟩) er fa0 (ext_prefix (g0.2 nov bd)) ev hq3
    obtain ⟨w', hp, hrep⟩ := hrv ⟨psE.epoch, alv, congrArg UScalar.val epE,
      (BeamcProofs.RouteB.Cut.Word.alive_at_congr alE _).trans halv, hm⟩
    have h1 := hw arS0 st4 psS0 ρ preY er fa0 ec hv0
    rw [hw0, ev.pins _ _ hp] at h1
    rw [← h1]
    exact hrep

/-- **At the machine's `Ret`** the return register represents the answer. `rets0`, `pre`: `RetVals.ret_vals`'. -/
theorem left_ret_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (L : LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (hy : y.2.2.2.2 = true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val) (hT : TgtPc X W pin ci σt y)
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some cl) (hop : cl.op = .Ret)
    (rets0 : ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = X.arch.retReg)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs ∧
      SrcLeaves X σs (BeamcProofs.Sim.FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
        (σt.m.regs X.arch.retReg)) ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨xs, vals, rfl, hrw, gr, hres, nn⟩ := ret_end_at hsg I en hc hop hy hi
  obtain ⟨hseen, hctx, hsp⟩ := endOp_at hT hc (.inl hop)
  refine left_vals R gcG hA ht hpc hsg hi hb L lk lf hreg hret al8 hnc
    (fun arS0 st4 psS0 ρ preY er fa0 ec h0 => ?_) csrs
  rw [hseen] at ec
  obtain ⟨-, runs⟩ := retWords_runs hrw
  have ia : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy) fa).1
  obtain ⟨-, regs⟩ := end_regs R runs gr hres nn ia no (pre.trans preY) er fa0 ec hctx hsp
  obtain ⟨r, hr, hr'⟩ := rets0
  obtain ⟨hr0, hr⟩ := List.getElem?_eq_some_iff.mp hr
  rw [regs 0 h0 hr0, hr, hr']

/-- **At a tail resolver's exit** the word the walk reads there (`tailResult`) represents the answer. `rets0`, `pre`:
`XretVals.xret_vals`'. -/
theorem left_xret_vals (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (L : LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (hy : y.2.2.2.2 = true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val) (hT : TgtPc X W pin ci σt y)
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some cl) (tl : TailRes W cl)
    (last : y.2.2.1.step.val = cl.pB.steps.val.length + 2)
    (rets0 : ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = X.arch.retReg ∧ r ≠ cl.pB.ri.ctx ∧ r ≠ cl.pB.ri.sp)
    (csrs : ∀ r ∈ X.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ X.arch.retReg) :
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs ∧
      SrcLeaves X σs (BeamcProofs.Sim.FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
        (tailResult X σt)) ∧
      ∀ r ∈ X.arch.csrs, σt.m.regs r = entryCsr r := by
  obtain ⟨r, hr, hr', nctx, nsp⟩ := rets0
  obtain ⟨xs, vals, rfl, runs, gr, hres, nn⟩ := xret_end_at hsg I en hc tl last hy hi hr nctx nsp
  obtain ⟨-, hctx, hsp⟩ := xret_at hT hc tl last
  refine left_vals R gcG hA ht hpc hsg hi hb L lk lf hreg hret al8 hnc
    (fun arS0 st4 psS0 ρ preY er fa0 ec h0 => ?_) csrs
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

end BeamcProofs.CertCheck.LeftVals
