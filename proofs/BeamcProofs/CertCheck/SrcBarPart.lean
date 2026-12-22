import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.GcClose

/-!
# The src part of the invariant across a paired barrier (EVENT-STEP; LV)

`srcPart_barrier`: from `SrcPart` before the barrier the source runs silently to the row that pairs with it
(`barrier_ready`), the call returns there (`land`, `SrcRet`), and `SrcPart` holds at the next row
(`srcPart_barrier_row`). The target's valuation before the step is `InvBody`'s.

Not covered: a barrier paired with a `TailCallBif` (`noTail`, SRC-TAIL-LEFT): the source has left the
function when the call is back, and `SrcSync` has no position for that.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (PendVal Rets)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane valType valTypeCode)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`SrcPart` across a paired barrier.** `land`: how the call returns, at the one source state the row's
barrier is reached in; `own`: SRC-ROW-AT-DST; `noTail`: SRC-TAIL-LEFT. -/
theorem srcPart_barrier (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (no2 : ar2.overflow = false)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {σs σ' : State World}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {npin : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → Es.names = X.names.names → Statics X Es)
    (fin : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → ArOK arE)
    (typed : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS,
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (sendT : ∀ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) dst dest msg reds, X.f.blocks.val[b]? = some sb →
      BeamcCore.Opt.ssa.SsaInstr.Send dst dest msg reds ∈ sb.instrs.val →
      (valType X.f msg).map valTypeCode = (valType X.f dst).map valTypeCode)
    (own : ∀ (hpx : pi.val < X.cert.paths.val.length) sb bu fr (z z' : BState),
      ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)) z z' →
      X.f.blocks.val[bu.val]? = some sb →
      ∀ ins bar, sb.instrs.val[z.2.2.2.1.val]? = some ins → (∀ a b c e, ins ≠ .Send a b c e) →
      z.2.1.bars.val[z.2.1.next_bar.val]? = some bar → ∀ d r, verifierDestinations ins = [d] →
        bar.results.val = [r] → z'.1.nodes.val[r.val]? = some (.Val d))
    (noTail : ∀ (hpx : pi.val < X.cert.paths.val.length) sb bu fr (z : BState),
      X.f.blocks.val[bu.val]? = some sb → z.2.1.next_pair.val = psT.bars.val.length →
      PairsAt X.f X.cert.paths.val[pi.val] sb bu fr z →
      ∃ z' : BState, ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)) z z' ∧
        z'.2.2.2.2 = none ∧ z'.2.1.next_pair.val = z.2.1.next_pair.val + 1)
    (land : ∀ (Es : Env) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (z : BState) (σ1 : State World)
      (tr1 : BeamcProofs.Spec.Trace), BeamcProofs.SsaSym.Ext.ResSteps X.runtime X.code σs tr1 σ1 →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      X.f.blocks.val[b']? = some sb → z.2.1.next_pair.val = psT.bars.val.length →
      ∀ ins, sb.instrs.val[z.2.2.2.1.val]? = some ins → SrcRet X.runtime X.code X.entry pw ins σ1 σ') :
    SrcPart X c σ' pi ci ar0 w0 ps' vn pw st2.epoch.val := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  intro arS0 psS0 wS0 hs
  obtain ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames, ⟨link, vin⟩, pend, eps, reach,
    safe⟩ := src arS0 psS0 wS0 hs
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) hep al pre hlit
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, -, g⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link eps reach safe (fin arS0 psS0 wS0 hs) (typed arS0 psS0 wS0 hs b k arS psS sy)
  have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  obtain ⟨z', hstep, hl, hq⟩ := noTail hpx sb bu fr z hsb hn h5
  -- the arena at the row
  have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, -, -, hnb0, -, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  obtain ⟨⟨nov, bd, -⟩, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne) (fin arS0 psS0 wS0 hs)
  have gz : arS.nodes.val <+: z.1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g.2 nov (by omega))
  obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
  exact srcPart_barrier_row R gcG hA ht hpc hsg sf ct hi hte no2 hs (fin arS0 psS0 wS0 hs)
    (typed arS0 psS0 wS0 hs) sendT S h1 h2 hstep hl hq hn at1 link' vin'
    (pend.of_push gz rfl fun _ hb => hb) (own hpx sb bu fr z z' hstep hsb)
    (land Es b' sb z σ1 tr1 st1 er1 at1 h2.hsb hn)

end BeamcProofs.CertCheck.CutWalk
