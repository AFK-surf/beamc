import BeamcProofs.CertCheck.SrcTail
import BeamcProofs.CertCheck.GcClose

/-!
# The src part of the invariant across a paired barrier (EVENT-STEP; LV)

`srcPart_barrier`: from `SrcPart` before the barrier the source runs silently to the row that pairs with it
(`barrier_ready`), the call returns there (`land`, `SrcRet`), and `SrcPart` holds at the next row
(`srcPart_barrier_row`). The target's valuation before the step is `InvBody`'s.

A barrier paired with a `TailCallBif` leaves the source at that row, about to return from the function (`SrcLeft`):
`SrcTail.srcLeft_of_row` (SRC-TAIL-LEFT).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets ValAt)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane valType valTypeCode)
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet AtBarrier)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **`SrcPart` across a paired barrier.** `land`: how the call returns, at the one source state the row's
barrier is reached in, with PW-VAL there (`RetWord.pwVal_at`); `own`: SRC-ROW-AT-DST; `fresh`: SRC-ROW-AT-DST at a `TailCallBif`; `gone`: how a tail BIF's
call returns, with everything the walk knows at the terminator. It is a premise of a call that *returned*: a BIF
that raised leaves by the raise's arrival (`src_exit_bif_raise`), and the assembly tells the two apart first.
`exc`: a path whose row leaves by its exception edge claims a raise, so it has lost its source (`SrcOff`). -/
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
    {rv rv' : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : BeamcProofs.Sim.HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {npin : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (sendT : ∀ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) dst dest msg reds, X.f.blocks.val[b]? = some sb →
      BeamcCore.Opt.ssa.SsaInstr.Send dst dest msg reds ∈ sb.instrs.val →
      (valType X.f msg).map valTypeCode = (valType X.f dst).map valTypeCode)
    (own : ∀ (hpx : pi.val < X.cert.paths.val.length) sb bu fr (z z' : BState),
      ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr (alloc.vec.Vec.len sb.instrs)) z z' →
      z'.2.1.next_pair.val = z.2.1.next_pair.val + 1 →
      X.f.blocks.val[bu.val]? = some sb →
      ∀ ins bar, sb.instrs.val[z.2.2.2.1.val]? = some ins → (∀ a b c e, ins ≠ .Send a b c e) →
      z.2.1.bars.val[z.2.1.next_bar.val]? = some bar → ∀ d r, verifierDestinations ins = [d] →
        bar.results.val = [r] → z'.1.nodes.val[r.val]? = some (.Val d))
    (fresh : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpx : pi.val < X.cert.paths.val.length) x' b' sb bu fr (z : BState) arm ts ar' ps1 w' m fn args,
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
      z.2.2.2.1.val = sb.instrs.val.length → sb.term = .TailCallBif m fn args →
      certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
        ok (.Exit ts, ar', ps1, w') → z.2.1.next_pair.val = psT.bars.val.length →
      ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
        ∃ k, ar'.nodes.val[r.val]? = some (.Fresh k))
    (gone : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpx : pi.val < X.cert.paths.val.length) x' b' sb bu fr (z : BState) arm ts ar' ps1 w' m fn args,
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
      z.2.2.2.1.val = sb.instrs.val.length → sb.term = .TailCallBif m fn args →
      certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
        ok (.Exit ts, ar', ps1, w') → ps1.next_pair.val = z.2.1.next_pair.val + 1 →
      z.2.1.next_pair.val = psT.bars.val.length →
      ∀ (Es : Env) (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV z.1 z.1 vn Es → VnIn z.1 vn → PendVal pw z.1 psT vn Es →
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      ∃ v, SrcGone X σ' v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
        ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] → rv' r v)
    (land : ∀ (Es : Env) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (z : BState) (σ1 : State World)
      (tr1 : BeamcProofs.Spec.Trace), ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      X.f.blocks.val[b']? = some sb → z.2.1.next_pair.val = psT.bars.val.length →
      ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
        certcheck_mach.path_check.barrier_key ins = ok (some key) → SrcRet X.runtime X.code X.entry ins σ1 σ' ∧
        (∀ d r, (∀ a b c e, ins ≠ .Send a b c e) → verifierDestinations ins = [d] →
          (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) → Pend psT r.val →
          ¬ Pend ps' r.val → ValAt ar r.val d.val → pw.val d.val = σ'.frame.regs (slot X.entry d)) ∧
        ((∃ a b c e, ins = .Send a b c e) → ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.results.val = [r] → Pend psT r.val → npin r.val ≠ some BeamcProofs.Sim.MachEv.theNonValue))
    -- a path on which the row raised claims the other outcome
    {npin' : Nat → Option (BitVec 64)}
    (exc : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpx : pi.val < X.cert.paths.val.length) x' b' sb bu fr (z : BState) (σ1 : State World)
        (tr1 : BeamcProofs.Spec.Trace) (Es : Env),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
      RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z → z.2.1.next_pair.val = psT.bars.val.length →
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin') :
    SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv' ∨
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin' := by
  by_cases hoff : SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin'
  · exact .inr hoff
  refine .inl ?_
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
  obtain ⟨-, -, -, hnb0, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · -- the source has left: it has no barrier pair to come
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hbar).1
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) hep al pre
    hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, -, g, -⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link eps reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  -- the arena at the row
  have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨⟨nov, bd, -⟩, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  have gz : arS.nodes.val <+: z.1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g.2 nov (by omega))
  obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', m, fn, args, hterm, hst, hnp1⟩ | hrais
  rotate_left 2
  · exact absurd (exc arS0 psS0 wS0 hs hpx x' b' sb bu fr z σ1 tr1 Es h1 h2 hrais hn st1 at1) hoff
  rotate_left
  · exact .inr (srcLeft_of_row R gcG hA ht hpc hsg sf ct hi hte no2 hs envT hlit hnames h1 h2 hidx hterm hst hnp1
      hn at1 link' vin' (pend.of_push gz rfl fun _ hb => hb)
      (fresh arS0 psS0 wS0 hs hpx x' b' sb bu fr z arm ts ar' ps1 w' m fn args h1 h2 hidx hterm hst hn)
      (gone arS0 psS0 wS0 hs hpx x' b' sb bu fr z arm ts ar' ps1 w' m fn args h1 h2 hidx hterm hst hnp1 hn Es σ1 tr1
        envT hlit hnames link' vin' (pend.of_push gz rfl fun _ hb => hb) st1 er1 at1))
  exact .inl (srcPart_barrier_row R gcG hA ht hpc hsg sf ct hi hte no2 hs
    sendT S hnames h1 h2 hstep hl hq hn at1 link' vin'
    (pend.of_push gz rfl fun _ hb => hb) (own hpx sb bu fr z z' hstep hq hsb)
    (land Es b' sb z σ1 tr1 st1 er1 at1 h2.hsb hn))

end BeamcProofs.CertCheck.CutWalk
