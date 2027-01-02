import BeamcProofs.CertCheck.EdgeCut
import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.EdgeLand
import BeamcProofs.RouteB.Checker.EntryCsrOf
import BeamcProofs.RouteB.Checker.LastIter
import BeamcProofs.RouteB.Checker.RetArm

/-!
# `StepW`'s `.plain` clause at a path's end (CUT-P-ENDS; LV)

A plain last step is the edge to the path's end cut: the machine comes to the cut's label with its pc alone moved and no
event (`EmptyEnd.plain_end`), at the certificate's cut (`EdgeLand.edge_pc`), which is the listed path's
(`CutEndLabel.endCutOfTrace`); the source runs to the cut's block, with at least one step when the path has a source
block, and the cut's contract holds (`EdgeCut.edge_cut`), in the cut's frame (`EdgeLand.cutFrame_edge`);
the stack relation is kept (`plain_edge`).

Named premises: `EdgeStat` (the certificate's shape, ABI table); `al8` (HEAP-BUMP-8); `sep`, `osep`, `omem`.
-/

namespace BeamcProofs.RouteB.Checker.EdgeArm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutShape (barrierAt srcAt)
open BeamcProofs.CertCheck.CutFrame (CutFrame)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EdgeCut
open BeamcProofs.CertCheck.StartCoh (Named)
open BeamcProofs.CertCheck.StartWords (SimpleMean)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutPathsOf (cpathOf movesOf movesOf_false movesOf_true)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeLand
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptyEnd (EdgeTo plain_end)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.LastIter
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RetArm (srcSteps_of)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Cut.Word (ResPlus)
open BeamcProofs.SsaSym (Env EnvTyped denote WfTyped)
open BeamcProofs.SsaSym.Ext (absArena envOf)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **What `edge_cut` asks of the function and its certificate**: the source function's own facts, the ABI table's heap
and return registers, and the shape the checker asks of a cut's contract (CUT-POS, CUT-P-START). -/
structure EdgeStat (X : CutCtx World) (sigs : BeamcProofs.SsaSym.Sigs) : Prop where
  stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es
  /-- The lowered program has the function's rows (`stat`'s first field, with no valuation). -/
  rows : ∀ b, b < X.f.blocks.val.length →
    BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  heap : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg
  ret : X.arch.heapReg ≠ X.arch.retReg
  entry : ∀ blk0, X.f.blocks.val[0]? = some blk0 → X.entry = blk0.params.val
  callee : X.link.callee X.f.id = some (X.f, X.base)
  wf : WfTyped sigs X.f
  sig : sigs.params X.f.id = some X.f.param_types.val
  mean : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val, SimpleMean x.2
  facts : ∀ d (hd : d < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[d]).facts.val = []
  stackLo0 : 0 ≤ X.abi.stack_lo.val
  inStack : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
    certcheck_mach.path_check.loc_in_stack X.abi x.1 = ok true
  params : ∀ d (hd : d < X.cert.contracts.val.length), cutBlock X d = 0 →
    ∀ u, Named (X.cert.contracts.val[d]).mach_locs.val u → ∃ p ∈ X.entry, p.val = u
  typed : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v, Named (X.cert.contracts.val[d]).mach_locs.val v →
    ∃ t, X.f.val_types.val[v]? = some t
  contracts : ∀ c, c < X.segs.val.length → c < X.cert.contracts.val.length

/-- An edge's call is no tail resolver's: the walk reads the machine as it is. -/
theorem seen_edge {X : CutCtx World} {W : SegCalls} {ci : Usize} {σ : MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    {l' : U32} {q : Nat} (het : EdgeTo W c l' q) : seen X W ci σ y = σ := by
  unfold seen
  refine if_neg ?_
  rintro ⟨c1, h1, ⟨-, h2, -⟩, -⟩
  rw [hc] at h1
  cases h1
  rcases h2 with ⟨_, _, -, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases het with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, h, -⟩ <;> cases h.symm.trans h2

/-- **`StepW`'s `.plain` clause at a path's last step**, at `StackR`: the edge to the path's end cut. -/
theorem plain_edge (R0 : Reads) (gcG : GcGrows) {P : WProg World} {mabi : MachEv.Abi}
    (fn : ∀ g, g < P.nfun → FnFacts P g) {R : WRun P mabi}
    (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) (T : TableOf P g) (CL : CutLabels P g) (lk : (P.X g).LinkOk)
    (lf : (P.X g).LitFacts)
    (hri : (P.W g).p0.ri.sp.val = P.arch.spReg ∧ (P.W g).p0.ri.ctx.val = P.arch.ctxReg)
    {sigs : BeamcProofs.SsaSym.Sigs} (S : EdgeStat (P.X g) sigs)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (tr : P.TraceOk) (segs : SegsOk P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat} (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1)
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (hno : LeftNone (P.X g) c π i)
    (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : ¬ i + 1 < p.shape.len) (hk : P.kind g p i = .plain)
    (al8 : ((R.T.st k.1).m.regs (P.X g).arch.heapReg).toNat % 8 = 0)
    (sep : MachEv.Separated (P.X g).arch (P.X g).mabi (R.T.st k'.1))
    (osep : MachEv.OffSeparated (P.X g).mabi (P.X g).prog (R.T.st k'.1))
    (omem : MachEv.OffInMem (P.X g).prog (R.T.st k'.1))
    {row : MachEv.AbiRow} {ks : List (Kont World)} (stack : StackR P mabi R row ks σs (R.T.st k.1))
    (ent : EntryCsr P mabi eC ks (R.T.st k.1)) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    (fc : Callee.FrameCert P.arch P.prog) (pend : Pend P R ks k.1) :
    ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
      (if p.shape.src i then (semW P mabi R).SrcPlus σs evs σs'
       else σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k) ∧
      (if i + 1 < p.shape.len then
        (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
        LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) ∧
        ∃ eC' pin', BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
            (push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1) ∧
          Stacked P mabi R (StackR P mabi R row) eC' ks σs' k'
       else (R.Cut k' ∧ ¬ R.U k'.1) ∧ ∃ eC' pin', CutStart P g eC' pin' p.shape.endCut σs' (R.T.st k'.1) ∧
          Stacked P mabi R (StackR P mabi R row) eC' ks σs' k') := by
  obtain ⟨hcut, hev, pi, ci, ar0, w0, t, hs, hpx, n, ch, a, cl, l', q, ip, hpe, hlen, hn, ha, hkE, hc, het, hst⟩ :=
    plain_end fn hops hRB hC hU hE h0 hz thunk abs hnd htr hg T CL sf tr segs stubB trav hop hI ep run hp hx hl hk
  obtain ⟨hci, hA, ht, hit, hch⟩ := id ip
  obtain ⟨hpc, hsg, y, psT, lits, ar, st, cur, stp, e, hT, hy, fa, vu, hi, rfl, hcy, hlast, e0, he0, _, _, _, _,
    hres⟩ :=
    last_iter hA ht hlen
  obtain ⟨rfl, rfl⟩ : n = y.2.2.1.step.val ∧ ch = 0 := by
    rw [hn] at hcy
    exact Prod.mk.inj (Option.some.inj hcy)
  have F := fn g hg
  have I := T.inv ci hs
  obtain ⟨b, ws, rfl, -, -, hoff⟩ := edge_end_at hs I (F.ends ci hs) hc het hy hi
  obtain ⟨args, rfl⟩ := BeamcProofs.CertCheck.CutEndLabel.resolveEnd_edge hres
  have hb := (hI pi ci ar0 w0 t hci hA ht hit hch y psT lits hT fa vu hy).1
  have nl := hno pi ci ar0 w0 t hci hA ht hit hch y psT lits hT hy
  have eF := (Sh g hg).2.2.2.2.2
  have hf : (R.T.st k.1).func = (P.X g).func := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := id hb
    exact h.1
  obtain ⟨ec, hfc, hne, out⟩ := edge_cut (σt' := R.T.st k'.1) (pc' := q) R0 gcG hci hA hT hpc hsg hi hb nl fa lk lf
    S.stat S.heap S.ret al8
    (fun a h1 h2 y hy1 hy2 => by
      have := sep.2.2.2.2.2 y (by rw [hst]; exact Nat.le_trans h1 hy1) (by
        have h1' := sep.1
        rw [hst] at h1' ⊢
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) h1')
      rwa [hst] at this)
    S.entry S.callee S.wf S.sig S.mean S.facts S.stackLo0 S.inStack S.params S.typed (S.contracts _ hsg)
    (seen_edge hc het) (by rw [hst] <;> rfl) (by rw [hst]) (by rw [hst] <;> rfl) (by rw [hst] <;> rfl)
    (by rw [hst]; exact hf) sep osep
  have hq := edge_pc F hs I hc het hy hi hfc hne
  have frame : CutFrame (P.X g) (P.W g) pin ec.val (R.T.st k'.1) := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := id hb
    obtain ⟨tb, htb⟩ := F.cutNum b ec hfc (by simpa only [opt_verify.cut.NONE, ssa_sym.sym.NONE] using hne)
    refine cutFrame_edge h hc ?_ (by rw [(Sh g hg).1]; exact hri) htb hoff (by rw [hst] <;> rfl) (by rw [hst] <;> rfl)
    rcases het with ⟨e, -⟩ | ⟨e, -⟩ | ⟨cond, l, e, -⟩
    · exact .inl ⟨_, e⟩
    · exact .inr (.inl ⟨_, e⟩)
    · exact .inr (.inr ⟨cond, l, e⟩)
  obtain ⟨σ1, tr1, quiet, er, pk, plus, con⟩ := out (by rw [hst]; exact hq)
  have hend : p.shape.endCut = ec.val := by
    rw [hpe]
    exact BeamcProofs.CertCheck.CutEndLabel.endCutOfTrace_eq
      ⟨_, b, ec, args, hlast, he0, hfc, (BeamcProofs.Ssa.cast_usize ec).symm⟩
  have hsrc : p.shape.src i =
      movesOf (P.X g).f (P.X g).segs.val[ci.val] t ((P.X g).cert.cut.paths.val[pi.val]) := by
    have hbar : barrierAt (P.X g).segs.val[ci.val] y.2.2.1.step.val = false := by
      unfold barrierAt
      rw [ha]
      simp only [hkE]
    rw [hpe]
    simp only [cpathOf, srcAt, hn, Option.map_some, Option.getD_some, hbar, Bool.false_or, hlen, decide_true,
      Bool.true_and]
  refine ⟨σ1, tr1, ?_, ?_, ?_⟩
  · show eraseInternalEvents tr1 = eraseInternalEvents (ev : Trace)
    rw [er, hev]
    rfl
  · rw [hsrc]
    rcases plus hpc with ⟨h, rfl, rfl⟩ | ⟨h, nr, _, s1, es, -, h1, r, rfl⟩
    · rw [if_neg (by rw [movesOf_false.mpr (h.imp_right fun x => ⟨⟨_, b, args, hlast, he0⟩, x⟩)]; decide)]
      refine ⟨rfl, rfl, Nat.le_of_eq ?_⟩
      unfold wdepthT wdepth
      rw [hst]
    · rw [if_pos (movesOf_true h nr)]
      obtain ⟨-, -, -, e1, e2, -⟩ := Sh g hg
      rw [e1, e2] at h1 r
      exact ⟨s1, _, es, h1, srcSteps_of r, rfl⟩
  · rw [if_neg hl, hend]
    obtain ⟨⟨run0, np⟩, sk, ahead, rc, nh, hd⟩ := stack
    refine ⟨hcut, eC, _, ⟨con, frame, BeamcProofs.CertCheck.CutFrame.cutHeap_of sep osep omem⟩,
      ⟨⟨by rw [hst]; exact run0, by rw [hst]; exact np⟩,
      CalleeRun.stackK_keep sk pk.stack (by rw [hst] <;> rfl)
        (fun _ _ h => by rw [hst]; exact AheadStay.kept_move h), ?_, by rw [hst]; exact rc,
        nh.keep pk.handlers pk.stack, by
          rw [hst]
          exact hd.keep pk (pos_quiet Sh hg S.rows hd.pos quiet pk) (fun _ h => h)⟩, ?_,
      pend_hop nr hRB hop (by rw [hst]) pend⟩ <;> rw [hst]
    swap
    · refine EntryCsrOf.entryCsr_congr (t := R.T.st k.1) (fun _ _ => rfl) fc ?_ (fun _ _ => .of_mem rfl) ent
      exact viewLe_refl _
    exact ahead.keep pk.world pk.mailbox pk.pid rfl rfl rfl (viewLe_refl _)

end BeamcProofs.RouteB.Checker.EdgeArm
