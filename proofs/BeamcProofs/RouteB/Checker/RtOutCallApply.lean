import BeamcProofs.CertCheck.CallReturned
import BeamcProofs.RouteB.Checker.RtOutApplyMfa

/-!
# What a dynamic apply that is no tail call did, on the run (`StepFacts.out` at `ApplyMfa`; CALL-APPLY-RUN)

At a `.rtcall` step whose call is `CallRt ApplyMfa` with a resolver's ops after it (`CmpRI cret, 0; Jcc Eq;
CallInd cret`) the source is at the paired `CallApply` (`RtOutApplyMfa.apply_at`). The resolver

* answered `0`: `ResolverSite`, as at a tail call (`RtOutApplyMfa.apply_raised_site`);
* ran a builtin and answered `beamc_xret`: the `CallInd` comes straight back with the result (`RtOutResolver.went`), and
  the source is past its row, the result in the destination (`ApplyMfaReturn.callApplyRow_both`);
* found an export or a local fun's code: the `CallInd` enters it (`enter`; `RtOutApplyEnter.enter_function`).

`out_callApply` is `RtcallClause.RtOut` there.
-/

namespace BeamcProofs.RouteB.Checker.RtOutCallApply

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifReturn (BifBack)
open BeamcProofs.CertCheck.BifVals (ApplyRow CallApplyRow bar_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called charge_keeps)
open BeamcProofs.CertCheck.TailVals (entered)
open BeamcProofs.CertCheck.WorldAhead (Ahead argsRepr_functional effect_of_call effect_of_quiet)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun
open BeamcProofs.RouteB.Checker.ApplyMfaRaise
open BeamcProofs.RouteB.Checker.ApplyMfaReturn
open BeamcProofs.RouteB.Checker.ApplyUnwrapRow
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf (cutLabels_of)
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.LeftArm (TailStep)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.RetArm (low_done)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa
open BeamcProofs.RouteB.Checker.RtOutResolver
open BeamcProofs.RouteB.Checker.RtOutRun
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr ctxWord heapView xWord xWord_lt)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a dynamic apply's call did where it is no tail call** (`StepFacts.out` there): the resolver ran a builtin,
the source past its row, or it raised, the source raising the same. `enter`: the case left, where the resolver's answer
is another function's entry. -/
theorem out_callApply (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (AL : ApplyLink P exportOf)
    {f0 : Nat} (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp)
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n : U32}
    (hcop : cl.op = .CallRt .ApplyMfa n)
    (nT : ¬ TailRes (P.W g) cl) (enter : ∀ j, k'.1 = j + 4 → Resolved P R.T.st j →
      R.T.st j = movePc (R.T.st k.1) cl.pos.val → (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret →
      (∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
        (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0) →
      RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
        (movePc (R.T.st k.1) cl.pos.val)) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inr ⟨n, hcop⟩
  -- the row
  obtain ⟨coll, next⟩ : (P.tbl.row (.rt .ApplyMfa)).collects = true ∧ (P.tbl.row (.rt .ApplyMfa)).resumes = .next := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl⟩
  have opP : ∀ q, P.prog.opAt g q = (P.W g).mf.ops.val[q]? := by
    intro q
    simp [MachEv.Prog.opAt, F.table.code]
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .ApplyMfa n) := by
    rw [opP]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .ApplyMfa) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  -- both sides at the call
  obtain ⟨vm, vf, vs, X⟩ := apply_at R0 S r hg G cs init here hop trav hI hp hx hl hk stack A he ra run stop pk hcop
  obtain ⟨⟨op, imm, args, roots, ws, hr⟩, b, j, sb, dst, m, fn, us, cRow⟩ := X.src.resolve_left fun h => nT h.1
  have hereS := X.here
  have al8 := (r.mem k.1 hin).al8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
  by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0
  · -- the call raised
    obtain ⟨i, -, hik, hsi, atR, hz⟩ := raised
    rw [hsi] at atR
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.rt .ApplyMfa) := by
      rw [ft]
      exact hcal
    have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step i (hin'.le hik))).2
    rw [hsi] at sat
    exact .resolver (apply_raised_site S hg BL K AL A.call hcop (s := movePc (R.T.st k.1) cl.pos.val) (hpid k.1 hin) ft rfl stack.1.2
      (callers k.1 cl.pos.val (.rt .ApplyMfa) hin (by rw [fk]; exact hcal) (fun h => h)) atR X
      (callApplyRow_step cRow X.md) (stack.2.2.2.2.1.keep pk.handlers pk.stack) hcalS sat hz)
  have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
  by_cases entered : ∃ j, k'.1 = j + 4 ∧ Resolved P R.T.st j ∧ R.T.st j = movePc (R.T.st k.1) cl.pos.val ∧
      (R.T.st (j + 1)).m.regs P.arch.retReg ≠ P.prog.xret
  · obtain ⟨j, h1, h2, h3, h4⟩ := entered
    exact enter j h1 h2 h3 h4 ret
  -- the resolver ran a builtin
  obtain ⟨j1, V⟩ := went S r x86 hg here hlt hin' hB nB br stack.1.1 A ho ret fun j h1 h2 h3 =>
    Classical.byContradiction fun h4 => entered ⟨j, h1, h2, h3, h4⟩
  obtain ⟨-, k4, hw, hfE, hpcE, _, _, hind⟩ := V.shape.resolve_left fun h => nT h.1
  have isXret : (R.T.st (j1 + 1)).m.regs P.arch.retReg = P.prog.xret :=
    Classical.byContradiction fun h => entered ⟨j1, k4, V.res, V.here, h⟩
  have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by omega)
  have hev : ev = R.T.ev j1 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · exact absurd he (Nat.ne_of_lt h)
    · rw [h]
      exact evs_at R.T V.lo (by omega) hin' (fun m a b => (V.pass m a b).call) fun m a b => (V.mid m a b).quiet
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .rt .ApplyMfa) (by rw [V.here, ft]; exact hcal)
    (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  obtain ⟨w₁, hh⟩ := terms_holds K sat
  have ran : ∀ {w₂}, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (.applyMfa .terms exportOf)
      (movePc (R.T.st k.1) cl.pos.val) (R.T.ev j1) w₂ (R.T.st (j1 + 1)) → ∃ m₀ f₀ a f xs evs c, vm = .atom m₀ ∧
        vf = .atom f₀ ∧ unwrapApply P.runtime m₀ f₀ vs = .call a f xs evs c ∧
        F0Builtin (P.prog.atomName a) (P.prog.atomName f) xs.length ∧ ∃ argWord v,
          BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st (j1 + 1)) (R.T.ev j1) w₂
            argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs.length xs v := by
    intro w₂ h
    obtain ⟨m₀, f₀, ea, ef, ans⟩ := X.answer AL h V.res.2
    rcases ans with ⟨a, f, xs, evs, c, hu, adm, -, argWord, v, back⟩ | ⟨-, -, _, _, Q⟩
    · exact ⟨m₀, f₀, a, f, xs, evs, c, ea, ef, hu, adm, argWord, v, back⟩
    · -- no function's x-entry is `beamc_xret`
      have at_ := Q.entry
      rw [isXret, S.xret] at at_
      cases at_
  obtain ⟨m₀, f₀, a, f, xs', evs, c', rfl, rfl, hu, adm, argWord, v, back0⟩ := ran hh
  have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
    rw [x86]
    exact PP.view
  have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) v := by
    rw [view]
    exact back0.word
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    refine noFail_ind F.table hfE hpcE hind (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) ?_
    rw [e0, hw]
    exact hv
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal coll).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  have up : dep g cl.pos.val = true :=
    cs.run.callRt g _ _ _ hopP (cs.run.up _ _ (cs.run.depth.callInd _ _ _ _ ((opP _).trans hind)))
  have CL := cutLabels_of (S.facts g hg) F.entry
  -- the machine's half
  obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
    arm stack A he ra hereS hcal next coll (.inr ⟨_, hcop⟩) named up V nf ⟨v, hv⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => by
      obtain ⟨a, _, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, resTy, -⟩ :=
        apply_pair R0 S hg G H hcop al8
      exact ⟨a, _, immB, xs, ro, ha, BS, resTy⟩)
    fun ci hs y y' a tpc sT spR ctxR => by
      refine ⟨tgtPc_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg
        (by rw [x86]; exact BeamcProofs.Sim.F0.archOk_x86) (by rw [x86]; decide) S.ret.rh
        (len := k'.1) ⟨S.thunk, S.xret, fun i h rs pk => r.xret i (hin'.le h) rs pk⟩ CL hlt (Nat.le_refl _) hin' hB nB
        br hs tpc sT (F.fwd ci hs) spR ctxR ho hr ret (fun i hi _ _ _ => by
          obtain rfl : i = j1 := by omega
          exact isXret), ?_⟩
      rw [seen_step F.table hs (F.fwd ci hs) sT ho hr]
      exact reads_asBack hw
  -- the source's half
  obtain ⟨-, buX, flX, ahX, modX, hmod, sameX⟩ :=
    own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) X.md A.pos.1 X.ahead adm rfl back0.repr
  have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
      argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v := ⟨back0.len, back0.adm, back0.repr, back0.step, hv⟩
  have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
      (R.T.ev j1) w₁ argWord (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) a f xs'.length xs' v := by
    rw [eA, eP, e4]
    exact back
  obtain ⟨tr', σ', hs1, land1, called, lane, er1, st1, hd1⟩ :=
    callApplyRow_both cRow X.md X.safe (by rw [e4]; exact hu) buX backX flX.1 flX.2 ahX modX sameX
  rw [e4] at called
  have hQ : Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev σ1 σ' := by
    refine Or.inl ⟨not_atTail cRow.hb cRow.hk cRow.pc,
      ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩, ?_⟩
    have free : σ1.frame.caught = none := by
      have pos := pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk
      obtain ⟨blk, rws, hb', hbe, hcode⟩ := cRow.code
      obtain rfl : sb = blk := Option.some.inj (cRow.hb.symm.trans hb')
      obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
      obtain ⟨rw', hrw, lowered⟩ := fwd j _ cRow.hk
      have er : rw' = .control (.callApply (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m)
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
          (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
          (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) := by
        simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
      have e : (P.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some rw' := by
        rw [← e5, X.md, cRow.pc]; exact hcode j rw' hrw
      rw [er] at e
      exact pos.none_at_row e (by intro h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h)
    have eqC : σ'.frame.caught = σ1.frame.caught := by
      obtain ⟨-, _, apart, -⟩ := ahX
      obtain ⟨-, ansX⟩ := backX.answer flX.1 flX.2 apart (modX.trans X.md.symm) sameX
      have hs' := hs1
      obtain ⟨trs, -, h0⟩ :=
        BeamcProofs.RouteB.Checker.ApplyUnwrapRow.applyStep_unwrapped (callApplyRow_step cRow X.md)
      have huX := hu
      rw [← e4] at huX
      rw [h0, huX] at hs'
      obtain ⟨c1, -, -, -⟩ := charge_keeps σ1 (P.X g).runtime 1
      rcases hb : (P.X g).runtime.bifStep σ1.process.world σ1.currentModule a f xs' with ⟨o, w, tb⟩
      rw [hb] at ansX
      simp only at ansX
      subst ansX
      simp only [BeamcProofs.RouteB.Checker.ApplyUnwrapRow.run, invokeResolved, buX, Runtime.callBif,
        Runtime.bifCall_of_no_ctx (BeamcProofs.Sim.F0.argsRepr_no_ctx sameX),
        show (σ1.charge (P.X g).runtime 1).2.currentModule = σ1.currentModule from rfl, c1, hb,
        returnCall, TracedStep.prepend] at hs'
      rw [← (TracedStep.next.inj hs').2]
      rfl
    refine stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.terms]; nofun) (by rw [K.terms]; rfl) sat PP own1
      stack pk st1 (fun h => hd1.trans h) free (.of_eq eqC) fun w₂ h => ?_
    rw [K.terms] at h
    obtain ⟨_, _, _, _, _, _, _, ea, ef, hu', -, _, v', b'⟩ := ran h
    cases ea
    cases ef
    cases hu.symm.trans hu'
    exact effect_of_call pk called ⟨_, .returned v', b'.len, b'.adm, b'.repr, b'.step⟩ adm hmod b'.repr
  exact .returned land _ (runs_core (Q := Answered P abiReal (P.X g) (StackR P abiReal R row) ks (R.T.st k'.1) ev) R0
    S hg hI H run stop hQ (fun R' st2 res held => .inl (callBack_row cRow.hb cRow.pc cRow.hk rfl cRow.ty held land1
      lane)) tgt) ent

end BeamcProofs.RouteB.Checker.RtOutCallApply
