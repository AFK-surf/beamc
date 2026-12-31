import BeamcProofs.CertCheck.BarNcKeepRun
import BeamcProofs.CertCheck.BifCmpStepRow
import BeamcProofs.CertCheck.BifCmpSwf
import BeamcProofs.CertCheck.EventZones
import BeamcProofs.CertCheck.InArenaWalk
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.GcRun

/-!
# GC-TGT on the run: the term comparison's step (LV; x86-64)

At a `B_BIFCMP` step of an accepted path the machine takes `BifCmp`'s row, which does not collect, and the walk opens an
epoch without room:

* `gcTgt_bif`: `StayTgt.gc`, the entry words unchanged (`cohAtP_bifcmp_at_step`, BIFCMP-WALK, then `gcTgt_bifcmp`);
* `pc_bif`: `StayTgt.pc` and `.ctxAddr`;
* `entry_bif`: the pending callers' half of the entry words (`EntryCsr`).

`BifStat` is what these ask of the function: the register roles of `cut_abi`, which `bifStat_of` reads off an accepted
`check_mach`.
-/

namespace BeamcProofs.RouteB.Checker.GcBifRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarNcKeepRun (InRoles)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.BifCmpWalk (WritesReg)
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.Coh (wArena_prefix)
open BeamcProofs.CertCheck.CutChecked (RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RegsIn (SIn SegWritesIn)
open BeamcProofs.CertCheck.SegprodBifCmp (RtOp)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.RouteB.Checker.AheadStay (StayOp)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EntryCsrOf (entryCsr_congr)
open BeamcProofs.RouteB.Checker.FrameChain (slots)
open BeamcProofs.RouteB.Checker.GcRun
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere entry_toNat)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type} {P : WProg World}

/-! ## The function's register roles -/

/-- **What the comparison's step asks of function `g`** (of the program and its certificate): the producer's registers
are x86-64's, and the walk starts from and writes registers with a role only. -/
structure BifStat (P : WProg World) (g : Nat) : Prop where
  roles : ∃ target, BeamcCore.CertCheck.mach.reg_info target = ok beamc_core.mach.X86_REGS ∧
    mach_verify.segprod.reg_roles target = ok (P.X g).abi.reg_roles
  regs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok (P.W g).p0.ri
  writes : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length),
    SegWritesIn (InRoles (P.X g).abi) (P.X g).segs.val[ci.val]
  start : ∀ {c : Nat} {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 w1 : U64} {st : certcheck_mach.MState}
    {env : alloc.vec.Vec U32} {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits},
    StartRun (P.X g).f (P.X g).cert (P.X g).abi (P.X g).bifs c ar0 w0 w1 ar st env rd lits →
      SIn (InRoles (P.X g).abi) st
  /-- the compiled program's atom names are the linked program's (`Top.General.atomNames_of_compileSpec`) -/
  names : BeamcProofs.RouteB.E2.TermCmp.AtomNames (P.X g).names.names P.prog

/-- **An accepted `check_mach` at `cut_abi`'s ABI gives it.** -/
theorem bifStat_of {g : Nat} {arA arA' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {vals : Slice BeamcCore.Opt.witness.ValFact}
    (hcm : certcheck_mach.path_check.check_mach arA (P.X g).f vals (P.X g).segs (P.X g).cert
      (P.X g).abi = ok (opt_verify.VALID, arA'))
    {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    (habi : certcheck_mach.path_check.cut_abi_lits target names fs np mask lts = ok (P.X g).abi)
    (x86 : BeamcCore.CertCheck.mach.reg_info target = ok beamc_core.mach.X86_REGS)
    (regs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok (P.W g).p0.ri)
    (names : BeamcProofs.RouteB.E2.TermCmp.AtomNames (P.X g).names.names P.prog) : BifStat P g where
  roles := ⟨target, x86, BeamcProofs.CertCheck.BarNcKeepRun.cut_abi_roles habi⟩
  regs := regs
  writes ci hs := fun j stp hj k hk rr hl =>
    ⟨rr, BeamcProofs.CertCheck.RegRoles.checkMach_segWrites hcm
      (List.getElem?_eq_getElem hs) j stp hj k hk rr hl, rfl⟩
  start h := BeamcProofs.CertCheck.BarNcKeepRun.sIn_start hcm habi h
  names := names

/-! ## The stack at a runtime call -/

theorem slots_head {prog : MachEv.Prog} (a : Nat) : ∀ frs : List MachFrame, a ∈ slots Arch.x86 prog a frs
  | [] => List.mem_singleton.mpr rfl
  | _ :: _ => List.mem_cons_self

/-- **At a runtime call the activation's entry SP is above the unmapped low words, and aligned.** -/
theorem pin_low {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (cs : CodeStatic P.prog P.tbl dep fl) (fc : Callee.FrameCert Arch.x86 P.prog) {t : MachEv.State World}
    (here : RunHere P dep t) {sym : beamc_core.mach.RtSym} {n : U32}
    (hop : P.prog.opAt t.func t.m.pc = some (.CallRt sym n)) {p : BitVec 64} {d : I64}
    (hsp : t.m.regs Arch.x86.spReg = p + d.bv)
    (en : BeamcProofs.RouteB.E2.EnterInv (P.prog.frameSize t.func) t d.val) :
    2 ^ 31 ≤ p.toNat ∧ p.toNat % 8 = 0 := by
  have top := here.frames.chain.top
  have lt := t.stackTop.isLt
  have win := here.probe.window cs.probe
  have big := here.probe.big
  have al := here.frames.align _ (slots_head _ t.frames)
  have f8 := fc.frame8 t.func
  have slot : entrySlot P.prog dep t = (t.m.regs Arch.x86.spReg).toNat + P.prog.frameSize t.func := by
    by_cases h0 : P.prog.frameSize t.func = 0
    · unfold entrySlot
      rw [h0]
      split <;> rfl
    · exact entrySlot_up (cs.run.callRt _ _ _ _ hop h0)
  have hd : d.bv.toInt = d.val := rfl
  rcases en with h0 | ⟨h0, -⟩
  · have e := entry_toNat (fs := 0) hsp (by rw [hd, h0]; rfl) (by omega)
    constructor <;> omega
  · have e := entry_toNat (fs := P.prog.frameSize t.func) hsp (by rw [hd, h0]) (by omega)
    constructor <;> omega

/-! ## The walk's step -/

/-- The step at a `B_BIFCMP` barrier is one the target side reads as the comparison's (`bifcmp_step`). -/
theorem bifcmp_step_true {s : opt_verify.seg.Segment} {k : U32} {a : opt_verify.seg.SymStep}
    (ha : s.steps.val[k.val]? = some a) {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro) :
    certcheck_mach.path_check.bifcmp_step s k = ok true := by
  have hcv : (UScalar.cast .Usize k).val = k.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt_verify.seg.SymStep) s.steps
      (UScalar.cast .Usize k) = ok a := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : s.steps[(UScalar.cast .Usize k).val]? = s.steps.val[(UScalar.cast .Usize k).val]? := rfl
    rw [e, hcv, ha]
  have lt := (List.getElem?_eq_some_iff.mp ha).1
  unfold certcheck_mach.path_check.bifcmp_step
  simp only [lift, bind_ok]
  split
  · rename_i h
    exfalso
    have h2 : (alloc.vec.Vec.len s.steps).val ≤ (UScalar.cast .Usize k).val := h
    rw [hcv] at h2
    have h3 : (alloc.vec.Vec.len s.steps).val = s.steps.val.length := by simp
    omega
  · rw [hidx, bind_ok, hk]
    show certcheck_mach.barrier_is_boundary mach_verify.segprod.B_BIFCMP = ok true
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq]
    simp

/-- An op of a boundary that is neither a branch nor a cold stub's is a runtime call or a stack check. -/
theorem rtOp_of_stay {op : beamc_core.mach.MachOp} (h : StayOp op) : RtOp op := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial

section Call
variable {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
  {c : Call W.mf W.sigs W.atoms} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
  {ro : alloc.vec.Vec opt_verify.seg.Loc}

/-- **At a `B_BIFCMP` step the producer's call is the comparison's**, and the step is the one it handed
back, its last. -/
theorem bif_handed (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro) (hop : RtOp c.op) :
    ∃ kc, c.op = .CallRt .BifCmp kc ∧
      c.r = .Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) a.writes) ∧
      LastOf c y.2.2.1.step.val := by
  obtain ⟨c', hc', o, -⟩ := I.get _ _ S.at_
  obtain rfl := Option.some.inj (S.call.symm.trans hc')
  obtain ⟨kc, hopk, hone, -⟩ := BeamcProofs.CertCheck.BifCmpStep.bifcmp_call o hop hk
  have hr : c.r = .Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) a.writes) := by
    have e := c.eq
    rw [hopk, hone] at e
    exact (Prod.mk.inj (Result.ok_injective e)).1.symm
  refine ⟨kc, hopk, hr, lastOf_callee S I hr (.inl ⟨_, _, hopk⟩) fun f n t h => ?_⟩
  rw [hopk] at h
  cases h

/-- **The walk reads the machine as it is** at the comparison and where it restarts. -/
theorem bif_seen {X : CutCtx World} {σt σt' : MachEv.State World} (S : StepTo W ci s y y' a c) (F : SegFwd s)
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    (last : LastOf c y.2.2.1.step.val) : seen X W ci σt y = σt ∧ seen X W ci σt' y' = σt' := by
  constructor
  · refine if_neg ?_
    rintro ⟨c2, h2, t, -⟩
    obtain rfl := Option.some.inj (S.call.symm.trans h2)
    have h := t.1
    rw [hr] at h
    cases h
  · obtain ⟨c', hc', -, -, first⟩ := S.follows F I last
    refine if_neg ?_
    rintro ⟨c2, h2, -, lt⟩
    obtain rfl := Option.some.inj (hc'.symm.trans h2)
    omega

/-- **The machine at the call**, from the walk's position: the pins and `EnterInv` at the call's offset. -/
theorem bif_pins {X : CutCtx World} {pin : EntryPin} {σt : MachEv.State World} (tpc : TgtPc X W pin ci σt y)
    (hc : W.C ci y.2.2.1.step.val = some c) {kc : U32} (hop : c.op = .CallRt .BifCmp kc)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) :
    σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧ σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv ∧
      BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt c.sp.val := by
  obtain ⟨-, hs, c1, d, -, -, hc1, pos, hctx, hsp, hen, -⟩ := tpc
  obtain rfl := Option.some.inj (hc1.symm.trans hc)
  have hd : c1.sp = d := by
    rcases pos with ⟨h, -⟩ | h | ⟨-, -, cond, l, _, h, -⟩
    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
    · have h' := h.1.1
      rw [hr] at h'
      cases h'
    · rw [hop] at h
      cases h
  subst hd
  exact ⟨hctx, hsp, hen⟩

end Call

/-- **The walk's state after the comparison's iteration**: in the arena, its terms the old ones, its epoch without room,
and its event the step's. -/
theorem bif_iter (R0 : Reads) {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {j : U32}
    (hi : Iter s choices y (ar, st, cur, .Gc j, false)) {a : SymStep}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some a) {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (ia : InArena (y.1, y.2.1)) (fa : Facts ar) :
    st.terms = y.2.1.terms ∧ ¬ st.room > 0#i64 ∧ j = y.2.2.1.step := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have h := hi
  unfold Iter at h
  rw [hy] at h
  obtain ⟨a1, A0, S0, S1, hr, hw, ht, room, ev⟩ :=
    BeamcProofs.CertCheck.EventZones.bifcmp_shape s choices a h hstp hk fun _ _ => nofun
  have no0 : A0.overflow = false :=
    BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R0 hw) fa.2.2.1
  have ia0 : InArena (A0, S0) :=
    BeamcProofs.CertCheck.SubstBound.inArena_sstep (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R0 hr) no0 ia
  have same := BeamcProofs.CertCheck.YoungBelowHeap0.applyWrites_regionSame R0 ia0.1 fa.2.2.1 hw
  have res := (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R0 hr).1.2.2.2.2.2.2.2.1
  refine ⟨ht.trans (same.2.2.1.trans res), room, by cases ev; rfl⟩

/-! ## On the run -/

section Run
variable {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

variable (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
  (G : MoveStat P g) (B : BifStat P g) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {k0 i c : Nat}
  {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k') {eC : Nat → BitVec 64}
  {pin : EntryPin} {π' : Nat → Nat} {σs : State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {w0 : U64} {tr : List (Nat × Nat)} (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
  (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
  (hb : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) pi ci ar0 w0 y psT)
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {j : U32} (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
    (ar, st, cur, .Gc j, false))
  (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Gc j) =
    ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
  {a : SymStep} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (sT : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y (restart ar2 st2 cur2) a cl) {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
  (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)

include S r hg hop hs hb sT hk in
/-- **The machine takes the comparison's row** at a `B_BIFCMP` step. -/
theorem bif_row (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op) :
    ∃ kc i tr, cl.op = .CallRt .BifCmp kc ∧
      cl.r = .Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) a.writes) ∧
      LastOf cl y.2.2.1.step.val ∧ P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .BifCmp) ∧
      InLen R.T.len (i + 1) ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧
      MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row (.rt .BifCmp))
        (movePc (R.T.st k.1) cl.pos.val) tr (R.T.st k'.1) := by
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  obtain ⟨kc, hopk, hr1, last⟩ := bif_handed sT ((S.fn g hg).table.inv ci hs) hk (rtOp_of_stay st')
  have hcal := (callee_at S hg cl).1 _ _ hopk
  obtain ⟨i, tr, -, -, hin, hsi, -, sat, -⟩ := row_run S r hg hop he run tpc sT.call hcal
    (by rintro (h | h | h) <;> cases h)
  exact ⟨kc, i, tr, hopk, hr1, last, hcal, hin, hsi, sat⟩

include S r hg hop hs hb sT x86 hk in
/-- **`StayTgt.pc` and `.ctxAddr` at the comparison's step**, with the pending frames unchanged. -/
theorem pc_bif (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op) :
    TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) ∧
      (R.T.st k'.1).proc.ctxAddr = (R.T.st k.1).proc.ctxAddr ∧ (R.T.st k'.1).frames = (R.T.st k.1).frames := by
  have F := S.fn g hg
  have I := F.table.inv ci hs
  obtain ⟨eA, -⟩ := S.shared g hg
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id hb
  obtain ⟨kc, i', tr', -, hr1, -, hcal, -, -, sat⟩ := bif_row S r hg hop hs hb sT hk he run st'
  have next : (P.tbl.row (.rt .BifCmp)).resumes = .next := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  have ri := (I.lp _ _ sT.call).2.ri
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hlt, hin, hB, nB⟩ : k.1 < k'.1 ∧ InLen R.T.len k'.1 ∧ MacroBounds.B P R.T.st k'.1 ∧
        ∀ j, k.1 < j → j < k'.1 → ¬ MacroBounds.B P R.T.st j := by
      rcases id hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, -⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [r.B] at hB nB
        exact ⟨hlt, (WTrace.hop_in hop).2, hB, nB⟩
    exact tgtPc_row (τ := EmptyWire.trajOf R) r.frames r.pc S.thunk F.table S.shared
      (cutLabels_of (S.facts g hg) F.entry) hg hlt hin hB nB run hs tpc sT (F.fwd ci hs)
      (by rw [ri, eA]; exact F.ri.1) (by rw [ri, eA]; exact F.ri.2) hr1 hcal
      (by rintro (h | h | h) <;> cases h) next
  · unfold MachEv.RowSat at sat
    exact sat.2.2.2.2.2.2.2.2.1
  · unfold MachEv.RowSat at sat
    have h := sat.1
    rw [next] at h
    exact h.2.2.1

variable {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
  (cs : CodeStatic P.prog P.tbl dep fl) (here : RunHere P dep (movePc (R.T.st k.1) cl.pos.val))

include S r hg hop hs hb sT hk x86 here in
/-- **The machine's heap view only grows** across the comparison. -/
theorem view_bif (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op) :
    (MachEv.heapView P.arch P.prog (R.T.st k.1)).Le (MachEv.heapView P.arch P.prog (R.T.st k'.1)) := by
  obtain ⟨kc, i', tr', -, -, -, -, -, -, sat⟩ := bif_row S r hg hop hs hb sT hk he run st'
  have hc : (P.tbl.row (.rt .BifCmp)).collects = false := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  exact sat.viewLe_of_nc hc fun _ => here.extra

include S r hg hop hs hb sT hk x86 here in
/-- **`EntryCsr` across the comparison** (`ExitFacts.runs`): the entry words are unchanged. -/
theorem entry_bif (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (st' : StayOp cl.op) {ks : List (Kont World)}
    {σa : State World} (stack : CalleeRun.StackK P abiReal R row (CalleeRun.SiteOk P.arch abiReal P.prog)
      (Callee.AtCall P.arch P.prog) ks σa (R.T.st k.1))
    (ent : EntryCsr P abiReal eC ks (R.T.st k.1)) : EntryCsr P abiReal eC ks (R.T.st k'.1) := by
  refine entryCsr_congr (fun _ _ => rfl) S.ret.fc (view_bif S r x86 hg hop hs hb sT hk here he run st')
    (fun kt hkt => ?_) ent
  obtain ⟨site, top⟩ := top_of_stack stack kt hkt
  obtain ⟨kc, i', tr', -, -, -, -, -, -, sat⟩ := bif_row S r hg hop hs hb sT hk he run st'
  have next : (P.tbl.row (.rt .BifCmp)).resumes = .next := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  have hc : (P.tbl.row (.rt .BifCmp)).collects = false := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    rfl
  have fc := S.ret.fc
  have top' := AheadStay.kept_move (q := cl.pos.val) top
  rw [x86] at fc site top' sat ⊢
  exact fun i x b hi hx hl =>
    KeptStep.slots_row (StoreRun.tblFacts_of S) fc here.frames here.extra next hc sat site top' i x b hi hx hl

include S r x86 hg G B frame hop hr hpc hs hT hb hi hte fa2 sT hk cs here in
set_option maxHeartbeats 3000000 in
/-- **`StayTgt.gc` and `.mv` at the comparison's step**: the entry words are unchanged. -/
theorem gcTgt_bif (R0 : Reads) (epo : EpochOpens R) (ha : R.ATrav k0 (i + 1) k') {f0 : Nat}
    (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0)) (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
    (st' : StayOp cl.op) :
    GcTgt (ValOf (P.X g) c σs (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)) pi ci ar0 w0
        (P.pw g k0 pi ar0 w0) y psT)
      (P.X g) eC eC pin (P.W g) ci (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) (R.T.st k.1) (R.T.st k'.1) y
      (restart ar2 st2 cur2) psT ps' ∧
    MovedCross (P.X g) eC eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps' := by
  have view := view_bif S r x86 hg hop hs hb sT hk here he run st'
  have F := S.fn g hg
  have I := F.table.inv ci hs
  obtain ⟨eA, eP, -, eR, -, eF⟩ := S.shared g hg
  obtain ⟨kc, i', tr', hopk, hr1, last, hcal, hin, hsi, sat⟩ := bif_row S r hg hop hs hb sT hk he run st'
  obtain ⟨_, _, _, -, -, ⟨-, -, sm, -⟩, -, ⟨-, alive⟩, -, tpc⟩ := hb
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  obtain ⟨hctx, hsp, hen⟩ := bif_pins tpc sT.call hopk hr1
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep := tgt_gc_epoch R0 hy hi hte
  obtain ⟨e1, e2, -⟩ := gc_event_same R0 hte
  have hA := hr.2.1
  have ht := hr.2.2.1
  have hlt := hr.2.2.2.1
  have hT1 : TgtAt (P.X g) pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits := by
    obtain ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, w⟩ := hT
    exact ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, .event (.iter w hi) hte⟩
  have hTi : TgtAt (P.X g) pi ci ar0 w0 (i + 1) (ar, st, cur, .Gc j, false) psT lits := by
    obtain ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, w⟩ := hT
    exact ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, .iter w hi⟩
  have hL2 := EmptyWire.leaves_at hA ht hlt hT1 rfl
  have hL := EmptyWire.leaves_at hA ht (by omega) hT hy
  have fa : Facts ar := by rw [← e1]; exact fa2
  have fay := (EmptyWire.facts_at hA ht (by omega) hT hy).1
  have pre := F.grow i pi ci ar0 w0 y psT lits hA hT
  have iay : InArena (y.1, y.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT (.inl hy) fay).1
  have iaz : InArena (ar, st) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hTi (.inr fun _ h => by cases h) fa).1
  obtain ⟨terms, room, ej⟩ := bif_iter R0 hi sT.at_ hk iay fa
  have hmem := memKept_run hr hpc hs hT hi hte R0 epo ha (by rw [ej]; exact bifcmp_step_true sT.at_ hk)
  have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA ht hlt hT hpc hs hi hte).1
  have swf := BeamcProofs.CertCheck.BifCmpSwf.segWF_bifcmp
    (fun a n h => fay.1 a n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix pre) h)) (G.chk ci hs)
    (wArena_prefix pre) sT.at_
  have sin : SIn (InRoles (P.X g).abi) y.2.1 := by
    obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, al, hsr, _, _, _, hsm, _, w⟩ := hT
    have hst : SIn (InRoles (P.X g).abi) stM0 := by
      have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfM
      have hr : stM0.regs = st0.regs := congrArg (·.regs) hfM
      have hh : stM0.heap_reg = st0.heap_reg := congrArg (·.heap_reg) hfM
      have h0 : SIn (InRoles (P.X g).abi) st0 := B.start hsr
      exact ⟨fun r y ⟨e, he, h1, h2⟩ => h0.1 r y ⟨e, by rw [← hr]; exact he, h1, h2⟩,
        by rw [hh]; exact h0.2⟩
    exact BeamcProofs.CertCheck.RegsIn.regsIn_run _ R0 w (.inl hy) (B.writes ci hs) hL hst
  have ri := (I.lp _ _ sT.call).2.ri
  have M := r.mem k'.1 (WTrace.hop_in hop).2
  have fc := S.call.fc
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  -- the third argument is a constant the producer read off the ops before the call
  have h3 : ∀ q ex, cl.pB.ri.args.val[3]? = some q →
      mach_verify.segprod.const_before (P.W g).mf cl.pos q = ok (some ex) →
      (movePc (R.T.st k.1) cl.pos.val).m.regs q.val = BitVec.ofNat 64 ex.val := by
    intro q ex _ h2
    obtain ⟨j0, hj0, line, v⟩ := BeamcProofs.RouteB.E2.const_before_value_straight h2
    obtain ⟨mm, lr, hm, -⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := R.T.st) (ev := R.T.ev) (K := i')
      (pos := cl.pos.val) (F := g) (fun n hn => R.T.step n (hin.le (by omega))) init
      (RowStep.running_of_step (R.T.step i' hin)) (by rw [hsi]; exact hf) F.table.code (by rw [hsi]; rfl) hj0.le line
      (fun l h => by
        rw [cl.atOp, hopk] at h
        cases h)
      (fun cal h => by
        rw [hcal] at h
        cases h
        rw [htbl]
        exact fun e => by cases e)
    rw [← hsi, hm, v mm lr]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt ex.bv.isLt).symm)
  rw [x86] at fc
  have hsp4 : (movePc (R.T.st k.1) cl.pos.val).m.regs Arch.x86.spReg = pin.sp + cl.sp.bv := by
    have h := hsp
    rw [ri, F.ri.1, x86] at h
    exact h
  have low := pin_low cs fc here (sym := .BifCmp) (n := kc)
    (by
      show P.prog.opAt (R.T.st k.1).func cl.pos.val = _
      rw [hf]
      unfold MachEv.Prog.opAt
      rw [F.table.code]
      exact cl.atOp.trans (congrArg some hopk)) hsp4
    (by
      show BeamcProofs.RouteB.E2.EnterInv (P.prog.frameSize (R.T.st k.1).func) _ _
      rw [hf, frame]
      exact hen)
  -- the row's stack bounds and `ctx`
  obtain ⟨top, lo, ca⟩ : (R.T.st k'.1).stackTop = (R.T.st k.1).stackTop ∧
      (R.T.st k'.1).stackLo = (R.T.st k.1).stackLo ∧
      (R.T.st k'.1).proc.ctxAddr = (R.T.st k.1).proc.ctxAddr := by
    have h := sat
    unfold MachEv.RowSat at h
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  rw [htbl, x86] at sat
  have hregs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok cl.pB.ri := by rw [ri]; exact B.regs
  obtain ⟨hret, hargs⟩ := BeamcProofs.CertCheck.BifCmpEff.x86_conv hregs
  obtain ⟨target, hri, hroles⟩ := B.roles
  have keep := BeamcProofs.CertCheck.SegprodBifCmp.keepRoles_bifcmp I hri B.regs hroles sT.at_ hk
    (fun c' hc' => by
      obtain rfl := Option.some.inj (sT.call.symm.trans hc')
      exact rtOp_of_stay st')
    (BeamcProofs.CertCheck.SegprodBifCmp.keep_of_rowSat sat rfl rfl
      (by
        show Arch.x86.heapReg ∈ [Arch.x86.heapReg, Arch.x86.redsReg] ∧
          Arch.x86.redsReg ∈ [Arch.x86.heapReg, Arch.x86.redsReg]
        simp) B.regs)
  obtain ⟨seenA, seenB⟩ := bif_seen (X := P.X g) (σt := R.T.st k.1) (σt' := R.T.st k'.1) sT (F.fwd ci hs) I hr1
    last
  have seenB' : seen (P.X g) (P.W g) ci (R.T.st k'.1)
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) = R.T.st k'.1 := seenB
  have h := hi
  unfold Iter at h
  rw [hy] at h
  refine ⟨?_, movedCross_bifcmp CutStepGlue.gcGrows hT hpc hs alive hi hte fa2 sT.at_ hk F.call.lk F.call.lf F.edge.heap
    F.edge.ret (by rw [eA]; exact (r.mem k.1 (WTrace.hop_in hop).1).al8)
    (by
      have hm := r.mem k.1 (WTrace.hop_in hop).1
      rw [eA]
      exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))⟩
  have view' : (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)).Le
      (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) := by rw [eA, eP]; exact view
  have omem' : MachEv.OffInMem (P.X g).prog (R.T.st k'.1) := by rw [eP]; exact M.omem
  have hmem' : (P.ma g k0 pi ar0 w0).Carries y.2.1.epoch.val st.epoch.val (R.T.st k'.1).m.mem := by rw [← e2]; exact hmem
  refine gcTgt_bifcmp CutStepGlue.gcGrows hi hte (by rw [ej]; exact bifcmp_step_true sT.at_ hk)
    (by rw [← e2, hep]) terms alive ?_ view' omem' hmem' room
    (fun m m' _ hm' => by
      have hm'eq : m' = (R.T.st k'.1).m.mem := Option.some.inj (hm'.symm.trans hmem'.1)
      subst hm'eq
      exact BeamcProofs.CertCheck.MovedWords.le_trim
        ⟨fun a x h => view'.1 a x (BeamcProofs.CertCheck.MovedWords.trim_le.1 a x h),
         fun _ bs h => view'.2.1 _ bs (by exact h),
         view'.2.2⟩
        fun a x h => BeamcProofs.RouteB.Cut.Word.heapView_in_mem omem' a x
          (view'.1 a x (BeamcProofs.CertCheck.MovedWords.trim_le.1 a x h))) ?_
  · intro Zn vn npin _ hco hzi
    rw [seenA] at hco
    rw [seenB']
    exact BeamcProofs.CertCheck.BifCmpStepRow.cohAtP_bifcmp_at_step (abi := abiReal) (prog := P.prog) (tbl := P.tbl)
      (runtime := P.runtime) (Y := (P.X g).syms) (entryCsr := eC) (pin := pin)
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) (fun _ h => h.1)
      (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) a h sT.at_ hk I
      (by rw [F.ri.1, x86]) ⟨pre, fun h => by rw [F.room] at h; cases h⟩ sT.call (rtOp_of_stay st') (d := cl.sp)
      (fun _ => movePc (R.T.st k.1) cl.pos.val) (fun _ => []) 0 0 (fun n hn => absurd hn (Nat.not_lt_zero n))
      (by
        show P.prog.funcs[(R.T.st k.1).func]? = _
        rw [hf]
        exact F.table.code)
      (by
        show P.prog.frameSize (R.T.st k.1).func = _
        rw [hf]
        exact frame)
      (AbsorbS.refl _) hctx hsp hen hco fa iaz nnv (fun _ _ => nofun) sat (fun _ _ hz => hzi.stack_in hz) fc.fits low.1
      low.2
      (by
        show BeamcProofs.RouteB.E2.TermCmp.viewCmp (P.X g).names.names (P.X g).runtime.termCmpWord = _
        rw [eR])
      B.names
      (by
        rw [eA, eP, x86]
        exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
      hret (fun n q hq => hargs _ n q hq) h3 sin ((B.writes ci hs).at sT.at_) (by rw [← e1]; exact hL2)
      (fun q hq hw => keep q hq fun n hn q' hl e =>
        hw ⟨_, by rw [BeamcProofs.Ssa.deref_val]; exact List.getElem_mem hn, q', hl, e⟩)
      swf sm (by rw [← e2]; exact hmem)
  · intro Zn hzi
    refine BeamcProofs.CertCheck.ZonesDrop.zonesIn_dropAlloc hzi lo top ca ?_ ?_
    · rw [F.mabi]
      exact Nat.le_trans M.sep.2.2.2.1 M.sep.1
    · intro a w hc
      have hm := r.mem k.1 (WTrace.hop_in hop).1
      obtain ⟨hw, h1, h2, ht⟩ := hzi.cursor a w hc
      have hf := hm.sep.2.2.2.2.2 a (by simpa [F.mabi] using h1) (by rw [F.mabi] at h2; omega)
      have htr := ht a (Nat.le_refl a) (by omega)
      rw [hf] at htr
      cases htr

end Run

end BeamcProofs.RouteB.Checker.GcBifRun
