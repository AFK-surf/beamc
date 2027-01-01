import BeamcProofs.CertCheck.BarNcKeepRun
import BeamcProofs.CertCheck.BifCmpStepRow
import BeamcProofs.CertCheck.BifCmpSwf
import BeamcProofs.CertCheck.CmpOperands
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
    (∃ (S1 st3 : certcheck_mach.MState), certcheck_mach.name_known ar { S1 with flags := ssa_sym.sym.NONE } = ok st3 ∧
      st.terms = st3.terms ∧ st.tags = st3.tags ∧ st.sizes = st3.sizes ∧ S1.terms = y.2.1.terms ∧
      S1.epoch = y.2.1.epoch) ∧
    ¬ st.room > 0#i64 ∧ j = y.2.2.1.step := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have h := hi
  unfold Iter at h
  rw [hy] at h
  obtain ⟨a1, A0, S0, S1, st3, hr, hw, hnk, ht, htg, hsz, room, ev⟩ :=
    BeamcProofs.CertCheck.EventZones.bifcmp_shape_full s choices a h hstp hk fun _ _ => nofun
  have no0 : A0.overflow = false :=
    BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R0 hw) fa.2.2.1
  have ia0 : InArena (A0, S0) :=
    BeamcProofs.CertCheck.SubstBound.inArena_sstep (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R0 hr) no0 ia
  have same := BeamcProofs.CertCheck.YoungBelowHeap0.applyWrites_regionSame R0 ia0.1 fa.2.2.1 hw
  have res := (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := ⟨alloc.vec.Vec.new _⟩) R0 hr).1
  have hepS1 : S1.epoch = y.2.1.epoch :=
    (BeamcProofs.CertCheck.WalkEpoch.applyWrites_epoch R0 hw).trans res.2.2.2.2.1
  refine ⟨⟨S1, st3, hnk, ht, htg, hsz, same.2.2.1.trans res.2.2.2.2.2.2.2.1, hepS1⟩, room, by cases ev; rfl⟩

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
  have tf := StoreRun.tblFacts_of S x86
  rw [x86] at fc site top' sat ⊢
  exact fun i x b hi hx hl =>
    have es := (RunSites.entrySlot_of_run here.frames top'.frames).2
    have ge : ((movePc (R.T.st k.1) cl.pos.val).m.regs MachEv.Arch.x86.spReg).toNat ≤
        RunFrames.entrySlot P.prog dep (movePc (R.T.st k.1) cl.pos.val) := by
      unfold RunFrames.entrySlot; exact Nat.le_add_right _ _
    CalleeRun.sameRoots_nc hc (fun _ _ ⟨_, _, hw, _⟩ => by rw [tf.noSlots (.rt .BifCmp) _ (by nofun) (by nofun)] at hw; cases hw)
      Callee.saveLayout_x86 fc site.chain top'.lims.1 (by omega) (CallContract.rowSat_callBack sat next here.extra) i x b hi hx hl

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
  have hT1 : ∃ lits', TgtAt (P.X g) pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits' := by
    obtain ⟨y', ps'', lits', hT', hy', -, -⟩ :=
      BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ht (i + 1) hlt
    have hpx : pi.val < (P.X g).cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := hT; exact hpx
    obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ :=
      BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hs hT hT'
    cases w' with
    | iter hz hi' =>
      obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hy (BeamcProofs.RouteB.Checker.Walk.iter_running hi')
      have := BeamcProofs.CertCheck.RetWord.iter_det hi hi'
      rw [this] at hy'; cases hy'
    | event hz hte_ hsmf_ =>
      cases hz with
      | iter hz' hi' =>
        obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz' hy (BeamcProofs.RouteB.Checker.Walk.iter_running hi')
        have ed := BeamcProofs.CertCheck.RetWord.iter_det hi hi'
        simp only [Prod.mk.injEq] at ed
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := ed
        rw [hte] at hte_
        simp only [Result.ok.injEq, Prod.mk.injEq] at hte_
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hte_
        obtain ⟨rfl, -⟩ := hsmf_.nonbranch (by simp)
        exact ⟨lits', hT'⟩
  obtain ⟨lits', hT1⟩ := hT1
  have hTi : TgtAt (P.X g) pi ci ar0 w0 (i + 1) (ar, st, cur, .Gc j, false) psT lits := by
    obtain ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, w⟩ := hT
    exact ⟨a1, b1, c1, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, .iter w hi⟩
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
    obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0, hsr, _, _, _, hsm, _, _, hasp, -, w⟩ := hT
    have hst : SIn (InRoles (P.X g).abi) st2s := by
      have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfM
      obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
      have hr : st2s.regs = st0.regs := by rw [hst2s]; exact congrArg (·.regs) hfM
      have hh : st2s.heap_reg = st0.heap_reg := by rw [hst2s]; exact congrArg (·.heap_reg) hfM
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
  have h_fk := BeamcProofs.CertCheck.TagsWalk.iter_factsKept_of_not_gc
    (y' := (ar, st, cur, certcheck_mach.Ev.Gc j, false)) (Reads.ofState (R.T.st k.1).m) hi
    (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun stp hstp sp ro ke rm hk' => by
      have hi' : certcheck_mach.next_event_loop.body (P.X g).segs.val[ci.val]
          (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y.1 y.2.1 y.2.2.1 y.2.2.2.1 true =
          ok (ControlFlow.cont (ar, st, cur, certcheck_mach.Ev.Gc j, false)) := by
        unfold Iter at hi; rwa [hy] at hi
      have ek := BeamcProofs.CertCheck.CutWalk.iter_gc_step _ _ stp hi' hstp hk'
      have hb' : certcheck_mach.path_check.bifcmp_step (P.X g).segs.val[ci.val] j = ok true := by
        rw [ej]; exact bifcmp_step_true sT.at_ hk
      unfold certcheck_mach.path_check.bifcmp_step at hb'
      obtain ⟨ci', hci', hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
      dsimp only at hb'
      split at hb'
      · simp at hb'
      · obtain ⟨i3, hi3, hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
        obtain ⟨stp', hidx, hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
        obtain ⟨hlt3, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hcv : i3.val = y.2.2.1.step.val := by
          have := congrArg UScalar.val (Result.ok_injective hi3).symm
          rw [ek] at this
          simpa [lift] using this
        have e2' : (P.X g).segs.val[ci.val].steps.val[i3.val]? = some stp := by rw [hcv]; exact hstp
        have est : (P.X g).segs.val[ci.val].steps.val[i3.val] = stp := by
          rw [List.getElem?_eq_getElem hlt3] at e2'; exact Option.some.inj e2'
        rw [est, hk'] at hb'
        cases Result.ok_injective hb')
  obtain ⟨S1, st3, hnk, htm, htg, hsz, hS1t, hS1ep⟩ := terms
  have hsub := (gc_event_same R0 hte).2.2
  have hpreY : y.1.nodes.val <+: ar.nodes.val :=
    (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
      (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)).1
  have hpre : y.1.nodes.val <+: ar2.nodes.val := by rw [e1]; exact hpreY
  have old := BeamcProofs.CertCheck.AliveCollect.aliveVal_bifcmp hte
    (by rw [ej]; exact bifcmp_step_true sT.at_ hk) (by rw [← e2]; exact hep.symm)
  intro Zn vn npin vo hco hzi
  rw [seenA] at hco
  have co0 := BeamcProofs.CertCheck.BifCmpStepRow.cohAtP_bifcmp_at_step (abi := abiReal) (prog := P.prog) (tbl := P.tbl)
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
  rw [← seenB'] at co0
  have co1 := (BeamcProofs.CertCheck.ZonesDrop.cohAtP_dropAlloc room co0).viewMono (by rw [eA, eP]; exact view)
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci_, ecm, ema, evn, pn, hp⟩ := co1
  classical
  let npin' (x : Nat) : Option (BitVec 64) :=
    match npin x with
    | some w => some w
    | none => if (∃ t ∈ st.terms.val, t.val = x ∧ x < ar.nodes.val.length) ∧
        ¬ (BeamcProofs.CertCheck.PendPin.Pend ps' x ∧ ∀ j, y.1.nodes.val[x]? ≠ some (.Fresh j))
      then some (ρ x) else none
  have hmore : ∀ x w, npin x = some w → npin' x = some w := fun x w hw => by simp [npin', hw]
  have hpn' : BeamcProofs.CertCheck.Walk.Pinned npin' ar.nodes.val.length ρ := by
    intro x w hw
    dsimp only [npin'] at hw
    cases hpx : npin x with
    | some w0 =>
      rw [hpx] at hw; cases hw
      exact pn x w hpx
    | none =>
      rw [hpx] at hw
      by_cases hex : (∃ t ∈ st.terms.val, t.val = x ∧ x < ar.nodes.val.length) ∧
          ¬ (BeamcProofs.CertCheck.PendPin.Pend ps' x ∧ ∀ j, y.1.nodes.val[x]? ≠ some (.Fresh j))
      · rw [if_pos hex] at hw; cases hw
        obtain ⟨t, -, rfl, hlt'⟩ := hex.1
        exact ⟨hlt', rfl⟩
      · rw [ite_eq_right hex] at hw; cases hw
  have hvf : BeamcProofs.CertCheck.CutWalk.ViewFacts (P.X g).f (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn)
      npin' ar st E.view := by
    refine ⟨hp.2.known.1.1, fun t ht' => ?_⟩
    obtain ⟨Tnk, -, hst3⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
    have hst3_t : st3.terms = Tnk := by rw [hst3]
    have hst3_tg : st3.tags = S1.tags := by rw [hst3]
    have hst3_sz : st3.sizes = S1.sizes := by rw [hst3]
    by_cases hmem0 : t ∈ y.2.1.terms.val
    · rcases hp.2.known.1.2 t hmem0 with ⟨u, hu, ty⟩ | ⟨hk0, w, x, hw, hrep, ho⟩
      · exact .inl ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? hpreY hu, ty⟩
      · exact .inr ⟨hk0.mono hpreY, w, x, (hmore _ _ hw).trans rfl, hrep, ho.keep h_fk⟩
    · have ht3 : t ∈ st3.terms.val := by rw [← htm]; exact ht'
      obtain ⟨known, hkt, hmem_k, hsub_t⟩ : ∃ known, certcheck_mach.known_terms ar { S1 with flags := ssa_sym.sym.NONE } = ok known ∧
          (∃ tg sz, (t, tg, sz) ∈ known.val) ∧ (∀ b ∈ S1.terms.val, b ∈ st3.terms.val) := by
        unfold certcheck_mach.name_known at hnk
        obtain ⟨known, hkt, hnk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnk
        refine ⟨known, hkt, ?_⟩
        unfold certcheck_mach.name_known_loop at hnk
        have hloop := BeamcProofs.Opt.Escape.loop_success _
          (fun s : certcheck_mach.MState × Usize =>
            (∀ x ∈ s.1.terms.val, x ∈ S1.terms.val ∨ ∃ tg sz, (x, tg, sz) ∈ known.val) ∧
            (∀ b ∈ S1.terms.val, b ∈ s.1.terms.val))
          (fun r : certcheck_mach.MState =>
            (∀ x ∈ r.terms.val, x ∈ S1.terms.val ∨ ∃ tg sz, (x, tg, sz) ∈ known.val) ∧
            (∀ b ∈ S1.terms.val, b ∈ r.terms.val))
          (by
            rintro ⟨s, i'⟩ y' ⟨inv, sub⟩ step
            unfold certcheck_mach.name_known_loop.body at step
            try dsimp only at step
            split at step
            · obtain ⟨⟨w, tg, sz⟩, hidx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
              have hw : (w, tg, sz) ∈ known.val := by rw [← hv.symm]; exact List.getElem_mem hl
              obtain ⟨b0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              obtain ⟨v0, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
              refine ⟨fun x hx => ?_, fun b hb => ?_⟩
              · split at hbr
                · have := Result.ok_injective hbr; subst this; exact inv x hx
                · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr] at hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact inv x hx
                  · rw [List.mem_singleton] at hx; subst hx; exact .inr ⟨tg, sz, hw⟩
              · split at hbr
                · have := Result.ok_injective hbr; subst this; exact sub b hb
                · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr]
                  exact List.mem_append_left _ (sub b hb)
            · cases Result.ok_injective step)
          (by
            rintro ⟨s, i'⟩ y' ⟨inv, sub⟩ step
            unfold certcheck_mach.name_known_loop.body at step
            try dsimp only at step
            split at step
            · obtain ⟨⟨w, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              obtain ⟨b0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              obtain ⟨v0, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
            · cases Result.ok_injective step; exact ⟨inv, sub⟩)
          _ _ ⟨fun x hx => .inl hx, fun _ hb => hb⟩ hnk
        exact ⟨(hloop.1 t ht3).resolve_left (by rwa [hS1t]), hloop.2⟩
      obtain ⟨tg, sz, hk_mem⟩ := hmem_k
      have hfull := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt (t, tg, sz) hk_mem
      have hnt_ns : (∀ e ∈ S1.tags.val, e.1 ≠ t) ∧ (∀ e ∈ S1.sizes.val, e.1 ≠ t) :=
        hfull.2.1.resolve_left (by dsimp only; rwa [hS1t])
      have hik := BeamcProofs.CertCheck.FinishBarrier.known_terms_is_known hkt (t, tg, sz) hk_mem
      have hlf := BeamcProofs.CertCheck.FinishBarrier.known_terms_is_load_or_fresh hkt (t, tg, sz) hk_mem
      have hwn : WordNode ar t.val := by
        rcases hlf with ⟨a0, ep0, ha0⟩ | ⟨k0, hk0⟩
        · exact .inr ⟨a0, ep0, ha0⟩
        · exact .inl ⟨k0, hk0⟩
      have hfk_S1 : BeamcProofs.CertCheck.FactDefs.FactsKept y.2.1 { S1 with flags := ssa_sym.sym.NONE } :=
        ⟨by simpa [htg, hst3_tg] using h_fk.1, by simpa [hsz, hst3_sz] using h_fk.2⟩
      have hmemAt : E.memAt st.epoch.val = some (R.T.st k'.1).m.mem :=
        by rw [ema]; rw [← e2]; exact hmem.1
      have hvw_m : ∀ a0 w0, E.view.stable a0 = some w0 → BeamcProofs.Sim.Memory.words (R.T.st k'.1).m.mem a0 = some w0 :=
        fun a0 w0 hw0 => BeamcProofs.RouteB.Cut.Word.heapView_in_mem M.omem a0 w0 (vw.1 a0 w0 hw0)
      have hlin : BeamcProofs.RouteB.Cut.Word.LitsIn (P.X g).linked ar := by
        obtain ⟨y1, q1, l1, t1, r1, -, -, -, li⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_factsL hA ht (i + 1) hlt
        have hpx : pi.val < (P.X g).cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := hT; exact hpx
        obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hs hT1 t1
        obtain ⟨e1', -, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 (i + 1) _ _ _ _ _ _ w w' rfl r1
        have hEq : ar2 = y1.1 := (congrArg (·.1) e1').symm
        rw [← e1, hEq]
        exact li
      have hlit : ∀ (idx : Nat) n, ar.nodes.val[idx]? = some (.Literal n) → ∃ v, FullRepr E.view (ρ idx) v := by
        intro idx n hn
        have hw' : (BeamcProofs.RouteB.Checker.MachInv.wArena ar)[idx]? = some (BeamcProofs.SsaSym.W.WNode.Literal n) := by
          have := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])
          simpa [BeamcProofs.SsaSym.W.ofExtracted] using this
        exact lit_term F.call.lk F.call.lf hp.1.2 hp.2.sees
          (hlin idx n hn) (hc.pv.literal idx n hw')
      have hrepr : ∃ x, FullRepr E.view (ρ t.val) x := by
        obtain ⟨m0, hm0, hvw0⟩ := hp.2.view
        have hm0' : E.memAt ({ S1 with flags := ssa_sym.sym.NONE } : certcheck_mach.MState).epoch.val = some m0 := by
          show E.memAt S1.epoch.val = some m0
          rw [hS1ep, ← hp.2.epoch]; exact hm0
        have held : ∀ b ∈ ({ S1 with flags := ssa_sym.sym.NONE } : certcheck_mach.MState).terms.val,
            ∃ v, FullRepr E.view (ρ b.val) v ∧
              BeamcProofs.CertCheck.FactDefs.ObjFacts { S1 with flags := ssa_sym.sym.NONE } b v := fun b hb => by
          have hbY : b ∈ y.2.1.terms.val := by rwa [← hS1t]
          have hbSt : b ∈ st.terms.val := by rw [htm]; exact hsub_t b hb
          obtain ⟨v, hr, ho⟩ := BeamcProofs.CertCheck.BranchFactsOf.term_repr R0 CutStepGlue.gcGrows hA hT hy
            vo.1 vo.2.2.2.1 vo.2.2.2.2 hpreY fa hp.2.known.1 hc.pv cv pn evn hbY hbSt
          exact ⟨v, hr, ho.keep hfk_S1⟩
        rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik).2 with hx | hf' | hi' | hl'
        · obtain ⟨v, hr, -⟩ := held t hx
          exact ⟨v, hr⟩
        · exact BeamcProofs.CertCheck.FieldVal.isField_repr hf' hc.pv hm0' hvw0 held
        · obtain ⟨k', hk', r'⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi'
          have hw' : (BeamcProofs.RouteB.Checker.MachInv.wArena ar)[t.val]? = some (.Imm k') := by
            have := BeamcProofs.CertCheck.Rebuild.w_plain hk' (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])
            simpa [BeamcProofs.SsaSym.W.ofExtracted] using this
          rw [hc.pv.imm _ _ hw']
          exact r' _
        · obtain ⟨n', hn'⟩ := BeamcProofs.CertCheck.CmpOperands.literal_leaf hl'
          exact hlit _ n' hn'
      obtain ⟨x, hx⟩ := hrepr
      have hnp_t : ¬ (BeamcProofs.CertCheck.PendPin.Pend ps' t.val ∧
          ∀ j, y.1.nodes.val[t.val]? ≠ some (.Fresh j)) := by
        intro ⟨hp', hnf⟩
        have hpT := BeamcProofs.CertCheck.PendPin.Pend.of_push
          (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte)
          (fun c hc => by
            obtain ⟨-, -, -, -, -, -, -, hb, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
            rw [hb]; exact hc) hp'
        obtain ⟨rv0, -⟩ := BeamcProofs.CertCheck.PendBarrier.res_at CutStepGlue.gcGrows R0 hT hy fay.2.2.1
        obtain ⟨e0, he0, -, v0, hv0, hve0⟩ := hpT
        rcases rv0 e0 he0 v0 hv0 with ⟨u0, hu0⟩ | ⟨u0, hu0⟩
        · rw [hve0] at hu0
          have huA := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpreY hu0
          rcases hlf with ⟨a0, ep0, ha0⟩ | ⟨k0, hk0⟩
          · rw [huA] at ha0; cases ha0
          · rw [huA] at hk0; cases hk0
        · rw [hve0] at hu0
          exact hnf u0 hu0
      have ht_lt : t.val < ar.nodes.val.length := by
        rcases hwn with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact (List.getElem?_eq_some_iff.mp h).1
        · exact (List.getElem?_eq_some_iff.mp h).1
      have hnpin_t : npin' t.val = some (ρ t.val) := by
        dsimp only [npin']
        cases hpx : npin t.val with
        | some w0 =>
          have e := (pn t.val w0 hpx).2
          rw [e]
        | none =>
          rw [if_pos ⟨⟨t, ht', rfl, ht_lt⟩, hnp_t⟩]
      have ho_t : BeamcProofs.CertCheck.FactDefs.ObjFacts st t x := by
        refine ⟨?_, ?_⟩
        · intro tg' hft' heq
          rw [htg, hst3_tg] at hft'
          exact absurd heq (hnt_ns.1 tg' hft')
        · intro sz' hfs' heq
          rw [hsz, hst3_sz] at hfs'
          exact absurd heq (hnt_ns.2 sz' hfs')
      exact .inr ⟨hwn, ρ t.val, x, hnpin_t, hx, ho_t⟩
  refine ⟨BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn, npin', ?_, ?_,
    fun x hpx hnf => by
      dsimp only [npin']
      cases hnp : npin x with
      | some w0 => rfl
      | none => exact ite_eq_right fun h => h.2 ⟨hpx, hnf⟩,
    ⟨fun r v _ _ ⟨w, hw, hr⟩ =>
      ⟨w, hmore _ _ hw, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono (by rw [eA, eP]; exact view) hr⟩,
      fun _ m m' _ hm' => by
        have em : m' = (R.T.st k'.1).m.mem := Option.some.inj (hm'.symm.trans hmem.1)
        have hvw' : (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)).Le
            (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) := by
          rw [eA, eP]; exact view
        exact ⟨hmore, hvw', BeamcProofs.CertCheck.MovedWords.le_trim
          (BeamcProofs.CertCheck.MovedWords.trim_le.trans hvw')
          fun a x hx => by
            rw [em]
            have hx' : (MachEv.heapView P.arch P.prog (R.T.st k'.1)).stable a = some x := by
              rw [← eA, ← eP]; exact hvw'.1 a x (BeamcProofs.CertCheck.MovedWords.trim_le.1 a x hx)
            exact BeamcProofs.RouteB.Cut.Word.heapView_in_mem M.omem a x hx'⟩⟩⟩
  · have pv := hc.pv
    have hvw_k : ∀ a0 x0, E.view.stable a0 = some x0 →
        BeamcProofs.Sim.Memory.words (R.T.st k'.1).m.mem a0 = some x0 :=
      fun a0 x0 hx0 => BeamcProofs.RouteB.Cut.Word.heapView_in_mem M.omem a0 x0 (vw.1 a0 x0 hx0)
    have hp' : CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0)
        (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn) npin' (restart ar2 st2 cur2) ps'
        { E with epoch := st2.epoch.val } :=
      ⟨hp.1, BeamcProofs.CertCheck.Walk.EpochEnv.opens ema hmem.1 hvw_k hp.2.sees
        (fun u hu => hp.2.live u ((show BeamcProofs.CertCheck.Walk.AliveVal ar2 psT y.2.1.epoch u by rw [e1]; exact old u hu).back alive hpre))
        ⟨by show ViewFacts (P.X g).f _ npin' ar2 st2 E.view; rw [e1, e2]; exact hvf,
          hp.2.known.2.next (BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).1 hep.symm ⟨by show (P.ma g k0 pi ar0 w0).view st2.epoch.val = E.view; rw [← ema, e2]; exact hc.hm.view.symm, _, hmem.1, hvw_k⟩⟩⟩
    have co2 : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0)
        (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn) npin' (restart ar2 st2 cur2) ps')
        (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn)
        (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m)
        (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1))
        (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) vn npin' psT.lits (ar, st) :=
      ⟨ba, bm, rb, lb, { E with epoch := st2.epoch.val }, ρ, φ,
        ⟨⟨pv.value, pv.imm, pv.fresh, pv.spEntry, pv.ctx, pv.csr, pv.callRet, pv.callExc, pv.literal,
          pv.xentry, pv.xret, pv.primDesc, pv.add, pv.sub, pv.band, pv.bor, pv.bxor, pv.mul, pv.shift,
          pv.load, pv.setCC, pv.opaqueOp, pv.loadNarrow⟩, hc.fv,
          ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts, hc.hm.view⟩,
          hc.noOvf, hc.small, hc.mem8,
          ⟨hc.region.stack, hc.region.ctx, hc.region.alloc, hc.region.term, hc.region.cursor⟩, hc.memSpCtx⟩,
        opq, cv, lt, ll, by rw [eA, eP]; exact vw, ci_, ecm, ema, evn, hpn', hp'⟩
    exact (co2.lits_sub hsub |> fun h => by rwa [← e1, ← e2] at h)
  · refine BeamcProofs.CertCheck.ZonesDrop.zonesIn_dropAlloc hzi lo top ca ?_ ?_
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
