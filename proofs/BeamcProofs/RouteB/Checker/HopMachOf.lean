import BeamcProofs.CertCheck.InArenaWalk
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.CertCheck.SegCheckSound
import BeamcProofs.CertCheck.ViewGrow
import BeamcProofs.CertCheck.WalkNext
import BeamcProofs.RouteB.Checker.OneStepOf
import BeamcProofs.RouteB.Checker.SilentEff
import BeamcProofs.RouteB.Checker.StepHopOf
import BeamcProofs.RouteB.Checker.WholeStep

/-!
# The machine half of a silent step, on the whole program's run (HOP-OF-MACH, CUT-P-STEP-HOP; V2)

`StayRuns.hop` (`CertCheck/StayAt.lean`) asks a `Hop` of every silent step of an accepted run, over the states of the
whole program's run. `hop_of_run` gives it, from `StepHopOf.hop_of_hopMach`:

* at an empty step (`k.2 < R.E k.1`) the machine stays, and the walk's step is the first of a call that collects
  (`EmptySel.empty_next`);
* at a macro step the call is a data op's or a frame op's, taken by one machine step (`OneStepOf.macro_op`), or a tail
  resolver's at its `FrameExit`.

`HopMach`'s parts: `eff` by `SilentEff.eff_silent`, `sia` by `InArenaWalk`, `nnv` by `NoNewValue`, `swf` by
`check_segment`, `cmp` by `Inv`'s `SlotMem`, `vle` by `ViewGrow.heapView_le_step` (`view_of`, STORE-REGION), `quiet`
over the positions the producer goes over. The position after the step (`Hop.tgt`) is `EmptySel.tgtSel_empty`'s,
`callLand_of`'s or `tailLand_of`'s.

Named premises. Of the program and its certificate, `SegStat`: `nw` / `free` (FRAME-STEP-PIN, P4:
`segprod::reg_roles` lists neither SP nor `ctx`, `RolesFree`), `csrs` (#2077), and, read
off the acceptance and the linked program, `arch`, `real`, `hreg`, `chk`, `keep` (check 62's cut form), `logic`. Of a
step of the run, `HopRun`: `env` and `lim`, which `HopLimit.hopRun_of` gives on a followed run.
`HopMachWitness.segStat_hopRun` meets both on one program (`max(a, b)`, no frame), at its first step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.HopMachOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt MTrace)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodLand (AdvOp OneStep LandPrem callLand_of riConst_of_inv)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts SegWF)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyMoved (LeadCall step_of_trace)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MachInv (wArena NoWrite)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OneStepOf
open BeamcProofs.RouteB.Checker.SilentEff
open BeamcProofs.RouteB.Checker.SilentOp (Sil sil_of_skel)
open BeamcProofs.RouteB.Checker.StepHopOf
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.WholeStep (FnStat MemHere)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen RelSeg)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The whole run as a trajectory of one function's machine -/

/-- The whole program's run over function `g`'s copy of the machine: they are one (`Shared`). -/
def toM {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) :
    MTrace (P.X g) mabi where
  st := T.st
  ev := T.ev
  len := T.len
  step := fun k h => by
    have s := T.step k h
    obtain ⟨e1, e2, e3, e4, -, -⟩ := Sh g hg
    show MachEvStep (P.X g).arch mabi (P.X g).prog (P.X g).tbl (P.X g).runtime _ _ _
    rw [e1, e2, e3, e4]
    exact s

/-! ## The walk's next state -/

/-- **After a silent iteration** the walk is at the accepted path's next step, and has one. -/
theorem walk_next {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    (hA : Accepted X pi ci ar0 w0) {i : Nat} (hpc : pi.val < X.cert.cut.paths.val.length)
    (hs : ci.val < X.segs.val.length) {y y' : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (hT : TgtAt X pi ci ar0 w0 i y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y')
    (hy' : y'.2.2.2.2 = true) :
    TgtAt X pi ci ar0 w0 (i + 1) y' psT lits ∧ y'.2.2.1.step ≠ opt_verify.seg.NONE := by
  have hT' : TgtAt X pi ci ar0 w0 (i + 1) y' psT lits := by
    obtain ⟨a, b, c, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, w⟩ := hT
    exact ⟨a, b, c, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, .iter w hi⟩
  refine ⟨hT', fun hn => ?_⟩
  obtain ⟨_, _, z, hz, fine⟩ := BeamcProofs.CertCheck.WalkNext.tgtAt_next hA hT' hy'
  obtain ⟨ar, st, cur, ev, r⟩ := y'
  simp only at hy' hn
  subst hy'
  have e := BeamcProofs.CertCheck.CutEndLabel.body_none (z := z)
    (hn.trans (by unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl)) hz
  subst e
  rcases fine with h | h
  · cases h
  · rcases h certcheck_mach.CM_SEGMENT with h | h
    · exact h rfl
    · revert h
      unfold certcheck_mach.CM_SEGMENT opt_verify.VALID
      decide

/-- A silent iteration grows the arena. -/
theorem iter_grow (R0 : Reads) {s : opt_verify.seg.Segment} {choices : Slice U32} {y y' : WState}
    (hi : Iter s choices y y') (hy' : y'.2.2.2.2 = true) {stp : SymStep}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) : y.1.nodes.val <+: y'.1.nodes.val := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar, st, cur, e, r⟩ := y
  obtain ⟨ar', st', cur', e', r'⟩ := y'
  simp only at hy hy' hstp
  subst hy hy'
  exact (BeamcProofs.CertCheck.Walk.applyWrites_grows R0 (silent_writes _ _ stp hi hstp)).1

/-- A step's writes are well formed in every arena over the one `check_segment` accepted the segment in. -/
theorem swf_of {arF ar : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment} {j : Nat} {stp : SymStep}
    (chk : opt_verify.seg.check_segment arF s = ok true)
    (hstp : s.steps.val[j]? = some stp) (fa : Facts ar) (g : arF.nodes.val <+: ar.nodes.val) :
    SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes) := by
  have pre := BeamcProofs.CertCheck.Coh.wArena_prefix g
  have wf0 : BeamcProofs.SsaSym.W.Arena.WF (wArena arF) := fun a n h =>
    fa.1 a n (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h)
  exact SegWF.mono pre (BeamcProofs.CertCheck.SegCheckSound.segWF_of_check_segment wf0 chk hstp)

/-- `CmpAt` from the walk's own slot (`Inv`'s `SlotMem`). -/
theorem cmpAt_of {X : CutCtx World} {W : SegCalls} {ci : Usize} {σ : MachEv.State World} {y : WState}
    {cm : Nat → Nat → Option Memory} (sm : SlotMem cm y.2.1 σ) :
    BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (Reads.ofState (seen X W ci σ y).m) y.2.1 := by
  show _ = some (seen X W ci σ y).m.mem
  rw [seen_mem]
  exact sm

/-- **The heap view only grows** over a silent step (`HopMach.vle`; STORE-REGION, `ViewGrow.heapView_le_step`): the
walk reads the machine through `seen` and leaves SP and `ctx` to `PinInv`, and neither touches the memory or the heap
register. -/
theorem view_of {X : CutCtx World} {W : SegCalls} {ci : Usize} {σ σ' : MachEv.State World}
    {s : opt_verify.seg.Segment} {choices : Slice U32} {y y' : WState} (hi : Iter s choices y y')
    (hy' : y'.2.2.2.2 = true) {stp : SymStep} (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    {Q : BeamcProofs.SsaSym.W.WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : HeapView}
    {cm : Nat → Nat → Option Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {npin : Nat → Option (BitVec 64)}
    {lits : certcheck_word.Lits} {spR ctxR : Nat} (arch : X.arch = MachEv.Arch.x86)
    (real : X.mabi = BeamcProofs.Sim.F0.AbiWitness.abiReal) (hsp : spR = X.arch.spReg) (hctx : ctxR = X.arch.ctxReg)
    (c : BeamcProofs.CertCheck.Walk.CohAtP Q Zn (Reads.ofState (seen X W ci σ y).m) hv cm ma vn npin lits (y.1, y.2.1))
    (fa : Facts y'.1) (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena y'.1))
    (nw : ∀ r : U32, r.val = spR ∨ r.val = ctxR → NoWrite (alloc.vec.Vec.deref stp.writes).val (.Reg r))
    (eff : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} E ρ φ,
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (seen X W ci σ y).m) y.1 y.2.1 E ρ φ → Q E →
      BeamcProofs.CertCheck.SegprodSound.StepEffectPin (wArena y.1) E (Reads.ofState (seen X W ci σ y).m)
        (Reads.ofState (seen X W ci σ' y').m) (alloc.vec.Vec.deref stp.writes).val spR ctxR)
    (swf : SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (Reads.ofState (seen X W ci σ y).m) y.2.1)
    (hH : BeamcProofs.CertCheck.YoungBelowHeap0.HeapRegFrom y.1 y.2.1) (hr : y.2.1.heap_reg.val = X.arch.heapReg)
    (proc : σ'.proc = σ.proc) (hE : ∀ E, Q E → E.ctx = σ.proc.ctxAddr)
    (z : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σ Zn) (sep : MachEv.Separated X.arch X.mabi σ)
    (os : MachEv.OffSeparated X.mabi X.prog σ) :
    (MachEv.heapView X.arch X.prog σ).Le (MachEv.heapView X.arch X.prog σ') := by
  have reg : ∀ τ z, (seen X W ci τ z).m.regs X.arch.heapReg = τ.m.regs X.arch.heapReg := by
    intro τ z
    exact seen_reg (by rw [arch]; decide)
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hn : y.2.1.heap_reg ≠ ssa_sym.sym.NONE := by
    intro h
    rw [h, arch] at hr
    revert hr
    unfold ssa_sym.sym.NONE
    decide
  have hw : certcheck_mach.apply_writes y.1 y.2.1 (alloc.vec.Vec.deref stp.writes) = ok (true, y'.1, y'.2.1) := by
    obtain ⟨ar, st, cur, e, r⟩ := y
    obtain ⟨ar', st', cur', e', r'⟩ := y'
    simp only at hy hy' hstp
    subst hy hy'
    exact silent_writes _ _ stp hi hstp
  rw [real] at z sep os
  refine BeamcProofs.CertCheck.ViewGrow.heapView_le_step (Reads.ofState (seen X W ci σ y).m)
    (BeamcProofs.CertCheck.FrameCoh.pinned (Reads.ofState (seen X W ci σ y).m) (Reads.ofState (seen X W ci σ' y').m)
      spR ctxR) hw c fa nnv
    (fun E ρ φ co q => (eff E ρ φ co q).pinned nw) swf (fun _ => cmp) hH hn hr seen_mem seen_mem
    (reg σ y) ?_ proc hE z sep os
  show (if X.arch.heapReg = spR ∨ X.arch.heapReg = ctxR then _ else (seen X W ci σ' y').m.regs X.arch.heapReg) = _
  rw [ite_eq_right (by rw [hsp, hctx, arch]; decide)]
  exact reg σ' y'

/-! ## The premises -/

/-- **What the machine half asks of function `g`'s segments** (named premises; owners in the module doc). -/
structure SegStat (P : WProg World) (g : Nat) : Prop where
  arch : P.arch = MachEv.Arch.x86
  /-- The offsets of the compiler's own ABI (`store_region_ok` has them), -/
  real : (P.X g).mabi = BeamcProofs.Sim.F0.AbiWitness.abiReal
  /-- and its heap register (`CutFnStat`). -/
  hreg : (P.X g).abi.heap_reg.val = P.arch.heapReg
  /-- `check_segment` accepts each segment in the producer's arena. -/
  chk : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length),
    opt_verify.seg.check_segment (P.W g).arF (P.X g).segs.val[ci.val] = ok true
  /-- No step writes SP or `ctx`, -/
  nw : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length) (j : Nat) stp,
    (P.X g).segs.val[ci.val].steps.val[j]? = some stp →
      ∀ r : U32, r.val = P.arch.spReg ∨ r.val = P.arch.ctxReg → NoWrite (alloc.vec.Vec.deref stp.writes).val (.Reg r)
  /-- and no state of an accepted walk holds a node in them. -/
  free : ∀ pi ci ar0 w0 i y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
    y.2.2.2.2 = true → BeamcProofs.CertCheck.RegsIn.RegsIn (fun r => r ≠ P.arch.spReg ∧ r ≠ P.arch.ctxReg) y.2.1
  /-- No op configures the machine or has SP or `ctx` as its local destination. -/
  keep : ∀ (j : Nat) op, (P.W g).mf.ops.val[j]? = some op → BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
    ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ [P.arch.ctxReg, P.arch.spReg]
  logic : ((P.X g).prog.consts (P.X g).func).logicFlags = true
  /-- The saved registers of the function's frame, and of a frame op's the producer returned a step for. -/
  csrs : ∀ (f : U32), ((∃ (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (kind : _) (ws : _),
      cl.r = .Ok (.Step kind ws) ∧ (cl.op = .FrameEnter f ∨ cl.op = .FrameExit f)) ∨ f = (P.W g).mf.frame_size) →
    ∀ sv, mach_verify.segprod.saved_csrs (P.W g).mf = ok sv →
      (P.X g).prog.saved (P.X g).arch (P.X g).func = sv.val.map (·.val) ∧ 8 * sv.val.length ≤ f.val ∧
        f.val % 8 = 0 ∧ ∀ r ∈ sv.val, r.val < 65536

/-- **What the machine half asks of a step of the run**: given on a followed run (`HopLimit.hopRun_of`). -/
structure HopRun {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (g : Nat) (k k' : Nat × Nat) : Prop where
  env : (R.T.st k.1).m.env = (P.X g).prog.consts (P.X g).func
  /-- A step at no runtime call keeps the heap limit. -/
  lim : ∀ m, k.1 ≤ m → m < k'.1 → P.tbl.calleeAt P.prog (R.T.st m).func (R.T.st m).m.pc = none →
    MachEv.ctxWord mabi (R.T.st (m + 1)) .heapLimit = MachEv.ctxWord mabi (R.T.st m) .heapLimit

/-! ## The run of a hop -/

section Run
variable {P : WProg World} {mabi : MachEv.Abi}

/-- **Positions at no runtime call are a quiet run.** -/
theorem quiet_range {R : WRun P mabi} (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) (hm : (P.X g).mabi = mabi)
    {a : Nat} : ∀ n, InLen R.T.len (a + n) →
      (∀ m, a ≤ m → m < a + n → P.tbl.calleeAt P.prog (R.T.st m).func (R.T.st m).m.pc = none) →
      (∀ m, a ≤ m → m < a + n → P.tbl.calleeAt P.prog (R.T.st m).func (R.T.st m).m.pc = none →
        MachEv.ctxWord mabi (R.T.st (m + 1)) .heapLimit = MachEv.ctxWord mabi (R.T.st m) .heapLimit) →
      ∃ tr, RelSeg (QuietStep (P.X g)) (R.T.st a) n tr (R.T.st (a + n)) := by
  intro n
  induction n with
  | zero => intro _ _ _; exact ⟨[], .nil _⟩
  | succ n ih =>
    intro hin off lim
    obtain ⟨tr, h⟩ := ih (hin.le (by omega)) (fun m h1 h2 => off m h1 (by omega)) fun m h1 h2 => lim m h1 (by omega)
    have o := off (a + n) (by omega) (by omega)
    have s := (toM R.T Sh hg).step (a + n) (fun L hL => by have := hin L hL; omega)
    have q : QuietStep (P.X g) (R.T.st (a + n)) (R.T.ev (a + n)) (R.T.st (a + n + 1)) := by
      obtain ⟨-, e2, e3, -, -, -⟩ := Sh g hg
      refine ⟨?_, by rw [e2, e3]; exact o, by rw [hm]; exact lim _ (by omega) (by omega) o⟩
      rw [hm]
      exact s
    exact ⟨_, h.append (.cons q (.nil _))⟩

variable (fn : ∀ g, g < P.nfun → FnFacts P g) {R : WRun P mabi} (hRB : R.B = B P R.T.st)
  (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
  (hz : (R.T.st 0).m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
  (hP : ProducerOf P) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {sigs : BeamcProofs.SsaSym.Sigs}
  (S : FnStat P mabi sigs g) (G : SegStat P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
  (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
  (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π π' : Nat → Nat}
  (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin}
  {σs : FullMachine.State World}
  {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
  {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
  (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (R.T.st k.1))
  (same : ∀ j < i, π' j = π j) (run : k.2 = R.E k.1 → BranchRun P R.T.st k.1) (H : HopRun R g k k')
  (M : MemHere P.arch mabi P.prog (R.T.st k.1))
include fn hRB hC hE h0 hz thunk abs hP Sh hg S G hop stubB trav ep hI same run H M

set_option maxHeartbeats 800000 in
/-- **`CUT-P-STEP-HOP` at a silent step of the whole program's run** (`StayRuns.hop`). -/
theorem hop_of_run (R0 : Reads) {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y y' : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y')
    (fa' : Facts y'.1) (hy' : y'.2.2.2.2 = true) (Zn : BeamcProofs.CertCheck.Region.Zones) :
    Hop (P.X g) (P.W g) ci (R.T.st k.1) (R.T.st k'.1) Zn psT.lits psT (cm pi ar0 w0) (ma pi ar0 w0)
      (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' := by
  have T := S.table
  have F := fn g hg
  have I := T.inv ci hs
  have sf := S.fwd ci hs
  have ne := T.noErr ci hs
  obtain ⟨eA, eP, eT, eR, -, eF⟩ := Sh g hg
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨hcc, hA, ht, hlt, hch⟩ := id hr
  obtain ⟨fa, vu⟩ := BeamcProofs.RouteB.Checker.EmptyWire.facts_at hA ht (by omega) hT hy
  obtain ⟨hT', hnx⟩ := walk_next hA hpc hs hT hi hy'
  have hb := hI pi ci ar0 w0 tr hcc hA ht (by omega) (fun j hj => (hch j (by omega)).trans (same j hj)) y psT lits hT
    fa vu hy
  obtain ⟨_, _, _, -, -, ⟨-, -, sm⟩, -, -, -, tpc⟩ := id hb
  obtain ⟨hf0, -, cl, d, -, -, hc, pos, -⟩ := id tpc
  have hf : (R.T.st k.1).func = g := hf0.trans eF
  -- the step
  obtain ⟨stp, hstp, hn⟩ := iter_silent_next hi hy'
  have hk : Sil stp.kind := by
    rcases PlainStay.silent_kind hi hy' hstp with h | h | h <;> (rw [h]; exact trivial)
  have hcl_n : k.2 = R.E k.1 → ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val := by
    intro he_mac hCl
    obtain ⟨ch, hstep⟩ : ∃ ch, tr[i]? = some (y.2.2.1.step.val, ch) := by
      rcases step_of_trace hT ht hy with h | h
      · exact h
      · have := I.lt hc; have := I.cap; omega
    have hp' : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
      ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
    obtain ⟨k0', e0'⟩ := k
    have hE' : e0' = E P R.T.st R.T.len k0' := by rw [← hE]; exact he_mac
    by_cases he0 : e0' = 0 ∨ R.Cut (k0', e0')
    · rcases (ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).1 he0 with h | h | ⟨-, hcut⟩ | ⟨-, hcut⟩ | h
      · subst h
        obtain ⟨ch0, hch0⟩ := EmptyMoved.armRun_head ht.2.2
        have := congrArg Prod.fst (Option.some.inj (hch0.symm.trans hstep))
        obtain ⟨-, -, hj, -⟩ := hCl; omega
      · obtain ⟨-, -, hj, -⟩ := hCl; omega
      · rw [hC] at hcut; have h1 : e0' + 1 = arr P R.T.st k0' := hcut.2
        have hle : arr P R.T.st k0' ≤ E P R.T.st R.T.len k0' := by unfold E; exact Nat.le_add_right _ _
        omega
      · rw [hC] at hcut; have h1 : e0' + 2 = arr P R.T.st k0' := hcut.2
        have hle : arr P R.T.st k0' ≤ E P R.T.st R.T.len k0' := by unfold E; exact Nat.le_add_right _ _
        omega
      · obtain ⟨-, ⟨cond, l, hop'⟩, -⟩ := hCl; exact (h.2.1.ne_jcc cond l hop').elim
    · push Not at he0
      exact absurd hCl ((ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).2.2.1 he0.1 he0.2).2.2
  have sk := fun he_mac => silent_kind I hstp hk hc ne (hcl_n he_mac)
  have nl : ∀ l, cl.op ≠ .Label l := fun l h => by
    rw [BeamcProofs.RouteB.Checker.EmptySel.label_end I hstp h hc] at hk
    exact hk
  -- the call's registers
  have ri : cl.pB.ri = (P.W g).p0.ri := (I.lp _ _ hc).2.ri
  have spR : cl.pB.ri.sp.val = P.arch.spReg := by rw [ri]; exact S.ri.1
  have ctxR : cl.pB.ri.ctx.val = P.arch.ctxReg := by rw [ri]; exact S.ri.2
  have ctxNe : cl.pB.ri.ctx.val ≠ P.arch.spReg := by rw [ctxR, G.arch]; decide
  have lrN : ∀ lr slot, (P.X g).arch.lr = some (lr, slot) → cl.pB.ri.ctx.val ≠ lr := by
    intro lr slot h
    rw [eA, G.arch] at h
    cases h
  have sv : cl.pB.ri.ctx.val ∉ (P.X g).prog.saved (P.X g).arch (P.X g).func := by
    rw [ctxR, eA, G.arch]
    intro hm
    have hx := (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset hm
    simp [MachEv.Arch.x86] at hx
  have leadN : LeadCall cl → AdvOp cl.op ≠ true := by
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩) <;> rw [h] <;> simp [AdvOp]
  have grow : BeamcProofs.CertCheck.AddSound.Grows (P.W g).arF y.1 :=
    ⟨S.grow i pi ci ar0 w0 y psT lits hA hT, fun h => by rw [S.room] at h; cases h⟩
  have growY := iter_grow R0 hi hy' hstp
  -- the segment's writes
  have swf := swf_of (G.chk ci hs) hstp fa grow.1
  have sia : BeamcProofs.CertCheck.Walk.InArena (y'.1, y'.2.1) :=
    (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT' (.inl hy') fa').1
  have nnv := BeamcProofs.CertCheck.NoNewValue.tgtAt_noNew R0 hA ht (by omega) hlt hT hT' hy hy' growY
  have cmp := cmpAt_of (W := P.W g) (X := P.X g) (ci := ci) sm.1
  -- a `handler_jcc` `Float` clobber is an empty step (never a macro step) whose writes are all `NONE`
  have hcl_writes : HandlerClobStep (P.W g) cl y.2.2.1.step.val → stp.next ≠ opt_verify.seg.NONE →
      stp.next.val = y.2.2.1.step.val + 1 ∧ ∀ w ∈ (alloc.vec.Vec.deref stp.writes).val,
        BeamcProofs.CertCheck.ClobEff.Clob w := by
    intro ⟨hdone, ⟨cond, l, hop⟩, hj, b, b', hb, hkb, hb', hkb'⟩ hne_stp
    have h_eq := cl.eq
    rw [hop, hdone] at h_eq
    unfold mach_verify.segprod.one_op at h_eq
    obtain ⟨ss, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
    have h_jcc : mach_verify.segprod.jcc cl.pB (P.W g).mf cl.arB cl.pos cl.sp cond l
        cl.onPath cl.first cl.prev cl.sub = ok (.Ok .Done, cl.pA, cl.arA, cl.first', cl.prev', cl.sub') := by
      have hlen_gt : cl.pB.steps.val.length < cl.pA.steps.val.length := by
        have := (List.getElem?_eq_some_iff.mp hb').1; omega
      split at h_eq
      · obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
        obtain ⟨-, hp_eq, -⟩ := ep; rw [← hp_eq] at hlen_gt; omega
      · split at h_eq
        · obtain ⟨i0, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
          split at h_eq
          · obtain ⟨b1, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
            split at h_eq
            · obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
              have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
              obtain ⟨-, hp_eq, -⟩ := ep; rw [← hp_eq] at hlen_gt; omega
            · obtain ⟨⟨r, p1, ar1, f1, pv1, sb1⟩, hjcc, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
              have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
              obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩ := ep; exact hjcc
          · obtain ⟨⟨r, p1, ar1, f1, pv1, sb1⟩, hjcc, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
            have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
            obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩ := ep; exact hjcc
        · obtain ⟨⟨r, p1, ar1, f1, pv1, sb1⟩, hjcc, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
          have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
          obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩ := ep; exact hjcc
    have h_ok : (core.result.Result.Ok mach_verify.segprod.Op.Done : core.result.Result mach_verify.segprod.Op U16) = .Ok .Done := rfl
    have h_eq := h_jcc
    unfold mach_verify.segprod.jcc at h_eq
    obtain ⟨o_stub, h_stub, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
    cases o_stub with
    | some sb =>
      -- stub arm: kinds are `[Float, Gc, End]`, never `[Branch, Float, End]`
      exfalso
      obtain ⟨_, l', ks, e, v, hl, hk1, hj_eq, -, -⟩ := BeamcProofs.CertCheck.JccSteps.jcc_end cl hop (by omega) hb' hkb'
      rcases hl with ⟨hnone, -, -⟩ | ⟨_, -, -, sp0, roots0, lv0, room0, rfl⟩
      · cases Result.ok_injective (h_stub.symm.trans hnone)
      · have hk_get : (BeamcProofs.CertCheck.JccSteps.kinds cl.pA)[y.2.2.1.step.val]? = some b.kind := by
          unfold BeamcProofs.CertCheck.JccSteps.kinds
          rw [List.getElem?_map, hb, Option.map_some]
        rw [hk1, List.getElem?_append_right (by rw [BeamcProofs.CertCheck.JccSteps.kinds_length]; omega)] at hk_get
        rw [BeamcProofs.CertCheck.JccSteps.kinds_length, show y.2.2.1.step.val - cl.pB.steps.val.length = 1 by omega] at hk_get
        simp [hkb] at hk_get
    | none =>
      obtain ⟨tp, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      split at h_eq
      · have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
        obtain ⟨-, hp_eq, -⟩ := ep
        have := (List.getElem?_eq_some_iff.mp hb').1; rw [← hp_eq] at this; omega
      obtain ⟨pmf, hp1, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      rcases pmf with ⟨p1, mf1, fold⟩
      have hp1_eq : p1 = cl.pB := by
        split at hp1
        · obtain ⟨_, -, hp1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp1
          split at hp1
          · obtain ⟨_, -, hp1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp1
            obtain ⟨mo, -, hp1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp1
            obtain ⟨⟨p2, _⟩, hp2, hp1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp1
            have hp2_eq : p2 = cl.pB := by
              cases mo <;> first | (exact (Prod.mk.inj (Result.ok_injective hp2)).1.symm) |
                (obtain ⟨_, -, hp2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp2; exact (Prod.mk.inj (Result.ok_injective hp2)).1.symm)
            exact hp2_eq ▸ (Prod.mk.inj (Result.ok_injective hp1)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective hp1)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective hp1)).1.symm
      dsimp only at h_eq
      subst hp1_eq
      cases fold
      swap
      · obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
        obtain ⟨-, hp_eq, -⟩ := ep
        have := (List.getElem?_eq_some_iff.mp hb').1; rw [← hp_eq] at this; omega
      obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨⟨r0, p2⟩, hp2, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨cf0, hcf0, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      rcases BeamcProofs.RouteB.E2.branch_cases hcf0 with ⟨val, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      swap
      · obtain ⟨r1, hr1, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
        exact (BeamcProofs.CertCheck.SegprodTrace.from_residual_err hr1 .Done ep.1).elim
      obtain ⟨p3, hp3, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨⟨p4, f4⟩, hp4, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      obtain ⟨bc, hbc, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      have hp3_eq : p3.steps = p2.steps := by
        split at hp3
        · obtain ⟨_, -, hp3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp3
          rw [(Result.ok_injective hp3).symm]
        · rw [(Result.ok_injective hp3).symm]
      have ⟨hval_eq, len2⟩ : val.val = cl.pB.steps.val.length ∧ p2.steps.val.length = cl.pB.steps.val.length + 1 := by
        rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hp2 with ⟨hr, -⟩ | ⟨i0, hr0, hi0, hs, -⟩
        · cases hr
        · cases hr0
          exact ⟨hi0, by rw [hs, List.length_append, List.length_singleton]⟩
      have len4 : p4.steps.val.length = cl.pB.steps.val.length + 1 := by
        have := (BeamcProofs.CertCheck.JccSteps.adds_link hp4).eqk
        have := congrArg List.length this
        simp [BeamcProofs.CertCheck.JccSteps.kinds, hp3_eq, len2] at this
        omega
      by_cases hcut : (bc != opt_verify.seg.NONE) = true
      swap
      · rw [ite_eq_right hcut] at h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        have ep := Result.ok_injective h_eq
        simp only [Prod.mk.injEq] at ep
        obtain ⟨-, rfl, -⟩ := ep
        have := (List.getElem?_eq_some_iff.mp hb').1
        omega
      rw [ite_eq_left hcut] at h_eq
      obtain ⟨⟨mf2, hjb⟩, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
      simp only [Aeneas.Std.uncurry_apply_pair] at h_eq
      by_cases hhj : hjb = true
      · rw [ite_eq_left hhj] at h_eq
        obtain ⟨i1, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨v, hv, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨⟨r1, p5⟩, hp5, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨cf1, hcf1, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        rcases BeamcProofs.RouteB.E2.branch_cases hcf1 with ⟨val1, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        swap
        · obtain ⟨r2, hr2, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
          have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
          exact (BeamcProofs.CertCheck.SegprodTrace.from_residual_err hr2 .Done ep.1).elim
        obtain ⟨⟨r2, p6⟩, hp6, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨cf2, hcf2, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        rcases BeamcProofs.RouteB.E2.branch_cases hcf2 with ⟨val2, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        swap
        · obtain ⟨r3, hr3, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
          have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
          exact (BeamcProofs.CertCheck.SegprodTrace.from_residual_err hr3 .Done ep.1).elim
        obtain ⟨i2, hi2, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨⟨ssc, backc⟩, hmc, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨i3, hi3, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨⟨ss1, back1⟩, hm1, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨sk0, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        have ep := Result.ok_injective h_eq
        simp only [Prod.mk.injEq] at ep
        obtain ⟨-, hp_eq, -⟩ := ep
        obtain ⟨h5s, hval1, -, -⟩ := BeamcProofs.RouteB.E2.push_step_ok hp5
        have hval1_eq : val1.val = y.2.2.1.step.val := by omega
        have hi2_eq : i2.val = y.2.2.1.step.val := by
          simp only [lift] at hi2
          rw [← Result.ok_injective hi2]
          have := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize val1 (by scalar_tac)
          omega
        have hval2_eq : val2.val = y.2.2.1.step.val + 1 := by
          have hp6e := BeamcProofs.CertCheck.SegprodTrace.push_end_ok (BeamcProofs.RouteB.E2.push_edge_ok_end hp6)
          rcases hp6e with ⟨hr6, -⟩ | ⟨i6, hr6, hi6, -, -, -⟩
          · exact (hr6 _ rfl).elim
          · have : i6 = val2 := by cases hr6; rfl
            rw [← this, hi6, h5s, List.length_append, List.length_singleton]; omega
        have hv_val : v.val = [{ loc := opt_verify.seg.Loc.Reg i1, val := opt_verify.seg.NONE }] := by
          unfold mach_verify.segprod.one at hv
          rw [BeamcProofs.RouteB.E2.vec_push_val hv]
          rfl
        obtain ⟨hltc, hss_c, hsetc⟩ := BeamcProofs.CertCheck.SegprodTrace.index_mut_elem hmc
        obtain ⟨hlt1, -, hset1⟩ := BeamcProofs.CertCheck.SegprodTrace.index_mut_elem hm1
        have hstep_b : ({ p6 with steps := back1 { ss1 with kind := sk0 } }).steps.val[y.2.2.1.step.val]? =
            some { ssc with next := val2 } := by
          rw [hset1, List.getElem?_set_ne (by
            have hi3v : i3.val = cl.pB.steps.val.length := by
              simp only [lift] at hi3
              rw [← Result.ok_injective hi3]
              have := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize val (by scalar_tac)
              omega
            omega)]
          rw [hsetc, hi2_eq, List.getElem?_set_self (by rw [← hi2_eq]; exact hltc)]
        have hssc_w : ssc.writes = v := by
          have h5_get : p5.steps.val[y.2.2.1.step.val]? = some (BeamcProofs.CertCheck.SegprodTrace.fresh .Float v) := by
            rw [h5s, List.getElem?_append_right (by rw [hj, len4]), show y.2.2.1.step.val - p4.steps.val.length = 0 by rw [hj, len4]; omega]
            rfl
          have h6_get := (BeamcProofs.CertCheck.SegprodTrace.push_edge_ext hp6).mono.get _ _ h5_get
          obtain ⟨a6, ha6, hsame6⟩ := h6_get
          have hi2_get : p6.steps.val[i2.val]? = some ssc := by
            rw [List.getElem?_eq_getElem hltc, ← hss_c]
          rw [hi2_eq] at hi2_get
          rw [ha6] at hi2_get; cases hi2_get
          exact hsame6.2.1.symm
        obtain ⟨c1, hc1, o, -⟩ := I.get _ _ hstp
        rw [hc] at hc1; cases hc1
        cases o with
        | stepped _ hl _ _ =>
          have := (List.getElem?_eq_some_iff.mp hb).1; omega
        | inCall _ hb1 same _ =>
          rw [← hp_eq] at hb1
          rw [hstep_b] at hb1; cases hb1
          have hstay_n := (I.stay _ _ _ hstp hc ⟨by omega, .inl (by have := (List.getElem?_eq_some_iff.mp hb').1; omega)⟩
            (.inr hdone) hne_stp).2 (fun _ _ hr' => by rw [hdone] at hr'; cases hr') _ (by rw [← hp_eq]; exact hstep_b)
          refine ⟨by rw [hstay_n, hval2_eq], ?_⟩
          rw [BeamcProofs.Ssa.deref_val, ← same.2.1, hssc_w, hv_val]
          intro w hw; simp at hw; subst hw; exact ⟨rfl, .inl ⟨i1, rfl⟩⟩
      · rw [ite_eq_right hhj] at h_eq
        obtain ⟨⟨r1, p5⟩, hp5, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨cf1, hcf1, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        rcases BeamcProofs.RouteB.E2.branch_cases hcf1 with ⟨val1, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        swap
        · obtain ⟨r2, hr2, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
          have ep := Result.ok_injective h_eq; simp only [Prod.mk.injEq] at ep
          exact (BeamcProofs.CertCheck.SegprodTrace.from_residual_err hr2 .Done ep.1).elim
        obtain ⟨i2, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨⟨ss1, back1⟩, hm1, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨sk0, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        obtain ⟨_, -, h_eq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h_eq
        have ep := Result.ok_injective h_eq
        simp only [Prod.mk.injEq] at ep
        obtain ⟨-, hp_eq, -⟩ := ep
        have hlen5 : p5.steps.val.length = p4.steps.val.length + 1 := by
          have hp5e := BeamcProofs.CertCheck.SegprodTrace.push_end_ok (BeamcProofs.RouteB.E2.push_edge_ok_end hp5)
          rcases hp5e with ⟨hr5, -⟩ | ⟨_, -, -, h5s, -, -⟩
          · exact (hr5 _ rfl).elim
          · rw [h5s, List.length_append, List.length_singleton]
        have hset_len : (back1 { ss1 with kind := sk0 }).val.length = p5.steps.val.length := by
          obtain ⟨-, -, hset1⟩ := BeamcProofs.CertCheck.SegprodTrace.index_mut_elem hm1
          rw [hset1, List.length_set]
        have hlt_b' := (List.getElem?_eq_some_iff.mp hb').1
        rw [← hp_eq] at hlt_b'
        change y.2.2.1.step.val + 1 < (back1 { ss1 with kind := sk0 }).val.length at hlt_b'
        rw [hset_len, hlen5, len4] at hlt_b'
        omega
  -- split macro vs empty steps so `hcl_n` is only used where `k.2 = R.E k.1`
  by_cases he : k.2 = R.E k.1
  swap
  · -- an empty step: the machine stays
    obtain ⟨k, e⟩ := k
    have hlt' : e < R.E k := by
      rcases hop with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h he
    have hk1 : k' = (k, e + 1) := by
      rcases hop with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h he
    subst hk1
    by_cases hCl_now : HandlerClobStep (P.W g) cl y.2.2.1.step.val
    · -- a `handler_jcc` `Float [Reg cret := NONE]` clobber: empty step, writes are all `NONE`
      obtain ⟨hnext_eq, hclob_w⟩ := hcl_writes hCl_now (hn ▸ hnx)
      have hnt_cl : ¬ TailRes (P.W g) cl := fun t => by
        obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hCl_now
        rcases t.2.1 with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hop] at h <;> cases h
      have hcl_ne_edge : ¬ EdgeStep (P.W g) cl y.2.2.1.step.val := fun ⟨_, _, b0, hb0, hk0⟩ => by
        obtain ⟨-, -, -, b, -, hb, hkb, -⟩ := hCl_now
        rw [hb] at hb0; cases hb0; rw [hkb] at hk0; cases hk0
      have hy'_step : y'.2.2.1.step.val = y.2.2.1.step.val + 1 := by
        rw [hn, hnext_eq]
      have hne_y' : y'.2.2.1.step ≠ opt_verify.seg.NONE := hnx
      have hc' : (P.W g).C ci y'.2.2.1.step.val = some cl := by
        obtain ⟨-, -, hj, -, b', -, -, hb', -⟩ := hCl_now
        have hlt_a : y.2.2.1.step.val + 1 < cl.pA.steps.val.length := (List.getElem?_eq_some_iff.mp hb').1
        exact I.span _ cl hc (by omega) (by omega) _ (by omega) (by omega)
      have hseen_y : seen (P.X g) (P.W g) ci (R.T.st k) y = R.T.st k :=
        ite_eq_right (by rintro ⟨c0, h0, ht0, -⟩; rw [hc] at h0; cases h0; exact hnt_cl ht0)
      have hseen_y' : seen (P.X g) (P.W g) ci (R.T.st k) y' = R.T.st k :=
        ite_eq_right (by rintro ⟨c0, h0, ht0, -⟩; rw [hc'] at h0; cases h0; exact hnt_cl ht0)
      have eff' : ∀ entryCsr (pin : EntryPin), TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y →
          ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn
            (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k) y).m) y.1 y.2.1 E ρ φ →
            BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx (P.X g).syms E →
            BeamcProofs.CertCheck.SegprodSound.StepEffectPin (wArena y.1) E
              (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k) y).m)
              (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k) y').m) (alloc.vec.Vec.deref stp.writes).val
              P.arch.spReg P.arch.ctxReg := by
        intro _ _ _ _ E _ _ _ _
        rw [hseen_y, hseen_y']
        exact BeamcProofs.CertCheck.HopEff.eff_pin (BeamcProofs.CertCheck.ClobEff.stepEffect_clob hclob_w) _ _
      have view : (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k)).Le
          (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k)) := by
        obtain ⟨Zn, vn, npin, co, z, ⟨pc, -, -⟩, -⟩ := id hb
        have hh := BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT (.inl hy) fa
        refine view_of hi hy' hstp (eA.trans G.arch) G.real (congrArg MachEv.Arch.spReg eA).symm
          (congrArg MachEv.Arch.ctxReg eA).symm co fa' nnv (G.nw ci hs _ stp hstp)
          (fun E ρ φ co we => eff' _ pin tpc E ρ φ co we.1) swf cmp hh.2.1 ?_ rfl (fun E we => ?_) z ?_ ?_
        · rw [hh.2.2, eA]; exact G.hreg
        · rw [← pc]; exact we.1.1.2.2
        · rw [eA, S.mabi]; exact M.sep
        · rw [eP, S.mabi]; exact M.osep
      refine hop_of_hopMach hi fa' (fun pin' _ tp => tgtPc_stay tp
        (fun c0 h0 => by rw [hc] at h0; cases h0; exact hc')
        (fun c0 h0 => by rw [hc] at h0; cases h0; exact hnt_cl)
        (fun c0 h0 => by rw [hc] at h0; cases h0; exact hcl_ne_edge)
        (fun c0 h0 => by
          rw [hc] at h0; cases h0
          exact ⟨fun _ => hy'_step, fun h => absurd hCl_now h, fun h => absurd hCl_now h⟩))
        ⟨fun _ => ⟨stp, hstp, sia, swf, nnv, P.arch.spReg, P.arch.ctxReg, G.nw ci hs _ stp hstp,
            G.free pi ci ar0 w0 (i + 1) y' psT lits hA hT' hy', eff', fun _ => cmp, view⟩,
          fun _ => ⟨0, [], .nil _⟩⟩
    have CL := cutLabels_of F S.entry
    have hnha_e : ¬ (e < arr P R.T.st k ∧ HandlerClobArr P R.T.st k) := by
      rintro ⟨hlt_a, hh⟩
      have h_arr : arr P R.T.st k = 2 := by
        have h_cut_np : Cut P R.T.st k ∧ ¬ InProp P R.T.st k := by
          by_contra h; unfold arr at hlt_a
          rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩] at hlt_a; omega
        unfold arr; rw [ite_eq_left ⟨h_cut_np.1, h_cut_np.2, hh⟩]
      have hcut_k : Cut P R.T.st k := by
        unfold arr at h_arr; split at h_arr
        · rename_i h; exact h.1
        · split at h_arr <;> omega
      have hc2 : R.Cut (k, 2) := by rw [hC]; exact ⟨hcut_k, h_arr.symm⟩
      have hp' : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
        ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
      obtain ⟨ch0, hstep0⟩ : ∃ ch0, tr[i]? = some (y.2.2.1.step.val, ch0) := by
        rcases step_of_trace hT ht hy with h | h
        · exact h
        · have := I.lt hc; have := I.cap; omega
      by_cases he0 : e = 0
      · have hnc0 : ¬ R.Cut (k, e) := fun hc0 => by
          rw [hC] at hc0; have : e = arr P R.T.st k := hc0.2; omega
        exact hCl_now ((ep pi ci ar0 w0 tr hp' _ ch0 cl hstep0 hc).2.1 he0 hnc0 hc2)
      · have he1 : e = 1 := by omega
        have hnc1 : ¬ R.Cut (k, e) := fun hc1 => by
          rw [hC] at hc1; have : e = arr P R.T.st k := hc1.2; omega
        have hE0 := (ep pi ci ar0 w0 tr hp' _ ch0 cl hstep0 hc).2.2.2 he1 hnc1 hc2
        obtain ⟨hd, -, b, hb, hkb⟩ := hE0
        obtain ⟨-, b', hb', same0⟩ := EmptyInner.pushed_step I (fun _ _ hr' => by rw [hd] at hr'; cases hr') hstp hc
        rw [hb] at hb'; cases hb'
        have := same0.1; rw [hkb] at this
        have hke := kind_of_skel this fun _ _ _ e => by cases e
        rw [hke] at hk; exact hk
    obtain ⟨-, _, n, ch, _, _, cl', _, h1, -, hc1, lc, -⟩ :=
      EmptySel.empty_next fn hRB hC hE abs (EmptyMoved.hnd_of hP (τ := EmptyWire.trajOf R)) hg CL stubB S.fwd trav hlt' hI ep same hr hnha_e
        (fun n' ch' cl'' hst' hc'' hCl' => by
          rcases step_of_trace hT ht hy with ⟨ch1, h'⟩ | h'
          · rw [hst'] at h'; cases h'; rw [hc] at hc''; cases hc''; exact hCl_now hCl'
          · have := I.lt hc; have := I.cap; omega)
    obtain rfl : cl' = cl := by
      rcases step_of_trace hT ht hy with ⟨ch1, h⟩ | h
      · rw [h1] at h
        have h2 : n = y.2.2.1.step.val := congrArg Prod.fst (Option.some.inj h)
        rw [h2, hc] at hc1
        exact (Option.some.inj hc1).symm
      · have := I.lt hc
        have := I.cap
        omega
    have nt := EmptySel.lead_notTail lc
    have eff_e := fun entryCsr (pin : EntryPin) tp Zn E ρ φ co we =>
      have h := eff_silent (T := toM R.T Sh hg) (B := R.B) (k := k) (k' := k)
        (evs := (toM R.T Sh hg).evs k (k - k)) I ne sf hi hy' hnx hstp hc
        (fun t => absurd t nt) (fun _ => rfl) (fun a _ => absurd a (leadN lc)) (fun t => absurd t nt)
        (fun _ => S.mabi.symm) fa.1 swf grow H.env G.logic
        (fun f h => by
          rcases h with h | h | ⟨t, -⟩
          · exact absurd (by rw [h]; rfl) (leadN lc)
          · exact absurd (by rw [h]; rfl) (leadN lc)
          · exact absurd t nt)
        entryCsr pin tp (Zn := Zn) E ρ φ co we hCl_now
      by rw [spR, ctxR] at h; exact h
    have view_e : (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k)).Le
        (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k)) := by
      obtain ⟨Zn, vn, npin, co, z, ⟨pc, -, -⟩, -⟩ := id hb
      have hh := BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT (.inl hy) fa
      refine view_of hi hy' hstp (eA.trans G.arch) G.real (congrArg MachEv.Arch.spReg eA).symm
        (congrArg MachEv.Arch.ctxReg eA).symm co fa' nnv (G.nw ci hs _ stp hstp)
        (fun E ρ φ co we => eff_e _ pin tpc _ E ρ φ co we.1) swf cmp hh.2.1 ?_ rfl (fun E we => ?_) z ?_ ?_
      · rw [hh.2.2, eA]; exact G.hreg
      · rw [← pc]; exact we.1.1.2.2
      · rw [eA, S.mabi]; exact M.sep
      · rw [eP, S.mabi]; exact M.osep
    refine hop_of_hopMach hi fa' (fun pin' _ tp => by
      have sel := EmptySel.tgtSel_empty fn hRB hC hE abs (EmptyMoved.hnd_of hP (τ := EmptyWire.trajOf R)) hg CL stubB S.fwd trav hlt' hI ep same hr hs hT hi
        (toM R.T Sh hg) pin' (k, e + 1) hnha_e
        (fun n' ch' cl'' hst' hc'' hCl' => by
          rcases step_of_trace hT ht hy with ⟨ch1, h'⟩ | h'
          · rw [hst'] at h'; cases h'; rw [hc] at hc''; cases hc''; exact hCl_now hCl'
          · have := I.lt hc; have := I.cap; omega) hy'
      obtain ⟨ss, nt'⟩ := sel.1 hlt'
      exact tgtPc_stay tp ss (fun c h => (nt' c h).1) (fun c h => (nt' c h).2.1) (fun c h => (nt' c h).2.2))
      ⟨fun _ => ⟨stp, hstp, sia, swf, nnv, P.arch.spReg, P.arch.ctxReg, G.nw ci hs _ stp hstp,
          G.free pi ci ar0 w0 (i + 1) y' psT lits hA hT' hy', eff_e, fun _ => cmp, view_e⟩,
        fun _ => ⟨0, [], .nil _⟩⟩
  -- a macro step: `he : k.2 = R.E k.1`
  have hcl_n := hcl_n he
  have sk := sk he
  have advOf : ¬ LeadCall cl → ¬ TailRes (P.W g) cl → AdvOp cl.op = true ∧ ∃ kind ws, cl.r = .Ok (.Step kind ws) := by
    intro nlead nt
    rcases sk with ⟨h, -, dat⟩ | ⟨h, -, f, hop⟩ | ⟨-, l, -⟩ | ⟨t, -⟩
    · refine ⟨?_, _, _, h⟩
      have cov := dat.1
      revert cov
      cases cl.op <;> simp [BeamcProofs.CertCheck.SegprodDispatch.Covered, AdvOp]
    · refine ⟨?_, _, _, h⟩
      rcases hop with ⟨h, -⟩ | h <;> rw [h] <;> rfl
    · exact absurd l nlead
    · exact absurd t nt
  have stepOf : AdvOp cl.op = true → ∃ kind ws, cl.r = .Ok (.Step kind ws) := fun a =>
    (advOf (fun l => leadN l a) fun t => by
      rcases t.2.1 with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at a <;> simp [AdvOp] at a).2
  -- the frame op's frame
  have ff : ∀ f, (cl.op = .FrameEnter f ∨ cl.op = .FrameExit f ∨ (TailRes (P.W g) cl ∧ f = (P.W g).mf.frame_size)) →
      BeamcProofs.CertCheck.HopEff.FrameFacts (P.X g) (P.W g) cl f := by
    intro f h
    refine ⟨eA.trans G.arch, by rw [spR, G.arch], by rw [← G.arch]; exact ctxNe, G.csrs f ?_⟩
    rcases h with h | h | ⟨-, h⟩
    · obtain ⟨kind, ws, hr⟩ := stepOf (by rw [h]; rfl)
      exact .inl ⟨cl, kind, ws, hr, .inl h⟩
    · obtain ⟨kind, ws, hr⟩ := stepOf (by rw [h]; rfl)
      exact .inl ⟨cl, kind, ws, hr, .inr h⟩
    · exact .inr h
  have eff := fun mac stay one bnd =>
    eff_silent (T := toM R.T Sh hg) (B := R.B) (k := k.1) (k' := k'.1)
      (evs := (toM R.T Sh hg).evs k.1 (k'.1 - k.1)) I ne sf hi hy' hnx hstp hc mac stay one bnd
      (fun _ => S.mabi.symm) fa.1 swf grow H.env G.logic ff
  -- it is enough to give the machine's part
  suffices key : ((TailRes (P.W g) cl → BeamcProofs.CertCheck.CutChecked.MTrace.macro (toM R.T Sh hg) R.B k.1 ((toM R.T Sh hg).evs k.1 (k'.1 - k.1)) k'.1) ∧
      (LeadCall cl ∧ y.2.2.1.step.val = cl.pB.steps.val.length → R.T.st k'.1 = R.T.st k.1) ∧
      (AdvOp cl.op = true → (∀ l, cl.op ≠ .Label l) →
        OneStep (P.X g) mabi (P.W g) (R.T.st k.1) (R.T.st k'.1) cl) ∧
      (TailRes (P.W g) cl → (R.T.st k.1).m.pc = cl.pos.val + 3 → R.B (k.1 + 1))) ∧
      (∃ n tr, RelSeg (QuietStep (P.X g)) (R.T.st k.1) n tr (R.T.st k'.1)) ∧
      ∀ pin, TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y → TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) y' by
    obtain ⟨⟨mac, stay, one, bnd⟩, quiet, tgt⟩ := key
    have eff' : ∀ entryCsr (pin : EntryPin), TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y →
        ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m) y.1 y.2.1 E ρ φ →
          BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx (P.X g).syms E →
          BeamcProofs.CertCheck.SegprodSound.StepEffectPin (wArena y.1) E
            (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m)
            (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) y').m) (alloc.vec.Vec.deref stp.writes).val
            P.arch.spReg P.arch.ctxReg := by
      intro entryCsr pin tp Zn E ρ φ co we
      have h := eff mac stay one bnd entryCsr pin tp E ρ φ co we hcl_n
      rw [spR, ctxR] at h
      exact h
    have view : (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k.1)).Le
        (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) := by
      obtain ⟨Zn, vn, npin, co, z, ⟨pc, -, -⟩, -⟩ := id hb
      obtain ⟨_, _, q⟩ := quiet
      have hh := BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 CutStepGlue.gcGrows hT (.inl hy) fa
      refine view_of hi hy' hstp (eA.trans G.arch) G.real (congrArg MachEv.Arch.spReg eA).symm
        (congrArg MachEv.Arch.ctxReg eA).symm co fa' nnv (G.nw ci hs _ stp hstp)
        (fun E ρ φ co we => eff' _ pin tpc E ρ φ co we.1) swf cmp hh.2.1 ?_ (quiet_ghost q).1 (fun E we => ?_) z ?_ ?_
      · rw [hh.2.2, eA]
        exact G.hreg
      · rw [← pc]
        exact we.1.1.2.2
      · rw [eA, S.mabi]
        exact M.sep
      · rw [eP, S.mabi]
        exact M.osep
    refine hop_of_hopMach hi fa' (fun pin _ => tgt pin) ⟨fun _ => ?_, fun _ => quiet⟩
    · refine ⟨stp, hstp, sia, swf, nnv, P.arch.spReg, P.arch.ctxReg, G.nw ci hs _ stp hstp,
        G.free pi ci ar0 w0 (i + 1) y' psT lits hA hT' hy', eff', fun _ => cmp, view⟩
  have hm : BeamcProofs.CertCheck.CutChecked.MTrace.macro (toM R.T Sh hg) R.B k.1 ((toM R.T Sh hg).evs k.1 (k'.1 - k.1)) k'.1 := by
    rcases hop with ⟨h, -⟩ | ⟨-, -, a, b, c, d, -⟩
    · exact absurd he (Nat.ne_of_lt h)
    · exact ⟨a, b, c, d, rfl⟩
  have run := run he
  have nlead : ¬ TailRes (P.W g) cl → ¬ LeadCall cl := by
    intro nt lc
    have h := SilentOp.silent_op hRB hC hE h0 hz thunk F T S.entry hop ep hI same (fun _ => run) he pi ci ar0 w0 tr hr
      hpc hs y psT lits y' cl hT hi hy' hc nt
    refine leadN lc (h ?_ ?_) <;> intro f hf' <;>
      rcases lc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> cases hf'.symm.trans h
  by_cases nt : TailRes (P.W g) cl
  · -- a tail resolver's `FrameExit`
    have na : AdvOp cl.op ≠ true := by
      rcases nt.2.1 with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp [AdvOp]
    have hj : y.2.2.1.step.val = cl.pB.steps.val.length + 1 := by
      rcases sk with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, l, -⟩ | ⟨-, h1⟩
      · have := nt.1; rw [h1] at this; cases this
      · have := nt.1; rw [h1] at this; cases this
      · exact absurd nt (EmptySel.lead_notTail l)
      · exact h1
    have tailAt : TailAt (P.W g) cl (R.T.st k.1) d y := by
      rcases pos with ⟨-, h, -⟩ | h | h
      · have := h nt
        omega
      · exact h
      · exact absurd h.1 fun h0 => h0.elim (BeamcProofs.CertCheck.SegprodLand.not_edgeStep I hi hy' hc) hcl_n
    have hpc3 : (R.T.st k.1).m.pc = cl.pos.val + 3 := by
      rcases tailAt.2 with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h
      · omega
    have bnd : (R.T.st k.1).m.pc = cl.pos.val + 3 → R.B (k.1 + 1) := fun _ => by
      rw [hRB]
      exact AbsorbedOf.tail_of (τ := EmptyWire.trajOf R) hP h0 hz (EmptyWire.hop_succ hop he) thunk T.code hf
        (I.ok _ _ hc) tailAt
    have hk' : k'.1 = k.1 + 1 := by
      have := BeamcProofs.CertCheck.SegprodLand.macro_end (n := 0) hm (bnd hpc3) fun j h1 h2 => by omega
      exact this
    refine ⟨⟨fun _ => hm, fun h => absurd nt (EmptySel.lead_notTail h.1), fun a _ => absurd a na, fun _ => bnd⟩,
      ?_, fun pin' tp => ?_⟩
    · have hopx : P.prog.opAt (R.T.st k.1).func (R.T.st k.1).m.pc = some (.FrameExit (P.W g).mf.frame_size) := by
        obtain ⟨-, h, -⟩ := BeamcProofs.CertCheck.SegprodTrace.tail_steps I hc (tailCall_of_tailRes nt)
        unfold MachEv.Prog.opAt
        rw [hf, T.code, hpc3]
        exact h
      obtain ⟨tr', q⟩ := quiet_range (R := R) (a := k.1) Sh hg S.mabi 1
        (fun n h => by
          have := hm.2.2.2.1 k.1 hm.1 n h
          omega)
        (fun m h1 h2 => by
          obtain rfl : m = k.1 := by omega
          exact callee_none hopx rfl)
        fun m h1 h2 o => H.lim m h1 (by omega) o
      rw [hk']
      exact ⟨1, tr', q⟩
    · refine BeamcProofs.CertCheck.SegprodLand.tailLand_of hm I sf hi hy' hnx (fun c1 h1 _ => ?_) (fun c1 h1 => ?_)
        cl hc nt tp
      · rw [hc] at h1
        cases h1
        exact bnd
      · rw [hc] at h1
        cases h1
        exact ⟨by rw [eA]; exact spR, by rw [eA]; exact ctxNe, sv, lrN⟩
  -- an op that falls through or moves the frame
  have nlead := nlead nt
  obtain ⟨adv, kind, ws, hstep⟩ := advOf nlead nt
  have one := oneStep_of_hop hRB h0 hz thunk T hg hop he run hP F S.entry hf hs hc adv nl Sh
  have ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) cl.entry := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact h
    · exact absurd h.1 nt
    · exact absurd h.1 fun h0 => h0.elim (BeamcProofs.CertCheck.SegprodLand.not_edgeStep I hi hy' hc) hcl_n
  have hj : y.2.2.1.step.val = cl.pA.steps.val.length := by
    rcases sk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, l, -⟩ | ⟨t, -⟩
    · exact h
    · exact h
    · exact absurd l nlead
    · exact absurd t nt
  have ms := moveSel_stepped I sf hi hy' hnx hstp hk hc hj
  refine ⟨⟨fun t => absurd t nt, fun h => absurd h.1 nlead, fun _ _ => one, fun t => absurd t nt⟩, ?_,
    fun pin' tp => ?_⟩
  · obtain ⟨j, hkj, hk', hin, hsj, pass⟩ :=
      macro_op hRB h0 hz thunk T hg hop he run hP F S.entry hf hs hc adv nl ha
    have hopc : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some cl.op := by
      rw [hsj]
      show P.prog.opAt (R.T.st k.1).func cl.pos.val = _
      unfold MachEv.Prog.opAt
      rw [hf, T.code]
      exact cl.atOp
    obtain ⟨n, hn⟩ : ∃ n, j + 1 = k.1 + n := ⟨j + 1 - k.1, by omega⟩
    rw [hn] at hin
    obtain ⟨tr', q⟩ := quiet_range (R := R) (a := k.1) Sh hg S.mabi n hin
      (fun m h1 h2 => by
        rcases Nat.lt_or_ge m j with h | h
        · exact (pass m h1 h).call
        · obtain rfl : m = j := by omega
          exact callee_none hopc adv)
      fun m h1 h2 o => H.lim m h1 (by omega) o
    rw [hk', hn]
    exact ⟨n, tr', q⟩
  · refine tgtPc_move tp ms (callLand_of (mabi := mabi) (P := [P.arch.ctxReg, P.arch.spReg]) (riConst_of_inv I)
      (fun c1 h1 => ?_) G.keep ms fun c1 h1 => ?_) <;> rw [hc] at h1 <;> cases h1
    · exact ⟨⟨_, _, hstep⟩, fun _ _ => adv, by rw [eA]; exact spR, by rw [eA]; exact ctxNe, lrN, sv,
        by rw [ctxR]; simp, by rw [spR]; simp⟩
    · exact one

end Run

/-- **`StayRuns.hop` where `StepsOwe.step` / `.left` are asked**: from their premises, a listed path the position is on
among them, and the named `SegStat` / `HopRun`. -/
theorem stay_hop (R0 : Reads) {row : MachEv.AbiRow} {sigs : BeamcProofs.SsaSym.Sigs}
    (S : BeamcProofs.RouteB.Checker.WholeStep.ProgStat P mabi row sigs) {R : WRun P mabi}
    (r : BeamcProofs.RouteB.Checker.WholeStep.RunStat R) {g : Nat} (hg : g < P.nfun) (G : SegStat P g)
    {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {π : Nat → Nat} {i : Nat} {σs : FullMachine.State World}
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} {k0 : Nat} (trav : R.Trav g c k0 i k)
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (hop : R.T.hop R.B R.E k ev k') (hpx : ∃ p ∈ P.paths g, Extends p c π i) (H : HopRun R g k k') (b : Nat) :
    ∀ pi ci ar0 w0 tr, RunAt (P.X g) c (BeamcProofs.RouteB.Checker.push π i b) i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) y psT lits y',
    TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
    Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' →
    Facts y'.1 → y'.2.2.2.2 = true → ∀ Zn,
    Hop (P.X g) (P.W g) ci (R.T.st k.1) (R.T.st k'.1) Zn psT.lits psT
      (P.cm g k0 pi ar0 w0) (P.ma g k0 pi ar0 w0) (P.X g).segs.val[ci.val]
      (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y y' :=
  fun _ _ _ _ _ hr hpc hs _ _ _ _ hT hi fa hy Zn =>
    hop_of_run S.facts r.B r.Cut r.E r.frames r.pc S.thunk r.abs S.prod S.shared hg (S.fn g hg) G hop
      (fun _ => r.noStub S trav hop) trav ep hI
      (fun j hj => by unfold BeamcProofs.RouteB.Checker.push; rw [ite_eq_right (by omega)])
      (fun _ => r.branch S hg trav hop hI hpx) H (r.mem k.1 (WTrace.hop_in hop).1) R0 hr hpc hs hT hi fa hy Zn

end BeamcProofs.RouteB.Checker.HopMachOf
