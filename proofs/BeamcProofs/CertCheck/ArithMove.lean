import BeamcProofs.CertCheck.ArithPair
import BeamcProofs.CertCheck.CallAt

/-!
# The source's move at an arithmetic call (ARITH-CALL-RUN; LV)

The rule of `B_ADD` and `B_SUB`, beside `call_move` / `inv_call`. The accepted paths of one machine step can pair the
call with different rows of the source, so there is no row all of them stop at. What they have in common is taken from
the call's own outcome:

* the operation raises: the source runs silently to the row of any one path and ends there (`arith_raises`);
* it gives a value: each path's source has a state past its row, all of them on one deterministic silent run from `σs`,
  and the source moves to the first of them (`next_common`). Each path's own state is a silent run further (`Lag`), and
  the move has at least the row's step (`arith_move`). `inv_arith` is the invariant there.

`ArithReads` is what the machine owes a path before the call (its two argument words, and what they represent),
`ArithRuns` what it owes after a call that returned.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.ArithPair (Starts arith_start)
open BeamcProofs.CertCheck.ArithStep (arithOp arithRes next_common)
open BeamcProofs.CertCheck.ArithStep (IsAnyArith arithOp)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn Grow)
open BeamcProofs.CertCheck.PendPin (PendFree)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers)
open BeamcProofs.RouteB.Checker.MachInv (FlagState RegHolds)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Cut.Word (ResPlus)
open BeamcProofs.Sim (LaneRepr)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **What one path's walk and the machine give of the call's arguments**: the walk stops at the barrier of the
operation `o`, with the machine read as it is, and the two argument words represent `va` and `vb`. -/
structure ArithArgs (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (σt : BeamcProofs.Sim.MachEv.State World) (y : WState) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (op : Std.U32) (args : alloc.vec.Vec Std.U32) (o : I64Op) (va vb : FullVal) :
    Prop where
  arith : IsAnyArith op
  is : arithOp op = o
  same : seen X W ci σt y = σt
  words : ∃ (xs : Slice Std.U32) (argWord : Nat → BitVec 64),
    certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st) ∧
    (∀ j (hj : j < args.val.length), args.val[j] ≠ BeamcCore.Opt.ssa_sym.sym.NONE) ∧
    (∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
      {φ : Nat → FlagState}, BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx →
        E.spEntry = pin.sp → ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j) ∧
    ArgsRepr (heapView X.arch X.prog σt) ((List.range 2).map argWord) [va, vb]

/-- **Every accepted run of the step stops at the arithmetic call** `o` on `va`, `vb`. -/
def ArithReads (X : CutCtx World) (pin : EntryPin) (c : Nat) (W : SegCalls) (π' : Nat → Nat) (i : Nat)
    (σt : BeamcProofs.Sim.MachEv.State World) (o : I64Op) (va vb : FullVal) : Prop :=
  ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur step op imm
      args, TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) → ArithArgs X W pin ci σt y ar st op args o va vb

/-- **What the machine owes at an arithmetic call that returned** `ret` for the value `v`, over the step's accepted
runs: each one's target half and prophecy, and the registers that hold the barrier's result hold `ret`. -/
structure ArithRuns (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls) (π' : Nat → Nat) (i : Nat)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (v : FullVal) (ret : BitVec 64) : Prop where
  repr : LaneRepr (heapView X.arch X.prog σt') .Term ret v
  run : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
      step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
    InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
    CallTgt X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
      ar2 st2 cur2 ∧
    (∃ RR H, pw pi = pwOf X RR H ci pi ∧ H (i + 1) = heapView X.arch X.prog σt' ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) ∧
    ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, (∃ q, RegHolds st2 q r.val) ∧
      ∀ q, RegHolds st2 q r.val → (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m).reg q = ret

/-- A state a silent run goes on from is at no tail call. -/
theorem quiet_notTail {X : CutCtx World} {σ : State World} (q : Quiet X.f X.base X.m σ) : ¬ AtTail X σ := by
  rintro ⟨b, sb, hb, pc, lt⟩
  obtain ⟨-, b', sb', hb', ⟨k, ins, hk, pc', -⟩ | ⟨pc', nl⟩⟩ := q
  · have hz := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_of_lt hz) (pc.symm.trans pc')
    omega
  · obtain ⟨rfl, -⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_refl _) (pc.symm.trans pc')
    exact nl lt

section At

variable {X : CutCtx World} {c : Nat} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
  {tr : List (Nat × Nat)} {i : Nat} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
  {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
  {step op : Std.U32} {imm : alloc.vec.Vec Std.U64} {args : alloc.vec.Vec Std.U32}
  {entryCsr : Nat → BitVec 64} {pin : EntryPin} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
  {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
  {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
  {σt : BeamcProofs.Sim.MachEv.State World} {o : I64Op} {va vb : FullVal}

/-- `arith_start` at an accepted run of the step, at any valuation the invariant has there. -/
theorem start_at (R0 : Reads) (gcG : GcGrows) (S : CallStat X)
    (hreg : X.abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    (hlt : i + 1 < tr.length) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2)
    (A : ArithArgs X W pin ci σt y ar st op args o va vb)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} {rv : Std.U32 → FullVal → Prop}
    (coh : CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin (heapView X.arch X.prog σt) (ma pi ar0 w0))
    (al : AliveIn y.1 psT y.2.1.epoch)
    (src : SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val rv)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    Starts X c pi ci ar0 w0 i step psT ps' st2 σs o va vb npin vn (pw pi ar0 w0) arS0 psS0 wS0 := by
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
  have nnv := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA ct hlt ht hpc hsg hi hte).1
  have coh' := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi fa nnv coh
  have pf : PendFree psT psT.lits (y.1, y.2.1) := by
    obtain ⟨_, _, _, -, -, -, -, ⟨h, -⟩, -⟩ := hb
    exact h
  obtain ⟨ia, rfl, same, xs, argWord, hres, nn, words, rep⟩ := A
  have pfB := pendFree_stop R0 hi coh.1 pf
  rw [same] at coh
  have hNone : BeamcCore.Opt.ssa_sym.sym.NONE = BeamcCore.CertCheck.ssa_sym.sym.NONE := by
    rw [BeamcCore.Opt.ssa_sym.sym.NONE, BeamcCore.CertCheck.ssa_sym.sym.NONE]
  have hreg' : X.abi.heap_reg ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg :=
    fun h => hreg (hNone ▸ h)
  have nn' : ∀ j (hj : j < args.val.length), args.val[j] ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE :=
    fun j hj h => nn j hj (hNone ▸ h)
  exact arith_start R0 gcG hA ht hpc hsg (S.fwd _ hsg) ct hi hte ia coh zin mvi al src fa fa2
    (valUniq_next hA ct hlt ht hpc hsg hi hte) coh'.1 pfB nnv S.lk S.lf S.stat hreg' al8 hnc hres nn' words rep hs

end At

section Step

variable {X : CutCtx World} {paths : List CPath} {p : CPath} {c : Nat} {π : Nat → Nat} {i : Nat}
  {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
  {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
  {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
  {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
  {σt σt' : BeamcProofs.Sim.MachEv.State World} {o : I64Op} {va vb v : FullVal} {ret : BitVec 64}

/-- One path of the step, at its start. -/
theorem arith_first (R0 : Reads) (gcG : GcGrows) (S : CallStat X)
    (hreg : X.abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (reads : ArithReads X pin c W (push π i (p.choice i)) i σt o va vb) :
    ∃ pi ci ar0 w0 step psT ps' st2 npin vn pw arS0 psS0 wS0,
      Starts X c pi ci ar0 w0 i step psT ps' st2 σs o va vb npin vn pw arS0 psS0 wS0 := by
  obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := run_of_listed hP acc hp hext hlt
  obtain ⟨hci, hA, ct, hlt', hpre⟩ := id hr
  obtain ⟨hpc, hsg, -⟩ := id ct
  obtain ⟨moves, hm⟩ := src_of_run hP hp hext hr hsg
  obtain ⟨y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht, hrun, fa, vu, hi, hte, fa2⟩ :=
    barrier_of_src hA ct hlt' hpc hsg (hm.symm.trans hsrc)
  have hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT :=
    hI pi ci ar0 w0 tr hci hA ct (by omega)
      (fun j hj => (hpre j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu hrun
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := id hb
  replace src := srcPart_of_stop R0 ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  exact ⟨pi, ci, ar0, w0, step, psT, ps', st2, npin, vn, _, arS0, psS0, wS0,
    start_at R0 gcG S hreg al8 hnc hA ct hlt' ht hpc hsg hb hi hte fa2
      (reads pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ht hi) coh zin mvi al src hs⟩

/-- **The source holds no exception at an arithmetic call**, its frame being at a point `CaughtPos` allows. -/
theorem arith_free (R0 : Reads) (gcG : GcGrows) (S : CallStat X)
    (hreg : X.abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (reads : ArithReads X pin c W (push π i (p.choice i)) i σt o va vb)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σs) : σs.frame.caught = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, free, -⟩ :=
    arith_first R0 gcG S hreg al8 hnc hP acc hp hext hlt hsrc hI reads
  exact free pos

/-- **The operation raises**: the source runs silently to the row of a path, and its step there ends the run with the
operation's exception, no handler being above it. -/
theorem arith_raises (R0 : Reads) (gcG : GcGrows) (S : CallStat X)
    (hreg : X.abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (reads : ArithReads X pin c W (push π i (p.choice i)) i σt o va vb) (nh : σs.frame.handlers = []) {e : Exception}
    (he : arithRes o va vb = .error e) :
    ∃ σ1 tr1, ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧ BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom X.runtime X.code σ1 [] e σ1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, σ1, tr1, run, er, pk, -, -, -, bad, -⟩ :=
    arith_first R0 gcG S hreg al8 hnc hP acc hp hext hlt hsrc hI reads
  exact ⟨σ1, tr1, run, er, pk, bad e he (pk.handlers nh)⟩

/-- **The operation gives a value**: the source moves to the first state past a path's row, by at least one step, and
every accepted run's event premises hold there. -/
theorem arith_move (R0 : Reads) (gcG : GcGrows) (S : CallStat X)
    (hreg : X.abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (reads : ArithReads X pin c W (push π i (p.choice i)) i σt o va vb) (nh : σs.frame.handlers = [])
    (nc : σs.frame.caught = none)
    (hv : arithRes o va vb = .ok v)
    (runs : ArithRuns X entryCsr entryCsr' pin c cm ma pw W (push π i (p.choice i)) i σs σt σt' v ret) :
    ∃ σs' tr1, ResPlus (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σs' ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σs' ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur ev' ps'
          ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
        InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, ev', false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
        ¬ LeftAt X c pi ci ar0 w0 ps'.bars.val.length ∧
        EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σs' σt σt' pi ci ar0 w0 X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur ev' ar2 st2 cur2 ∧
        CallPostBack X entryCsr pin c cm ma pw W σs σs' σt σt' pi ci ar0 w0 y psT ps' st2 cur2 ar2 ev' := by
  -- the states a silent run and the row's step reach
  let G : State World → Prop := fun σ => ∃ tr1, ResPlus (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ ∧
    eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ
  have inG : ∀ {σ1 σ' : State World} {tr1 : BeamcProofs.Spec.Trace},
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 → eraseInternalEvents tr1 = [] → ProcKeep σs σ1 →
      Quiet X.f X.base X.m σ1 →
      BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next [] σ' → ProcKeep σ1 σ' → G σ' := by
    intro σ1 σ' tr1 run er pk q next pk'
    refine ⟨tr1 ++ [], ResPlus.after ⟨[], σ', [], q, next, .refl _, rfl⟩ run, ?_, pk.trans pk'⟩
    rw [List.append_nil]
    exact er
  obtain ⟨σs', ⟨tr1, plus, er, pk⟩, common⟩ := next_common (P := Quiet X.f X.base X.m) (runtime := X.runtime)
    (code := X.code) nh nc (G := G) (fun σ ⟨tr1, r, e, k⟩ => ⟨tr1, r.via, e, k⟩) (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, σ1, tr1, run, er, pk, q, -, -, -, good⟩ :=
        arith_first R0 gcG S hreg al8 hnc hP acc hp hext hlt hsrc hI reads
      obtain ⟨σ', next, pk', -⟩ := good v hv
      exact ⟨σ', inG run er pk q next pk'⟩)
  refine ⟨σs', tr1, plus, er, pk, ?_⟩
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev' ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨-, step, op, imm, args, rfl⟩ := barrier_of_move hP hp hext hsrc hr hs ht hi
    (fun _ => nobad_of_event hr.2.2.1 ht hpc hs hi hte)
  obtain ⟨-, hA, ct, hlt', -⟩ := id hr
  have A := reads pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi
  obtain ⟨tgt, ⟨RR, H, pwE, hH, hR⟩, held⟩ := runs.run pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args
    ps' ar2 st2 cur2 ht hb hi hte fa2
  have P := callPrem_of R0 gcG hA ct hlt' ht hpc hs hb hi hte fa2 tgt
  obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  refine ⟨?_, ?_, ?_⟩
  · -- the row is no tail call's
    obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := id hb
    replace src := srcPart_of_stop R0 ht hpc hs hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
    obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs0, -⟩ := src_walk_of_accepted hA
    obtain ⟨_, _, -, -, -, -, nl, -⟩ :=
      start_at R0 gcG S hreg al8 hnc hA ct hlt' ht hpc hs hb hi hte fa2 A coh zin mvi al src hs0
    rw [hbars, List.length_append, List.length_singleton]
    exact nl
  · refine
      { nobad := fun _ h => by cases h
        nofail := fun _ _ _ h => by cases h
        br := fun _ _ _ h => by cases h
        op := fun _ => P.op
        mv := fun _ => P.mv
        gc := fun _ h => by cases h
        bar := ?_ }
    intro step' o' imm' args' e
    simp only [certcheck_mach.Ev.Barrier.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨P.sia, P.nnv, P.nnv2, P.tgt, ?_⟩
    intro Zn vn npin fz coh zin mvi al pp src
    refine .inl fun arS0 psS0 wS0 hs0 => .inl ?_
    obtain ⟨σ1, tr2, run, er2, pk2, q, -, -, -, good⟩ :=
      start_at R0 gcG S hreg al8 hnc hA ct hlt' ht hpc hs hb hi hte fa2 A coh zin mvi al src hs0
    obtain ⟨σ', next, pk', land⟩ := good v hv
    exact (land RR H (by rw [pwE]) ret (by rw [hH]; exact runs.repr) (by rw [hR]; exact held) σs'
      (common σ' (inG run er2 pk2 q next pk'))).1
  · intro _ hpx step' o' imm' args' e
    simp only [certcheck_mach.Ev.Barrier.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    intro Zn vn npin fz coh zin mvi al pp src ss b0 k0 k_cont sb0 si0 ok_k hpair hrow _ _ _ _ hkval
    refine ⟨?_, ?_⟩
    · refine fun arS0 psS0 wS0 hs0 => .inl ?_
      obtain ⟨σ1, tr2, run, er2, pk2, q, -, -, -, good⟩ :=
        start_at R0 gcG S hreg al8 hnc hA ct hlt' ht hpc hs hb hi hte fa2 A coh zin mvi al src hs0
      obtain ⟨σ', next, pk', land⟩ := good v hv
      exact (land RR H (by rw [pwE]) ret (by rw [hH]; exact runs.repr) (by rw [hR]; exact held) σs'
        (common σ' (inG run er2 pk2 q next pk'))).1
    · intro arS0 psS0 wS0 hs0
      obtain ⟨σ1, tr2, run, er2, pk2, q, -, -, -, good⟩ :=
        start_at R0 gcG S hreg al8 hnc hA ct hlt' ht hpc hs hb hi hte fa2 A coh zin mvi al src hs0
      obtain ⟨σ', next, pk', land⟩ := good v hv
      exact (land RR H (by rw [pwE]) ret (by rw [hH]; exact runs.repr) (by rw [hR]; exact held) σs'
        (common σ' (inG run er2 pk2 q next pk'))).2 hpc hpx ss b0 k0 k_cont sb0 si0 ok_k hpair hrow hkval

/-- **`Inv` after an arithmetic call that returned**, before the listed path's last step, with the source's move to it:
no path is past a tail call. -/
theorem inv_arith (R0 : Reads) (gcG : GcGrows) (bgc : BarrierGcGrowsP) (S : CallStat X)
    (hreg : X.abi.heap_reg ≠ BeamcCore.Opt.ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false) (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    (hp : p ∈ paths) (hext : Extends p c π i) (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true)
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (reads : ArithReads X pin c W (push π i (p.choice i)) i σt o va vb) (nh : σs.frame.handlers = [])
    (nc : σs.frame.caught = none)
    (hv : arithRes o va vb = .ok v)
    (runs : ArithRuns X entryCsr entryCsr' pin c cm ma pw W (push π i (p.choice i)) i σs σt σt' v ret)
    (opens : SlotOpens X c cm (push π i (p.choice i)) i σt') :
    ∃ σs' tr1, ResPlus (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σs' ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σs' ∧ LeftNone X c (push π i (p.choice i)) (i + 1) ∧
      Inv X entryCsr' pin cm ma pw W c (push π i (p.choice i)) (i + 1) σs' σt' := by
  obtain ⟨σs', tr1, plus, er, pk, evt⟩ :=
    arith_move R0 gcG S hreg al8 hnc hP acc hp hext hlt hsrc hI reads nh nc hv runs
  have no : ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 ≠ true := by
    intro pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'
    obtain ⟨ar', st', cur', ev', run'⟩ := y'
    simp only at hy'
    subst hy'
    cases (barrier_of_move hP hp hext hsrc hr hs ht hi (fun h => by cases h)).1
  have quiet : Quiet X.f X.base X.m σs := by
    obtain ⟨_, _, _, q, -⟩ := plus
    exact q
  have nt := quiet_notTail quiet
  obtain ⟨-, ln⟩ := left_call (σ1 := σs) hP hp hext hsrc
    fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hy fa vu hi hte fa2 =>
      iff_of_false nt (evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht
        (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
          (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [ite_eq_right (by omega)])) y psT lits ht fa vu hy)
        hi hte fa2).1
  refine ⟨σs', tr1, plus, er, pk, ln nt, ?_⟩
  refine inv_step (inv_congr hI fun j hj => by unfold push; rw [ite_eq_right (by omega)]) gcG
    (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter X)
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi _ hy' =>
      absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi))
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
      absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi)) opens ?_
  intro pi ci ar0 w0 tr hr hpc hpx hs y psT lits ar st cur ev ps' ar2 st2 st3 cur2 bar_cont rd smf_allow
    ht hb hi hte hbc hsmf hsr_rd hpost fa sm
  obtain ⟨_, e, cpb⟩ := evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa
  exact invBody_event_post bgc gcG hr.2.1 ht hpc hpx hs hb hi hte hbc hsmf hsr_rd hpost fa e.nobad e.nofail
    S S.lk S.lf BeamcProofs.CertCheck.BootShape.termLane sm e.br e.op e.mv e.gc e.bar cpb

end Step

end BeamcProofs.CertCheck.CallMove
