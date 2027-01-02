import BeamcProofs.CertCheck.RaiseVals
import BeamcProofs.RouteB.Checker.LeftArm
import BeamcProofs.RouteB.Checker.UnwindArm

/-!
# A step that raises, from where the source stands (UNW-BOUNDARY; LV)

`UnwindArm`'s arms speak of the source at the row that raises. An index's `Inv` lets the source be behind it: silent
rows since the last pair are not run yet. `raiseTo_of` gives `StepW`'s raising clauses (`RaiseTo`) from the source's
silent run to that row (`BarrierStop.barrier_stop` at a builtin's call, `PathExit.src_end` at a `Raise`) and the arm
there. `raise_clause` is the `.raise` clause so, from what `RaiseVals.raise_vals` gives at the `CallRt Raise`: the class
and the reason the source throws are the ones the machine's argument registers hold.

Named premises of `raise_clause`, beside those of `UnwindArm.raise_arm`: `nh` (no handler takes the exception: N1), and
of the ABI table `hargs` (the producer's argument registers are the architecture's) and `hxc` (the class codes; for
`abiReal` it is `Sim.F0.excClassOf_tag`).
-/

namespace BeamcProofs.RouteB.Checker.RaiseArm

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Extracted.CoreToFullSsa (exceptionClass)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.UnwindPos
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.LeftArm (left_move)
open BeamcProofs.SsaSym.Ext (ResVia)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
  {Stack : List (Kont World) → State World → MachEv.State World → Prop}

/-- **A raising step from a source that is behind**: it runs silently to `σ1`, the row that raises. `arm`:
`UnwindArm.raise_arm`, `bif_arm` or `resolver_arm` there. -/
theorem raiseTo_of {Q : State World → Prop} {σs σ1 : State World} {tr : Trace} {k k' : Nat × Nat} {ev : Trace}
    (run : ResVia Q P.runtime P.code σs tr σ1) (er : eraseInternalEvents tr = [])
    (arm : eraseInternalEvents ev = eraseInternalEvents (preOf P σ1) ∧ wdepthT R k' ≤ wdepthT R k ∧
      ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σ1 k') : RaiseTo P mabi R Stack σs k ev k' := by
  obtain ⟨h, hd, hC⟩ := arm
  obtain ⟨b, evs, hmv, he⟩ := left_move (mabi := mabi) (R := R) run er hd
  refine ⟨b, σ1, evs, hmv, ?_, hC⟩
  have e : ∀ x y : Trace, eraseInternalEvents x = [] → eraseInternalEvents (x ++ y) = eraseInternalEvents y :=
    fun x y hx => by rw [eraseInternalEvents_append, hx, List.nil_append]
  exact h.trans (e evs (preOf P σ1) he).symm

/-- An argument register of the producer's list is the architecture's. -/
theorem arg_of {arch : MachEv.Arch} {rs : List U8} (h : rs.map (·.val) = arch.cArgs) {j : Nat} {r : U8}
    (hr : rs[j]? = some r) (m : MState) : arch.arg m j = m.regs r.val := by
  unfold MachEv.Arch.arg
  rw [← h, List.getElem?_map, hr]
  rfl

/-- A class code is not zero. -/
theorem class_ne {cl : U64} {cls : ExcClass} (h : exceptionClass cl = some cls) : BitVec.ofNat 64 cl.val ≠ 0 := by
  unfold exceptionClass at h
  split at h
  · next e => rw [e]; decide
  · next e => rw [e]; decide
  · next e => rw [e]; decide
  · cases h

/-- **`StepW`'s `.raise` clause**, from the walk's position at the `CallRt Raise` and what `RaiseVals.raise_vals` gives
there: `src` … `reason`. -/
theorem raise_clause (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) (hW : ProducerOf P) (CL : ∀ g, g < P.nfun → CutLabels P g)
    (fr0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (Sh : P.Shared) {g : Nat} (T : TableOf P g) (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hhop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1) {pin : EntryPin} {ci : Usize}
    {y : WState} (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal)
    {s : MachEv.State World} (hs : s = movePc (R.T.st k.1) c.pos.val) {ops : List beamc_core.mach.MachOp}
    {pcs : List Nat} (hL : pcs.length ∈ P.ulens) (hops : P.prog.funcs[s.func]? = some ops)
    (hpc : PropCode P.arch P.prog s.func ops pcs) (h0 : pcs[0]? = some (s.m.pc + 1))
    (hpend : s.proc.pendingExit = none)
    (hfr : ∀ fr ∈ s.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hk : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl) (hres : (P.tbl.row cal).resumes = .next) {l sf : U32}
    (hop : c.op = .CallRt .Raise sf) (hjmp : ops[s.m.pc + 1]? = some (.Jmp l)) (hsem : (P.tbl.row cal).sem = .raise)
    (hcol : (P.tbl.row cal).collects = false)
    (hbuf : (P.tbl.row cal).TouchesBuf mabi s.m → MachEv.XExtraSep mabi P.prog s)
    (htr : ∃ st, mabi.traceRepr (MachEv.heapView P.arch P.prog (R.T.st k'.1))
      (MachEv.ctxWord mabi (R.T.st k'.1) .excTrace) (R.T.st k'.1).proc.excTrace st)
    (hargs : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (hxc : ∀ {cl cls}, exceptionClass cl = some cls → mabi.excClassOf (BitVec.ofNat 64 cl.val) = some cls)
    -- the source's `Raise`
    {Q : State World → Prop} {σs σ1 : State World} {tr : Trace} {a1 a2 : U8} {cl : U64} {cls : ExcClass}
    {o : FullSsa.Operand} {x : FullVal} (run : ResVia Q (P.X g).runtime (P.X g).code σs tr σ1)
    (er : eraseInternalEvents tr = [])
    (row : ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? =
      some (.control (.throwException cls o (.constant .nil)))) (read : o.read σ1.frame.regs = some x)
    (nh : RaiseLand.StackLand P.code σ1) (h1 : c.pB.ri.args.val[1]? = some a1) (h2 : c.pB.ri.args.val[2]? = some a2)
    (hcls : exceptionClass cl = some cls) (class_ : (R.T.st k.1).m.regs a1.val = BitVec.ofNat 64 cl.val)
    (reason : FullRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) ((R.T.st k.1).m.regs a2.val) x)
    (land : UnwStacked P mabi R Stack σ1 k'.1) : RaiseTo P mabi R Stack σs k ev k' := by
  obtain ⟨-, -, -, e4, e5, -⟩ := Sh g hg
  rw [e4, e5] at run
  rw [e5] at row
  have hopc : P.prog.opAt s.func s.m.pc = some (.CallRt .Raise sf) := by
    have h : opOf P s = some c.op := call_opAt c (by rw [hs]; exact (ht.1.trans (Sh g hg).2.2.2.2.2) ▸ T.code)
      (by rw [hs]; rfl)
    rw [hop] at h
    exact h
  have a1' : P.arch.arg s.m 1 = BitVec.ofNat 64 cl.val := by
    rw [arg_of hargs h1, hs]
    exact class_
  have a2' : P.arch.arg s.m 2 = (R.T.st k.1).m.regs a2.val := by
    rw [arg_of hargs h2, hs]
    rfl
  have view : MachEv.heapView P.arch P.prog s = MachEv.heapView P.arch P.prog (R.T.st k.1) := by
    rw [hs]
    exact MachEv.heapView_congr rfl rfl rfl
  exact raiseTo_of run er (UnwindArm.raise_arm (Stack := Stack) hP hA hRB hE hW CL fr0 hz thunk Sh T hg hhop he br ht hc
    hcal nres hs hL hops hpc h0 hpend hfr hk hres hopc hjmp (RaiseFrom.raisesFrom_raise row read nh.frame) hsem hcol
    hbuf (by rw [a1']; exact class_ne hcls) (by rw [a1']; exact hxc hcls) (by rw [view, a2']; exact reason) htr land)

end BeamcProofs.RouteB.Checker.RaiseArm
