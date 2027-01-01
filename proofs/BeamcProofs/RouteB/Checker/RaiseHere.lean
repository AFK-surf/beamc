import BeamcProofs.CertCheck.RaiseHomes
import BeamcProofs.RouteB.Checker.CallHomes
import BeamcProofs.RouteB.Checker.GcRun
import BeamcProofs.RouteB.Checker.Pending
import BeamcProofs.RouteB.Checker.RaiseClause
import BeamcProofs.RouteB.Checker.RaiseFrom
import BeamcProofs.RouteB.Checker.RtOutRun

/-!
# What the unwinding of a lowered `Raise` starts with, on the run (`StepFacts.raiseLand`; STEP-RAISED; LV; x86-64)

The machine makes `CallRt Raise`, whose row runs no code of the program, collects nothing and leaves the world alone, and
stands at the frame's propagation code; the source waits at its raise. `unwStacked_raise` is `CutWhole.UnwStacked` there:

* what is left of the source's step is the unwinding from its own state (`RaiseFrom.raisesFrom_raise`);
* the callers are those the walk had (`KeptStep.kept_row`), the two worlds as far apart as before (`Ahead.row`);
* the entry words are at the callee-saved registers' homes, by the check `csr_raise_ok` made there
  (`RaiseClause.RaiseAt.homes`, `RaiseHomes.raise_up`), and the row keeps them (`GcRun.homeCsr_row`).

`StepsOwed.steps_owed` takes it as `raiseLand`. A builtin's raise is `RtOutRun.out_direct`'s.
-/

namespace BeamcProofs.RouteB.Checker.RaiseHere

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CaughtPos (Held)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RaiseHomes (SavedUp raise_up)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WorldAhead (Ahead)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.GcRun (callee_at entry_nc homeCsr_row row_run)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RaiseClause (RaiseAt)
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom raisesFrom_raise)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet ProcKeep)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **The callers and the entry words after a lowered `Raise`'s row** (`StepFacts.raiseLand`), the source at its raise. -/
theorem unwStacked_raise (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m)) {k k' : Nat × Nat}
    {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k') {eC : Nat → BitVec 64} {pin : EntryPin} {ci : Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (A : RaiseAt P g eC pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1)
    {ks : List (Kont World)} {σs σ1 : State World} (stack : StackR P abiReal R row ks σs (R.T.st k.1))
    (ent : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1) {tr1 : Trace} {cls : ExcClass}
    {o : Operand} {x : FullVal}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (pk : ProcKeep σs σ1) (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs)
    (at_ : ((P.X g).code.blocks σ1.currentModule)[σ1.frame.point.pc]? =
      some (.control (.throwException cls o (.constant .nil)))) (read : o.read σ1.frame.regs = some x) :
    UnwStacked P abiReal R (StackR P abiReal R row) σ1 k'.1 := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, -, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have fc := S.ret.fc
  rw [x86] at fc
  obtain ⟨n, hcop⟩ := A.op
  -- the row
  obtain ⟨next, coll, sem⟩ : (P.tbl.row (.rt .Raise)).resumes = .next ∧ (P.tbl.row (.rt .Raise)).collects = false ∧
      (P.tbl.row (.rt .Raise)).sem = .raise := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Raise n) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  obtain ⟨j, tr, -, -, hinj, hsj, hcal, sat, -⟩ := row_run S r hg hop he br A.pos A.call
    ((callee_at S hg cl).1 _ _ hcop) (by rintro (h | h | h) <;> cases h)
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 (WTrace.hop_in hop).2 cb.running
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  have satX := sat
  rw [x86] at satX
  -- the entry words at the homes, before the row and after it
  have saved : SavedUp (P.X g).abi.csr_slots.val P.prog (R.T.st k.1) pin.sp := by
    refine ⟨?_, CallHomes.saved_fit fc _, fun hs => ?_⟩
    · have h := F.slots
      rw [x86] at h
      rw [fk]
      exact h
    · have h0 : P.prog.frameSize (R.T.st k.1).func ≠ 0 := fun h => hs (fc.noSave0 _ h)
      have en : (R.T.st k.1).entered = true := hereS.frames.entered (by
        show dep (R.T.st k.1).func cl.pos.val = true
        rw [fk] at h0 ⊢
        exact cs.run.callRt _ _ _ _ hopP h0)
      obtain ⟨_, hs0, -⟩ := id A.pos
      have sp : cl.pB.ri.sp.val = Arch.x86.spReg := by
        rw [((F.table.inv ci hs0).lp _ _ A.call).2.ri, F.ri.1, x86]
      have u := raise_up A.pos A.call hcop en sp (eA.trans x86) (by rw [eP, eF]; exact frame) (by rw [eP]; exact hs)
      rw [eP] at u
      exact u
  have homes : ∀ q ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k'.1) q = eC q := by
    rw [x86]
    intro q hq
    exact (homeCsr_row cs.run (tblFacts_of S x86) fc hereS.frames hereS.extra hcal nofun next coll satX hq).trans
      (A.homes saved q hq)
  have entE := entry_nc S x86 cs (t0 := R.T.st k.1) rfl hereS hcal next coll sat homes stack.2.1 ent
  -- the callers, the worlds and the source's frames
  obtain ⟨⟨-, npend⟩, sk, ahead, rc, nh, hd⟩ := stack
  rw [e5] at at_
  have nh1 := nh.keep pk.handlers pk.stack
  have free : σ1.frame.caught = none :=
    (pos_quiet S.shared hg F.edge.rows hd.pos run pk).none_at_row at_ (fun h => by cases h) (fun _ _ h => by cases h)
      fun _ h => by cases h
  have stackE : StackR P abiReal R row ks σ1 (R.T.st k'.1) := by
    refine ⟨⟨cb.running, S.keep _ _ _ _ sat (by rw [sem]; nofun) npend⟩, ?_, ?_, ?_, nh1,
      Held.of_none free (hd.clear.of_eq pk.stack)⟩
    · refine CalleeRun.stackK_keep sk pk.stack cb.frames fun a site ka => ?_
      have ka' := AheadStay.kept_move (q := cl.pos.val) ka
      rw [x86] at site ka' ⊢
      exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc hereS.frames hereS.probe hereE.probe
        hereS.heap.sep hereS.extra hcal next (by rw [sem]; rfl) satX site ka'
    · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
      have ah1 : Ahead P.runtime P.arch P.prog σ1 (movePc (R.T.st k.1) cl.pos.val) :=
        ahead.keep pk.world pk.mailbox pk.pid rfl rfl rfl (viewLe_refl _)
      -- the row calls no builtin
      refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h)
        ah1 sat (by rw [sem]; rfl) (fun _ => hereS.extra) npend fun w₁ hh => ?_
      rw [sem] at hh
      exact ⟨rfl, rfl, .inl ⟨hh.2.1, rfl⟩⟩
    · rw [fE, ← fk]
      exact rc
  have rf : RaisesFrom P.runtime P.code σ1 [] ⟨cls, x, .nil⟩ σ1 := raisesFrom_raise at_ read nh1.frame
  refine RtOutRun.unwStacked_here S x86 cs hereE ?_ rf rfl
    (StackRun.safeFrom_of_resVia safe (by rw [← (S.shared g hg).2.2.2.1, ← (S.shared g hg).2.2.2.2.1]; exact run)) stackE entE
    (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)
  rw [fE, pE]
  by_cases h0 : P.prog.frameSize g = 0
  · exact .inr h0
  · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
      (cs.run.callRt _ _ _ _ hopP h0))

end BeamcProofs.RouteB.Checker.RaiseHere
