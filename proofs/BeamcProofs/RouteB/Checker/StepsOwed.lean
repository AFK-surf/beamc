import BeamcProofs.RouteB.Checker.BarTgtRun
import BeamcProofs.RouteB.Checker.CallersRun
import BeamcProofs.RouteB.Checker.HopLimit
import BeamcProofs.RouteB.Checker.PidRun
import BeamcProofs.RouteB.Checker.RaisingRun
import BeamcProofs.RouteB.Checker.RtOutResolver
import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.StayRunsOf
import BeamcProofs.RouteB.Checker.StepSites
import BeamcProofs.RouteB.Checker.StepsRun
import BeamcProofs.RouteB.Checker.StubStaysRun

/-!
# `RunsOwe.steps`: what every step of a followed run owes (WHOLE-STEP; LV, x86-64)

`steps_owed` is `FollowRun.StepsOwe` of a run with its own prophecies, from what is known of the run so far (`SoFar`)
and the static facts of the program; `StubRun.runsOwe_of` takes it as `steps`. By field:

* `keep`: `StepsRun.keep_run`;
* `ExitFacts`: `runs` is `StayRunsOf.runs_of`, `stub` is `StubStaysRun.stubStays_run`, `next` is `PlainLand.next_run`;
* `StepFacts`: `regions`, `homes` are `StepsRun`'s, `site` is `StepSites.site_of_run`, `raise` is `StepsRun.raise_run`,
  `resume` is `BarTgtRun.resume_run`, `out` at a direct builtin call is `RtOutRun.out_direct`, at a
  packed resolver's `RtOutResolver.out_resolver`.

Named premises: the static facts per function (`MoveStat`, `StubStat`, `BifStat`, `SegStat`); `low` (E2-ROOM, V5);
`prop` (RAISE-PROP-CODE: `CutPropCode.raise_code`); `CallersStat`, what the frames below a raise ask of the program
(`CutCallers.callersStat_of`); `BifLink`, `BifKeys` and `Keys` (BIF-KEY); and `StepOpen`, `out` at a runtime entry's
call (MAKEFUN-CALL-RUN).
-/

namespace BeamcProofs.RouteB.Checker.StepsOwed

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.BarTgtRun (SafeCalls resume_run retsOpen_self)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (epochOpens_self)
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.HopLimit (hopRun_of)
open BeamcProofs.RouteB.Checker.HopMachOf (SegStat)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RtcallClause (RtAt RtOut)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StepsRun
open BeamcProofs.RouteB.Checker.StoreRun (RunHere StubStore hereAll)
open BeamcProofs.RouteB.Checker.StubRun (stubStore_of)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **What is still owed of a step** (named premise): `StepFacts.out` at a call of a runtime entry. -/
structure StepOpen {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (row : MachEv.AbiRow) (g c k0 : Nat)
    (π : Nat → Nat) (i : Nat) (p : CPath) (eC : Nat → BitVec 64) (pin : EntryPin) (ks : List (Kont World))
    (σs : State World) (k : Nat × Nat) (ev : Trace) (k' : Nat × Nat) : Prop where
  rt : P.kind g p i = .rtcall → ∀ ci y cl σ1 tr1, RtAt P g pin (R.T.st k.1) ci y cl → k.2 = R.E k.1 →
    (∃ pi ar0 w0 t ch, BeamcProofs.CertCheck.CutChecked.RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) →
    ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 →
    eraseInternalEvents tr1 = [] → AtBarrier (P.X g).f (P.X g).base σ1 → ProcKeep σs σ1 →
    ∀ sym n, cl.op = .CallRt sym n → sym ≠ .Yield → sym ≠ .GcAlloc →
    RtOut P mabi R (StackR P mabi R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val)

variable {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
  {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} {cert : MachRel.Cert}

/-- **`RunsOwe.steps`** at a run `τ` of which it is known what its steps did. -/
theorem steps_owed (R0 : Reads) (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row sigs)
    (b : Boot P abiReal cert s0 σ0) (G : ∀ g, g < P.nfun → MoveStat P g) (H : ∀ g, g < P.nfun → StubStat P g)
    (B : ∀ g, g < P.nfun → BifStat P g) (SS : ∀ g, g < P.nfun → SegStat P g) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (prop : ∀ g, g < P.nfun → ∀ ci m (cl : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs
        (P.W g).atoms), (P.W g).C ci m = some cl → ∀ n, cl.op = .CallRt .Raise n →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
        P.prog.funcs[g]? = some ops ∧ CutUnwind.PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (cl.pos.val + 1) ∧
        ops[cl.pos.val + 1]? = some (.Jmp l))
    {τ : Traj (edgeW P abiReal) s0} (so : SoFar σ0 τ)
    (low : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → (RunRoom.hlim (τ.st n)).toNat + 2 ^ 31 ≤ 2 ^ 64)
    (CS : CallersRun.CallersStat P) {names : List String}
    (BL : RtOutRun.BifLink P names σ0.process.pid) (BK : GuardPreRun.BifKeys P)
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : ResolverKey.Keys P unpack exportOf)
    (rest : ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → (selfRun τ).Trav g c k0 i k →
      EmptyPos (P.X g) (P.W g) (selfRun τ).Cut c π i k →
      BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin ((selfProg τ).cm g k0) ((selfProg τ).ma g k0)
        ((selfProg τ).pw g k0) (P.W g) c π i σs (τ.st k.1) →
      LeftNone (P.X g) c π i →
      Stacked (selfProg τ) abiReal (selfRun τ) (StackR (selfProg τ) abiReal (selfRun τ) row) eC ks σs k →
      (selfRun τ).T.hop (selfRun τ).B (selfRun τ).E k ev k' → ∀ p ∈ P.paths g, Extends p c π i →
      OnArm (P.X g) eC pin c π i p (τ.st k.1) → StepOpen (selfRun τ) row g c k0 π i p eC pin ks σs k ev k') :
    StepsOwe (selfRun τ) row := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  have S1 : ProgStat (selfProg τ) abiReal row sigs := S _ _ _
  have stub : StubStore P dep σ0 s0 := stubStore_of S0 x86
  have here : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → RunHere P dep (τ.st n) :=
    fun n hin run => hereAll b S0 G cs x86 frame stub so hin run
  have keep := keep_run rfl b S0 G cs x86 frame stub so
  have slots := slots_run rfl b S0 G cs x86 frame stub so
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  have init0 : MachEv.Init P.arch abiReal P.prog f0 (τ.st 0) := by
    rw [τ.start]
    exact init
  have rs : RunStat (selfRun τ) := runStat_self R0 init.2.2.1 init.2.1 (abs_run S b τ) so.stub
    (fun m hin => memHere_run b m hin (so.mem m hin)) so.xret keep slots
  -- the static facts read none of the prophecies
  have G1 : ∀ g, g < P.nfun → MoveStat (selfProg τ) g := fun g hg =>
    ⟨(G g hg).hreg, (G g hg).chk, (G g hg).logic⟩
  have H1 : ∀ g, g < P.nfun → StubStat (selfProg τ) g := fun g hg =>
    ⟨(H g hg).mf, (H g hg).fits, (H g hg).frame, (H g hg).regs, (H g hg).still, (H g hg).words, (H g hg).noLoop,
      (H g hg).roomRegs⟩
  have B1 : ∀ g, g < P.nfun → BifStat (selfProg τ) g := fun g hg =>
    ⟨(B g hg).roles, (B g hg).regs, (B g hg).writes, fun h => (B g hg).start h, (B g hg).names⟩
  have SS1 : ∀ g, g < P.nfun → SegStat (selfProg τ) g := fun g hg =>
    ⟨(SS g hg).arch, (SS g hg).real, (SS g hg).hreg, (SS g hg).chk, (SS g hg).nw, (SS g hg).free,
      (SS g hg).keep, (SS g hg).logic, (SS g hg).csrs⟩
  have BL1 : RtOutRun.BifLink (selfProg τ) names σ0.process.pid :=
    ⟨BL.atoms, BL.exports, BL.notApply, BL.fetch, BL.commute, BL.code, BL.res, BL.xret0⟩
  have pids : ∀ m, InLen τ.len m → (τ.st m).proc.pid = σ0.process.pid := fun m hin =>
    (PidRun.run_pid τ m hin).trans b.ahead.pid.symm
  have BK1 : GuardPreRun.BifKeys (selfProg τ) := ⟨BK.uniq, BK.direct, BK.native, fun g hg => BK.key g hg⟩
  have K1 : ResolverKey.Keys (selfProg τ) unpack exportOf := ⟨K.sem, K.unpack, fun g hg => K.atoms g hg, K.uniq⟩
  have callers : ∀ m pc cal, InLen τ.len m → P.tbl.calleeAt P.prog (τ.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (τ.st m).frames, ∃ L' ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L' fr ∧
        CutUnwind.RetSite P fr.func fr.retOp := fun m pc cal hin hc nq =>
    CallersRun.callers_run S0 CS init.2.2.1 init.2.1 (fun k hk => by
      obtain ⟨_, _, _, h⟩ := so.before k hk
      exact h k (Nat.le_refl k)) so.stub so.xret hin hc nq
  have here1 : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → RunHere (selfProg τ) dep (τ.st n) :=
    fun n hin run =>
      have R := here n hin run
      ⟨R.frames, R.probe, R.up, R.heap, R.off, R.bins, R.extra⟩
  have func : ∀ {g eC pin c π i σs} {k : Nat × Nat} {k0}, g < P.nfun →
      BeamcProofs.CertCheck.CutWalk.Inv ((selfProg τ).X g) eC pin ((selfProg τ).cm g k0) ((selfProg τ).ma g k0)
        ((selfProg τ).pw g k0) ((selfProg τ).W g) c π i σs (τ.st k.1) →
      (∃ p ∈ (selfProg τ).paths g, Extends p c π i) → (τ.st k.1).func = g := by
    intro g _ _ _ _ _ _ _ _ hg hI hpx
    obtain ⟨_, _, h⟩ := RaisingRun.tgtPc_here (S1.facts g hg) hI hpx
    exact h.1.trans (S1.shared g hg).2.2.2.2.2
  -- what a plain step owes, whether or not the source waits at a tail BIF
  have exits : ∀ g eC pin c π i σs k ev k' ks k0 σa, g < P.nfun → (selfRun τ).Trav g c k0 i k →
      EmptyPos ((selfProg τ).X g) ((selfProg τ).W g) (selfRun τ).Cut c π i k →
      BeamcProofs.CertCheck.CutWalk.Inv ((selfProg τ).X g) eC pin ((selfProg τ).cm g k0) ((selfProg τ).ma g k0)
        ((selfProg τ).pw g k0) ((selfProg τ).W g) c π i σs ((selfRun τ).T.st k.1) →
      StackR (selfProg τ) abiReal (selfRun τ) row ks σa ((selfRun τ).T.st k.1) →
      (selfRun τ).T.hop (selfRun τ).B (selfRun τ).E k ev k' → ∀ p ∈ (selfProg τ).paths g, Extends p c π i →
      OnArm ((selfProg τ).X g) eC pin c π i p ((selfRun τ).T.st k.1) →
        ExitFacts (selfRun τ) g c k0 π i p eC pin ks σs k k' := by
    intro g eC pin c π i σs k ev k' ks k0 σa hg trav ep hI stack hop p hp hx arm
    obtain ⟨hin, hin'⟩ := WTrace.hop_in hop
    have run : (τ.st k.1).outcome = .running := stack.1.1
    have stays := StubStaysRun.stubStays_run S x86 cs H frame so here hin run
    refine ⟨fun hk hl => ?_, fun _ _ => stays,
      fun hk hl he => PlainLand.next_run S1 rs hg trav hop ep hI hp hx hk hl he⟩
    exact StayRunsOf.runs_of S1 rs x86 hg (G1 g hg) (H1 g hg) (B1 g hg) (frame g hg) cs R0 (epochOpens_self R0 τ) init0
      hop trav ep hI hp hx hk hl arm (fun m hm r => here1 m (InLen.le hin' hm) r) stays (low k.1 hin run) stack
      (SS1 g hg) (hopRun_of b so.mem S0.shared hg hop (func hg hI ⟨p, hp, hx⟩))
  refine ⟨keep, slots, ?_, ?_⟩
  · intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI hno hs hop p hp hx arm
    obtain ⟨hin, hin'⟩ := WTrace.hop_in hop
    have stack := hs.1
    have run : (τ.st k.1).outcome = .running := stack.1.1
    have hf : (τ.st k.1).func = g := func hg hI ⟨p, hp, hx⟩
    have O := rest g eC pin c π i σs k ev k' ks k0 hg trav ep hI hno hs hop p hp hx arm
    exact
      { exits g eC pin c π i σs k ev k' ks k0 σs hg trav ep hI stack hop p hp hx arm with
        regions := fun _ f hf' fn pc r => regions_run rfl b S0 G cs x86 frame stub so hin' hf' fn pc r
        homes := fun hk => homes_run R0 S1 G1 x86 frame hg hI hp hx hk
        site := fun _ => StepSites.site_of_run (P := selfProg τ) x86 cs.run cs.step (S1.fn g hg).table hf
          (here k.1 hin run).frames
        resume := by
          have safeC : SafeCalls (selfProg τ) g := by
            intro q f n hq nt e
            rcases (cs.run.pushRoots g q (.inl ⟨f, n, hq, nt⟩)).1 with ⟨f', n', h, hn⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
            · cases Option.some.inj (h.symm.trans hq)
              exact hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
            · cases h.symm.trans hq
            · cases h.symm.trans hq
          intro _ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n here ct kr ret trav' back
            ts vs _ one repr
          exact resume_run R0 CutStepGlue.gcGrows S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg)
            safeC (epochOpens_self R0 τ) (retsOpen_self τ) here ret trav' back one repr
        raise := fun hk ci m cl hC n hopc => by
          have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Raise n) := by
            simp only [MachEv.Prog.opAt, (S0.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
            exact hopc ▸ cl.atOp
          refine raise_run rfl S1 (s := movePc (τ.st k.1) cl.pos.val) hf hopP stack.1.2 ?_
            (callers k.1 cl.pos.val (.rt .Raise) hin (by
              rw [hf]
              simp only [MachEv.AbiTable.calleeAt, hopP]) (fun h => h))
          obtain ⟨ops, pcs, l, h1, h2, h3, h4, h5⟩ := prop g hg ci m cl hC n hopc
          refine ⟨ops, pcs, l, h1, ?_, ?_, h4, h5⟩
          · show P.prog.funcs[(τ.st k.1).func]? = some ops
            rw [hf]
            exact h2
          · show CutUnwind.PropCode P.arch P.prog (τ.st k.1).func ops pcs
            rw [hf]
            exact h3
        out := fun hk ci y cl σ1 tr1 A he ra run er stop pk => by
          have hl : i + 1 < p.shape.len := by
            have h1 := hx.2.1
            by_contra h
            exact (lastNoCall_of S1.trace g p hp).2 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
          rcases A.op with ⟨f, n, e⟩ | ⟨sym, n, e, h1, h2⟩
          swap
          · exact O.rt hk ci y cl σ1 tr1 A he ra run er stop pk sym n e h1 h2
          rcases RtOutRun.thunk_of_call S1 hg (G1 g hg) A e with h | h
          · exact RtOutRun.out_direct R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids BK1 init0 here1 callers hop trav ep hI hp hx hl hk arm
              stack A he ra run stop pk e h
          · exact RtOutResolver.out_resolver R0 S1 rs x86 hg (G1 g hg) (B1 g hg) (H1 g hg).mf (frame g hg) cs
              (epochOpens_self R0 τ) (retsOpen_self τ) BL1 pids K1 init0 here1 callers hop trav ep hI hp hx hl hk arm
              stack A he ra run stop pk e h }
  · intro g eC pin c π i σs k ev k' ks k0 hg trav ep hI hleft hs hop p hp hx arm
    obtain ⟨_, stack, -⟩ := hs.1
    exact exits g eC pin c π i σs k ev k' ks k0 _ hg trav ep hI stack hop p hp hx arm

end BeamcProofs.RouteB.Checker.StepsOwed
