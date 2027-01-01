import BeamcProofs.RouteB.Checker.FollowCut
import BeamcProofs.RouteB.Checker.StubRun

/-!
# The cold stubs and followed runs of the CUT route (`Wall 1 A2`, Fable/Lead Option A)

CUT counterpart of `FollowStub`: identical except `RunsOweCut.steps` carries
`StepsOwedCut.StepsOweCut` (threading explicit `drainPrefix` and `BifSync`) instead of strict
`StepsOwe`, and `follow_of_cut` produces `FollowCut.FollowedCut` (over `CutWholeSync.wholeCheckedCut`)
instead of strict `Followed`.

Reuses `FollowStub.SoFar`, `MemRun`, `MemOwe`, `StubOps`, `upto`, `inLen_upto`, `abs_run`,
`memAll_run`, `memHere_run`, `limit_run`, `branch_out`, and `FollowRun.Boot` directly.
-/

namespace BeamcProofs.RouteB.Checker.FollowStubCut

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutWholeSync
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.RunProph
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StepsOwedCut
open BeamcProofs.RouteB.Checker.StubBounds (StubLike)
open BeamcProofs.RouteB.Checker.WalkPos (BoundaryOwes running_of_step)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen RelSeg exists_traj)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **Relational boot of a CUT run**: upgrades `CutWholeBootRun.bootRun` to `wholeCheckedCut`
given `SafeFromWCut` at the initial state `σ0`. -/
theorem bootRunCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {s0 : MachEv.State World} (hR : StartsAt R s0) {f : Nat} {fc : MachRel.FuncCert}
    {process : Process World} {args : List FullVal}
    (init : MachEv.Init P.arch mabi P.prog f s0) (hfc : cert.funcs s0.func = some fc)
    (boot : Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args)
    (safeCut : SafeFromWCut P mabi R drainPrefix (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    (hst : MachEv.Init P.arch mabi P.prog f s0 →
      Sim.F0.BootOk P.arch mabi P.prog P.runtime s0 fc process args →
      Stack [] (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0) :
    ∃ x, RelI (wholeCheckedCut P mabi R drainPrefix Stack) x
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) ∧
      oweW P (CutDepth.cutOf x) (State.initial ⟨fc.modAtom, fc.base⟩ process args) (0, 0) = [] := by
  have hfun : s0.func = f := init.1
  have hf : f < P.nfun := hcert f fc (hfun ▸ hfc)
  have hfun : s0.func = f := init.1
  have hf : f < P.nfun := hcert f fc (hfun ▸ hfc)
  obtain ⟨e, eC, pin, hc⟩ := hX f s0 fc process args hf init (hfun ▸ hfc) boot safeCut.toSafeFrom
  refine ⟨.atCut (wc (.cut f e)), ?_, oweW_cut P f e _ _⟩
  show WContractCut P R drainPrefix Stack (wc (.cut f e)) _ (0, 0)
  unfold WContractCut
  rw [dec_wc]
  refine ⟨hf, ⟨hR.cut, hR.prop⟩, eC, pin, [], ?_, ⟨?_, trivial, trivial⟩, safeCut⟩
  · rw [hR.st]; exact hc
  · show Stack [] _ (R.T.st 0); rw [hR.st]; exact hst init boot

/-- **The whole-program CUT obligations of a run with its own prophecies.** -/
theorem obl_self_cut (R0 : Reads)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) (h : RunOwesCut drainPrefix row τ)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) :
    WholeObligationsCut (selfProg τ) mabi (selfRun τ) drainPrefix
      (wholeCheckedCut (selfProg τ) mabi (selfRun τ) drainPrefix (StackR (selfProg τ) mabi (selfRun τ) row)) := by
  have r := runStat_self R0 h0 hz h.abs h.stub h.mem h.xret
    (fun m l q => ⟨(h.steps.keep m l q).own, (h.steps.keep m l q).exc⟩) h.steps.slots
  refine whole_of_cut R0 (S _ _ _) r (fun x hx => EmptySteps.cutB (P := P) (len := τ.len) x hx) ?_
    (stepW_of_cut R0 (S _ _ _) r h.steps.step) (stepL_of R0 (S _ _ _) r h.steps.left) ulens hne
  intro g eC pin c σs k hg hk hs
  exact startFacts_run (baseRun τ) hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 (((S P.cm P.ma P.pw).fn g hg).sorted c) (h.start g hg c)
    (h.smSound g hg c)

/-- **A CUT run from a boot state is followed** by `wholeCheckedCut` on it. -/
noncomputable def follow_of_cut (R0 : Reads)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
    (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) {σ0 : State World} (b : Boot P mabi cert s0 σ0)
    (τ : Traj (edgeW P mabi) s0)
    (safeCut : SafeFromWCut (selfProg τ) mabi (selfRun τ) drainPrefix σ0)
    (h : RunOwesCut drainPrefix row τ) : FollowedCut P mabi drainPrefix σ0 τ where
  cm := cmRun (baseRun τ)
  ma := maRun (baseRun τ)
  pw := pwRun (baseRun τ)
  B := B P τ.st
  Cut := CutAt P τ.st
  E := E P τ.st τ.len
  U := Raising P τ.st
  Stack := StackR (selfProg τ) mabi (selfRun τ) row
  cutB := fun x hx => EmptySteps.cutB x hx
  cut0 := EmptySteps.cut0 (b.cut hX hcert (fun g hg => ((S P.cm P.ma P.pw).shared g hg).2.2.2.2.2) τ)
  start := by
    have hc := b.cut hX hcert (fun g hg => ((S P.cm P.ma P.pw).shared g hg).2.2.2.2.2) τ
    have b' : Boot (selfProg τ) mabi cert s0 σ0 := ⟨b.boot, b.ahead, b.al8⟩
    obtain ⟨f, fc, process, args, init, hfc, boot, e, -⟩ := b.boot
    have ret := (S P.cm P.ma P.pw).rets s0.func (hcert _ _ hfc)
    subst e
    exact bootRunCut (selfProg τ) mabi (selfRun τ) drainPrefix _ (bootX_withProph _ _ _ hX) hcert
      (s0 := s0) ⟨τ.start, EmptySteps.cut0 hc, not_raising_zero (by rw [τ.start]; exact init.2.1)⟩ init hfc
      boot safeCut fun _ _ => b'.stack ret
  obl := by
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    exact obl_self_cut R0 S init.2.2.1 init.2.1 h ulens hne

/-- **What every CUT run from the boot state owes**, with explicit `drainPrefix`. -/
structure RunsOweCut (P : WProg World) (mabi : MachEv.Abi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (row : MachEv.AbiRow) (σ0 : State World) (s0 : MachEv.State World) : Prop where
  start : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c
  smSound : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.CutWalk.SmSound (P.X g) c
  steps : ∀ τ : Traj (edgeW P mabi) s0, SoFar σ0 τ → StepsOweCut (selfRun τ) drainPrefix row
  writes : ∀ (τ : Traj (edgeW P mabi) s0) n (hn : InLen τ.len n), (τ.st n).outcome = .running →
    SoFar σ0 (upto τ n hn) → FollowedTo σ0 (upto τ n hn) n → MachEv.OffSeparated mabi P.prog (τ.st n) →
    MachEv.BinsSeparated mabi (τ.st n) → MachEv.XExtraSep mabi P.prog (τ.st n) →
    MachEv.StepWritesKeep P.arch mabi P.prog (τ.st n)
  moves : ∀ (τ : Traj (edgeW P mabi) s0) n (hn : InLen τ.len (n + 1)), SoFar σ0 (upto τ n (hn.le (Nat.le_succ n))) →
    FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n →
    (∀ k, k ≤ n → HeapRun.HeapHere P.arch mabi (τ.st k)) →
    (¬ ∃ c, MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row c) (τ.st n) (τ.ev n) (τ.st (n + 1))) →
    HeapRun.HeapMoves P.arch mabi (τ.st n) (τ.st (n + 1))
  xret : ∀ (τ : Traj (edgeW P mabi) s0) n (hn : InLen τ.len (n + 1)), SoFar σ0 (upto τ n (hn.le (Nat.le_succ n))) →
    FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n → Resolved P τ.st n → AtPacked P (τ.st n) →
    (τ.st (n + 1)).m.regs P.arch.retReg = P.prog.xret
  inside : ∀ (τ : Traj (edgeW P mabi) s0) i j sb, InLen τ.len j → InStubAt P τ.st i j sb → ¬ InStub P τ.st i →
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back →
    ∃ op, opOf P (τ.st j) = some op ∧ StubLike op

/-- **`RunsOweCut` from `StubRun.runsOwe_of`'s exact non-step premises + `steps` returning `StepsOweCut`.** -/
theorem runsOweCut_of {row : MachEv.AbiRow} {sigs : Sigs} {cert : MachRel.Cert} {σ0 : State World}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (real : mabi = Sim.F0.AbiWitness.abiReal) (b : Boot P mabi cert s0 σ0) (S : ProgStat P mabi row sigs)
    (G : ∀ g, g < P.nfun → BeamcProofs.RouteB.Checker.HeapMovesRun.MoveStat P g)
    (cs : BeamcProofs.RouteB.Checker.RunGuard.CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (regs : ∀ g, g < P.nfun → BeamcProofs.RouteB.Checker.StubStays.RegsAre P.arch (P.W g).p0)
    (named : ∀ g, g < P.nfun → ∀ c (hc : c < (P.X g).cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named ((P.X g).cert.contracts.val[c]).mach_locs.val v →
        v ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE.val)
    (steps : ∀ τ : Traj (edgeW P mabi) s0, SoFar σ0 τ → StepsOweCut (selfRun τ) drainPrefix row)
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : BeamcProofs.RouteB.Checker.ResolverKey.Keys P unpack exportOf)
    (rf : ∀ g, g < P.nfun → BeamcProofs.SsaSym.Ext.RawFlow (P.X g).f) :
    RunsOweCut P mabi drainPrefix row σ0 s0 where
  start := StubRun.startReads_prog S named
  smSound := fun g hg c =>
    have E := (S.fn g hg).edge
    BeamcProofs.CertCheck.CutWalk.smSound_of_rows E.rows (rf g hg) E.mean E.facts E.typed (named g hg)
  steps := steps
  writes := fun τ n hn run so H os bs xs =>
    BeamcProofs.RouteB.Checker.StoreRun.writes_owed real b S G cs x86 frame
      (by subst real; exact StubRun.stubStore_of S x86) K τ n hn run so H os bs xs
  moves := fun τ n hn so H here nr =>
    BeamcProofs.RouteB.Checker.HeapMovesRun.moves_owed b S G x86 real cs.run
      (StubRun.stubMoves_of S regs) τ n hn so H here nr
  xret := by
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    exact BeamcProofs.RouteB.Checker.ResolverKey.xret_owed K S.prod init
      (fun g hg => (S.fn g hg).table) fun g hg => (S.fn g hg).args
  inside := StubInside.inside_owed S

/-! ## Step-by-step induction for CUT runs -/

section Runs
variable {σ0 : State World} (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
  (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
  (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (b : Boot P mabi cert s0 σ0)
  (O : RunsOweCut P mabi drainPrefix row σ0 s0)
  (safeCut : ∀ τ : Traj (edgeW P mabi) s0,
    SafeFromWCut (selfProg τ) mabi (selfRun τ) drainPrefix σ0)

include S b O in
theorem runOwesCut_of_soFar (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) :
    RunOwesCut drainPrefix row τ where
  start := O.start
  smSound := O.smSound
  steps := O.steps τ H
  abs := abs_run S b τ
  stub := H.stub
  mem := fun m hin => memHere_run b m hin (H.mem m hin)
  xret := H.xret

noncomputable def followSo_cut (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) :
    FollowedCut P mabi drainPrefix σ0 τ :=
  follow_of_cut R0 S ulens hne hX hcert b τ (safeCut τ) (runOwesCut_of_soFar S b O τ H)

theorem followedAt_of_cut (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) :
    FollowedAtCut (followSo_cut R0 S ulens hne hX hcert b O safeCut τ H) :=
  ⟨rfl, ⟨arr P τ.st, rfl⟩, rfl, fun _ _ _ h => h.2.2.2.2.2⟩

theorem owesSo_cut (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n) :
    BoundaryOwesCut (followSo_cut R0 S ulens hne hX hcert b O safeCut τ H) n := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  let F := followSo_cut R0 S ulens hne hX hcert b O safeCut τ H
  have hB : F.B = B P τ.st := rfl
  have hC : F.Cut = CutAt P τ.st := rfl
  have hE : F.E = E P τ.st τ.len := rfl
  have hU : F.U = Raising P τ.st := rfl
  have np : ∀ {k g pin ci y},
      BeamcProofs.RouteB.Checker.WalkPos.OnWalk
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
      ¬ InProp P τ.st k := by
    rintro k g pin ci y ⟨-, _, _, _, _, _, _, _, _, _, _, trav, -⟩ h
    have h' : ¬ F.U k := trav.2.2
    rw [hU] at h'
    exact h' (.inl h)
  have R : AbsorbedOf.ResolverOk P τ.st n :=
    ⟨S0.thunk, S0.xret, fun i hi hr hk => H.xret i (hin.le hi) hr hk⟩
  have abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) →
      ¬ B P τ.st (i + 1) → AbsorbedAt P τ.st g i := fun g hg i hi nb =>
    AbsorbedOf.absorbed_inside S0.prod init.2.2.1 init.2.1 R (S0.fn g hg).table hi nb
  have stubB : ∀ k, k ≤ n → B P τ.st k → ¬ InProp P τ.st k → AtCut P (τ.st k) → ¬ InStub P τ.st k :=
    fun k hk hb np' _ => StubBounds.noStub_boundary S0.prod (hin.le hk) (fun m hm hs => H.stub m (hin.le (hm.trans hk)) hs) hb np'
  have fn' : ∀ g, g < P.nfun → BeamcProofs.RouteB.Checker.WalkPos.FnFacts (withProph P F.cm F.ma F.pw) g :=
    fun g hg => (S0.facts g hg).withProph _ _ _
  refine ⟨fun g hg i hi nb => abs g hg i (hin.le hi) nb,
    fun k hk hb g pin ci y h c hc hp =>
      EmptyMoved.moved_of (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
        fn' hB hC hE abs (stubB k hk hb (np h)) h hc hp,
    fun k hk hb g pin ci y h c d hc =>
      EmptyMoved.notEdge_of (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
        fn' hB hC hE abs (stubB k hk hb (np h)) h hc,
    fun k hk hb g pin ci y h c d hc ht hkn => by
      obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, -, -, -, -, -, -, -, hbk⟩ := h
      have hpcT : BeamcProofs.CertCheck.CutWalk.TgtPc (P.X g) (P.W g) pin ci (τ.st k) y := by
        obtain ⟨_, _, _, -, -, -, -, -, -, h'⟩ := hbk
        exact h'
      obtain ⟨hf, _, _, _, -, I, -⟩ := hpcT
      exact AbsorbedOf.tail_of S0.prod init.2.2.1 init.2.1 (hin.le hkn) R.thunk (S0.fn g hg).table.code
        (hf.trans (S0.facts g hg).func) (I.ok _ _ hc) ht⟩

include R0 S ulens hne hX hcert b O safeCut in
theorem posSo_cut (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) : ∀ j, j ≤ n → RunPos.Pos P τ.st j := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  exact pos_followed_cut (followSo_cut R0 S ulens hne hX hcert b O safeCut τ H)
    (followedAt_of_cut R0 S ulens hne hX hcert b O safeCut τ H) S0.facts (len_of S0.trace)
    (lastNoCall_of S0.trace) (fun _ _ _ _ h => by rw [S0.unw] at h; exact h) hin run
    (owesSo_cut R0 S ulens hne hX hcert b O safeCut τ H hin)

include R0 S ulens hne hX hcert b O safeCut in
theorem fallsSo_cut (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {i : Nat} (hin : InLen τ.len i)
    (run : (τ.st i).outcome = .running) {sb : mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) :
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  exact StubBounds.falls_of_pos S0.prod (fun g hg => (S0.fn g hg).table) (fun g ops h => S0.lp g (S0.all g ops h))
    (fun g ops h => S0.below g (S0.all g ops h)) hin
    (posSo_cut R0 S ulens hne hX hcert b O safeCut τ H hin run i (Nat.le_refl i)) (branch_out hin H.stub hat) hat

include R0 S ulens hne hX hcert b O safeCut in
theorem followedTo_of_cut (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) : FollowedTo σ0 τ n := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  let F := followSo_cut R0 S ulens hne hX hcert b O safeCut τ H
  have hF : FollowedAtCut F := followedAt_of_cut R0 S ulens hne hX hcert b O safeCut τ H
  have owes : BoundaryOwesCut F n := owesSo_cut R0 S ulens hne hX hcert b O safeCut τ H hin
  have pos := posSo_cut R0 S ulens hne hX hcert b O safeCut τ H hin run
  refine ⟨b_zero_cut hF, pos, fun k hkn hk runk hb => ?_⟩
  obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ :=
    F.boundaries.settled k (show F.B k by rw [hF.bounds]; exact hb) hk
  obtain ⟨x', σ', hx'⟩ :=
    rel_full_cut F.obl.obl runk hk (F.E k) 0 (Nat.zero_add _) hx
  have hbase : RelI (wholeChecked (withProph P F.cm F.ma F.pw) mabi
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack) x' σ' (k, F.E k) :=
    relI_cut_to_base hx'
  have key : ∀ {c : Nat} {π : Nat → Nat} {i : Nat},
      (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).Inv c π i σ' (k, F.E k) →
      (∃ p ∈ (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).paths, Extends p c π i) →
      (∃ (cm : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
         (ma : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
         (pw : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets)
         (BF : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (U : Nat → Prop)
         (σs : State World) (g : Nat) (pin : BeamcProofs.CertCheck.CutWalk.EntryPin)
         (ci : Aeneas.Std.Usize) (y : BeamcProofs.RouteB.Checker.Walk.WState),
        (∀ j, ¬ U j → ¬ InProp P τ.st j) ∧
        BeamcProofs.RouteB.Checker.WalkPos.OnWalkAt (runOn P mabi τ cm ma pw BF Cut E U)
          g pin ci y (k, E k) σs ∧
        BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs (τ.st k) ∧
        (∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l) ∧
        (∀ c d, (P.W g).C ci y.2.2.1.step.val = some c →
          ¬ BeamcProofs.CertCheck.CutWalk.EdgeAt (P.W g) c (τ.st k) d y)) ∨
      (RunPos.OnProp P (τ.st k) ∧ (InLen τ.len (k + 1) → B P τ.st (k + 1))) := by
    intro c π i hI hex
    rcases BeamcProofs.RouteB.Checker.WalkPos.onWalk_or_prop_stack
        (P := withProph P F.cm F.ma F.pw)
        (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (Stack := F.Stack)
        (fun g hg => (S0.facts g hg).withProph _ _ _) (len_of S0.trace) (lastNoCall_of S0.trace) hI hex with
      ⟨⟨g, pin, ci, y, hw⟩, ks, st | ⟨pr, st, -⟩⟩ | ⟨L, j, σ1, hj, hu, hp⟩
    · exact .inl ⟨F.cm, F.ma, F.pw, F.B, F.Cut, F.E, F.U, σ', g, pin, ci, y,
        fun j hu => not_inProp_of (by rwa [hF.prop] at hu), hw, hF.held ks σ' _ st,
        owes.moved k hkn hb g pin ci y hw.on, owes.notEdge k hkn hb g pin ci y hw.on⟩
    · have hd := hF.held ks _ _ st
      exact .inl ⟨F.cm, F.ma, F.pw, F.B, F.Cut, F.E, F.U, σ', g, pin, ci, y,
        fun j hu => not_inProp_of (by rwa [hF.prop] at hu), hw, ⟨⟨hd.link.1, hd.link.2⟩, hd.pos⟩,
        owes.moved k hkn hb g pin ci y hw.on, owes.notEdge k hkn hb g pin ci y hw.on⟩
    · refine .inr ⟨?_, fun hlt => by
        have h1 : F.B (k + 1) := (hp.2 0 (by omega) fun m e => hlt m e).1
        rw [hF.bounds] at h1
        exact h1⟩
      have hu' : CutUnwind.unwW P mabi L j σ1 (τ.st k) := by
        change P.unw L j σ1 (τ.st k) at hu; rw [S0.unw] at hu; exact hu
      obtain ⟨_, ops, pcs, hj, -, -, hf, hcode, hp, -⟩ := hu'
      exact ⟨ops, pcs, _, hj, hf, hcode, hp⟩
  cases x' with
  | exit =>
    have h : WExit (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) σ' (k, F.E k) := hbase
    exact absurd runk h.1
  | atCut c =>
    obtain ⟨hI, hex⟩ := F.obl.obl.start c σ' _ hx'
    have hrelI : RelI (wholeCheckedCut (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) drainPrefix F.Stack) (.inPath c _ 0) σ' (k, F.E k) :=
      ⟨hI _, hex⟩
    exact key (relI_cut_to_base hrelI).1 hex
  | inPath c π i => exact key hbase.1 hbase.2

include R0 S ulens hne hX hcert b O safeCut in
theorem soFar_run_cut (τ : Traj (edgeW P mabi) s0) :
    ∀ n (hin : InLen τ.len n), SoFar σ0 (upto τ n hin) := by
  intro n
  induction n with
  | zero =>
    intro hin
    refine ⟨fun m hm => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun i hi => ?_, fun m hm hs => ?_,
      fun k hk => absurd (hk 0 rfl) (Nat.not_succ_le_zero k)⟩
    · exact absurd (Nat.lt_of_lt_of_le hj (hm 0 rfl)) (Nat.not_lt_zero j)
    · exact absurd (Nat.lt_of_lt_of_le hj (hm 0 rfl)) (Nat.not_lt_zero j)
    · exact absurd (hi 0 rfl) (Nat.not_succ_le_zero i)
    · obtain ⟨i, sb, h⟩ := hs
      exact absurd (Nat.lt_of_lt_of_le h.1 (hm 0 rfl)) (Nat.not_lt_zero i)
  | succ n ih =>
    intro hin
    have hn : InLen τ.len n := hin.le (Nat.le_succ n)
    have H : SoFar σ0 (upto τ n hn) := ih hn
    have run : (τ.st n).outcome = .running := running_of_step (τ := τ) hin
    have F : FollowedTo σ0 (upto τ n hn) n :=
      followedTo_of_cut R0 S ulens hne hX hcert b O safeCut (upto τ n hn) H (inLen_upto n) run
    have M := H.mem n (inLen_upto n)
    refine ⟨fun m hm => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun i hi hr hpk => ?_, fun m hm hs => ?_,
      fun k hk => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_le hj (hm (n + 1) rfl)) with h | h
      · exact M.writes j h
      · subst h; exact O.writes τ j hn run H F
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_le hj (hm (n + 1) rfl)) with h | h
      · exact M.moves j h
      · subst h; exact O.moves τ j hin H F
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (hi (n + 1) rfl) with h | h
      · exact H.xret i ((inLen_upto n).le h) hr hpk
      · subst h; exact O.xret τ i hin H F hr hpk
    · rcases Nat.le_or_eq_of_le_succ (hm (n + 1) rfl) with h | h
      · exact H.stub m ((inLen_upto n).le h) hs
      · subst h
        obtain ⟨i, sb, h⟩ := hs
        have hle : i ≤ n := Nat.le_of_lt_succ h.1
        have Hi : SoFar σ0 (upto τ i (hn.le hle)) := H.le hle
        have runi : (τ.st i).outcome = .running := running_of_step (τ := τ) (hin.le h.1)
        have falls := fallsSo_cut R0 S ulens hne hX hcert b O safeCut
          (upto τ i (hn.le hle)) Hi (inLen_upto i) runi (sb := sb) h.2.1
        exact O.inside τ i (n + 1) sb hin h
          (branch_out (τ := upto τ i (hn.le hle)) (inLen_upto i) Hi.stub h.2.1) falls
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (hk (n + 1) rfl) with h | h
      · exact H.before k ((inLen_upto n).le h)
      · subst h; exact F

include R0 S ulens hne hX hcert b O safeCut in
theorem soFar_all_cut (τ : Traj (edgeW P mabi) s0) : SoFar σ0 τ where
  mem := fun n hin =>
    have M := (soFar_run_cut R0 S ulens hne hX hcert b O safeCut τ n hin).mem n (inLen_upto n)
    ⟨M.writes, M.moves⟩
  xret := fun i hi => (soFar_run_cut R0 S ulens hne hX hcert b O safeCut τ (i + 1) hi).xret i (inLen_upto (i + 1))
  stub := fun m hm => (soFar_run_cut R0 S ulens hne hX hcert b O safeCut τ m hm).stub m (inLen_upto m)
  before := fun n hn => (soFar_run_cut R0 S ulens hne hX hcert b O safeCut τ (n + 1) hn).before n (inLen_upto (n + 1))

include R0 S ulens hne hX hcert b O safeCut in
theorem memOwe_all_cut : MemOwe P mabi s0 where
  writes := fun u k tr seg run os bs xs => by
    obtain ⟨τ, hl, rfl, -⟩ := exists_traj seg
    have hin : InLen τ.len k := fun m e => by rw [hl] at e; cases e; exact Nat.le_refl _
    have H := soFar_run_cut R0 S ulens hne hX hcert b O safeCut τ k hin
    exact O.writes τ k hin run H
      (followedTo_of_cut R0 S ulens hne hX hcert b O safeCut (upto τ k hin) H (inLen_upto k) run) os bs xs
  moves := fun τ n hl => by
    have hin : InLen τ.len (n + 1) := fun m e => by rw [hl] at e; cases e; exact Nat.le_refl _
    exact ((soFar_all_cut R0 S ulens hne hX hcert b O safeCut τ).mem (n + 1) hin).moves n (Nat.lt_succ_self n)

noncomputable def follow_all_cut (τ : Traj (edgeW P mabi) s0) :
    FollowedCut P mabi drainPrefix σ0 τ :=
  followSo_cut R0 S ulens hne hX hcert b O safeCut τ (soFar_all_cut R0 S ulens hne hX hcert b O safeCut τ)

theorem followedAt_all_cut (τ : Traj (edgeW P mabi) s0) :
    FollowedAtCut (follow_all_cut R0 S ulens hne hX hcert b O safeCut τ) :=
  followedAt_of_cut R0 S ulens hne hX hcert b O safeCut τ (soFar_all_cut R0 S ulens hne hX hcert b O safeCut τ)

theorem owes_all_cut (τ : Traj (edgeW P mabi) s0) {n : Nat} (hin : InLen τ.len n) :
    BoundaryOwesCut (follow_all_cut R0 S ulens hne hX hcert b O safeCut τ) n :=
  owesSo_cut R0 S ulens hne hX hcert b O safeCut τ (soFar_all_cut R0 S ulens hne hX hcert b O safeCut τ) hin

include R0 S ulens hne hX hcert b O safeCut in
theorem falls_all_cut (τ : Traj (edgeW P mabi) s0) {i : Nat} (hin : InLen τ.len (i + 1))
    {sb : mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) :
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back :=
  fallsSo_cut R0 S ulens hne hX hcert b O safeCut τ (soFar_all_cut R0 S ulens hne hX hcert b O safeCut τ)
    (hin.le (Nat.le_succ i)) (running_of_step hin) hat

include R0 S ulens hne hX hcert b O safeCut in
theorem followedTo_of_cut_all (τ : Traj (edgeW P mabi) s0) {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) : FollowedTo σ0 τ n :=
  followedTo_of_cut R0 S ulens hne hX hcert b O safeCut τ
    (soFar_all_cut R0 S ulens hne hX hcert b O safeCut τ) hin run

end Runs

end BeamcProofs.RouteB.Checker.FollowStubCut
