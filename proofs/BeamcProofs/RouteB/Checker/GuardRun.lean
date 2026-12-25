import BeamcProofs.RouteB.Checker.GuardLanding
import BeamcProofs.RouteB.Checker.ResolverKey
import BeamcProofs.RouteB.Checker.StackRun
import BeamcProofs.RouteB.Checker.StoreRun

/-!
# The guard along every run from a boot state (CUT-P-GUARD: GUARD-WALK, GUARD-LANDING; LV)

`RunGuard.guardRuns_of_walk` (K2) asks the walk's facts at every reachable running state (`WalkFacts`) and `LandingVal`
at every reachable state. Every run from the boot state is followed (`FollowStub.follow_all`), so each is read where the
run is:

* `store`: `StoreRun.store_run`, with what holds along the run (`StoreRun.runHere`);
* `builtin`: `ResolverKey.key_followed`;
* `landing`: `GuardLanding.landing_reach`, over the same followed runs; it uses neither the guard nor `not_dead`.

Left: `pre` (`GuardPre`, GUARD-PRE), the called row's domain, asked of followed runs only; `RunsOwe`; and what `RunsOwe`
asks of the program.
-/

namespace BeamcProofs.RouteB.Checker.GuardRun

open Aeneas Aeneas.Std Result
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys key_followed)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic WalkFacts)
open BeamcProofs.RouteB.Checker.StoreRun
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen RelSeg exists_traj)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {s0 : MachEv.State World} {σ0 : State World}

/-- **GUARD-PRE** (named premise): at a runtime call of a followed run the called row's domain holds. -/
def GuardPre (P : WProg World) (σ0 : State World) (s0 : MachEv.State World) : Prop :=
  ∀ (τ : Traj (edgeW P abiReal) s0) n, InLen τ.len n → (τ.st n).outcome = .running → SoFar σ0 τ → FollowedTo σ0 τ n →
    ∀ c, P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some c →
      (P.tbl.row c).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n)

section Runs
variable (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
  (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
  (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P abiReal cert)
  (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (b : Boot P abiReal cert s0 σ0)
  (O : RunsOwe P abiReal row σ0 s0) {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
  (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
  (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) (stub : StubStore P dep σ0 s0)
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
  (K : Keys P unpack exportOf) (pre : GuardPre P σ0 s0)

include R0 S ulens hne hX hcert b O G cs x86 frame stub K pre in
/-- **GUARD-WALK at every running state of a run from the boot.** -/
theorem walkFacts_run {k : Nat} {tr : Trace} {t : MachEv.State World} (path : RelSeg (edgeW P abiReal) s0 k tr t)
    (run : t.outcome = .running) : WalkFacts P.prog P.tbl dep unpack t := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  obtain ⟨τ, hl, rfl, -⟩ := exists_traj path
  have hin : InLen τ.len k := fun n e => by rw [hl] at e; cases e; exact Nat.le_refl _
  have so : SoFar σ0 τ := soFar_all R0 S ulens hne hX hcert b O τ
  have H : FollowedTo σ0 τ k := followedTo_of R0 S ulens hne hX hcert b O τ so hin run
  have runs : ∀ j, j ≤ k → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j k with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = k := by omega
      exact run
  have R : RunHere P dep (τ.st k) := runHere b S0 G cs x86 frame stub hin runs so H k (Nat.le_refl k)
  refine ⟨fun _ _ => store_run b S0 G cs x86 frame stub hin (Nat.le_refl k) runs so H R, ?_, ?_⟩
  · intro f n hop ht
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    have hc : P.tbl.calleeAt P.prog (τ.st k).func (τ.st k).m.pc = some (.thunk .applyMfaPacked) := by
      unfold MachEv.AbiTable.calleeAt
      rw [hop]
      simp only [ht, Option.map_some]
    have key := key_followed K S0.prod init (fun g hg => (S0.fn g hg).table) (fun g hg => (S0.fn g hg).args) hin run
      so H hc
    rw [x86] at key
    exact key
  · exact pre τ k hin run so H

include R0 S ulens hne hX hcert b O in
/-- **GUARD-LANDING at every state of a run from the boot.** -/
theorem landing_run {k : Nat} {tr : Trace} {t : MachEv.State World} (path : RelSeg (edgeW P abiReal) s0 k tr t) :
    MachEv.LandingVal P.arch abiReal P.prog t := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  exact GuardLanding.landing_reach (follow_all R0 S ulens hne hX hcert b O)
    (followedAt_all R0 S ulens hne hX hcert b O)
    (fun τ ks σs σt h => (show StackRun.StackR (selfProg τ) abiReal (selfRun τ) row ks σs σt from h).1)
    (fun _ _ _ _ h => by rw [S0.unw] at h; exact StackRun.unwW_running h) k tr t path

include R0 S ulens hne hX hcert b O G cs x86 frame stub K pre in
/-- **The guard along every run from the boot** (`CutGuard.GuardRuns`, CUT-P-GUARD), over the named premises. -/
theorem guardRuns_run {rows : Nat → Option (Nat × List MachEv.FLoc)} (ro : FrameChain.RowsOf P.prog rows) :
    CutGuard.GuardRuns MachEv.Arch.x86 abiReal P.prog P.tbl rows P.runtime s0 := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  obtain ⟨f, fc, _, _, init, hfc, -⟩ := id b.boot
  have hf : f < P.nfun := hcert f fc (init.1 ▸ hfc)
  have entry : f < P.prog.funcs.length := (List.getElem?_eq_some_iff.mp (S0.facts f hf).code).1
  have tf : RunFrames.TblFacts P.tbl := by
    obtain ⟨_, _, _, e⟩ := S0.tbl
    rw [e]
    exact RunGuard.tblFacts_abiTable
  have lf : RunProbe.LimFacts P.tbl := by
    obtain ⟨_, _, _, e⟩ := S0.tbl
    rw [e]
    exact RunProbe.limFacts_abiTable
  rw [x86] at init
  refine RunGuard.guardRuns_of_walk ro cs tf lf ⟨K.sem, S0.prod.next⟩ entry init ?_ ?_
  · rintro t ⟨k, tr, path⟩ run
    rw [← x86] at path
    exact walkFacts_run R0 S ulens hne hX hcert b O G cs x86 frame stub K pre path run
  · rintro t ⟨k, tr, path⟩
    rw [← x86] at path ⊢
    exact landing_run R0 S ulens hne hX hcert b O path

end Runs

end BeamcProofs.RouteB.Checker.GuardRun
