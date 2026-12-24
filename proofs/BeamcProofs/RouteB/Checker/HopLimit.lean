import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.HopMachOf
import BeamcProofs.RouteB.E2.CallRun

/-!
# What a hop asks of the followed run (`HopRun`; V2, HOP-OF-MACH)

`env`: the constants are the running function's, from the boot on (`E2.envOk_run`). `lim`: LV's `FollowStub.limit_run` at every position a step of the whole program's run goes over. It asks `MemRun` of this
run and its positions only, not of every run from the boot, so the induction that proves `MemRun` may use the step. `bnd` is
`ExitFacts.bnd`, as it stands.
-/

namespace BeamcProofs.RouteB.Checker.HopLimit

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HopMachOf (HopRun)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.CertCheck.CutWalk (TailAt)
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **`HopRun.lim` on the followed run.** -/
theorem hop_limit {cert : MachRel.Cert} {σ0 : State World} (b : Boot P mabi cert s0 σ0)
    {τ : Traj (edgeW P mabi) s0} (M : ∀ n, InLen τ.len n → MemRun τ n) {k k' : Nat × Nat}
    {ev : List (semM (selfProg τ) mabi).Ev} (hop : (selfRun τ).T.hop (selfRun τ).B (selfRun τ).E k ev k') :
    ∀ m, k.1 ≤ m → m < k'.1 →
      (selfProg τ).tbl.calleeAt (selfProg τ).prog ((selfRun τ).T.st m).func ((selfRun τ).T.st m).m.pc = none →
      MachEv.ctxWord mabi ((selfRun τ).T.st (m + 1)) .heapLimit =
        MachEv.ctxWord mabi ((selfRun τ).T.st m) .heapLimit := by
  intro m _ h hc
  have hin : InLen τ.len (m + 1) := fun n e => Nat.le_trans h ((WTrace.hop_in hop).2 n e)
  exact limit_run b m hin (M _ hin) hc

/-- **The constants are the running function's** at every position of a run from the boot. -/
theorem env_run {cert : MachRel.Cert} {σ0 : State World} (b : Boot P mabi cert s0 σ0) (τ : Traj (edgeW P mabi) s0)
    {n : Nat} (hin : InLen τ.len n) : (τ.st n).m.env = P.prog.consts (τ.st n).func := by
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  refine BeamcProofs.RouteB.E2.envOk_run (fun k hk => τ.step k (hin.le hk)) ?_ n le_rfl
  show (τ.st 0).m.env = P.prog.consts (τ.st 0).func
  rw [τ.start, init.1]
  exact init.2.2.2.2.2.2.1

/-- **`HopRun` on the followed run**, at a step of function `g`: what is left is `bnd` (`ExitFacts.bnd`) and `MemRun`. -/
theorem hopRun_of {cert : MachRel.Cert} {σ0 : State World} (b : Boot P mabi cert s0 σ0)
    {τ : Traj (edgeW P mabi) s0} (M : ∀ n, InLen τ.len n → MemRun τ n) (Sh : P.Shared) {g : Nat} (hg : g < P.nfun)
    {k k' : Nat × Nat} {ev : List (semM (selfProg τ) mabi).Ev}
    (hop : (selfRun τ).T.hop (selfRun τ).B (selfRun τ).E k ev k') (hf : (τ.st k.1).func = g)
    (bnd : ∀ (cl : Call ((selfProg τ).W g).mf ((selfProg τ).W g).sigs ((selfProg τ).W g).atoms) d y,
      TailAt ((selfProg τ).W g) cl ((selfRun τ).T.st k.1) d y →
      ((selfRun τ).T.st k.1).m.pc = cl.pos.val + 3 →
        MacroBounds.B (selfProg τ) (selfRun τ).T.st (k.1 + 1)) :
    HopRun (selfRun τ) g k k' where
  env := by
    obtain ⟨-, hp, -, -, -, hfu⟩ := Sh g hg
    show (τ.st k.1).m.env = (P.X g).prog.consts (P.X g).func
    rw [hp, hfu, env_run b τ (WTrace.hop_in hop).1, hf]
  lim := hop_limit b M hop
  bnd := bnd

end BeamcProofs.RouteB.Checker.HopLimit
