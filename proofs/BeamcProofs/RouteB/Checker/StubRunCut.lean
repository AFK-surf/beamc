import BeamcProofs.RouteB.Checker.FollowStubCut
import BeamcProofs.RouteB.Checker.MacroRunCut
import BeamcProofs.RouteB.Checker.StubInside

/-!
# `MacroFactsCut` of every CUT run from the boot state (`Wall 1 A2`)

Exact relational mirror of `StubRun.macroFacts_run`: combines `FollowStubCut` (`follow_all_cut`,
`followedAt_all_cut`, `owes_all_cut`, `falls_all_cut`), `MacroRunCut.macroFactsCut_followed`, and
G7's `StubInside.{quiet_run, back_run}`.
-/

namespace BeamcProofs.RouteB.Checker.StubRunCut

open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeSync (SafeFromWCut)
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.RouteB.Checker.FollowStubCut
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFactsCut
open BeamcProofs.RouteB.Checker.MacroRunCut
open BeamcProofs.RouteB.Checker.StubInside (quiet_run back_run)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}

/-- **MACRO-FACTS of every CUT run from the boot state**, its cold stubs included. -/
set_option maxHeartbeats 800000 in
theorem macroFactsCut_run (R0 : Reads)
    (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    (b : Boot P mabi cert s0 σ0)
    (O : RunsOweCut P mabi drainPrefix row σ0 s0)
    (safeCut : ∀ τ : Traj (edgeW P mabi) s0,
      SafeFromWCut (selfProg τ) mabi (selfRun τ) drainPrefix σ0)
    (τ : Traj (edgeW P mabi) s0) :
    MacroFactsCut (follow_all_cut R0 S ulens hne hX hcert b O safeCut τ) := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  have falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back :=
    fun _ _ hin hat => falls_all_cut R0 S ulens hne hX hcert b O safeCut τ hin hat
  exact macroFactsCut_followed htbl S0.prod
    (followedAt_all_cut R0 S ulens hne hX hcert b O safeCut τ) S0.facts
    (len_of S0.trace) (lastNoCall_of S0.trace)
    (fun _ _ _ _ h => by rw [S0.unw] at h; exact h)
    (fun n hin _ => owes_all_cut R0 S ulens hne hX hcert b O safeCut τ hin)
    (quiet_run S0 τ falls) (back_run S0 τ falls)

end BeamcProofs.RouteB.Checker.StubRunCut
