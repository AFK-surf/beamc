import BeamcProofs.RouteB.Checker.MacroWindowCut
import BeamcProofs.RouteB.Checker.MacroEnds
import BeamcProofs.RouteB.Checker.WalkPos

/-!
# `MacroFactsCut` of a followed CUT run, from its walk positions (`Wall 1 A2`)

Exact relational mirror of `RouteB/Checker/MacroRun.lean` for `FollowedCut` (`FollowCut.lean`),
reusing `MacroWindow.{emit_of, windowEnds_of, later_all}`, `MacroEnds.endsIn_of`,
`RunPos.{called_of_pos, later_of_atWalk}`, and `FollowCut.{b_zero_cut, pos_followed_cut,
atB_followed_cut}`.
-/

namespace BeamcProofs.RouteB.Checker.MacroRunCut

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFactsCut
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top (Traj InLen)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {σ0 : State World}

/-- From `∀ k, ∃ k', k < k' ∧ B k'`, `Nat.find` yields the least boundary strictly after `k`. -/
private theorem first_after {B : Nat → Prop} (h : ∀ k, ∃ k', k < k' ∧ B k') (k : Nat) :
    ∃ k', k < k' ∧ B k' ∧ ∀ j, k < j → j < k' → ¬ B j := by
  classical
  have spec := Nat.find_spec (h k)
  refine ⟨Nat.find (h k), spec.1, spec.2, fun j hj1 hj2 hBj => ?_⟩
  exact Nat.find_min (h k) hj2 ⟨hj1, hBj⟩

/-- **`MacroFactsCut` of a followed CUT run.** -/
theorem macroFactsCut_followed {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : MacroWindow.ProducerOf P)
    {τ : Traj (edgeW P mabi) s0} {F : FollowedCut P mabi drainPrefix σ0 τ} (hF : FollowedAtCut F)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    (owes : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → BoundaryOwesCut F n)
    (stubQuiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (back : τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb) :
    MacroFactsCut F where
  followed := hF
  later := fun hinf k => by
    have all : ∀ n, InLen τ.len n := fun n m hm => by rw [hinf] at hm; cases hm
    have run : ∀ n, (τ.st n).outcome = .running := fun n => running_of_step (all (n + 1))
    have hlat : ∀ m, ∃ m', m < m' ∧ MacroBounds.B P τ.st m' :=
      MacroWindow.later_all (b_zero_cut hF) fun m hb => by
        rcases atB_followed_cut F hF fn len lastNoCall unw (all (m + 1)) (run _) (owes _ (all _) (run _)) m
          (Nat.le_succ m) hb with hw | ⟨-, hn⟩
        · exact RunPos.later_of_atWalk hw
            (fun g hg i nb => (owes (i + 1) (all _) (run _)).absorbed g hg i (Nat.lt_succ_self i) nb)
            (back hinf)
        · exact ⟨m + 1, Nat.lt_succ_self m, hn (Nat.lt_succ_self m)⟩
    rw [hF.bounds]
    exact first_after hlat k
  emit := fun i hin ne => by
    rw [hF.bounds]
    refine MacroWindow.emit_of htbl hP stubQuiet (fun i' c hin' out hc _ => ?_) hin ne
    have hi : InLen τ.len i' := hin'.le (Nat.le_succ i')
    have run := running_of_step hin'
    exact RunPos.called_of_pos hP hi
      (pos_followed_cut F hF fn len lastNoCall unw hi run (owes i' hi run) i' (Nat.le_refl i')) out hc
  endsIn := by
    intro _ j _ _ _ _ _ _ hlt hnoB hin _ he _ _ _
    have hB : ¬ MacroBounds.B P τ.st j := by rwa [← hF.bounds]
    exact absurd he (MacroEnds.endsIn_of (Nat.zero_lt_of_lt hlt) hin hB)
  windowEnds := fun hin hw => MacroWindow.windowEnds_of hP hin hw

end BeamcProofs.RouteB.Checker.MacroRunCut
