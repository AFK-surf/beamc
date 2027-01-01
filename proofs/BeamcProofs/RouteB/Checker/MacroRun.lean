import BeamcProofs.RouteB.Checker.WalkPos

/-!
# MACRO-FACTS of a followed run, from its walk positions (LV)

`MacroEnds.macroFacts_of` asks that a runtime call the run comes to outside the cold stubs is a producer's (`called`),
and that the run has a boundary after every position (`later`). Both are read off the walk's position at the boundaries
(`WalkPos.pos_followed`, `RunPos.later_of_atWalk`). What is left: the cold stubs (`stubQuiet`, `back`; T6, G7's
`MacroStub`) and what the run owes at its boundaries (`BoundaryOwes`: EMPTY-STEPS, UNW-BOUNDARY, the absorbed ops).
-/

namespace BeamcProofs.RouteB.Checker.MacroRun

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top (Traj InLen)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World}

/-- **MACRO-FACTS of a followed run.** -/
theorem macroFacts_followed {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : MacroWindow.ProducerOf P)
    {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (hF : MacroFacts.FollowedAt F)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    (owes : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → BoundaryOwes F n)
    (stubQuiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (back : τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb) :
    MacroFacts.MacroFacts F := by
  refine MacroEnds.macroFacts_of htbl hP hF stubQuiet (fun i c hin out hc _ => ?_) fun hinf => ?_
  · have hi : InLen τ.len i := hin.le (Nat.le_succ i)
    have run := running_of_step hin
    exact RunPos.called_of_pos hP hi
      (pos_followed F hF fn len lastNoCall unw hi run (owes i hi run) i (Nat.le_refl i)) out hc
  · have all : ∀ n, InLen τ.len n := fun n m hm => by rw [hinf] at hm; cases hm
    have run : ∀ n, (τ.st n).outcome = .running := fun n => running_of_step (all (n + 1))
    refine MacroWindow.later_all (b_zero hF) fun k hb => ?_
    rcases atB_followed F hF fn len lastNoCall unw (all (k + 1)) (run _) (owes _ (all _) (run _)) k
      (Nat.le_succ k) hb with hw | ⟨-, hn⟩
    · exact RunPos.later_of_atWalk hw
        (fun g hg i nb => (owes (i + 1) (all _) (run _)).absorbed g hg i (Nat.lt_succ_self i) nb) (back hinf)
        (fun i hr z => ((MacroWindow.handler_state hP (all (i + 8)) (by omega) (by omega) hr z).2.2 rfl).1)
        (fun i ht => by
          obtain ⟨i0, rfl, hres, z⟩ := (owes (i + 1) (all _) (run _)).htr i (Nat.lt_succ_self i) ht
          exact ⟨i0 + 9, by omega,
            b_of_handler ((MacroWindow.handler_state hP (all (i0 + 8)) (by omega) (by omega) hres z).2.2 rfl).1⟩)
    · exact ⟨k + 1, Nat.lt_succ_self k, hn (Nat.lt_succ_self k)⟩

end BeamcProofs.RouteB.Checker.MacroRun
