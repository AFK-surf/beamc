import BeamcProofs.RouteB.Checker.MacroStub
import BeamcProofs.RouteB.Checker.WholeStep

/-!
# The cold stubs of a run, from the program's facts (MACRO-FACTS, T6; G7)

`MacroStub`'s lemmas in the shape `FollowStub` asks them, over `WholeStep.ProgStat`:

* `inside_owed`: `RunsOwe.inside`, a position inside a cold stub is at one of the stub's ops. The branch not taken goes
  on at the stub's `back` (`GoesOnAt`) is given at the stub's branch;
* `quiet_run`, `back_run`: `macroFacts_all`'s `quiet` and `back`, from `GoesOnAt` at every stub's branch of the run
  (`FollowStub.falls_all`).
-/

namespace BeamcProofs.RouteB.Checker.StubInside

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroStub
open BeamcProofs.RouteB.Checker.StubBounds (StubLike)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {row : MachEv.AbiRow}
  {sigs : Sigs}

/-- The ops of a cold stub (`StubLike`). -/
theorem stubLike_of {p : mach_verify.segprod.Prod} {op : beamc_core.mach.MachOp}
    (h : BeamcProofs.CertCheck.SegprodGcStubTrack.StubOp p op) : StubLike op := by
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | h
  · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;>
      exact ⟨nofun, nofun, nofun, nofun, fun h => h, nofun⟩
  · rcases h with ⟨_, rfl, hs, -⟩ | ⟨⟨_, rfl⟩, -⟩
    · exact ⟨nofun, nofun, nofun, nofun, fun h => h, fun _ _ e => by cases e; exact hs⟩
    · exact ⟨nofun, nofun, nofun, nofun, fun h => h, nofun⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;>
      exact ⟨nofun, nofun, nofun, nofun, fun h => h, nofun⟩

/-- A state is at the branch of one stub. -/
theorem atStub_unique {s : MachEv.State World} {sb sb' : mach_verify.segprod.Stub} (h : AtStub P s sb)
    (h' : AtStub P s sb') : sb = sb' := by
  obtain ⟨c, l, hop, hst⟩ := h
  obtain ⟨c', l', hop', hst'⟩ := h'
  cases Option.some.inj (hop.symm.trans hop')
  exact Option.some.inj (Result.ok_injective (hst.symm.trans hst'))

/-- The producer's labels are the program's. -/
theorem stubsOf_prog (S0 : ProgStat P mabi row sigs) : StubsOf P where
  lp := fun g ops h => S0.lp g (S0.all g ops h)
  below := fun g ops h => S0.below g (S0.all g ops h)
  unique := fun g ops h => (S0.fn g (S0.all g ops h)).table.uniq

/-- **`FollowStub.RunsOwe.inside`**: a position inside the stub of the branch at `i`, which is in no stub, is at one of
the stub's ops. -/
theorem inside_owed (S0 : ProgStat P mabi row sigs) (τ : Traj (edgeW P mabi) s0) (i j : Nat)
    (sb : mach_verify.segprod.Stub) (hin : InLen τ.len j) (h : InStubAt P τ.st i j sb) (out : ¬ InStub P τ.st i)
    (falls : GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back) :
    ∃ op, opOf P (τ.st j) = some op ∧ StubLike op := by
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  obtain ⟨op, ho, hs⟩ := inside_op htbl S0.prod.ops (stubsOf_prog S0) hin h out fun sb' hat' _ => by
    rw [← atStub_unique h.2.1 hat']
    exact falls
  exact ⟨op, ho, stubLike_of hs⟩

/-- **`FollowStub.macroFacts_all`'s `quiet`**: a cold stub's runtime call is quiet. -/
theorem quiet_run (S0 : ProgStat P mabi row sigs) (τ : Traj (edgeW P mabi) s0)
    (falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back) :
    ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c := by
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  intro i c hin h hc
  exact stubQuiet_at htbl S0.prod.ops (stubsOf_prog S0)
    (fun k hk sb hat _ => falls k sb (hin.le (Nat.succ_le_of_lt hk)) hat) hin h hc

/-- **`FollowStub.macroFacts_all`'s `back`**: an infinite run comes back from every cold stub. -/
theorem back_run (S0 : ProgStat P mabi row sigs) (τ : Traj (edgeW P mabi) s0)
    (falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back) :
    τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb := by
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  intro hinf i sb hat
  have hin : ∀ n, InLen τ.len n := fun n k hk => by rw [hinf] at hk; cases hk
  have F : ∀ k, FallsAt P τ.st k := fun k sb' hat' _ => falls k sb' (hin _) hat'
  exact back_at htbl S0.prod.ops (stubsOf_prog S0) hinf (F i)
    (branch_outside htbl S0.prod.ops (stubsOf_prog S0) i (hin i) (fun k _ => F k) sb hat) hat

end BeamcProofs.RouteB.Checker.StubInside
