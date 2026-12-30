import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchLanding
import BeamcProofs.Sim.BeamToSsa.LiftBranchOptimize

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedBranchProjection (n) : LiftMixed.ProgOf (core n) := ⟨none⟩


def compactedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [compacted] }

private theorem compactedProjectionExists (atoms : alloc.vec.Vec String) :
    (LiftSsaExt.program (funIndex := none) (compactedCore atoms) external).isSome = true := by
  with_unfolding_all rfl

def compactedLift (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  (LiftSsaExt.program (funIndex := none) (compactedCore atoms) external).get (compactedProjectionExists atoms)

def optimized (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  LiftVertical.project (compactedLift atoms)

theorem compactedProjected (atoms : alloc.vec.Vec String) :
    LiftSsaExt.program (funIndex := none) (compactedCore atoms) external = some (compactedLift atoms) :=
  (Option.some_get _).symm

private def compactedRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)),
    .select .Exact (.param 1) [(.int 0, ⟨4, []⟩)] ⟨2, []⟩,
    .reference (.prim ⟨.move, [.constant (.int 9)], [4], none⟩),
    .reference (.control (.retMany [.param 5])),
    .reference (.prim ⟨.move, [.constant (.int 7)], [5], none⟩),
    .reference (.control (.retMany [.param 6]))]

theorem compactedRepresentable (atoms : alloc.vec.Vec String) :
    LiftVertical.Representable (compactedLift atoms) := by
  rintro ⟨m, pc⟩ row fetched
  change ((List.lookup m [(31, compactedRows)]).getD #[])[pc]? = some row at fetched
  by_cases modulo : m = 31
  · subst m
    change compactedRows[pc]? = some row at fetched
    have inRange := (Array.getElem?_eq_some_iff.mp fetched).1
    change pc < 6 at inRange
    interval_cases pc <;> obtain rfl := Option.some.inj fetched.symm <;> rfl
  · have unequal : (m == 31) = false := beq_eq_false_iff_ne.mpr modulo
    simp [List.lookup, unequal] at fetched

theorem optimizedDiffers (atoms : alloc.vec.Vec String) :
    optimized atoms ≠ LiftVertical.project (target atoms) := by
  intro same
  have rows := congrArg (fun p : FullSsa.Program => (p.blocks 31)[1]?) same
  have before : ((LiftVertical.project (target atoms)).blocks 31)[1]? =
      some (.control (.condBr (.constant (.bool true)) ⟨2, [(2, .param 1)]⟩ ⟨2, [(2, .param 1)]⟩)) := by
    with_unfolding_all rfl
  have after : ((optimized atoms).blocks 31)[1]? =
      some (.prim ⟨.requireComparison .neExact [], [.param 1, .constant (.int 0)], [], some 4⟩) := by
    with_unfolding_all rfl
  change ((optimized atoms).blocks 31)[1]? = ((LiftVertical.project (target atoms)).blocks 31)[1]? at rows
  rw [after, before] at rows
  cases rows

-- The extended projection shares reference export lookup even when a
-- SWITCH row requires the extended block representation.
local elab "branchLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private theorem branchExports (atoms : alloc.vec.Vec String) (m n arity : Nat) :
    let entry : Export := if m = 31 ∧ n = 32 ∧ arity = 1 then .function 0 else .undefined
    (LiftVertical.project (target atoms)).exports m n arity = entry ∧
      (optimized atoms).exports m n arity = entry := by
  dsimp only
  by_cases key : m = 31 ∧ n = 32 ∧ arity = 1
  · obtain ⟨rfl, rfl, rfl⟩ := key
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · have missing : ¬ ((31#u32).val = m ∧ (32#u32).val = n ∧ (1#u32).val = arity) :=
      fun ⟨hm, hn, ha⟩ => key ⟨hm.symm, hn.symm, ha.symm⟩
    have absent : (CoreToFullSsa.programLink (funIndex := none) (core atoms)).exportId m n arity = none := by
      rw [CoreToFullSsa.programLink_exportId]
      rw [show (core atoms).exports.val = [(31#u32, 32#u32, 1#u32, 0#u32)] from rfl]
      simp only [List.findSome?_cons, ite_eq_right missing, List.findSome?_nil]
    have absentAfter : (CoreToFullSsa.programLink (funIndex := none) (compactedCore atoms)).exportId m n arity = none := by
      rw [CoreToFullSsa.programLink_exportId] at absent ⊢
      exact absent
    simp only [key, ↓reduceIte]
    constructor
    · with_unfolding_all
        change (match (CoreToFullSsa.programLink (funIndex := none) (core atoms)).exportId m n arity with
          | some id => (((branchLowering% findEntry) ((branchLowering% moduleLayout) (core atoms) m) id).map
              Export.function).getD .undefined
          | none => external m n arity) = Export.undefined
      rw [absent]
      rfl
    · with_unfolding_all
        change (match (CoreToFullSsa.programLink (funIndex := none) (compactedCore atoms)).exportId m n arity with
          | some id => (((branchLowering% findEntry) ((branchLowering% moduleLayout) (compactedCore atoms) m) id).map
              Export.function).getD .undefined
          | none => external m n arity) = Export.undefined
      rw [absentAfter]
      rfl

theorem branchEntryEq (atoms : alloc.vec.Vec String) (called : ExportedCall) :
    called.entry (optimized atoms) = called.entry (LiftVertical.project (target atoms)) := by
  obtain ⟨before, after⟩ := branchExports atoms called.modAtom called.funAtom called.args.length
  simp only [ExportedCall.entry, before, after]

theorem branchEntryShape (atoms : alloc.vec.Vec String) {called : ExportedCall} {point : Point}
    (entry : called.entry (LiftVertical.project (target atoms)) = some point) :
    ∃ value, point = ⟨31, 0⟩ ∧ called.args = [value] := by
  unfold ExportedCall.entry at entry
  rw [(branchExports atoms called.modAtom called.funAtom called.args.length).1] at entry
  split at entry
  · by_cases key : called.modAtom = 31 ∧ called.funAtom = 32 ∧ called.args.length = 1
    · rw [ite_eq_left key] at entry
      obtain ⟨value, args⟩ := List.length_eq_one_iff.mp key.2.2
      cases entry
      exact ⟨value, by rw [key.1], args⟩
    · rw [ite_eq_right key] at entry
      cases entry
  · cases entry

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
