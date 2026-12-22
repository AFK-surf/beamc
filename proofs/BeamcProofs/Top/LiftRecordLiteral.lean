import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftFloatFamilySites

/-! # `{Module, Name}` record ids (F4: 189 and 191 with a literal id)

`record_ref_literal`: when the source reads a literal record id as the pair `{M, N}` of atoms, the lifter's
`record_ref` gives the external reference to the same two atoms. The lifter walks its literal pool (the
root, then the two children); the program's literal table gives each node its value
(`programLink_literal_slot`).
-/

namespace BeamcProofs.Top.LiftRecordLiteral

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 2000000

variable {World : Type}

/-- A pool node whose value is an atom is that atom's node. -/
theorem atom_node {core : ssa.SsaProgram} {k : Nat} {node : ssa.LitNode} {a : Nat}
    (found : core.literals.val[k]? = some node)
    (value : (CoreToFullSsa.programLink (funIndex := none) core).literal k = some (.atom a)) :
    ∃ g : U32, node = .Atom g ∧ g.val = a := by
  obtain ⟨pre, -, -, slot⟩ := CoreToFullSsa.programLink_literal_slot found
  rw [value] at slot
  cases node with
  | Atom g =>
    simp only [CoreToFullSsa.literalNodeSpec, Option.pure_def, Option.some.injEq, FullVal.atom.injEq] at slot
    exact ⟨g, rfl, slot.symm⟩
  | _ =>
    exfalso
    have h := slot.symm
    simp only [CoreToFullSsa.literalNodeSpec] at h
    try split at h
    all_goals simp [Option.bind_eq_some_iff] at h

/-- A pool node whose value is a pair is a two-element tuple node, and the children carry the values. -/
theorem pair_node {core : ssa.SsaProgram} {k : Nat} {node : ssa.LitNode} {x y : FullVal}
    (found : core.literals.val[k]? = some node)
    (value : (CoreToFullSsa.programLink (funIndex := none) core).literal k = some (.tuple [x, y])) :
    ∃ (ids : alloc.vec.Vec U32) (a b : U32), node = .Tuple ids ∧ ids.val = [a, b] ∧ a.val < k ∧ b.val < k ∧
      (CoreToFullSsa.programLink (funIndex := none) core).literal a.val = some x ∧
      (CoreToFullSsa.programLink (funIndex := none) core).literal b.val = some y := by
  obtain ⟨pre, size, agree, slot⟩ := CoreToFullSsa.programLink_literal_slot found
  rw [value] at slot
  cases node with
  | Tuple ids =>
    have h := slot.symm
    simp only [CoreToFullSsa.literalNodeSpec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, FullVal.tuple.injEq] at h
    obtain ⟨values, run, rfl⟩ := h
    obtain ⟨len, each⟩ := LiftRecordFamilySites.mapM_get run
    obtain ⟨a, b, two⟩ : ∃ a b, ids.val = [a, b] := List.length_eq_two.mp (by simpa using len.symm)
    obtain ⟨a', atA, valueA⟩ := each 0 x rfl
    obtain ⟨b', atB, valueB⟩ := each 1 y rfl
    rw [two] at atA atB
    obtain rfl : a = a' := by simpa using atA
    obtain rfl : b = b' := by simpa using atB
    have below : ∀ {c : U32} {v : FullVal}, pre[c.val]?.join = some v → c.val < k := by
      intro c v at_
      rw [← size]
      by_contra out
      simp [Array.getElem?_eq_none (by omega : pre.size ≤ c.val)] at at_
    exact ⟨ids, a, b, rfl, two, below valueA, below valueB, (agree _ (below valueA)).symm.trans valueA,
      (agree _ (below valueB)).symm.trans valueB⟩
  | _ =>
    exfalso
    have h := slot.symm
    simp only [CoreToFullSsa.literalNodeSpec] at h
    try split at h
    all_goals simp [Option.bind_eq_some_iff] at h

/-- **A `{M, N}` literal id names the same record on both sides.** -/
theorem record_ref_literal
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : FramePlacement core s t)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {st : FnLift} {i : U32} {index : Usize} {r : ssa.RecordRef} {m n : Nat}
    (value : site.context.literals[i.val]?.join = some (.tuple [.atom m, .atom n]))
    (run : FnLift.record_ref st site.lifted.input (.LiteralRef i) index = ok (.Ok r)) :
    ∃ name, r = .External name ∧ name.mod_atom.val = m ∧ name.name_atom.val = n := by
  have resolved : site.context.literals[i.val]? = some (some (.tuple [.atom m, .atom n])) := by
    cases h : site.context.literals[i.val]? with
    | none => simp [h] at value
    | some o => rw [h] at value; simpa using value
  unfold FnLift.record_ref at run
  dsimp only at run
  obtain ⟨root, rootRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨node, nodeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mapped, found⟩ :=
    LiftFloatFamilySites.placed_literal_node setting site rootRun nodeRun
  have rootInside := (LiftFloatFamilySites.placed_pool setting site).1 rootRun
  obtain ⟨ids, a, b, rfl, two, belowA, belowB, valueA, valueB⟩ := pair_node found (linked.literals _ _ _ mapped resolved)
  dsimp only at run
  split at run
  · obtain ⟨c0, at0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node0, run0, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨c1, at1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node1, run1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨in0, val0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ at0
    obtain ⟨in1, val1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ at1
    obtain rfl : c0 = a := by rw [← val0]; simp [two]
    obtain rfl : c1 = b := by rw [← val1]; simp [two]
    obtain ⟨g, rfl, rfl⟩ := atom_node
      (LiftFloatFamilySites.placed_node setting site (by omega) run0) valueA
    obtain ⟨h, rfl, rfl⟩ := atom_node
      (LiftFloatFamilySites.placed_node setting site (by omega) run1) valueB
    dsimp only at run
    cases Result.ok_injective run
    exact ⟨_, rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

end BeamcProofs.Top.LiftRecordLiteral
