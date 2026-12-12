/-
# READ-IMM-LINK at a placement (`ConstInputs.atoms`, `ImmediatesLinked.atoms`)

At every placement of a real lifter output, the lifter's module atom map sends local atom `i` to
the decoder's atom id of the placement's context (`Frontend.atomId site.context.link
site.context.module i`). The program-level map fact is `RealLift.atomMap_linked`
(`Top/LiftAtomMap.lean`); the placement is tied to the program by `LinkedLift.origin` (the module
and its `ModCtx` come from `lift_prepare real.beam`, which is `real.plan`) and
`FramePlacement.contextOrigin` (the context is `moduleContext real.link m _`).

The linkage names (`LINK-NAMES`, `real.link.names = core.atom_table.val`) stay a named input
until `RealLift` carries them.
-/
import BeamcProofs.Top.LiftAtomMap

namespace BeamcProofs.Top.LiftAtomSite

open Aeneas Aeneas.Std Result
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec FullMachine

/-- `moduleContext link m lits = some ctx` fixes the context's linkage and module. -/
theorem moduleContext_fields {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {lits : List (Option FullVal)} {ctx : Frontend.Context}
    (h : Frontend.moduleContext link m lits = some ctx) : ctx.link = link ∧ ctx.module = m := by
  unfold Frontend.moduleContext at h
  cases ha : Frontend.atomId link m 0 with
  | none => simp [ha] at h
  | some a =>
    simp [ha] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- **`ConstInputs.atoms` at one placement.** -/
theorem placement_atoms {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (linkNames : real.link.names = core.atom_table.val)
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t)
    {i : Nat} {g : U32} (mapped : site.lifted.input.mc.atom_map.val[i]? = some g) :
    Frontend.atomId site.context.link site.context.module i = some g.val := by
  obtain ⟨plan, info, prepared, -, atModule, atCtx⟩ := site.lifted.origin _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  have linked := RealLift.atomMap_linked real linkNames atModule atCtx mapped
  obtain ⟨j, -, ctxOf⟩ := site.contextOrigin _ setting.prog
  obtain ⟨hlink, hmod⟩ := moduleContext_fields ctxOf
  rw [hlink, hmod]
  exact linked

/-- **`ConstInputs.atoms`** in the shape of the closing table (`LiftF0Sites.ConstInputs.atoms`),
given `LINK-NAMES`. -/
theorem constAtoms
    (linkNames : ∀ (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core),
      real.link.names = core.atom_table.val) :
    ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
      [LiftMixed.ProgOf core] (real : RealLift core)
      (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
      Setting runtime core real lifted folded → (site : LiftMixed.FramePlacement core s t) →
      ∀ (i : Nat) (g : U32), site.lifted.input.mc.atom_map.val[i]? = some g →
        Frontend.atomId site.context.link site.context.module i = some g.val :=
  fun _ core _ real _ _ _ _ setting site _ _ mapped => placement_atoms (linkNames core real) setting site mapped

end BeamcProofs.Top.LiftAtomSite
