/-
# READ-IMM-LINK, literals, at a placement (`ImmediatesLinked.literals`)

At every placement of a real lifter output, the lifter's module literal map sends literal `i` to a
program literal whose linked value is the placement context's literal `i`
(`(CoreToFullSsa.programLink core).literal (lit_map[i]) = site.context.literals[i]`).

* The lifter side (`LiftLiteralArena.prepared_literal_content`): `lit_map[i]` is the rebased root of
  the decoding of the module's `i`-th literal chunk, whose nodes sit converted from the position the
  term was appended at; `lift_program` keeps the prepared pool as a prefix of the program's pool
  (`LiftProgram.lift_program_functions_pool`), which then fits `u32` because the program has a
  function (the placed one).
* The source side: the context's literals are the module's reference literal table
  (`moduleLiterals`, `Frontend.literalValues`), entry `i` the reference value of the same chunk's
  decoding (`LiftLiteralValue.literalValues_at`).
* The value (`LiftLiteralValue.placed_value`): by induction on the reference fuel over the
  decoder's post-ordered arena, the linked names being the lifter's duplicate-free atom names
  (`RealLift.linkNames`, `AtomSort.finish_ids`).

The one premise is `RecordFreeLiterals real.beam`: no decoded literal chunk holds a native record
(the narrow check refuses them, E1); the two sides disagree on a native record's visibility
(`SPEC_MISMATCH LIT-NATIVE-RECORD-VIS`).
-/
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Sim.BeamToSsa.LiftLiteralValue

namespace BeamcProofs.Top.LiftLiteralSite

open Aeneas Aeneas.Std Result
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec FullMachine
open beamc_core
open BeamcProofs.Opt.Extracted

/-- `moduleContext link m lits = some ctx` fixes the context's literals. -/
theorem moduleContext_literals {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {lits : List (Option FullVal)} {ctx : Frontend.Context}
    (h : Frontend.moduleContext link m lits = some ctx) : ctx.literals = lits := by
  unfold Frontend.moduleContext at h
  cases ha : Frontend.atomId link m 0 with
  | none => simp [ha] at h
  | some a =>
    simp [ha] at h
    subst h
    rfl

/-- The source side: a resolved context literal is the reference value of its chunk's decoding. -/
private theorem context_literal {link : Frontend.Linkage} {modules : List beamc_core.beam.BeamModule}
    {j : Nat} {m : beamc_core.beam.BeamModule} (atJ : modules[j]? = some m)
    {i : Nat} {v : FullVal} (resolved : (moduleLiterals link modules j)[i]? = some (some v)) :
    ∃ bytes term, m.literals.val[i]? = some bytes ∧
      beam.etf.decode_etf bytes.slice = ok (.Ok term) ∧
      Frontend.etfValue link term term.nodes.length term.root.val = some v := by
  unfold moduleLiterals at resolved
  rw [atJ] at resolved
  simp only at resolved
  split at resolved
  · rename_i decoded
    exact LiftLiteralValue.literalValues_at (Classical.choose_spec decoded) resolved
  · simp at resolved

/-- **`ImmediatesLinked.literals` at one placement.** -/
theorem placement_literals {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t)
    (recordFree : LiftLiteralValue.RecordFreeLiterals real.beam)
    {i : Nat} {id : U32} {v : FullVal} (mapped : site.lifted.input.mc.lit_map.val[i]? = some id)
    (resolved : site.context.literals[i]? = some (some v)) :
    (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v := by
  obtain ⟨plan, info, prepared, member, atModule, atCtx, -⟩ := site.lifted.origin _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  -- the lifter side
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load real.beam false =
      ok (.Ok real.plan) := by
    have h := real.prepares
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    exact h
  obtain ⟨m, bytes, term, start, atM, atBytes, decodes, placed⟩ :=
    LiftLiteralArena.prepared_literal_content preparedWith atCtx mapped
  have atModule' : real.beam.modules.val[info.module.val]? = some site.lifted.input.m := atModule
  rw [atM] at atModule'
  obtain rfl := Option.some.inj atModule'
  -- the source side
  obtain ⟨j, atJ, ctxOf⟩ := site.contextOrigin _ setting.prog
  obtain ⟨contextLink, -⟩ := LiftAtomSite.moduleContext_fields ctxOf
  have contextLits := moduleContext_literals ctxOf
  rw [contextLits] at resolved
  obtain ⟨bytes', term', atBytes', decodes', reference⟩ := context_literal atJ resolved
  rw [atBytes] at atBytes'
  obtain rfl := Option.some.inj atBytes'
  have sliceEq : alloc.vec.Vec.deref bytes = bytes.slice := by
    exact Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])
  rw [← sliceEq, decodes] at decodes'
  obtain rfl := Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective decodes')
  -- the program's pool and names
  obtain ⟨plan', prepared', _, functions, atomTable, _⟩ :=
    LiftProgram.lift_program_tables real.lifts
  have samePlan' : plan' = real.plan := by
    rw [real.prepares] at prepared'
    have e := Result.ok_injective prepared'
    injection e with e
    exact e.symm
  subst samePlan'
  obtain ⟨grown, fits⟩ := LiftProgram.lift_program_functions_pool functions
  have poolFits := fits (List.ne_nil_of_mem member)
  obtain ⟨col, _, finished, small, _, _⟩ := LiftAtomMap.prepared_atom_maps real.prepares
  obtain ⟨nodup, _, _⟩ := BeamcProofs.Lift.AtomSort.finish_ids small finished
  have names : real.link.names = real.plan.ctx.atoms.names.val := by
    rw [real.linkNames, atomTable]
  -- the placed term, rebased at `start < 2 ^ 32`
  obtain ⟨base, baseVal, rootVal, nodes⟩ := placed
  have rootInside := LiftLiteralArena.decoded_root_in_bounds decodes
  obtain ⟨root, rootUsize⟩ : ∃ k : Usize, k.val = term.root.val :=
    ⟨⟨BitVec.ofNat _ term.root.val⟩, by
      simp only [UScalar.val]
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := term.nodes.property; scalar_tac)⟩
  obtain ⟨_, _, rootSlot⟩ := nodes root (by omega)
  have startFits : start < 2 ^ 32 := by
    have := (List.getElem?_eq_some_iff.mp rootSlot).1
    omega
  have baseStart : base.val = start := by
    rw [baseVal, Nat.mod_eq_of_lt startFits]
  have value := LiftLiteralValue.placed_value (p := core) (link := real.link) names nodup baseStart
    (LiftLiteralArena.decoded_children_ordered decodes)
    (recordFree _ (List.mem_of_getElem? atM) _ (List.mem_of_getElem? atBytes) _ decodes)
    (fun k inside => (nodes k inside).imp fun _ found =>
      ⟨found.1, LiftLiteralArena.prefix_getElem? grown found.2⟩)
    _ _ _ reference
  rw [rootVal, baseStart]
  exact value

/-- **`ImmediatesLinked.literals`** in the shape of the closing table, over every placement. -/
theorem constLiterals :
    ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
      [LiftMixed.ProgOf core] (real : RealLift core)
      (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
      Setting runtime core real lifted folded → LiftLiteralValue.RecordFreeLiterals real.beam →
      (site : LiftMixed.FramePlacement core s t) →
      ∀ (i : Nat) (id : U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
        site.context.literals[i]? = some (some v) →
        (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v :=
  fun _ _ _ _ _ _ _ _ setting recordFree site _ _ _ mapped resolved =>
    placement_literals setting site recordFree mapped resolved

end BeamcProofs.Top.LiftLiteralSite
