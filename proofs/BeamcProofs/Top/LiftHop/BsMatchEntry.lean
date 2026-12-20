import BeamcProofs.Top.LiftHop.BsMatchDispatch
import BeamcProofs.Top.LiftHop.BsMatchStart

/-!
**`bs_match` entry site (G4-bsmatch, `BSM-ENTRY-SITE`).** At a frame placement on a `bs_match`
(opcode 182) the source runs the context snapshot `move Context → 2048`, the first piece of the
reference lowering. `bsMatch_entry_site` assembles `LocalStepSite.movePiece` there from
`matchPiece_start`, with its premises from the shared G4 inputs:

* `kept`: the context read's state is a prefix of the dispatch's final state (the command loop only
  grows it, `BsMatchCommands.grows`), which is a prefix of the installed function's
  (`dispatch_kept`);
* `offsetsNext`: `InBlockWidth`, whose pieces are the reference lowering (`lowerSource_bsMatch`);
* `layout`: `LayoutBelow` (`nx ≤ 1026`, `ny ≤ 1024`);
* `stopAt` / `within`: `PlacementInsideAll` (the snapshot is a `move`, not a `jump`);
* `inRange`: `RegistersBelow`; `linked`: `PlacementImmediates`; `fits`: `PlacementFits`;
  `unique`: `UniqueIds`;
* the snapshot's source read: the source step (`exec_next_cases`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift)

open BeamcProofs.Top.LiftHopGeneric BeamcProofs.Top.LiftReadPrefix in
/-- **A placed `bs_match` is a `movePiece` site** (`BSM-ENTRY-SITE`). At a frame placement on
opcode 182 whose source steps, the pair runs the snapshot `move Context → 2048` on the source and
the context read's silent prefix on the target, and then stands on the first command piece, or at
the next bytecode's placement for an empty command list (`matchPiece_start`). -/
theorem bsMatch_entry_site (piecesDecode : PlacementPieces) (inBlock : InBlockWidth)
    (insideAll : PlacementInsideAll) (uniqueIds : UniqueIds) (placementFits : PlacementFits)
    (immediates : PlacementImmediates) (registersAll : RegistersBelow) (layoutBelow : LayoutBelow)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : State World} (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (fetched : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 182#u16)
    {events : Trace} {s' : State World} (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    LocalStepSite runtime folded program s t site := by
  -- The source: the first piece is the snapshot `move`.
  have op182 : ins.opcode.val = 182 := by rw [opcode]; rfl
  obtain ⟨ins', pieces, insAt, lowerRun, _, image⟩ :=
    piecesDecode runtime core real program folded s t setting site
  rw [fetched] at insAt
  obtain rfl := Option.some.inj insAt
  obtain ⟨lowered, lowering, piecesEq⟩ := LiftGuard.lowerSource_bsMatch op182 lowerRun
  obtain ⟨_, _, _, _, src, _, rest, _, _, _, _, _, shape⟩ := Frontend.lowerInstruction_bsMatch op182 lowering
  obtain ⟨instruction, sourceAtK, imaged⟩ := image 0 (.reference (.exec .move [src] [2048]))
    (by rw [piecesEq, shape]; simp)
  have moveEq := BeamcProofs.Top.LiftF0Sites.image_move imaged
  simp only [Nat.add_zero] at sourceAtK
  rw [moveEq] at sourceAtK
  have sourceAt : folded.fetch s.frame.point = some (.reference (.exec .move [src] [2048])) := sourceAtK
  -- The snapshot reads its operand.
  obtain ⟨values, read, _⟩ := exec_next_cases runtime folded s sourceAt moves
  obtain ⟨value, valueRead⟩ : ∃ v, src.read s.frame.regs = some v := by
    cases h : src.read s.frame.regs with
    | none => simp [List.mapM_cons, h] at read
    | some v => exact ⟨v, rfl⟩
  -- Inside the block, and the next bytecode's offset.
  obtain ⟨stop, stopAt, within⟩ := insideAll runtime core real program folded s t _ setting site sourceAt
    (by simp [instrFamily, primFamily])
  have offsetsNext : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + lowered.length) := by
    obtain ⟨ins'', pieces', insAt', lowerRun', offsets⟩ := inBlock runtime core real program folded s t setting site
    rw [fetched] at insAt'
    obtain rfl := Option.some.inj insAt'
    rw [lowerRun] at lowerRun'
    obtain rfl := Option.some.inj lowerRun'
    rw [offsets, piecesEq, List.length_map]
  -- The context read's state is kept by the installed function.
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, lift⟩ := bs_match_dispatch fetched opcode dispatch
  have kept : ∀ {arg : beam.BeamArg} {v : ssa.ValId} {st : FnLift}, ins.args.val[1]? = some arg →
      FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, st) →
      st.new_lits.val <+: site.lifted.emitted.new_lits.val ∧ st.val_types.val.length < 2 ^ 32 ∧
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        site.fn.val_types.val[id.val]? = some ty := by
    intro arg v st argAt run
    obtain ⟨_, contextArg, _, _, _, _, afterRead, _, _, _, at1, _, _, _, readRun, chain, _⟩ :=
      bs_match_parts fetched lift
    rw [at1] at argAt
    obtain rfl := Option.some.inj argAt
    rw [readRun] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have grown := chain.grows
    obtain ⟨types, lits⟩ := dispatch_kept site.lifted site.emission site.active stopAt within dispatch
    have typesAll : afterRead.val_types.val <+: site.fn.val_types.val := grown.types.trans types
    refine ⟨grown.lits.trans lits, ?_, ?_⟩
    · have small : site.fn.val_types.val.length < 2 ^ 32 := by
        rw [site.lifted.types]
        exact site.lifted.fits.1
      exact Nat.lt_of_le_of_lt typesAll.length_le small
    · intro id ty found
      obtain ⟨suffix, whole⟩ := typesAll
      rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
      exact found
  have linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted :=
    ⟨(immediates runtime core real program folded s t setting site).1,
      (immediates runtime core real program folded s t setting site).2, site.lifted.pushed⟩
  obtain ⟨ready, events', prefixRun, landed⟩ := matchPiece_start site setting.links (uniqueIds core real)
    (placementFits runtime core real program folded _ _ setting site) fetched opcode lowering
    (by rw [shape]; rfl) valueRead stopAt within offsetsNext
    (registersAll runtime core real program folded s t ins setting site stop stopAt within fetched)
    (layoutBelow runtime core real program folded _ _ setting site) linked kept
  exact .movePiece sourceAt valueRead prefixRun landed

end BeamcProofs.Sim.BeamToSsa.LiftMixed
