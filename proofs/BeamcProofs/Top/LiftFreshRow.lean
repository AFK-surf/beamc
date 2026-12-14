import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopF0FallthroughSite

/-! **A placement on a fresh row** (Front B, shared). A dispatch that closes its row mid-block with a
`Branch` opens a fresh continuation row (`new_block`), on which the lifter goes on emitting the next
bytecodes of the same BEAM block. This file builds the frame placement at that row's start.

* `branch_reached`: the targets of a reachable row ending in `Branch` are reachable.

The successor lemmas for any terminator (`succs_bound`, `term_successor`, `branch_succs`) sit in
`LiftHopF0FallthroughSite`, under the jump forms they generalize. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.Extracted

open BeamcCore.Lift.ssa.lift (FnLift)

open private filter_length_congr from BeamcProofs.Top.LiftHopF0FallthroughSite

/-- **A placed row ending in `Branch` fits its two targets.** As `FramePlacement.edges_cap`: the
compactor ran `block_succs` on the remapped copy, which lists both branch targets. -/
theorem FramePlacement.branch_cap {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {cond : ssa.ValId} {yes no : U32} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (term : site.original.term = .Branch cond yes yesArgs no noArgs) :
    (site.original.instrs.val.filter hasEdge).length + 2 ≤ Usize.max := by
  obtain ⟨ids, newId, moved, edges, remapped, succRun⟩ :=
    LiftLayout.compacted_moved_succs site.lifted.rows site.lifted.compaction _ _ site.originalAt site.reachable
  obtain ⟨_, _, instrRun, termRun⟩ := remapped
  rw [term] at termRun
  obtain ⟨newYes, newNo, _, _, movedTerm⟩ := LiftEdges.remap_branch termRun
  obtain ⟨ts, tsRun, tsVal⟩ := branch_succs (cond := cond) (yes := newYes) (no := newNo)
    (yesArgs := yesArgs) (noArgs := noArgs)
  rw [← movedTerm] at tsRun
  have bound := succs_bound tsRun succRun
  rw [tsVal] at bound
  obtain ⟨width, rows⟩ := LiftEdges.remap_instructions instrRun
  have same : (site.original.instrs.val.filter hasEdge).length = (moved.instrs.val.filter hasEdge).length :=
    filter_length_congr width.symm (fun k a b ha hb => by
      obtain ⟨updated, atK, step⟩ := rows k a ha
      rw [hb] at atK
      obtain rfl := Option.some.inj atK
      rcases step.1 with ⟨noEdge, same⟩ | ⟨_, _, oldEdge, newEdge, _⟩
      · subst same; rfl
      · rw [hasEdge_some oldEdge, hasEdge_some newEdge])
  simp only [List.length_cons, List.length_nil] at bound
  omega

/-- **Both targets of a placed `Branch` row are reached.** -/
theorem FramePlacement.branch_reached {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {cond : ssa.ValId} {yes no : U32} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (term : site.original.term = .Branch cond yes yesArgs no noArgs) :
    LiftReachability.Reachable site.lifted.emitted.blocks yes.val ∧
      LiftReachability.Reachable site.lifted.emitted.blocks no.val := by
  obtain ⟨ts, tsRun, tsVal⟩ := branch_succs (cond := cond) (yes := yes) (no := no)
    (yesArgs := yesArgs) (noArgs := noArgs)
  rw [← term] at tsRun
  have cap : (site.original.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max := by
    rw [tsVal]; simpa using site.branch_cap term
  exact ⟨.edge site.reachable (term_successor site.originalAt tsRun cap (k := 0) (by rw [tsVal]; rfl)),
    .edge site.reachable (term_successor site.originalAt tsRun cap (k := 1) (by rw [tsVal]; rfl))⟩


/-- **A placement on a fresh row.** A placed in-block dispatch that closes its row with a `Branch`
whose then target is a fresh empty row `cont`, the new cursor, continues the same BEAM block on
`cont` at the next bytecode. For any frames `s'` (the source at that bytecode) and `u` (the target)
the caller relates through the dispatch's final state (`registers`, `handlers`), the target runs the
compacted row's header from the row's first PC and stands at a placement. -/
theorem FramePlacement.fresh_row {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Spec.FullMachine.Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop skip : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {after : FnLift}
    (dispatch : BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
      ok (.Ok skip, after))
    {cont : U32} {contRow : ssa.SsaBlock} (moved : after.cur = some cont)
    (contAt : after.blocks.val[cont.val]? = some contRow) (empty : contRow.instrs.val = [])
    {cond : ssa.ValId} {yesArgs noArgs : alloc.vec.Vec ssa.ValId} {no : U32}
    (term : site.original.term = .Branch cond cont yesArgs no noArgs)
    {s' u : Spec.FullMachine.Frame}
    (sourcePc : ∀ next : Usize, next.val = site.bytecode.val + 1 + skip.val →
      site.context.offsets[next.val]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = site.context.modAtom)
    (registers : LiftFrame.RegistersAgree after site.entry.params.val s'.regs u.regs)
    (sized : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after s' u) :
    ∃ (dense : U32) (final : ssa.SsaBlock) (count : Nat),
      dense.val = LiftNumbering.reachableRank site.visited.val cont.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧
      LandingPrefixAt program { u with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ }
        { u with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val + count⟩ } count ∧
      FrameSite core s'
        { u with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val + count⟩ } := by
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  -- the fresh row in the emitted function
  obtain ⟨original, originalAt, _, grown⟩ := (site.lifted.emitsIn_retained emission).1 _ _ contAt
  have reached := (site.branch_reached term).1
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved', final, header, _, rank, remapped, finalAt, _, _, _, instructions⟩ :=
    retained _ _ originalAt reached
  have inside := (List.getElem?_eq_some_iff.mp originalAt).1
  have denseEq : dense.val = LiftNumbering.reachableRank site.visited.val cont.val := by
    rw [rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have movedLen : moved'.instrs.val.length = original.instrs.val.length :=
    (LiftLiteral.edge_remap_rows remapped.2.2.1).1
  have widths := header_width header moved'.instrs.val
  rw [← instructions, movedLen] at widths
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have landing := header_landing projected site.lifted.installed located finalAt instructions movedLen
    { u with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ } rfl
  refine ⟨dense, final, final.instrs.val.length - original.instrs.val.length, denseEq, finalAt, landing, ⟨{ site with
      bytecode := next
      state := after
      offset := final.instrs.val.length - original.instrs.val.length
      current := cont
      dense := dense
      original := original
      prefixRow := contRow
      row := final
      sourcePc := sourcePc next step
      sourceMod := sourceMod
      emission := emission
      active := moved
      prefixAt := contAt
      originalAt := originalAt
      reachable := reached
      rank := rank.trans ?_
      rowAt := finalAt
      instructionPrefix := by rw [empty]; exact List.nil_prefix
      widthLower := widths.1
      widthUpper := widths.2
      offsetEq := by rw [empty]; simp
      targetPc := rfl
      registers := registers
      registerWidth := sized
      handlers := handlers }⟩⟩
  apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
  intro i
  exact (reachable i).trans (site.visitedRows i).symm

end BeamcProofs.Sim.BeamToSsa.LiftMixed
