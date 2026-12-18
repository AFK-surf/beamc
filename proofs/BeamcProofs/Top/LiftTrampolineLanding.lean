import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftEdgeLabelLanding
import BeamcProofs.Top.LiftHopF0EntryRow
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows

/-! # `TRAMPOLINE-LANDING`: a fail label reached through the lifter's trampoline

A fallible row with a fail label (`get_map_elements`, a `bif` / `gc_bif` with `{f,L}`, ...) lifts its
failure exit to a fresh **trampoline** block (`FnLift.trampoline`: an empty, parameterless row whose
terminator is `Jump tb args`, the label's block with the production `edge_args`). The row's
instruction names the trampoline as its fail target, so the verifier counts it among the placed
row's successors (`instr_successor`), and the trampoline's jump reaches the label block.

This file proves the landing of that path at a frame placement, over the same core as the
effect-edge landing (`edge_label_reached_core`): the trampoline's compacted row runs its header and
its jump (a `LandingPrefixAt`), then the label block's header, to the `PendingBlockLabel` at the
label's source PC. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.Extracted

open private vidx_slice_ok usize_succ_ok push_ok' from BeamcProofs.Top.LiftHopF0FallthroughSite

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The instruction scan of the verifier's `block_succs` keeps what it had and pushes the target of
every edged instruction from the cursor on. -/
theorem verify_succs_scan_mem (b : ssa.SsaBlock) :
    ∀ (n : Nat) (out : alloc.vec.Vec U32) (i : Usize), b.instrs.val.length - i.val ≤ n →
      out.val.length + ((b.instrs.val.drop i.val).filter hasEdge).length ≤ Usize.max →
      ∃ out', ssa.verify.block_succs_loop0 b out i = ok (b.term, out') ∧ out.val <+: out'.val ∧
        ∀ (j : Nat) (ins : ssa.SsaInstr) (target : ssa.BlockId), i.val ≤ j → b.instrs.val[j]? = some ins →
          ssa.verify.instr_edge ins = ok (some target) → target ∈ out'.val := by
  intro n
  induction n with
  | zero =>
    intro out i hn _
    unfold ssa.verify.block_succs_loop0; rw [loop]
    have hnotLt : ¬ i < alloc.vec.Vec.len b.instrs := by intro h; have : i.val < b.instrs.val.length := h; omega
    refine ⟨out, by simp [ssa.verify.block_succs_loop0.body, hnotLt], List.prefix_refl _,
      fun j ins target hj found _ => ?_⟩
    have := (List.getElem?_eq_some_iff.mp found).1
    omega
  | succ n ih =>
    intro out i hn hcap
    unfold ssa.verify.block_succs_loop0; rw [loop]
    by_cases hlt : i < alloc.vec.Vec.len b.instrs
    · have hiLt : i.val < b.instrs.val.length := hlt
      have dropEq : b.instrs.val.drop i.val = b.instrs.val[i.val] :: b.instrs.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hiLt
      simp only [ssa.verify.block_succs_loop0.body, hlt, ↓reduceIte]
      rw [vidx_slice_ok b.instrs i hiLt, bind_ok]
      obtain ⟨o, ho⟩ := BeamcProofs.Opt.Preserve.cd_instr_edge_ok (b.instrs.val[i.val]'hiLt)
      rw [ho, bind_ok]
      have hi1 : i.val + 1 ≤ Usize.max := by have := b.instrs.property; omega
      obtain ⟨i2, hi2, hi2Val⟩ := usize_succ_ok i hi1
      rw [dropEq] at hcap
      have here : ∀ (ins : ssa.SsaInstr) (target : ssa.BlockId), b.instrs.val[i.val]? = some ins →
          ssa.verify.instr_edge ins = ok (some target) → o = some target := by
        intro ins target found edge
        rw [List.getElem?_eq_getElem hiLt] at found
        obtain rfl := Option.some.inj found
        rw [ho] at edge
        exact Result.ok_injective edge
      cases o with
      | none =>
        have notEdge : hasEdge (b.instrs.val[i.val]'hiLt) = false := hasEdge_none ho
        simp only [List.filter_cons, notEdge] at hcap
        simp only [bind_ok, hi2]
        obtain ⟨out', hout', grows, keep⟩ := ih out i2 (by omega) (by rw [hi2Val]; simpa using hcap)
        refine ⟨out', hout', grows, fun j ins target hj found edge => ?_⟩
        rcases Nat.lt_or_ge i.val j with gt | le
        · exact keep j ins target (by omega) found edge
        · have jEq : j = i.val := by omega
          subst jEq
          cases here ins target found edge
      | some t =>
        have isEdge : hasEdge (b.instrs.val[i.val]'hiLt) = true := hasEdge_some ho
        simp only [List.filter_cons, isEdge, ↓reduceIte, List.length_cons] at hcap
        obtain ⟨out1, hout1, hval⟩ := push_ok' out t (by omega)
        simp only [hout1, bind_ok, hi2]
        have len1 : out1.val.length = out.val.length + 1 := by rw [hval]; simp
        obtain ⟨out', hout', grows, keep⟩ := ih out1 i2 (by omega) (by rw [len1, hi2Val]; omega)
        have pre : out.val <+: out1.val := by rw [hval]; exact List.prefix_append _ _
        refine ⟨out', hout', pre.trans grows, fun j ins target hj found edge => ?_⟩
        rcases Nat.lt_or_ge i.val j with gt | le
        · exact keep j ins target (by omega) found edge
        · have jEq : j = i.val := by omega
          subst jEq
          cases here ins target found edge
          apply grows.subset
          rw [hval]
          simp
    · have : ¬ i.val < b.instrs.val.length := hlt
      refine ⟨out, by simp [ssa.verify.block_succs_loop0.body, hlt], List.prefix_refl _,
        fun j ins target hj found _ => ?_⟩
      have := (List.getElem?_eq_some_iff.mp found).1
      omega

/-- **A row has every instruction's edge target among its verifier successors**, when its edges fit
(`term_successor` for the transfers embedded in instructions). -/
theorem instr_successor {blocks : alloc.vec.Vec ssa.SsaBlock} {i : Nat} {b : ssa.SsaBlock}
    {ts : alloc.vec.Vec (ssa.BlockId × Usize)} (at_ : blocks.val[i]? = some b)
    (tsRun : ssa.verify.term_succs b.term (alloc.vec.Vec.new (ssa.BlockId × Usize)) = ok ts)
    (cap : (b.instrs.val.filter hasEdge).length + ts.val.length ≤ Usize.max)
    {k : Nat} {ins : ssa.SsaInstr} {target : ssa.BlockId} (found : b.instrs.val[k]? = some ins)
    (edge : ssa.verify.instr_edge ins = ok (some target)) :
    LiftReachability.Successor blocks i target.val := by
  obtain ⟨out', scan, grows, keep⟩ := verify_succs_scan_mem b _ (alloc.vec.Vec.new U32) 0#usize (le_refl _)
    (by simp; omega)
  have outLen : out'.val.length = (b.instrs.val.filter hasEdge).length := by
    obtain ⟨out'', scan', len⟩ := verify_succs_scan_ok b _ (alloc.vec.Vec.new U32) 0#usize (le_refl _)
      (by simp; omega)
    rw [scan] at scan'
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective scan')
    simpa using len
  obtain ⟨out2, copy, kept, _⟩ := verify_succs_copy_ok ts _ out' 0#usize (le_refl _) (by simp; omega)
  have member : target ∈ out2.val := kept.subset (keep k ins target (Nat.zero_le _) found edge)
  refine ⟨b, out2, target, at_, ?_, member, rfl⟩
  unfold ssa.verify.block_succs
  simp only [scan, bind_ok]
  show (do
      let ts ← ssa.verify.term_succs b.term (alloc.vec.Vec.new (ssa.BlockId × Usize))
      ssa.verify.block_succs_loop1 out' 0#usize ts) = ok out2
  rw [tsRun, bind_ok]
  exact copy

/-- **An instruction's edge from the placed row is a successor of the placed row.** -/
theorem FramePlacement.instr_edge_successor {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {k : Nat} {ins : ssa.SsaInstr} {target : ssa.BlockId}
    (found : site.original.instrs.val[k]? = some ins)
    (edge : ssa.verify.instr_edge ins = ok (some target)) :
    LiftReachability.Successor site.lifted.emitted.blocks site.current.val target.val := by
  obtain ⟨ts, tsRun, cap⟩ := site.term_cap
  exact instr_successor site.originalAt tsRun cap found edge


/-! ### The trampoline row on the lifter side -/

open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- **`FnLift.trampoline`.** It resolves the label's block (`target`: its number `id` and the edge
arguments into it, read in the calling state), and appends one fresh empty, parameterless row
ending in `Jump id args`, whose number it returns; nothing else changes. -/
theorem trampoline_shape {pre post : FnLift} {input : LiftInput} {lab : U32} {at' : Usize}
    {fail : ssa.BlockId} (run : FnLift.trampoline pre input lab at' = ok (.Ok fail, post))
    (fits : pre.blocks.val.length < 2 ^ 32) :
    ∃ (dest : Usize) (id : U32) (args : alloc.vec.Vec ssa.ValId),
      LiftHandlerAnalysis.LabelBlock pre lab dest ∧ pre.ssa_of.val[dest.val]? = some id ∧
      id ≠ BeamcCore.Lift.ssa.program.NONE ∧ FnLift.edge_args pre input dest none at' = ok (.Ok args) ∧
      fail.val = pre.blocks.val.length ∧ post = { pre with blocks := post.blocks } ∧
      ∃ row : ssa.SsaBlock, post.blocks.val = pre.blocks.val ++ [row] ∧ row.params.val = [] ∧
        row.instrs.val = [] ∧ row.term = .Jump id args := by
  unfold FnLift.trampoline at run
  obtain ⟨resolution, resolved, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases resolution with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok destination =>
    obtain ⟨id, args⟩ := destination
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨t, fresh⟩, added, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨⟨row, put⟩, updated, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    have same := Result.ok_injective run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨inside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
    unfold FnLift.new_block at added
    simp only [lift, bind_ok] at added
    obtain ⟨blocks, pushed, added⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp added
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective added)
    have rows := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have tVal : (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks)).val = pre.blocks.val.length := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa using fits)
    obtain ⟨dest, named, numbered, present, edge⟩ := LiftF0Rows.target_edge resolved
    have atEnd : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks))).val =
        pre.blocks.val.length := by rw [BeamcProofs.Ssa.cast_usize, tVal]
    refine ⟨dest, id, args, named, numbered, present, edge, tVal, rfl,
      { id := UScalar.cast .U32 (alloc.vec.Vec.len pre.blocks), params := alloc.vec.Vec.new ssa.ValId,
        instrs := alloc.vec.Vec.new ssa.SsaInstr, term := .Jump id args }, ?_, rfl, rfl, rfl⟩
    rw [alloc.vec.Vec.set_val_eq, atEnd, rowEq]
    simp only [rows, atEnd, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero, List.set_append_right _ _ (Nat.le_refl _), List.set_cons_zero]

/-- `FnLift.trampoline` adds a row. -/
theorem trampoline_rows_grow {pre post : FnLift} {input : LiftInput} {lab : U32} {at' : Usize}
    {fail : ssa.BlockId} (run : FnLift.trampoline pre input lab at' = ok (.Ok fail, post)) :
    pre.blocks.val.length < post.blocks.val.length := by
  unfold FnLift.trampoline at run
  obtain ⟨resolution, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases resolution with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok destination =>
    obtain ⟨id, args⟩ := destination
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨t, fresh⟩, added, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨⟨row, put⟩, updated, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    have same := Result.ok_injective run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ updated
    unfold FnLift.new_block at added
    simp only [lift, bind_ok] at added
    obtain ⟨blocks, pushed, added⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp added
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective added)
    have rows := BeamcProofs.Ssa.push_ok _ _ _ pushed
    simp [alloc.vec.Vec.set_val_eq, rows]

/-- `edge_args` reads only the register map and the block parameter registers. -/
theorem edge_args_congr {a b : FnLift} {input : LiftInput} {dest index : Usize}
    {args : alloc.vec.Vec ssa.ValId} (regs : a.regs = b.regs) (params : a.param_regs = b.param_regs)
    (run : FnLift.edge_args a input dest none index = ok (.Ok args)) :
    FnLift.edge_args b input dest none index = ok (.Ok args) := by
  unfold FnLift.edge_args at run ⊢
  rw [← regs, ← params]
  dsimp only at run ⊢
  obtain ⟨v, hv, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨o, ho, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  rw [hv, bind_ok, ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | some found => exact run

/-! ### The jump of a reachable row -/

/-- **The linked jump of any reachable row ending in `Jump`** (`stop_fetch_landing` at any reachable
emitted row): after the compacted row's header, the program holds the jump to the destination's
compacted block with the destination's parameters bound from the arguments. -/
theorem FramePlacement.row_jump_fetch {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Spec.FullMachine.Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {origin : Nat} {source : ssa.SsaBlock}
    (originAt : site.lifted.emitted.blocks.val[origin]? = some source)
    (originReached : LiftReachability.Reachable site.lifted.emitted.blocks origin)
    {id : U32} {arguments : alloc.vec.Vec ssa.ValId} (term : source.term = .Jump id arguments)
    {destination : ssa.SsaBlock} (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination)
    (destReached : LiftReachability.Reachable site.lifted.emitted.blocks id.val) :
    ∃ (dense dest : U32) (final moved : ssa.SsaBlock) (header : Bool),
      dense.val = LiftNumbering.reachableRank site.visited.val origin ∧
      site.fn.blocks.val[dense.val]? = some final ∧
      final.instrs.val = LiftCompaction.headerInstructions header moved.instrs.val ∧
      moved.instrs.val.length = source.instrs.val.length ∧
      final.params = source.params ∧ final.term = .Jump dest arguments ∧
      dest.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      program.fetch ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val + final.instrs.val.length⟩ =
        some (.reference (.control (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc site.fn site.base dest.val, (destination.params.val.zip arguments.val).map
            (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩
          ⟨CoreToFullSsa.blockPc site.fn site.base dest.val, (destination.params.val.zip arguments.val).map
            (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩))) := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, finalParams, finalTerm, instructions⟩ :=
    retained _ _ originAt originReached
  have inside := (List.getElem?_eq_some_iff.mp originAt).1
  have rankEq : dense.val = LiftNumbering.reachableRank site.visited.val origin := by
    rw [rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  obtain ⟨dest, movedDest, finalDest, headerDest, destId, destRank, remappedDest, finalDestRow, _, params, _,
    _⟩ := retained id.val destination destRow destReached
  have destInside := (List.getElem?_eq_some_iff.mp destRow).1
  have destRankEq : dest.val = LiftNumbering.reachableRank site.visited.val id.val := by
    rw [destRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have movedLen : moved.instrs.val.length = source.instrs.val.length :=
    (LiftLiteral.edge_remap_rows remapped.2.2.1).1
  have remappedTerm := remapped.2.2.2
  rw [term] at remappedTerm
  obtain ⟨newId, numbered, newTerm⟩ := LiftEdges.remap_jump remappedTerm
  rw [BeamcProofs.Ssa.deref_val, destId] at numbered
  obtain rfl := Option.some.inj numbered
  obtain ⟨entry, tail, entryAt, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located dense.val final row
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  have jumpTerm : final.term = .Jump dest arguments := finalTerm.trans newTerm
  rw [finalTerm, newTerm] at translated
  by_cases arity : destination.params.val.length = arguments.val.length
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params,
      arity] at translated
    obtain rfl := translated
    exact ⟨dense, _, final, moved, header, rankEq, row, instructions, movedLen, finalParams, jumpTerm, destRankEq,
      fetched⟩
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params,
      arity] at translated

/-- **The linked form of an instruction with an edge** (`fetch_data_instruction` for an instruction
that names a block, such as a primitive's fail target): compaction renumbers the edge to the
target's dense rank (`set_instr_edge`), and the program holds the renumbered instruction's lowering
at its position. -/
theorem FramePlacement.fetch_edge_instruction {core : ssa.SsaProgram} [ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Spec.FullMachine.Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {instruction : ssa.SsaInstr} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? = some instruction)
    {old : ssa.BlockId} {target : ssa.SsaBlock}
    (targetAt : site.lifted.emitted.blocks.val[old.val]? = some target)
    (targetReached : LiftReachability.Reachable site.lifted.emitted.blocks old.val) :
    ∃ (ids : alloc.vec.Vec U32) (updated : ssa.SsaInstr) (new : U32) (body : LiftSsaExt.Block),
      ssa.verify.set_instr_edge instruction ids.deref = ok updated ∧
      ids.val[old.val]? = some new ∧ new.val = LiftNumbering.reachableRank site.visited.val old.val ∧
      site.row.instrs.val[site.offset + i]? = some updated ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val updated
        (CoreToFullSsa.programLink core funIndex) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, runs⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, step⟩ := runs _ _ emitted
  obtain ⟨new, _, _, _, newAt, newRank, _⟩ := retained old.val target targetAt targetReached
  have targetInside := (List.getElem?_eq_some_iff.mp targetAt).1
  have newRankEq : new.val = LiftNumbering.reachableRank site.visited.val old.val := by
    rw [newRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + i + shift = site.offset + i := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨ids, updated, new, body, step, newAt, newRankEq, kept, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched

/-- Compaction renumbers a primitive's fail target and nothing else. -/
theorem set_instr_edge_prim {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {old : ssa.BlockId}
    {ids : Slice U32} {updated : ssa.SsaInstr} {new : U32}
    (step : ssa.verify.set_instr_edge (.Prim dsts op args (some old)) ids = ok updated)
    (newAt : ids.val[old.val]? = some new) :
    updated = .Prim dsts op args (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
  obtain ⟨found, indexed, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨hi, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
  obtain rfl := (Result.ok_injective step).symm
  have at' : ids.val[(UScalar.cast .Usize old).val]? = some new := by
    rw [BeamcProofs.Ssa.cast_usize]; exact newAt
  rw [List.getElem?_eq_getElem hi] at at'
  rw [Option.some.inj at']

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- **A primitive with an ordinary fail target lowers to the reference primitive** whose failure
continuation is the target block's PC, when the target takes no parameters and is not an exception
landing (`exceptionTarget … = none`). Shown for `get_map_elements`' `MapGetElements`. -/
theorem lower_map_get_elements {target : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {new : U32} {block : ssa.SsaBlock}
    (found : f.blocks.val[new.val]? = some block) (empty : block.params.val = [])
    (plain : LiftSsaExt.exceptionTarget f base new = none) :
    target.lowerInstr names f base entry (.Prim dsts .MapGetElements args (some new)) link =
      some (.reference (.prim ⟨.getMapElements, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base new.val)⟩)) := by
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases target <;> simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr,
    CoreToFullSsa.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain]

/-- Landing paths compose. -/
theorem LandingPrefixAt.trans {program : LiftSsaExt.Program} {first middle last : Spec.FullMachine.Frame}
    {m n : Nat} (head : LandingPrefixAt program first middle m) (tail : LandingPrefixAt program middle last n) :
    LandingPrefixAt program first last (m + n) := by
  induction head with
  | done => simpa using tail
  | check fetched _ ih => rw [Nat.add_right_comm]; exact .check fetched (ih tail)
  | safepoint fetched _ ih => rw [Nat.add_right_comm]; exact .safepoint fetched (ih tail)
  | jump fetched writes _ ih => rw [Nat.add_right_comm]; exact .jump fetched writes (ih tail)

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

private theorem u32_le_usize : U32.max ≤ Usize.max := by scalar_tac

/-- **The fail label's block is not a try landing**: its compacted row does not start, after the
reduction header, with `GetException`. (A fail label of a test or of a BIF never names a `try_case`
label in validated code; the linked lowering of a fail edge to an empty row jumping to a
`GetException` row is a try trampoline, `handlerAt`.) -/
def LabelNotTry {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    (destLabel : U32) : Prop :=
  ∀ (dest : Usize) (id : U32) (dense : U32) (row : ssa.SsaBlock),
    LiftHandlerAnalysis.LabelBlock site.state destLabel dest → site.state.ssa_of.val[dest.val]? = some id →
    dense.val = LiftNumbering.reachableRank site.visited.val id.val → site.fn.blocks.val[dense.val]? = some row →
    ∀ (d a : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr),
      LiftSsaExt.afterReductionHeader row.instrs.val ≠ .Prim d .GetException a none :: rest

/-- **`TRAMPOLINE-LANDING`**, for any destination whose recorded entry stack is the site's
(`stackFor`). A placed site strictly inside its block (an opcode that sets no handler;
BIF opcodes included) whose analysed effect lists `destLabel` resolves its fail label through
`FnLift.trampoline`, called from a state `pre` of its dispatch that has only read (same registers,
parameter registers, block numbers and label table as the site; rows and value types may grow).
When the dispatch leaves the cursor off the trampoline row and does not write it again (`closedRow`,
`away`), and the placed row transfers to it (`failEdge`, e.g. `instr_edge_successor` at the
primitive), the trampoline's compacted block, entered with any register file `regs` that agrees with
the target frame on the allocated values, runs its header and its jump, then the label block's
header, to the `PendingBlockLabel` at the label's source PC. `dense` is the trampoline's compacted
block, the PC the row's `some fail` lowers to. -/
theorem trampoline_landing_core (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {destLabel : U32}
    (stackFor : ∀ dest : Usize, LiftHandlerAnalysis.LabelBlock site.state destLabel dest →
      site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack))
    {pre post closed : FnLift} {skip : Usize}
    (preRegs : pre.regs = site.state.regs) (preParams : pre.param_regs = site.state.param_regs)
    (preNumbers : pre.ssa_of = site.state.ssa_of)
    (preLabels : pre.label_block = site.state.label_block)
    (preRows : site.state.blocks.val.length ≤ pre.blocks.val.length)
    {fail : ssa.BlockId}
    (run : FnLift.trampoline pre site.lifted.input destLabel site.bytecode = ok (.Ok fail, post))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed))
    (postRows : post.blocks.val.length ≤ closed.blocks.val.length)
    (closedRow : closed.blocks.val[fail.val]? = post.blocks.val[fail.val]?) (away : closed.cur ≠ some fail)
    (failEdge : LiftReachability.Successor site.lifted.emitted.blocks site.current.val fail.val)
    (regs : RegFile)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    ∃ (pc : Nat) (dense : U32) (landing : Frame) (count : Nat),
      site.context.pc destLabel.val = some pc ∧
      dense.val = LiftNumbering.reachableRank site.visited.val fail.val ∧
      (∃ row : ssa.SsaBlock, site.lifted.emitted.blocks.val[fail.val]? = some row ∧ row.params.val = []) ∧
      LiftReachability.Reachable site.lifted.emitted.blocks fail.val ∧
      (∃ row : ssa.SsaBlock, site.fn.blocks.val[dense.val]? = some row ∧ row.params.val = []) ∧
      (LabelNotTry site destLabel → LiftSsaExt.exceptionTarget site.fn site.base dense = none) ∧
      LiftMixed.LandingPrefixAt lifted
        { t with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩, regs }
        landing count ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ } landing := by
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  -- the emitted rows bound the rows of every state on the way
  have closedGrows := (LiftEmissionGrowth.lift_instr_grows dispatch).rows.length_le
  have finalRows : closed.blocks.val.length ≤ site.lifted.emitted.blocks.val.length := by
    obtain ⟨_, _, rest⟩ := site.lifted.emitsIn_successor site.emission site.active sourceStop
      (show site.bytecode < stop from inside) dispatch
    obtain ⟨_, _, blockOut, _, _, _, _, _, suffix, _, _, remaining, last⟩ := rest
    have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans (LiftEmissionGrowth.block_finish_grows last)
    have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
    have := grown.rows.length_le
    dsimp only at tail this
    omega
  -- the trampoline row
  obtain ⟨dest, id, args, namedPre, numberedPre, present, edgePre, failVal, _, row, postRows, rowParams,
    rowInstrs, rowTerm⟩ := LiftMixed.trampoline_shape run
      (by have := LiftMixed.trampoline_rows_grow run; omega)
  have postAt : post.blocks.val[fail.val]? = some row := by
    rw [postRows, failVal, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have startRows : site.lifted.start.blocks.val.length ≤ site.state.blocks.val.length := by
    obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := site.emission
    obtain ⟨_, _, _, sameRows⟩ := LiftClosedRows.block_start_cursor started
    have prefixRows := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
    have walked := (LiftEmissionGrowth.emission_steps_grow before).rows.length_le
    dsimp only at prefixRows walked
    rw [sameRows] at walked
    omega
  have emittedT : site.lifted.emitted.blocks.val[fail.val]? = some row := by
    rw [LiftClosedRows.row_final site.lifted site.emission (.inr (by omega)) site.active sourceStop
      (show site.bytecode < stop from inside) dispatch away
      (List.getElem?_eq_some_iff.mp (closedRow.trans postAt)).1
      (by omega), closedRow, postAt]
  -- the label's block, from the site's tables
  have labelSame : pre.label_block = site.state.label_block := preLabels
  have named : LiftHandlerAnalysis.LabelBlock site.state destLabel dest := by
    obtain ⟨number, at_, ne, eq⟩ := namedPre
    exact ⟨number, labelSame ▸ at_, ne, eq⟩
  have numbered : site.state.ssa_of.val[dest.val]? = some id := by rw [← preNumbers]; exact numberedPre
  have edge := LiftMixed.edge_args_congr preRegs preParams edgePre
  -- reachability: the trampoline through the fail edge, the label block through its jump
  have reachedT : LiftReachability.Reachable site.lifted.emitted.blocks fail.val := .edge site.reachable failEdge
  have reachedL : LiftReachability.Reachable site.lifted.emitted.blocks id.val :=
    .edge reachedT (LiftMixed.jump_successor emittedT rowTerm (by
      rw [rowInstrs]
      have hum := u32_le_usize
      have noneVal := BeamcProofs.Ssa.none_val
      have failIn := (List.getElem?_eq_some_iff.mp emittedT).1
      simp only [List.filter_nil, List.length_nil, Nat.zero_add]
      omega))
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  have arity : ∀ destination : ssa.SsaBlock, site.lifted.emitted.blocks.val[id.val]? = some destination →
      destination.params.val.length = args.val.length := fun destination destRow =>
    site.row_edge_arity setting.links located emittedT reachedT (k := 0) (by rw [rowTerm]; rfl) reachedL destRow
  -- the label's stack and source PC
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨p, ins, pc, startAt, code, op, pcAt, nextAt, resolved⟩ := label_pc setting site named width
  have stackAt := stackFor dest named
  obtain ⟨destination, final, dense, writes, destRow, _, rankEq, finalRow, finalParams, _, readOk, header,
    pending⟩ := edge_label_reached_core argsRead setting site numbered present edge reachedL arity stackAt startAt
      code op pcAt nextAt regs kept
  -- the trampoline's compacted block: its header, then its jump
  obtain ⟨denseT, destD, finalT, movedT, headerT, rankT, rowT, instrsT, movedLenT, paramsT, termT, rankD, jumpAt⟩ :=
    site.row_jump_fetch setting.links located fits emittedT reachedT rowTerm destRow reachedL
  have destDEq : destD = dense := UScalar.eq_of_val_eq (by rw [rankD, rankEq])
  rw [destDEq] at jumpAt
  let frame0 : Frame :=
    { t with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base denseT.val⟩, regs := regs }
  have headT := LiftMixed.header_landing setting.links site.lifted.installed located rowT instrsT movedLenT
    frame0 rfl
  rw [rowInstrs, List.length_nil, Nat.sub_zero] at headT
  let frameJ : Frame :=
    { frame0 with point := ⟨site.fn.mod_atom.val,
      CoreToFullSsa.blockPc site.fn site.base denseT.val + finalT.instrs.val.length⟩ }
  have headL := header
    { frameJ with
      point := { frameJ.point with pc := CoreToFullSsa.blockPc site.fn site.base dense.val }
      regs := writes.foldl (fun regs (slot, value) => regs.write slot value) frameJ.regs } rfl
  have jumpPath := LiftMixed.LandingPrefixAt.jump (frame := frameJ) jumpAt readOk headL
  have movedEmpty : movedT.instrs.val = [] := by
    rw [rowInstrs] at movedLenT
    exact List.eq_nil_of_length_eq_zero movedLenT
  have plain : LabelNotTry site destLabel → LiftSsaExt.exceptionTarget site.fn site.base denseT = none := by
    intro notTry
    have headerEmpty : LiftSsaExt.afterReductionHeader finalT.instrs.val = [] := by
      rw [instrsT, movedEmpty]
      cases headerT <;> rfl
    have labelRow := notTry dest id dense final named numbered rankEq finalRow
    simp only [LiftSsaExt.exceptionTarget, LiftSsaExt.handlerAt, Option.bind_eq_bind, Option.pure_def, rowT,
      Option.bind_some, headerEmpty, termT, destDEq, finalRow]
    first
      | rfl
      | (split
         · rename_i d a rest h; exact absurd h (labelRow d a rest)
         · rfl)
  exact ⟨pc, denseT, _, _, resolved, rankT, ⟨row, emittedT, rowParams⟩, reachedT,
    ⟨finalT, rowT, by rw [paramsT]; exact rowParams⟩, plain,
    LiftMixed.LandingPrefixAt.trans headT jumpPath, pending⟩

/-- **`TRAMPOLINE-LANDING`.** A placed site strictly inside its block (an opcode that sets no handler;
BIF opcodes included) whose analysed effect lists `destLabel` resolves its fail label through
`FnLift.trampoline`, called from a state `pre` of its dispatch that has only read (same registers,
parameter registers, block numbers and label table as the site; rows and value types may grow).
When the dispatch leaves the cursor off the trampoline row and does not write it again (`closedRow`,
`away`), and the placed row transfers to it (`failEdge`, e.g. `instr_edge_successor` at the
primitive), the trampoline's compacted block, entered with any register file `regs` that agrees with
the target frame on the allocated values, runs its header and its jump, then the label block's
header, to the `PendingBlockLabel` at the label's source PC. `dense` is the trampoline's compacted
block, the PC the row's `some fail` lowers to. -/
theorem trampoline_landing (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beamc_core.beam.BeamInstr}
    (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (siteOther : LiftEffectFields.handlerOpcode siteIns.opcode = false)
    {destLabel : U32}
    (listedFinal : ∀ e' : BeamcCore.Lift.ssa.lift.Eff,
      FnLift.eff site.state site.bytecode = ok e' → destLabel ∈ e'.edges.val)
    {pre post closed : FnLift} {skip : Usize}
    (preRegs : pre.regs = site.state.regs) (preParams : pre.param_regs = site.state.param_regs)
    (preNumbers : pre.ssa_of = site.state.ssa_of)
    (preLabels : pre.label_block = site.state.label_block)
    (preRows : site.state.blocks.val.length ≤ pre.blocks.val.length)
    {fail : ssa.BlockId}
    (run : FnLift.trampoline pre site.lifted.input destLabel site.bytecode = ok (.Ok fail, post))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, closed))
    (postRows : post.blocks.val.length ≤ closed.blocks.val.length)
    (closedRow : closed.blocks.val[fail.val]? = post.blocks.val[fail.val]?) (away : closed.cur ≠ some fail)
    (failEdge : LiftReachability.Successor site.lifted.emitted.blocks site.current.val fail.val)
    (regs : RegFile)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    ∃ (pc : Nat) (dense : U32) (landing : Frame) (count : Nat),
      site.context.pc destLabel.val = some pc ∧
      dense.val = LiftNumbering.reachableRank site.visited.val fail.val ∧
      (∃ row : ssa.SsaBlock, site.lifted.emitted.blocks.val[fail.val]? = some row ∧ row.params.val = []) ∧
      LiftReachability.Reachable site.lifted.emitted.blocks fail.val ∧
      (∃ row : ssa.SsaBlock, site.fn.blocks.val[dense.val]? = some row ∧ row.params.val = []) ∧
      (LabelNotTry site destLabel → LiftSsaExt.exceptionTarget site.fn site.base dense = none) ∧
      LiftMixed.LandingPrefixAt lifted
        { t with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩, regs }
        landing count ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ } landing := by
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  exact trampoline_landing_core argsRead setting codeFits site sourceStop inside
    (fun _ named => effect_edge_stack_final site width entered sourceStop inside siteRead siteOther listedFinal named)
    preRegs preParams preNumbers preLabels preRows run dispatch postRows closedRow away failEdge regs kept

end BeamcProofs.Top.LiftHopGeneric
