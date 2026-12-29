import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScope
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeActivation

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open BeamcProofs.Ssa (edgeOf termTargets bind_eq_ok)
open CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

private theorem substitution_exit {aliases : Slice ssa.ValId} {old new : ssa.SsaInstr}
    (rewrote : opt.ir.instr_subst_uses old aliases = ok new) : edgeOf new = edgeOf old :=
  Result.ok_injective (by
    simpa only [show ∀ op, opt.ir.instr_side_exit op = ok (edgeOf op) from fun op => by cases op <;> rfl]
      using (production_operand_substitution_frame rewrote).1)

/-- An actual Peephole chunk can keep an original failure edge but cannot
introduce a side exit. Prefix constants and expanded raw arithmetic fall through. -/
theorem PeepholeChunkAt.side_exit {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {instruction emitted : ssa.SsaInstr}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (member : emitted ∈ chunk) (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    edgeOf emitted = none ∨ edgeOf emitted = edgeOf instruction := by
  obtain ⟨original, cursor, after, found, visited, ran, previous, output⟩ := site.origin
  cases Option.some.inj (found.symm.trans atInstruction)
  have nonempty : chunk ≠ [] := fun empty => List.not_mem_nil (empty ▸ member)
  have constant {constants : List (ssa.ValId × I64)}
      (found : emitted ∈ constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)) :
      edgeOf emitted = none := by
    obtain ⟨⟨id, n⟩, _, same⟩ := List.mem_map.mp found
    exact same ▸ rfl
  rcases peephole_chunk_shape ran (previous.symm ▸ output) nonempty with
    ⟨constants, last, shape, finalOpcode⟩ | ⟨op, dst, lhs, rhs, temporary, remap, last⟩ |
    ⟨first, hsub, dsts, args, nargs, vi1, vi2, rc, exit, bits, recip, rfl, _, _, _, _, _, hchunk, _⟩
  · rcases List.mem_append.mp (shape ▸ member) with leadingCode | terminal
    · exact .inl (constant leadingCode)
    · cases List.mem_singleton.mp terminal
      rcases finalOpcode with unchanged | converted | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact .inr (substitution_exit unchanged)
      · left
        cases emitted <;> first | rfl | contradiction
      · exact .inl rfl
      · exact .inl rfl
  · obtain ⟨left, right, sourceShape⟩ := arithmetic_source_of_substitution remap
    obtain ⟨_, constants, rawLeft, rawRight, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ :=
      site.expanded_arithmetic entry rowAt (sourceShape ▸ atInstruction) last fits
    left
    rcases List.mem_append.mp (shape ▸ member) with leadingCode | terminal
    · exact constant leadingCode
    · have resolved : emitted = arithmeticInstruction op temporary rawLeft rawRight ∨
          emitted = .BoxI64 dst temporary := by simpa using terminal
      rcases resolved with rfl | rfl
      · cases op <;> rfl
      · rfl
  · rw [hchunk] at member
    rcases (by simpa using member : emitted = _ ∨ emitted = _) with rfl | rfl
    · exact .inl rfl
    · have h := substitution_exit hsub
      exact .inr (by simpa [edgeOf] using h)

/-- Recover an original instruction and exact chunk offset from the
position of a final target instruction. -/
theorem PeepholeCoordinates.source_instruction_at (coordinates : PeepholeCoordinates run)
    {row : Nat} {original updated : ssa.SsaBlock} {targetColumn : Nat} {opcode : ssa.SsaInstr}
    (sourceAt : run.original.blocks.val[row]? = some original)
    (targetAt : run.updated.blocks.val[row]? = some updated)
    (atTarget : updated.instrs.val[targetColumn]? = some opcode) :
    ∃ sourceColumn offset chunk originalOpcode staged,
      original.instrs.val[sourceColumn]? = some originalOpcode ∧
      (coordinates.chunks row)[sourceColumn]? = some chunk ∧ chunk[offset]? = some staged ∧
      targetColumn = coordinates.column row sourceColumn + offset ∧
      opt.ir.instr_subst_uses staged run.resolved = ok opcode := by
  have geometry := coordinates.row sourceAt
  obtain ⟨staged, actual, _, found, flattened, rewrites⟩ := geometry.code
  cases Option.some.inj (found.symm.trans targetAt)
  have inCode := (List.getElem?_eq_some_iff.mp atTarget).1
  rw [rewrites.code.1] at inCode
  let emitted := staged.instrs.val[targetColumn]
  have emittedAt : staged.instrs.val[targetColumn]? = some emitted := List.getElem?_eq_getElem inCode
  obtain ⟨actual, atActual, remap⟩ := rewrites.code.2 targetColumn emitted emittedAt
  cases Option.some.inj (atActual.symm.trans atTarget)
  rw [flattened] at emittedAt
  obtain ⟨column, chunk, offset, atChunk, inChunk, exactPosition⟩ := emitted_chunk_at emittedAt
  have columnInside := (List.getElem?_eq_some_iff.mp atChunk).1
  rw [geometry.sourceWidth] at columnInside
  exact ⟨column, offset, chunk, original.instrs.val[column], emitted,
    List.getElem?_eq_getElem columnInside, atChunk, inChunk, exactPosition, remap⟩

/-- A surviving failure edge in the final target comes from the source
instruction whose production chunk contains it. -/
theorem PeepholeCoordinates.source_side_exit (coordinates : PeepholeCoordinates run)
    {row destination : U32} {original updated : ssa.SsaBlock} {targetColumn : Nat} {opcode : ssa.SsaInstr}
    (sourceAt : run.original.blocks.val[row.val]? = some original)
    (targetAt : run.updated.blocks.val[row.val]? = some updated)
    (atTarget : updated.instrs.val[targetColumn]? = some opcode)
    (side : edgeOf opcode = some destination)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ sourceColumn offset chunk instruction,
      original.instrs.val[sourceColumn]? = some instruction ∧
      (coordinates.chunks row.val)[sourceColumn]? = some chunk ∧
      targetColumn = coordinates.column row.val sourceColumn + offset ∧
      offset < chunk.length ∧ edgeOf instruction = some destination := by
  obtain ⟨column, offset, chunk, instruction, staged, atSource, atChunk, atOffset, position, remap⟩ :=
    coordinates.source_instruction_at sourceAt targetAt atTarget
  rw [substitution_exit remap] at side
  refine ⟨column, offset, chunk, instruction, atSource, atChunk, position,
    (List.getElem?_eq_some_iff.mp atOffset).1, ?_⟩
  by_cases visited : row ∈ run.cfg.rpo.val
  · obtain ⟨start, entry, sites⟩ := (coordinates.row sourceAt).visited row rfl visited
    have kept := (sites atChunk).side_exit entry sourceAt atSource (List.mem_of_getElem? atOffset) fits
    rcases kept with disappeared | exactEdge
    · rw [disappeared] at side
      cases side
    · exact exactEdge.symm.trans side
  · have identical := (coordinates.row sourceAt).unvisited (fun id equal reachable =>
      visited ((UScalar.eq_of_val_eq equal : id = row) ▸ reachable))
    rw [identical, List.getElem?_map, atSource, Option.map_some] at atChunk
    cases Option.some.inj atChunk
    have equal := List.mem_singleton.mp (List.mem_of_getElem? atOffset)
    exact equal ▸ side

private def SupportedTermTargets : ssa.SsaTerm → Prop
  | .Switch .. => False
  | _ => True

private theorem term_substitution_targets {old new : ssa.SsaTerm} {aliases : Slice ssa.ValId}
    (supported : SupportedTermTargets old) (rewrote : opt.ir.term_subst_uses old aliases = ok new) :
    SupportedTermTargets new ∧ termTargets new = termTargets old := by
  cases old
  case Switch => cases supported
  all_goals
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrote
    repeat' first
      | obtain ⟨_, _, rewrote⟩ := rewrote
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at rewrote
        rw [bind_eq_ok] at rewrote
    cases Result.ok_injective rewrote
    exact ⟨trivial, rfl⟩

theorem LinkedPeephole.terminator_targets (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {original updated : ssa.SsaBlock}
    (sourceAt : run.original.blocks.val[row.val]? = some original)
    (targetAt : run.updated.blocks.val[row.val]? = some updated) :
    termTargets updated.term = termTargets original.term := by
  obtain ⟨staged, actual, atStage, found, _, rewritten⟩ := (coordinates.row sourceAt).code
  cases Option.some.inj (found.symm.trans targetAt)
  obtain ⟨old, loaded, lowered⟩ := linked.original.terminator_at sourceAt
  have supported : SupportedTermTargets original.term := by
    cases term : original.term <;> try trivial
    rw [term] at lowered
    cases lowered
  rcases run.staged_terminator sourceAt atStage with same | ⟨_, _, scanned⟩
  · exact (term_substitution_targets (same.symm ▸ supported) rewritten.term).2.trans (congrArg termTargets same)
  · obtain ⟨first, targets⟩ := term_substitution_targets supported scanned
    exact (term_substitution_targets first rewritten.term).2.trans targets

theorem PeepholeCoordinates.column_monotone (coordinates : PeepholeCoordinates run) (row : Nat) :
    Monotone (coordinates.column row) := by
  intro first last ordered
  obtain ⟨remaining, parts⟩ := List.take_prefix_take_left (l := coordinates.chunks row) ordered
  unfold PeepholeCoordinates.column
  rw [← parts, List.flatten_append, List.length_append]
  omega

/-- The original column after processing all complete chunks to the
left of a target PC. Zero-width chunks are still source instructions. -/
inductive PeepholeFloor (coordinates : PeepholeCoordinates run) (row : Nat) : Nat → Nat → Prop
  | entry : PeepholeFloor coordinates row 0 0
  | inside {column offset : Nat} {chunk : List ssa.SsaInstr} :
      (coordinates.chunks row)[column]? = some chunk →
      0 < offset → offset < chunk.length →
      PeepholeFloor coordinates row (coordinates.column row column + offset) column
  | finished {column : Nat} {chunk : List ssa.SsaInstr} :
      (coordinates.chunks row)[column]? = some chunk → 0 < chunk.length →
      PeepholeFloor coordinates row (coordinates.column row column + chunk.length) (column + 1)

theorem PeepholeCoordinates.floor_exists (coordinates : PeepholeCoordinates run)
    {row : Nat} {original updated : ssa.SsaBlock} {targetColumn : Nat}
    (sourceAt : run.original.blocks.val[row]? = some original)
    (targetAt : run.updated.blocks.val[row]? = some updated)
    (inside : targetColumn ≤ updated.instrs.val.length) :
    ∃ sourceColumn, sourceColumn ≤ original.instrs.val.length ∧
      PeepholeFloor coordinates row targetColumn sourceColumn := by
  cases targetColumn with
  | zero => exact ⟨0, Nat.zero_le _, .entry⟩
  | succ prev =>
    let previous := updated.instrs.val[prev]
    have atPrevious : updated.instrs.val[prev]? = some previous := List.getElem?_eq_getElem inside
    obtain ⟨column, offset, chunk, opcode, staged, atOpcode, atChunk, sub, exactPosition, _⟩ :=
      coordinates.source_instruction_at sourceAt targetAt atPrevious
    have sourceInside := (List.getElem?_eq_some_iff.mp atOpcode).1
    have inChunk := (List.getElem?_eq_some_iff.mp sub).1
    rcases Nat.eq_or_lt_of_le inChunk with last | interior
    · refine ⟨column + 1, sourceInside, ?_⟩
      change offset + 1 = chunk.length at last
      rw [exactPosition, Nat.add_assoc, last]
      exact .finished atChunk (by omega)
    · refine ⟨column, sourceInside.le, ?_⟩
      rw [exactPosition, Nat.add_assoc]
      exact .inside atChunk (Nat.succ_pos _) interior

/-- At a coordinate that starts or ends a source chunk, any columns
between the floor and the given column contain only erased code. -/
theorem PeepholeFloor.before_boundary {row targetColumn floor boundary : Nat}
    (prior : PeepholeFloor coordinates row targetColumn floor)
    (address : coordinates.column row boundary = targetColumn) :
    floor ≤ boundary ∧ coordinates.column row floor = targetColumn := by
  have order := coordinates.column_monotone row
  cases prior with
  | entry => exact ⟨Nat.zero_le _, rfl⟩
  | @inside _ offset chunk oldAt positive interior =>
    exfalso
    by_cases before : boundary ≤ floor
    · have earlier := order before
      omega
    · have later := order (show floor + 1 ≤ boundary by omega)
      rw [coordinates.column_next oldAt] at later
      omega
  | @finished old chunk oldAt positive =>
    constructor
    · by_contra lower
      have earlier := order (show boundary ≤ old by omega)
      omega
    · exact coordinates.column_next oldAt

/-- The floor at an emitted opcode is either inside its chunk or before
a sequence of erased original instructions leading to its start. -/
theorem PeepholeFloor.before_opcode {row floor column offset : Nat} {chunk : List ssa.SsaInstr}
    (prior : PeepholeFloor coordinates row (coordinates.column row column + offset) floor)
    (atChunk : (coordinates.chunks row)[column]? = some chunk)
    (interior : offset < chunk.length) :
    floor = column ∨ floor < column ∧
      coordinates.column row floor = coordinates.column row column + offset ∧ offset = 0 := by
  have order := coordinates.column_monotone row
  generalize addressEq : coordinates.column row column + offset = address at prior
  cases prior with
  | entry =>
    by_cases first : column = 0
    · exact .inl first.symm
    · exact .inr ⟨Nat.pos_of_ne_zero first, rfl, by omega⟩
  | @inside _ previous chunkOld oldAt positive within =>
    left
    rcases Nat.lt_trichotomy floor column with before | same | after
    · have separate := order (show floor + 1 ≤ column from before)
      rw [coordinates.column_next oldAt] at separate
      omega
    · exact same
    · have separate := order (show column + 1 ≤ floor from after)
      rw [coordinates.column_next atChunk] at separate
      omega
  | @finished old chunkOld oldAt positive =>
    have earlier : old < column := by
      rcases Nat.lt_trichotomy old column with before | same | after
      · exact before
      · subst old
        cases Option.some.inj (atChunk.symm.trans oldAt)
        omega
      · have separate := order (show column + 1 ≤ old from after)
        rw [coordinates.column_next atChunk] at separate
        omega
    have floorAt := coordinates.column_next oldAt
    have orderAt := order (show old + 1 ≤ column from earlier)
    have noOffset : offset = 0 := by omega
    rcases Nat.eq_or_lt_of_le earlier with same | before
    · exact .inl same
    · exact .inr ⟨before, floorAt, noOffset⟩

private theorem reference_row_interval {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {row : U32} {block : ssa.SsaBlock}
    (rowAt : f.blocks.val[row.val]? = some block)
    {left right excluded : Nat} (ordered : left ≤ right) (inside : right ≤ block.instrs.val.length)
    (avoid : ∀ column, left < column → column ≤ right → blockPc f base row.val + column ≠ excluded) :
    PathAvoids (CfgSuccessor code.cfg) excluded (blockPc f base row.val + left) (blockPc f base row.val + right) := by
  induction right with
  | zero =>
    have equal : left = 0 := Nat.eq_zero_of_le_zero ordered
    rw [equal]
    exact .refl
  | succ last ih =>
    rcases Nat.eq_or_lt_of_le ordered with rfl | earlier
    · exact .refl
    · exact (ih (Nat.le_of_lt_succ earlier) (Nat.le_of_succ_le inside)
          (fun i lo hi => avoid i lo (hi.trans (Nat.le_succ _)))).tail
        ⟨reference_fallthrough code rowAt inside, avoid (last + 1) earlier (Nat.le_refl _)⟩

private theorem reference_side_successor {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {row destination : U32} {block : ssa.SsaBlock}
    {column : Nat} {instruction : ssa.SsaInstr}
    (rowAt : f.blocks.val[row.val]? = some block)
    (atSource : block.instrs.val[column]? = some instruction)
    (side : edgeOf instruction = some destination) :
    CfgSuccessor code.cfg (blockPc f base row.val + column) (blockPc f base destination.val) := by
  obtain ⟨actual, loaded, compiled⟩ := code.instruction_at rowAt atSource
  have edges := lowered_instruction_cfg_edges (pc := blockPc f base row.val + column) compiled
  refine ⟨[], ?_⟩
  simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, loaded]
  cases actual <;> exact edges.2 destination side

private theorem reference_term_successor {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {row destination : U32} {block : ssa.SsaBlock}
    (rowAt : f.blocks.val[row.val]? = some block) (arm : destination ∈ termTargets block.term) :
    CfgSuccessor code.cfg (blockPc f base row.val + block.instrs.val.length) (blockPc f base destination.val) := by
  obtain ⟨actual, loaded, compiled⟩ := code.terminator_at rowAt
  obtain ⟨writes, taken⟩ := lowered_terminator_cfg_edge
    (pc := blockPc f base row.val + block.instrs.val.length) compiled arm
  exact ⟨writes, by simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, loaded] using taken⟩

/-- Inside a zero-emission interval all intervening source PCs map to
the same target PC, so the entire interval preserves path avoidance. -/
private theorem LinkedPeephole.skip_before_address
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {original : ssa.SsaBlock} {left right excluded targetColumn : Nat}
    (rowAt : run.original.blocks.val[row.val]? = some original)
    (inside : right ≤ original.instrs.val.length) (ordered : left ≤ right)
    (leftAt : coordinates.column row.val left = targetColumn)
    (rightAt : coordinates.column row.val right = targetColumn)
    (available : blockPc run.updated run.replacement.referenceBase row.val + targetColumn ≠
      coordinates.layout run.original.mod_atom.val excluded) :
    PathAvoids (CfgSuccessor linked.original.cfg) excluded
      (blockPc run.original run.replacement.referenceBase row.val + left)
      (blockPc run.original run.replacement.referenceBase row.val + right) := by
  apply reference_row_interval linked.original rowAt ordered inside
  intro column lower upper impossible
  have lowerAddress := coordinates.column_monotone row.val lower.le
  have upperAddress := coordinates.column_monotone row.val upper
  rw [leftAt] at lowerAddress
  rw [rightAt] at upperAddress
  have same := Nat.le_antisymm upperAddress lowerAddress
  have mapped := coordinates.address rowAt (upper.trans inside)
  rw [impossible, same] at mapped
  exact available mapped.symm

private theorem PeepholeFloor.skip_to_opcode
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {block : ssa.SsaBlock} {left column offset excluded : Nat} {chunk : List ssa.SsaInstr}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (floor : PeepholeFloor coordinates row.val (coordinates.column row.val column + offset) left)
    (piece : (coordinates.chunks row.val)[column]? = some chunk) (interior : offset < chunk.length)
    (available : blockPc run.updated run.replacement.referenceBase row.val +
      (coordinates.column row.val column + offset) ≠ coordinates.layout run.original.mod_atom.val excluded) :
    PathAvoids (CfgSuccessor linked.original.cfg) excluded
      (blockPc run.original run.replacement.referenceBase row.val + left)
      (blockPc run.original run.replacement.referenceBase row.val + column) := by
  rcases floor.before_opcode piece interior with rfl | ⟨earlier, same, zero⟩
  · exact .refl
  · have inside := (List.getElem?_eq_some_iff.mp piece).1
    rw [(coordinates.row rowAt).sourceWidth] at inside
    rw [zero, Nat.add_zero] at same available
    exact linked.skip_before_address rowAt inside.le earlier.le same rfl available

private theorem LinkedPeephole.original_row
    (_linked : LinkedPeephole run coordinates source target external)
    (position : Licm.SourcePoint run.updated) : ∃ original, run.original.blocks.val[position.row.val]? = some original := by
  have fits := (List.getElem?_eq_some_iff.mp position.atRow).1
  rw [run.function_frame.2.2.1] at fits
  exact ⟨run.original.blocks.val[position.row.val], List.getElem?_eq_getElem fits⟩

private structure PeepholePathFloor (linked : LinkedPeephole run coordinates source target external)
    (excluded targetPc : Nat) where
  sourcePosition : Licm.SourcePoint run.original
  targetPosition : Licm.SourcePoint run.updated
  address : targetPosition.pc run.replacement.referenceBase = targetPc
  row : targetPosition.row = sourcePosition.row
  floor : PeepholeFloor coordinates sourcePosition.row.val targetPosition.column sourcePosition.column
  route : PathAvoids (CfgSuccessor linked.original.cfg) excluded run.replacement.referenceBase
    (sourcePosition.pc run.replacement.referenceBase)

private theorem reference_avoid_end {α : Type} {edge : α → α → Prop} {excluded start finish : α}
    (path : PathAvoids edge excluded start finish) (entry : start ≠ excluded) : finish ≠ excluded := by
  cases path with
  | refl => exact entry
  | tail _ next => exact next.2

/-- A target path avoiding the image of an original reference position
projects to a source path that avoids that original position. The floor
delays the source instruction until its entire emitted chunk has run. -/
private theorem LinkedPeephole.project_avoiding_path
    (linked : LinkedPeephole run coordinates source target external)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) {excluded targetPc : Nat}
    (entry : run.replacement.referenceBase ≠ coordinates.layout run.original.mod_atom.val excluded)
    (path : PathAvoids (CfgSuccessor linked.updated.cfg)
      (coordinates.layout run.original.mod_atom.val excluded) run.replacement.referenceBase targetPc) :
    Nonempty (PeepholePathFloor linked excluded targetPc) := by
  let base := run.replacement.referenceBase
  induction path with
  | refl =>
    have sourceEntry : run.original.blocks.val[0]? = some linked.original.entry := by
      simpa only [List.head?_eq_getElem?] using linked.original.entryRead
    have targetEntry : run.updated.blocks.val[0]? = some linked.updated.entry := by
      simpa only [List.head?_eq_getElem?] using linked.updated.entryRead
    exact ⟨⟨⟨0#u32, linked.original.entry, sourceEntry, 0, Nat.zero_le _⟩,
      ⟨0#u32, linked.updated.entry, targetEntry, 0, Nat.zero_le _⟩, rfl, rfl, .entry, .refl⟩⟩
  | @tail old next prior step ih =>
    obtain ⟨before⟩ := ih
    obtain ⟨writes, moves⟩ := step.1
    have oldAvailable := reference_avoid_end prior entry
    have priorAddress := before.address
    rw [← priorAddress] at moves
    obtain ⟨after, atAddress, transfer⟩ := Licm.ReferenceFunctionCode.source_transfer
      linked.updated before.targetPosition moves
    have targetRow : run.updated.blocks.val[before.sourcePosition.row.val]? = some before.targetPosition.block :=
      before.row ▸ before.targetPosition.atRow
    have approach {opcode : ssa.SsaInstr}
        (loaded : before.targetPosition.block.instrs.val[before.targetPosition.column]? = some opcode) :
        ∃ column offset chunk original,
          before.sourcePosition.block.instrs.val[column]? = some original ∧
          (coordinates.chunks before.sourcePosition.row.val)[column]? = some chunk ∧
          before.targetPosition.column = coordinates.column before.sourcePosition.row.val column + offset ∧
          offset < chunk.length ∧
          PathAvoids (CfgSuccessor linked.original.cfg) excluded base
            (blockPc run.original base before.sourcePosition.row.val + column) := by
      obtain ⟨column, offset, chunk, original, staged, atOriginal, piece, sub, actualColumn, _⟩ :=
        coordinates.source_instruction_at before.sourcePosition.atRow targetRow loaded
      have offsetAt := (List.getElem?_eq_some_iff.mp sub).1
      have atOld : blockPc run.updated base before.sourcePosition.row.val +
          (coordinates.column before.sourcePosition.row.val column + offset) = old := by
        rw [← actualColumn, ← before.row]
        exact priorAddress
      have safe := before.floor
      rw [actualColumn] at safe
      exact ⟨column, offset, chunk, original, atOriginal, piece, actualColumn, offsetAt,
        before.route.trans (safe.skip_to_opcode linked before.sourcePosition.atRow piece offsetAt (atOld.symm ▸ oldAvailable))⟩
    rcases transfer with ⟨sameRow, follows, opcode, loaded, _⟩ |
      ⟨entered, _, opcode, loaded, side, _⟩ | ⟨entered, terminal, arm, _⟩
    · obtain ⟨column, offset, chunk, original, atOriginal, piece, actualColumn, inside, route⟩ :=
        approach loaded
      have sourceInside := (List.getElem?_eq_some_iff.mp atOriginal).1
      rcases Nat.eq_or_lt_of_le inside with finished | interior
      · let position : Licm.SourcePoint run.original :=
          ⟨before.sourcePosition.row, before.sourcePosition.block, before.sourcePosition.atRow, column + 1, sourceInside⟩
        have afterOffset : after.column = coordinates.column before.sourcePosition.row.val column + chunk.length := by
          rw [follows, actualColumn, Nat.add_assoc]
          exact congrArg (coordinates.column before.sourcePosition.row.val column + ·) finished
        have nextCompared := coordinates.address before.sourcePosition.atRow sourceInside
        rw [coordinates.column_next piece, ← afterOffset] at nextCompared
        have mapsToNext : coordinates.layout run.original.mod_atom.val (position.pc base) = next := by
          change coordinates.layout run.original.mod_atom.val
            (blockPc run.original base before.sourcePosition.row.val + column.succ) = next
          rw [nextCompared, ← before.row, ← sameRow]
          exact atAddress
        have available : position.pc base ≠ excluded := fun same => step.2 (same ▸ mapsToNext.symm)
        exact ⟨⟨position, after, atAddress, sameRow.trans before.row, afterOffset.symm ▸ .finished piece (by omega),
          route.tail ⟨reference_fallthrough linked.original before.sourcePosition.atRow sourceInside, available⟩⟩⟩
      · let position : Licm.SourcePoint run.original :=
          ⟨before.sourcePosition.row, before.sourcePosition.block, before.sourcePosition.atRow, column, sourceInside.le⟩
        have afterOffset : after.column = coordinates.column before.sourcePosition.row.val column + (offset + 1) := by
          rw [follows, actualColumn, Nat.add_assoc]
        exact ⟨⟨position, after, atAddress, sameRow.trans before.row,
          afterOffset.symm ▸ .inside piece (Nat.succ_pos _) interior, route⟩⟩
    · obtain ⟨column, offset, chunk, instruction, atSource, atChunk, actualColumn, inside, exactExit⟩ :=
        coordinates.source_side_exit before.sourcePosition.atRow targetRow loaded side fits
      have originalInside := (List.getElem?_eq_some_iff.mp atSource).1
      have linkedOld : blockPc run.updated base before.sourcePosition.row.val +
          (coordinates.column before.sourcePosition.row.val column + offset) = old := by
        rw [← actualColumn, ← before.row]
        exact priorAddress
      have atFloor := before.floor
      rw [actualColumn] at atFloor
      have passes := atFloor.skip_to_opcode linked before.sourcePosition.atRow atChunk inside (linkedOld.symm ▸ oldAvailable)
      obtain ⟨sourceBlock, atSourceRow⟩ := linked.original_row after
      let position : Licm.SourcePoint run.original := ⟨after.row, sourceBlock, atSourceRow, 0, Nat.zero_le _⟩
      have maps := coordinates.address (col := 0) atSourceRow (Nat.zero_le _)
      have mapped : coordinates.layout run.original.mod_atom.val (position.pc base) = next := by
        rw [← atAddress]
        change coordinates.layout run.original.mod_atom.val
          (blockPc run.original base after.row.val + 0) =
            blockPc run.updated base after.row.val + after.column
        rw [entered]
        exact maps
      have allowed : position.pc base ≠ excluded := fun same => step.2 (same ▸ mapped.symm)
      have reached := (before.route.trans passes).tail
        ⟨reference_side_successor linked.original before.sourcePosition.atRow atSource exactExit, allowed⟩
      exact ⟨⟨position, after, atAddress, rfl, entered.symm ▸ .entry, reached⟩⟩
    · have termAt := coordinates.terminator_address before.sourcePosition.atRow targetRow
      have endColumn : coordinates.column before.sourcePosition.row.val before.sourcePosition.block.instrs.val.length =
          before.targetPosition.column := by
        have address := coordinates.address before.sourcePosition.atRow (col := before.sourcePosition.block.instrs.val.length)
          (Nat.le_refl _)
        rw [termAt] at address
        rw [terminal]
        exact (Nat.add_left_cancel address).symm
      obtain ⟨floorBefore, sameColumn⟩ := before.floor.before_boundary endColumn
      have atOld : blockPc run.updated base before.sourcePosition.row.val + before.targetPosition.column = old := by
        rw [← before.row]
        exact priorAddress
      have route := before.route.trans (linked.skip_before_address before.sourcePosition.atRow (Nat.le_refl _)
        floorBefore sameColumn endColumn (atOld.symm ▸ oldAvailable))
      have sourceArm := linked.terminator_targets before.sourcePosition.atRow targetRow ▸ arm
      obtain ⟨sourceBlock, atSourceRow⟩ := linked.original_row after
      let position : Licm.SourcePoint run.original := ⟨after.row, sourceBlock, atSourceRow, 0, Nat.zero_le _⟩
      have maps := coordinates.address (col := 0) atSourceRow (Nat.zero_le _)
      have mapped : coordinates.layout run.original.mod_atom.val (position.pc base) = next := by
        rw [← atAddress]
        change coordinates.layout run.original.mod_atom.val
          (blockPc run.original base after.row.val + 0) =
            blockPc run.updated base after.row.val + after.column
        rw [entered]
        exact maps
      have allowed : position.pc base ≠ excluded := fun same => step.2 (same ▸ mapped.symm)
      exact ⟨⟨position, after, atAddress, rfl, entered.symm ▸ .entry,
        route.tail ⟨reference_term_successor linked.original before.sourcePosition.atRow sourceArm, allowed⟩⟩⟩

/-- An original definition's dominance survives at its relocated
continuation. The target may have removed some predecessor paths. -/
theorem LinkedPeephole.dominates_image (linked : LinkedPeephole run coordinates source target external)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) {writer : Nat}
    {use : Licm.SourcePoint run.original}
    (known : DominatesFrom (CfgSuccessor linked.original.cfg) run.replacement.referenceBase
      writer (use.pc run.replacement.referenceBase))
    (writerAfterEntry : run.replacement.referenceBase <
      coordinates.layout run.original.mod_atom.val writer) :
    DominatesFrom (CfgSuccessor linked.updated.cfg) run.replacement.referenceBase
      (coordinates.layout run.original.mod_atom.val writer)
      (coordinates.layout run.original.mod_atom.val (use.pc run.replacement.referenceBase)) := by
  let base := run.replacement.referenceBase
  have entry : base ≠ coordinates.layout run.original.mod_atom.val writer := Nat.ne_of_lt writerAfterEntry
  have originAvoid : ¬ PathAvoids (CfgSuccessor linked.original.cfg) writer base (use.pc base) := by
    rcases known with same | avoids
    · have baseAt : run.original.blocks.val[(0#u32).val]? = some linked.original.entry := by
        change run.original.blocks.val[0]? = _
        simpa only [List.head?_eq_getElem?] using linked.original.entryRead
      have address := coordinates.address (col := 0) baseAt (Nat.zero_le _)
      change coordinates.layout run.original.mod_atom.val base = base at address
      rw [same, address] at writerAfterEntry
      exact (Nat.lt_irrefl _ writerAfterEntry).elim
    · exact avoids
  right
  intro avoided
  obtain ⟨projected⟩ := linked.project_avoiding_path fits entry avoided
  obtain ⟨targetBlock, atTargetRow, _, _⟩ := run.function_frame.2.2.2 use.atRow
  have mapped := coordinates.address use.atRow use.inRow
  have last := (coordinates.address use.atRow (Nat.le_refl _)).symm.trans
    (coordinates.terminator_address use.atRow atTargetRow)
  have width := Nat.add_left_cancel last
  let targetUse : Licm.SourcePoint run.updated :=
    ⟨use.row, targetBlock, atTargetRow, coordinates.column use.row.val use.column,
      (coordinates.column_monotone use.row.val use.inRow).trans_eq width⟩
  have sameTarget : projected.targetPosition = targetUse :=
    Licm.SourcePoint.pc_injective (projected.address.trans mapped)
  have sameRow : projected.sourcePosition.row = use.row :=
    projected.row.symm.trans (congrArg Licm.SourcePoint.row sameTarget)
  have atFloor := projected.floor
  rw [sameTarget, sameRow] at atFloor
  obtain ⟨prior, sameAddress⟩ := atFloor.before_boundary rfl
  have atUse : blockPc run.updated base use.row.val + coordinates.column use.row.val use.column ≠
      coordinates.layout run.original.mod_atom.val writer := by
    rw [← mapped]
    exact reference_avoid_end avoided entry
  have skipped := linked.skip_before_address use.atRow use.inRow prior sameAddress rfl atUse
  apply originAvoid
  refine projected.route.trans ?_
  change PathAvoids (CfgSuccessor linked.original.cfg) writer
    (blockPc run.original base projected.sourcePosition.row.val + projected.sourcePosition.column)
    (blockPc run.original base use.row.val + use.column)
  rwa [sameRow]

private theorem PeepholeChunkAt.register_origin_terminal {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {id read : ssa.ValId} {origin : opt.fold.Origin} {offset : Nat} {opcode : ssa.SsaInstr}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start) (rowAt : run.original.blocks.val[row.val]? = some block)
    (atOffset : chunk[offset]? = some opcode)
    (recorded : EmittedOrigin input.literals.deref id origin opcode)
    (reads : OriginReadsRegister origin read) (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    offset + 1 = chunk.length := by
  obtain ⟨original, cursor, after, found, visited, ran, previous, output⟩ := site.origin
  have nonempty : chunk ≠ [] := fun empty => List.not_mem_nil (empty ▸ List.mem_of_getElem? atOffset)
  have noConstant : ∀ id n, opcode ≠ .ConstSmall id n := by
    intro other number equal
    subst opcode
    cases recorded
    exact reads
  have pastConstants {constants : List (ssa.ValId × I64)} {rest : List ssa.SsaInstr}
      (shape : chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ rest) :
      constants.length ≤ offset := by
    by_contra! within
    have indexIn : offset < (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n)).length := by
      simpa only [List.length_map] using within
    have atPrefix := atOffset
    rw [shape, List.getElem?_append_left indexIn, List.getElem?_map] at atPrefix
    obtain ⟨⟨id, number⟩, _, someOpcode⟩ := Option.map_eq_some_iff.mp atPrefix
    exact noConstant id number someOpcode.symm
  rcases peephole_chunk_shape ran (previous.symm ▸ output) nonempty with
    ⟨constants, finalOpcode, shape, _⟩ | ⟨op, dst, lhs, rhs, temporary, remap, last⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchunk, _⟩
  · have past := pastConstants shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map, List.length_singleton] at inside ⊢
    omega
  · obtain ⟨left, right, sourceShape⟩ := arithmetic_source_of_substitution remap
    obtain ⟨_, constants, rawLeft, rawRight, _, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ :=
      site.expanded_arithmetic entry rowAt (sourceShape ▸ found) last fits
    have past := pastConstants shape
    have inside := (List.getElem?_eq_some_iff.mp atOffset).1
    rw [shape, List.length_append, List.length_map] at inside ⊢
    have notFirst : offset ≠ constants.length := by
      intro first
      have atFirst := atOffset
      rw [shape, List.getElem?_append_right (by simpa only [List.length_map] using past),
        List.length_map, first, Nat.sub_self] at atFirst
      have emitted : opcode = arithmeticInstruction op temporary rawLeft rawRight :=
        (Option.some.inj atFirst).symm
      subst opcode
      cases op <;> cases recorded
    simp only [List.length_cons, List.length_nil] at inside ⊢
    omega
  · rw [hchunk] at atOffset
    cases offset with
    | zero =>
      cases Option.some.inj atOffset
      cases recorded; cases reads
    | succ n => cases n with
      | zero =>
        cases Option.some.inj atOffset
        cases recorded
      | succ _ => simp at atOffset

/-- A retained round-trip or projection origin is in scope at the
relocated use. Its staged producer is matched to an original definition
and writes at the end of that definition's actual production chunk. -/
theorem LinkedPeephole.OriginInstruction.register_scope
    {linked : LinkedPeephole run coordinates source target external}
    {use : Licm.SourcePoint run.original} {id payload : ssa.ValId}
    {prefixLength : Nat} {origin : opt.fold.Origin}
    (recorded : linked.OriginInstruction use.row prefixLength id origin)
    (reads : OriginReadsRegister origin payload) (visited : use.row ∈ run.cfg.rpo.val)
    (originalScope : ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ReferenceValueInScope linked.updated id
      (coordinates.layout run.original.mod_atom.val (use.pc run.replacement.referenceBase)) := by
  let base := run.replacement.referenceBase
  obtain ⟨originRow, oldBlock, column, offset, chunk, opcode, start, atRow, piece, atOffset,
    description, entry, site, _⟩ := recorded.source_site visited
  obtain ⟨instruction, cursor, atInstruction, _, defines, _⟩ :=
    site.origin_preimage entry atRow (List.mem_of_getElem? atOffset) description reads fits
  have terminal := site.register_origin_terminal entry atRow atOffset description reads fits
  obtain ⟨targetBlock, targetRow, _, _⟩ := run.function_frame.2.2.2 atRow
  obtain ⟨actual, inTarget, remap⟩ := coordinates.instruction_at atRow targetRow piece atOffset
  have writes : id ∈ verifierDestinations actual := by
    rw [verifier_destinations_substitution remap]
    cases description <;>
      simp_all only [verifierDestinations, List.mem_cons, List.not_mem_nil, or_false]
  let oldWrite := blockPc run.original base originRow.val + (column + 1)
  let newIndex := coordinates.column originRow.val column + offset
  let newWrite := blockPc run.updated base originRow.val + (newIndex + 1)
  have sourceSite : ReferenceWriteSite run.original base id oldWrite :=
    ReferenceWriteSite.instruction atRow atInstruction defines
  have targetSite : ReferenceWriteSite run.updated base id newWrite :=
    ReferenceWriteSite.instruction targetRow inTarget writes
  obtain ⟨writer, sourceWriter, known⟩ := originalScope
  rw [sourceWriter.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) sourceSite] at known
  have address : coordinates.layout run.original.mod_atom.val oldWrite = newWrite := by
    have relation := coordinates.next_address atRow piece
    change coordinates.layout run.original.mod_atom.val (blockPc run.original base originRow.val + column + 1) = _ at relation
    have starting := coordinates.address atRow (List.getElem?_eq_some_iff.mp atInstruction).1.le
    rw [starting, Nat.add_assoc, ← terminal] at relation
    simpa only [oldWrite, newWrite, newIndex, Nat.add_assoc] using relation
  have afterBase : base < newWrite :=
    instruction_continuation_after_base (List.getElem?_eq_some_iff.mp targetRow).1
  refine ⟨newWrite, targetSite, ?_⟩
  rw [← address]
  exact linked.dominates_image fits known (address.symm ▸ afterBase)

end BeamcProofs.Opt.FullPassSound.Fold
