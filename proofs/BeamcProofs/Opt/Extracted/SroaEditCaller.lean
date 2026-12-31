import BeamcProofs.Opt.Extracted.SroaEditView
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceReachable
/-
  Inside the edited caller, at a retained instruction other than the edited
  call, the caller's block and the edited caller's step in lockstep.

  The target block is the source block relocated by the layout with its
  reads substituted (`CallEdit.code_kept`). Each substituted read gives the
  source read's value (`CallEdit.read_id`): its value is in scope at the
  position, so it is defined below the value count; a recorded tuple is read
  only by its projections; a dropped destination's read is in scope of its
  projection. Writes miss the results and the tuple, and the view carries
  to the successors, none of which is the call's site
  (`CallEdit.instr_lock`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode callTarget edges)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack Resumes BlockLanding)
open SinkLayout (UniqueDefs Defines)

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- At a retained instruction, the layout moves the next PC next to the
moved PC. -/
theorem CallEdit.layout_next {row col : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (rowAt : edit.caller.blocks.val[row]? = some blk) (colAt : blk.instrs.val[col]? = some ins)
    (kept : KeptBy tuple ins = true) (notCall : (row, col) ≠ edit.callPos) :
    edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) row + col + 1) =
      edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) row + col) + 1 := by
  have inside := (List.getElem?_eq_some_iff.mp colAt).1
  have keepAt : edit.keep row col = true := by
    rw [edit.keep_at rowAt]
    have source : (edit.source row blk)[col]? = some ins := by
      unfold CallEdit.source
      split
      · rename_i sameRow
        rw [List.getElem?_set_ne (fun same => notCall (Prod.ext sameRow same.symm))]
        exact colAt
      · exact colAt
    simp [source, kept]
  have first := (edit.functionEdit p0).column_pc (block := blk) rowAt (Nat.le_of_lt inside)
  have second := (edit.functionEdit p0).column_pc (block := blk) (column := col + 1) rowAt inside
  change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) row + col) = _ at first
  change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) row + (col + 1)) = _ at second
  rw [← Nat.add_assoc] at second
  rw [second, first, position_succ]
  change _ + (_ + (if (edit.functionEdit p0).keep row col = true then 1 else 0)) = _
  change _ + (_ + (if edit.keep row col = true then 1 else 0)) = _
  simp [keepAt, Nat.add_assoc]

/-- A defined value is below the value count. -/
theorem defines_below {g : ssa.SsaFunction} (below : DefsBelow g) {v : ssa.ValId} {b : Nat} {p : Option Nat}
    (defines : Defines g v b p) : v.val < g.val_types.val.length := by
  cases p with
  | none =>
    obtain ⟨blk, atB, member⟩ := defines
    exact below blk (List.mem_of_getElem? atB) v (List.mem_append_left _ member)
  | some k =>
    obtain ⟨blk, x, atB, atK, member⟩ := defines
    exact below blk (List.mem_of_getElem? atB) v
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? atK, member⟩))

/-- A typed read of an instruction is a destination or a use. -/
theorem type_reads_origin {ins : ssa.SsaInstr} {id : ssa.ValId} (member : id ∈ referenceTypeReads ins) :
    id ∈ verifierDestinations ins ∨ id ∈ verifierInstructionUses ins := by
  cases ins <;> simp_all [referenceTypeReads, verifierDestinations, verifierInstructionUses]

/-- A position step goes to the next instruction or to a row start. -/
theorem pos_edge_shape {g : ssa.SsaFunction} {u w : Pos} (edge : PosEdge g u w) : w = (u.1, u.2 + 1) ∨ w.2 = 0 := by
  obtain ⟨blk, _, step⟩ := edge
  rcases step with ⟨_, same⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, zero, _⟩
  · exact .inl same
  · exact .inr (by rw [same])
  · exact .inr zero

/-- A resuming call continues at the next PC writing the registers it
returns to. -/
theorem call_successor {pc : Nat} {term : Term} {mode : CallMode} (called : callMode term = some mode)
    (notTail : mode ≠ .tail) : (pc + 1, ViewLock.modeDsts mode) ∈ referenceSuccessors pc (.control term) := by
  cases term <;> simp only [callMode, Option.some.injEq, reduceCtorEq] at called
  all_goals subst called
  all_goals rename_i mode'
  all_goals cases mode' with
    | tail => exact absurd rfl notTail
    | keep dst => exact List.mem_cons_self
    | keepMany dsts => exact List.mem_cons_self

/-- A successor of a block of a function's code is an edge of its control
flow graph. -/
theorem cfg_edge_of {program : Program} {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)
    {pc next : Nat} {writes : List Nat} {block : Block} (read : (program.blocks f.mod_atom.val)[pc]? = some block)
    (member : (next, writes) ∈ referenceSuccessors pc block) : code.cfg.edge pc next writes := by
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term
    | some (.ext body) => extSuccessors pc [] body)
  rw [read]
  cases block <;> exact member

/-- The operands the lockstep reads are operands of the block. -/
theorem view_operands {block : Block} {op : Operand} (member : op ∈ ViewLock.blockOperands block) :
    op ∈ Compaction.blockOperands block := by
  cases block with
  | prim body => exact member
  | control term =>
    cases term <;> simp only [ViewLock.blockOperands, ViewLock.termOperands, List.not_mem_nil] at member
    all_goals simp only [Compaction.blockOperands, controlOperands]
    all_goals first
      | exact member
      | (simp only [List.mem_cons, List.mem_append, List.mem_map, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at member ⊢; tauto)
  | ext body =>
    cases body <;> simp_all [ViewLock.blockOperands, Compaction.blockOperands, extOperands, ExtBlock.operands]

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

omit lowT in
/-- The source frame in the caller sits in a reference activation of the
caller at a reached position. -/
theorem CallEdit.caller_position (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) {runtime : Runtime World} {s : State World}
    (reached : ProgramReachable runtime source s) (inside : edit.InCaller p0 s.frame.point) :
    ∃ initial args, ReferenceRun code.original.cfg runtime source initial args s.stack s := by
  obtain ⟨inModule, low, high⟩ := inside
  exact reachable_reference_run edit.callerAt lowS entries code.original code.originalLink code.originalResolve rfl
    reached inModule ⟨low, high⟩

/-- **At a retained instruction of the caller other than the edited call,
the caller's block and the edited caller's step in lockstep.** -/
theorem CallEdit.instr_lock (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    (typed : TableRespects edit.types edit.substAfter)
    {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC
      (Flagged source) s t)
    {row col : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {block : Block}
    (rowAt : edit.caller.blocks.val[row]? = some blk) (colAt : blk.instrs.val[col]? = some ins)
    (moduleAt : s.frame.point.modAtom = edit.module)
    (atPc : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + col)
    (lowered : CoreToFullSsa.instr edit.caller (edit.base p0) code.original.entry.params.val ins code.original.link =
      some block)
    (readS : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some block)
    (keptIns : KeptBy tuple ins = true) (notCall : (row, col) ≠ edit.callPos) :
    LockStep (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC (Flagged source)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨unique, below, inScope, _, _⟩ := ready
  let entry := code.original.entry.params.val
  obtain ⟨exportsRel, funsRel, _, _, _⟩ := edit.edit_tables p0 lowS lowT entries entry
  obtain ⟨sameModule, tpc, _⟩ := related.frame.point
  have colInside := (List.getElem?_eq_some_iff.mp colAt).1
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  have posIn (k : Nat) (within : k ≤ blk.instrs.val.length) :
      edit.InCaller p0 ⟨s.frame.point.modAtom, blockPc edit.caller (edit.base p0) row + k⟩ :=
    ⟨moduleAt, (SinkLayout.position_range edit.caller (edit.base p0) rowAt within).1,
      (SinkLayout.position_range edit.caller (edit.base p0) rowAt within).2⟩
  have inside : edit.InCaller p0 s.frame.point := by
    have := posIn col (Nat.le_of_lt colInside)
    rw [← atPc] at this
    exact this
  have uValid : Valid edit.caller (row, col) := ⟨rowInside, by
    simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]; exact Nat.le_of_lt colInside⟩
  obtain ⟨initial, args, run⟩ := edit.caller_position p0 lowS entries code reached inside
  obtain ⟨u, uValid', uPc, uReach⟩ := reference_position code.original run
  obtain rfl : u = (row, col) := pos_pc_inj uValid' uValid (uPc.symm.trans atPc)
  obtain ⟨us, listed, notTupleUse⟩ := recorded.reads (List.mem_of_getElem? rowAt) (List.mem_of_getElem? colAt) keptIns
  have inScopeHere : ∀ v ∈ us.val, PDefBefore edit.caller v (row, col) :=
    inScope row blk rowAt col ins us colAt uReach listed
  have usesEq := SinkLayout.opt_instr_uses_eq listed
  have viewHere : edit.EditRegs p0 entry s.frame.point.pc t.frame.regs s.frame.regs :=
    related.frame.regs.1 inside
  -- The source block is lowered from the instruction, the target block relocated and substituted.
  have source' : (edit.source row blk)[col]? = some ins := by
    unfold CallEdit.source
    split
    · rename_i sameRow
      rw [List.getElem?_set_ne (fun same => notCall (Prod.ext sameRow same.symm))]
      exact colAt
    · exact colAt
  have definedHere (v : ssa.ValId) (member : v ∈ verifierDestinations ins) :
      Defines edit.caller v row (some col) := ⟨blk, ins, rowAt, colAt, member⟩
  have usedBelow (v : ssa.ValId) (member : v ∈ verifierInstructionUses ins) :
      v.val < edit.caller.val_types.val.length := by
    rw [← usesEq] at member
    obtain ⟨b', p', defines, _⟩ := inScopeHere v member
    exact defines_below below defines
  have types : ∀ id ∈ referenceTypeReads ins, id.val < edit.caller.val_types.val.length := by
    intro id member
    rcases type_reads_origin member with defined | used
    · exact defines_below below (definedHere _ defined)
    · exact usedBelow _ used
  have readT := edit.code_kept p0 code typed rowAt source' keptIns types lowered
  have keepAt : edit.keep row col = true := by
    rw [edit.keep_at rowAt]
    simp [source', keptIns]
  have keptPc : (edit.functionEdit p0).keepPc (edit.base p0) edit.module s.frame.point.pc = true := by
    rw [atPc]
    have := (edit.functionEdit p0).keepPc_instruction (edit.base p0) (block := blk) rowAt (Nat.le_of_lt colInside)
    change (edit.functionEdit p0).keepPc (edit.base p0) (edit.functionEdit p0).original.mod_atom.val
      (blockPc (edit.functionEdit p0).original (edit.base p0) row + col) = true
    rw [this]
    simp only [colInside, ↓reduceIte]
    exact keepAt
  have tAt : t.frame.point.pc = edit.layout p0 edit.module s.frame.point.pc := by rw [tpc, moduleAt]
  have stepS : step runtime source s = exec runtime source s block := by
    unfold FullSsa.step
    simp only [State.currentModule, readS]
  have stepT : step runtime target t =
      exec runtime target t (rewriteBlock (edit.layout p0 edit.module) (rewriteReferenceOperand entry edit.aliases)
        block) := by
    unfold FullSsa.step
    simp only [State.currentModule, sameModule, moduleAt, tAt, atPc]
    rw [show edit.module = edit.caller.mod_atom.val from rfl, readT]
  rw [stepS, stepT]
  have located : ReferenceInstructionAt code.original s.frame.point.pc block :=
    .instruction row col blk ins block rowAt colAt atPc lowered
  have codeIn : code.original.cfg.contains s.frame.point.pc := by
    obtain ⟨low, high⟩ := inside.2
    change edit.base p0 ≤ s.frame.point.pc ∧ s.frame.point.pc < edit.base p0 + code.original.compiled.size
    have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
    change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
    have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
    exact ⟨low, by
      change s.frame.point.pc < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length at high
      omega⟩
  have readG : (source.blocks edit.caller.mod_atom.val)[s.frame.point.pc]? = some block := by
    have := readS; rw [moduleAt] at this; exact this
  -- Each successor edge of the block is a position edge from the instruction.
  have succ (next : Nat) (writes : List Nat) (member : (next, writes) ∈ referenceSuccessors s.frame.point.pc block) :
      ∃ w, Valid edit.caller w ∧ next = posPc edit.caller (edit.base p0) w ∧ PosEdge edit.caller (row, col) w ∧
        w ≠ (edit.block.val, edit.index.val + 1) ∧
        (w = (row, col + 1) → writes = (verifierDestinations ins).map (CoreToFullSsa.slot entry)) := by
    obtain ⟨u0, w, u0Valid, wValid, pIs, qIs, edge, writesAt, _⟩ :=
      cfg_pos code.original codeIn (cfg_edge_of code.original readG member)
    obtain rfl := pos_pc_inj u0Valid uValid (pIs.symm.trans atPc)
    refine ⟨w, wValid, qIs, edge, ?_, fun isNext => writesAt ins ⟨blk, rowAt, colAt⟩ isNext⟩
    rintro rfl
    rcases pos_edge_shape edge with same | zero
    · simp only [Prod.mk.injEq] at same
      exact notCall (Prod.ext same.1.symm (by simp only; omega))
    · simp at zero
  have avoidDest (v : ssa.ValId) (member : v ∈ verifierDestinations ins) :
      CoreToFullSsa.slot entry v ∉ edit.resultRegs entry ∧ CoreToFullSsa.slot entry v ≠ CoreToFullSsa.slot entry tuple := by
    have low := defines_below below (definedHere v member)
    refine ⟨fun inResults => ?_, fun same => ?_⟩
    · obtain ⟨w, wMember, same⟩ := List.mem_map.mp inResults
      obtain rfl := CoreToFullSsa.slot_injective _ same
      obtain ⟨j, wAt⟩ := List.getElem?_of_mem wMember
      have := (edit.results_fresh room wAt).1
      omega
    · obtain rfl := CoreToFullSsa.slot_injective _ same
      obtain ⟨ids, callee, single, shape⟩ := edit.onlyResult
      have callDefines : Defines edit.caller v edit.block.val (some edit.index.val) :=
        ⟨edit.old, edit.original, edit.oldAt, edit.originalAt, by simp [shape, verifierDestinations, single]⟩
      obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique (definedHere v member) callDefines
      exact notCall (Prod.ext sameB (Option.some.inj sameP))
  have avoidNext (writes : List Nat)
      (member : (s.frame.point.pc + 1, writes) ∈ referenceSuccessors s.frame.point.pc block) :
      ∀ r ∈ writes, r ∉ edit.resultRegs entry ∧ r ≠ CoreToFullSsa.slot entry tuple := by
    obtain ⟨w, wValid, nextIs, edge, _, writesAt⟩ := succ _ writes member
    have wIs : w = (row, col + 1) := by
      have nextPc : posPc edit.caller (edit.base p0) (row, col + 1) = s.frame.point.pc + 1 := by
        rw [atPc]; simp [posPc]; omega
      have nextValid : Valid edit.caller (row, col + 1) := ⟨rowInside, by
        simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]; exact colInside⟩
      exact pos_pc_inj wValid nextValid (nextIs.symm.trans nextPc.symm)
    rw [writesAt wIs]
    intro r rMember
    obtain ⟨v, vMember, rfl⟩ := List.mem_map.mp rMember
    exact avoidDest v vMember
  have nextValid : Valid edit.caller (row, col + 1) := ⟨rowInside, by
    simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]; exact colInside⟩
  have nextPc : s.frame.point.pc + 1 = posPc edit.caller (edit.base p0) (row, col + 1) := by
    rw [atPc]; simp [posPc]; omega
  have nextIn : edit.InCaller p0 ⟨s.currentModule, s.frame.point.pc + 1⟩ := by
    have := posIn (col + 1) colInside
    show edit.InCaller p0 ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩
    rw [nextPc]
    simpa [posPc, Nat.add_assoc] using this
  have nextDom : edit.CallDom p0 (s.frame.point.pc + 1) → edit.CallDom p0 s.frame.point.pc := by
    intro dom
    rw [nextPc] at dom
    have back := edit.callDom_back p0 uValid nextValid ⟨blk, rowAt, .inl ⟨colInside, rfl⟩⟩
      (fun same => by
        simp only [Prod.mk.injEq] at same
        exact notCall (Prod.ext same.1 (by simp only; omega))) dom
    rw [show posPc edit.caller (edit.base p0) (row, col) = s.frame.point.pc from atPc.symm] at back
    exact back
  have codeAt (x : Nat) (w : Pos) (wValid : Valid edit.caller w) (xIs : x = posPc edit.caller (edit.base p0) w) :
      edit.rel p0 source ⟨s.currentModule, x⟩ ⟨s.currentModule, edit.layout p0 edit.module x⟩ ∧
        edit.InCaller p0 ⟨s.currentModule, x⟩ := by
    obtain ⟨wRow, wCol⟩ := wValid
    obtain ⟨wb, wbAt⟩ : ∃ wb, edit.caller.blocks.val[w.1]? = some wb := ⟨_, List.getElem?_eq_getElem wRow⟩
    have wCol' : w.2 ≤ wb.instrs.val.length := by
      rw [(List.getElem?_eq_some_iff.mp wbAt).2] at wCol; exact wCol
    have range := SinkLayout.position_range edit.caller (edit.base p0) wbAt wCol'
    have contains : code.original.cfg.contains x := by
      change edit.base p0 ≤ x ∧ x < edit.base p0 + code.original.compiled.size
      have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
      change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
      have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
      rw [xIs]; simp only [posPc]; omega
    obtain ⟨blockX, readX, _⟩ := code.original.instruction_location contains
    have readX' : (source.blocks s.currentModule)[x]? = some blockX := by
      change (source.blocks s.frame.point.modAtom)[x]? = _
      rw [moduleAt]; exact readX
    refine ⟨⟨rfl, by change _ = edit.layout p0 s.frame.point.modAtom x; rw [moduleAt], blockX, readX'⟩,
      moduleAt, ?_, ?_⟩
    · rw [xIs]; exact range.1
    · rw [xIs]; exact range.2
  have viewAt (x : Nat) (inC : edit.InCaller p0 ⟨s.currentModule, x⟩) {rt rs : RegFile}
      (regs : edit.EditRegs p0 entry x rt rs) : edit.view p0 entry ⟨s.currentModule, x⟩ rt rs :=
    ⟨fun _ => regs, fun notIn => absurd inC notIn⟩
  have nextRel : edit.rel p0 source ⟨s.currentModule, s.frame.point.pc + 1⟩
      ⟨s.currentModule, t.frame.point.pc + 1⟩ := by
    obtain ⟨relX, _⟩ := codeAt _ _ nextValid nextPc
    have layoutNext := edit.layout_next p0 rowAt colAt keptIns notCall
    rw [← atPc] at layoutNext
    have : t.frame.point.pc + 1 = edit.layout p0 edit.module (s.frame.point.pc + 1) := by
      rw [layoutNext, tAt]
    rw [this]
    exact relX
  have resumesAt (writes : List Nat) (member : (s.frame.point.pc + 1, writes) ∈ referenceSuccessors s.frame.point.pc block) :
      Resumes (edit.rel p0 source) (edit.view p0 entry) (Flagged source) s t writes := by
    refine ⟨⟨?_, ?_, ?_, related.frame.handlers, related.frame.targetHandlers⟩, fun values tr written => ?_,
      fun flagged => flagged.stay readS member⟩
    · simp only [State.advance, State.atPc]
      rw [sameModule]
      exact nextRel
    · simp only [State.advance, State.atPc]
      exact sameModule
    · exact viewAt _ nextIn (viewHere.mono nextDom)
    · obtain ⟨sr, writtenS, regs⟩ := viewHere.writeMany (avoidNext writes member) written
      exact ⟨sr, writtenS, viewAt _ nextIn (regs.mono nextDom)⟩
  have shape := reference_code_shape lowS readS
  refine related.block runtime exportsRel funsRel (ViewLock.moved_rewrite _ _ shape) ⟨?_, fun body isPrim => ?_,
    fun body fb isPrim failure => ?_, fun term x isControl found => ?_, fun term isControl e member => ?_,
    fun term mode isControl found notTail => ?_, fun cost isCheck => ?_, fun term isControl returns => ?_,
    fun body isPrim flagged => ?_, fun term isControl isTail flagged => ?_⟩
  · intro op member v found
    have opIn := view_operands member
    have recognized : ∀ index ∈ (Compaction.blockOperands block).flatMap operandSlots,
        ∃ id : ssa.ValId, index = CoreToFullSsa.slot entry id := by
      rw [lowered_instruction_read_slots lowered]
      intro index indexIn
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp indexIn
      exact ⟨id, rfl⟩
    rcases operand_of_slot opIn recognized with ⟨id, rfl⟩ | rfl | ⟨c, rfl⟩
    · have slotIn : CoreToFullSsa.slot entry id ∈ (Compaction.blockOperands block).flatMap operandSlots :=
        List.mem_flatMap.mpr ⟨_, opIn, by simp [CoreToFullSsa.operand, operandSlots]⟩
      rw [lowered_instruction_read_slots lowered] at slotIn
      obtain ⟨id', idIn, same⟩ := List.mem_map.mp slotIn
      obtain rfl := CoreToFullSsa.slot_injective _ same
      have usesMember : id' ∈ us.val := by rw [usesEq]; exact idIn
      have defined := inScopeHere id' usesMember
      obtain ⟨b', p', definesV, _⟩ := id defined
      refine edit.read_id p0 entry room unique below viewHere (defines_below below definesV)
        (fun same => notTupleUse (same ▸ usesMember)) (fun i dropped => ?_) found
      refine ⟨⟨(row, col), uValid, atPc.symm, edit.call_dom unique inScope dropped uReach defined⟩, ?_⟩
      obtain ⟨rowD, memberD, get⟩ := dropped
      obtain ⟨rowG, getAt⟩ := List.getElem?_of_mem memberD
      obtain ⟨colG, getInstr⟩ := List.getElem?_of_mem get
      exact (edit.tupleSite getAt getInstr).forwarded_value unique inScope code.original run uValid atPc defined
    · simp [rewriteReferenceOperand, Operand.read] at found
    · simpa [rewriteReferenceOperand, Operand.read] using found
  · subst isPrim
    refine ⟨nextRel, fun defs => viewAt _ nextIn ((viewHere.foldWrites _ fun pair pairIn => ?_).mono nextDom)⟩
    exact avoidNext body.replacements List.mem_cons_self pair.1 (List.of_mem_zip pairIn).1
  · subst isPrim
    obtain ⟨w, wValid, fbIs, edge, notSite, _⟩ := succ fb [] (exit_successor failure)
    obtain ⟨relX, inX⟩ := codeAt fb w wValid fbIs
    refine ⟨relX, viewAt _ inX (viewHere.mono fun dom => ?_), ?_⟩
    · rw [fbIs] at dom
      have back := edit.callDom_back p0 uValid wValid edge notSite dom
      rw [show posPc edit.caller (edit.base p0) (row, col) = s.frame.point.pc from atPc.symm] at back
      exact back
    · rw [tAt]
      exact position_le_iff _ keptPc
  · subst isControl
    have direct := located.direct_entry code.originalLink code.originalResolve
    cases term
    all_goals simp only [callTarget, reduceCtorEq, Option.some.injEq] at found
    all_goals subst found
    all_goals simp only [DirectEntry] at direct
    all_goals obtain ⟨g', placedG⟩ := id direct
    all_goals
      have codeE := entry_code lowS direct
      refine ⟨⟨rfl, by change _ = edit.layout p0 s.frame.point.modAtom _; rw [moduleAt], ?_⟩, fun args => ?_⟩
      · change ∃ b, (source.blocks s.frame.point.modAtom)[_]? = _
        rw [moduleAt]
        exact codeE
      · change edit.view p0 entry ⟨s.frame.point.modAtom, _⟩ _ _
        rw [moduleAt]
        exact edit.entry_view p0 entry placedG args
  · subst isControl
    exact absurd member (by rw [(instruction_control lowered).1]; simp)
  · subst isControl
    exact resumesAt _ (call_successor found notTail)
  · subst isCheck
    exact resumesAt [] List.mem_cons_self
  · subst isControl
    obtain ⟨_, notRet, notMany, notTailCall⟩ := instruction_control lowered
    rcases returns with ⟨op, rfl⟩ | ⟨ops, rfl⟩ | tail
    · exact absurd rfl (notRet op)
    · exact absurd rfl (notMany ops)
    · exact absurd tail notTailCall
  · subst isPrim
    obtain ⟨writes, member⟩ := next_successor (pc := s.frame.point.pc) (.inl ⟨body, rfl⟩)
    exact ⟨flagged.stay readS member, fun fb failure => flagged.stay readS (exit_successor failure)⟩
  · subst isControl
    exact flagged.tail_free readS isTail


end Code

end BeamcProofs.Opt.Extracted.Sroa
