import BeamcProofs.Opt.Extracted.SroaEditCaller
/-
  Inside the edited caller, at a terminator, the caller's block and the
  edited caller's step in lockstep.

  A terminator lowers to a return, a conditional or a tail call, never to a
  resuming call (`term_shape`). The target block is the source block
  relocated with its reads substituted (`CallEdit.code_term`). Its reads give
  the source reads' values as at an instruction; its edges write the target
  row's parameters, which are neither results nor the tuple
  (`CallEdit.term_lock`).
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

/-- **A terminator lowers to no resuming call and no reduction check.** -/
theorem term_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {source : ssa.SsaTerm} {term : Term}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some term) :
    (∀ mode, callMode term = some mode → mode = .tail) ∧ ∀ cost, term ≠ .checkReductions cost := by
  have tail (term : Term) (isTail : callMode term = some .tail) :
      (∀ mode, callMode term = some mode → mode = .tail) ∧ ∀ cost, term ≠ .checkReductions cost :=
    ⟨fun mode found => (by rw [isTail] at found; exact (Option.some.inj found).symm),
      fun cost same => (by subst same; simp [callMode] at isTail)⟩
  have plain (term : Term) (none_ : callMode term = none) (notCheck : ∀ cost, term ≠ .checkReductions cost) :
      (∀ mode, callMode term = some mode → mode = .tail) ∧ ∀ cost, term ≠ .checkReductions cost :=
    ⟨fun mode found => (by rw [none_] at found; cases found), notCheck⟩
  cases source
  case TailCallDirect callee args =>
    rcases CoreToFullSsa.term_tailCallDirect_info lowered with ⟨pc, rfl⟩ | ⟨m, n, rfl⟩ | ⟨pc, params, rfl⟩
    all_goals exact tail _ rfl
  case Return values =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowered
    subst lowered
    exact plain _ rfl (fun _ same => by cases same)
  case Jump dst args =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨e, _, rfl⟩ := lowered
    exact plain _ rfl (fun _ same => by cases same)
  case Branch cond yes ys no ns =>
    simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨y, _, n, _, rfl⟩ := lowered
    exact plain _ rfl (fun _ same => by cases same)
  case TailCallBif m n args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowered
    subst lowered
    exact tail _ rfl
  case TailCallFun id args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowered
    subst lowered
    exact tail _ rfl
  case TailCallApply m n args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowered
    subst lowered
    exact tail _ rfl
  case Unreachable =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowered
    subst lowered
    exact plain _ rfl (fun _ same => by cases same)
  all_goals simp [CoreToFullSsa.term] at lowered

/-- An edge of a conditional writes its arguments' destinations. -/
theorem edge_writes {pc : Nat} {term : Term} {e : Edge} (member : e ∈ edges term) :
    (e.target, e.arguments.map Prod.fst) ∈ referenceSuccessors pc (.control term) := by
  cases term <;> simp only [edges, List.not_mem_nil] at member
  rename_i c yes no
  rcases List.mem_pair.mp member with rfl | rfl
  · simp [referenceSuccessors, controlSuccessors]
  · simp [referenceSuccessors, controlSuccessors]

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

/-- **At a terminator of the caller, the caller's block and the edited
caller's step in lockstep**, unless it returns or tail calls into an edited
caller. -/
theorem CallEdit.term_lock (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC
      (Flagged source) s t)
    {row : Nat} {blk : ssa.SsaBlock} {old : Term}
    (rowAt : edit.caller.blocks.val[row]? = some blk)
    (moduleAt : s.frame.point.modAtom = edit.module)
    (atPc : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + blk.instrs.val.length)
    (lowered : CoreToFullSsa.term edit.caller (edit.base p0) code.original.entry.params.val code.original.resolve
      blk.term code.original.link = some old)
    (readS : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some (.control old))
    (plainStack : (∃ operand, old = .ret operand) ∨ (∃ operands, old = .retMany operands) ∨
      callMode old = some .tail →
      Stack (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC (Flagged source) false
        s.stack t.stack) :
    LockStep (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC (Flagged source)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨unique, below, inScope, termScoped, _⟩ := ready
  let entry := code.original.entry.params.val
  obtain ⟨exportsRel, funsRel, _, _, _⟩ := edit.edit_tables p0 lowS lowT entries entry
  obtain ⟨sameModule, tpc, _⟩ := related.frame.point
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  have inside : edit.InCaller p0 s.frame.point := by
    refine ⟨moduleAt, ?_, ?_⟩
    · rw [atPc]; exact (SinkLayout.position_range edit.caller (edit.base p0) rowAt le_rfl).1
    · rw [atPc]; exact (SinkLayout.position_range edit.caller (edit.base p0) rowAt le_rfl).2
  have uValid : Valid edit.caller (row, blk.instrs.val.length) := ⟨rowInside, by
    simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]⟩
  obtain ⟨initial, args, run⟩ := edit.caller_position p0 lowS entries code reached inside
  obtain ⟨u, uValid', uPc, uReach⟩ := reference_position code.original run
  obtain rfl : u = (row, blk.instrs.val.length) := pos_pc_inj uValid' uValid (uPc.symm.trans atPc)
  obtain ⟨initialUses, collected, empty, listed, notTupleUse⟩ := (recorded blk (List.mem_of_getElem? rowAt)).terminator
  have emptyIs : initialUses = alloc.vec.Vec.new ssa.ValId := alloc.vec.Vec.ext _ _ (by rw [empty]; rfl)
  subst emptyIs
  have inScopeHere : ∀ v ∈ collected.val, PDefBefore edit.caller v (row, blk.instrs.val.length) :=
    termScoped row blk rowAt uReach collected listed
  have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
    intro selector kind cases default args same
    rw [same] at lowered
    simp [CoreToFullSsa.term] at lowered
  have usesEq := SinkLayout.opt_term_uses_eq notSwitch listed
  have viewHere : edit.EditRegs p0 entry s.frame.point.pc t.frame.regs s.frame.regs :=
    related.frame.regs.1 inside
  have readT := edit.code_term p0 code rowAt lowered
  have keptPc : (edit.functionEdit p0).keepPc (edit.base p0) edit.module s.frame.point.pc = true := by
    rw [atPc]
    have := (edit.functionEdit p0).keepPc_instruction (edit.base p0) (block := blk) rowAt le_rfl
    change (edit.functionEdit p0).keepPc (edit.base p0) (edit.functionEdit p0).original.mod_atom.val
      (blockPc (edit.functionEdit p0).original (edit.base p0) row + blk.instrs.val.length) = true
    rw [this]
    simp
  have tAt : t.frame.point.pc = edit.layout p0 edit.module s.frame.point.pc := by rw [tpc, moduleAt]
  have stepS : step runtime source s = exec runtime source s (.control old) := by
    unfold FullSsa.step
    simp only [State.currentModule, readS]
  have stepT : step runtime target t =
      exec runtime target t (rewriteBlock (edit.layout p0 edit.module) (rewriteReferenceOperand entry edit.aliases)
        (.control old)) := by
    unfold FullSsa.step
    simp only [State.currentModule, sameModule, moduleAt, tAt, atPc]
    rw [show edit.module = edit.caller.mod_atom.val from rfl, readT]
  rw [stepS, stepT]
  have located : ReferenceInstructionAt code.original s.frame.point.pc (.control old) :=
    .terminator row blk old rowAt atPc lowered
  have codeIn : code.original.cfg.contains s.frame.point.pc := by
    obtain ⟨low, high⟩ := inside.2
    change edit.base p0 ≤ s.frame.point.pc ∧ s.frame.point.pc < edit.base p0 + code.original.compiled.size
    have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
    change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
    have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
    exact ⟨low, by
      change s.frame.point.pc < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length at high
      omega⟩
  have readG : (source.blocks edit.caller.mod_atom.val)[s.frame.point.pc]? = some (.control old) := by
    have := readS; rw [moduleAt] at this; exact this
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
  obtain ⟨tailOnly, notCheck⟩ := term_shape lowered
  have shape := reference_code_shape lowS readS
  refine related.block runtime exportsRel funsRel (ViewLock.moved_rewrite _ _ shape) ⟨?_, fun body isPrim => ?_,
    fun body fb isPrim failure => ?_, fun term x isControl found => ?_, fun term isControl e member => ?_,
    fun term mode isControl found notTail => ?_, fun cost isCheck => ?_, fun term isControl returns => ?_,
    fun body isPrim flagged => ?_, fun term isControl isTail flagged => ?_⟩
  · intro op member v found
    have opIn := view_operands member
    have recognized : ∀ index ∈ (Compaction.blockOperands (.control old)).flatMap operandSlots,
        ∃ id : ssa.ValId, index = CoreToFullSsa.slot entry id := by
      intro index indexIn
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered indexIn)
      exact ⟨id, rfl⟩
    rcases operand_of_slot opIn recognized with ⟨id, rfl⟩ | rfl | ⟨c, rfl⟩
    · have slotIn : CoreToFullSsa.slot entry id ∈ (controlOperands old).flatMap operandSlots :=
        List.mem_flatMap.mpr ⟨_, opIn, by simp [CoreToFullSsa.operand, operandSlots]⟩
      obtain ⟨id', idIn, same⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered slotIn)
      obtain rfl := CoreToFullSsa.slot_injective _ same
      have usesMember : id' ∈ collected.val := by rw [usesEq]; exact idIn
      have defined := inScopeHere id' usesMember
      obtain ⟨b', p', definesV, _⟩ := id defined
      refine edit.read_id p0 entry room unique below viewHere (defines_below below definesV)
        (fun same => notTupleUse (same ▸ usesMember)) (fun i dropped => ?_) found
      refine ⟨⟨(row, blk.instrs.val.length), uValid, atPc.symm,
        edit.call_dom unique inScope dropped uReach defined⟩, ?_⟩
      obtain ⟨rowD, memberD, get⟩ := dropped
      obtain ⟨rowG, getAt⟩ := List.getElem?_of_mem memberD
      obtain ⟨colG, getInstr⟩ := List.getElem?_of_mem get
      exact (edit.tupleSite getAt getInstr).forwarded_value unique inScope code.original run uValid atPc defined
    · simp [rewriteReferenceOperand, Operand.read] at found
    · simpa [rewriteReferenceOperand, Operand.read] using found
  · cases isPrim
  · cases isPrim
  · have direct := located.direct_entry code.originalLink code.originalResolve
    rw [isControl] at direct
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
  · cases isControl
    have edgeIn := cfg_edge_of code.original readG (edge_writes (pc := s.frame.point.pc) member)
    obtain ⟨u0, w, u0Valid, wValid, pIs, qIs, posEdge, _, _⟩ := cfg_pos code.original codeIn edgeIn
    obtain rfl := pos_pc_inj u0Valid uValid (pIs.symm.trans atPc)
    rcases SinkLayout.edge_shape code.original codeIn edgeIn with
      ⟨row', col, blk', instr, rowAt', colAt, position, _⟩ | ⟨row', blk', rowAt', position, tid, _, tblk, tAtId, landed, wrote, _⟩
    · exfalso
      change edit.caller.blocks.val[row']? = some blk' at rowAt'
      have colInside := (List.getElem?_eq_some_iff.mp colAt).1
      obtain ⟨rfl, same⟩ := SinkLayout.pc_eq (base := edit.base p0) rowAt' rowAt (Nat.le_of_lt colInside) le_rfl
        (position.symm.trans atPc)
      rw [rowAt] at rowAt'
      cases Option.some.inj rowAt'
      omega
    · have notSite : w ≠ (edit.block.val, edit.index.val + 1) := by
        rintro rfl
        obtain ⟨blk0, at0, step0⟩ := posEdge
        change edit.caller.blocks.val[row]? = some blk0 at at0
        rw [rowAt] at at0
        cases Option.some.inj at0
        rcases step0 with ⟨within, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, zero, _⟩
        · simp at within
        · simp at same
        · simp at zero
      obtain ⟨relX, inX⟩ := codeAt e.target w wValid qIs
      refine ⟨relX, fun pairs dsts => viewAt _ inX ((viewHere.foldWrites pairs fun pair pairIn => ?_).mono fun dom => ?_),
        ?_, fun flagged => flagged.stay readS (edge_writes member)⟩
      · have pairDst : pair.1 ∈ tblk.params.val.map (CoreToFullSsa.slot entry) := by
          rw [← wrote, ← dsts]; exact List.mem_map_of_mem pairIn
        obtain ⟨v, vIn, vSlot⟩ := List.mem_map.mp pairDst
        rw [← vSlot]
        have definesV : Defines edit.caller v tid.val none := ⟨tblk, tAtId, vIn⟩
        have low := defines_below below definesV
        refine ⟨fun inResults => ?_, fun same => ?_⟩
        · obtain ⟨w', wMember, same⟩ := List.mem_map.mp inResults
          obtain rfl := CoreToFullSsa.slot_injective _ same
          obtain ⟨j, wAt⟩ := List.getElem?_of_mem wMember
          have := (edit.results_fresh room wAt).1
          omega
        · obtain rfl := CoreToFullSsa.slot_injective _ same
          obtain ⟨ids, callee, single, shape⟩ := edit.onlyResult
          have callDefines : Defines edit.caller v edit.block.val (some edit.index.val) :=
            ⟨edit.old, edit.original, edit.oldAt, edit.originalAt, by simp [shape, verifierDestinations, single]⟩
          cases (SinkLayout.Defines.unique unique definesV callDefines).2
      · rw [qIs] at dom
        have back := edit.callDom_back p0 uValid wValid posEdge notSite dom
        rw [show posPc edit.caller (edit.base p0) (row, blk.instrs.val.length) = s.frame.point.pc from atPc.symm]
          at back
        exact back
      · rw [tAt]
        exact position_le_iff _ keptPc
  · cases isControl
    exact absurd (tailOnly mode found) notTail
  · cases isCheck
    exact absurd rfl (notCheck cost)
  · cases isControl
    exact plainStack returns
  · cases isPrim
  · cases isControl
    exact flagged.tail_free readS isTail

end Code

end BeamcProofs.Opt.Extracted.Sroa
