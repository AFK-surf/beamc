import BeamcProofs.Opt.Extracted.SinkReads
import BeamcProofs.Opt.Extracted.SinkWindowSteps
import BeamcProofs.Opt.FullPassSound.Gvn.DefinedReads
/-
  Edges and lowered forms of a function that a sink sweep reads.

  A reference edge leaves an instruction for the next PC or its side exit,
  or a terminator for the entry of one of its targets (`edge_shape`). A moved
  form lowers to its primitive over its operands (`Movable.lowered`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets armTargets_eq)

/-- A vector short of the `u32` bound accepts a push. -/
theorem push_exists {α : Type} (v : alloc.vec.Vec α) (x : α) (small : v.val.length < 4294967295) :
    ∃ w, alloc.vec.Vec.push v x = ok w := by
  simp [alloc.vec.Vec.push, U32.max, U32.numBits, small]

/-- A target of a lowered terminator is one of its arms. -/
theorem termTargets_arms {term : ssa.SsaTerm} {id : ssa.BlockId}
    (member : id ∈ BeamcProofs.Ssa.termTargets term)
    (lowers : ∀ selector kind cases default args, term ≠ .Switch selector kind cases default args) :
    id.val ∈ armTargets term := by
  cases term
  case Switch selector kind cases default args => exact (lowers selector kind cases default args rfl).elim
  case Jump destination args =>
    obtain ⟨arms, run⟩ : ∃ arms, opt.ir.term_arms (.Jump destination args) (alloc.vec.Vec.new _) = ok arms := by
      simp [opt.ir.term_arms, alloc.vec.Vec.push, alloc.vec.Vec.new, U32.max, Usize.max, U32.numBits]
    have run' := run
    simp only [opt.ir.term_arms] at run'
    rw [armTargets_eq run, BeamcProofs.Ssa.push_ok _ _ _ run']
    simp [BeamcProofs.Ssa.termTargets] at member
    simp [member, alloc.vec.Vec.new]
  case Branch condition yes ys no ns =>
    obtain ⟨w1, e1⟩ := push_exists (alloc.vec.Vec.new (U32 × ssa.BlockId)) (ssa.TERM_ARM_THEN, yes)
      (by simp [alloc.vec.Vec.new])
    obtain ⟨w2, e2⟩ := push_exists w1 (ssa.TERM_ARM_ELSE, no)
      (by rw [BeamcProofs.Ssa.push_ok _ _ _ e1]; simp [alloc.vec.Vec.new])
    have run : opt.ir.term_arms (.Branch condition yes ys no ns) (alloc.vec.Vec.new _) = ok w2 := by
      simp only [opt.ir.term_arms, e1]
      exact (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨w1, rfl, e2⟩
    rw [armTargets_eq run, BeamcProofs.Ssa.push_ok _ _ _ e2, BeamcProofs.Ssa.push_ok _ _ _ e1]
    simp [BeamcProofs.Ssa.termTargets] at member
    rcases member with same | same <;> simp [same, alloc.vec.Vec.new]
  all_goals simp [BeamcProofs.Ssa.termTargets] at member

section Edges

variable {program : Program} {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)

/-- A reference edge leaves an instruction for the next PC or for its side
exit, or leaves a terminator for the entry of one of its targets. -/
theorem edge_shape {pc next : Nat} {writes : List Nat} (inside : code.cfg.contains pc)
    (edge : code.cfg.edge pc next writes) :
    (∃ row col blk instr, f.blocks.val[row]? = some blk ∧ blk.instrs.val[col]? = some instr ∧
      pc = blockPc f base row + col ∧
      ((next = pc + 1 ∧ writes = (verifierDestinations instr).map (CoreToFullSsa.slot code.entry.params.val)) ∨
        ∃ target, sideExit instr = some target ∧ target.val < f.blocks.val.length ∧
          next = blockPc f base target.val ∧ writes = [])) ∨
    (∃ row blk, f.blocks.val[row]? = some blk ∧ pc = blockPc f base row + blk.instrs.val.length ∧
      ∃ id ∈ BeamcProofs.Ssa.termTargets blk.term, ∃ tblk, f.blocks.val[id.val]? = some tblk ∧
        next = blockPc f base id.val ∧ writes = tblk.params.val.map (CoreToFullSsa.slot code.entry.params.val) ∧
        ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args) := by
  obtain ⟨actual, read, located⟩ := code.instruction_location inside
  have takes : (next, writes) ∈ referenceSuccessors pc actual := by
    change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors pc [] body
      | some (.control term) => controlSuccessors pc [] term
      | some (.ext body) => extSuccessors pc [] body) at edge
    rw [read] at edge
    cases actual <;> exact edge
  cases located with
  | instruction row col blk instr actual rowAt colAt position lowered =>
    refine .inl ⟨row, col, blk, instr, rowAt, colAt, position, ?_⟩
    rcases lowered_instruction_transfer lowered takes with advance | ⟨target, exit, within, landed, nothing, _⟩
    · exact .inl advance
    · exact .inr ⟨target, by rw [sideExit_eq_edgeOf]; exact exit, within, landed, nothing⟩
  | terminator row blk term rowAt position lowered =>
    obtain ⟨target, member, tblk, targetAt, landed, committed⟩ := lowered_terminator_transfer lowered takes
    refine .inr ⟨row, blk, rowAt, position, target, member, tblk, targetAt, landed, committed, ?_⟩
    intro selector kind cases default args isSwitch
    rw [isSwitch] at lowered
    simp [CoreToFullSsa.term] at lowered

/-- A PC names at most one row and position. -/
theorem pc_eq {row row' i i' : Nat} {blk blk' : ssa.SsaBlock} (rowAt : f.blocks.val[row]? = some blk)
    (rowAt' : f.blocks.val[row']? = some blk') (within : i ≤ blk.instrs.val.length)
    (within' : i' ≤ blk'.instrs.val.length) (same : blockPc f base row + i = blockPc f base row' + i') :
    row = row' ∧ i = i' := by
  obtain ⟨inside, rowEq⟩ := List.getElem?_eq_some_iff.mp rowAt
  obtain ⟨inside', rowEq'⟩ := List.getElem?_eq_some_iff.mp rowAt'
  exact position_eq f base inside inside' (by rw [rowEq]; exact within) (by rw [rowEq']; exact within') same

end Edges

/-- The side exit of an instruction is an exit target of its row. -/
theorem exitTargets_mem {blk : ssa.SsaBlock} {col : Nat} {instr : ssa.SsaInstr} {target : ssa.BlockId}
    (colAt : blk.instrs.val[col]? = some instr) (exit : sideExit instr = some target) :
    target.val ∈ exitTargets blk := by
  unfold exitTargets
  exact List.mem_filterMap.mpr ⟨instr, List.mem_of_getElem? colAt, by simp [exit]⟩

/-- The lowered terminator of a row with a target is a conditional edge. -/
theorem term_heap_block {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {source : ssa.SsaTerm} {term : Term}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some term)
    {id : ssa.BlockId} (member : id ∈ BeamcProofs.Ssa.termTargets source) :
    SinkSimulation.HeapBlock (.control term) := by
  cases source <;> simp only [BeamcProofs.Ssa.termTargets, List.not_mem_nil] at member
  case Jump destination args =>
    simp only [CoreToFullSsa.term] at lowered
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj result
    exact True.intro
  case Branch condition yes ys no ns =>
    simp only [CoreToFullSsa.term] at lowered
    obtain ⟨_, _, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj result
    exact True.intro
  case Switch => simp [CoreToFullSsa.term] at lowered

/-- A heap block steps locally. -/
theorem heap_block_local {block : Block} (stable : SinkSimulation.HeapBlock block) : ssaLocalBlock block = true := by
  cases block with
  | ext _ => exact False.elim stable
  | prim => rfl
  | control term => cases term <;> first | rfl | exact stable.elim

/-- The register operands of a moved form. -/
def movedOperands : ssa.SsaInstr → List ssa.ValId
  | .BoxI64 _ src => [src]
  | .Prim _ _ args _ => args.val
  | _ => []

/-- A moved form lowers to its primitive over its operands. Only a position
read lowers to `bsGetPosition`. -/
theorem Movable.lowered {instr : ssa.SsaInstr} {dst : ssa.ValId} (movable : Movable instr dst)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link) :
    ∃ op, (op = .boxI64 ∨ op = .floatBox ∨ op = .bsGetPosition) ∧
      (op = .bsGetPosition → ∃ dsts args, instr = .Prim dsts .BsGetPosition args none) ∧
      CoreToFullSsa.instr f base entry instr link =
        some (.prim ⟨op, (movedOperands instr).map (CoreToFullSsa.operand entry),
          [CoreToFullSsa.slot entry dst], none⟩) := by
  cases movable with
  | box dst src => exact ⟨.boxI64, .inl rfl, fun same => absurd same (by simp), rfl⟩
  | @float dsts args dst one =>
    refine ⟨.floatBox, .inr (.inl rfl), fun same => absurd same (by simp), ?_⟩
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, one, movedOperands]
    rfl
  | @position dsts args dst one =>
    refine ⟨.bsGetPosition, .inr (.inr rfl), fun _ => ⟨dsts, args, rfl⟩, ?_⟩
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim, one, movedOperands]
    rfl

/-- The production uses of a moved form are its operands. -/
theorem Movable.uses {instr : ssa.SsaInstr} {dst : ssa.ValId} (movable : Movable instr dst) :
    ∃ us : alloc.vec.Vec ssa.ValId, opt.ir.instr_uses instr (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      us.val = movedOperands instr := by
  cases movable with
  | box dst src =>
    obtain ⟨us, pushed⟩ := push_exists (alloc.vec.Vec.new ssa.ValId) src (by simp [alloc.vec.Vec.new])
    exact ⟨us, pushed, by rw [BeamcProofs.Ssa.push_ok _ _ _ pushed]; simp [alloc.vec.Vec.new, movedOperands]⟩
  | @float dsts args dst one | @position dsts args dst one =>
    obtain ⟨final, run, contents⟩ := FullPassSound.Dce.push_all_suffix (alloc.vec.Vec.deref args)
      (alloc.vec.Vec.new ssa.ValId) 0#usize (by
        have bound := args.property
        simp [alloc.vec.Vec.new, alloc.vec.Vec.deref])
    refine ⟨final, ?_, ?_⟩
    · simp only [opt.ir.instr_uses, opt.ir.push_all]
      exact run
    · rw [contents]
      simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, movedOperands]

/-- Operands read the same from two register files that agree on their slots. -/
theorem read_operands_same {left right : RegFile} {entry : List ssa.ValId} {values : List ssa.ValId}
    (same : ∀ v ∈ values, left (CoreToFullSsa.slot entry v) = right (CoreToFullSsa.slot entry v)) :
    (values.map (CoreToFullSsa.operand entry)).mapM (Operand.read left) =
      (values.map (CoreToFullSsa.operand entry)).mapM (Operand.read right) := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, List.mapM_cons, CoreToFullSsa.operand, Operand.read,
      same v (List.mem_cons_self ..), ih fun w member => same w (List.mem_cons_of_mem _ member)]

end BeamcProofs.Opt.Extracted.SinkLayout
