import BeamcProofs.Opt.Extracted.SroaDefSites
import BeamcProofs.Opt.Extracted.SinkReach
/-
  Reads in scope, position by position.

  Block-level dominance treats a block as a unit, so a side exit taken
  before a definition still counts as passing the definition's block. The
  positions of a function are `(row, index)`: before instruction `index` of
  `row`, or at its terminator when `index` is the row length. An edge goes
  from each instruction to the next, from an instruction to its side-exit
  row, and from a terminator to its arms (`PosEdge`). A value is available
  from the position after its defining instruction, or from the start of the
  row whose parameter it is (`site`). A read is in scope when that position
  dominates it (`PDefBefore`).

  A verified function keeps its instruction and terminator reads in scope at
  positions (`verified_pos_scoped`, `verified_pos_term_scoped`): its
  reference code has a PC edge for every position edge, so the verifier's PC
  dominance is position dominance.
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds (sideExit armTargets)
open SinkLayout (Defines UniqueDefs)

/-- A position of a function: a row and an index into its instructions, the
row length standing for its terminator. -/
abbrev Pos := Nat × Nat

/-- A step between positions: to the next instruction, along a side exit,
or along a terminator arm into an existing row. -/
def PosEdge (g : ssa.SsaFunction) (u w : Pos) : Prop :=
  ∃ blk, g.blocks.val[u.1]? = some blk ∧
    ((u.2 < blk.instrs.val.length ∧ w = (u.1, u.2 + 1)) ∨
      (∃ x e, blk.instrs.val[u.2]? = some x ∧ sideExit x = some e ∧ w = (e.val, 0) ∧
        e.val < g.blocks.val.length) ∨
      (u.2 = blk.instrs.val.length ∧ w.1 ∈ armTargets blk.term ∧ w.2 = 0 ∧ w.1 < g.blocks.val.length))

/-- A position reached from the entry. -/
def PReach (g : ssa.SsaFunction) (u : Pos) : Prop := Relation.ReflTransGen (PosEdge g) (0, 0) u

/-- Position dominance from the entry. -/
def PDom (g : ssa.SsaFunction) (a u : Pos) : Prop := DominatesFrom (PosEdge g) (0, 0) a u

/-- Where a definition becomes available in its row: at the row start for a
parameter, after its instruction otherwise. -/
def site : Option Nat → Nat
  | none => 0
  | some k => k + 1

/-- A definition of the value dominates the position. -/
def PDefBefore (g : ssa.SsaFunction) (v : ssa.ValId) (u : Pos) : Prop :=
  ∃ b p, Defines g v b p ∧ PDom g (b, site p) u

/-- Every instruction read at a reached position has a definition
dominating it. -/
def PScoped (g : ssa.SsaFunction) : Prop :=
  ∀ b blk, g.blocks.val[b]? = some blk → ∀ (k : Nat) (x : ssa.SsaInstr) (us : alloc.vec.Vec ssa.ValId),
    blk.instrs.val[k]? = some x → PReach g (b, k) →
    opt.ir.instr_uses x (alloc.vec.Vec.new ssa.ValId) = ok us → ∀ v ∈ us.val, PDefBefore g v (b, k)

/-- Every terminator read at a reached terminator has a definition
dominating it. -/
def PTermScoped (g : ssa.SsaFunction) : Prop :=
  ∀ b blk, g.blocks.val[b]? = some blk → PReach g (b, blk.instrs.val.length) →
    ∀ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us → ∀ v ∈ us.val,
      PDefBefore g v (b, blk.instrs.val.length)

section Basics

variable {g : ssa.SsaFunction}

/-- A position past a row start is entered only from the instruction
before it. -/
theorem PosEdge.into_inner {u : Pos} {b j : Nat} (edge : PosEdge g u (b, j + 1)) :
    u = (b, j) ∧ ∃ blk, g.blocks.val[b]? = some blk ∧ j < blk.instrs.val.length := by
  obtain ⟨blk, at_, step⟩ := edge
  rcases step with ⟨inside, same⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, zero, _⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, hj⟩ := same
    obtain ⟨u1, u2⟩ := u
    simp only at hj inside at_
    obtain rfl : u2 = j := by omega
    exact ⟨rfl, blk, at_, inside⟩
  · simp at same
  · simp at zero

theorem dom_refl (a : Pos) : PDom g a a := by
  by_cases root : a = (0, 0)
  · exact .inl root
  · refine .inr fun avoids => ?_
    rcases Relation.ReflTransGen.cases_tail avoids with same | ⟨_, _, _, last⟩
    · exact root same
    · exact last rfl

/-- Dominating a position dominates the one after it. -/
theorem dom_succ {a : Pos} {b j : Nat} (dominates : PDom g a (b, j)) : PDom g a (b, j + 1) := by
  rcases dominates with root | blocked
  · exact .inl root
  · refine .inr fun avoids => blocked ?_
    rcases Relation.ReflTransGen.cases_tail avoids with same | ⟨x, prior, step, _⟩
    · simp at same
    · obtain ⟨rfl, _⟩ := step.into_inner
      exact prior

/-- The position after an instruction is dominated by the instruction. -/
theorem dom_pred {b j : Nat} : PDom g (b, j) (b, j + 1) := dom_succ (dom_refl _)

theorem PReach.pred {b j : Nat} (reached : PReach g (b, j + 1)) : PReach g (b, j) := by
  rcases Relation.ReflTransGen.cases_tail reached with same | ⟨x, prior, step⟩
  · simp at same
  · obtain ⟨rfl, _⟩ := step.into_inner
    exact prior

theorem pos_avoid_of_unreached {a u : Pos} (unreached : ¬ PReach g a) (reached : PReach g u) :
    PathAvoids (PosEdge g) a (0, 0) u := by
  induction reached with
  | refl => exact .refl
  | tail earlier step ih => exact ih.tail ⟨step, fun same => unreached (same ▸ earlier.tail step)⟩

/-- A dominator of a reached position is reached. -/
theorem PReach.of_dom {a u : Pos} (reached : PReach g u) (dominates : PDom g a u) : PReach g a := by
  rcases dominates with root | blocked
  · rw [root]
    exact .refl
  · by_contra unreached
    exact blocked (pos_avoid_of_unreached unreached reached)

theorem rtg_mono {α : Type} {r p : α → α → Prop} (lift : ∀ a b, r a b → p a b) {a b : α}
    (path : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (lift _ _ step)

theorem PDom.trans {a m u : Pos} (first : PDom g a m) (second : PDom g m u) : PDom g a u :=
  DominatesFrom.trans first second

end Basics

section Verified

variable {program : Program} {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)

/-- A position within its row. -/
def Valid (f : ssa.SsaFunction) (u : Pos) : Prop :=
  ∃ (inside : u.1 < f.blocks.val.length), u.2 ≤ (f.blocks.val[u.1]'inside).instrs.val.length

include code in
/-- **Every position edge is a PC edge of the reference code.** -/
theorem pos_edge_cfg {u w : Pos} (edge : PosEdge f u w) :
    Valid f u ∧ Valid f w ∧ ∃ writes, code.cfg.edge (blockPc f base u.1 + u.2) (blockPc f base w.1 + w.2) writes := by
  obtain ⟨blk, at_, step⟩ := edge
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have blkIs := (List.getElem?_eq_some_iff.mp at_).2
  have leaving : ∀ t ≤ blk.instrs.val.length, ∀ z writes,
      code.cfg.edge (blockPc f base u.1 + t) (blockPc f base z) writes → Valid f (z, 0) := by
    intro t within z writes edge
    have zInside := SinkLayout.target_inside code
      (SinkLayout.contains_at code inside (by rw [blkIs]; exact within)) edge
    exact ⟨zInside, Nat.zero_le _⟩
  rcases step with ⟨below, rfl⟩ | ⟨x, e, atX, exitAt, rfl, _⟩ | ⟨atEnd, arm, zero, _⟩
  · obtain ⟨instr, atK⟩ : ∃ instr, blk.instrs.val[u.2]? = some instr := ⟨_, List.getElem?_eq_getElem below⟩
    obtain ⟨actual, read, lowered⟩ := code.instruction_at at_ atK
    refine ⟨⟨inside, by rw [blkIs]; omega⟩, ⟨inside, by simp only; rw [blkIs]; omega⟩,
      (verifierDestinations instr).map (CoreToFullSsa.slot code.entry.params.val), ?_⟩
    simp only
    rw [← Nat.add_assoc]
    exact SinkLayout.edge_of_successor code read (lowered_instruction_cfg_edges lowered).1
  · obtain ⟨actual, read, lowered⟩ := code.instruction_at at_ atX
    have below := (List.getElem?_eq_some_iff.mp atX).1
    have edge := SinkLayout.edge_of_successor code read
      ((lowered_instruction_cfg_edges lowered).2 e (by rw [← SinkLayout.sideExit_eq_edgeOf]; exact exitAt))
    refine ⟨⟨inside, by rw [blkIs]; omega⟩, leaving u.2 (by omega) e.val [] edge, [], ?_⟩
    simpa using edge
  · obtain ⟨actual, read, lowered⟩ := code.terminator_at at_
    have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
      intro selector kind cases default args same
      rw [same] at lowered
      simp [CoreToFullSsa.term] at lowered
    obtain ⟨id, idMem, idVal⟩ := SinkLayout.armTargets_sub arm notSwitch
    obtain ⟨writes, edge⟩ := lowered_terminator_cfg_edge (pc := blockPc f base u.1 + blk.instrs.val.length) lowered idMem
    have edge' := SinkLayout.edge_of_successor code read edge
    obtain ⟨w1, w2⟩ := w
    simp only at zero idVal
    subst zero idVal
    refine ⟨⟨inside, by rw [blkIs]; omega⟩, leaving _ le_rfl _ _ edge', writes, ?_⟩
    rw [atEnd]
    simpa using edge'

include code in
/-- A position path avoiding a valid position lifts to a PC path avoiding its
PC. -/
theorem lift_pos_path {a : Pos} (aValid : Valid f a) {u : Pos}
    (path : PathAvoids (PosEdge f) a (0, 0) u) :
    Relation.ReflTransGen (SinkLayout.AvoidStep code (blockPc f base a.1 + a.2)) base (blockPc f base u.1 + u.2) := by
  induction path with
  | refl =>
    simp only [blockPc, List.take_zero, List.foldl_nil, Nat.add_zero]
    exact .refl
  | @tail x w _ step ih =>
    obtain ⟨edge, different⟩ := step
    obtain ⟨_, wValid, writes, pcEdge⟩ := pos_edge_cfg code edge
    refine ih.tail ⟨⟨writes, pcEdge⟩, fun same => different ?_⟩
    obtain ⟨wInside, wWithin⟩ := wValid
    obtain ⟨aInside, aWithin⟩ := aValid
    obtain ⟨rows, offsets⟩ := position_eq f base wInside aInside wWithin aWithin same
    exact Prod.ext rows offsets

include code in
/-- A verified writer whose PC dominates a valid position is a position
definition dominating it. -/
theorem pdef_before_of_writer {v : ssa.ValId} {writer : Nat} {u : Pos}
    (written : ReferenceWriteSite f base v writer)
    (scope : writer = base ∨ ¬Relation.ReflTransGen (fun before next =>
      (∃ writes, code.cfg.edge before next writes) ∧ next ≠ writer) base (blockPc f base u.1 + u.2)) :
    PDefBefore f v u := by
  obtain ⟨row, offset, block, dests, rowAt, atOffset, isDest, writerAt⟩ := written
  change (block.params.val :: block.instrs.val.map verifierDestinations)[offset]? = some dests at atOffset
  have offsetWithin := definition_site_width atOffset
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  have rowIs := (List.getElem?_eq_some_iff.mp rowAt).2
  have aValid : Valid f (row, offset) := ⟨rowInside, by simp only; rw [rowIs]; exact offsetWithin⟩
  have defines : Defines f v row (if offset = 0 then none else some (offset - 1)) := by
    cases offset with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atOffset
      subst atOffset
      exact ⟨block, rowAt, isDest⟩
    | succ kw =>
      simp only [List.getElem?_cons_succ, List.getElem?_map] at atOffset
      obtain ⟨y, yAt, rfl⟩ := Option.map_eq_some_iff.mp atOffset
      exact ⟨block, y, rowAt, by simpa using yAt, isDest⟩
  have siteIs : site (if offset = 0 then none else some (offset - 1)) = offset := by
    cases offset <;> simp [site]
  refine ⟨row, _, defines, ?_⟩
  rw [siteIs]
  rcases scope with atBase | forced
  · have start : blockPc f base 0 + 0 = base := by simp [blockPc]
    have zeroInside : 0 < f.blocks.val.length := by omega
    obtain ⟨rowZero, offsetZero⟩ := position_eq f base rowInside zeroInside (by rw [rowIs]; exact offsetWithin)
      (Nat.zero_le _) (writerAt.symm.trans (atBase.trans start.symm))
    subst rowZero offsetZero
    exact .inl rfl
  · refine .inr fun avoids => forced ?_
    have lifted := lift_pos_path code aValid avoids
    rw [← writerAt] at lifted
    exact lifted

include code in
/-- **A verified function keeps its instruction reads in scope at
positions.** -/
theorem verified_pos_scoped (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32) :
    PScoped f := by
  intro b blk atB k x us atK _ listed v member
  have bInside := (List.getElem?_eq_some_iff.mp atB).1
  have bIs := (List.getElem?_eq_some_iff.mp atB).2
  have kInside := (List.getElem?_eq_some_iff.mp atK).1
  have kIs := (List.getElem?_eq_some_iff.mp atK).2
  obtain ⟨vuses, verifierRun, _⟩ :=
    (VerifyBounds.verify_code_use_lists accepted blk (List.mem_of_getElem? atB)).1 x (List.mem_of_getElem? atK)
  have sameUses := Result.ok_injective (listed.symm.trans (Dce.production_instruction_uses verifierRun))
  subst sameUses
  let r : Std.Usize := UScalar.ofNatCore b (vector_index_fits bInside)
  let c : Std.Usize := UScalar.ofNatCore k (vector_index_fits (values := blk.instrs) kInside)
  have rVal : r.val = b := UScalar.ofNatCore_val_eq ..
  have cVal : c.val = k := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < f.blocks.val.length := rVal.symm ▸ bInside
  have cInside : c.val < f.blocks.val[r.val].instrs.val.length := by
    simp only [rVal, bIs, cVal]; exact kInside
  have reads : ssa.verify.instr_uses f.blocks.val[r.val].instrs.val[c.val] (alloc.vec.Vec.new ssa.ValId) =
      ok us := by
    simp only [rVal, cVal, bIs, kIs]; exact verifierRun
  obtain ⟨writer, written, scope⟩ := code.verified_operand_writer (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit r rInside c cInside reads member
  rw [rVal, cVal] at scope
  exact pdef_before_of_writer code written scope

include code in
/-- **A verified function keeps its terminator reads in scope at
positions.** -/
theorem verified_pos_term_scoped (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32) :
    PTermScoped f := by
  intro b blk atB _ us listed v member
  have bInside := (List.getElem?_eq_some_iff.mp atB).1
  have bIs := (List.getElem?_eq_some_iff.mp atB).2
  obtain ⟨actual, _, lowered⟩ := code.terminator_at atB
  have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
    intro selector kind cases default args same
    rw [same] at lowered
    cases lowered
  obtain ⟨vuses, verifierRun, _⟩ :=
    (VerifyBounds.verify_code_use_lists accepted blk (List.mem_of_getElem? atB)).2
  have same : us.val = vuses.val := by
    rw [SinkLayout.opt_term_uses_eq notSwitch listed, verifierTerminatorUses_eq lowered verifierRun]
  let r : Std.Usize := UScalar.ofNatCore b (vector_index_fits bInside)
  have rVal : r.val = b := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < f.blocks.val.length := rVal.symm ▸ bInside
  have reads : ssa.verify.term_uses f.blocks.val[r.val].term (alloc.vec.Vec.new ssa.ValId) = ok vuses := by
    simp only [rVal, bIs]; exact verifierRun
  obtain ⟨writer, written, scope⟩ :=
    code.verified_terminator_writer (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit r rInside reads (same ▸ member)
  simp only [rVal, bIs] at scope
  exact pdef_before_of_writer code written scope

end Verified

end BeamcProofs.Opt.Extracted.Sroa
