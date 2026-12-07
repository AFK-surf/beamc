import BeamcProofs.Opt.Extracted.MergeBlocksPreds
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues
/-
  Edges into a spliced block's entry.

  In the reference control-flow graph of a lowered function, an edge into
  the first PC of block `b` comes from a side exit or a terminator arm naming
  `b`. With the production `pred_counts` table recording a single incoming
  edge, the only such source is the predecessor's `Jump`.

  `StrongTransfer` strengthens `Gvn.ReferenceTransfer`: at a lowered branch it
  is the actual local step. `Gvn.FunctionTransfer.resumed` alone admits a
  resumed callee frame at any PC; the strengthening excludes that at jumps.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (Link blockPc)
open BeamcProofs.Ssa (edgeOf termTargets)
open MergeBlocksPreds

variable {World : Type}

/-! ### 1. Block layout -/

private theorem blockPc_succ (f : ssa.SsaFunction) (base i : Nat) (inside : i < f.blocks.val.length) :
    blockPc f base (i + 1) = blockPc f base i + f.blocks.val[i].instrs.val.length + 1 := by
  simp only [blockPc, List.take_succ_eq_append_getElem inside, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private theorem blockPc_gap (f : ssa.SsaFunction) (base : Nat) {i j : Nat}
    (order : i < j) (within : j ≤ f.blocks.val.length) (inside : i < f.blocks.val.length) :
    blockPc f base i + f.blocks.val[i].instrs.val.length + 1 ≤ blockPc f base j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases same : i = j
    · subst same; rw [blockPc_succ f base i inside]
    · have prior := ih (by omega) (by omega)
      rw [blockPc_succ f base j (by omega)]
      omega

/-- No block other than `row` starts inside `row`'s PC range, and the start
of `row` itself is not one of its later PCs. -/
private theorem entry_outside_block {f : ssa.SsaFunction} {base row b k : Nat}
    (rowInside : row < f.blocks.val.length) (bInside : b < f.blocks.val.length)
    (positive : 0 < k) (within : k ≤ f.blocks.val[row].instrs.val.length)
    (hit : blockPc f base b = blockPc f base row + k) : False := by
  rcases Nat.lt_trichotomy b row with smaller | same | larger
  · have := blockPc_gap f base smaller (Nat.le_of_lt rowInside) bInside
    omega
  · subst same; omega
  · have := blockPc_gap f base larger (Nat.le_of_lt bInside) rowInside
    omega

private theorem blockPc_injective {f : ssa.SsaFunction} {base i j : Nat}
    (iInside : i < f.blocks.val.length) (jInside : j < f.blocks.val.length)
    (same : blockPc f base i = blockPc f base j) : i = j := by
  rcases Nat.lt_trichotomy i j with smaller | equal | larger
  · have := blockPc_gap f base smaller (Nat.le_of_lt jInside) iInside; omega
  · exact equal
  · have := blockPc_gap f base larger (Nat.le_of_lt iInside) jInside; omega

/-! ### 2. Source edges of a lowered position -/

private theorem reference_code_at {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    {writes : List Nat} (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    ∃ actual : Block, code.compiled[pc - base]? = some actual ∧
      (program.blocks f.mod_atom.val)[pc]? = some actual ∧
      (next, writes) ∈ referenceSuccessors pc actual := by
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have offset : pc - base < code.compiled.size := by omega
  have index : base + (pc - base) = pc := by omega
  have lookup := code.codeRead (pc - base) offset
  rw [index, Array.getElem?_eq_getElem offset] at lookup
  refine ⟨code.compiled[pc - base], Array.getElem?_eq_getElem offset, lookup, ?_⟩
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term) at edge
  rw [lookup] at edge
  cases blockAt : code.compiled[pc - base] <;> (rw [blockAt] at edge; exact edge)

private theorem edgeOf_eq_sideExit (ins : ssa.SsaInstr) : edgeOf ins = sideExit ins := by
  cases ins <;> rfl

/-- `armTargets` of a two-armed branch. -/
private theorem armTargets_branch (cond : ssa.ValId) (yes no : ssa.BlockId)
    (yesArgs noArgs : alloc.vec.Vec ssa.ValId) :
    armTargets (.Branch cond yes yesArgs no noArgs) = [yes.val, no.val] := by
  obtain ⟨first, firstRun, firstVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (U32 × ssa.BlockId)) (opt.ir.ARM_THEN, yes)
      (by simp [alloc.vec.Vec.new]; scalar_tac))
  obtain ⟨second, secondRun, secondVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec first (opt.ir.ARM_ELSE, no) (by rw [firstVal]; simp; scalar_tac))
  have run : opt.ir.term_arms (.Branch cond yes yesArgs no noArgs) (alloc.vec.Vec.new _) =
      ok second := by
    simp only [opt.ir.term_arms, firstRun, bind_ok]; exact secondRun
  rw [armTargets_eq run, secondVal, firstVal]
  simp

/-- A lowered terminator's targets are its arms. Lowering rejects `Switch`. -/
private theorem lowered_target_arm {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : Link} {source : ssa.SsaTerm} {actual : Term}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    {target : ssa.BlockId} (member : target ∈ termTargets source) :
    target.val ∈ armTargets source := by
  cases source with
  | Jump dst args =>
    simp only [termTargets, List.mem_singleton] at member
    subst member
    rw [armTargets_jump]; exact List.mem_singleton_self _
  | Branch cond yes yesArgs no noArgs =>
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [armTargets_branch]
    rcases member with rfl | rfl <;> simp
  | Switch => simp [CoreToFullSsa.term] at lowered
  | _ => simp [termTargets] at member

/-- **Entry edges.** An edge of the reference CFG into the entry PC of block
`b` leaves a terminator with an arm to `b`, or an instruction whose side exit
is `b`. -/
theorem cfg_entry_edge {program : Program} {f : ssa.SsaFunction} {base pc b : Nat}
    {writes : List Nat} (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc (blockPc f base b) writes)
    (bInside : b < f.blocks.val.length) :
    ∃ row blk, f.blocks.val[row]? = some blk ∧
      ((pc = blockPc f base row + blk.instrs.val.length ∧ b ∈ armTargets blk.term ∧
          ∃ term, (program.blocks f.mod_atom.val)[pc]? = some (.control term) ∧
            CoreToFullSsa.term f base code.entry.params.val code.resolve blk.term code.link = some term) ∨
        ∃ i ins, blk.instrs.val[i]? = some ins ∧ pc = blockPc f base row + i ∧
          (sideExit ins).map (·.val) = some b) := by
  obtain ⟨actual, compiled, loaded, takes⟩ := reference_code_at code inside edge
  obtain ⟨before, after, block, index, layout, position, atBlock⟩ :=
    lowered_function_position code.entryRead code.lowered compiled
  have pcAt : pc = blockPc f base before.length + index := by
    change base ≤ pc ∧ pc < base + code.compiled.size at inside
    omega
  have rowAt : f.blocks.val[before.length]? = some block := by
    rw [layout]; simp
  have rowInside : before.length < f.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  have rowBlock : f.blocks.val[before.length] = block := Option.some.inj
    ((List.getElem?_eq_getElem rowInside).symm.trans rowAt)
  refine ⟨before.length, block, rowAt, ?_⟩
  rcases atBlock with ⟨ins, insAt, translated⟩ | ⟨term, rfl, rfl, translated⟩
  · have insInside := (List.getElem?_eq_some_iff.mp insAt).1
    rcases lowered_instruction_successor translated takes with linear | ⟨target, failure, targetInside, jump⟩
    · exfalso
      have within : index + 1 ≤ f.blocks.val[before.length].instrs.val.length := by
        rw [rowBlock]; omega
      exact entry_outside_block rowInside bInside (k := index + 1) (by omega) within
        (by rw [linear, pcAt]; omega)
    · have same := blockPc_injective targetInside bInside jump.symm
      refine .inr ⟨index, ins, insAt, pcAt, ?_⟩
      rw [← edgeOf_eq_sideExit, failure]
      cases same; rfl
  · change (blockPc f base b, writes) ∈ controlSuccessors pc [] term at takes
    obtain ⟨target, member, targetInside, jump⟩ := lowered_terminator_successor translated takes
    have same := blockPc_injective targetInside bInside jump.symm
    exact .inl ⟨pcAt, same ▸ lowered_target_arm translated member, term, loaded, translated⟩

/-! ### 3. Strong transfers into a spliced block -/

/-- A reference transfer that, at a lowered branch, is the actual local step. -/
def StrongTransfer (runtime : Runtime World) (program : Program) (before after : State World)
    (writes : List Nat) : Prop :=
  ReferenceTransfer runtime program before after writes ∧
    ∀ cond yes no, (program.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.condBr cond yes no)) →
      ∃ trace, ssaLocalStep runtime program before = .next trace after

/-- **Single entry of a spliced block.** For a successor `b` of the production
`merge_blocks` plan entered only from block `a`'s `Jump`, every reference edge
into `b`'s entry leaves `a`'s terminator, and a strong transfer along it is the
actual jump step. -/
theorem MergeBlocks.Output.entry_transfer {program : Program} {f output : ssa.SsaFunction}
    {count : U32} {base : Nat} (code : ReferenceFunctionCode program f base)
    (plan : MergeBlocks.Output f output count) {b : Nat} (hb : b < plan.preds.val.length)
    (one : (plan.preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (named : target.val = b)
    {runtime : Runtime World} {before after : State World} {writes : List Nat}
    (local_ : before.currentModule = f.mod_atom.val)
    (inside : code.cfg.contains before.frame.point.pc)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (arrives : after.frame.point.pc = blockPc f base b)
    (transfer : StrongTransfer runtime program before after writes) :
    before.frame.point.pc = blockPc f base a + blkA.instrs.val.length ∧
      ∃ trace, ssaLocalStep runtime program before = .next trace after := by
  have bInside : b < f.blocks.val.length := by
    have := (pred_counts_hits plan.predCounts).1; omega
  rw [arrives] at edge
  obtain ⟨row, blk, atRow, source⟩ := cfg_entry_edge code inside edge bInside
  have unique := MergeBlocksPreds.MergeBlocks.Output.unique_predecessor plan hb one atA jump named
  have member : b ∈ blockTargets blk := by
    rcases source with ⟨_, arm, _⟩ | ⟨i, ins, insAt, _, exit⟩
    · exact List.mem_append_right _ arm
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨ins, List.mem_of_getElem? insAt, exit⟩)
  obtain ⟨rfl, rfl, noExit⟩ := unique row blk atRow member
  rcases source with ⟨pcAt, _, term, loaded, translated⟩ | ⟨i, ins, insAt, _, exit⟩
  · refine ⟨pcAt, ?_⟩
    rw [jump] at translated
    simp only [CoreToFullSsa.term] at translated
    obtain ⟨destination, _, built⟩ := Option.bind_eq_some_iff.mp translated
    have shape := Option.some.inj built
    subst shape
    exact transfer.2 _ _ _ (by rw [local_]; exact loaded)
  · exfalso
    simp only [List.all_eq_true, decide_eq_true_eq] at noExit
    exact noExit ins (List.mem_of_getElem? insAt) exit

/-- `MergeBlocks.Output.entry_transfer` for an actual `opt.rewrite.merge_blocks`
run: the plan's incoming-edge table is the production `pred_counts` result. -/
theorem merge_blocks_entry_transfer {program : Program} {f output : ssa.SsaFunction}
    {count : U32} {base : Nat} (code : ReferenceFunctionCode program f base)
    (run : opt.rewrite.merge_blocks f = ok (count, output)) {preds : alloc.vec.Vec U32}
    (counted : opt.rewrite.pred_counts f = ok preds) {b : Nat} (hb : b < preds.val.length)
    (one : (preds.val[b]'hb).val = 1) {a : Nat} {blkA : ssa.SsaBlock}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atA : f.blocks.val[a]? = some blkA) (jump : blkA.term = .Jump target args)
    (named : target.val = b)
    {runtime : Runtime World} {before after : State World} {writes : List Nat}
    (local_ : before.currentModule = f.mod_atom.val)
    (inside : code.cfg.contains before.frame.point.pc)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (arrives : after.frame.point.pc = blockPc f base b)
    (transfer : StrongTransfer runtime program before after writes) :
    before.frame.point.pc = blockPc f base a + blkA.instrs.val.length ∧
      ∃ trace, ssaLocalStep runtime program before = .next trace after := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  have same : plan.preds = preds := Result.ok_injective (plan.predCounts.symm.trans counted)
  subst same
  exact MergeBlocks.Output.entry_transfer code plan hb one atA jump named local_ inside edge
    arrives transfer

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
