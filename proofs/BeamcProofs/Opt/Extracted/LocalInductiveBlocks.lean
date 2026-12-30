import BeamcProofs.Opt.Extracted.LocalInductiveEdges
import BeamcProofs.Opt.Extracted.LocalInductiveQueue

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open Specret (read_row)

abbrev Returns := Slice (alloc.vec.Vec Fact)

def InstructionCheck (f : ssa.SsaFunction) (lits : Slice ssa.LitNode) (cv : Slice Fact)
    (rets : Returns) (instr : ssa.SsaInstr) : Prop :=
  ∃ emptyOut emptyDefs out defs,
    emptyOut.val = [] ∧ emptyDefs.val = [] ∧ opt.facts.transfer f lits instr cv rets emptyOut = ok out ∧
    opt.ir.instr_defs instr emptyDefs = ok defs ∧ ∀ q, OutputChecks cv out defs q

private theorem instrs {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {cv : Slice Fact} {rets : Returns}
    {block : ssa.SsaBlock} {valid : Bool} {scratch out : alloc.vec.Vec Fact}
    {scratchDefs outDefs : Values} {term : ssa.SsaTerm}
    (run : opt.fold.local_inductive_loop1_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types lits cv rets valid scratch scratchDefs block 0#usize =
        ok (true, out, outDefs, term)) :
    valid = true ∧ term = block.term ∧ ∀ (q : Nat) instr, block.instrs.val[q]? = some instr →
      InstructionCheck f lits cv rets instr := by
  have termMatches : term = block.term := by
    unfold opt.fold.local_inductive_loop1_loop0 at run
    refine loop_partial _ (fun _ => True) (fun result => result.2.2.2 = block.term) ?_ _ trivial _ run
    rintro ⟨good, scratch, defs, i⟩ _
    constructor
    · intro result stop
      simp only [opt.fold.local_inductive_loop1_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · cases Result.ok_injective stop; rfl
    · intros; trivial
  unfold opt.fold.local_inductive_loop1_loop0 at run
  have covered := accepted_scan _ (fun (s : Bool × alloc.vec.Vec Fact × Values × Usize) => s.2.2.2.val)
    Prod.fst Prod.fst block.instrs.val.length
    (fun q => ∀ instr, block.instrs.val[q]? = some instr → InstructionCheck f lits cv rets instr) ?_ ?_ run rfl
  · exact ⟨covered.1, termMatches, fun q instr atInstr =>
      covered.2 q (Nat.zero_le _) (List.getElem?_eq_some_iff.mp atInstr).1 instr atInstr⟩
  · rintro ⟨good, scratch, defs, i⟩ result stop
    simp only [opt.fold.local_inductive_loop1_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i complete
      cases Result.ok_injective stop
      exact ⟨rfl, by simpa using complete⟩
  · rintro ⟨good, scratch, defs, i⟩ ⟨next, values, targets, j⟩ step
    simp only [opt.fold.local_inductive_loop1_loop0.body] at step
    split at step
    · rename_i inside
      obtain ⟨emptyOut, clearedOut, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨emptyDefs, clearedDefs, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨instr, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out, transferred, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨written, definitions, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      refine ⟨add1_ok _ _ advance, inside, ?_⟩
      intro accepted
      change next = true at accepted
      rw [accepted] at checked
      obtain ⟨prior, checked⟩ := outputs checked
      refine ⟨prior, fun actual atActual => ?_⟩
      have eq := Option.some.inj (atActual.symm.trans (read_row selected))
      subst actual
      refine ⟨emptyOut, emptyDefs, _, _, ?_, ?_, transferred, definitions, ?_⟩
      · have spec := alloc.vec.Vec.resize_spec witness.ValFact.Insts.CoreCloneClone
          scratch 0#usize witness.ValFact.Any rfl
        rw [clearedOut] at spec
        simpa [List.resize] using (WP.spec_ok emptyOut).mp spec
      · have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone defs 0#usize 0#u32 rfl
        rw [clearedDefs] at spec
        simpa [List.resize] using (WP.spec_ok emptyDefs).mp spec
      · intro q actual atDst
        exact checked q (List.getElem?_eq_some_iff.mp atDst).1 actual atDst
    · cases Result.ok_injective step

structure BlockCheck (f : ssa.SsaFunction) (lits : Slice ssa.LitNode) (defs : Slice opt.cfg.DefSite)
    (cv : Slice Fact) (rets : Returns) (block : ssa.SsaBlock) where
  instructions : ∀ (q : Nat) instr, block.instrs.val[q]? = some instr → InstructionCheck f lits cv rets instr
  arms : Arms
  enumerated : opt.ir.term_arms block.term (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arms
  edges : ∀ (i : Nat) entry, arms.val[i]? = some entry → ArmCheck f defs cv block.term entry

theorem blocks {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite}
    {cv : Slice Fact} {rets : Returns} {exec : Marks}
    (run : opt.fold.local_inductive_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types lits defs cv rets f.blocks.len exec true
      (alloc.vec.Vec.new Fact) (alloc.vec.Vec.new ssa.ValId) 0#usize = ok true) :
    ∀ (b : Nat) block, f.blocks.val[b]? = some block → bmem exec b = true → Nonempty (BlockCheck f lits defs cv rets block) := by
  unfold opt.fold.local_inductive_loop1 at run
  have covered := accepted_scan _ (fun (s : Bool × alloc.vec.Vec Fact × Values × Usize) => s.2.2.2.val)
    Prod.fst id f.blocks.val.length
    (fun b => ∀ block, f.blocks.val[b]? = some block → bmem exec b = true →
      Nonempty (BlockCheck f lits defs cv rets block)) ?_ ?_ run rfl
  · exact fun b block found marked => covered.2 b (Nat.zero_le _) (List.getElem?_eq_some_iff.mp found).1
      block found marked
  · rintro ⟨good, out, ds, b⟩ result stop
    simp only [opt.fold.local_inductive_loop1.body] at stop
    split at stop
    · obtain ⟨flag, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases flag
      · simp [bind_eq_ok] at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨⟨_, _, _, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        simp [bind_eq_ok] at stop
    · rename_i complete
      cases Result.ok_injective stop
      exact ⟨rfl, by simpa using complete⟩
  · rintro ⟨good, out, ds, b⟩ ⟨next, scratch, scratchDs, j⟩ step
    simp only [opt.fold.local_inductive_loop1.body] at step
    split at step
    · rename_i inside
      simp only [contains_eq, bind_ok] at step
      split at step
      · obtain ⟨block, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨mid, _, _, term⟩, scanned, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨arms, enumerated, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, checked, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        refine ⟨add1_ok _ _ advance, inside, ?_⟩
        intro accepted
        change next = true at accepted
        rw [accepted] at checked
        obtain ⟨acceptedMid, edges⟩ := arms_checked checked
        rw [acceptedMid] at scanned
        obtain ⟨prior, rfl, instructions⟩ := instrs scanned
        refine ⟨prior, fun actual atActual _ => ?_⟩
        have same := Option.some.inj (atActual.symm.trans (read_row read))
        subst actual
        exact ⟨⟨instructions, arms, enumerated, edges⟩⟩
      · rename_i unmarked
        obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        exact ⟨add1_ok _ _ advance, inside, fun h => ⟨h, fun _ _ marked => (unmarked marked).elim⟩⟩
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.LocalInductive
