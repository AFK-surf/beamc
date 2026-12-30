import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProduction

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

structure PeepholeBlockState where
  facts : opt.facts.Facts
  fn : ssa.SsaFunction
  origins : opt.fold.PeepholeState

private def replaceBlock (fn : ssa.SsaFunction) (row : Usize) (block : ssa.SsaBlock) : ssa.SsaFunction :=
  { fn with blocks := fn.blocks.set row block }

def replaceInstructions (fn : ssa.SsaFunction) (row : Usize) (block : ssa.SsaBlock)
    (instructions : alloc.vec.Vec ssa.SsaInstr) : ssa.SsaFunction :=
  { fn with blocks := fn.blocks.set row { block with instrs := instructions } }

/-- One iteration rewrites the production RPO block and applies the
substitution then present to its terminator. -/
inductive PeepholeBlockChange (lits : alloc.vec.Vec ssa.LitNode) (fi : Usize)
    (row : Usize) (before : PeepholeBlockState) : PeepholeBlockState → Prop where
  | change {old restored : ssa.SsaBlock} {processed : PeepholeRowState} {term : ssa.SsaTerm} :
      before.fn.blocks.val[row.val]? = some old →
      PeepholeRow lits.deref fi old.instrs 0#usize
        ⟨before.facts, replaceInstructions before.fn row old (alloc.vec.Vec.new ssa.SsaInstr),
          before.origins, alloc.vec.Vec.with_capacity ssa.SsaInstr old.instrs.len⟩
        old.instrs.val.length processed →
      processed.fn.blocks.val[row.val]? = some restored →
      opt.ir.term_subst_uses restored.term processed.origins.subst.deref = ok term →
      PeepholeBlockChange lits fi row before
        ⟨processed.facts, replaceBlock processed.fn row
          { restored with instrs := processed.output, term := term }, processed.origins⟩

private theorem peephole_block_body {lits : alloc.vec.Vec ssa.LitNode} {fi : Usize}
    {cfg : opt.cfg.Cfg} {before after : PeepholeBlockState} {r next : Usize}
    (body : opt.fold.peephole_loop0.body lits fi cfg before.facts before.fn.id
      before.fn.mod_atom before.fn.fun_atom before.fn.arity before.fn.conv before.fn.param_types
      before.fn.ret_types before.fn.blocks before.fn.val_types before.origins.subst before.origins.origins r =
      ok (.cont (after.facts, after.fn.id, after.fn.mod_atom, after.fn.fun_atom, after.fn.arity,
        after.fn.conv, after.fn.param_types, after.fn.ret_types, after.fn.blocks, after.fn.val_types,
        after.origins.subst, after.origins.origins, next))) :
    r.val < cfg.rpo.val.length ∧ next.val = r.val + 1 ∧
      ∃ row : U32, cfg.rpo.val[r.val]? = some row ∧
        PeepholeBlockChange lits fi (UScalar.cast .Usize row) before after := by
  cases after with
  | mk nextFacts nextFn nextState =>
    cases nextFn
    cases nextState
    simp only [opt.fold.peephole_loop0.body] at body
    split at body
    swap
    · cases Result.ok_injective body
    rename_i inside
    rw [bind_eq_ok] at body
    obtain ⟨row, rpo, body⟩ := body
    simp only [lift, bind_ok] at body
    rw [bind_eq_ok] at body
    obtain ⟨⟨old, put⟩, location, body⟩ := body
    obtain ⟨bound, oldValue, rfl⟩ := vidx_mut_ok _ _ _ _ location
    have oldAt : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some old :=
      List.getElem?_eq_some_iff.mpr ⟨bound, oldValue.symm⟩
    change Std.bind (opt.fold.peephole_loop0_loop0 lits fi before.facts
      (replaceInstructions before.fn (UScalar.cast .Usize row) old (alloc.vec.Vec.new ssa.SsaInstr))
      before.origins old.instrs (alloc.vec.Vec.with_capacity ssa.SsaInstr old.instrs.len) 0#usize) _ = _ at body
    rw [bind_eq_ok] at body
    obtain ⟨⟨learned, fn, origins, instructions⟩, scan, body⟩ := body
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      fn.blocks (UScalar.cast .Usize row)) _ = _ at body
    rw [bind_eq_ok] at body
    obtain ⟨⟨restored, put⟩, routine, body⟩ := body
    obtain ⟨inOutput, restoredValue, rfl⟩ := vidx_mut_ok _ _ _ _ routine
    have restoredAt : fn.blocks.val[(UScalar.cast .Usize row).val]? = some restored :=
      List.getElem?_eq_some_iff.mpr ⟨inOutput, restoredValue.symm⟩
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      (fn.blocks.set (UScalar.cast .Usize row) { restored with instrs := instructions })
      (UScalar.cast .Usize row)) _ = _ at body
    rw [bind_eq_ok] at body
    obtain ⟨⟨withCode, putTerm⟩, atTerm, body⟩ := body
    obtain ⟨termInside, rowTerm, putTermIs⟩ := vidx_mut_ok _ _ _ _ atTerm
    have changedAt := vector_get_set (items := fn.blocks)
      (i := UScalar.cast .Usize row) (item := { restored with instrs := instructions }) inOutput
    have actualTerm := (List.getElem?_eq_some_iff.mp changedAt).2
    have restoredCode : withCode = { restored with instrs := instructions } :=
      rowTerm.trans actualTerm
    simp only [restoredCode, putTermIs] at body
    change Std.bind (opt.ir.term_subst_uses restored.term origins.subst.deref) _ = _ at body
    rw [bind_eq_ok] at body
    obtain ⟨term, substituted, body⟩ := body
    rw [bind_eq_ok] at body
    obtain ⟨afterRow, advanced, body⟩ := body
    have scan := peephole_row (initial := ⟨before.facts,
      replaceInstructions before.fn (UScalar.cast .Usize row) old (alloc.vec.Vec.new ssa.SsaInstr),
      before.origins, alloc.vec.Vec.with_capacity ssa.SsaInstr old.instrs.len⟩)
      (final := ⟨learned, fn, origins, instructions⟩) (by simp) scan
    have changeAt := PeepholeBlockChange.change oldAt scan restoredAt substituted
    simp only [vector_set_twice] at body
    cases Result.ok_injective body
    exact ⟨inside, add1_ok _ _ advanced, row, vector_index.mp rpo, changeAt⟩

inductive PeepholeBlocks (lits : alloc.vec.Vec ssa.LitNode) (fi : Usize)
    (cfg : opt.cfg.Cfg) (start : Usize) (initial : PeepholeBlockState) :
    Nat → PeepholeBlockState → Prop where
  | start : PeepholeBlocks lits fi cfg start initial start.val initial
  | next {index : Usize} {row : U32} {before after : PeepholeBlockState} :
      PeepholeBlocks lits fi cfg start initial index.val before →
      cfg.rpo.val[index.val]? = some row →
      PeepholeBlockChange lits fi (UScalar.cast .Usize row) before after →
      PeepholeBlocks lits fi cfg start initial (index.val + 1) after

/-- The real outer loop records all of its visits and returns the production
substitution used by the final whole-function rewrite. -/
theorem peephole_blocks {lits : alloc.vec.Vec ssa.LitNode} {fi start : Usize}
    {cfg : opt.cfg.Cfg} {initial : PeepholeBlockState}
    {learned : opt.facts.Facts} {out : ssa.SsaFunction} {subst : alloc.vec.Vec ssa.ValId}
    (inside : start.val ≤ cfg.rpo.val.length)
    (run : opt.fold.peephole_loop0 lits fi initial.facts cfg initial.fn.id initial.fn.mod_atom
      initial.fn.fun_atom initial.fn.arity initial.fn.conv initial.fn.param_types initial.fn.ret_types
      initial.fn.blocks initial.fn.val_types initial.origins.subst initial.origins.origins start =
      ok (learned, out.id, out.mod_atom, out.fun_atom, out.arity, out.conv, out.param_types,
        out.ret_types, out.blocks, out.val_types, subst)) :
    ∃ origins, PeepholeBlocks lits fi cfg start initial cfg.rpo.val.length ⟨learned, out, ⟨subst, origins⟩⟩ := by
  let build := fun (fx : opt.facts.Facts) id m n arity conv params rets blocks types subst origins =>
    PeepholeBlockState.mk fx ⟨id, m, n, arity, conv, params, rets, blocks, types⟩ ⟨subst, origins⟩
  unfold opt.fold.peephole_loop0 at run
  refine Extracted.loop_partial _
    (fun (fx, id, m, n, arity, conv, params, rets, blocks, types, subst, origins, i) =>
      i.val ≤ cfg.rpo.val.length ∧
        PeepholeBlocks lits fi cfg start initial i.val (build fx id m n arity conv params rets blocks types subst origins))
    (fun (fx, id, m, n, arity, conv, params, rets, blocks, types, subst) =>
      ∃ origins, PeepholeBlocks lits fi cfg start initial cfg.rpo.val.length
        (build fx id m n arity conv params rets blocks types subst origins))
    ?_ _ ⟨inside, ?_⟩ _ run
  swap
  · cases initial with
    | mk facts f state => cases f; cases state; exact .start
  rintro ⟨fx, id, m, n, arity, conv, params, rets, blocks, types, subst, origins, i⟩ ⟨inRpo, visits⟩
  constructor
  · rintro ⟨fx', id', m', n', arity', conv', params', rets', blocks', types', subst'⟩ done
    change opt.fold.peephole_loop0.body lits fi cfg fx id m n arity conv params rets blocks types subst origins i =
      ok (.done (fx', id', m', n', arity', conv', params', rets', blocks', types', subst')) at done
    simp only [opt.fold.peephole_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      change ¬ i.val < cfg.rpo.val.length at outside
      have endIndex := Nat.le_antisymm inRpo (Nat.le_of_not_gt outside)
      exact ⟨origins, endIndex ▸ visits⟩
  · rintro ⟨fx', id', m', n', arity', conv', params', rets', blocks', types', subst', origins', next⟩ step
    have actual := peephole_block_body
      (before := build fx id m n arity conv params rets blocks types subst origins)
      (after := build fx' id' m' n' arity' conv' params' rets' blocks' types' subst' origins') step
    obtain ⟨inside, eq, row, atRow, changeAt⟩ := actual
    exact ⟨eq.symm ▸ Nat.succ_le_of_lt inside, eq.symm ▸ .next visits atRow changeAt⟩

end BeamcProofs.Opt.FullPassSound.Fold
