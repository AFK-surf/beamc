import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)

/-- The actual integer boxing rule either records and emits the rewritten
box, or eliminates it using the recorded original boxed value. -/
theorem peephole_box_i64 {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts} {state state' : opt.fold.PeepholeState}
    {out out' : alloc.vec.Vec ssa.SsaInstr} {dst src : ssa.ValId}
    (run : opt.fold.peephole_instr f facts fi lits (.BoxI64 dst src) state out =
      ok (f', facts', state', out')) :
    ∃ src',
      opt.ir.r src state.subst.deref = ok src' ∧ f' = f ∧ facts' = facts ∧
      ((∃ term,
        opt.fold.origin state.origins.deref src' = ok (.Unboxed term) ∧
        opt.fold.subst_set state.subst dst term = ok state'.subst ∧ state'.origins = state.origins ∧ out' = out) ∨
      (opt.fold.set_origin state.origins dst (.Boxed src') = ok state'.origins ∧
        state'.subst = state.subst ∧ out'.val = out.val ++ [.BoxI64 dst src'])) := by
  simp only [opt.fold.peephole_instr, opt.ir.instr_subst_uses, bind_eq_ok] at run
  obtain ⟨_, ⟨operand, remapped, code⟩, run⟩ := run
  cases Result.ok_injective code
  obtain ⟨⟨newFn, newFacts, ins, produced, substitution, origins, keep⟩, path, finish⟩ := run
  rw [bind_eq_ok] at path
  obtain ⟨origin, found, path⟩ := path
  have keeps (ran : (do
      let recorded ← opt.fold.set_origin state.origins dst (.Boxed operand)
      ok (f, facts, .BoxI64 dst operand, out, state.subst, recorded, true)) =
      ok (newFn, newFacts, ins, produced, substitution, origins, keep)) :
      f' = f ∧ facts' = facts ∧
      opt.fold.set_origin state.origins dst (.Boxed operand) = ok state'.origins ∧
        state'.subst = state.subst ∧ out'.val = out.val ++ [.BoxI64 dst operand] := by
    rw [bind_eq_ok] at ran
    obtain ⟨recorded, stored, ran⟩ := ran
    cases Result.ok_injective ran
    change Std.bind (alloc.vec.Vec.push out _) _ = _ at finish
    rw [bind_eq_ok] at finish
    obtain ⟨updated, pushed, finish⟩ := finish
    cases Result.ok_injective finish
    exact ⟨rfl, rfl, stored, rfl, push_ok _ _ _ pushed⟩
  cases origin <;> try (
    have keepShape := keeps (by simpa [bind_eq_ok] using path)
    exact ⟨operand, remapped, keepShape.1, keepShape.2.1, .inr keepShape.2.2⟩)
  case Unboxed term =>
    simp only [bind_eq_ok] at path
    obtain ⟨intermediate, ⟨written, aliases, boxed⟩, path⟩ := path
    cases Result.ok_injective boxed
    cases Result.ok_injective path
    change ok (f, facts, (_ : opt.fold.PeepholeState), out) = _ at finish
    cases Result.ok_injective finish
    exact ⟨operand, remapped, rfl, rfl, .inl ⟨term, found, aliases, rfl, rfl⟩⟩

/-- The extracted integer unbox rule records exactly how it was removed,
materialized, or kept at its original failure continuation. -/
inductive IntegerUnboxRewrite (fi : Usize) (facts : opt.facts.Facts)
    (state : opt.fold.PeepholeState) (out : alloc.vec.Vec ssa.SsaInstr)
    (dst src : ssa.ValId) (fail : ssa.BlockId) :
    opt.fold.PeepholeState → alloc.vec.Vec ssa.SsaInstr → Prop where
  | alias {raw : ssa.ValId} {subst : alloc.vec.Vec ssa.ValId} :
    opt.fold.origin state.origins.deref src = ok (.Boxed raw) →
    opt.fold.is_int facts fi raw = ok true →
    opt.fold.subst_set state.subst dst raw = ok subst →
    IntegerUnboxRewrite fi facts state out dst src fail ⟨subst, state.origins⟩ out
  | literal {value : I64} {updated : alloc.vec.Vec ssa.SsaInstr} :
    opt.fold.origin state.origins.deref src = ok (.SmallTerm value) →
    updated.val = out.val ++ [.ConstSmall dst value] →
    IntegerUnboxRewrite fi facts state out dst src fail state updated
  | preserve {origins : alloc.vec.Vec opt.fold.Origin} {updated : alloc.vec.Vec ssa.SsaInstr} :
    opt.fold.set_origin state.origins dst (.Unboxed src) = ok origins →
    updated.val = out.val ++ [.UnboxI64 dst src fail] →
    IntegerUnboxRewrite fi facts state out dst src fail ⟨state.subst, origins⟩ updated

theorem peephole_unbox_i64 {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts} {state state' : opt.fold.PeepholeState}
    {out out' : alloc.vec.Vec ssa.SsaInstr} {dst src : ssa.ValId} {fail : ssa.BlockId}
    (run : opt.fold.peephole_instr f facts fi lits (.UnboxI64 dst src fail) state out =
      ok (f', facts', state', out')) :
    ∃ src', opt.ir.r src state.subst.deref = ok src' ∧
      f' = f ∧ facts' = facts ∧ IntegerUnboxRewrite fi facts state out dst src' fail state' out' := by
  simp only [opt.fold.peephole_instr, opt.ir.instr_subst_uses, bind_eq_ok] at run
  obtain ⟨_, ⟨operand, remapped, code⟩, run⟩ := run
  cases Result.ok_injective code
  obtain ⟨⟨newFn, newFacts, ins, produced, substitution, origins, keep⟩, path, finish⟩ := run
  rw [bind_eq_ok] at path
  obtain ⟨origin, found, path⟩ := path
  have preserves (ran : (do
      let recorded ← opt.fold.set_origin state.origins dst (.Unboxed operand)
      ok (f, facts, .UnboxI64 dst operand fail, out, state.subst, recorded, true)) =
      ok (newFn, newFacts, ins, produced, substitution, origins, keep)) :
      f' = f ∧ facts' = facts ∧ IntegerUnboxRewrite fi facts state out dst operand fail state' out' := by
    rw [bind_eq_ok] at ran
    obtain ⟨recorded, stored, ran⟩ := ran
    cases Result.ok_injective ran
    change Std.bind (alloc.vec.Vec.push out _) _ = _ at finish
    rw [bind_eq_ok] at finish
    obtain ⟨updated, pushed, finish⟩ := finish
    cases Result.ok_injective finish
    exact ⟨rfl, rfl, .preserve stored (push_ok _ _ _ pushed)⟩
  refine ⟨operand, remapped, ?_⟩
  cases origin <;> try exact preserves (by simpa [bind_eq_ok] using path)
  case SmallTerm value =>
    simp only [bind_ok] at path
    cases Result.ok_injective path
    change Std.bind (alloc.vec.Vec.push out _) _ = _ at finish
    rw [bind_eq_ok] at finish
    obtain ⟨updated, pushed, finish⟩ := finish
    cases Result.ok_injective finish
    cases state
    exact ⟨rfl, rfl, .literal found (push_ok _ _ _ pushed)⟩
  case Boxed raw =>
    simp only [bind_eq_ok] at path
    obtain ⟨⟨sub, orig, kept⟩, ⟨integer, tested, path⟩, merged⟩ := path
    cases integer
    · obtain ⟨choice, output, body⟩ := path
      rw [ite_eq_right (show ¬ false = true by decide), bind_eq_ok] at output
      obtain ⟨recorded, stored, output⟩ := output
      cases Result.ok_injective output
      cases Result.ok_injective body
      exact preserves (by rw [stored, bind_ok]; exact merged)
    · obtain ⟨choice, output, body⟩ := path
      rw [ite_eq_left (rfl : true = true), bind_eq_ok] at output
      obtain ⟨written, aliases, output⟩ := output
      cases Result.ok_injective output
      cases Result.ok_injective body
      cases Result.ok_injective merged
      change ok (f, facts, (_ : opt.fold.PeepholeState), out) = _ at finish
      cases Result.ok_injective finish
      exact ⟨rfl, rfl, .alias found tested aliases⟩

end BeamcProofs.Opt.FullPassSound.Fold
