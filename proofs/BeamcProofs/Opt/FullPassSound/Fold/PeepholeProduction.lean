import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- The actual production run starts with an identity substitution, visits
reverse postorder and applies the completed substitution to the arena. -/
structure PeepholeExecution (input output : ssa.SsaProgram) (fi : Usize)
    (initial final : opt.facts.Facts) where
  original : ssa.SsaFunction
  originalAt : input.functions.val[fi.val]? = some original
  cfg : opt.cfg.Cfg
  built : opt.cfg.build original = ok cfg
  initialState : opt.fold.PeepholeState
  identity : opt.rewrite.identity_subst original.val_types.len = ok initialState.subst
  originTable : alloc.vec.Vec.resize opt.fold.Origin.Insts.CoreCloneClone
    (alloc.vec.Vec.new opt.fold.Origin) original.val_types.len opt.fold.Origin.Unknown =
    ok initialState.origins
  scanned : ssa.SsaFunction
  rawSubstitution : alloc.vec.Vec ssa.ValId
  rows : opt.fold.peephole_loop0 input.literals fi initial cfg original.id original.mod_atom
    original.fun_atom original.arity original.conv original.param_types original.ret_types original.blocks
    original.val_types initialState.subst initialState.origins 0#usize =
      ok (final, scanned.id, scanned.mod_atom, scanned.fun_atom, scanned.arity, scanned.conv,
        scanned.param_types, scanned.ret_types, scanned.blocks, scanned.val_types, rawSubstitution)
  completed : alloc.vec.Vec ssa.ValId
  fillsTail : opt.fold.peephole_loop1 scanned.val_types rawSubstitution rawSubstitution.len = ok completed
  updated : ssa.SsaFunction
  resolved : Slice ssa.ValId
  applied : opt.rewrite.apply_subst scanned completed.slice = ok (updated, resolved)
  outputIs : output = { input with functions := input.functions.set fi updated }

theorem peephole_execution {input output : ssa.SsaProgram} {fi : Usize}
    {initial final : opt.facts.Facts}
    (run : opt.fold.peephole input fi initial = ok (output, final)) :
    Nonempty (PeepholeExecution input output fi initial final) := by
  unfold opt.fold.peephole at run
  rw [bind_eq_ok] at run
  obtain ⟨found, read, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨cfg, built, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨f, put⟩, atFunction, run⟩ := run
  obtain ⟨inside, fAt, rfl⟩ := vidx_mut_ok _ _ _ _ atFunction
  have located : input.functions.val[fi.val]? = some f :=
    List.getElem?_eq_some_iff.mpr ⟨inside, fAt.symm⟩
  have same := Option.some.inj ((vector_index.mp read).symm.trans located)
  subst found
  change Std.bind (opt.rewrite.identity_subst f.val_types.len) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨subst, identity, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨origins, originTable, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨learned, id, modAtom, funAtom, arity, conv, params, rets, blocks, types, raw⟩,
    rows, run⟩ := run
  change Std.bind (opt.fold.peephole_loop1 types raw raw.len) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨completed, fills, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨slice, restore⟩, borrowed, run⟩ := run
  have borrow : slice = completed.slice := by
    simp only [lift, alloc.vec.Vec.deref_mut] at borrowed
    exact ((Prod.mk.inj (Result.ok_injective borrowed)).1).symm
  subst slice
  let scanned : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, params, rets, blocks, types⟩
  change Std.bind (opt.rewrite.apply_subst scanned completed.slice) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨updated, resolved⟩, applied, run⟩ := run
  obtain ⟨outputIs, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨⟨f, located, cfg, built, ⟨subst, origins⟩, identity, originTable, scanned, raw,
    rows, completed, fills, updated, resolved, applied, outputIs.symm⟩⟩

end BeamcProofs.Opt.FullPassSound.Fold
