import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Opt.Extracted.FoldDrivers

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Comparison canonicalization can replace blocks in the selected function.
The function's identity, types and the program-level tables stay unchanged. -/
theorem canon_cmps_shape {p out : ssa.SsaProgram} {fi : Usize} {fx facts' n}
    (run : opt.fold.canon_cmps p fi fx = ok (n, out, facts')) :
    ∃ f blocks, p.functions.val[fi.val]? = some f ∧
      out = { p with functions := p.functions.set fi { f with blocks } } := by
  unfold opt.fold.canon_cmps at run
  rw [bind_eq_ok] at run
  obtain ⟨f0, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨uses, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨f, put⟩, read, run⟩ := run
  obtain ⟨inside, atIndex, rfl⟩ := vidx_mut_ok _ _ _ _ read
  change Std.bind _ _ = ok (n, out, facts') at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨fx', blocks, n'⟩, _, run⟩ := run
  have shape := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
  exact ⟨f, blocks, by simp [List.getElem?_eq_getElem inside, atIndex], shape.symm⟩

/-- Folding instructions and pruning edges both preserve the program tables
used to resolve external references, closure entries and literals. -/
theorem fold_function_updates_only_functions {p out : ssa.SsaProgram} {fi fx useExec facts'}
    (run : opt.fold.fold_function p fi fx useExec = ok (out, facts')) :
    out = { p with functions := out.functions } := by
  unfold opt.fold.fold_function at run
  rw [bind_eq_ok] at run
  obtain ⟨fx', _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨original, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨defs, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨functions, final⟩, _, run⟩ := run
  change Std.bind _ _ = ok (out, facts') at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨sf1, put⟩, _, run⟩ := run
  change Std.bind _ _ = ok (out, facts') at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨_, sf2⟩, _, run⟩ := run
  have programEq : { p with functions := put sf2 } = out :=
    (Prod.mk.inj (Result.ok_injective run)).1
  subst out
  rfl

/-- The production peephole puts its one rewritten function back at the
same index. Other functions and the program tables retain their values. -/
theorem peephole_updates_one_function {p out : ssa.SsaProgram} {fi : Usize} {fx facts'}
    (run : opt.fold.peephole p fi fx = ok (out, facts')) :
    ∃ updated, out = { p with functions := p.functions.set fi updated } := by
  unfold opt.fold.peephole at run
  rw [bind_eq_ok] at run
  obtain ⟨original, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨graph, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨f, put⟩, read, run⟩ := run
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ read
  change Std.bind _ _ = ok (out, facts') at run
  rw [bind_eq_ok] at run
  obtain ⟨subst, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨origins, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨fx', id, modAtom, funAtom, arity, conv, params, rets, blocks, types, subst'⟩,
    _, run⟩ := run
  change Std.bind _ _ = ok (out, facts') at run
  rw [bind_eq_ok] at run
  obtain ⟨completeSubst, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨slice, restore⟩, _, run⟩ := run
  change Std.bind _ _ = ok (out, facts') at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨updated, finalSubst⟩, _, run⟩ := run
  exact ⟨updated, (Prod.mk.inj (Result.ok_injective run)).1.symm⟩

/-- The production solver rejects an empty body before consulting or updating
its fact rows. -/
theorem local_fixpoint_rejects_empty {p : ssa.SsaProgram} {fi : Usize} {fx}
    {f : ssa.SsaFunction}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      p.functions fi = ok f)
    (empty : f.blocks.val = []) :
    opt.fold.local_fixpoint p fi fx = ok (false, fx) := by
  have emptyLen : alloc.vec.Vec.len f.blocks = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [empty]
  simp [opt.fold.local_fixpoint, read, emptyLen]

/-- The production solver returns success only after the inductiveness
checker accepts the candidate for the selected function. -/
theorem local_fixpoint_checks_candidate {p : ssa.SsaProgram} {fi : Usize} {fx out}
    (run : opt.fold.local_fixpoint p fi fx = ok (true, out)) :
    ∃ f defs cv checkedFacts vals,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
        p.functions fi = ok f ∧
      opt.cfg.def_sites f = ok defs ∧
      opt.fold.local_inductive f (alloc.vec.Vec.deref p.literals)
        (alloc.vec.Vec.deref defs) (alloc.vec.Vec.deref cv)
        (alloc.vec.Vec.deref (checkedFacts : opt.facts.Facts).rets) = ok true ∧
      opt.fold.local_fixpoint_loop3 fi checkedFacts.vals (alloc.vec.Vec.len f.val_types)
        cv 0#usize = ok vals ∧
      out = { checkedFacts with vals } := by
  unfold opt.fold.local_fixpoint at run
  rw [bind_eq_ok] at run
  obtain ⟨f, read, run⟩ := run
  dsimp only at run
  split at run
  · simp at run
  · rw [bind_eq_ok] at run
    obtain ⟨g, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨defs, defSites, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨initial, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨known, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨counts, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨exec, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨⟨entered, exec'⟩, _, run⟩ := run
    change Std.bind _ _ = ok (true, out) at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨cv1, known1⟩, _, run⟩ := run
    change Std.bind _ _ = ok (true, out) at run
    rw [bind_eq_ok] at run
    obtain ⟨thresholds, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨⟨checkedFacts, cv2, known2⟩, _, run⟩ := run
    change Std.bind _ _ = ok (true, out) at run
    rw [bind_eq_ok] at run
    obtain ⟨cv, _, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨accepted, checked, run⟩ := run
    cases accepted with
    | false => simp at run
    | true =>
      change Std.bind _ _ = ok (true, out) at run
      rw [bind_eq_ok] at run
      obtain ⟨vals, update, run⟩ := run
      exact ⟨f, defs, cv, checkedFacts, vals, read, defSites, checked, update,
        (Prod.mk.inj (Result.ok_injective run)).2.symm⟩

end BeamcProofs.Opt.Extracted.FoldDrivers
