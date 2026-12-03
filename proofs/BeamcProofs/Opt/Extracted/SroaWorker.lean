import BeamcProofs.Opt.Extracted.SroaReturns

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (read_row open_row written_row Blocks Functions)
open MergeBlocks (clone_term)

/-- An accepted tuple lookup supplies the exact vector passed to the new
multi-return instruction. -/
theorem returns_tuple_elems {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {value : ssa.ValId} {arity : U32}
    (check : opt.sroa.returns_tuple f defs value arity = ok true) :
    ∃ elems, opt.sroa.tuple_elems f defs value = ok (some elems) ∧ elems.val.length = arity.val := by
  unfold opt.sroa.returns_tuple at check
  obtain ⟨result, lookup, check⟩ := (bind_eq_ok _ _ _).mp check
  cases result with
  | none => simp at check
  | some elems =>
    simp only [lift, bind_ok] at check
    have eq : elems.len = UScalar.cast .Usize arity := by simpa using check
    exact ⟨elems, lookup, by simpa using congrArg UScalar.val eq⟩

/-- The worker retains the original instruction rows. Its accepted
singleton return is replaced by the constructor's operands in order. -/
inductive WorkerReturn (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (arity : U32) (source : ssa.SsaBlock) : ssa.SsaBlock → Prop where
  | retained : opt.sroa.return_value source.term = ok (true, none) →
      WorkerReturn f defs arity source source
  | elements {value values elems} : source.term = .Return values → values.val = [value] →
      opt.sroa.tuple_elems f defs.deref value = ok (some elems) → elems.val.length = arity.val →
      WorkerReturn f defs arity source { source with term := .Return elems }

theorem WorkerReturn.keeps_code {f defs arity source target}
    (row : WorkerReturn f defs arity source target) :
    target.id = source.id ∧ target.params = source.params ∧ target.instrs = source.instrs := by
  cases row <;> exact ⟨rfl, rfl, rfl⟩

private theorem WorkerReturn.write_row {functions : Functions} {facts : opt.facts.Facts} {fi : Usize}
    {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite} {arity : U32}
    {before after : Blocks} {initial final : alloc.vec.Vec (Option witness.ValFact)}
    {i j : Usize} {row : ssa.SsaBlock}
    (rowRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) before i = ok row)
    (fnRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi = ok f)
    (site : TupleTerminator f defs arity row.term)
    (run : opt.sroa.apply_one_loop1.body functions facts fi defs before initial i = ok (.cont (after, final, j))) :
    ∃ next, after = before.set i next ∧ WorkerReturn f defs arity row next ∧ j.val = i.val + 1 := by
  simp only [opt.sroa.apply_one_loop1.body] at run
  split at run
  · rw [rowRead, bind_ok, clone_term, bind_ok] at run
    cases site with
    | other permitted =>
      cases kind : row.term <;> simp only [kind] at run permitted
      case Return values =>
        simp only [opt.sroa.return_value] at permitted
        split at permitted <;> simp [bind_eq_ok] at permitted
      all_goals try solve | simp [opt.sroa.return_value] at permitted
      all_goals
        obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
        have inside := (List.getElem?_eq_some_iff.mp (read_row rowRead)).1
        have unchanged : before.set i row = before := by
          apply alloc.vec.Vec.ext
          rw [alloc.vec.Vec.set_val_eq]
          have eq := (List.getElem?_eq_some_iff.mp (read_row rowRead)).2
          rw [← eq, List.set_getElem_self inside]
        exact ⟨row, unchanged.symm, .retained (by simpa [kind] using permitted), add1_ok _ _ inc⟩
    | tuple probed check =>
      obtain ⟨_, values, endTerm, single⟩ := return_value_sound probed
      obtain ⟨elems, lookup, width⟩ := returns_tuple_elems check
      rw [endTerm] at run
      change Std.bind (alloc.vec.Vec.index _ functions fi) _ = _ at run
      rw [fnRead, bind_ok] at run
      obtain ⟨id, readId, run⟩ := (bind_eq_ok _ _ _).mp run
      have actual := read_row readId
      change values.val[0]? = some id at actual
      rw [single] at actual
      simp only [List.getElem?_cons_zero, Option.some.injEq] at actual
      subst id
      rw [lookup, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨insert, put⟩, openBlk, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨atRow, rfl⟩ := open_row openBlk
      have eq := Option.some.inj (atRow.symm.trans (read_row rowRead))
      subst insert
      exact ⟨_, rfl, .elements endTerm single lookup width, add1_ok _ _ inc⟩
  · cases Result.ok_injective run

private structure ReturnRows (f : ssa.SsaFunction) (candidate : TupleCandidate f arity)
    (out : Blocks) (cursor : Usize) : Prop where
  length : out.val.length = f.blocks.val.length
  bound : cursor.val ≤ f.blocks.val.length
  later : ∀ i, cursor.val ≤ i → out.val[i]? = f.blocks.val[i]?
  earlier : ∀ i source, i < cursor.val → f.blocks.val[i]? = some source →
    ∃ target, out.val[i]? = some target ∧ WorkerReturn f candidate.definitions arity source target

/-- The actual worker return loop certifies the output block at every
original index, with all tuple operands in their original order. -/
theorem worker_return_rows {functions : Functions} {facts : opt.facts.Facts} {fi : Usize}
    {f : ssa.SsaFunction} {arity : U32} (candidate : TupleCandidate f arity)
    {out : Blocks} {initial final : alloc.vec.Vec (Option witness.ValFact)}
    (fn : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions fi = ok f)
    (run : opt.sroa.apply_one_loop1 functions facts fi f.blocks candidate.definitions initial 0#usize = ok (out, final)) :
    out.val.length = f.blocks.val.length ∧ ∀ (j : Nat) source, f.blocks.val[j]? = some source →
      ∃ target, out.val[j]? = some target ∧ WorkerReturn f candidate.definitions arity source target := by
  unfold opt.sroa.apply_one_loop1 at run
  refine loop_partial _ (fun (blocks, _, i) => ReturnRows f candidate blocks i)
    (fun (blocks, _) => blocks.val.length = f.blocks.val.length ∧ ∀ (j : Nat) source, f.blocks.val[j]? = some source →
      ∃ target, blocks.val[j]? = some target ∧ WorkerReturn f candidate.definitions arity source target)
    ?_ _ ?_ _ run
  · rintro ⟨blocks, retFacts, i⟩ prior
    constructor
    · intro result stop
      have noMore : ¬ i < blocks.len := by
        intro inside
        simp only [opt.sroa.apply_one_loop1.body, inside, ite_true] at stop
        obtain ⟨row, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        rw [clone_term, bind_ok] at stop
        cases endTerm : row.term <;> simp [endTerm, bind_eq_ok] at stop
        obtain ⟨_, _, _, _, elems, _, impossible⟩ := stop
        cases elems <;> simp [bind_eq_ok] at impossible
      have endPos : i.val = f.blocks.val.length := by
        have le := prior.bound
        have width := prior.length
        scalar_tac
      simp only [opt.sroa.apply_one_loop1.body, noMore, ite_false] at stop
      cases Result.ok_injective stop
      refine ⟨prior.length, ?_⟩
      intro j source atJ
      have inside := (List.getElem?_eq_some_iff.mp atJ).1
      exact prior.earlier j source (by omega) atJ
    · rintro ⟨blocks', retFacts', j⟩ step
      have inside : i < blocks.len := by
        by_contra stop
        simp [opt.sroa.apply_one_loop1.body, stop] at step
      obtain ⟨row, read, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (alloc.vec.Vec.index_usize_spec blocks i inside)
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) blocks i = ok row at read
      have sourceAt := (prior.later i.val (Nat.le_refl _)).symm.trans (read_row read)
      have allowed := candidate.terminators row (List.mem_of_getElem? sourceAt)
      obtain ⟨new, set, changed, next⟩ := WorkerReturn.write_row read fn allowed step
      have inOriginal := (List.getElem?_eq_some_iff.mp sourceAt).1
      have inBlocks := (List.getElem?_eq_some_iff.mp (read_row read)).1
      refine ⟨by simp [set, alloc.vec.Vec.set_val_eq, prior.length], by omega, ?_, ?_⟩
      · intro k later
        rw [set, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ k)]
        exact prior.later k (by omega)
      · intro k source previous atK
        by_cases past : k < i.val
        · obtain ⟨target, atTarget, relation⟩ := prior.earlier k source past atK
          exact ⟨target, by rwa [set, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ k)], relation⟩
        · have eq : k = i.val := by omega
          subst k
          rw [sourceAt] at atK
          cases atK
          exact ⟨new, by rw [set, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inBlocks], changed⟩
  · refine ⟨rfl, by scalar_tac, fun _ _ => rfl, ?_⟩
    intro j _ bound
    scalar_tac

end BeamcProofs.Opt.Extracted.Sroa
