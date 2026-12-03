import BeamcProofs.Opt.FullPassSound.Fold.RederiveEdges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Spec (FullVal)
open FactsProofs (gamma)

/-- Every actual value at a non-entry block parameter comes through an
incoming edge with its corresponding production arm number. -/
def ParameterTransfer (realized : Nat → Nat → FullVal → Prop) (fi : Usize)
    (f : ssa.SsaFunction) (cfg : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))) (b : Usize)
    (block : ssa.SsaBlock) : Prop :=
  ∀ {facts : opt.facts.Facts} {k : Usize} {param : ssa.ValId}
    {incoming : alloc.vec.Vec (U32 × U32)},
    ValueFacts realized facts.vals →
    edges.val[b.val]? = some incoming →
    block.params.val[k.val]? = some param →
    ∃ values : U32 × U32 → FullVal → Prop,
      IncomingValid fi f cfg defs k facts values ∧
      ∀ {value}, realized fi.val param.val value →
        ∃ edge, edge ∈ incoming.val ∧ values edge value

private theorem rederive_parameter_step {realized : Nat → Nat → FullVal → Prop}
    {fi b k next : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {block : ssa.SsaBlock} {before after : opt.facts.Facts}
    (valid : ParameterTransfer realized fi f cfg defs edges b block)
    (sound : ValueFacts realized before.vals)
    (run : opt.fold.rederive_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges b block before k = ok (.cont (after, next))) :
    ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted ∧
      ∀ id, id ∉ block.params.val → storedValueFact after fi id = storedValueFact before fi id := by
  simp only [opt.fold.rederive_loop0_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i within
  rw [bind_eq_ok] at run
  obtain ⟨incoming, atEdge, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨middle, accumulated⟩, joined, run⟩ := run
  change k.val < block.params.val.length at within
  have paramAt : block.params.val[k.val]? = some block.params.val[k.val] :=
    List.getElem?_eq_getElem within
  obtain ⟨values, incomingValid, coverage⟩ := valid sound (vector_index.mp atEdge) paramAt
  have coverAll := rederive_edge_join incomingValid joined
  have sameFacts := coverAll.1
  have soundJoin : ∀ {edge : U32 × U32} {value : FullVal},
      edge ∈ incoming.val → values edge value →
      ∃ fact, accumulated = some fact ∧ gamma fact (factValue value) := coverAll.2
  subst middle
  cases accumulated with
  | none =>
    change Std.bind (ok before) _ = _ at run
    rw [bind_ok] at run
    change Std.bind (k + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    exact ⟨sound, rfl, rfl, rfl, fun _ _ => rfl⟩
  | some learned =>
    change Std.bind (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) block.params k) _) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨learnedTable, applied, run⟩ := run
    change Std.bind (k + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    rw [bind_eq_ok] at applied
    obtain ⟨param, indexParam, applied⟩ := applied
    have sameParam := Option.some.inj ((vector_index.mp indexParam).symm.trans paramAt)
    subst param
    simp only [lift, bind_ok] at applied
    rw [bind_eq_ok] at applied
    obtain ⟨oldRow, rowRead, applied⟩ := applied
    rw [bind_eq_ok] at applied
    obtain ⟨old, oldRead, applied⟩ := applied
    rw [bind_eq_ok] at applied
    obtain ⟨precise, meet, applied⟩ := applied
    rw [bind_eq_ok] at applied
    obtain ⟨⟨row, putRow⟩, rowMut, applied⟩ := applied
    let id := block.params.val[k.val]
    let index := UScalar.cast .Usize id
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      row index) _ = _ at applied
    rw [bind_eq_ok] at applied
    obtain ⟨⟨_, putFact⟩, factMut, applied⟩ := applied
    obtain ⟨storedInside, storedRow, rfl⟩ := vidx_mut_ok _ _ _ _ rowMut
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ factMut
    have read := vector_index.mp rowRead
    have sameRow := Option.some.inj (read.symm.trans
      (List.getElem?_eq_some_iff.mpr ⟨storedInside, storedRow.symm⟩))
    have rowsEq : before.vals.val[fi.val] = oldRow := storedRow.symm.trans sameRow.symm
    subst row
    cases Result.ok_injective applied
    refine ⟨?_, rfl, rfl, rfl, ?_⟩
    · change ValueFacts realized (before.vals.set fi (before.vals.val[fi.val].set index precise))
      rw [rowsEq]
      refine meet_value_facts sound read (vector_index.mp oldRead) ?_ meet
      intro v witnessed
      have indexValue : index.val = id.val := cast_usize id
      obtain ⟨edge, member, arrived⟩ := coverage (indexValue ▸ witnessed)
      obtain ⟨fact, knownFact, verified⟩ := soundJoin member arrived
      exact (Option.some.inj knownFact).symm ▸ verified
    · intro other separate
      have different : index.val ≠ other.val := by
        rw [show index.val = id.val from cast_usize id]
        intro same
        exact separate (UScalar.eq_of_val_eq same ▸ List.mem_of_getElem? paramAt)
      have original := List.getElem?_eq_getElem storedInside
      unfold storedValueFact
      change (before.vals.set fi (before.vals.val[fi.val].set index precise)).val[fi.val]?.bind
        (fun row => row.val[other.val]?) = before.vals.val[fi.val]?.bind (fun row => row.val[other.val]?)
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self storedInside, original]
      simp only [Option.bind_some, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]

theorem rederive_parameters_with_untouched_slots {realized : Nat → Nat → FullVal → Prop}
    {fi b k : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {block : ssa.SsaBlock} {before after : opt.facts.Facts} {instructions : alloc.vec.Vec ssa.SsaInstr}
    (valid : ParameterTransfer realized fi f cfg defs edges b block)
    (sound : ValueFacts realized before.vals)
    (run : opt.fold.rederive_loop0_loop0 fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges b block k = ok (after, instructions)) :
    (ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted ∧ instructions = block.instrs) ∧
    ∀ id, id ∉ block.params.val → storedValueFact after fi id = storedValueFact before fi id := by
  unfold opt.fold.rederive_loop0_loop0 at run
  let unchanged (facts : opt.facts.Facts) :=
    ValueFacts realized facts.vals ∧ facts.rets = before.rets ∧ facts.exec = before.exec ∧
      facts.accepted = before.accepted ∧
      ∀ id, id ∉ block.params.val → storedValueFact facts fi id = storedValueFact before fi id
  have done : unchanged after ∧ instructions = block.instrs := by
    refine Extracted.loop_partial _
      (fun state => unchanged state.1)
      (fun out => unchanged out.1 ∧ out.2 = block.instrs)
      ?_ _ ⟨sound, rfl, rfl, rfl, fun _ _ => rfl⟩ _ run
    rintro ⟨facts, index⟩ ⟨known, rets, exec, accepted, preserves⟩
    constructor
    · rintro ⟨last, code⟩ stop
      change opt.fold.rederive_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
        f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
        cfg.idom cfg.dom_pre cfg.dom_last defs edges b block facts index = ok (.done (last, code)) at stop
      simp only [opt.fold.rederive_loop0_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · cases Result.ok_injective stop
        exact ⟨⟨known, rets, exec, accepted, preserves⟩, rfl⟩
    · rintro ⟨actual, next⟩ step
      obtain ⟨known', rets', exec', accepted', preserves'⟩ := rederive_parameter_step valid known step
      exact ⟨known', rets'.trans rets, exec'.trans exec, accepted'.trans accepted,
        fun id outside => (preserves' id outside).trans (preserves id outside)⟩
  obtain ⟨⟨known, rets, exec, accepted, preserves⟩, code⟩ := done
  exact ⟨⟨known, rets, exec, accepted, code⟩, preserves⟩

theorem rederive_parameters {realized : Nat → Nat → FullVal → Prop}
    {fi b k : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {block : ssa.SsaBlock} {before after : opt.facts.Facts} {instructions : alloc.vec.Vec ssa.SsaInstr}
    (valid : ParameterTransfer realized fi f cfg defs edges b block)
    (sound : ValueFacts realized before.vals)
    (run : opt.fold.rederive_loop0_loop0 fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges b block k = ok (after, instructions)) :
    ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted ∧ instructions = block.instrs :=
  (rederive_parameters_with_untouched_slots valid sound run).1

private theorem rederive_parameter_range_step
    {fi b k next : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {block : ssa.SsaBlock} {before after : opt.facts.Facts}
    (known : FactsWellFormed before)
    (run : opt.fold.rederive_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges b block before k = ok (.cont (after, next))) :
    FactsWellFormed after := by
  simp only [opt.fold.rederive_loop0_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i within
  rw [bind_eq_ok] at run
  obtain ⟨incoming, atEdge, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨middle, accumulated⟩, joined, run⟩ := run
  change k.val < block.params.val.length at within
  have paramAt : block.params.val[k.val]? = some block.params.val[k.val] :=
    List.getElem?_eq_getElem within
  obtain ⟨sameFacts, joinedRange⟩ := rederive_edge_join_ranges known.1 joined
  subst middle
  cases accumulated with
  | none =>
    change Std.bind (ok before) _ = _ at run
    rw [bind_ok] at run
    change Std.bind (k + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    exact known
  | some learned =>
    change Std.bind (Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) block.params k) _) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨learnedTable, applied, run⟩ := run
    change Std.bind (k + 1#usize) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨_, _, run⟩ := run
    cases Result.ok_injective run
    rw [bind_eq_ok] at applied
    obtain ⟨param, indexParam, applied⟩ := applied
    have sameParam := Option.some.inj ((vector_index.mp indexParam).symm.trans paramAt)
    subst param
    simp only [lift, bind_ok] at applied
    rw [bind_eq_ok] at applied
    obtain ⟨oldRow, rowRead, applied⟩ := applied
    rw [bind_eq_ok] at applied
    obtain ⟨old, oldRead, applied⟩ := applied
    rw [bind_eq_ok] at applied
    obtain ⟨precise, meet, applied⟩ := applied
    rw [bind_eq_ok] at applied
    obtain ⟨⟨row, putRow⟩, rowMut, applied⟩ := applied
    let id := block.params.val[k.val]
    let index := UScalar.cast .Usize id
    change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
      row index) _ = _ at applied
    rw [bind_eq_ok] at applied
    obtain ⟨⟨_, putFact⟩, factMut, applied⟩ := applied
    obtain ⟨storedInside, storedRow, rfl⟩ := vidx_mut_ok _ _ _ _ rowMut
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ factMut
    have read := vector_index.mp rowRead
    have sameRow := Option.some.inj (read.symm.trans
      (List.getElem?_eq_some_iff.mpr ⟨storedInside, storedRow.symm⟩))
    have rowsEq : before.vals.val[fi.val] = oldRow := storedRow.symm.trans sameRow.symm
    subst row
    cases Result.ok_injective applied
    refine ⟨?_, known.2⟩
    change FactRowsWellFormed (before.vals.set fi (before.vals.val[fi.val].set index precise))
    rw [rowsEq]
    exact set_slot_facts (holds := fun _ _ => FactWellFormed) known.1 read (vector_index.mp oldRead)
      (meet_well_formed (known.1 read (vector_index.mp oldRead)) (joinedRange rfl) meet)


/-- The parameter sweep keeps the checked range table well formed by
joining precisely the eligible incoming facts and meeting the recorded slot. -/
theorem rederive_parameter_ranges
    {fi b k : Usize} {f : ssa.SsaFunction} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))}
    {block : ssa.SsaBlock} {before after : opt.facts.Facts} {instructions : alloc.vec.Vec ssa.SsaInstr}
    (known : FactsWellFormed before)
    (run : opt.fold.rederive_loop0_loop0 fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges b block k = ok (after, instructions)) :
    FactsWellFormed after := by
  unfold opt.fold.rederive_loop0_loop0 at run
  refine Extracted.loop_partial _ (fun (state : opt.facts.Facts × Usize) => FactsWellFormed state.1)
    (fun out => FactsWellFormed out.1) ?_ _ known _ run
  rintro ⟨facts, index⟩ valid
  constructor
  · rintro ⟨last, code⟩ stop
    change opt.fold.rederive_loop0_loop0.body fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types cfg.succs cfg.preds cfg.rpo cfg.rpo_index
      cfg.idom cfg.dom_pre cfg.dom_last defs edges b block facts index = ok (.done (last, code)) at stop
    simp only [opt.fold.rederive_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact valid
  · rintro ⟨actual, next⟩ advanced
    exact rederive_parameter_range_step (f := f) (cfg := cfg) valid advanced

end BeamcProofs.Opt.FullPassSound.Fold
