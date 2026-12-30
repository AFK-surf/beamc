import BeamcProofs.Opt.FullPassSound.Fold.LocalSeeds
import BeamcProofs.Opt.FullPassSound.Fold.LocalSeedRepair
import BeamcProofs.Opt.FullPassSound.Fold.RederiveInstructions

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

abbrev LocalCandidateProperty := List witness.ValFact → opt.util.BitSet → Prop

def LocalUpdateRule (holds : LocalCandidateProperty) (factFits : witness.ValFact → Prop) : Prop :=
  ∀ {before after : Slice witness.ValFact} {known marks : opt.util.BitSet}
    {incoming : witness.ValFact} {dst : ssa.ValId} {counts updated : Slice U32}
    {th : Slice I64} {changed : Bool},
    holds before.val known → factFits incoming →
    opt.fold.upd before known counts dst incoming th = ok (changed, after, marks, updated) →
    holds after.val marks

/-- Each clause follows a writer in the actual local-solver loop. -/
structure LocalSolverInvariant (f : ssa.SsaFunction) (lits : alloc.vec.Vec ssa.LitNode)
    (installed : opt.facts.Facts) (holds : LocalCandidateProperty) (factFits : witness.ValFact → Prop) : Prop where
  update : LocalUpdateRule holds factFits
  transfer : ∀ {row column : Nat} {block : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    {table : alloc.vec.Vec witness.ValFact} {known : opt.util.BitSet} {out : alloc.vec.Vec witness.ValFact}
    {slot : Nat} {result : witness.ValFact},
    holds table.val known → f.blocks.val[row]? = some block → block.instrs.val[column]? = some opcode →
    opt.facts.transfer f lits.deref opcode table.deref installed.rets.deref (alloc.vec.Vec.new _) = ok out →
    out.val[slot]? = some result → factFits result
  edge : ∀ {table current : alloc.vec.Vec witness.ValFact} {known marks : opt.util.BitSet}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {term : ssa.SsaTerm} {arm : U32}
    {edge : opt.facts.EdgeRefine} {arg : ssa.ValId} {value : witness.ValFact},
    holds table.val known → opt.facts.refine_arm f defs.deref table.deref term arm = ok edge →
    holds current.val marks → opt.facts.edge_arg_fact edge current.deref arg = ok value → factFits value
  repair : ∀ {nb : Usize} {table revised : alloc.vec.Vec witness.ValFact} {known marks enabled : opt.util.BitSet}
    {dsts resultDsts : alloc.vec.Vec ssa.ValId} {fixed : Bool},
    holds table.val known →
    opt.fold.local_fixpoint_loop1_loop1 f.blocks nb table known enabled dsts false 0#usize =
      ok (revised, marks, resultDsts, fixed) →
    holds revised.val marks

private theorem local_definition_updates {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {before after : alloc.vec.Vec witness.ValFact} {known marks : opt.util.BitSet}
    {counts nextCounts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64} {out : alloc.vec.Vec witness.ValFact}
    {ds : alloc.vec.Vec ssa.ValId} {changed nextChanged : Bool} {q : Usize}
    (update : LocalUpdateRule holds factFits) (prior : holds before.val known)
    (resultsFit : ∀ {i : Nat} {value : witness.ValFact}, out.val[i]? = some value → factFits value)
    (ran : opt.fold.local_fixpoint_loop1_loop0_loop0_loop0_loop0 before known counts th out ds changed q =
      ok (after, marks, nextCounts, nextChanged)) :
    holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0_loop0_loop0 at ran
  refine Extracted.loop_partial _ (fun st => holds st.1.val st.2.1)
    (fun st => holds st.1.val st.2.1) ?_ _ prior _ ran
  rintro ⟨current, seen, count, set, index⟩ covers
  constructor
  · rintro ⟨table, flags, rest, dirty⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop0_loop0.body] at stopped
    split at stopped
    · split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact covers
    · cases Result.ok_injective stopped
      exact covers
  · rintro ⟨table, flags, rest, dirty, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop0_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at advanced
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) ds index) _ = _ at advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨dest, _, incoming, found, ⟨altered, written, marked, newCounts⟩, updated, advanced⟩ := advanced
    have sound := update covers (resultsFit (vector_index.mp found)) updated
    change Std.bind (if altered = true then
      ok ((⟨written⟩ : alloc.vec.Vec witness.ValFact), (⟨newCounts⟩ : alloc.vec.Vec U32), true)
      else ok (⟨written⟩, ⟨newCounts⟩, set)) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨⟨newTable, countAfter, flagAfter⟩, reassembled, advanced⟩ := advanced
    change Std.bind (index + 1#usize) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨_, _, advanced⟩ := advanced
    cases Result.ok_injective advanced
    split at reassembled <;> cases Result.ok_injective reassembled <;> exact sound

private theorem local_edge_updates {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {before after : alloc.vec.Vec witness.ValFact} {known marks : opt.util.BitSet}
    {counts nextCounts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64}
    {changed nextChanged : Bool} {q : Usize} {edge : opt.facts.EdgeRefine}
    {args params : alloc.vec.Vec ssa.ValId}
    (update : LocalUpdateRule holds factFits) (prior : holds before.val known)
    (edgeValues : ∀ {current : alloc.vec.Vec witness.ValFact} {marks : opt.util.BitSet}
      {arg : ssa.ValId} {value : witness.ValFact}, holds current.val marks →
      opt.facts.edge_arg_fact edge current.deref arg = ok value → factFits value)
    (ran : opt.fold.local_fixpoint_loop1_loop0_loop0_loop1_loop0 before known counts th changed
      edge.feasible edge.n edge.vals edge.facts args params q = ok (after, marks, nextCounts, nextChanged)) :
    holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0_loop1_loop0 at ran
  refine Extracted.loop_partial _ (fun st => holds st.1.val st.2.1)
    (fun st => holds st.1.val st.2.1) ?_ _ prior _ ran
  rintro ⟨current, seen, count, set, index⟩ covers
  constructor
  · rintro ⟨table, flags, rest, dirty⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop1_loop0.body] at stopped
    split at stopped
    · split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact covers
    · cases Result.ok_injective stopped
      exact covers
  · rintro ⟨table, flags, rest, dirty, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop1_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨arg, _, advanced⟩ := advanced
    change Std.bind (opt.facts.edge_arg_fact _ current.deref arg) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨incoming, read, advanced⟩ := advanced
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at advanced
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) params index) _ = _ at advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨dest, _, ⟨altered, written, marked, newCounts⟩, updated, advanced⟩ := advanced
    have sound := update covers (edgeValues covers read) updated
    change Std.bind (if altered = true then
      ok ((⟨written⟩ : alloc.vec.Vec witness.ValFact), (⟨newCounts⟩ : alloc.vec.Vec U32), true)
      else ok (⟨written⟩, ⟨newCounts⟩, set)) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨⟨newTable, countAfter, flagAfter⟩, reassembled, advanced⟩ := advanced
    change Std.bind (index + 1#usize) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨_, _, advanced⟩ := advanced
    cases Result.ok_injective advanced
    split at reassembled <;> cases Result.ok_injective reassembled <;> exact sound


private theorem local_arms_updates {f : ssa.SsaFunction} {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {lits : alloc.vec.Vec ssa.LitNode} {fx : opt.facts.Facts}
    {before after : alloc.vec.Vec witness.ValFact} {known marks : opt.util.BitSet}
    {counts nextCounts : alloc.vec.Vec U32} {exec nextExec : opt.util.BitSet} {th : alloc.vec.Vec I64}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {st : ssa.SsaTerm}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {changed nextChanged : Bool} {index : Usize}
    (valid : LocalSolverInvariant f lits fx holds factFits) (prior : holds before.val known)
    (ran : opt.fold.local_fixpoint_loop1_loop0_loop0_loop1 f.id f.mod_atom f.fun_atom f.arity
      f.conv f.param_types f.ret_types f.blocks f.val_types defs before known counts exec th changed
      st arms index = ok (after, marks, nextCounts, nextExec, nextChanged)) :
    holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0_loop1 at ran
  refine Extracted.loop_partial _ (fun st => holds st.1.val st.2.1)
    (fun st => holds st.1.val st.2.1) ?_ _ prior _ ran
  rintro ⟨current, seen, count, executable, dirty, position⟩ covers
  constructor
  · rintro ⟨table, flags, others, enabled, set⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop1.body] at stopped
    split at stopped
    · simp only [bind_eq_ok] at stopped
      obtain ⟨⟨arm, destination⟩, _, stopped⟩ := stopped
      change Std.bind (opt.facts.refine_arm f defs.deref current.deref st arm) _ = _ at stopped
      rw [bind_eq_ok] at stopped
      obtain ⟨refineEdge, _, stopped⟩ := stopped
      split at stopped
      · simp only [bind_eq_ok] at stopped
        obtain ⟨_, _, ⟨fresh, marked⟩, _, stopped⟩ := stopped
        change Std.bind (if fresh = true then ok true else ok dirty) _ = _ at stopped
        simp only [bind_eq_ok] at stopped
        obtain ⟨_, _, _, _, allKnown, _, stopped⟩ := stopped
        cases allKnown <;> simp [bind_eq_ok] at stopped
      · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact covers
  · rintro ⟨table, flags, nextCount, enabled, set, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop1.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨⟨arm, destination⟩, _, advanced⟩ := advanced
    change Std.bind (opt.facts.refine_arm f defs.deref current.deref st arm) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨refineEdge, refined, advanced⟩ := advanced
    split at advanced
    swap
    · rw [bind_eq_ok] at advanced
      obtain ⟨_, _, advanced⟩ := advanced
      cases Result.ok_injective advanced
      exact covers
    simp only [bind_eq_ok] at advanced
    obtain ⟨_, _, ⟨fresh, marked⟩, _, advanced⟩ := advanced
    change Std.bind (if fresh = true then ok true else ok dirty) _ = _ at advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨changed1, _, args, _, allKnown, _, advanced⟩ := advanced
    cases allKnown
    · rw [ite_eq_right Bool.false_ne_true] at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨_, _, advanced⟩ := advanced
      cases Result.ok_injective advanced
      exact covers
    · rw [ite_eq_left rfl] at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨_, _, destinationBlock, _, params, _, ⟨processed, newSeen, counts, changed2⟩,
        processedEdge, advanced⟩ := advanced
      change Std.bind (position + 1#usize) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨_, _, advanced⟩ := advanced
      cases Result.ok_injective advanced
      exact local_edge_updates valid.update covers (fun current read => valid.edge covers refined current read) processedEdge

private theorem local_instruction_updates {f : ssa.SsaFunction} {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {lits : alloc.vec.Vec ssa.LitNode} {fx outputFacts : opt.facts.Facts} {block : ssa.SsaBlock} {row : Nat}
    {before after out nextOut : alloc.vec.Vec witness.ValFact} {known marks exec nextExec : opt.util.BitSet}
    {counts nextCounts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64}
    {ds us nextDs nextUs : alloc.vec.Vec ssa.ValId} {changed nextChanged : Bool}
    {index : Usize} {term : ssa.SsaTerm}
    (atBlock : f.blocks.val[row]? = some block)
    (valid : LocalSolverInvariant f lits fx holds factFits) (prior : holds before.val known)
    (ran : opt.fold.local_fixpoint_loop1_loop0_loop0_loop0 lits fx f.id f.mod_atom f.fun_atom f.arity
      f.conv f.param_types f.ret_types f.blocks f.val_types before known counts exec th out ds us changed
      block index = ok (outputFacts, after, marks, nextCounts, nextExec, nextOut, nextDs, nextUs,
        nextChanged, term)) :
    outputFacts = fx ∧ holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0_loop0 at ran
  refine Extracted.loop_partial _ (fun st => holds st.1.val st.2.1)
    (fun st => st.1 = fx ∧ holds st.2.1.val st.2.2.1) ?_ _ prior _ ran
  rintro ⟨current, seen, count, executable, results, destinations, uses, dirty, position⟩ covers
  constructor
  · rintro ⟨facts, table, flags, rest, enabled, inferred, wrote, read, set, stoppedTerm⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop0.body] at stopped
    split at stopped
    · simp only [bind_eq_ok] at stopped
      obtain ⟨instruction, _, exit, _, ⟨active, changed1⟩, _, stopped⟩ := stopped
      change Std.bind (alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone uses 0#usize 0#u32) _ = _ at stopped
      simp only [bind_eq_ok] at stopped
      obtain ⟨_, _, _, _, allKnown, _, stopped⟩ := stopped
      cases allKnown <;> simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨rfl, covers⟩
  · rintro ⟨table, flags, rest, enabled, inferred, wrote, read, set, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨instruction, atInstruction, exit, _, ⟨active, changed1⟩, _, advanced⟩ := advanced
    change Std.bind (alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone uses 0#usize 0#u32) _ = _ at advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨_, _, _, _, allKnown, _, advanced⟩ := advanced
    cases allKnown
    · rw [ite_eq_right Bool.false_ne_true, bind_eq_ok] at advanced
      obtain ⟨_, _, advanced⟩ := advanced
      cases Result.ok_injective advanced
      exact covers
    · rw [ite_eq_left rfl] at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨cleared, empty, _, _, result, transfer, _, _, ⟨processed, newSeen, newCounts, changed2⟩,
        update, advanced⟩ := advanced
      have emptyResults := reset_vector witness.ValFact.Insts.CoreCloneClone .Any rfl empty
      cases emptyResults
      change Std.bind (position + 1#usize) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨_, _, advanced⟩ := advanced
      cases Result.ok_injective advanced
      exact local_definition_updates valid.update covers
        (fun read => valid.transfer covers atBlock (vector_index.mp atInstruction) transfer read) update


private def localTermGuard (known : opt.util.BitSet) (term : ssa.SsaTerm) :
    Result (ssa.SsaTerm × Bool) :=
  match term with
  | .Return _ => ok (term, true)
  | .Jump _ _ => ok (term, true)
  | .Branch cond yes ys no ns => do
    let slot ← lift (UScalar.cast .Usize cond)
    let found ← opt.util.BitSet.contains known slot
    ok (.Branch cond yes ys no ns, found)
  | .TailCallDirect _ _ => ok (term, true)
  | .Raise _ _ => ok (term, true)
  | .Unreachable => ok (.Unreachable, true)
  | .Switch val kind cases fallback args => do
    let slot ← lift (UScalar.cast .Usize val)
    let found ← opt.util.BitSet.contains known slot
    ok (.Switch val kind cases fallback args, found)
  | .TailCallApply _ _ _ => ok (term, true)
  | .TailCallFun _ _ => ok (term, true)
  | .TailCallBif _ _ _ => ok (term, true)

private theorem local_rpo_updates {f : ssa.SsaFunction} {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {lits : alloc.vec.Vec ssa.LitNode} {fx outputFacts : opt.facts.Facts} {cfg geometry : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite}
    {before after out nextOut : alloc.vec.Vec witness.ValFact} {known marks exec nextExec : opt.util.BitSet}
    {counts nextCounts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64}
    {ds us nextDs nextUs : alloc.vec.Vec ssa.ValId} {changed nextChanged : Bool} {index : Usize}
    (valid : LocalSolverInvariant f lits fx holds factFits) (prior : holds before.val known)
    (ran : opt.fold.local_fixpoint_loop1_loop0_loop0 lits fx f.id f.mod_atom f.fun_atom f.arity
      f.conv f.param_types f.ret_types f.blocks f.val_types cfg defs before known counts exec th out ds us changed index =
      ok (outputFacts, geometry.succs, geometry.preds, geometry.rpo, geometry.rpo_index, geometry.idom,
        geometry.dom_pre, geometry.dom_last, after, marks, nextCounts, nextExec, nextOut, nextDs, nextUs,
        nextChanged)) :
    outputFacts = fx ∧ holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0 at ran
  refine Extracted.loop_partial _
    (fun st => st.1 = fx ∧ holds st.2.1.val st.2.2.1)
    (fun st => st.1 = fx ∧ holds st.2.2.2.2.2.2.2.2.1.val st.2.2.2.2.2.2.2.2.2.1)
    ?_ _ ⟨rfl, prior⟩ _ ran
  rintro ⟨entryFacts, current, seen, count, executable, results, destinations, uses, dirty, position⟩ ⟨eq, covers⟩
  constructor
  · rintro ⟨facts, succs, preds, order, rowIndex, idom, pre, last, table, flags, rest,
      enabled, inferred, wrote, read, set⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0.body] at stopped
    split at stopped
    · simp only [bind_eq_ok] at stopped
      obtain ⟨_, _, _, _, enabledRow, _, stopped⟩ := stopped
      cases enabledRow
      · simp [bind_eq_ok] at stopped
      · rw [ite_eq_left rfl] at stopped
        simp only [bind_eq_ok] at stopped
        obtain ⟨_, _, ⟨outFacts, newCurrent, newKnown, newCounts, newExec, newResults,
            newDsts, newUses, newChanged, term⟩, _, stopped⟩ := stopped
        change Std.bind (localTermGuard newKnown term) _ = _ at stopped
        rw [bind_eq_ok] at stopped
        obtain ⟨⟨selected, guard⟩, _, stopped⟩ := stopped
        change (if guard = true then _ else _) = _ at stopped
        split at stopped <;> simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨eq, covers⟩
  · rintro ⟨facts, table, flags, rest, enabled, inferred, wrote, read, set, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨_, _, _, _, enabledRow, _, advanced⟩ := advanced
    cases enabledRow
    · rw [ite_eq_right Bool.false_ne_true] at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨_, _, advanced⟩ := advanced
      cases Result.ok_injective advanced
      exact ⟨eq, covers⟩
    · rw [ite_eq_left rfl] at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨block, atBlock, ⟨outFacts, newCurrent, newKnown, newCounts, newExec, newResults,
          newDsts, newUses, newChanged, term⟩, instructionLoop, advanced⟩ := advanced
      change entryFacts = fx at eq
      subst entryFacts
      have checked := local_instruction_updates (f := f) (vector_index.mp atBlock) valid covers instructionLoop
      change Std.bind (localTermGuard newKnown term) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨⟨selected, guard⟩, _, advanced⟩ := advanced
      change (if guard = true then _ else _) = _ at advanced
      split at advanced
      swap
      · change Std.bind (position + 1#usize) _ = _ at advanced
        rw [bind_eq_ok] at advanced
        obtain ⟨_, _, advanced⟩ := advanced
        cases Result.ok_injective advanced
        exact checked
      · change Std.bind (opt.ir.term_arms selected (alloc.vec.Vec.new (U32 × ssa.BlockId))) _
          = _ at advanced
        simp only [bind_eq_ok] at advanced
        obtain ⟨arms, _, ⟨resulting, marksAfter, newCountsAfter, newExecAfter, didChange⟩, armLoop, advanced⟩ := advanced
        change Std.bind (position + 1#usize) _ = _ at advanced
        rw [bind_eq_ok] at advanced
        obtain ⟨_, _, advanced⟩ := advanced
        cases Result.ok_injective advanced
        exact ⟨checked.1, local_arms_updates (f := f) valid checked.2 armLoop⟩

private theorem local_iterations {f : ssa.SsaFunction} {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {lits : alloc.vec.Vec ssa.LitNode} {fx outputFacts : opt.facts.Facts} {cfg geometry : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {nb index : Usize}
    {before after out nextOut : alloc.vec.Vec witness.ValFact} {known marks exec nextExec : opt.util.BitSet}
    {counts nextCounts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64}
    {ds us nextDs nextUs : alloc.vec.Vec ssa.ValId} {changed : Bool}
    (valid : LocalSolverInvariant f lits fx holds factFits) (prior : holds before.val known)
    (ran : opt.fold.local_fixpoint_loop1_loop0 lits fx f.id f.mod_atom f.fun_atom f.arity
      f.conv f.param_types f.ret_types f.blocks f.val_types nb cfg defs before known counts exec th out ds us changed index =
      ok (outputFacts, geometry, after, marks, nextCounts, nextExec, nextOut, nextDs, nextUs)) :
    outputFacts = fx ∧ holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1_loop0 at ran
  refine Extracted.loop_partial _
    (fun st => st.1 = fx ∧ holds st.2.2.1.val st.2.2.2.1)
    (fun st => st.1 = fx ∧ holds st.2.2.1.val st.2.2.2.1)
    ?_ _ ⟨rfl, prior⟩ _ ran
  rintro ⟨entryFacts, graph, current, seen, count, executable, results, destinations, uses, dirty, position⟩ ⟨eq, covers⟩
  constructor
  · rintro ⟨facts, resultGraph, table, flags, rest, enabled, inferred, wrote, read⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1_loop0.body] at stopped
    split at stopped
    · simp only [bind_eq_ok] at stopped
      obtain ⟨_, _, _, _, stopped⟩ := stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact ⟨eq, covers⟩
    · cases Result.ok_injective stopped
      exact ⟨eq, covers⟩
  · rintro ⟨facts, resultGraph, table, flags, rest, enabled, inferred, wrote, read, set, next⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1_loop0.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨_, _, _, _, advanced⟩ := advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    simp only [bind_eq_ok] at advanced
    obtain ⟨_, _, ⟨newFacts, succs, preds, rpo, rpoIndex, idom, pre, last, result, resultKnown,
      resultCounts, resultExec, resultOut, resultDs, resultUs, resultChanged⟩, update, advanced⟩ := advanced
    change entryFacts = fx at eq
    subst entryFacts
    have proceeded := local_rpo_updates (f := f) (geometry := ⟨succs, preds, rpo, rpoIndex, idom, pre, last⟩)
      valid covers update
    cases Result.ok_injective advanced
    exact proceeded

/-- Track a property of the production solver table through all iterations and repairs. -/
theorem local_solver_invariant {f : ssa.SsaFunction} {holds : LocalCandidateProperty} {factFits : witness.ValFact → Prop}
    {lits : alloc.vec.Vec ssa.LitNode} {fx outputFacts : opt.facts.Facts} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {nb : Usize} {round : I32} {outer : Bool}
    {before after out : alloc.vec.Vec witness.ValFact} {known marks exec : opt.util.BitSet}
    {counts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64} {ds us : alloc.vec.Vec ssa.ValId}
    (valid : LocalSolverInvariant f lits fx holds factFits) (prior : holds before.val known)
    (ran : opt.fold.local_fixpoint_loop1 lits fx f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types nb cfg defs before known counts exec th out ds us round outer =
      ok (outputFacts, after, marks)) :
    outputFacts = fx ∧ holds after.val marks := by
  unfold opt.fold.local_fixpoint_loop1 at ran
  refine Extracted.loop_partial _
    (fun st => st.1 = fx ∧ holds st.2.2.1.val st.2.2.2.1)
    (fun st => st.1 = fx ∧ holds st.2.1.val st.2.2)
    ?_ _ ⟨rfl, prior⟩ _ ran
  rintro ⟨entryFacts, graph, current, seen, count, executable, results, destinations, uses, repairRound, repairMore⟩
    ⟨eq, covers⟩
  constructor
  · rintro ⟨facts, table, flags⟩ stopped
    simp only [opt.fold.local_fixpoint_loop1.body] at stopped
    cases repairMore
    · cases Result.ok_injective stopped
      exact ⟨eq, covers⟩
    · rw [ite_eq_left rfl, bind_eq_ok] at stopped
      obtain ⟨⟨actualFacts, built, table, marks, widths, enabled, writes, defined, used⟩, _, stopped⟩ := stopped
      change Std.bind (opt.fold.local_fixpoint_loop1_loop1 f.blocks nb table marks enabled defined false 0#usize)
        _ = _ at stopped
      rw [bind_eq_ok] at stopped
      obtain ⟨⟨revised, active, resultDs, fixed⟩, _, stopped⟩ := stopped
      change Std.bind (repairRound + 1#i32) _ = _ at stopped
      rw [bind_eq_ok] at stopped
      obtain ⟨_, _, stopped⟩ := stopped
      split at stopped <;> cases Result.ok_injective stopped
  · rintro ⟨facts, resultGraph, table, flags, rest, enabled, inferred, wrote, read, round, outer⟩ advanced
    simp only [opt.fold.local_fixpoint_loop1.body] at advanced
    split at advanced
    swap
    · cases Result.ok_injective advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨⟨actualFacts, built, newTable, marks, widths, rows, writes, defined, used⟩, iterations, advanced⟩ := advanced
    change Std.bind (opt.fold.local_fixpoint_loop1_loop1 f.blocks nb newTable marks rows defined false 0#usize)
      _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨⟨revised, active, resultDs, fixed⟩, repairs, advanced⟩ := advanced
    change Std.bind (repairRound + 1#i32) _ = _ at advanced
    rw [bind_eq_ok] at advanced
    obtain ⟨_, _, advanced⟩ := advanced
    change entryFacts = fx at eq
    subst entryFacts
    have checked := local_iterations (f := f) valid covers iterations
    have carried := valid.repair checked.2 repairs
    split at advanced <;> cases Result.ok_injective advanced
    all_goals exact ⟨checked.1, carried⟩



private abbrev EntryClaim (track : Prop) (seed : witness.ValFact) (id : ssa.ValId)
    (table : List witness.ValFact) (known : opt.util.BitSet) : Prop :=
  track → InterfProofs.bmem known id.val = true ∧
    ∃ fact, table[id.val]? = some fact ∧ opt.facts.leq seed fact = ok true

private theorem EntryClaim.update {old new : Slice witness.ValFact} {known marks : opt.util.BitSet}
    {track : Prop} {seed incoming : witness.ValFact} {id dst : ssa.ValId} {counts updated : Slice U32}
    {th : Slice I64} {changed : Bool}
    (valid : FactWellFormed seed) (prior : EntryClaim track seed id old.val known)
    (ran : opt.fold.upd old known counts dst incoming th = ok (changed, new, marks, updated)) :
    EntryClaim track seed id new.val marks := by
  intro tracking
  obtain ⟨marked, fact, stored, covered⟩ := prior tracking
  exact local_upd_preserves_seed ran marked stored valid covered

theorem local_solver_keeps_entry {f : ssa.SsaFunction} {id : ssa.ValId} {seed : witness.ValFact} {track : Prop}
    {lits : alloc.vec.Vec ssa.LitNode} {fx outputFacts : opt.facts.Facts} {cfg : opt.cfg.Cfg}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {nb : Usize} {round : I32} {outer : Bool}
    {before after out : alloc.vec.Vec witness.ValFact} {known marks exec : opt.util.BitSet}
    {counts : alloc.vec.Vec U32} {th : alloc.vec.Vec I64} {ds us : alloc.vec.Vec ssa.ValId}
    (valid : FactWellFormed seed) (prior : EntryClaim track seed id before.val known)
    (ran : opt.fold.local_fixpoint_loop1 lits fx f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types nb cfg defs before known counts exec th out ds us round outer =
      ok (outputFacts, after, marks)) :
    outputFacts = fx ∧ EntryClaim track seed id after.val marks :=
  local_solver_invariant (holds := EntryClaim track seed id) (factFits := fun _ => True)
    ⟨fun checked _ written => checked.update valid written,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun checked repairs tracking => by
        obtain ⟨marked, fact, tracked, covered⟩ := checked tracking
        obtain ⟨knownAfter, factAfter⟩ := local_repair_rows_keeps_known repairs marked tracked
        exact ⟨knownAfter, fact, factAfter, covered⟩⟩ prior ran

/-- The checked candidate used in the production meet keeps each original
entry claim. The argument proof can use the installed fact directly. -/
theorem local_candidate_keeps_entry
    {core : ssa.SsaProgram} {fi : Usize} {input output : opt.facts.Facts}
    {f : ssa.SsaFunction} {entry : ssa.SsaBlock}
    (atFunction : core.functions.val[fi.val]? = some f) (atEntry : f.blocks.val[0]? = some entry)
    (valid : ∀ {id fact}, id ∈ entry.params.val →
      opt.facts.Facts.val input fi id = ok fact → FactWellFormed fact)
    (ran : opt.fold.local_fixpoint core fi input = ok (true, output)) :
    ∃ (defs : alloc.vec.Vec opt.cfg.DefSite) (candidate : alloc.vec.Vec witness.ValFact)
      (beforeMeet : opt.facts.Facts),
      beforeMeet = input ∧ opt.cfg.def_sites f = ok defs ∧
      opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref beforeMeet.rets.deref = ok true ∧
      opt.fold.local_fixpoint_loop3 fi beforeMeet.vals f.val_types.len candidate 0#usize = ok output.vals ∧
      output.rets = beforeMeet.rets ∧ output.exec = beforeMeet.exec ∧ output.accepted = beforeMeet.accepted ∧
      (∀ id ∈ entry.params.val, ∃ seed learned, opt.facts.Facts.val input fi id = ok seed ∧
        candidate.val[id.val]? = some learned ∧ opt.facts.leq seed learned = ok true) := by
  unfold opt.fold.local_fixpoint at ran
  rw [vector_index.mpr atFunction, bind_ok] at ran
  change (if f.blocks.len = 0#usize then _ else _) = _ at ran
  split at ran
  · cases Result.ok_injective ran
  · simp only [bind_eq_ok] at ran
    obtain ⟨cfg, _, defs, defined, seeds, _, known, _, count, _, bits, _, ⟨added, marked⟩, _, ran⟩ := ran
    change Std.bind (opt.fold.local_fixpoint_loop0 fi input f.blocks seeds known 0#usize) _ = _ at ran
    simp only [bind_eq_ok] at ran
    obtain ⟨⟨seeded, alreadyKnown⟩, prepared, ran⟩ := ran
    change Std.bind (opt.fold.local_thresholds f) _ = _ at ran
    simp only [bind_eq_ok] at ran
    obtain ⟨thresholds, _, ⟨beforeMeet, solved, knownSolved⟩, solvedTable, ran⟩ := ran
    change Std.bind (opt.fold.local_fixpoint_loop2 f.val_types.len solved knownSolved 0#usize) _ = _ at ran
    simp only [bind_eq_ok] at ran
    obtain ⟨candidate, finalized, checked, validated, ran⟩ := ran
    split at ran
    · rename_i accepted
      simp only [bind_eq_ok] at ran
      obtain ⟨_, merged, ran⟩ := ran
      cases Result.ok_injective ran
      have same := (local_solver_keeps_entry (f := f) (id := 0#u32) (seed := .Any) (track := False)
        trivial False.elim solvedTable).1
      refine ⟨defs, candidate, beforeMeet, same, defined, by rwa [accepted] at validated, merged, rfl, rfl, rfl, ?_⟩
      intro id member
      obtain ⟨hasMark, seed, fetched, stored⟩ := local_entry_seeds atEntry prepared member
      have checked := local_solver_keeps_entry (f := f) (id := id) (track := True) (valid member fetched)
        (fun _ => ⟨hasMark, seed, stored, FactsProofs.leq_refl seed⟩) solvedTable
      obtain ⟨known, fact, tracked, covered⟩ := checked.2 trivial
      exact ⟨seed, fact, fetched, local_finalize_keeps_known finalized known tracked, covered⟩
    · cases Result.ok_injective ran

end BeamcProofs.Opt.FullPassSound.Fold
