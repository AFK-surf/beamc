import BeamcProofs.Opt.Extracted.RebaseLiterals

namespace BeamcProofs.Opt.Extracted.LiftAssembly

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (spec_iff_ok loop_ind bind_eq_ok vidx_ok push_ok add1_ok sidx_ok cast_usize)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem clone_vector {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ x : α, inst.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => identity x))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

private theorem clone_literal (literal : ssa.LitNode) :
    ssa.LitNode.Insts.CoreCloneClone.clone literal = ok literal := by
  have bytes := clone_vector core.clone.CloneU8 (fun _ => rfl)
  have indices := clone_vector core.clone.CloneU32 (fun _ => rfl)
  cases literal <;>
    simp only [ssa.LitNode.Insts.CoreCloneClone.clone, bytes, indices, lift, bind_ok]

/-- Appending a function's literals preserves the existing pool prefix and
copies the new nodes in their original index order. -/
theorem append_literals {pool localPool out : alloc.vec.Vec ssa.LitNode}
    (run : ssa.program.stitch_lifted_functions_loop0_loop0 pool localPool 0#usize = ok out) :
    out.val = pool.val ++ localPool.val := by
  unfold ssa.program.stitch_lifted_functions_loop0_loop0 at run
  refine loop_ind _ (fun (state : alloc.vec.Vec ssa.LitNode × Usize) =>
      localPool.val.length - state.2.val)
    (fun state => state.2.val ≤ localPool.val.length ∧
      state.1.val = pool.val ++ localPool.val.take state.2.val)
    (fun out => out.val = pool.val ++ localPool.val) ?_ _ _ ⟨by simp, by simp⟩ run
  rintro ⟨current, i⟩ ⟨bounded, contents⟩
  simp only at bounded contents
  constructor
  · intro final done
    simp only [ssa.program.stitch_lifted_functions_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i endOfPool
      have notBefore : ¬ i.val < localPool.val.length := by simpa using endOfPool
      have index : i.val = localPool.val.length := by omega
      simp at done
      subst final
      rw [contents, index, List.take_length]
  · intro next more
    simp only [ssa.program.stitch_lifted_functions_loop0_loop0.body] at more
    split at more
    · obtain ⟨node, indexed, more⟩ := (bind_eq_ok _ _ _).mp more
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ indexed
      rw [clone_literal, bind_ok] at more
      obtain ⟨newPool, pushed, more⟩ := (bind_eq_ok _ _ _).mp more
      obtain ⟨newIndex, incremented, more⟩ := (bind_eq_ok _ _ _).mp more
      simp at more
      subst next
      have index := add1_ok _ _ incremented
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [push_ok _ _ _ pushed, contents, index,
        List.take_succ_eq_append_getElem inside, List.append_assoc]
    · simp at more

/-- The assembly boundary checks function/literal row counts before
examining any function id. -/
theorem stitch_wrong_count (expected : Usize)
    (functions : alloc.vec.Vec ssa.SsaFunction) (literals : alloc.vec.Vec ssa.LitNode)
    (newLits : Slice (alloc.vec.Vec ssa.LitNode))
    (mismatch : functions.val.length ≠ expected.val ∨
      newLits.val.length ≠ functions.val.length) :
    ssa.program.stitch_lifted_functions expected functions literals newLits =
      ok (.Err .FunctionCount) := by
  unfold ssa.program.stitch_lifted_functions
  by_cases matchCount : alloc.vec.Vec.len functions = expected
  · have matchLength : functions.val.length = expected.val := by
      simpa using congrArg (fun n : Usize => n.val) matchCount
    have differing := mismatch.resolve_left (fun h => h matchLength)
    have differentLengths : newLits.val.length ≠ expected.val := matchLength ▸ differing
    simp [matchCount, differentLengths]
  · simp [matchCount]

private abbrev Functions := alloc.vec.Vec ssa.SsaFunction
private abbrev Literals := alloc.vec.Vec ssa.LitNode

/-- The pool contents before stitching the function at index `i`. -/
def poolPrefix (initial : Literals) (newLits : Slice Literals) (i : Nat) : List ssa.LitNode :=
  initial.val ++ (newLits.val.take i).flatMap (·.val)

/-- Every completed row is updated in place using the offset determined by
the pools of the earlier functions. The original id must match its index. -/
def StitchedRow (initial : Literals) (newLits : Slice Literals) (base : U32)
    (i : Nat) (original updated : ssa.SsaFunction) : Prop :=
  original.id.val = i ∧ ∃ (pool : Literals) (delta : U32),
    pool.val = poolPrefix initial newLits i ∧
    UScalar.cast .U32 (alloc.vec.Vec.len pool) - base = ok delta ∧
    ssa.program.rebase_literals original base delta = ok updated

private def StitchPrefix (original : Functions) (initial : Literals) (newLits : Slice Literals)
    (base : U32) (current : Functions) (pool : Literals) (i : Nat) : Prop :=
  i ≤ original.val.length ∧ current.val.length = original.val.length ∧
  pool.val = poolPrefix initial newLits i ∧
  (∀ j : Nat, i ≤ j → current.val[j]? = original.val[j]?) ∧
  ∀ (j : Nat) (old : ssa.SsaFunction), j < i → original.val[j]? = some old →
    ∃ updated, current.val[j]? = some updated ∧ StitchedRow initial newLits base j old updated

private theorem stitch_prefix_step {original : Functions} {initial : Literals} {newLits : Slice Literals}
    {base : U32} {current : Functions} {pool pool' : Literals} {i : Usize}
    {old updated : ssa.SsaFunction} {localPool : Literals}
    (inv : StitchPrefix original initial newLits base current pool i.val)
    (inside : i.val < current.val.length)
    (readOld : current.val[i.val]? = some old) (id : old.id.val = i.val)
    (readLits : Slice.index_usize newLits i = ok localPool)
    (delta : U32) (shift : UScalar.cast .U32 (alloc.vec.Vec.len pool) - base = ok delta)
    (rebase : ssa.program.rebase_literals old base delta = ok updated)
    (append : ssa.program.stitch_lifted_functions_loop0_loop0 pool localPool 0#usize = ok pool') :
    StitchPrefix original initial newLits base (current.set i updated) pool' (i.val + 1) := by
  obtain ⟨_, count, contents, unread, processed⟩ := inv
  obtain ⟨inLits, rfl⟩ := sidx_ok _ _ _ readLits
  refine ⟨by omega, by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using count, ?_, ?_, ?_⟩
  · rw [append_literals append, contents]
    simp only [poolPrefix]
    rw [List.take_succ_eq_append_getElem inLits, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · intro j hj
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
    exact unread j (by omega)
  · intro j item hj itemAt
    by_cases earlier : j < i.val
    · obtain ⟨previous, prevAt, relocated⟩ := processed j item earlier itemAt
      refine ⟨previous, ?_, relocated⟩
      rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
    · have same : j = i.val := by omega
      subst j
      have sameItem : old = item := Option.some.inj
        (readOld.symm.trans ((unread _ (Nat.le_refl _)).trans itemAt))
      subst item
      exact ⟨updated, by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside],
        id, pool, delta, contents, shift, rebase⟩

private theorem stitch_loop_prefix {original current : Functions} {initial pool : Literals}
    {newLits : Slice Literals} {base : U32} {finished : Usize}
    (run : ssa.program.stitch_lifted_functions_loop0 original initial newLits base 0#usize =
      ok (current, pool, finished)) :
    StitchPrefix original initial newLits base current pool finished.val ∧
    (∀ f : ssa.SsaFunction, original.val[finished.val]? = some f → f.id.val ≠ finished.val) := by
  unfold ssa.program.stitch_lifted_functions_loop0 at run
  refine loop_ind _ (fun (state : Functions × Literals × Usize) =>
      original.val.length - state.2.2.val)
    (fun state => StitchPrefix original initial newLits base state.1 state.2.1 state.2.2.val)
    (fun state => StitchPrefix original initial newLits base state.1 state.2.1 state.2.2.val ∧
      ∀ f : ssa.SsaFunction, original.val[state.2.2.val]? = some f → f.id.val ≠ state.2.2.val)
    ?_ _ _ (by simp [StitchPrefix, poolPrefix]) run
  rintro ⟨fs, lits, i⟩ inv
  constructor
  · intro output step
    simp only [ssa.program.stitch_lifted_functions_loop0.body] at step
    split at step
    · obtain ⟨f, read, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      split at step
      · simp [bind_eq_ok] at step
      · rename_i wrongId
        have eq : (fs, lits, i) = output := by simpa using step
        subst output
        refine ⟨inv, ?_⟩
        intro old oldAt
        have present := (inv.2.2.2.1 i.val (Nat.le_refl _)).trans oldAt
        obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
        have same : f = old := by
          rw [List.getElem?_eq_getElem inside, ← atIndex] at present
          exact Option.some.inj present
        subst old
        intro valid
        apply wrongId
        exact UScalar.eq_of_val_eq ((cast_usize f.id).trans valid)
    · rename_i atEnd
      have eq : (fs, lits, i) = output := by simpa using step
      subst output
      refine ⟨inv, ?_⟩
      intro f present
      have inside := (List.getElem?_eq_some_iff.mp present).1
      have past : fs.val.length ≤ i.val := by simpa using atEnd
      have pastOriginal : original.val.length ≤ i.val := inv.2.1 ▸ past
      exact (Nat.not_lt_of_ge pastOriginal inside).elim
  · intro next step
    simp only [ssa.program.stitch_lifted_functions_loop0.body] at step
    split at step
    · obtain ⟨f, fRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, fAt⟩ := vidx_ok _ _ _ fRead
      simp only [lift, bind_ok] at step
      split at step
      · rename_i atIndex
        obtain ⟨⟨old, put⟩, oldRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ oldRead
        change Std.bind _ _ = ok (cont next) at step
        obtain ⟨delta, shifted, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨updated, rebased, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨localPool, localRead, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨joined, appended, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        have same : (fs.set i updated, joined, i') = next := by simpa using step
        subst next
        have sameOld : old = f := oldAt.trans fAt.symm
        rw [sameOld] at rebased
        have id : f.id.val = i.val := by
          simpa only [cast_usize] using congrArg (fun n : Usize => n.val) atIndex
        have successor := add1_ok _ _ advanced
        have readOld : fs.val[i.val]? = some f := by
          rw [List.getElem?_eq_getElem inside, fAt]
        have originalBound : i.val < original.val.length := inv.2.1 ▸ inside
        constructor
        · change StitchPrefix original initial newLits base (fs.set i updated) joined i'.val
          rw [successor]
          exact stitch_prefix_step inv inside readOld id localRead delta shifted rebased appended
        · change original.val.length - i'.val < original.val.length - i.val
          rw [successor]
          omega
      · simp at step
    · simp at step

/-- A successful production stitch checks every input id, keeps function
order, and appends each function's literal pool in that same order. -/
theorem stitch_lifted_functions_spec {expected : Usize} {functions stitched : Functions}
    {initial pool : Literals} {newLits : Slice Literals}
    (run : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool))) :
    stitched.val.length = functions.val.length ∧ pool.val = poolPrefix initial newLits newLits.val.length ∧
    ∀ (i : Nat) (original : ssa.SsaFunction), functions.val[i]? = some original →
      ∃ updated, stitched.val[i]? = some updated ∧ StitchedRow initial newLits
        (UScalar.cast .U32 (alloc.vec.Vec.len initial)) i original updated := by
  simp only [ssa.program.stitch_lifted_functions, lift, bind_ok] at run
  split at run
  · simp at run
  · split at run
    · simp at run
    · rename_i count
      have rows : newLits.val.length = functions.val.length := by simpa using count
      obtain ⟨⟨current, result, finished⟩, steps, done⟩ := (bind_eq_ok _ _ _).mp run
      change (if finished = alloc.vec.Vec.len current then ok (core.result.Result.Ok (current, result))
        else ok (core.result.Result.Err ssa.program.LiftFinishError.FunctionOrder)) = _ at done
      split at done
      · rename_i atEnd
        have eq : (current, result) = (stitched, pool) := by simpa using done
        have cursor : finished.val = current.val.length := by
          simpa using congrArg (fun n : Usize => n.val) atEnd
        cases eq
        obtain ⟨_, total, contents, _, processed⟩ := (stitch_loop_prefix steps).1
        refine ⟨total, ?_, ?_⟩
        · simpa only [cursor, total, ← rows] using contents
        · intro i original present
          exact processed i original (by rw [cursor, total]; exact (List.getElem?_eq_some_iff.mp present).1)
            present
      · simp at done

/-- When the row counts match, a function-order error points to the first
function whose id differs from its position. -/
theorem stitch_first_wrong_id {expected : Usize} {functions : Functions}
    {initial : Literals} {newLits : Slice Literals}
    (run : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Err .FunctionOrder)) :
    ∃ (i : Nat) (bad : ssa.SsaFunction), functions.val[i]? = some bad ∧ bad.id.val ≠ i ∧
      ∀ (j : Nat) (f : ssa.SsaFunction), j < i → functions.val[j]? = some f → f.id.val = j := by
  simp only [ssa.program.stitch_lifted_functions, lift, bind_ok] at run
  split at run
  · simp at run
  · split at run
    · simp at run
    · obtain ⟨⟨current, pool, finished⟩, steps, done⟩ := (bind_eq_ok _ _ _).mp run
      change (if finished = alloc.vec.Vec.len current
        then ok (core.result.Result.Ok (current, pool))
        else ok (core.result.Result.Err ssa.program.LiftFinishError.FunctionOrder)) = _ at done
      split at done
      · simp at done
      · rename_i stopped
        obtain ⟨⟨bounded, length, _, _, processed⟩, badId⟩ := stitch_loop_prefix steps
        have notEnd : finished.val ≠ current.val.length := by
          intro atEnd
          apply stopped
          apply UScalar.eq_of_val_eq
          simpa using atEnd
        have inside : finished.val < functions.val.length := by omega
        have lookup := List.getElem?_eq_getElem inside
        refine ⟨finished.val, functions.val[finished.val], lookup, badId _ lookup, ?_⟩
        intro j f before present
        obtain ⟨updated, _, same, _⟩ := processed j f before present
        exact same

/-- The exact final constructor used by `lift_finish` preserves all six input
tables, including the literal pool, exports and on-load ids. -/
theorem assemble_program_fields (atomTable : alloc.vec.Vec String)
    (functions : alloc.vec.Vec ssa.SsaFunction)
    (exports : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId))
    (literals : alloc.vec.Vec ssa.LitNode) (onLoad : alloc.vec.Vec ssa.FuncId)
    (records : alloc.vec.Vec ssa.SsaRecordDef) :
    ssa.program.assemble_program atomTable functions exports literals onLoad records =
      ok { atom_table := atomTable, functions, exports, literals, on_load := onLoad, records } :=
  rfl

/-- A stitched function is the callee at its original table index. The
literal patch changes no function id, including for on-load entries. -/
theorem stitch_programLink_callee {expected : Usize} {functions stitched : Functions}
    {initial pool : Literals} {newLits : Slice Literals}
    {p : ssa.SsaProgram} {original : ssa.SsaFunction}
    (run : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool))) (installed : p.functions = stitched)
    (present : functions.val[original.id.val]? = some original) :
    ∃ updated pc, (CoreToFullSsa.programLink (funIndex := none) p).callee original.id = some (updated, pc) ∧
      updated = { original with blocks := updated.blocks } := by
  obtain ⟨updated, row, related⟩ := (stitch_lifted_functions_spec run).2.2 _ _ present
  obtain ⟨_, _, _, _, _, rebase⟩ := related
  have shape := (RebaseLiterals.rebase_literals_spec rebase).1
  have sameId := congrArg (fun f : ssa.SsaFunction => f.id) shape
  obtain ⟨pc, linked⟩ := CoreToFullSsa.programLink_callee_of_function
    (show p.functions.val[original.id.val]? = some updated by rwa [installed]) sameId
  exact ⟨updated, pc, linked, shape⟩

/-- Stitching a complete program extends the prepared literal table. Any
prepared index resolves to the same FullSSA value before and after assembly. -/
theorem stitch_programLink_prepared_literal {expected : Usize} {functions stitched : Functions}
    {initial pool : Literals} {newLits : Slice Literals} {prepared final : ssa.SsaProgram}
    (run : ssa.program.stitch_lifted_functions expected functions initial newLits =
      ok (.Ok (stitched, pool)))
    (preparedPool : prepared.literals = initial) (finalPool : final.literals = pool)
    (records : final.records = prepared.records) (index : Nat)
    (inside : index < initial.val.length) :
    (CoreToFullSsa.programLink (funIndex := none) final).literal index =
      (CoreToFullSsa.programLink (funIndex := none) prepared).literal index := by
  have contents := (stitch_lifted_functions_spec run).2.1
  have extension : final.literals.val = prepared.literals.val ++ newLits.val.flatMap (·.val) := by
    simpa only [finalPool, preparedPool, poolPrefix, List.take_length] using contents
  exact congrArg Option.join (RebaseLiterals.literalTable_append extension records
    (by rwa [preparedPool]))

/-- In a representable pool the exact Rust subtraction is the size of the
earlier functions' literal rows. -/
theorem stitched_offset {initial : Literals} {newLits : Slice Literals} {index : Nat}
    {original updated : ssa.SsaFunction}
    (row : StitchedRow initial newLits (UScalar.cast .U32 (alloc.vec.Vec.len initial))
      index original updated)
    (fits : (poolPrefix initial newLits index).length < 2 ^ 32) :
    ∃ delta : U32, delta.val = ((newLits.val.take index).flatMap (·.val)).length ∧
      ssa.program.rebase_literals original (UScalar.cast .U32 (alloc.vec.Vec.len initial)) delta =
        ok updated := by
  obtain ⟨_, pool, delta, contents, shift, rebase⟩ := row
  have initBound : initial.val.length < 2 ^ 32 := by
    simp only [poolPrefix, List.length_append] at fits
    omega
  have poolBound : pool.val.length < 2 ^ 32 := contents ▸ fits
  have poolCast : (UScalar.cast .U32 (alloc.vec.Vec.len pool)).val = pool.val.length := by
    simpa [UScalar.cast_val_eq] using poolBound
  have baseCast : (UScalar.cast .U32 (alloc.vec.Vec.len initial)).val = initial.val.length := by
    simpa [UScalar.cast_val_eq] using initBound
  have sub := UScalar.sub_equiv (UScalar.cast .U32 (alloc.vec.Vec.len pool))
    (UScalar.cast .U32 (alloc.vec.Vec.len initial))
  rw [shift] at sub
  simp only [Result.match.ok] at sub
  have size := sub.2.1
  rw [poolCast, baseCast, contents, poolPrefix, List.length_append] at size
  exact ⟨delta, by omega, rebase⟩

end BeamcProofs.Opt.Extracted.LiftAssembly
