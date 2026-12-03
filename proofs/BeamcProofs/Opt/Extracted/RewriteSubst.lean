import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.RewriteSubst

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok cast_usize add1_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Spec FullMachine FullSsa

/-- The actual substitution lookup leaves out-of-table operands unchanged. -/
theorem lookup (table : Slice ssa.ValId) (id : ssa.ValId) :
    opt.ir.r id table = ok (table.val[id.val]?.getD id) := by
  simp only [opt.ir.r, lift, bind_ok]
  have cast := cast_usize id
  split
  · rename_i inRange
    have inside : id.val < table.val.length := by
      change (UScalar.cast .Usize id).val < table.val.length at inRange
      simpa only [cast] using inRange
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, cast, List.getElem?_eq_getElem inside]
  · rename_i outOfRange
    change ¬ (UScalar.cast .Usize id).val < table.val.length at outOfRange
    rw [cast] at outOfRange
    simp [List.getElem?_eq_none (Nat.le_of_not_gt outOfRange)]

/-- A resolved table is evaluated in the target register file. Several
source slots may agree with one register after forwarding a parameter. -/
def Values (table : Slice ssa.ValId) (beforeEntry afterEntry : List ssa.ValId)
    (before after : RegFile) : Prop :=
  ∀ id, (CoreToFullSsa.operand beforeEntry id).read before =
    (CoreToFullSsa.operand afterEntry (table.val[id.val]?.getD id)).read after

theorem read_replacement {table : Slice ssa.ValId} {beforeEntry afterEntry : List ssa.ValId}
    {before after : RegFile} (values : Values table beforeEntry afterEntry before after)
    {id replacement : ssa.ValId} (run : opt.ir.r id table = ok replacement) :
    (CoreToFullSsa.operand beforeEntry id).read before =
      (CoreToFullSsa.operand afterEntry replacement).read after := by
  rw [lookup] at run
  cases Result.ok_injective run
  exact values id

private def Prefix {α : Type} (rewrite : α → α → Prop) (source target : List α)
    (cursor : Nat) : Prop :=
  source.length = target.length ∧
  (∀ i x, i < cursor → source[i]? = some x → ∃ y, target[i]? = some y ∧ rewrite x y) ∧
  (∀ i, cursor ≤ i → target[i]? = source[i]?)

private theorem Prefix.initial {α : Type} (rewrite : α → α → Prop) (source : List α) :
    Prefix rewrite source source 0 :=
  ⟨rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩

private theorem Prefix.next {α : Type} {rewrite : α → α → Prop} {source target : List α}
    {cursor : Nat} (old : Prefix rewrite source target cursor)
    {before after : α} (read : target[cursor]? = some before) (same : rewrite before after) :
    Prefix rewrite source (target.set cursor after) (cursor + 1) := by
  obtain ⟨lengths, visited, suffix⟩ := old
  have inside := (List.getElem?_eq_some_iff.mp read).1
  refine ⟨by simpa only [List.length_set] using lengths, ?_, ?_⟩
  · intro i x earlier lookupSource
    by_cases atCursor : i = cursor
    · subst i
      have lookupOld : source[cursor]? = some before :=
        (suffix cursor (Nat.le_refl _)).symm.trans read
      have equal : x = before := Option.some.inj (lookupSource.symm.trans lookupOld)
      exact ⟨after, List.getElem?_set_self inside, equal ▸ same⟩
    · obtain ⟨y, placed, renamed⟩  := visited i x (by omega) lookupSource
      exact ⟨y, by rwa [List.getElem?_set_ne (Ne.symm atCursor)], renamed⟩
  · intro i afterCursor
    rw [List.getElem?_set_ne (by omega : cursor ≠ i), suffix i (by omega)]

private theorem Prefix.complete {α : Type} {rewrite : α → α → Prop} {source target : List α}
    {cursor : Nat} (done : Prefix rewrite source target cursor) (reached : target.length ≤ cursor) :
    ∀ (i : Nat) x, source[i]? = some x → ∃ y, target[i]? = some y ∧ rewrite x y := by
  intro i x read
  have within := (List.getElem?_eq_some_iff.mp read).1
  exact done.2.1 i x (by have lengths := done.1; omega) read

def InstructionRows (table : Slice ssa.ValId) (source target : alloc.vec.Vec ssa.SsaInstr) : Prop :=
  source.val.length = target.val.length ∧
  ∀ (i : Nat) instr, source.val[i]? = some instr →
    ∃ newInstr, target.val[i]? = some newInstr ∧ opt.ir.instr_subst_uses instr table = ok newInstr

def Block (table : Slice ssa.ValId) (source target : ssa.SsaBlock) : Prop :=
  target.id = source.id ∧ target.params = source.params ∧
  InstructionRows table source.instrs target.instrs ∧ opt.ir.term_subst_uses source.term table = ok target.term

private theorem instruction_rows {table : Slice ssa.ValId}
    {blocks target : alloc.vec.Vec ssa.SsaBlock} {b : Usize} {source : ssa.SsaBlock}
    (row : blocks.val[b.val]? = some source)
    (run : opt.rewrite.apply_subst_loop0_loop0 blocks table b 0#usize = ok target) :
    (∃ out, target.val[b.val]? = some out ∧
      out = { source with instrs := out.instrs } ∧ InstructionRows table source.instrs out.instrs) ∧
      ∀ i, b.val ≠ i → target.val[i]? = blocks.val[i]? := by
  let rewrite (old new : ssa.SsaInstr) := opt.ir.instr_subst_uses old table = ok new
  let inv (rows : alloc.vec.Vec ssa.SsaBlock) (cursor : Nat) :=
    (∃ out, rows.val[b.val]? = some out ∧
      out = { source with instrs := out.instrs } ∧ Prefix rewrite source.instrs.val out.instrs.val cursor) ∧
      ∀ i, b.val ≠ i → rows.val[i]? = blocks.val[i]?
  unfold opt.rewrite.apply_subst_loop0_loop0 at run
  refine loop_partial _ (fun (state : alloc.vec.Vec ssa.SsaBlock × Usize) => inv state.1 state.2.val)
    (fun out => (∃ block, out.val[b.val]? = some block ∧
      block = { source with instrs := block.instrs } ∧ InstructionRows table source.instrs block.instrs) ∧
      ∀ i, b.val ≠ i → out.val[i]? = blocks.val[i]?) ?_ (blocks, 0#usize)
    ⟨⟨source, row, rfl, Prefix.initial _ _⟩, by simp⟩ target run
  rintro ⟨rows, cursor⟩ ⟨⟨block, atBlock, metadata, visited⟩, unchanged⟩
  constructor
  · intro after stopped
    unfold opt.rewrite.apply_subst_loop0_loop0.body at stopped
    obtain ⟨current, read, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    obtain ⟨within, selected⟩ := vidx_ok _ _ _ read
    have same : current = block := Option.some.inj
      ((show rows.val[b.val]? = some current by simp [List.getElem?_eq_getElem within, selected]).symm.trans atBlock)
    rw [same] at stopped
    dsimp only at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      change ¬ cursor.val < block.instrs.val.length at exhausted
      exact ⟨⟨block, atBlock, metadata, visited.1, visited.complete (Nat.le_of_not_gt exhausted)⟩, unchanged⟩
  · intro next advance
    unfold opt.rewrite.apply_subst_loop0_loop0.body at advance
    obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
    dsimp only at advance
    split at advance
    · obtain ⟨⟨current, setBlock⟩, openBlock, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨inside, selected, rfl⟩ := vidx_mut_ok _ _ _ _ openBlock
      have same : current = block := Option.some.inj
        ((show rows.val[b.val]? = some current by simp [List.getElem?_eq_getElem inside, selected]).symm.trans atBlock)
      rw [same] at advance
      obtain ⟨⟨instr, setInstr⟩, openInstr, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨within, read, rfl⟩ := vidx_mut_ok _ _ _ _ openInstr
      obtain ⟨newInstr, rewritten, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨following, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      let out := { block with instrs := block.instrs.set cursor newInstr }
      refine ⟨⟨out, ?_, ?_, ?_⟩, ?_⟩
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
      · exact congrArg (fun r : ssa.SsaBlock => { r with instrs := out.instrs }) metadata
      · rw [add1_ok _ _ incremented, alloc.vec.Vec.set_val_eq]
        exact visited.next (by simp [List.getElem?_eq_getElem within, read]) rewritten
      · intro i different
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different, unchanged i different]
    · cases Result.ok_injective advance

private theorem block_rows {table : Slice ssa.ValId} {source target : ssa.SsaFunction}
    (run : opt.rewrite.apply_subst_loop0 source table 0#usize =
      ok (target.id, target.mod_atom, target.fun_atom, target.arity, target.conv, target.param_types,
        target.ret_types, target.blocks, target.val_types)) :
    target = { source with blocks := target.blocks } ∧
    source.blocks.val.length = target.blocks.val.length ∧
    ∀ (i : Nat) block, source.blocks.val[i]? = some block →
      ∃ rewritten, target.blocks.val[i]? = some rewritten ∧ Block table block rewritten := by
  let inv (f : ssa.SsaFunction) (i : Nat) :=
    f = { source with blocks := f.blocks } ∧ Prefix (Block table) source.blocks.val f.blocks.val i
  unfold opt.rewrite.apply_subst_loop0 at run
  refine loop_partial _ (fun (state : ssa.SsaFunction × Usize) => inv state.1 state.2.val)
    (fun (id, modAtom, funAtom, arity, conv, params, results, blocks, types) =>
      let out : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, params, results, blocks, types⟩
      out = { source with blocks := out.blocks } ∧
      source.blocks.val.length = out.blocks.val.length ∧
      ∀ (i : Nat) block, source.blocks.val[i]? = some block →
        ∃ rewritten, out.blocks.val[i]? = some rewritten ∧ Block table block rewritten)
    ?_ (source, 0#usize) ⟨rfl, Prefix.initial _ _⟩ _ run
  rintro ⟨f, i⟩ ⟨metadata, visited⟩
  constructor
  · rintro ⟨id, modAtom, funAtom, arity, conv, params, results, blocks, types⟩ stopped
    simp only [opt.rewrite.apply_subst_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      change ¬ i.val < f.blocks.val.length at exhausted
      exact ⟨metadata, visited.1, visited.complete (Nat.le_of_not_gt exhausted)⟩
  · intro next advanced
    simp only [opt.rewrite.apply_subst_loop0.body] at advanced
    split at advanced
    · rename_i remaining
      change i.val < f.blocks.val.length at remaining
      let old := f.blocks.val[i.val]'remaining
      have row : f.blocks.val[i.val]? = some old := List.getElem?_eq_getElem remaining
      obtain ⟨updated, scan, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨modified, modifiedAt, modifiedRow, instrs⟩, other⟩ := instruction_rows row scan
      obtain ⟨⟨block, write⟩, opened, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨inside, selected, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      have same : block = modified := Option.some.inj
        ((show updated.val[i.val]? = some block by simp [List.getElem?_eq_getElem inside, selected]).symm.trans modifiedAt)
      rw [same] at advanced
      obtain ⟨term, renamed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨following, incremented, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      let out := { modified with term := term }
      have equivalent : Block table old out := by
        have id := congrArg ssa.SsaBlock.id modifiedRow
        have params := congrArg ssa.SsaBlock.params modifiedRow
        have terminator := congrArg ssa.SsaBlock.term modifiedRow
        refine ⟨id, params, instrs, ?_⟩
        simpa only [terminator] using renamed
      have rows : (updated.set i out).val = f.blocks.val.set i.val out := by
        apply List.ext_getElem?
        intro j
        rw [alloc.vec.Vec.set_val_eq]
        by_cases atIndex : i.val = j
        · subst j
          rw [List.getElem?_set_self inside, List.getElem?_set_self remaining]
        · rw [List.getElem?_set_ne atIndex, List.getElem?_set_ne atIndex, other j atIndex]
      refine ⟨congrArg (fun fn : ssa.SsaFunction => { fn with blocks := updated.set i out }) metadata, ?_⟩
      rw [add1_ok _ _ incremented, rows]
      exact visited.next row equivalent
    · cases Result.ok_injective advanced

/-- Production substitution resolves the table once and uses the resolved
table at every instruction and terminator, preserving all row indices. -/
theorem apply_subst_rows {table resolved : Slice ssa.ValId} {source target : ssa.SsaFunction}
    (run : opt.rewrite.apply_subst source table = ok (target, resolved)) :
    opt.rewrite.resolve_subst table = ok resolved ∧ target = { source with blocks := target.blocks } ∧
    source.blocks.val.length = target.blocks.val.length ∧
    ∀ (i : Nat) block, source.blocks.val[i]? = some block →
      ∃ rewritten, target.blocks.val[i]? = some rewritten ∧ Block resolved block rewritten := by
  unfold opt.rewrite.apply_subst at run
  obtain ⟨computed, resolution, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, results, blocks, types⟩, scan, run⟩ :=
    (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨resolution, block_rows scan⟩

/-- Parameters and old edge operands are paired in their original order.
Repeated destinations have the same last-assignment behavior as the Rust
table writes. -/
def bindParameters (table : List ssa.ValId) (pairs : List (ssa.ValId × ssa.ValId)) :
    List ssa.ValId :=
  pairs.foldl (fun values (param, arg) => values.set param.val arg) table

theorem forward_parameter_table {table params args result : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.forward_single_pred_params_loop0_loop0 table params args 0#usize = ok result) :
    result.val = bindParameters table.val (params.val.zip args.val) := by
  let pairs := params.val.zip args.val
  let inv (state : alloc.vec.Vec ssa.ValId × Usize) : Prop :=
    state.2.val ≤ pairs.length ∧
    state.1.val = bindParameters table.val (pairs.take state.2.val)
  unfold opt.rewrite.forward_single_pred_params_loop0_loop0 at run
  refine loop_partial _ inv (fun result => result.val = bindParameters table.val pairs)
    ?_ _ ⟨by simp, by simp [bindParameters]⟩ _ run
  rintro ⟨current, i⟩ ⟨bounded, accumulated⟩
  have bound : i.val ≤ pairs.length := bounded
  constructor
  · intro final stopped
    simp only [opt.rewrite.forward_single_pred_params_loop0_loop0.body] at stopped
    by_cases withinParams : i < params.len <;> by_cases withinArgs : i < args.len
    · simp only [withinParams, withinArgs, ↓reduceIte, lift, bind_ok, bind_eq_ok] at stopped
      obtain ⟨_, _, _, _, _, _, impossible⟩ := stopped
      obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp impossible
      cases Result.ok_injective impossible
    all_goals
      have exhausted : pairs.length ≤ i.val := by
        simp only [pairs, List.length_zip]
        first
        | exact (Nat.min_le_left _ _).trans (Nat.le_of_not_gt withinParams)
        | exact (Nat.min_le_right _ _).trans (Nat.le_of_not_gt withinArgs)
      have atEnd : i.val = pairs.length := by omega
      simp only [withinParams, withinArgs, ↓reduceIte] at stopped
      cases Result.ok_injective stopped
      simpa only [atEnd, List.take_length] using accumulated
  · intro next advanced
    simp only [opt.rewrite.forward_single_pred_params_loop0_loop0.body] at advanced
    split at advanced
    · split at advanced
      · obtain ⟨arg, readArgument, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨param, readParameter, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨argWithin, argAt⟩ := vidx_ok _ _ _ readArgument
        obtain ⟨paramWithin, paramAt⟩ := vidx_ok _ _ _ readParameter
        simp only [lift, bind_ok] at advanced
        obtain ⟨⟨_, store⟩, opened, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        obtain ⟨following, incremented, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        have index := add1_ok _ _ incremented
        have pairWithin : i.val < pairs.length := by simp [pairs, argWithin, paramWithin]
        have pairAt : pairs[i.val] = (param, arg) := by
          simp only [pairs, List.getElem_zip, argAt, paramAt]
        refine ⟨by change following.val ≤ pairs.length; omega, ?_⟩
        change (current.set (UScalar.cast .Usize param) arg).val =
          bindParameters table.val (pairs.take following.val)
        rw [alloc.vec.Vec.set_val_eq, cast_usize, index,
          List.take_succ_eq_append_getElem pairWithin, pairAt]
        simp only [bindParameters, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [show current.val = bindParameters table.val (pairs.take i.val) from accumulated]
        rfl
      · cases Result.ok_injective advanced
    · cases Result.ok_injective advanced

/-- With the arity needed by a well-formed edge, the merge loop writes
exactly the same table as the forwarding loop. -/
theorem merge_parameter_table {table params args result : alloc.vec.Vec ssa.ValId}
    (arity : params.val.length = args.val.length)
    (run : opt.rewrite.merge_blocks_loop0_loop0_loop0 table args params 0#usize = ok result) :
    result.val = bindParameters table.val (params.val.zip args.val) := by
  have same : opt.rewrite.merge_blocks_loop0_loop0_loop0 table args params 0#usize =
      opt.rewrite.forward_single_pred_params_loop0_loop0 table params args 0#usize := by
    unfold opt.rewrite.merge_blocks_loop0_loop0_loop0 opt.rewrite.forward_single_pred_params_loop0_loop0
    congr 1
    funext state
    obtain ⟨current, i⟩ := state
    simp only [opt.rewrite.merge_blocks_loop0_loop0_loop0.body,
      opt.rewrite.forward_single_pred_params_loop0_loop0.body]
    have lengths : params.len = args.len := UScalar.eq_of_val_eq arity
    rw [← lengths]
    split <;> simp_all
  rw [same] at run
  exact forward_parameter_table run

/-- Every stored link connects two names with the same current value.
Compression of a chain preserves this invariant. -/
def Consistent {α : Type} (values : ssa.ValId → α) (table : Slice ssa.ValId) : Prop :=
  ∀ id replacement, table.val[id.val]? = some replacement → values id = values replacement

private theorem resolve_path {α : Type} (values : ssa.ValId → α) {s : Slice ssa.ValId}
    (consistent : Consistent values s) {n steps : Usize} {start finish : ssa.ValId}
    (run : opt.rewrite.resolve_subst_loop0_loop0 s n start steps = ok finish) :
    values finish = values start := by
  unfold opt.rewrite.resolve_subst_loop0_loop0 at run
  refine loop_partial _ (fun state : ssa.ValId × Usize => values state.1 = values start)
    (fun result => values result = values start) ?_ (start, steps) rfl finish run
  rintro ⟨current, used⟩ same
  have stepCase : ∀ result, opt.rewrite.resolve_subst_loop0_loop0.body s n current used = ok result →
      match result with
      | .done value => values value = values start
      | .cont (value, _) => values value = values start := by
    intro result step
    simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨allowed, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases allowed <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
      · cases Result.ok_injective step
        exact same
      · split at step
        · obtain ⟨replacement, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          obtain ⟨_, readAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
          have entry : s.val[(UScalar.cast .Usize current).val]? = some replacement := by
            simp [readAt]
          rw [cast_usize] at entry
          exact (consistent current replacement entry).symm.trans same
        · cases Result.ok_injective step
          exact same
    · cases Result.ok_injective step
      exact same
  exact ⟨fun x h => stepCase (.done x) h, fun x h => stepCase (.cont x) h⟩

theorem resolve_consistent {α : Type} (values : ssa.ValId → α)
    {table resolved : Slice ssa.ValId} (consistent : Consistent values table)
    (run : opt.rewrite.resolve_subst table = ok resolved) :
    Consistent values resolved := by
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  refine loop_partial _ (fun state : Slice ssa.ValId × Usize => Consistent values state.1)
    (Consistent values) ?_ _ consistent resolved run
  rintro ⟨current, i⟩ valuesAt
  constructor
  · intro result stopped
    simp only [opt.rewrite.resolve_subst_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact valuesAt
  · intro next advance
    simp only [opt.rewrite.resolve_subst_loop0.body] at advance
    split at advance
    · obtain ⟨start, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨finish, follow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨updated, update, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨inside, selected⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      obtain ⟨newTable, stored, set⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.update_spec current i finish inside)
      have sameTable : updated = current.set i finish :=
        (Result.ok_injective (update.symm.trans stored)).trans set
      intro id replacement entry
      change updated.val[id.val]? = some replacement at entry
      rw [sameTable, Slice.set_val_eq] at entry
      by_cases currentIndex : id.val = i.val
      · rw [currentIndex, List.getElem?_set_self inside] at entry
        have original : current.val[id.val]? = some start := by
          simp [currentIndex, List.getElem?_eq_getElem inside, selected]
        rw [← Option.some.inj entry]
        exact (valuesAt id start original).trans (resolve_path values valuesAt follow).symm
      · rw [List.getElem?_set_ne (Ne.symm currentIndex)] at entry
        exact valuesAt id replacement entry
    · cases Result.ok_injective advance

/-- Substituting an operand vector uses the resolved table for every
original slot, in the original operand order. -/
theorem operand_rows {table source target : Slice ssa.ValId}
    (run : opt.ir.r_all source table = ok target) :
    target.val = source.val.map (fun id => table.val[id.val]?.getD id) := by
  let replace (id : ssa.ValId) := table.val[id.val]?.getD id
  let inv (state : Slice ssa.ValId × Usize) :=
    Prefix (fun x y => y = replace x) source.val state.1.val state.2.val
  unfold opt.ir.r_all opt.ir.r_all_loop at run
  refine loop_partial _ inv (fun out => out.val = source.val.map replace)
    ?_ (source, 0#usize) (Prefix.initial _ _) _ run
  rintro ⟨current, i⟩ visited
  constructor
  · intro final stopped
    simp only [opt.ir.r_all_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok, Slice.index_mut_usize] at stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      change ¬i.val < current.val.length at exhausted
      apply List.ext_getElem?
      intro k
      cases located : source.val[k]? with
      | none =>
        have outside : source.val.length ≤ k := List.getElem?_eq_none_iff.mp located
        have lengths : source.val.length = current.val.length := visited.1
        rw [List.getElem?_eq_none (by omega : current.val.length ≤ k), List.getElem?_map, located]
        rfl
      | some id =>
        obtain ⟨replacement, found, same⟩ :=
          visited.complete (Nat.le_of_not_gt exhausted) k id located
        rw [found, List.getElem?_map, located, same]
        rfl
  · intro next advance
    simp only [opt.ir.r_all_loop.body] at advance
    split at advance
    · obtain ⟨⟨old, store⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
      unfold Slice.index_mut_usize at opened
      obtain ⟨read, selected, opened⟩ := (bind_eq_ok _ _ _).mp opened
      cases Result.ok_injective opened
      obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ selected
      change Std.bind (opt.ir.r old table) (fun rewritten =>
        Std.bind (i + 1#usize) fun following => ok (cont (current.set i rewritten, following))) = _ at advance
      rw [lookup, bind_ok] at advance
      obtain ⟨following, incremented, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      change Prefix _ source.val (current.set i (replace old)).val following.val
      rw [Slice.set_val_eq, add1_ok _ _ incremented]
      exact visited.next (by simp [List.getElem?_eq_getElem inside, atIndex]) rfl
    · cases Result.ok_injective advance

/-- Any actual operand-list update preserves its evaluated argument
tuple at a related FullSsa site. This includes returns and calls. -/
theorem read_operands {table beforeIds afterIds : Slice ssa.ValId} {beforeEntry afterEntry : List ssa.ValId}
    {before after : RegFile} (values : Values table beforeEntry afterEntry before after)
    (run : opt.ir.r_all beforeIds table = ok afterIds) :
    (beforeIds.val.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read before) =
      (afterIds.val.map (CoreToFullSsa.operand afterEntry)).mapM (Operand.read after) := by
  rw [operand_rows run]
  have reads (ids : List ssa.ValId) :
      (ids.map (CoreToFullSsa.operand beforeEntry)).mapM (Operand.read before) =
        ((ids.map fun id => table.val[id.val]?.getD id).map (CoreToFullSsa.operand afterEntry)).mapM
          (Operand.read after) := by
    induction ids with
    | nil => rfl
    | cons id rest ih => simp only [List.map_cons, List.mapM_cons, values id, ih]
  exact reads beforeIds.val

/-- A parallel edge reads its arguments before applying any writes.
Given these reads, executing the original bindings and replacing their
destination names in the table induce the same subsequent operand reads. -/
theorem bind_parameters_values (sourceEntry targetEntry : List ssa.ValId)
    (before after : RegFile) (table : List ssa.ValId)
    (pairs : List (ssa.ValId × ssa.ValId)) (values : List (Nat × FullVal))
    (paired : List.Forall₂ (fun (param, arg) (slot, value) =>
      slot = CoreToFullSsa.slot sourceEntry param ∧
      (CoreToFullSsa.operand targetEntry arg).read after = some value) pairs values)
    (bounded : ∀ pair ∈ pairs, pair.1.val < table.length)
    (agree : ∀ id, (CoreToFullSsa.operand sourceEntry id).read before =
      (CoreToFullSsa.operand targetEntry (table[id.val]?.getD id)).read after) :
    ∀ id, (CoreToFullSsa.operand sourceEntry id).read (InstDceFull.writeArguments before values) =
      (CoreToFullSsa.operand targetEntry ((bindParameters table pairs)[id.val]?.getD id)).read after := by
  induction paired generalizing before table with
  | nil => exact agree
  | @cons pair write pairs writes head tail ih =>
    obtain ⟨param, arg⟩ := pair
    obtain ⟨slot, value⟩ := write
    obtain ⟨placement, evaluation⟩ := head
    subst slot
    simp only [bindParameters, InstDceFull.writeArguments, List.foldl_cons]
    apply ih
    · intro later member
      rw [List.length_set]
      exact bounded later (List.mem_cons_of_mem _ member)
    · intro id
      by_cases same : param = id
      · subst id
        have inside := bounded (param, arg) (List.mem_cons_self ..)
        rw [List.getElem?_set_self inside]
        simpa [CoreToFullSsa.operand, Operand.read, RegFile.write] using evaluation.symm
      · have different : param.val ≠ id.val := fun equal => same (UScalar.eq_of_val_eq equal)
        rw [List.getElem?_set_ne different]
        have differentSlot : CoreToFullSsa.slot sourceEntry param ≠ CoreToFullSsa.slot sourceEntry id :=
          fun equal => same (CoreToFullSsa.slot_injective _ equal)
        simpa [CoreToFullSsa.operand, Operand.read, RegFile.write, differentSlot] using agree id

end BeamcProofs.Opt.Extracted.RewriteSubst
