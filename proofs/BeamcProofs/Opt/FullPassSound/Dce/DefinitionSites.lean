import BeamcProofs.Opt.FullPassSound.Dce.Selection
import BeamcProofs.Opt.FullPassSound.Gvn.Substitution
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize deref_val push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Gvn (verifierDestinations verifierBlockDefinitions)

local elab "substitutionProof%" helper:ident : term => do
  let mod := `BeamcProofs.Opt.FullPassSound.Gvn.Substitution
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore mod
    (`BeamcProofs.Opt.FullPassSound.Gvn ++ helper.getId))

private abbrev production_push_all_loop := substitutionProof% production_push_all_loop

/-- The production optimizer and verifier enumerate the same destinations.
The two variable-arity instruction families use different vector routines. -/
theorem production_destinations {instruction : ssa.SsaInstr} {values : alloc.vec.Vec ssa.ValId}
    (run : opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierDestinations instruction := by
  cases instruction <;> simp only [opt.ir.instr_defs, verifierDestinations] at run ⊢
  all_goals try (rw [push_ok _ _ _ run]; rfl)
  all_goals try (rw [← Result.ok_injective run]; rfl)
  case RecvPeek =>
    rw [bind_eq_ok] at run
    obtain ⟨_, first, next⟩ := run
    rw [push_ok _ _ _ next, push_ok _ _ _ first]
    rfl
  all_goals
    have captured := production_push_all_loop (start := 0#usize) run
    have empty : (alloc.vec.Vec.new ssa.ValId).val = [] := rfl
    simpa only [empty, List.nil_append, UScalar.ofNatCore_val_eq,
      List.drop_zero, deref_val] using captured

abbrev DefinitionTable := alloc.vec.Vec opt.cfg.DefSite
abbrev DefinitionWrite := ssa.ValId × opt.cfg.DefSite

private theorem set_fresh_site {before after : DefinitionTable} {value : ssa.ValId}
    {site : opt.cfg.DefSite} (vacant : before.val[value.val]? = some .Undef)
    (run : opt.cfg.set_def before value site = ok after) :
    after.val = before.val.set value.val site := by
  obtain ⟨inside, undef⟩ := List.getElem?_eq_some_iff.mp vacant
  have notGrow : ¬ alloc.vec.Vec.len before ≤ UScalar.cast .Usize value := by
    simpa only [UScalar.le_equiv, alloc.vec.Vec.len_val, cast_usize, Nat.not_le] using inside
  simp only [opt.cfg.set_def, lift, bind_ok, ite_eq_right notGrow] at run
  rw [bind_eq_ok] at run
  obtain ⟨old, read, run⟩ := run
  obtain ⟨_inside, oldAt⟩ := vidx_ok _ _ _ read
  have zero : old = .Undef := by
    simpa only [cast_usize, undef] using oldAt
  have eqUndef : opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq .Undef .Undef =
    ok true := by simp [opt.cfg.DefSite.Insts.CoreCmpPartialEqDefSite.eq]
  rw [zero, eqUndef, bind_ok, ite_eq_left rfl] at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨_, write⟩, edited, run⟩ := run
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ edited
  cases Result.ok_injective run
  simp only [alloc.vec.Vec.set_val_eq, cast_usize]

private def WritesMatch (size : Nat) (records : List DefinitionWrite)
    (table : DefinitionTable) : Prop :=
  table.val.length = size ∧ ∀ id : ssa.ValId, id.val < size →
    table.val[id.val]? = some ((records.lookup id).getD .Undef)

private theorem WritesMatch.append {size : Nat} {records : List DefinitionWrite}
    {before after : DefinitionTable} {value : ssa.ValId} {site : opt.cfg.DefSite}
    (prior : WritesMatch size records before)
    (fresh : value ∉ records.map Prod.fst) (inside : value.val < size)
    (write : opt.cfg.set_def before value site = ok after) :
    WritesMatch size (records ++ [(value, site)]) after := by
  have missing : records.lookup value = none := by
    clear prior
    induction records with
    | nil => rfl
    | cons head rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at fresh
      have noMatch : (value == head.1) = false :=
        Bool.eq_false_iff.mpr fun hit => fresh.1 (beq_iff_eq.mp hit)
      simp only [List.lookup, noMatch, ih fresh.2]
  have vacant : before.val[value.val]? = some .Undef := by
    rw [prior.2 _ inside, missing]
    rfl
  have stored := set_fresh_site vacant write
  constructor
  · rw [stored, List.length_set, prior.1]
  · intro id bound
    rw [stored, List.getElem?_set, prior.2 _ bound]
    by_cases same : value = id
    · subst id
      have access : value.val < before.val.length := prior.1 ▸ inside
      simp [List.lookup_append, missing, access, List.lookup]
    · have other : value.val ≠ id.val := fun eq => same (UScalar.eq_of_val_eq eq)
      have noMatch : (id == value) = false :=
        Bool.eq_false_iff.mpr fun hit => same (beq_iff_eq.mp hit).symm
      simp [other, List.lookup_append, List.lookup, noMatch]

private def FitsWrites (size : Nat) (writes : List DefinitionWrite) : Prop :=
  (writes.map Prod.fst).Nodup ∧ ∀ write ∈ writes, write.1.val < size

private theorem FitsWrites.sublist {size : Nat} {all subset : List DefinitionWrite}
    (valid : FitsWrites size all) (smaller : subset.Sublist all) : FitsWrites size subset :=
  ⟨(smaller.map Prod.fst).nodup valid.1, fun write member => valid.2 write (smaller.subset member)⟩

private theorem WritesMatch.step {size : Nat} {prior pending : List DefinitionWrite}
    {before after : DefinitionTable} {i : Nat} (inside : i < pending.length)
    (valid : FitsWrites size (prior ++ pending))
    (matched : WritesMatch size (prior ++ pending.take i) before)
    (write : opt.cfg.set_def before pending[i].1 pending[i].2 = ok after) :
    WritesMatch size (prior ++ pending.take (i + 1)) after := by
  have admissible := (valid.sublist ((List.Sublist.refl prior).append
    (List.take_sublist (i + 1) pending))).1
  rw [List.take_succ_eq_append_getElem inside, ← List.append_assoc, List.map_append] at admissible
  have fresh : pending[i].1 ∉ (prior ++ pending.take i).map Prod.fst := by
    intro duplicate
    exact (List.nodup_append.mp admissible).2.2 _ duplicate _ (by simp) rfl
  have bounds := valid.2 pending[i] (List.mem_append.mpr (.inr (List.getElem_mem inside)))
  rw [List.take_succ_eq_append_getElem inside, ← List.append_assoc]
  exact matched.append fresh bounds write

private def u32 (n : Nat) : U32 :=
  UScalar.ofNatCore (n % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem u32_value (n : Nat) : (u32 n).val = n % 2 ^ UScalarTy.U32.numBits :=
  UScalar.ofNatCore_val_eq _

private theorem cast_index (index : Usize) : UScalar.cast .U32 index = u32 index.val :=
  UScalar.eq_of_val_eq ((UScalar.cast_val_eq .U32 index).trans (u32_value index.val).symm)

private def parameterWrites (row : Nat) (params : List ssa.ValId) : List DefinitionWrite :=
  params.zipIdx.map fun (value, index) => (value, .Param (u32 row) (u32 index))

private def instructionWrites (row column : Nat) (destinations : List ssa.ValId) :
    List DefinitionWrite :=
  destinations.map fun value => (value, .Instr (u32 row) (u32 column))

private theorem parameter_write_loop {size : Nat} {prior : List DefinitionWrite}
    {row : Usize} {block : ssa.SsaBlock} {before after : DefinitionTable}
    {instructions : alloc.vec.Vec ssa.SsaInstr}
    (valid : FitsWrites size (prior ++ parameterWrites row.val block.params.val))
    (initial : WritesMatch size prior before)
    (run : opt.cfg.def_sites_loop0_loop0 before row block 0#usize = ok (after, instructions)) :
    WritesMatch size (prior ++ parameterWrites row.val block.params.val) after ∧
      instructions = block.instrs := by
  let writes := parameterWrites row.val block.params.val
  have length : writes.length = block.params.val.length := by simp [writes, parameterWrites]
  unfold opt.cfg.def_sites_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (table, index) => WritesMatch size (prior ++ writes.take index.val) table)
    (fun (table, code) => WritesMatch size (prior ++ writes) table ∧ code = block.instrs)
    ?_ _ ?_ _ run
  swap
  · simpa only [UScalar.ofNatCore_val_eq, List.take_zero, List.append_nil] using initial
  rintro ⟨table, index⟩ matched
  constructor
  · rintro ⟨output, code⟩ finished
    simp only [opt.cfg.def_sites_loop0_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i ended
      have passed : writes.length ≤ index.val := by simpa [length] using ended
      have same := ControlFlow.done.inj (Result.ok_injective finished)
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨by simpa only [List.take_of_length_le passed] using matched, rfl⟩
  · rintro ⟨output, next⟩ step
    simp only [opt.cfg.def_sites_loop0_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨value, read, step⟩ := step
      simp only [lift, bind_ok, cast_index] at step
      rw [bind_eq_ok] at step
      obtain ⟨written, assigned, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨following, bumped, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨bounded, found⟩ := vidx_ok _ _ _ read
      have inside : index.val < writes.length := by simpa only [length] using bounded
      have atWrite : writes[index.val] = (value, .Param (u32 row.val) (u32 index.val)) := by
        simp only [writes, parameterWrites, List.getElem_map, List.getElem_zipIdx,
          Nat.zero_add, ← found]
      change WritesMatch size (prior ++ writes.take following.val) written
      rw [add1_ok _ _ bumped]
      apply WritesMatch.step inside valid matched
      rw [atWrite]
      exact assigned
    · simp at step

private theorem destination_write_loop {size : Nat} {prior : List DefinitionWrite}
    {row column : Usize} {destinations : alloc.vec.Vec ssa.ValId}
    {before after : DefinitionTable}
    (valid : FitsWrites size (prior ++ instructionWrites row.val column.val destinations.val))
    (initial : WritesMatch size prior before)
    (run : opt.cfg.def_sites_loop0_loop1_loop0 before row destinations column 0#usize =
      ok after) :
    WritesMatch size (prior ++ instructionWrites row.val column.val destinations.val) after := by
  let writes := instructionWrites row.val column.val destinations.val
  have length : writes.length = destinations.val.length := by simp [writes, instructionWrites]
  unfold opt.cfg.def_sites_loop0_loop1_loop0 at run
  refine Extracted.loop_partial _
    (fun (table, index) => WritesMatch size (prior ++ writes.take index.val) table)
    (fun table => WritesMatch size (prior ++ writes) table) ?_ _ ?_ _ run
  swap
  · simpa only [UScalar.ofNatCore_val_eq, List.take_zero, List.append_nil] using initial
  rintro ⟨table, index⟩ matched
  constructor
  · intro output finished
    simp only [opt.cfg.def_sites_loop0_loop1_loop0.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i ended
      have passed : writes.length ≤ index.val := by simpa [length] using ended
      cases ControlFlow.done.inj (Result.ok_injective finished)
      simpa only [List.take_of_length_le passed] using matched
  · rintro ⟨output, next⟩ step
    simp only [opt.cfg.def_sites_loop0_loop1_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨value, read, step⟩ := step
      simp only [lift, bind_ok, cast_index] at step
      rw [bind_eq_ok] at step
      obtain ⟨written, assigned, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨following, bumped, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨bounded, found⟩ := vidx_ok _ _ _ read
      have inside : index.val < writes.length := by simpa only [length] using bounded
      have atWrite : writes[index.val] = (value, .Instr (u32 row.val) (u32 column.val)) := by
        simp only [writes, instructionWrites, List.getElem_map, ← found]
      change WritesMatch size (prior ++ writes.take following.val) written
      rw [add1_ok _ _ bumped]
      apply WritesMatch.step inside valid matched
      rw [atWrite]
      exact assigned
    · simp at step

private def indexedWrites {α : Type} (emit : α → Nat → List DefinitionWrite) (rows : List α) :
    List DefinitionWrite :=
  rows.zipIdx.flatMap fun (value, index) => emit value index

private theorem indexedWrites_step {α : Type} (emit : α → Nat → List DefinitionWrite)
    (rows : List α) {i : Nat} (inside : i < rows.length) :
    indexedWrites emit (rows.take (i + 1)) =
      indexedWrites emit (rows.take i) ++ emit rows[i] i := by
  unfold indexedWrites
  rw [List.take_succ_eq_append_getElem inside, List.zipIdx_append, List.flatMap_append]
  simp [List.length_take, Nat.min_eq_left inside.le]

private theorem indexedWrites_sublist {α : Type} (emit : α → Nat → List DefinitionWrite)
    (rows : List α) (i : Nat) :
    (indexedWrites emit (rows.take i)).Sublist (indexedWrites emit rows) := by
  unfold indexedWrites
  conv_rhs => rw [← List.take_append_drop i rows, List.zipIdx_append, List.flatMap_append]
  exact List.sublist_append_left _ _

private def instructionRows (row : Nat) (code : List ssa.SsaInstr) : List DefinitionWrite :=
  indexedWrites (fun instruction column => instructionWrites row column
    (verifierDestinations instruction)) code

private def blockWrites (block : ssa.SsaBlock) (row : Nat) : List DefinitionWrite :=
  parameterWrites row block.params.val ++ instructionRows row block.instrs.val

private theorem map_zipIdx_items {α β : Type} (f : α → β) (xs : List α) (start : Nat) :
    (xs.zipIdx start).map (fun x => f x.1) = xs.map f := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp only [List.zipIdx_cons, List.map_cons, ih]

private theorem parameterWrites_keys (row : Nat) (params : List ssa.ValId) :
    (parameterWrites row params).map Prod.fst = params := by
  rw [parameterWrites, List.map_map]
  change (params.zipIdx.map (fun x => id x.1)) = params
  rw [map_zipIdx_items, List.map_id]

private theorem indexedWrites_keys {α : Type} (emit : α → Nat → List DefinitionWrite)
    (ids : α → List ssa.ValId) (keys : ∀ val pos, (emit val pos).map Prod.fst = ids val)
    (rows : List α) : (indexedWrites emit rows).map Prod.fst = rows.flatMap ids := by
  unfold indexedWrites
  simp only [List.map_flatMap, keys]
  suffices unnumbered : ∀ start,
      (rows.zipIdx start).flatMap (fun a => ids a.1) = rows.flatMap ids from unnumbered 0
  intro start
  induction rows generalizing start with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, ih]

private theorem blockWrites_keys (block : ssa.SsaBlock) (row : Nat) :
    (blockWrites block row).map Prod.fst = verifierBlockDefinitions block := by
  simp only [blockWrites, verifierBlockDefinitions, List.map_append, parameterWrites_keys]
  rw [instructionRows, indexedWrites_keys _ verifierDestinations _]
  intro inst col
  rw [instructionWrites, List.map_map]
  change (verifierDestinations inst).map id = _
  exact List.map_id _

private theorem instruction_write_loop {size : Nat} {prior : List DefinitionWrite}
    {row : Usize} {code : alloc.vec.Vec ssa.SsaInstr}
    {scratch resultingScratch : alloc.vec.Vec ssa.ValId} {before after : DefinitionTable}
    (valid : FitsWrites size (prior ++ instructionRows row.val code.val))
    (initial : WritesMatch size prior before)
    (run : opt.cfg.def_sites_loop0_loop1 before row scratch code 0#usize = ok (after, resultingScratch)) :
    WritesMatch size (prior ++ instructionRows row.val code.val) after := by
  let emit := fun instruction column => instructionWrites row.val column (verifierDestinations instruction)
  unfold opt.cfg.def_sites_loop0_loop1 at run
  refine Extracted.loop_partial _
    (fun (table, _, index) => WritesMatch size (prior ++ indexedWrites emit (code.val.take index.val)) table)
    (fun (table, _) => WritesMatch size (prior ++ indexedWrites emit code.val) table) ?_ _ ?_ _ run
  swap
  · simpa only [UScalar.ofNatCore_val_eq, List.take_zero, indexedWrites, List.zipIdx_nil,
      List.flatMap_nil, List.append_nil] using initial
  rintro ⟨table, temporary, index⟩ matched
  constructor
  · rintro ⟨final, currentScratch⟩ done
    simp only [opt.cfg.def_sites_loop0_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i ended
      have passed : code.val.length ≤ index.val := by simpa using ended
      have same := ControlFlow.done.inj (Result.ok_injective done)
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simpa only [List.take_of_length_le passed] using matched
  · rintro ⟨final, finalScratch, next⟩ step
    simp only [opt.cfg.def_sites_loop0_loop1.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨empty, reset, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨ins, read, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨destinations, enumerated, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨written, assigned, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨following, bumped, step⟩ := step
      have same := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      have emptyVec : empty = alloc.vec.Vec.new ssa.ValId := by
        have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone temporary
          0#usize (0#u32) rfl
        rw [reset] at spec
        apply alloc.vec.Vec.ext
        simpa [List.resize, alloc.vec.Vec.new] using (WP.spec_ok empty).mp spec
      subst empty
      have outputs := production_destinations enumerated
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ read
      have allowed := valid.sublist ((List.Sublist.refl prior).append
        (indexedWrites_sublist emit code.val (index.val + 1)))
      have sameWrites : emit ins index.val = instructionWrites row.val index.val destinations.val := by
        rw [outputs]
      rw [indexedWrites_step emit code.val inside, ← selected, sameWrites, ← List.append_assoc] at allowed
      change WritesMatch size (prior ++ indexedWrites emit (code.val.take following.val)) written
      rw [add1_ok _ _ bumped, indexedWrites_step emit code.val inside, ← selected, sameWrites,
        ← List.append_assoc]
      exact destination_write_loop allowed matched assigned
    · simp at step

private theorem function_write_loop {size : Nat} {blocks : alloc.vec.Vec ssa.SsaBlock} {before after : DefinitionTable}
    {scratch : alloc.vec.Vec ssa.ValId}
    (valid : FitsWrites size (indexedWrites blockWrites blocks.val))
    (initial : WritesMatch size [] before)
    (run : opt.cfg.def_sites_loop0 blocks before 0#usize scratch = ok after) :
    WritesMatch size (indexedWrites blockWrites blocks.val) after := by
  unfold opt.cfg.def_sites_loop0 at run
  refine Extracted.loop_partial _
    (fun (table, cursor, _) => WritesMatch size (indexedWrites blockWrites (blocks.val.take cursor.val)) table)
    (fun table => WritesMatch size (indexedWrites blockWrites blocks.val) table) ?_ _ ?_ _ run
  swap
  · simpa only [UScalar.ofNatCore_val_eq, List.take_zero, indexedWrites, List.zipIdx_nil,
      List.flatMap_nil] using initial
  rintro ⟨table, cursor, temp⟩ matched
  constructor
  · intro output done
    simp only [opt.cfg.def_sites_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i ended
      have passed : blocks.val.length ≤ cursor.val := by simpa using ended
      cases ControlFlow.done.inj (Result.ok_injective done)
      simpa only [List.take_of_length_le passed] using matched
  · rintro ⟨output, next, finalScratch⟩ step
    simp only [opt.cfg.def_sites_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨block, read, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨withParams, code⟩, params, step⟩ := step
      change (do
        let (withCode, updatedScratch) ← opt.cfg.def_sites_loop0_loop1 withParams cursor temp code 0#usize
        let following ← cursor + 1#usize
        ok (cont (withCode, following, updatedScratch))) = ok (cont (output, next, finalScratch)) at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨withCode, updatedScratch⟩, written, step⟩ := step
      change (do
        let following ← cursor + 1#usize
        ok (cont (withCode, following, updatedScratch))) = ok (cont (output, next, finalScratch)) at step
      rw [bind_eq_ok] at step
      obtain ⟨following, bumped, step⟩ := step
      have same := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ read
      have allowed := valid.sublist (indexedWrites_sublist blockWrites blocks.val (cursor.val + 1))
      rw [indexedWrites_step blockWrites blocks.val inside, ← selected, blockWrites,
        ← List.append_assoc] at allowed
      have paramValid := allowed.sublist (List.sublist_append_left _ _)
      obtain ⟨withParameterSites, rfl⟩ := parameter_write_loop paramValid matched params
      change WritesMatch size (indexedWrites blockWrites (blocks.val.take following.val)) withCode
      rw [add1_ok _ _ bumped, indexedWrites_step blockWrites blocks.val inside, ← selected,
        blockWrites, ← List.append_assoc]
      exact instruction_write_loop allowed withParameterSites written
    · simp at step

private theorem definitionWrites_keys (blocks : List ssa.SsaBlock) :
    (indexedWrites blockWrites blocks).map Prod.fst = blocks.flatMap verifierBlockDefinitions :=
  indexedWrites_keys _ _ blockWrites_keys blocks

/-- The production optimizer's table is populated by the concrete parameters and
instruction destinations, in block and instruction order. -/
private theorem actual_definition_writes {f : ssa.SsaFunction} {table : DefinitionTable}
    (distinct : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (bounded : ∀ val ∈ f.blocks.val.flatMap verifierBlockDefinitions, val.val < f.val_types.val.length)
    (run : opt.cfg.def_sites f = ok table) :
    WritesMatch f.val_types.val.length (indexedWrites blockWrites f.blocks.val) table := by
  unfold opt.cfg.def_sites at run
  rw [bind_eq_ok] at run
  obtain ⟨empty, setup, scan⟩ := run
  have spec := alloc.vec.Vec.resize_spec opt.cfg.DefSite.Insts.CoreCloneClone
    (alloc.vec.Vec.new opt.cfg.DefSite) f.val_types.len opt.cfg.DefSite.Undef rfl
  rw [setup] at spec
  have initial : empty.val = List.replicate f.val_types.val.length opt.cfg.DefSite.Undef := by
    have emptyVec : (alloc.vec.Vec.new opt.cfg.DefSite).val = [] := rfl
    simpa [List.resize, emptyVec] using (WP.spec_ok empty).mp spec
  refine function_write_loop ⟨?_, ?_⟩ ⟨?_, ?_⟩ scan
  · rwa [definitionWrites_keys]
  · intro row member
    apply bounded
    rw [← definitionWrites_keys]
    exact List.mem_map_of_mem member
  · simp [initial]
  · intro id inside
    simp [initial, inside]

private theorem u32_existing (value : U32) : u32 value.val = value := by
  apply UScalar.eq_of_val_eq
  rw [u32_value, Nat.mod_eq_of_lt]
  exact value.bv.isLt

private theorem indexedWrites_member {α : Type} {emit : α → Nat → List DefinitionWrite}
    {rows : List α} {row : Nat} {item : α} {write : DefinitionWrite}
    (found : rows[row]? = some item) (recorded : write ∈ emit item row) :
    write ∈ indexedWrites emit rows := by
  unfold indexedWrites
  refine List.mem_flatMap.mpr ⟨(item, row), ?_, recorded⟩
  apply List.mem_of_getElem? (i := row)
  simp only [List.getElem?_zipIdx, found, Option.map_some, Nat.zero_add]

private theorem lookup_written {records : List DefinitionWrite} {value : ssa.ValId}
    {site : opt.cfg.DefSite} (distinct : (records.map Prod.fst).Nodup)
    (member : (value, site) ∈ records) :
    records.lookup value = some site := by
  induction records with
  | nil => simp at member
  | cons first rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with equal | later
    · subst first
      simp [List.lookup]
    · have noMatch : (value == first.1) = false := Bool.eq_false_iff.mpr fun hit =>
        absent (beq_iff_eq.mp hit ▸ List.mem_map_of_mem later)
      simp only [List.lookup, noMatch, ih tail later]

/-- Each value has an exact parameter or instruction location in the table
used by the extracted DCE worklist. -/
structure ProductionDefinitions (f : ssa.SsaFunction) (table : DefinitionTable) : Prop where
  param : ∀ {block : ssa.SsaBlock} {row index : U32} {value : ssa.ValId},
    f.blocks.val[row.val]? = some block → block.params.val[index.val]? = some value →
    table.val[value.val]? = some (.Param row index)
  instr : ∀ {block : ssa.SsaBlock} {row index : U32} {instruction : ssa.SsaInstr}
    {values : alloc.vec.Vec ssa.ValId} {value : ssa.ValId},
    f.blocks.val[row.val]? = some block → block.instrs.val[index.val]? = some instruction →
    opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok values →
    value ∈ values.val → table.val[value.val]? = some (.Instr row index)

theorem production_definitions {f : ssa.SsaFunction} {table : DefinitionTable}
    (distinct : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (bounded : ∀ val ∈ f.blocks.val.flatMap verifierBlockDefinitions, val.val < f.val_types.val.length)
    (run : opt.cfg.def_sites f = ok table) :
    ProductionDefinitions f table := by
  have writes := actual_definition_writes distinct bounded run
  have exactWrite {value : ssa.ValId} {site : opt.cfg.DefSite}
      (seen : (value, site) ∈ indexedWrites blockWrites f.blocks.val) :
      table.val[value.val]? = some site := by
    have hasValue : value ∈ f.blocks.val.flatMap verifierBlockDefinitions := by
      rw [← definitionWrites_keys]
      exact List.mem_map_of_mem seen
    have keysUnique : ((indexedWrites blockWrites f.blocks.val).map Prod.fst).Nodup := by
      rwa [definitionWrites_keys]
    rw [writes.2 value (bounded value hasValue), lookup_written keysUnique seen]
    rfl
  constructor
  · intro block row index value atBlock atParam
    apply exactWrite (indexedWrites_member atBlock ?_)
    apply List.mem_append.mpr
    left
    apply List.mem_of_getElem? (i := index.val)
    simp only [parameterWrites, List.getElem?_map, List.getElem?_zipIdx, atParam,
      Option.map_some, Nat.zero_add, u32_existing]
  · intro block row index instruction values value atBlock atInstruction enumerated member
    apply exactWrite (indexedWrites_member atBlock ?_)
    apply List.mem_append.mpr
    right
    apply indexedWrites_member atInstruction
    have read := production_destinations enumerated
    simp only [instructionWrites, u32_existing, ← read]
    exact List.mem_map_of_mem member

/-- Every nonempty production definition entry has an original parameter or
instruction coordinate. The stored indices use the optimizer's word casts. -/
theorem production_definition_origin {f : ssa.SsaFunction} {table : DefinitionTable}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (bounded : ∀ val ∈ f.blocks.val.flatMap verifierBlockDefinitions, val.val < f.val_types.val.length)
    (computed : opt.cfg.def_sites f = ok table)
    {value : ssa.ValId} {site : opt.cfg.DefSite} (found : table.val[value.val]? = some site)
    (defined : site ≠ .Undef) :
    ∃ row block, f.blocks.val[row]? = some block ∧
      ((∃ index, block.params.val[index]? = some value ∧ site = .Param (u32 row) (u32 index)) ∨
      (∃ index opcode, block.instrs.val[index]? = some opcode ∧
        value ∈ verifierDestinations opcode ∧ site = .Instr (u32 row) (u32 index))) := by
  obtain ⟨length, contents⟩ := actual_definition_writes unique bounded computed
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [length] at inside
  rw [contents value inside] at found
  have head : (indexedWrites blockWrites f.blocks.val).lookup value = some site := by
    cases read : (indexedWrites blockWrites f.blocks.val).lookup value with
    | none =>
      rw [read] at found
      exact False.elim (defined (Option.some.inj found).symm)
    | some stored =>
      rw [read] at found
      cases Option.some.inj found
      rfl
  obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp head
  have atSite : (value, site) ∈ indexedWrites blockWrites f.blocks.val := by
    rw [shape]
    exact List.mem_append_right _ List.mem_cons_self
  rcases List.mem_flatMap.mp atSite with ⟨⟨block, row⟩, atRow, written⟩
  have rowAt := List.mk_mem_zipIdx_iff_getElem?.mp atRow
  refine ⟨row, block, rowAt, ?_⟩
  rcases List.mem_append.mp written with parameter | result
  · obtain ⟨⟨id, index⟩, read, same⟩ := List.mem_map.mp parameter
    obtain ⟨rfl, exactSite⟩ := Prod.mk.inj same
    exact .inl ⟨index, List.mk_mem_zipIdx_iff_getElem?.mp read, exactSite.symm⟩
  · obtain ⟨⟨opcode, index⟩, read, mapped⟩ := List.mem_flatMap.mp result
    obtain ⟨id, destination, same⟩ := List.mem_map.mp mapped
    obtain ⟨rfl, exactSite⟩ := Prod.mk.inj same
    exact .inr ⟨index, opcode, List.mk_mem_zipIdx_iff_getElem?.mp read, destination, exactSite.symm⟩

end BeamcProofs.Opt.FullPassSound.Dce
