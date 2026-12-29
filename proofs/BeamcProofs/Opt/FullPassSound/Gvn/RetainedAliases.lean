import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.SoundScan

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize add1_ok vidx_ok)

theorem keyed_destination {instruction : ssa.SsaInstr} {tag : Std.U8} {dst : ssa.ValId}
    (keyed : (keyOperands instruction).map Prod.fst = some tag)
    (defines : opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst) :
    verifierDestinations instruction = [dst] := by
  cases instruction <;> simp only [keyOperands, Option.map_none, Option.map_some] at keyed
  case Prim dsts po args fail1 =>
    have hpush : opt.ir.push_all dsts.deref (alloc.vec.Vec.new ssa.ValId) =
        alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst := defines
    have hok : ∃ out, alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst = ok out := by
      unfold alloc.vec.Vec.push; dsimp only
      rw [dite_eq_left (by simp [alloc.vec.Vec.new, U32.max_eq])]
      exact ⟨_, rfl⟩
    obtain ⟨out, hout⟩ := hok
    rw [hout] at hpush
    have eq1 := BeamcProofs.Opt.FullPassSound.Gvn.production_push_all_values id hpush
    have eq2 := BeamcProofs.Ssa.push_ok _ _ _ hout
    have hmap : dsts.val.map UScalar.val = [dst.val] := by
      simpa [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val, eq2] using eq1.symm
    have hval : dsts.val = [dst] := by
      cases hd : dsts.val with
      | nil => simp [hd] at hmap
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [hd, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
          exact congrArg (· :: []) (UScalar.eq_of_val_eq hmap)
        | cons _ _ => simp [hd] at hmap
    simpa [verifierDestinations] using hval
  all_goals
    first
    | cases keyed
      simp only [opt.ir.instr_defs, verifierDestinations] at defines ⊢
      rw [single_destination_injective _ _ defines]
    | cases keyed

def DefinesAt (f : ssa.SsaFunction) (row index : Nat) (value : ssa.ValId) : Prop :=
  ∃ block instruction, f.blocks.val[row]? = some block ∧
    block.instrs.val[index]? = some instruction ∧ value ∈ verifierDestinations instruction

theorem DefinesAt.unique {f : ssa.SsaFunction} {value : ssa.ValId} {row col laterRow laterCol : Nat}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (first : DefinesAt f row col value) (second : DefinesAt f laterRow laterCol value) :
    row = laterRow ∧ col = laterCol := by
  obtain ⟨_, _, rowAt, colAt, written⟩ := first
  obtain ⟨_, _, otherRow, otherCol, also⟩ := second
  exact unique_instruction_destination unique rowAt otherRow colAt otherCol written also

theorem scan_defines_at {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {key : opt.gvn.Key} {dst : ssa.ValId}
    (shape : scanShape blocks = scanShape f.blocks)
    (rowAt : blocks.val[row]? = some block) (columnAt : block.instrs.val[column]? = some instruction)
    (numbered : opt.gvn.key_of f.val_types.deref instruction = ok (some (key, dst))) :
    ∀ value, DefinesAt f row column value ↔ value = dst := by
  obtain ⟨original, old, atOld, instrAt, _, defines, tag⟩ := scanShape_instruction shape rowAt columnAt
  have keyOp := (production_key_components numbered).1
  have sameTag : (keyOperands old).map Prod.fst = some key.op := by
    rw [tag, keyOp]
    rfl
  have sameDef := defines.trans (production_key_destination numbered)
  have destination := keyed_destination sameTag sameDef
  intro value
  constructor
  · rintro ⟨block', instruction', atBlock', atInstr', member⟩
    cases Option.some.inj (atOld.symm.trans atBlock')
    cases Option.some.inj (instrAt.symm.trans atInstr')
    simpa only [destination, List.mem_singleton] using member
  · rintro rfl
    exact ⟨original, old, atOld, instrAt, by simp only [destination, List.mem_singleton]⟩

/-- Registers whose sole instruction definition has a production deletion mark. -/
def DeletedValue (f : ssa.SsaFunction) (marks : alloc.vec.Vec (alloc.vec.Vec Bool))
    (value : ssa.ValId) : Prop :=
  ∃ row column, Marked marks row column ∧ DefinesAt f row column value

private def RetainedDefinition (f : ssa.SsaFunction) (marks : alloc.vec.Vec (alloc.vec.Vec Bool))
    (pending : Nat → Nat → Prop) (value : ssa.ValId) : Prop :=
  ∃ row column, DefinesAt f row column value ∧ ¬ Marked marks row column ∧ ¬ pending row column

private theorem RetainedDefinition.live {f : ssa.SsaFunction} {marks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {pending : Nat → Nat → Prop} {value : ssa.ValId}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (retained : RetainedDefinition f marks pending value) : ¬ DeletedValue f marks value := by
  intro ⟨row, column, marked, defined⟩
  obtain ⟨other, index, writes, kept, _⟩ := retained
  obtain ⟨rfl, rfl⟩ := defined.unique unique writes
  exact kept marked

private def ScanKeepsAliases (f : ssa.SsaFunction) (pending : Nat → Nat → Prop)
    (entries : alloc.vec.Vec opt.gvn.Entry) (marks : alloc.vec.Vec (alloc.vec.Vec Bool))
    (aliases : alloc.vec.Vec ssa.ValId) : Prop :=
  (∀ entry ∈ entries.val, RetainedDefinition f marks pending entry.val) ∧
  (∀ row column, Marked marks row column → ¬ pending row column) ∧
  ∀ source : ssa.ValId, match aliases.val[source.val]? with
    | none => ¬ DeletedValue f marks source
    | some target =>
      if source = target then ¬ DeletedValue f marks source
      else RetainedDefinition f marks pending target

private theorem slot_index {a : alloc.vec.Vec α} {index : Std.Usize} {value : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a index = ok value) :
    a.val[index.val]? = some value := by
  obtain ⟨within, readAt⟩ := vidx_ok _ _ _ read
  exact (List.getElem?_eq_getElem within).trans (congrArg some readAt.symm)

private theorem scan_keeps_alias_step {f : ssa.SsaFunction} {blocks output : alloc.vec.Vec ssa.SsaBlock}
    {segments : opt.cfg.SegCfg} {capacity row count cursor later : Std.Usize}
    {table nextTable : alloc.vec.Vec Std.U32} {entries nextEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases nextAliases : alloc.vec.Vec ssa.ValId} {removed nextRemoved : Std.U32}
    {marks nextMarks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {pending nextPending : Nat → Nat → Prop}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (shape : scanShape output = scanShape f.blocks)
    (pendingNow : pending row.val cursor.val)
    (visitedNow : ¬ nextPending row.val cursor.val)
    (remaining : ∀ r i, nextPending r i → pending r i)
    (previous : ScanKeepsAliases f pending entries marks aliases)
    (step : opt.gvn.gvn_loop2_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.val_types segments capacity row count blocks
      table entries aliases removed marks cursor =
        ok (cont (output, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks, later))) :
    ScanKeepsAliases f nextPending nextEntries nextMarks nextAliases := by
  obtain ⟨known, markedInPast, knownAliases⟩ := previous
  have fresh {r i : Nat} (now : Marked nextMarks r i) (old : ¬ Marked marks r i) :=
    production_new_mark (f := { f with blocks }) step now old
  have preserves {value : ssa.ValId} (earlier : RetainedDefinition f marks pending value) :
      RetainedDefinition f nextMarks nextPending value := by
    obtain ⟨r, i, defines, kept, visited⟩ := earlier
    refine ⟨r, i, defines, ?_, fun redo => visited (remaining _ _ redo)⟩
    intro mark
    obtain ⟨rfl, rfl, _⟩ := fresh mark kept
    exact visited pendingNow
  have marksVisited : ∀ r i, Marked nextMarks r i → ¬ nextPending r i := by
    intro r i nextMark future
    by_cases old : Marked marks r i
    · exact markedInPast r i old (remaining _ _ future)
    · obtain ⟨rfl, rfl, _⟩ := fresh nextMark old
      exact visitedNow future
  rcases production_scan_alias_update (f := { f with blocks }) step with
    ⟨sameAliases, sameCount, afterEntries⟩ | duplicate
  · have markOld {r i : Nat} (now : Marked nextMarks r i) : Marked marks r i := by
      by_contra absent
      exact (fresh now absent).2.2 sameCount
    have keptOld {value : ssa.ValId} (earlier : ¬ DeletedValue f marks value) :
        ¬ DeletedValue f nextMarks value := by
      rintro ⟨r, i, marked, writes⟩
      exact earlier ⟨r, i, markOld marked, writes⟩
    refine ⟨?_, marksVisited, ?_⟩
    · intro entry present
      rcases afterEntries entry present with old | ⟨_, _, block, instr, atBlock, atInstr, numbered⟩
      · exact preserves (known entry old)
      · have writes := scan_defines_at shape (slot_index atBlock) (slot_index atInstr) numbered entry.val
        exact ⟨row.val, cursor.val, writes.mpr rfl,
          fun marked => markedInPast _ _ (markOld marked) pendingNow, visitedNow⟩
    · intro source
      rw [sameAliases]
      have previous := knownAliases source
      cases lookup : aliases.val[source.val]? with
      | none => exact keptOld (by simpa only [lookup] using previous)
      | some value =>
        rw [lookup] at previous
        by_cases same : source = value
        · simp only [ite_eq_left same] at previous ⊢
          exact keptOld previous
        · simp only [ite_eq_right same] at previous ⊢
          exact preserves previous
  · obtain ⟨block, instruction, key, dst, atBlock, atInstr, numbered, entry, here, _, _, written,
      found, _, sameEntries, _⟩ := duplicate
    have writes := scan_defines_at shape (slot_index atBlock) (slot_index atInstr) numbered
    have prior := known entry here
    have distinct : dst ≠ entry.val := by
      intro same
      obtain ⟨r, i, priorWrite, _, processed⟩ := prior
      have thisWrite : DefinesAt f row.val cursor.val entry.val := (writes _).mpr same.symm
      obtain ⟨rfl, rfl⟩ := priorWrite.unique unique thisWrite
      exact processed pendingNow
    have otherKept {value : ssa.ValId} (different : value ≠ dst)
        (old : ¬ DeletedValue f marks value) : ¬ DeletedValue f nextMarks value := by
      rintro ⟨r, i, marked, uses⟩
      by_cases previous : Marked marks r i
      · exact old ⟨r, i, previous, uses⟩
      · obtain ⟨rfl, rfl, _⟩ := fresh marked previous
        exact different ((writes _).mp uses)
    refine ⟨fun e member => preserves (known e (sameEntries ▸ member)), marksVisited, ?_⟩
    intro source
    by_cases equal : source = dst
    · subst source
      rw [found]
      simpa only [ite_eq_right distinct] using preserves prior
    · have outside : (UScalar.cast .Usize dst).val ≠ source.val := by
        rw [cast_usize]
        intro same
        exact equal (UScalar.eq_of_val_eq same.symm)
      rw [written, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne outside]
      have previous := knownAliases source
      cases lookup : aliases.val[source.val]? with
      | none => exact otherKept equal (by simpa only [lookup] using previous)
      | some value =>
        rw [lookup] at previous
        by_cases same : source = value
        · simp only [ite_eq_left same] at previous ⊢
          exact otherKept equal previous
        · simp only [ite_eq_right same] at previous ⊢
          exact preserves previous

private theorem ScanKeepsAliases.weaken {f : ssa.SsaFunction} {pending smaller : Nat → Nat → Prop}
    {entries : alloc.vec.Vec opt.gvn.Entry} {marks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {aliases : alloc.vec.Vec ssa.ValId}
    (valid : ScanKeepsAliases f pending entries marks aliases)
    (subset : ∀ r i, smaller r i → pending r i) :
    ScanKeepsAliases f smaller entries marks aliases := by
  obtain ⟨retained, marked, table⟩ := valid
  have shrink {value : ssa.ValId} (retains : RetainedDefinition f marks pending value) :
      RetainedDefinition f marks smaller value := by
    obtain ⟨r, i, definition, kept, visited⟩ := retains
    exact ⟨r, i, definition, kept, fun next => visited (subset _ _ next)⟩
  refine ⟨fun entry member => shrink (retained entry member),
    fun r i found future => marked r i found (subset _ _ future), ?_⟩
  intro source
  have known := table source
  cases lookup : aliases.val[source.val]? with
  | none => simpa only [lookup] using known
  | some replacement =>
    rw [lookup] at known
    by_cases same : source = replacement
    · simpa only [ite_eq_left same] using known
    · simp only [ite_eq_right same] at known ⊢
      exact shrink known

private def pendingBlock (row cursor : Nat) (others : Nat → Prop) (r i : Nat) : Prop :=
  (r = row ∧ cursor ≤ i) ∨ others r

private theorem scan_block_keeps_aliases {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {input output : alloc.vec.Vec ssa.SsaBlock} {capacity row count start : Std.Usize}
    {table finalTable : alloc.vec.Vec Std.U32} {entries finalEntries : alloc.vec.Vec opt.gvn.Entry}
    {aliases finalAliases : alloc.vec.Vec ssa.ValId} {removed finalRemoved : Std.U32}
    {marks finalMarks : alloc.vec.Vec (alloc.vec.Vec Bool)} {others : Nat → Prop}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (shape : scanShape input = scanShape f.blocks)
    (otherRows : ¬ others row.val)
    (initial : ScanKeepsAliases f (pendingBlock row.val start.val others) entries marks aliases)
    (run : opt.gvn.gvn_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types input f.val_types segments capacity table entries aliases removed
      marks row count start = ok (output, finalTable, finalEntries, finalAliases, finalRemoved, finalMarks)) :
    ScanKeepsAliases f (fun r _ => others r) finalEntries finalMarks finalAliases ∧
      scanShape output = scanShape f.blocks := by
  unfold opt.gvn.gvn_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, entries, aliases, _, marks, cursor) =>
      ScanKeepsAliases f (pendingBlock row.val cursor.val others) entries marks aliases ∧
        scanShape blocks = scanShape f.blocks)
    (fun (blocks, _, entries, aliases, _, marks) =>
      ScanKeepsAliases f (fun r _ => others r) entries marks aliases ∧ scanShape blocks = scanShape f.blocks)
    ?_ _ ⟨initial, shape⟩ _ run
  rintro ⟨blocks, table, entries, aliases, removed, marks, cursor⟩ ⟨valid, shape⟩
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2_loop0.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨block, putBlock⟩, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr)
        block.instrs cursor) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨⟨instruction, putInstruction⟩, _, done⟩ := done
      change Std.bind (opt.ir.instr_subst_uses instruction aliases.deref) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨updated, _, done⟩ := done
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        (putBlock { block with instrs := putInstruction updated }) row) _ = _ at done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨_, _, done⟩ := done
      rw [bind_eq_ok] at done
      obtain ⟨key, _, done⟩ := done
      cases key with
      | none => simp [bind_eq_ok] at done
      | some pair =>
        obtain ⟨key, _⟩ := pair
        change Std.bind (opt.gvn.hash key) _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        simp only [lift, bind_ok] at done
        rw [bind_eq_ok] at done
        obtain ⟨_, _, done⟩ := done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _⟩, _, done⟩ := done
        change Std.bind _ _ = _ at done
        rw [bind_eq_ok] at done
        obtain ⟨⟨_, _, _, _, _⟩, _, done⟩ := done
        change Std.bind (cursor + 1#usize) _ = _ at done
        simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨valid.weaken (fun _ _ pending => .inr pending), shape⟩
  · rintro ⟨next, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks, later⟩ step
    obtain ⟨block, source, rewritten, blockAt, instrAt, rewrite, changed, advances⟩ :=
      production_gvn_scan_updates_current (f := { f with blocks }) step
    have nextShape : scanShape next = scanShape f.blocks := by
      rw [changed]
      exact (scanShape_update blockAt instrAt rewrite).trans shape
    have completed : ¬ pendingBlock row.val later.val others row.val cursor.val := by
      rintro (⟨_, earlier⟩ | pending)
      · omega
      · exact otherRows pending
    have subset : ∀ r i, pendingBlock row.val later.val others r i →
        pendingBlock row.val cursor.val others r i := by
      intro r i pending
      rcases pending with ⟨same, enough⟩ | other
      · exact .inl ⟨same, by omega⟩
      · exact .inr other
    exact ⟨scan_keeps_alias_step unique nextShape (.inl ⟨rfl, le_rfl⟩)
      completed subset valid step, nextShape⟩

private def pendingRows (order : List Std.U32) (r : Nat) : Prop :=
  ∃ row ∈ order, row.val = r

private theorem scan_keeps_aliases {f : ssa.SsaFunction} {segments : opt.cfg.SegCfg}
    {order : alloc.vec.Vec Std.U32} {capacity : Std.Usize} {table : alloc.vec.Vec Std.U32}
    {aliases finalAliases : alloc.vec.Vec ssa.ValId} {marks finalMarks : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {output : alloc.vec.Vec ssa.SsaBlock} {removed : Std.U32}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (rpo : opt.cfg.rpo f = ok order)
    (identity : opt.rewrite.identity_subst f.val_types.len = ok aliases)
    (noMarks : ∀ row column, ¬ Marked marks row column)
    (run : opt.gvn.gvn_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types order segments capacity table
      (alloc.vec.Vec.new opt.gvn.Entry) aliases 0#u32 marks 0#usize = ok (output, finalAliases, removed, finalMarks)) :
    ∀ source : ssa.ValId, match finalAliases.val[source.val]? with
    | none => ¬ DeletedValue f finalMarks source
    | some target => ¬ DeletedValue f finalMarks target := by
  let future (index : Std.Usize) (r _ : Nat) := pendingRows (order.val.drop index.val) r
  let safe (marks : alloc.vec.Vec (alloc.vec.Vec Bool)) (aliases : alloc.vec.Vec ssa.ValId) :=
    ∀ source : ssa.ValId, match aliases.val[source.val]? with
    | none => ¬ DeletedValue f marks source
    | some target => ¬ DeletedValue f marks target
  have initial : ScanKeepsAliases f (future 0#usize) (alloc.vec.Vec.new opt.gvn.Entry) marks aliases := by
    have live (source : ssa.ValId) : ¬ DeletedValue f marks source := by
      rintro ⟨r, i, marked, _⟩
      exact noMarks r i marked
    refine ⟨by simp [alloc.vec.Vec.new], fun r i marked => (noMarks r i marked).elim, ?_⟩
    intro source
    cases read : aliases.val[source.val]? with
    | none => exact live source
    | some replacement =>
      have same := production_initial_alias_lookup identity read
      subst replacement
      simpa only [ite_eq_left rfl, ite_true] using live source
  have orderUnique := production_block_rpo_nodup rpo
  unfold opt.gvn.gvn_loop2 at run
  refine Extracted.loop_partial _
    (fun (blocks, _, entries, aliases, _, marks, index) =>
      ScanKeepsAliases f (future index) entries marks aliases ∧ scanShape blocks = scanShape f.blocks)
    (fun (_, aliases, _, marks) => safe marks aliases)
    ?_ _ ⟨initial, rfl⟩ _ run
  rintro ⟨blocks, table, entries, aliases, removed, marks, index⟩ ⟨valid, shape⟩
  constructor
  · intro result done
    simp only [opt.gvn.gvn_loop2.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      intro source
      have lookup := valid.2.2 source
      cases read : aliases.val[source.val]? with
      | none => simpa only [read] using lookup
      | some target =>
        rw [read] at lookup
        by_cases eq : source = target
        · subst target
          simpa only [ite_eq_left rfl, ite_true] using lookup
        · simp only [ite_eq_right eq] at lookup
          exact lookup.live unique
  · intro next step
    simp only [opt.gvn.gvn_loop2.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨row, readRow, step⟩ := step
      simp only [lift, bind_ok] at step
      rw [bind_eq_ok] at step
      obtain ⟨block, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨⟨nextBlocks, nextTable, nextEntries, nextAliases, nextRemoved, nextMarks⟩, scanned, step⟩ := step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨cursor, advances, step⟩ := step
      cases Result.ok_injective step
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ readRow
      have rest : order.val.drop index.val = row :: order.val.drop cursor.val := by
        rw [add1_ok _ _ advances, List.drop_eq_getElem_cons inside, ← selected]
      have noRevisit : ¬ pendingRows (order.val.drop cursor.val) (UScalar.cast .Usize row).val := by
        rintro ⟨other, later, same⟩
        rw [cast_usize] at same
        cases UScalar.eq_of_val_eq same
        have suffixUnique := orderUnique.sublist (List.drop_sublist index.val order.val)
        rw [rest] at suffixUnique
        exact (List.nodup_cons.mp suffixUnique).1 later
      apply scan_block_keeps_aliases unique shape noRevisit _ scanned
      apply valid.weaken
      intro r i atRow
      change pendingRows (order.val.drop index.val) r
      rw [rest]
      rcases atRow with ⟨rfl, _⟩ | ⟨other, member, value⟩
      · exact ⟨row, List.mem_cons_self, (cast_usize row).symm⟩
      · exact ⟨other, List.mem_cons_of_mem _ member, value⟩
    · simp at step

private theorem chase_live_alias {aliases : Slice ssa.ValId} {start result : ssa.ValId}
    {live : ssa.ValId → Prop}
    (targets : ∀ (source target : ssa.ValId), aliases.val[source.val]? = some target → live target)
    (path : AliasPath aliases start result) (initial : live start) : live result := by
  cases path with
  | refl => exact initial
  | extend _ lookup => exact targets _ _ lookup

/-- Resolving a production alias table preserves both its domain and the
liveness of every representative that can be addressed by a CoreSSA ID. -/
private theorem resolve_retains_aliases {aliases resolved : Slice ssa.ValId} {live : ssa.ValId → Prop}
    (input : ∀ source : ssa.ValId, match aliases.val[source.val]? with
      | none => live source
      | some target => live target)
    (run : opt.rewrite.resolve_subst aliases = ok resolved) :
    ∀ source : ssa.ValId, match resolved.val[source.val]? with
    | none => live source
    | some target => live target := by
  let valid (values : Slice ssa.ValId) :=
    ∀ source : ssa.ValId, match values.val[source.val]? with
    | none => live source
    | some target => live target
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  refine Extracted.loop_partial _ (fun (table, _) => valid table) valid ?_ _ input _ run
  rintro ⟨table, index⟩ safe
  constructor
  · intro result done
    simp only [opt.rewrite.resolve_subst_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact safe
  · intro next more
    simp only [opt.rewrite.resolve_subst_loop0.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨start, read, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨target, chased, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨updated, written, more⟩ := more
      rw [bind_eq_ok] at more
      obtain ⟨_, _, more⟩ := more
      simp at more
      subst next
      obtain ⟨inBounds, atStart⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      have startAt : table.val[index.val]? = some start :=
        (List.getElem?_eq_getElem inBounds).trans (congrArg some atStart.symm)
      obtain ⟨_, newValues⟩ := BeamcCore.Opt.InterfProofs.update_ok _ _ _ _ written
      have targets (source target : ssa.ValId) (atSource : table.val[source.val]? = some target) :
          live target := by simpa only [atSource] using safe source
      intro source
      change (match updated.val[source.val]? with | none => live source | some target => live target)
      rw [newValues]
      by_cases same : index.val = source.val
      · rw [← same, List.getElem?_set_self inBounds]
        exact chase_live_alias targets (production_alias_path chased) (targets source start (same ▸ startAt))
      · rw [List.getElem?_set_ne same]
        exact safe source
    · simp at more

/-- Every resolved production operand points to a register whose definition
survives compaction. Out-of-table identity substitutions also survive. -/
theorem GvnExecution.replacement_retained {input optimized : ssa.SsaProgram}
    {fi : Std.Usize} {removed : Std.U32} (run : GvnExecution input optimized fi removed)
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32) (value : ssa.ValId) :
    ¬ DeletedValue run.original run.marks (replacementId run.resolved value) := by
  have noMarks := initial_gvn_bitmap_empty run.initializeMarks
  have safe := scan_keeps_aliases (verified_unique_destinations checked fits)
    run.blockOrder run.initializeAliases noMarks run.scan
  have valid := resolve_retains_aliases (live := fun id => ¬ DeletedValue run.original run.marks id)
    safe (production_apply_substitution run.substitution).1 value
  unfold replacementId
  cases read : run.resolved.val[value.val]? with
  | none => simpa only [read, Option.getD_none] using valid
  | some target => simpa only [read, Option.getD_some] using valid

end BeamcProofs.Opt.FullPassSound.Gvn
