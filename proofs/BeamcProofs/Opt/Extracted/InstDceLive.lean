import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.InstDce
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.InstDceLive

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind sidx_ok cast_usize)

private abbrev Worklist := opt.util.Stack Std.U32

/-- The Rust enqueue operation extends the live set and adds exactly the
fresh values to the pending work. Elements already pending remain pending. -/
structure MarkExtension (activate : Nat → Prop)
    (source target : opt.util.BitSet) (before after : Worklist) : Prop where
  bounded : after.len.val ≤ after.items.val.length
  marked : ∀ id, bmem target id = true ↔ bmem source id = true ∨ activate id
  pending_kept : ∀ v ∈ pending before, v ∈ pending after
  pending_added : ∀ v ∈ pending after, v ∈ pending before ∨ activate v.val
  fresh : ∀ id, activate id → bmem source id = false → ∃ v ∈ pending after, v.val = id

theorem MarkExtension.congr {a b : Nat → Prop} {source target before after}
    (step : MarkExtension a source target before after) (eq : ∀ v, a v ↔ b v) :
    MarkExtension b source target before after := by
  refine ⟨step.bounded, fun id => (step.marked id).trans (or_congr Iff.rfl (eq id)),
    step.pending_kept, ?_, ?_⟩
  · intro v queued
    exact (step.pending_added v queued).imp id (eq _).mp
  · intro id active unseen
    exact step.fresh id ((eq id).mpr active) unseen

private theorem MarkExtension.identity {marks work}
    (bounded : work.len.val ≤ work.items.val.length) :
    MarkExtension (fun _ => False) marks marks work work :=
  ⟨bounded, fun _ => by simp, fun _ h => h, fun _ h => .inl h,
    fun _ h _ => h.elim⟩

private theorem MarkExtension.trans {a b : Nat → Prop} {s m t w u v}
    (first : MarkExtension a s m w u) (second : MarkExtension b m t u v) :
    MarkExtension (fun id => a id ∨ b id) s t w v := by
  refine ⟨second.bounded, ?_, ?_, ?_, ?_⟩
  · intro id
    rw [second.marked, first.marked, or_assoc]
  · intro x present
    exact second.pending_kept x (first.pending_kept x present)
  · intro x present
    rcases second.pending_added x present with old | active
    · exact (first.pending_added x old).imp id Or.inl
    · exact .inr (.inr active)
  · intro id activates unseen
    cases seen : bmem m id
    · rcases activates with active | active
      · have hit := (first.marked id).mpr (.inr active)
        simp [seen] at hit
      · exact second.fresh id active seen
    · have old := (first.marked id).mp seen
      rw [unseen] at old
      have hit : a id := by simpa using old
      obtain ⟨x, waiting, eq⟩ := first.fresh id hit unseen
      exact ⟨x, second.pending_kept x waiting, eq⟩

/-- Exact mark-and-enqueue behavior of the actual Rust worklist insertion. -/
theorem mark_extension {source target before after} {value : ssa.ValId}
    (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.mark source before value = ok (target, after)) :
    MarkExtension (fun id => id = value.val) source target before after := by
  unfold opt.rewrite.mark at run
  obtain ⟨updated, inserted, contains⟩ := insert_spec source (UScalar.cast .Usize value)
  simp only [lift, bind_ok, inserted, cast_usize] at run contains
  have exactSet (id : Nat) : bmem updated id = true ↔
      bmem source id = true ∨ id = value.val := by
    rw [contains]
    simp
  change (if !bmem source value.val then do
      let stack ← opt.util.Stack.push core.marker.CopyU32 before value
      ok (updated, stack)
    else ok (updated, before)) = ok (target, after) at run
  split at run
  · rename_i newlyMarked
    rw [bind_eq_ok] at run
    obtain ⟨stack, pushed, run⟩ := run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨range, values⟩ := stack_push_pending bounded pushed
    refine ⟨range, exactSet, ?_, ?_, ?_⟩
    · intro v hv
      simp [values, hv]
    · intro v hv
      rw [values, List.mem_append, List.mem_singleton] at hv
      exact hv.imp id (congrArg (fun v : Std.U32 => v.val))
    · intro _ eq _
      exact ⟨value, by simp [values], eq.symm⟩
  · rename_i already
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨bounded, exactSet, fun _ h => h, fun _ h => .inl h, ?_⟩
    intro _ eq unseen
    rw [eq] at unseen
    exact (already (by simp [unseen])).elim

private def Occurs (values : List ssa.ValId) (id : Nat) : Prop :=
  ∃ v ∈ values, v.val = id

/-- The shared production loop marks every operand in the supplied row. -/
theorem mark_uses_extension (values : Slice ssa.ValId)
    {source target : opt.util.BitSet} {before after : Worklist}
    (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.mark_uses values source before = ok (target, after)) :
    MarkExtension (Occurs values.val) source target before after := by
  unfold opt.rewrite.mark_uses opt.rewrite.mark_uses_loop at run
  refine loop_ind _ (fun (_, _, k) => values.val.length - k.val)
    (fun (live, stack, k) => k.val ≤ values.val.length ∧
      MarkExtension (Occurs (values.val.take k.val)) source live before stack)
    (fun (live, stack) => MarkExtension (Occurs values.val) source live before stack) ?_ _ _
    ⟨by simp, (MarkExtension.identity (marks := source) bounded).congr (by simp [Occurs])⟩ run
  rintro ⟨marks, stack, k⟩ ⟨bound, prior⟩
  constructor
  · intro out next
    simp only [opt.rewrite.mark_uses_loop.body] at next
    split at next
    · simp [bind_eq_ok] at next
    · rename_i finished
      have len : k.val = values.val.length := by
        have : values.val.length ≤ k.val := by simpa using finished
        omega
      have eq : (marks, stack) = out := by simpa using next
      subst out
      simpa only [len, List.take_length] using prior
  · intro out next
    simp only [opt.rewrite.mark_uses_loop.body] at next
    split at next
    · rw [bind_eq_ok] at next
      obtain ⟨x, read, next⟩ := next
      obtain ⟨inside, eq⟩ := sidx_ok _ _ _ read
      rw [bind_eq_ok] at next
      obtain ⟨⟨marks', stack'⟩, mark, next⟩ := next
      change (do
        let k' ← k + 1#usize
        ok (cont (marks', stack', k'))) = ok (cont out) at next
      rw [bind_eq_ok] at next
      obtain ⟨k', advance, next⟩ := next
      simp at next
      subst out
      have cursor := add1_ok _ _ advance
      have one := mark_extension prior.bounded mark
      refine ⟨⟨by omega, (prior.trans one).congr ?_⟩, by simp only; omega⟩
      intro id
      simp only [cursor, List.take_succ_eq_append_getElem inside, ← eq, Occurs,
        List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨v, h, hv⟩ | hv)
        · exact ⟨v, .inl h, hv⟩
        · exact ⟨x, .inr rfl, hv.symm⟩
      · rintro ⟨v, hv | rfl, h⟩
        · exact .inl ⟨v, hv, h⟩
        · exact .inr h.symm
    · simp at next

private theorem empty_scratch {before after : alloc.vec.Vec ssa.ValId}
    (run : alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone before 0#usize
      (0#u32 : ssa.ValId) = ok after) :
    after = alloc.vec.Vec.new ssa.ValId := by
  obtain ⟨empty, success, contents⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone before
      0#usize (0#u32 : ssa.ValId) rfl)
  have same := Result.ok_injective (run.symm.trans success)
  subst empty
  apply alloc.vec.Vec.ext
  simpa [alloc.vec.Vec.new, List.resize] using contents

/-- Uses of an instruction as enumerated by the production optimizer. -/
def InstructionUse (ins : ssa.SsaInstr) (id : Nat) : Prop :=
  ∃ reads, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok reads ∧
    Occurs reads.val id

private theorem mark_instr_extension {ins scratch defs source target before after}
    (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.mark_instr_uses ins scratch source before = ok (defs, target, after)) :
    MarkExtension (InstructionUse ins) source target before after := by
  unfold opt.rewrite.mark_instr_uses at run
  rw [bind_eq_ok] at run
  obtain ⟨empty, reset, run⟩ := run
  rw [empty_scratch reset] at run
  rw [bind_eq_ok] at run
  obtain ⟨uses, reads, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨marks, work⟩, scan, run⟩ := run
  change ok (uses, marks, work) = ok (defs, target, after) at run
  simp only [Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  apply (mark_uses_extension uses.deref bounded scan).congr
  intro id
  simp only [BeamcProofs.Ssa.deref_val]
  constructor
  · intro known
    exact ⟨uses, reads, known⟩
  · rintro ⟨other, eq, known⟩
    cases Result.ok_injective (reads.symm.trans eq)
    exact known

/-- Roots seeded by terminators. Ordinary CFG edge arguments are visited
when their corresponding destination parameter becomes live. -/
def TerminatorRoot (term : ssa.SsaTerm) (id : Nat) : Prop :=
  match term with
  | .Jump _ _ => False
  | .Branch cond _ _ _ _ => id = cond.val
  | .Switch val _ _ _ _ => id = val.val
  | _ => ∃ reads, opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok reads ∧
      Occurs reads.val id

private theorem mark_term_extension {term scratch defs source target before after}
    (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.mark_term_roots term scratch source before = ok (defs, target, after)) :
    MarkExtension (TerminatorRoot term) source target before after := by
  cases term <;> simp only [opt.rewrite.mark_term_roots] at run
  case Jump =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, rfl⟩ := run
    exact MarkExtension.identity bounded
  case Branch | Switch =>
    rw [bind_eq_ok] at run
    obtain ⟨⟨marks, work⟩, mark, run⟩ := run
    change ok (scratch, marks, work) = ok (defs, target, after) at run
    simp only [Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, rfl⟩ := run
    exact mark_extension bounded mark
  all_goals
    rw [bind_eq_ok] at run
    obtain ⟨empty, reset, run⟩ := run
    rw [empty_scratch reset] at run
    rw [bind_eq_ok] at run
    obtain ⟨uses, reads, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨⟨marks, work⟩, scan, run⟩ := run
    change ok (uses, marks, work) = ok (defs, target, after) at run
    simp only [Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    apply (mark_uses_extension uses.deref bounded scan).congr
    intro id
    simp only [BeamcProofs.Ssa.deref_val, TerminatorRoot]
    constructor
    · intro found
      exact ⟨uses, reads, found⟩
    · rintro ⟨other, same, known⟩
      cases Result.ok_injective (reads.symm.trans same)
      exact known

/-- Every normal predecessor contributes the value sent to a live parameter.
The witness identifies its original edge arm and parameter index. -/
def IncomingArgument (f : ssa.SsaFunction) (incoming : List (Std.U32 × Std.U32))
    (param : Std.Usize) (id : Nat) : Prop :=
  ∃ edge ∈ incoming, ∃ arg : ssa.ValId,
    opt.rewrite.edge_arg f edge.1 edge.2 param = ok (some arg) ∧ arg.val = id

private theorem mark_incoming_extension (f : ssa.SsaFunction)
    (incoming : Slice (Std.U32 × Std.U32)) (param : Std.Usize)
    {source target before after} (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.mark_incoming_args f incoming param source before = ok (target, after)) :
    MarkExtension (IncomingArgument f incoming.val param) source target before after := by
  unfold opt.rewrite.mark_incoming_args opt.rewrite.mark_incoming_args_loop at run
  refine loop_ind _ (fun (_, _, k) => incoming.val.length - k.val)
    (fun (live, stack, k) => k.val ≤ incoming.val.length ∧
      MarkExtension (IncomingArgument f (incoming.val.take k.val) param) source live before stack)
    (fun (live, stack) => MarkExtension (IncomingArgument f incoming.val param)
      source live before stack) ?_ _ _
    ⟨by simp, (MarkExtension.identity (marks := source) bounded).congr (by simp [IncomingArgument])⟩ run
  rintro ⟨marks, stack, k⟩ ⟨bound, prior⟩
  constructor
  · intro result next
    simp only [opt.rewrite.mark_incoming_args_loop.body] at next
    split at next
    · simp [bind_eq_ok] at next
    · rename_i finished
      have len : k.val = incoming.val.length := by
        have : incoming.val.length ≤ k.val := by simpa using finished
        omega
      have eq : (marks, stack) = result := by simpa using next
      subst result
      simpa only [len, List.take_length] using prior
  · intro result next
    simp only [opt.rewrite.mark_incoming_args_loop.body] at next
    split at next
    · rw [bind_eq_ok] at next
      obtain ⟨⟨pred, arm⟩, read, next⟩ := next
      obtain ⟨inside, eq⟩ := sidx_ok _ _ _ read
      change (do
        let found ← opt.rewrite.edge_arg f pred arm param
        let (marks', stack') ← match found with
          | none => ok (marks, stack)
          | some arg => opt.rewrite.mark marks stack arg
        let k' ← k + 1#usize
        ok (cont (marks', stack', k'))) = ok (cont result) at next
      rw [bind_eq_ok] at next
      obtain ⟨found, get, next⟩ := next
      rw [bind_eq_ok] at next
      obtain ⟨⟨marks', stack'⟩, mark, next⟩ := next
      change (do
        let k' ← k + 1#usize
        ok (cont (marks', stack', k'))) = ok (cont result) at next
      rw [bind_eq_ok] at next
      obtain ⟨k', advance, next⟩ := next
      simp at next
      subst result
      have cursor := add1_ok _ _ advance
      have edgeSpec : MarkExtension (IncomingArgument f [(pred, arm)] param)
          marks marks' stack stack' := by
        cases found with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective mark)
          exact (MarkExtension.identity (marks := marks) prior.bounded).congr
            (by simp [IncomingArgument, get])
        | some arg =>
          exact (mark_extension prior.bounded mark).congr (by simp [IncomingArgument, get, eq_comm])
      refine ⟨⟨by omega, (prior.trans edgeSpec).congr ?_⟩, by simp only; omega⟩
      intro id
      rw [cursor, List.take_succ_eq_append_getElem inside, ← eq]
      constructor
      · rintro (⟨edge, member, arg, readArg, val⟩ | ⟨edge, member, arg, readArg, val⟩)
        · exact ⟨edge, List.mem_append_left _ member, arg, readArg, val⟩
        · exact ⟨edge, List.mem_append_right _ member, arg, readArg, val⟩
      · rintro ⟨edge, member, arg, readArg, val⟩
        rcases List.mem_append.mp member with previous | current
        · exact .inl ⟨edge, previous, arg, readArg, val⟩
        · exact .inr ⟨edge, current, arg, readArg, val⟩
    · simp at next

/-- An instruction starts the marking traversal exactly when Rust classifies
it as non-removable and the value occurs among its reads. -/
def EffectRoot (types : Slice ssa.ValType) (instrs : List ssa.SsaInstr) (id : Nat) : Prop :=
  ∃ ins ∈ instrs, opt.rewrite.removable_with_types types ins = ok false ∧ InstructionUse ins id

private theorem mark_effect_extension (types : Slice ssa.ValType) (instrs : Slice ssa.SsaInstr)
    {source target before after scratch uses} (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.mark_effect_roots types instrs scratch source before = ok (uses, target, after)) :
    MarkExtension (EffectRoot types instrs.val) source target before after := by
  unfold opt.rewrite.mark_effect_roots opt.rewrite.mark_effect_roots_loop at run
  refine loop_ind _ (fun (_, _, _, i) => instrs.val.length - i.val)
    (fun (_, live, stack, i) => i.val ≤ instrs.val.length ∧
      MarkExtension (EffectRoot types (instrs.val.take i.val)) source live before stack)
    (fun (_, live, stack) => MarkExtension (EffectRoot types instrs.val) source live before stack)
    ?_ _ _ ⟨by simp, (MarkExtension.identity (marks := source) bounded).congr (by simp [EffectRoot])⟩ run
  rintro ⟨reads, marks, stack, i⟩ ⟨bound, prior⟩
  constructor
  · intro result next
    simp only [opt.rewrite.mark_effect_roots_loop.body] at next
    split at next
    · simp [bind_eq_ok] at next
    · rename_i finished
      have len : i.val = instrs.val.length := by
        have : instrs.val.length ≤ i.val := by simpa using finished
        omega
      have eq : (reads, marks, stack) = result := by simpa using next
      subst result
      simpa only [len, List.take_length] using prior
  · intro result next
    simp only [opt.rewrite.mark_effect_roots_loop.body] at next
    split at next
    · rw [bind_eq_ok] at next
      obtain ⟨instr, get, next⟩ := next
      obtain ⟨inside, eq⟩ := sidx_ok _ _ _ get
      rw [bind_eq_ok] at next
      obtain ⟨removable, classify, next⟩ := next
      rw [bind_eq_ok] at next
      obtain ⟨⟨reads', marks', stack'⟩, mark, next⟩ := next
      change (do
        let i' ← i + 1#usize
        ok (cont (reads', marks', stack', i'))) = ok (cont result) at next
      rw [bind_eq_ok] at next
      obtain ⟨i', incr, next⟩ := next
      simp at next
      subst result
      have cursor := add1_ok _ _ incr
      have one : MarkExtension (EffectRoot types [instr]) marks marks' stack stack' := by
        cases removable
        · exact (mark_instr_extension prior.bounded mark).congr (by simp [EffectRoot, classify])
        · change ok (reads, marks, stack) = ok (reads', marks', stack') at mark
          simp only [Result.ok.injEq, Prod.mk.injEq] at mark
          obtain ⟨_, rfl, rfl⟩ := mark
          exact (MarkExtension.identity (marks := marks) prior.bounded).congr
            (by simp [EffectRoot, classify])
      refine ⟨⟨by omega, (prior.trans one).congr ?_⟩, by simp only; omega⟩
      intro id
      rw [cursor, List.take_succ_eq_append_getElem inside, ← eq]
      simp only [EffectRoot, List.mem_append]
      aesop
    · simp at next

/-- Roots taken from a block before examining normal predecessor arguments. -/
def BlockRoot (types : Slice ssa.ValType) (b : ssa.SsaBlock) (id : Nat) : Prop :=
  EffectRoot types b.instrs.val id ∨ TerminatorRoot b.term id

private def BlockRoots (types : Slice ssa.ValType) (blocks : List ssa.SsaBlock) (id : Nat) : Prop :=
  ∃ b ∈ blocks, BlockRoot types b id

private theorem mark_blocks_extension {blocks : alloc.vec.Vec ssa.SsaBlock}
    {types : alloc.vec.Vec ssa.ValType} {source target before after scratch uses}
    (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.dce_loop0 blocks types source before scratch 0#usize = ok (target, after, uses)) :
    MarkExtension (BlockRoots types.deref blocks.val) source target before after := by
  unfold opt.rewrite.dce_loop0 at run
  refine loop_ind _ (fun (_, _, _, i) => blocks.val.length - i.val)
    (fun (live, stack, _, i) => i.val ≤ blocks.val.length ∧
      MarkExtension (BlockRoots types.deref (blocks.val.take i.val)) source live before stack)
    (fun (live, stack, _) => MarkExtension (BlockRoots types.deref blocks.val) source live before stack)
    ?_ _ _ ⟨by simp, (MarkExtension.identity (marks := source) bounded).congr (by simp [BlockRoots])⟩ run
  rintro ⟨marks, stack, reads, i⟩ ⟨bound, prior⟩
  constructor
  · intro result next
    simp only [opt.rewrite.dce_loop0.body] at next
    split at next
    · simp [bind_eq_ok] at next
    · rename_i finished
      have len : i.val = blocks.val.length := by
        have : blocks.val.length ≤ i.val := by simpa using finished
        omega
      have eq : (marks, stack, reads) = result := by simpa using next
      subst result
      simpa only [len, List.take_length] using prior
  · intro result next
    simp only [opt.rewrite.dce_loop0.body] at next
    split at next
    · rw [bind_eq_ok] at next
      obtain ⟨block, get, next⟩ := next
      obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ get
      rw [bind_eq_ok] at next
      obtain ⟨⟨reads', marks', stack'⟩, effects, next⟩ := next
      have seeded := mark_effect_extension types.deref block.instrs.deref prior.bounded effects
      change (do
        let (reads'', marks'', stack'') ← opt.rewrite.mark_term_roots block.term reads' marks' stack'
        let i' ← i + 1#usize
        ok (cont (marks'', stack'', reads'', i'))) = ok (cont result) at next
      rw [bind_eq_ok] at next
      obtain ⟨⟨reads'', marks'', stack''⟩, terms, next⟩ := next
      have termSeed := mark_term_extension seeded.bounded terms
      change (do
        let i' ← i + 1#usize
        ok (cont (marks'', stack'', reads'', i'))) = ok (cont result) at next
      rw [bind_eq_ok] at next
      obtain ⟨i', incr, next⟩ := next
      simp at next
      subst result
      have cursor := add1_ok _ _ incr
      have within : MarkExtension (BlockRoots types.deref [block]) marks marks'' stack stack'' :=
        (seeded.trans termSeed).congr (by simp [BlockRoots, BlockRoot])
      refine ⟨⟨by omega, (prior.trans within).congr ?_⟩, by simp only; omega⟩
      intro id
      rw [cursor, List.take_succ_eq_append_getElem inside, ← eq]
      simp only [BlockRoots, List.mem_append]
      aesop
    · simp at next

private theorem mark_entry_extension {blocks : alloc.vec.Vec ssa.SsaBlock}
    {entry : ssa.SsaBlock} (entryAt : blocks.val[0]? = some entry)
    {source target before after} (bounded : before.len.val ≤ before.items.val.length)
    (run : opt.rewrite.dce_loop1 blocks source before 0#usize = ok (target, after)) :
    MarkExtension (Occurs entry.params.val) source target before after := by
  unfold opt.rewrite.dce_loop1 at run
  refine loop_ind _ (fun (_, _, k) => entry.params.val.length - k.val)
    (fun (live, stack, k) => k.val ≤ entry.params.val.length ∧
      MarkExtension (Occurs (entry.params.val.take k.val)) source live before stack)
    (fun (live, stack) => MarkExtension (Occurs entry.params.val) source live before stack) ?_ _ _
    ⟨by simp, (MarkExtension.identity (marks := source) bounded).congr (by simp [Occurs])⟩ run
  have isEntry (b : ssa.SsaBlock)
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
        blocks 0#usize = ok b) : b = entry := by
    obtain ⟨range, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
    exact Option.some.inj ((congrArg some eq).trans
      ((List.getElem?_eq_getElem range).symm.trans entryAt))
  rintro ⟨marks, stack, k⟩ ⟨bound, prior⟩
  constructor
  · intro out next
    simp only [opt.rewrite.dce_loop1.body] at next
    rw [bind_eq_ok] at next
    obtain ⟨b, read, next⟩ := next
    rw [isEntry b read] at next
    split at next
    · simp [bind_eq_ok] at next
    · rename_i finished
      have len : k.val = entry.params.val.length := by
        have : entry.params.val.length ≤ k.val := by simpa using finished
        omega
      have eq : (marks, stack) = out := by simpa using next
      subst out
      simpa only [len, List.take_length] using prior
  · intro out next
    simp only [opt.rewrite.dce_loop1.body] at next
    rw [bind_eq_ok] at next
    obtain ⟨b, read, next⟩ := next
    rw [isEntry b read] at next
    split at next
    · rw [bind_eq_ok] at next
      obtain ⟨x, read, next⟩ := next
      obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      rw [bind_eq_ok] at next
      obtain ⟨⟨marks', stack'⟩, mark, next⟩ := next
      change (do
        let k' ← k + 1#usize
        ok (cont (marks', stack', k'))) = ok (cont out) at next
      rw [bind_eq_ok] at next
      obtain ⟨k', advance, next⟩ := next
      simp at next
      subst out
      have cursor := add1_ok _ _ advance
      have one := mark_extension prior.bounded mark
      refine ⟨⟨by omega, (prior.trans one).congr ?_⟩, by simp only; omega⟩
      intro id
      simp only [cursor, List.take_succ_eq_append_getElem inside, ← eq, Occurs,
        List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨v, h, hv⟩ | hv)
        · exact ⟨v, .inl h, hv⟩
        · exact ⟨x, .inr rfl, hv.symm⟩
      · rintro ⟨v, hv | rfl, h⟩
        · exact .inl ⟨v, hv, h⟩
        · exact .inr h.symm
    · simp at next

/-- Membership in the least set containing the roots and closed under the
value-dependency relation. -/
inductive LiveValue (root : Nat → Prop) (depends : Nat → Nat → Prop) : Nat → Prop
  | seed {id} : root id → LiveValue root depends id
  | use {id used} : LiveValue root depends id → depends id used → LiveValue root depends used

private structure LiveWorklist (root : Nat → Prop) (depends : Nat → Nat → Prop)
    (marks : opt.util.BitSet) (stack : Worklist) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  sound : ∀ id, bmem marks id = true → LiveValue root depends id
  queued : ∀ v ∈ pending stack, bmem marks v.val = true
  roots : ∀ id, root id → bmem marks id = true
  closed : ∀ id, bmem marks id = true → (∀ v ∈ pending stack, v.val ≠ id) →
    ∀ used, depends id used → bmem marks used = true

private theorem LiveWorklist.advance {root depends marks work rest next newWork} {top : Std.U32}
    (before : LiveWorklist root depends marks work)
    (pop : pending work = pending rest ++ [top])
    (mark : MarkExtension (depends top.val) marks next rest newWork) :
    LiveWorklist root depends next newWork := by
  have discovered : bmem marks top.val = true := before.queued top (by simp [pop])
  have original {id : Nat} (marked : bmem marks id = true) : bmem next id = true :=
    (mark.marked id).mpr (.inl marked)
  refine ⟨mark.bounded, ?_, ?_, fun id root => original (before.roots id root), ?_⟩
  · intro id marked
    rcases (mark.marked id).mp marked with previous | dependency
    · exact before.sound id previous
    · exact .use (before.sound top.val discovered) dependency
  · intro v queued
    rcases mark.pending_added v queued with previous | added
    · exact original (before.queued v (by simp [pop, previous]))
    · exact (mark.marked v.val).mpr (.inr added)
  · intro id marked noWork used dependency
    by_cases beingVisited : id = top.val
    · subst id
      exact (mark.marked used).mpr (.inr dependency)
    · have prev : bmem marks id = true := by
        cases previous : bmem marks id
        · have added : depends top.val id := by
            simpa [previous] using (mark.marked id).mp marked
          obtain ⟨v, waiting, eq⟩ := mark.fresh id added previous
          exact (noWork v waiting eq).elim
        · rfl
      have noOldWork : ∀ v ∈ pending work, v.val ≠ id := by
        intro v member
        rw [pop, List.mem_append, List.mem_singleton] at member
        rcases member with previous | rfl
        · exact noWork v (mark.pending_kept v previous)
        · exact Ne.symm beingVisited
      exact original (before.closed id prev noOldWork used dependency)

private theorem LiveWorklist.exact {root depends marks work}
    (state : LiveWorklist root depends marks work) (empty : pending work = []) :
    ∀ id, bmem marks id = true ↔ LiveValue root depends id := by
  intro id
  refine ⟨state.sound id, ?_⟩
  intro live
  induction live with
  | seed root => exact state.roots _ root
  | use _ dependency ih =>
    exact state.closed _ ih (by simp [empty]) _ dependency

private theorem index_read {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {value : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok value) :
    v.val[i.val]? = some value := by
  obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact (List.getElem?_eq_getElem inside).trans (congrArg some eq.symm)

/-- A production dependency follows an instruction's operand or the value
supplied by a predecessor to the selected block parameter. -/
def ValueDependency (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32))) (node id : Nat) : Prop :=
  match defs.val[node]? with
  | some (.Instr block idx) =>
    ∃ b ins, f.blocks.val[block.val]? = some b ∧ b.instrs.val[idx.val]? = some ins ∧
        InstructionUse ins id
  | some (.Param block idx) =>
    ∃ row, edges.val[block.val]? = some row ∧
      IncomingArgument f row.val (UScalar.cast .Usize idx) id
  | _ => False

private theorem expand_value {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32))}
    {root marks work marks' work' reads reads'}
    (before : LiveWorklist root (ValueDependency f defs edges) marks work)
    (run : opt.rewrite.dce_loop2.body f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs edges marks work reads =
        ok (cont (marks', work', reads'))) :
    LiveWorklist root (ValueDependency f defs edges) marks' work' := by
  simp only [opt.rewrite.dce_loop2.body, opt.util.Stack.is_empty, bind_ok] at run
  split at run
  · simp at run
  · rw [bind_eq_ok] at run
    obtain ⟨⟨top, rest⟩, take, run⟩ := run
    obtain ⟨bounded, popped⟩ := stack_take_pending take
    apply before.advance popped
    change Std.bind (lift (UScalar.cast .Usize top)) _ = _ at run
    simp only [lift, bind_ok] at run
    split at run
    · rw [bind_eq_ok] at run
      obtain ⟨site, get, run⟩ := run
      have siteAt : defs.val[top.val]? = some site := by
        simpa only [cast_usize] using index_read get
      cases site with
      | Undef =>
        simp at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        exact (MarkExtension.identity (marks := marks) bounded).congr
          (by simp [ValueDependency, siteAt])
      | Multi =>
        simp at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        exact (MarkExtension.identity (marks := marks) bounded).congr
          (by simp [ValueDependency, siteAt])
      | Param block index =>
        rw [bind_eq_ok] at run
        obtain ⟨row, read, run⟩ := run
        have atRow : edges.val[block.val]? = some row := by
          simpa only [cast_usize] using index_read read
        rw [bind_eq_ok] at run
        obtain ⟨⟨live, pending⟩, scan, run⟩ := run
        change ok (cont (live, pending, reads)) = ok (cont (marks', work', reads')) at run
        simp only [Result.ok.injEq, cont.injEq, Prod.mk.injEq] at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        apply (mark_incoming_extension f row.deref (UScalar.cast .Usize index) bounded scan).congr
        intro id
        simp [ValueDependency, siteAt, atRow]
      | Instr block index =>
        rw [bind_eq_ok] at run
        obtain ⟨basicBlock, blockRead, run⟩ := run
        have atBlock : f.blocks.val[block.val]? = some basicBlock := by
          simpa only [cast_usize] using index_read blockRead
        rw [bind_eq_ok] at run
        obtain ⟨ins, read, run⟩ := run
        have atIns : basicBlock.instrs.val[index.val]? = some ins := by
          simpa only [cast_usize] using index_read read
        rw [bind_eq_ok] at run
        obtain ⟨⟨scratch, live, pending⟩, scan, run⟩ := run
        change ok (cont (live, pending, scratch)) = ok (cont (marks', work', reads')) at run
        simp only [Result.ok.injEq, cont.injEq, Prod.mk.injEq] at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        apply (mark_instr_extension bounded scan).congr
        intro id
        simp [ValueDependency, siteAt, atBlock, atIns]
    · rename_i outside
      have missing : defs.val[top.val]? = none := by
        apply List.getElem?_eq_none
        have h : defs.val.length ≤ (UScalar.cast .Usize top).val := by simpa using outside
        simpa only [cast_usize] using h
      simp at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact (MarkExtension.identity (marks := marks) bounded).congr
        (by simp [ValueDependency, missing])

private theorem worklist_closure {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32))}
    {root marks work reads result}
    (initial : LiveWorklist root (ValueDependency f defs edges) marks work)
    (run : opt.rewrite.dce_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs edges marks work reads = ok result) :
    ∀ id, bmem result id = true ↔ LiveValue root (ValueDependency f defs edges) id := by
  unfold opt.rewrite.dce_loop2 at run
  refine loop_partial _
    (fun (live, stack, _) => LiveWorklist root (ValueDependency f defs edges) live stack)
    (fun live => ∀ id, bmem live id = true ↔ LiveValue root (ValueDependency f defs edges) id)
    ?_ _ initial _ run
  rintro ⟨live, stack, scratch⟩ before
  constructor
  · intro result step
    simp only [opt.rewrite.dce_loop2.body, opt.util.Stack.is_empty, bind_ok] at step
    split at step
    · rename_i empty
      have lenZero : stack.len.val = 0 := by
        have h : stack.len = 0#usize := of_decide_eq_true empty
        simp [h]
      have eq : live = result := by simpa using step
      subst result
      exact before.exact (by simp [pending, lenZero])
    · rw [bind_eq_ok] at step
      obtain ⟨⟨top, rest⟩, _, step⟩ := step
      change Std.bind (lift (UScalar.cast .Usize top)) _ = _ at step
      simp only [lift, bind_ok] at step
      split at step
      · rw [bind_eq_ok] at step
        obtain ⟨site, _, step⟩ := step
        cases site <;> simp [bind_eq_ok] at step
      · simp at step
  · rintro ⟨live', stack', scratch'⟩ step
    exact expand_value before step

/-- Inputs to DCE's worklist are all recorded effect and terminal operands,
plus every parameter of the ABI entry block. -/
def Root (f : ssa.SsaFunction) (entry : ssa.SsaBlock) (id : Nat) : Prop :=
  BlockRoots f.val_types.deref f.blocks.val id ∨ Occurs entry.params.val id

/-- The successful Rust DCE run uses precisely the least live set generated
by its actual seed and dependency scans, including propagation through
cycles of live block parameters. -/
theorem dce_least_live_set {f out : ssa.SsaFunction} {entry : ssa.SsaBlock}
    (entryAt : f.blocks.val[0]? = some entry) (run : opt.rewrite.dce f = ok out) :
    ∃ (defs : alloc.vec.Vec opt.cfg.DefSite)
      (edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32)))
      (live : opt.util.BitSet) (swept : alloc.vec.Vec ssa.SsaBlock),
      opt.cfg.def_sites f = ok defs ∧ opt.rewrite.in_edges f = ok edges ∧
      (∀ id, bmem live id = true ↔ LiveValue (Root f entry) (ValueDependency f defs edges) id) ∧
      opt.rewrite.dce_loop3 f.blocks f.val_types live 0#usize
        (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new Bool) = ok swept ∧
      opt.rewrite.dce_loop4 swept edges live 1#usize (alloc.vec.Vec.new Bool) = ok out.blocks ∧
      out = { f with blocks := out.blocks } := by
  unfold opt.rewrite.dce at run
  rw [bind_eq_ok] at run
  obtain ⟨defs, definitions, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨edges, incoming, run⟩ := run
  obtain ⟨empty, emptyResult, noMarks⟩ := BeamcCore.Opt.InterfProofs.new_spec f.val_types.len
  rw [emptyResult, bind_ok] at run
  simp only [opt.util.Stack.new, bind_ok] at run
  let stack : Worklist := ⟨alloc.vec.Vec.new Std.U32, 0#usize⟩
  have emptyWork : pending stack = [] := rfl
  change Std.bind (opt.rewrite.dce_loop0 f.blocks f.val_types empty stack
    (alloc.vec.Vec.new ssa.ValId) 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨seeds, todo, scratch⟩, seedBlocks, run⟩ := run
  have seeded := mark_blocks_extension (by simp [stack]) seedBlocks
  change (do
    let (live, pending) ← opt.rewrite.dce_loop1 f.blocks seeds todo 0#usize
    let live ← opt.rewrite.dce_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs edges live pending scratch
    let swept ← opt.rewrite.dce_loop3 f.blocks f.val_types live 0#usize
      (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new Bool)
    let result ← opt.rewrite.dce_loop4 swept edges live 1#usize (alloc.vec.Vec.new Bool)
    ok { f with blocks := result }) = ok out at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨rootMarks, rootWork⟩, seedEntry, run⟩ := run
  have roots := seeded.trans (mark_entry_extension entryAt seeded.bounded seedEntry)
  have initial : LiveWorklist (Root f entry) (ValueDependency f defs edges) rootMarks rootWork := by
    refine ⟨roots.bounded, ?_, ?_, ?_, ?_⟩
    · intro id live
      have source := (roots.marked id).mp live
      simp only [noMarks, Bool.false_eq_true, false_or] at source
      exact .seed source
    · intro v waiting
      have read := roots.pending_added v waiting
      simp only [emptyWork, List.not_mem_nil, false_or] at read
      exact (roots.marked v.val).mpr (.inr read)
    · intro id root
      exact (roots.marked id).mpr (.inr root)
    · intro id marked noneQueued
      have source := (roots.marked id).mp marked
      simp only [noMarks, Bool.false_eq_true, false_or] at source
      obtain ⟨v, member, eq⟩ := roots.fresh id source (noMarks id)
      exact (noneQueued v member eq).elim
  change (do
    let live ← opt.rewrite.dce_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs edges rootMarks rootWork scratch
    let swept ← opt.rewrite.dce_loop3 f.blocks f.val_types live 0#usize
      (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new Bool)
    let result ← opt.rewrite.dce_loop4 swept edges live 1#usize (alloc.vec.Vec.new Bool)
    ok { f with blocks := result }) = ok out at run
  rw [bind_eq_ok] at run
  obtain ⟨live, close, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨swept, instrs, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨result, params, run⟩ := run
  have eq := Result.ok_injective run
  subst out
  exact ⟨defs, edges, live, swept, definitions, incoming, worklist_closure initial close,
    instrs, params, rfl⟩

/-- The completed Rust pass filters each instruction row using the least
live set, even when the following parameter phase rewrites that block. -/
theorem dce_keeps_exactly_required {f out : ssa.SsaFunction} {entry : ssa.SsaBlock}
    (entryAt : f.blocks.val[0]? = some entry) (run : opt.rewrite.dce f = ok out) :
    ∃ (defs : alloc.vec.Vec opt.cfg.DefSite)
      (edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32)))
      (live : opt.util.BitSet),
      opt.cfg.def_sites f = ok defs ∧ opt.rewrite.in_edges f = ok edges ∧
      (∀ id, bmem live id = true ↔ LiveValue (Root f entry) (ValueDependency f defs edges) id) ∧
      ∀ (i : Nat) (old : ssa.SsaBlock), f.blocks.val[i]? = some old →
        ∃ next : ssa.SsaBlock, out.blocks.val[i]? = some next ∧
          next.instrs.val = InstDce.requiredInstructions f.val_types.deref live old.instrs.val ∧
          next.params.val = (if i = 0 then old.params.val
            else old.params.val.filter (fun id => bmem live id.val)) := by
  obtain ⟨defs, edges, live, swept, definitions, incoming, exactSet, instructions, params, _⟩ :=
    dce_least_live_set entryAt run
  refine ⟨defs, edges, live, definitions, incoming, exactSet, ?_⟩
  intro i old get
  obtain ⟨row, rowAt, originalFields, filtered⟩ := (InstDce.sweep_blocks instructions).2 i old get
  obtain ⟨next, nextAt, same⟩ := InstDce.parameters_keep_instruction_row params rowAt
  have originalParameters := congrArg ssa.SsaBlock.params originalFields
  have sourceParams : row.params = old.params := originalParameters
  have rewroteParams := InstDce.rewritten_parameter_row params rowAt
  refine ⟨next, nextAt, by rw [same, filtered], ?_⟩
  simpa only [nextAt, Option.map_some, Option.some.injEq, sourceParams] using rewroteParams

/-- Every operand consulted by a retained instruction is live. On a
well-formed SSA function, the definition table points to that instruction
for each definition it enumerates. -/
theorem kept_instruction_reads_live {f : ssa.SsaFunction} {entry block : ssa.SsaBlock}
    {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32))} {live : opt.util.BitSet}
    {b j : Std.U32} {instruction : ssa.SsaInstr} {argument : Nat}
    (exactSet : ∀ id, bmem live id = true ↔ LiveValue (Root f entry) (ValueDependency f defs edges) id)
    (blockAt : f.blocks.val[b.val]? = some block)
    (instructionAt : block.instrs.val[j.val]? = some instruction)
    (uniqueDefs : ∀ outputs id, opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) =
      ok outputs → id ∈ outputs.val → defs.val[id.val]? = some (.Instr b j))
    (kept : InstDce.Required f.val_types.deref live instruction)
    (reads : InstructionUse instruction argument) :
    bmem live argument = true := by
  apply (exactSet _).mpr
  rcases kept with effect | ⟨outputs, id, enumerate, defines, active⟩
  · exact .seed (.inl ⟨block, List.mem_of_getElem? blockAt,
      .inl ⟨instruction, List.mem_of_getElem? instructionAt, effect, reads⟩⟩)
  · refine .use ((exactSet _).mp active) ?_
    unfold ValueDependency
    rw [uniqueDefs outputs id enumerate defines]
    exact ⟨block, instruction, blockAt, instructionAt, reads⟩

/-- The source value supplying a live destination parameter is live, using
the same incoming-arm lookup as the Rust worklist. -/
theorem live_parameter_input {f : ssa.SsaFunction} {entry : ssa.SsaBlock}
    {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Std.U32))}
    {row : alloc.vec.Vec (Std.U32 × Std.U32)} {live : opt.util.BitSet}
    {parameter input : ssa.ValId} {block index pred arm : Std.U32}
    (exactSet : ∀ id, bmem live id = true ↔ LiveValue (Root f entry) (ValueDependency f defs edges) id)
    (definition : defs.val[parameter.val]? = some (.Param block index))
    (incoming : edges.val[block.val]? = some row) (member : (pred, arm) ∈ row.val)
    (edge : opt.rewrite.edge_arg f pred arm (UScalar.cast .Usize index) = ok (some input))
    (needed : bmem live parameter.val = true) :
    bmem live input.val = true := by
  apply (exactSet _).mpr
  refine .use ((exactSet _).mp needed) ?_
  unfold ValueDependency
  rw [definition]
  exact ⟨row, incoming, (pred, arm), member, input, edge, rfl⟩

end BeamcProofs.Opt.Extracted.InstDceLive
