import BeamcProofs.Opt.Extracted.BsmFuncWfChain
import BeamcProofs.Opt.Extracted.ProgramReplace
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceEdges
/-
  One accepted `bsm` hoist lowers wherever its input lowers.

  A hoist keeps every block and its parameters. Its output rows are the
  input rows after one value substitution (the start's result becomes its
  binary parameter), with the start removed from the header, and with a new
  start appended to each plain predecessor whose jump now passes the fresh
  context. Every kept instruction and terminator therefore lowers as in the
  input, the appended start lowers as the removed one, and the edited jump
  only changes one argument.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open CoreToFullSsa

/-- A `BsStartMatch` lowers by its failure exit alone. -/
private theorem start_lowering {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link link' : Link}
    {dsts args dsts' args' : alloc.vec.Vec ssa.ValId} {fail : ssa.BlockId} {block : Block}
    (lowered : instr f base entry (.Prim dsts .BsStartMatch args (some fail)) link = some block) :
    ∃ block', instr f base entry (.Prim dsts' .BsStartMatch args' (some fail)) link' = some block' := by
  simp only [instr, CoreToFullSsa.prim, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at lowered ⊢
  obtain ⟨e, he, _⟩ := lowered
  exact ⟨_, e, he, rfl⟩

/-- A jump lowers by its target and argument count alone. -/
private theorem jump_lowering {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {target : ssa.BlockId}
    {args args' : alloc.vec.Vec ssa.ValId} {t : Term}
    (lowered : term f base entry localEntry (.Jump target args) link = some t)
    (width : args'.val.length = args.val.length) :
    ∃ t', term f base entry localEntry (.Jump target args') link = some t' := by
  simp only [term] at lowered ⊢
  cases ran : edge f base entry target args.val with
  | none => simp [ran] at lowered
  | some e =>
    obtain ⟨row, found, same, _⟩ := Licm.reference_edge_exists ran
    rw [Licm.reference_edge_at found (same.trans width.symm)]
    exact ⟨_, rfl⟩

section Hoist

variable {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
  (edit : Hoist before after facts next fi h)
include edit

private theorem Hoist.after_val_types : after.val_types = edit.inserted.val_types := by
  have rows := congrArg ssa.SsaFunction.val_types (RewriteSubst.apply_subst_rows edit.substituted).2.1
  have prep := congrArg ssa.SsaFunction.val_types edit.preparedEq
  simp only at rows prep
  rw [rows, prep]

omit edit in
private theorem no_switch (wf : SsaFuncCoreWf before) : ∀ blk ∈ before.blocks.val, Dce.noSwitch blk.term := by
  intro blk member
  obtain ⟨b, found⟩ := List.getElem?_of_mem member
  have none := wf.noSwitch b blk found
  cases term : blk.term <;> simp_all [Dce.noSwitch]

/-- Each block is the plain predecessor of at most one incoming jump. -/
private theorem Hoist.plain_unique (wf : SsaFuncCoreWf before) :
    ∀ (i j : Nat) (p1 a1 p2 a2 : U32),
      edit.incoming.val[i]? = some (p1, a1) →
      edit.incoming.val[j]? = some (p2, a2) →
      p1.val = p2.val → a1 = opt.ir.ARM_JUMP → a2 = opt.ir.ARM_JUMP → i = j := by
  have nodup : edit.incoming.val.Nodup := by
    have scan := Dce.production_incoming_edges (Nat.le_of_lt wf.blocksBound) (no_switch wf)
      edit.predecessorScan
    simpa [Dce.incomingAt, edit.atIncoming] using scan.2.1 h.val
  intro i j p1 a1 p2 a2 hi hj hp ha1 ha2
  have lti : i < edit.incoming.val.length := (List.getElem?_eq_some_iff.mp hi).1
  have ltj : j < edit.incoming.val.length := (List.getElem?_eq_some_iff.mp hj).1
  have pi : edit.incoming.val[i]'lti = (p1, a1) := Option.some.inj ((List.getElem?_eq_getElem lti).symm.trans hi)
  have pj : edit.incoming.val[j]'ltj = (p2, a2) := Option.some.inj ((List.getElem?_eq_getElem ltj).symm.trans hj)
  have pair : (p1, a1) = (p2, a2) := Prod.ext (UScalar.eq_of_val_eq hp) (ha1.trans ha2.symm)
  exact (List.Nodup.getElem_inj_iff nodup).mp (pi.trans (pair.trans pj.symm))

/-- An inserted row is its input row, or that row with one start appended
and its jump passing one changed argument. -/
private theorem Hoist.inserted_row (wf : SsaFuncCoreWf before) {r : Nat} {blkS : ssa.SsaBlock}
    (found : before.blocks.val[r]? = some blkS) :
    ∃ row, edit.inserted.blocks.val[r]? = some row ∧ row.params = blkS.params ∧
      (∀ x ∈ row.instrs.val, x ∈ blkS.instrs.val ∨ ∃ d a, x = .Prim d .BsStartMatch a (some edit.fail)) ∧
      (row.term = blkS.term ∨ ∃ (target : ssa.BlockId) (args args' : alloc.vec.Vec ssa.ValId), blkS.term = .Jump target args ∧
        row.term = .Jump target args' ∧ args'.val.length = args.val.length) := by
  rcases edgeRewrites_classify edit (edit.plain_unique wf) r blkS found with ⟨same, _⟩ |
    ⟨pred, input, curBefore, curAfter, curFacts, curNext, em, atPred, _, _, plain, original, _, _, placed⟩
  · exact ⟨blkS, same, rfl, fun x member => .inl member, .inl rfl⟩
  · refine ⟨_, placed, rfl, ?_, ?_⟩
    · intro x member
      simp only at member
      rw [em.appended, original, List.mem_append, List.mem_singleton] at member
      rcases member with old | new
      · exact .inl old
      · exact .inr ⟨_, _, new⟩
    · right
      obtain ⟨_, row0, target, args, row0At, jump⟩ := plain
      rw [atPred] at row0At
      cases Option.some.inj (row0At.symm.trans found)
      have updatedTerm : em.updated.term = blkS.term := by
        have current := em.reopened
        rw [em.written, alloc.vec.Vec.set_val_eq,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp em.row).1] at current
        rw [← Option.some.inj current, original]
      have renamed := em.renamed
      rw [updatedTerm, jump] at renamed
      obtain ⟨changed, _⟩ := ArmEdit.jump renamed
      refine ⟨target, args, _, jump, changed, ?_⟩
      simp [alloc.vec.Vec.set_val_eq]

/-- A prepared row is the inserted row, except the header, whose start is removed. -/
private theorem Hoist.prepared_row (wf : SsaFuncCoreWf before) {r : Nat} {blkS : ssa.SsaBlock}
    (found : before.blocks.val[r]? = some blkS) :
    ∃ row, edit.prepared.blocks.val[r]? = some row ∧ row.params = blkS.params ∧
      (∀ x ∈ row.instrs.val, x ∈ blkS.instrs.val ∨ ∃ d a, x = .Prim d .BsStartMatch a (some edit.fail)) ∧
      (row.term = blkS.term ∨ ∃ (target : ssa.BlockId) (args args' : alloc.vec.Vec ssa.ValId), blkS.term = .Jump target args ∧
        row.term = .Jump target args' ∧ args'.val.length = args.val.length) := by
  obtain ⟨row, insertedAt, params, instrs, term⟩ := edit.inserted_row wf found
  have headerInside := (List.getElem?_eq_some_iff.mp edit.beforeRemoval).1
  have preparedBlocks := congrArg ssa.SsaFunction.blocks edit.preparedEq
  simp only at preparedBlocks
  by_cases atHeader : r = h.val
  · subst r
    have sameRow := Option.some.inj (insertedAt.symm.trans edit.beforeRemoval)
    subst sameRow
    have empty := edit.reopened
    rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_self headerInside] at empty
    have emptyEq := Option.some.inj empty
    refine ⟨{ edit.emptyHeader with instrs := edit.trimmed }, ?_, ?_, ?_, ?_⟩
    · rw [preparedBlocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by
        rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.length_set]; exact headerInside)]
    · rw [← emptyEq]; exact params
    · intro x member
      simp only at member
      rw [edit.removed] at member
      obtain ⟨⟨y, k⟩, kept, same⟩ := List.mem_map.mp member
      subst same
      exact instrs y (List.mem_of_mem_filter kept |> fun m => (List.mem_zipIdx m).2.2 ▸
        List.getElem_mem _)
    · rw [← emptyEq]; exact term
  · refine ⟨row, ?_, params, instrs, term⟩
    rw [preparedBlocks, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atHeader),
      edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atHeader)]
    exact insertedAt

private theorem Hoist.shape : SameShape before after := by
  obtain ⟨_, modAtom, _, _, _, _, _, _, _, length, params, _⟩ := hoist_struct edit
  refine ⟨fun id => ?_, modAtom, fun j => ?_⟩
  · rw [edit.after_val_types]
    have types {n f fx} (rows : EdgeRewrites fi edit.fail edit.position edit.marks edit.incoming
        before facts n f fx) :
        ∃ k, f.val_types.val = before.val_types.val ++ List.replicate k .Term := by
      induction rows with
      | start => exact ⟨0, by simp⟩
      | advance _ _ step ih =>
        rcases ih with ⟨k, same⟩
        cases step with
        | existing _ _ => exact ⟨k, same⟩
        | insert _ _ emitted =>
          obtain ⟨emitted⟩ := emitted
          have pushed := (emitted_struct emitted).2.2.2.2.2.2.2.1
          exact ⟨k + 1, by rw [pushed, same, List.replicate_succ', List.append_assoc]⟩
    obtain ⟨k, shape⟩ := types edit.emitted
    rw [shape, List.getElem?_append]
    split
    · exact .inl rfl
    · rename_i beyond
      rw [List.getElem?_eq_none (Nat.le_of_not_gt beyond), List.getElem?_replicate]
      split
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl rfl
  · cases found : before.blocks.val[j]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp found
      rw [← length] at outside
      rw [List.getElem?_eq_none outside]
    | some row =>
      obtain ⟨out, atOut, same⟩ := params j row found
      rw [atOut]
      simp [same]

private theorem Hoist.substitution_typed (wf : SsaFuncCoreWf before)
    (fit : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    {old new : ssa.ValId} (replaced : opt.ir.r old edit.rest = ok new) :
    after.val_types.val[old.val]? = after.val_types.val[new.val]? := by
  have ⟨resultType, parameterType⟩ :=
    wf.bsStartMatchTypes _ _ _ _ _ _ _ _ edit.atHeader edit.start edit.dst edit.arg
  have static := hoistBeforeSsaWf_of_funcWf edit wf.toStaticWf fit
  have distinct : edit.parameter ≠ edit.result := by
    obtain ⟨atSlot, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simp only [BeamcProofs.Ssa.deref_val] at atSlot
    intro same
    exact static.resNotParam (same ▸ List.mem_of_getElem? atSlot)
  have ⟨result, other⟩ := hoist_rest_alias edit distinct
    (Nat.lt_of_le_of_lt (hoist_val_types_len_le edit).2 fit)
  rw [RewriteSubst.lookup] at replaced
  cases Result.ok_injective replaced
  by_cases changed : old = edit.result
  · subst old
    rw [result]
    exact (edit.shape.value_some resultType).trans (edit.shape.value_some parameterType).symm
  · rw [other old changed]

/-- The changed function lowers at any base under a link that covers the
source link. Retained rows use the old code's support, each inserted start
uses the removed one, and the final substitution preserves read types. -/
private theorem Hoist.function_lowering (wf : SsaFuncCoreWf before)
    (fit : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    {base : Nat} {link nextLink : Link} {code : Array Block}
    (lowered : function before base (fun _ => none) link = some code)
    (cover : LinkCovers link nextLink) (base' : Nat) :
    ∃ code', function after base' (fun _ => none) nextLink = some code' := by
  obtain ⟨entry, entryAt, _⟩ := Option.bind_eq_some_iff.mp lowered
  rw [List.head?_eq_getElem?] at entryAt
  obtain ⟨_, _, _, _, _, _, _, _, _, length, rows, _⟩ := hoist_struct edit
  obtain ⟨entry', entryAt', params⟩ := rows 0 entry entryAt
  have ⟨startCode, startAt⟩ :=
    (core_block_projections lowered (List.head?_eq_getElem?.trans entryAt)
      (List.mem_of_getElem? edit.atHeader)).1 _ (List.mem_of_getElem? edit.start)
  have movedStart := edit.shape.instr_some (base' := base') startAt
  unfold function
  simp only [List.head?_eq_getElem?, entryAt', Option.bind_eq_bind, Option.bind_some, params]
  obtain ⟨blocks, loweredBlocks⟩ := mapM_some_of_forall
    (f := fun row => CoreToFullSsa.block after base' entry.params.val (fun _ => none) row nextLink)
    (xs := after.blocks.val) (by
      intro row member
      obtain ⟨j, atRow⟩ := List.getElem?_of_mem member
      have inside : j < before.blocks.val.length := by
        rw [← length]; exact (List.getElem?_eq_some_iff.mp atRow).1
      have atOld := List.getElem?_eq_getElem inside
      obtain ⟨prepared, atPrepared, _, instructions, terminator⟩ := edit.prepared_row wf atOld
      obtain ⟨out, outAt, _, _, rewritten, rewrittenTerm⟩ := edit.substituted_rows atPrepared
      cases Option.some.inj (outAt.symm.trans atRow)
      have ⟨oldInstr, oldTerm⟩ :=
        core_block_projections lowered (List.head?_eq_getElem?.trans entryAt) (List.getElem_mem inside)
      obtain ⟨body, bodyAt⟩ := mapM_some_of_forall
        (f := fun ins => instr after base' entry.params.val ins nextLink) (xs := row.instrs.val) (by
          intro ins member
          obtain ⟨k, insAt⟩ := List.getElem?_of_mem member
          have inPrepared : k < prepared.instrs.val.length := by
            rw [rewritten.1]; exact (List.getElem?_eq_some_iff.mp insAt).1
          obtain ⟨ins', insAt', rewrite⟩ := rewritten.2 k _ (List.getElem?_eq_getElem inPrepared)
          cases Option.some.inj (insAt'.symm.trans insAt)
          obtain ⟨block, loweredIns⟩ : ∃ block,
              instr after base' entry.params.val prepared.instrs.val[k] nextLink = some block := by
            rcases instructions _ (List.getElem_mem inPrepared) with old | ⟨dsts, args, fresh⟩
            · obtain ⟨_, oldCode⟩ := oldInstr _ old
              obtain ⟨_, moved⟩ := edit.shape.instr_some (base' := base') oldCode
              exact instr_covers cover moved
            · rw [fresh]
              obtain ⟨_, moved⟩ := movedStart
              exact start_lowering moved
          have final := Gvn.lower_instruction_substitution
            (f := after) (base := base') (entry := entry.params.val) (link := nextLink) rewrite
            (fun replaced => edit.substitution_typed wf fit replaced)
          rw [loweredIns, Option.map_some] at final
          exact ⟨_, final⟩)
      obtain ⟨last, lastAt⟩ : ∃ last,
          term after base' entry.params.val (fun _ => none) prepared.term nextLink = some last := by
        obtain ⟨_, oldLast⟩ := oldTerm
        obtain ⟨_, moved⟩ := edit.shape.term_some (base' := base') oldLast
        rcases terminator with same | ⟨dest, args, args', sourceJump, targetJump, len⟩
        · rw [same]; exact term_covers cover moved
        · rw [sourceJump] at moved
          rw [targetJump]
          obtain ⟨_, converted⟩ := jump_lowering moved len
          exact term_covers cover converted
      have final := Gvn.lower_terminator_substitution
        (f := after) (base := base') (entry := entry.params.val) (localEntry := fun _ => none)
        (link := nextLink) rewrittenTerm
      rw [lastAt, Option.map_some] at final
      cases translated : term after base' entry.params.val (fun _ => none) row.term nextLink with
      | none => simp [translated] at final
      | some term => exact ⟨body ++ [Block.control term], by simp [CoreToFullSsa.block, bodyAt, translated]⟩)
  exact ⟨_, by rw [loweredBlocks]; rfl⟩

/-- The result of one accepted hoist still lowers in the same program. -/
theorem Hoist.program_lowering {p : ssa.SsaProgram} {external : Exports} {source : Program}
    (selected : p.functions.val[fi.val]? = some before)
    (lowered : program (funIndex := none) p external = some source)
    (wf : SsaFuncCoreWf before)
    (fit : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32) :
    ∃ target, program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target := by
  obtain ⟨ident, modAtom, funAtom, _, conv, params, returns, _, _, _, _, _⟩ := hoist_struct edit
  have header : SameCallee (before, 0) (after, 0) :=
    ⟨modAtom, funAtom, conv, params, returns⟩
  have captures := captureCounts_set_lookup_eq (after := after) selected rfl
    (fun idx => congrArg (List.lookup idx) (hoist_makeFun_captures_eq edit))
  have signatures := replace_closure_signatures selected header ident captures
  have cover := replace_link_covers selected header ident signatures
  obtain ⟨_, _, original⟩ := program_function_some lowered (List.mem_of_getElem? selected)
  exact program_replace selected header ident signatures
    (edit.function_lowering wf fit original cover) lowered

end Hoist

end BeamcProofs.Opt.Extracted.Bsm
