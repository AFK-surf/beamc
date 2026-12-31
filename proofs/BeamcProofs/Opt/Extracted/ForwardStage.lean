import BeamcProofs.Opt.Extracted.ForwardReplay
import BeamcProofs.Opt.Extracted.ForwardShape
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering
import BeamcProofs.Opt.FullPassSound.Gvn.ReplayHop
/-
  The verified production stage of parameter forwarding.

  A forwarding run that forwards at least one block substitutes the recorded
  arm arguments for the dropped parameters. Its output is `f_F`, the in-place
  function over the substituted source, so the stage is the in-place pass.
-/

namespace BeamcProofs.Opt.Extracted.ForwardAlias

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Ssa (bind_eq_ok)
open MergeBlocksEntry

private theorem r_all_empty (table : Slice ssa.ValId) :
    opt.ir.r_all (alloc.vec.Vec.new ssa.ValId).slice table = ok (alloc.vec.Vec.new ssa.ValId).slice := by
  unfold opt.ir.r_all opt.ir.r_all_loop
  rw [loop.eq_1]
  have stop : ¬(0#usize : Usize) < Slice.len (alloc.vec.Vec.new ssa.ValId).slice := by
    change ¬(0#usize : Usize) < 0#usize
    exact lt_irrefl _
  simp only [opt.ir.r_all_loop.body, stop, ite_false, bind_ok]

/-- Substitution commutes with dropping the arm arguments. -/
theorem dropArms_subst (drop : Nat → Bool) {table : Slice ssa.ValId} {t u : ssa.SsaTerm}
    (run : opt.ir.term_subst_uses t table = ok u) :
    opt.ir.term_subst_uses (dropArms drop t) table = ok (dropArms drop u) := by
  cases t with
  | Jump d args =>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨s, rs, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    by_cases gone : drop d.val = true
    · simp [dropArms, gone, opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, r_all_empty]
    · simp [dropArms, gone, opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, rs]
  | Branch cond yes ys no ns =>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨c, rc, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, r1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s2, r2, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    by_cases goneY : drop yes.val = true <;> by_cases goneN : drop no.val = true <;>
      simp [dropArms, goneY, goneN, opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, rc, r1, r2,
        r_all_empty] <;> rfl
  | _ =>
    cases u <;> (try exact run) <;>
      (exfalso; revert run; simp [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_eq_ok])

/-- The forwarding output is `f_F` over the substituted source. -/
theorem forward_output_eq {f out fs : ssa.SsaFunction} {drop : Nat → Bool} {table resolved resolved' : Slice ssa.ValId}
    (applied : opt.rewrite.apply_subst { f with blocks := dropRows drop f.blocks } table = ok (out, resolved))
    (own : opt.rewrite.apply_subst f table = ok (fs, resolved')) :
    out = forwardFunction drop fs := by
  obtain ⟨resolvingA, headerA, lengthA, rowsA⟩ := RewriteSubst.apply_subst_rows applied
  obtain ⟨resolvingO, headerO, lengthO, rowsO⟩ := RewriteSubst.apply_subst_rows own
  cases Result.ok_injective (resolvingA.symm.trans resolvingO)
  obtain ⟨_, rewrittenA⟩ := production_apply_substitution applied
  obtain ⟨_, rewrittenO⟩ := production_apply_substitution own
  rw [headerA]
  unfold forwardFunction
  rw [headerO]
  congr 1
  apply alloc.vec.Vec.ext
  apply List.ext_getElem?
  intro c
  rw [dropRows_at]
  cases atC : f.blocks.val[c]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp atC
    rw [List.getElem?_eq_none_iff.mpr (by rw [rewrittenA.1, dropRows_length]; exact outside),
      List.getElem?_eq_none_iff.mpr (by rw [rewrittenO.1]; exact outside)]
    rfl
  | some blk =>
    have atD : (dropRows drop f.blocks).val[c]? = some (dropRow drop c blk) := by
      rw [dropRows_at, atC]; rfl
    obtain ⟨o1, at1, same1⟩ := rewrittenA.2 c _ atD
    obtain ⟨o2, at2, same2⟩ := rewrittenO.2 c _ atC
    rw [at1, at2, Option.map_some]
    congr 1
    have instrs : o1.instrs = o2.instrs := by
      apply alloc.vec.Vec.ext
      apply List.ext_getElem?
      intro k
      cases atK : blk.instrs.val[k]? with
      | none =>
        have outside := List.getElem?_eq_none_iff.mp atK
        rw [List.getElem?_eq_none_iff.mpr (by rw [same1.code.1]; exact outside),
          List.getElem?_eq_none_iff.mpr (by rw [same2.code.1]; exact outside)]
      | some i =>
        obtain ⟨x1, atX1, run1⟩ := same1.code.2 k i atK
        obtain ⟨x2, atX2, run2⟩ := same2.code.2 k i atK
        rw [atX1, atX2, Result.ok_injective (run1.symm.trans run2)]
    have term : o1.term = dropArms drop o2.term :=
      Result.ok_injective (same1.term.symm.trans (dropArms_subst drop same2.term))
    have id1 := same1.id
    have id2 := same2.id
    have params1 := same1.params
    have params2 := same2.params
    cases o1
    cases o2
    simp only [dropRow] at id1 id2 params1 params2 instrs term ⊢
    rw [id1, id2, params1, params2, instrs, term]

/-- A lowered function has no `Switch`. -/
theorem lowered_no_switch {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : NoSwitch f := by
  intro blk member v kind cases dflt args isSwitch
  obtain ⟨row, atRow⟩ := List.getElem?_of_mem member
  obtain ⟨_, _, lowered⟩ := code.terminator_at atRow
  rw [isSwitch] at lowered
  simp [CoreToFullSsa.term] at lowered

/-- **Parameter forwarding refines its source**, keeping the linked edit's replay (its state
relation) for the resumable stage. A production forwarding run
that forwards at least one block of a verified function of a lowered program
gives a whole-program pass. -/
theorem forward_certified {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram} {fi : Usize}
    {f out : ssa.SsaFunction} {n : U32} {external : Exports} {source target : Program}
    (forwarding : ForwardRewrite.Forwarding f out n) (moved : 0#u32 < n)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) { input with functions := input.functions.set fi out } external = some target)
    (entries : ReferenceExternalEntries input external)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (blocksFit : f.blocks.val.length < 2 ^ 32)
    (ids : FunctionIds input) (exported : ExportArity input source f) :
    ReplayCertified runtime source target := by
  have entered : EntryReadable input source f := lowered_entry_readable before (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits ids exported
  rcases forwarding.finished with ⟨_, resolvedA, applied⟩ | ⟨notMoved, _⟩
  swap
  · exact (notMoved moved).elim
  obtain ⟨⟨fs, resolved⟩, own⟩ := RewriteSubst.apply_subst_total f forwarding.table.slice
  have sameHeader := (RewriteSubst.apply_subst_rows own).2.1
  obtain ⟨resolving, rewritten⟩ := production_apply_substitution own
  let edit0 := forwardEdit (drop := fun _ => false) sourceAt sameHeader rewritten
  obtain ⟨probe, _, _⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit0.selected_locations.1
  obtain ⟨drop, rows, single, bindings, armIn⟩ :=
    forwarding_shape forwarding (lowered_no_switch probe) (arm_arity accepted) blocksFit
  have shape : DropShape f forwarding.preds drop := ⟨forwarding.counts, single, armIn⟩
  rw [rows] at applied
  have outEq := forward_output_eq applied own
  subst outEq
  let edit' := forwardEdit (drop := drop) sourceAt sameHeader rewritten
  have same : forwarding.table.deref = forwarding.table.slice := by
    rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val]; rfl
  obtain ⟨code0, resolve0, link0⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit'.selected_locations.1
  have aliases0 : ScopedAliases code0 runtime resolved :=
    ScopedAliases.resolve (same ▸ forward_scoped_aliases code0 accepted fits edgesFit shape bindings runtime)
      resolving
  obtain ⟨body, lowered⟩ := forward_function_lowering shape sourceAt sameHeader rewritten
    code0 resolve0 link0 (fun change => (aliases0.rewrite_operand change).1)
  obtain ⟨target', after'⟩ := reference_program_after_edit edit' before
    (forward_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  have still (m pc : Nat) : edit'.pcLayout m pc = pc := FunctionEdit.pcLayout_all edit' rfl m pc
  have sameExternal : edit'.pcLayout.exports external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> simp [still]
  have targetSame : target' = target := by
    rw [sameExternal] at after'
    exact Option.some.inj (after'.symm.trans after)
  subst targetSame
  obtain ⟨code⟩ := reference_edit_code edit' before after' (by
    intro first second firstAt secondAt
    rw [List.head?_eq_getElem?] at firstAt secondAt
    obtain ⟨o, _, sameRow, atF⟩ := forward_row (drop := drop) rewritten firstAt
    have inside : 0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp firstAt).1
    change (forwardFunction drop fs).blocks.val[0]? = some second at secondAt
    rw [atF] at secondAt
    cases Option.some.inj secondAt
    simp only [dropRow, shape.entry_kept inside, Bool.false_eq_true, ite_false]
    exact sameRow.params)
  have aliases : ScopedAliases code.original runtime resolved :=
    ScopedAliases.resolve (same ▸ forward_scoped_aliases code.original accepted fits edgesFit shape bindings runtime)
      resolving
  have live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w →
      ¬ AbsorbedParam f (dropChains drop) w := fun v good w rewrite moved' =>
    forward_resolved_kept code.original accepted fits edgesFit forwarding.counts single bindings runtime
      (same ▸ resolving) good rewrite (absorbed_param_iff.mp moved')
  exact .of (forwardLinked (drop := drop) sourceAt sameHeader rewritten external before after' entries)
    (forward_replay before after' entries shape accepted fits edgesFit
      (fun change => (aliases.rewrite_operand change).1) code aliases live entered)

/-- **Parameter forwarding refines its source** from the entry states. -/
theorem forward_sound {World : Type} (runtime : Runtime World) {input : ssa.SsaProgram} {fi : Usize}
    {f out : ssa.SsaFunction} {n : U32} {external : Exports} {source target : Program}
    (forwarding : ForwardRewrite.Forwarding f out n) (moved : 0#u32 < n)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) { input with functions := input.functions.set fi out } external = some target)
    (entries : ReferenceExternalEntries input external)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (blocksFit : f.blocks.val.length < 2 ^ 32)
    (ids : FunctionIds input) (exported : ExportArity input source f) :
    ProgramPipelineSound runtime source target :=
  (forward_certified runtime forwarding moved sourceAt before after entries accepted fits edgesFit blocksFit ids exported).sound

end BeamcProofs.Opt.Extracted.ForwardAlias
