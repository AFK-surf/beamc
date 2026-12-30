import BeamcProofs.Mach.SelectPostprocess
import BeamcProofs.Mach.SelectReachable

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.Sim (LabelAt)

private abbrev Ops := alloc.vec.Vec mach.MachOp
private abbrev Tables := Slice mach.JumpTable

/-- Local obligations restricted to an invariant of admissible pass inputs.
    The table and label state follow the actual successful operations. -/
structure PeepholeSound (target : Target) (ri : mach.RegInfo)
    (valid : List mach.MachOp → Tables → U32 → Prop) : Prop where
  thread : ∀ input tables labels changed output updated,
    valid input.val tables labels →
    mach.peephole.thread_jumps input tables labels = ok (changed, output, updated) →
    CfgRefines target ri.sp input.val output.val ∧ valid output.val updated labels
  simplify : ∀ input tables labels output changed,
    valid input.val tables labels →
    mach.peephole.simplify_cfg input tables labels = ok (output, changed) →
    CfgRefines target ri.sp input.val output.val ∧ valid output.val tables labels
  localPass : ∀ input tables labels output,
    valid input.val tables labels →
    mach.peephole.peephole_local input tables labels ri target = ok output →
    CfgRefines target ri.sp input.val output.val ∧ valid output.val tables labels
  merge : ∀ input tables labels output changed next,
    valid input.val tables labels →
    mach.peephole.merge_tails input tables labels target = ok ((output, changed), next) →
    (changed = true → CfgRefines target ri.sp input.val output.val) ∧
      valid (if changed then output.val else input.val) tables next

private theorem toVecRows {input : Slice mach.MachOp} {output : Ops}
    (run : alloc.slice.Slice.to_vec mach.MachOp.Insts.CoreCloneClone input = ok output) :
    input.val = output.val := by
  have spec := alloc.slice.Slice.to_vec_spec mach.MachOp.Insts.CoreCloneClone input
    (fun op _ => cloneOp op)
  rw [run] at spec
  exact congrArg Slice.val ((WP.spec_ok output).mp spec)

private def cfgStepState
    (step : ControlFlow (Ops × Tables × Usize) (Ops × Tables)) : Ops × Tables :=
  match step with
  | cont (next, tables, _) | done (next, tables) => (next, tables)

private theorem cfgRoundStep {target ri labels cur tables i step valid}
    (sound : PeepholeSound target ri valid) (okInput : valid cur.val tables labels)
    (run : mach.peephole.simplify_cfg_fixpoint_loop.body labels cur tables i = ok step) :
    CfgRefines target ri.sp cur.val (cfgStepState step).1.val ∧
      valid (cfgStepState step).1.val (cfgStepState step).2 labels := by
  unfold mach.peephole.simplify_cfg_fixpoint_loop.body at run
  split at run
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨changed, rewritten, updated⟩, thread, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨threaded, threadValid⟩ := sound.thread _ _ _ _ _ _ okInput thread
    dsimp only [] at run
    simp only [ite_self, bind_ok] at run
    obtain ⟨⟨next, cfgChanged⟩, simplify, run⟩ := (bind_eq_ok _ _ _).mp run
    have rewrittenValid : valid ({ slice := rewritten } : Ops).deref.val updated labels := by
      rw [deref_val]
      exact threadValid
    obtain ⟨one, nextValid⟩ := sound.simplify _ _ _ _ _ rewrittenValid simplify
    rw [deref_val] at one
    have rounds : CfgRefines target ri.sp cur.val next.val := threaded.trans one
    have finish {b : Bool}
        (ran : (if b then do
          let iter ← i + 1#usize
          ok (cont (next, updated, iter))
        else ok (done (next, updated))) = ok step) :
        CfgRefines target ri.sp cur.val (cfgStepState step).1.val ∧
      valid (cfgStepState step).1.val (cfgStepState step).2 labels := by
      cases b with
      | false =>
        change ok (done (next, updated)) = ok step at ran
        cases Result.ok_injective ran
        exact ⟨rounds, nextValid⟩
      | true =>
        change (do let iter ← i + 1#usize; ok (cont (next, updated, iter))) = ok step at ran
        obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
        cases Result.ok_injective ran
        exact ⟨rounds, nextValid⟩
    have finishBind (b : Bool)
        (ran : (do
          let changed ← ok b
          if changed then do
            let iter ← i + 1#usize
            ok (cont (next, updated, iter))
          else ok (done (next, updated))) = ok step) :
        CfgRefines target ri.sp cur.val (cfgStepState step).1.val ∧
      valid (cfgStepState step).1.val (cfgStepState step).2 labels := by
      rw [bind_ok] at ran
      exact finish ran
    cases cfgChanged with
    | false => exact finishBind changed run
    | true => exact finishBind true run
  · cases Result.ok_injective run
    exact ⟨CfgRefines.refl _ _ _, okInput⟩

/-- Replay each successful loop iteration of the actual three-round CFG pass,
    including threading before simplification and an early unchanged result. -/
theorem PeepholeSound.cfgFixpoint {target ri labels cur tables final updated valid}
    (sound : PeepholeSound target ri valid) (okInput : valid cur.val tables labels)
    (run : mach.peephole.simplify_cfg_fixpoint cur tables labels = ok (final, updated)) :
    CfgRefines target ri.sp cur.val final.val ∧ valid final.val updated labels := by
  let body := fun (x : Ops × Tables × Usize) =>
    mach.peephole.simplify_cfg_fixpoint_loop.body labels x.1 x.2.1 x.2.2
  apply loop_success body
    (fun x => CfgRefines target ri.sp cur.val x.1.val ∧ valid x.1.val x.2.1 labels)
    (fun x => CfgRefines target ri.sp cur.val x.1.val ∧ valid x.1.val x.2 labels) ?_ ?_
    (cur, tables, 0#usize) (final, updated) ⟨CfgRefines.refl _ _ _, okInput⟩ run
  · intro x next ⟨prior, wellFormed⟩ ran
    obtain ⟨step, wellFormed⟩ := cfgRoundStep sound wellFormed ran
    exact ⟨prior.trans step, wellFormed⟩
  · intro x output ⟨prior, wellFormed⟩ ran
    obtain ⟨step, wellFormed⟩ := cfgRoundStep sound wellFormed ran
    exact ⟨prior.trans step, wellFormed⟩

private theorem PeepholeSound.localTwice {target ri input tables labels out valid}
    (sound : PeepholeSound target ri valid) (okInput : valid input.val tables labels)
    (run : mach.peephole.peephole_local_twice input tables labels ri target = ok out) :
    CfgRefines target ri.sp input.val out.val ∧ valid out.val tables labels := by
  unfold mach.peephole.peephole_local_twice at run
  obtain ⟨first, ran, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨firstPass, wellFormed⟩ := sound.localPass _ _ _ _ okInput ran
  change (if first.len < input.len then mach.peephole.peephole_local first.deref tables labels ri target
    else ok first) = ok out at run
  split at run
  · have firstValid : valid first.deref.val tables labels := by
      rw [deref_val]
      exact wellFormed
    obtain ⟨secondPass, preserved⟩ := sound.localPass _ _ _ _ firstValid run
    rw [deref_val] at secondPass
    exact ⟨firstPass.trans secondPass, preserved⟩
  · cases Result.ok_injective run
    exact ⟨firstPass, wellFormed⟩

private theorem PeepholeSound.mergeRound {target ri ops tables labels out next changed updated valid}
    (sound : PeepholeSound target ri valid) (okInput : valid ops.val tables labels)
    (run : mach.peephole.merge_tail_round ops tables labels target =
      ok ((out, next, changed), updated)) :
    CfgRefines target ri.sp ops.val out.val ∧ valid out.val updated next := by
  unfold mach.peephole.merge_tail_round at run
  obtain ⟨⟨⟨merged, hit⟩, found⟩, ran, run⟩ := (bind_eq_ok _ _ _).mp run
  have scope : valid ops.deref.val tables labels := by rw [deref_val]; exact okInput
  obtain ⟨sim, wellFormed⟩ := sound.merge _ _ _ _ _ _ scope ran
  cases hit with
  | false =>
    change ok ((ops, found, false), tables) = ok ((out, next, changed), updated) at run
    cases Result.ok_injective run
    exact ⟨CfgRefines.refl _ _ _, by simpa only [Bool.false_eq_true, ite_false, deref_val] using wellFormed⟩
  | true =>
    change (do
      let (cleaned, revised) ← mach.peephole.simplify_cfg_fixpoint merged tables found
      ok ((cleaned, found, true), revised)) = ok ((out, next, changed), updated) at run
    obtain ⟨⟨cleaned, cleanTables⟩, clean, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    have mergedRows := sim rfl
    rw [deref_val] at mergedRows
    obtain ⟨cfgRows, cleanedValid⟩ := sound.cfgFixpoint
      (by simpa only [ite_true] using wellFormed) clean
    exact ⟨mergedRows.trans cfgRows, cleanedValid⟩

private theorem mergeRoundStep {target ri ops tables labels i step valid}
    (sound : PeepholeSound target ri valid) (okInput : valid ops.val tables labels)
    (run : mach.peephole.merge_tail_fixpoint_loop.body target ops tables labels i = ok step) :
    match step with
    | cont (next, tables, labels, _) | done (next, tables, labels) =>
      CfgRefines target ri.sp ops.val next.val ∧ valid next.val tables labels := by
  unfold mach.peephole.merge_tail_fixpoint_loop.body at run
  split at run
  · obtain ⟨⟨⟨next, labels', changed⟩, updated⟩, ran, run⟩ := (bind_eq_ok _ _ _).mp run
    have round := sound.mergeRound okInput ran
    cases changed with
    | false =>
      change ok (done (next, updated, labels')) = ok step at run
      cases Result.ok_injective run
      exact round
    | true =>
      change (do let j ← i + 1#i32; ok (cont (next, updated, labels', j))) = ok step at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact round
  · cases Result.ok_injective run
    exact ⟨CfgRefines.refl _ _ _, okInput⟩

private theorem PeepholeSound.mergeFixpoint {target ri ops tables labels final next updated valid}
    (sound : PeepholeSound target ri valid) (okInput : valid ops.val tables labels)
    (run : mach.peephole.merge_tail_fixpoint ops tables labels target =
      ok ((final, next), updated)) :
    CfgRefines target ri.sp ops.val final.val ∧ valid final.val updated next := by
  unfold mach.peephole.merge_tail_fixpoint at run
  obtain ⟨⟨last, lastTables, lastLabel⟩, ran, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  let body := fun (x : Ops × Tables × U32 × I32) =>
    mach.peephole.merge_tail_fixpoint_loop.body target x.1 x.2.1 x.2.2.1 x.2.2.2
  apply loop_success body
    (fun x => CfgRefines target ri.sp ops.val x.1.val ∧ valid x.1.val x.2.1 x.2.2.1)
    (fun x => CfgRefines target ri.sp ops.val x.1.val ∧ valid x.1.val x.2.1 x.2.2) ?_ ?_
    (ops, tables, labels, 0#i32) (final, updated, next) ⟨CfgRefines.refl _ _ _, okInput⟩ ran
  · intro x y ⟨prior, wellFormed⟩ ran
    obtain ⟨step, preserved⟩ := mergeRoundStep sound wellFormed ran
    exact ⟨prior.trans step, preserved⟩
  · intro x y ⟨prior, wellFormed⟩ ran
    obtain ⟨step, preserved⟩ := mergeRoundStep sound wellFormed ran
    exact ⟨prior.trans step, preserved⟩

/-- Compose certified local operations in the order chosen by the extracted
    production run. Both CFG fixpoints and any post-merge rounds use the
    same successful-loop argument. -/
theorem PeepholeSound.run {target ri input tables labels final updated next valid}
    (sound : PeepholeSound target ri valid) (okInput : valid input.val tables labels)
    (run : mach.peephole.run input tables labels ri target = ok (final, updated, next)) :
    CfgRefines target ri.sp input.val final.val := by
  unfold mach.peephole.run at run
  obtain ⟨copied, clone, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨cfg, cfgTables⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨loc, localRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨cfg', cfgTables'⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨⟨out, outLabels⟩, outTables⟩, merged, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  rw [toVecRows clone] at okInput ⊢
  obtain ⟨firstProof, firstValid⟩ := sound.cfgFixpoint okInput first
  obtain ⟨localProof, localValid⟩ := sound.localTwice
    (by simpa only [deref_val] using firstValid) localRun
  rw [deref_val] at localProof
  obtain ⟨secondProof, secondValid⟩ := sound.cfgFixpoint localValid second
  exact ((firstProof.trans localProof).trans secondProof).trans
    (sound.mergeFixpoint secondValid merged).1

/-- Postprocess a selected function using the reachable-edge simulation in
    the middle, with the actual elision and barrier PC maps on either side. -/
theorem FunctionPostprocess.cfg_refines
    {s selected : mach.Sel} {merged : Ops} {points : alloc.vec.Vec mach.MachSafepoint}
    {out : mach.PhysMachFunction} {framed pruned forwarded cleaned : Ops} {tables : Tables} {labels : U32}
    {valid : List mach.MachOp → Tables → U32 → Prop}
    (post : FunctionPostprocess s selected merged points out)
    (unusedPropagation : selected.propagate_used = false)
    (noSkipped : selected.skipped_safepoints.val = [])
    (frame : finishSelectedFrame s out.saved_csr_mask merged = ok (out.frame_size, framed))
    (unique : ∀ label i j, LabelAt framed.val label i → LabelAt framed.val label j → i = j)
    (elision : mach.peephole.elide_fallthrough_jmps framed.deref = ok pruned)
    (forwarding : mach.forward_spill_loads pruned.deref s.ri selected.rejoin.deref selected.next_label
      selected.jump_tables.deref = ok forwarded)
    (spill : pruned.val = forwarded.val)
    (peephole : mach.peephole.run forwarded.deref selected.jump_tables.deref_mut.1 selected.next_label
      s.ri s.target = ok (cleaned, tables, labels))
    (sound : PeepholeSound s.target s.ri valid)
    (scope : valid forwarded.val selected.jump_tables.deref_mut.1 selected.next_label) :
    CfgRefines s.target s.ri.sp framed.val out.ops.val := by
  obtain ⟨⟨_, before⟩, ⟨_, after⟩⟩ :=
    post.peephole_layouts unusedPropagation noSkipped frame unique elision forwarding spill peephole
  have refines := sound.run (by simpa only [deref_val] using scope) peephole
  rw [deref_val] at refines
  exact (before.toCfgRefines.trans refines).trans after.toCfgRefines

end BeamcProofs.Mach.SelectRefinement
