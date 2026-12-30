import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.Extracted.ValidatedSteps
import BeamcCore.Opt.Stages

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.FinishForwarding

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem add_count {a b c : U32} (run : a + b = ok c) : c.val = a.val + b.val := by
  have result := UScalar.add_equiv a b
  rw [run] at result
  simp at result
  exact result.2.1

private abbrev Advanced := alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32 × Usize
private abbrev Stopped := alloc.vec.Vec ssa.SsaBlock × alloc.vec.Vec ssa.ValId × U32

private def PreservesZero (blocks : alloc.vec.Vec ssa.SsaBlock) (table : alloc.vec.Vec ssa.ValId)
    (count : U32) : ControlFlow Advanced Stopped → Prop
  | .cont (after, final, nextCount, _) =>
    (after = blocks ∧ final = table ∧ nextCount = count) ∨ count.val < nextCount.val
  | .done stopped => stopped = (blocks, table, count)

private theorem checked_forward_step
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {preds : alloc.vec.Vec U32}
    {blocks : alloc.vec.Vec ssa.SsaBlock} {table : alloc.vec.Vec ssa.ValId}
    {count : U32} {b : Usize} {outcome : ControlFlow Advanced Stopped}
    (run : opt.rewrite.forward_single_pred_params_loop0.body edges preds blocks table count b =
      ok outcome) : PreservesZero blocks table count outcome := by
  have skip (ran : Std.bind (b + 1#usize) (fun j => ok (.cont (blocks, table, count, j))) =
      ok outcome) : PreservesZero blocks table count outcome := by
    obtain ⟨_, _, saved⟩ := (bind_eq_ok _ _ _).mp ran
    rw [← ok_injective saved]
    exact .inl ⟨rfl, rfl, rfl⟩
  simp only [opt.rewrite.forward_single_pred_params_loop0.body] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    split at run
    · exact skip run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨⟨pred, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
          simp only [lift, bind_ok] at run
          change (if (UScalar.cast .Usize pred != b) = true then _ else _) = _ at run
          split at run
          · obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
            simp only [core.mem.replace] at run
            change Std.bind _ _ = _ at run
            obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
            change Std.bind _ _ = _ at run
            obtain ⟨⟨args, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
            have increase {n : U32} (added : count + 1#u32 = ok n) : count.val < n.val := by
              have value := add_count added
              change n.val = count.val + 1 at value
              omega
            cases args <;> change Std.bind _ _ = _ at run <;> simp only [bind_eq_ok] at run
            · obtain ⟨_, added, _, _, saved⟩ := run
              rw [← ok_injective saved]
              exact .inr (increase added)
            · obtain ⟨_, _, _, added, _, _, saved⟩ := run
              rw [← ok_injective saved]
              exact .inr (increase added)
          · exact skip run
        · exact skip run
      · exact skip run
  · rw [← ok_injective run]
    rfl

/-- No parameter row or operand table changes without increasing the
successful forwarding counter. -/
theorem forwarding_zero {f g : ssa.SsaFunction} (scan : ForwardRewrite.Forwarding f g 0#u32) :
    g = f := by
  have actual := scan.scan
  unfold opt.rewrite.forward_single_pred_params_loop0 at actual
  have same := loop_partial _
    (fun (state : Advanced) => state.2.2.1 = 0#u32 → state.1 = f.blocks ∧ state.2.1 = scan.initial)
    (fun (state : Stopped) => state.2.2 = 0#u32 → state.1 = f.blocks ∧ state.2.1 = scan.initial)
    ?_ _ (fun _ => ⟨rfl, rfl⟩) _ actual
  · rcases scan.finished with positive | unchanged
    · exact (lt_irrefl _ positive.1).elim
    · have rowsSame : scan.rows = f.blocks := (same rfl).1
      rw [unchanged.2, rowsSame]
  · rintro ⟨rows, table, n, b⟩ prior
    constructor
    · intro result stopped
      have sameResult : result = (rows, table, n) := checked_forward_step stopped
      rw [sameResult]
      exact prior
    · rintro ⟨after, final, nextCount, next⟩ advanced zero
      have progress : (after = rows ∧ final = table ∧ nextCount = n) ∨ n.val < nextCount.val :=
        checked_forward_step advanced
      rcases progress with ⟨rfl, rfl, rfl⟩ | increased
      · exact prior zero
      · change nextCount = 0#u32 at zero
        rw [zero] at increased
        change _ < 0 at increased
        omega

def NoCountedLoops (f : ssa.SsaFunction) : Prop :=
  ∃ graph loops defs,
    opt.cfg.build f = ok graph ∧ opt.cfg.natural_loops f graph = ok loops ∧
    opt.cfg.def_sites f = ok defs ∧
    opt.spec.unroll_counted_loop0 f loops defs (alloc.vec.Vec.new _) 0#usize =
      ok (alloc.vec.Vec.new _)

private theorem unroll_empty {f g : ssa.SsaFunction} {u : U32}
    (checked : NoCountedLoops f) (ran : opt.spec.unroll_counted f = ok (u, g)) :
    g = f := by
  obtain ⟨graph, loops, defs, built, natural, sites, scanned⟩ := checked
  have empty : opt.spec.unroll_counted_loop1 f (alloc.vec.Vec.new _) 0#usize = ok f := by
    unfold opt.spec.unroll_counted_loop1
    rw [loop.eq_1]
    have stop : ¬(0#usize : Usize) < (alloc.vec.Vec.new opt.spec.Counted).len := by
      change ¬(0#usize : Usize) < 0#usize
      exact lt_irrefl _
    simp only [opt.spec.unroll_counted_loop1.body, ite_eq_right stop, bind_ok]
  unfold opt.spec.unroll_counted at ran
  simp only [built, natural, sites, scanned, empty, lift, bind_ok] at ran
  exact (congrArg Prod.snd (ok_injective ran)).symm

/-- Check only the inputs to the two auxiliary scans. A no-copy result is
checked by exact equality of the production rematerializer's output. -/
structure StaticInput (f : ssa.SsaFunction) : Prop where
  unroll : NoCountedLoops f
  remat : opt.rewrite.remat_consts f = ok (0#u32, f)

theorem remat_of_run {f g : ssa.SsaFunction}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f 0#u32 g) (checked : NoCountedLoops f) :
    BeamcProofs.Opt.Extracted.ValidatedSteps.StepOutcome opt.rewrite.remat_consts f g := by
  obtain ⟨forwarded, unrolled, n, u, r, intermediate, ⟨edited⟩, unrollRun, rematRun, added, total⟩ :=
    ForwardRewrite.production_stages run
  have stepSum := add_count added
  have finalSum := add_count total
  change 0 = _ at finalSum
  have forwardZero : n = 0#u32 := UScalar.eq_of_val_eq (by change _ = 0; omega)
  subst n
  have forwardSame := forwarding_zero edited
  subst forwarded
  have unrollSame := unroll_empty checked unrollRun
  subst unrolled
  exact rematRun

theorem unchanged {f g : ssa.SsaFunction}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f 0#u32 g) (checked : StaticInput f) :
    g = f := by
  rcases remat_of_run run checked.unroll with ⟨_, raw⟩ | same | ⟨_, raw, _⟩
  · exact congrArg Prod.snd (ok_injective (raw.symm.trans checked.remat))
  · exact same
  · exact congrArg Prod.snd (ok_injective (raw.symm.trans checked.remat))

/-- The forwarding scan is a function of its input. -/
theorem forwarding_deterministic {f a b : ssa.SsaFunction} {n m : U32}
    (x : ForwardRewrite.Forwarding f a n) (y : ForwardRewrite.Forwarding f b m) : n = m ∧ a = b := by
  obtain ⟨edges, preds, initial, rows, table, incoming, counts, identity, scan, finished⟩ := x
  obtain ⟨edges', preds', initial', rows', table', incoming', counts', identity', scan', finished'⟩ := y
  cases ok_injective (incoming.symm.trans incoming')
  cases ok_injective (counts.symm.trans counts')
  cases ok_injective (identity.symm.trans identity')
  have same := ok_injective (scan.symm.trans scan')
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  refine ⟨rfl, ?_⟩
  rcases finished with ⟨positive, _, applied⟩ | ⟨negative, rfl⟩ <;>
    rcases finished' with ⟨positive', _, applied'⟩ | ⟨negative', rfl⟩
  · exact congrArg Prod.fst (ok_injective (applied.symm.trans applied'))
  · exact (negative' positive).elim
  · exact (negative positive').elim
  · rfl

/-- A forwarding run that returned its input with count 0 (the concrete fixtures run one with
validation off) certifies that the scan forwards nothing. -/
theorem reference_of_run {f : ssa.SsaFunction}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f 0#u32 f) :
    Nonempty (ForwardRewrite.Forwarding f f 0#u32) := by
  obtain ⟨forwarded, unrolled, n, u, r, intermediate, ⟨edited⟩, _, _, added, total⟩ :=
    ForwardRewrite.production_stages run
  have stepSum := add_count added
  have finalSum := add_count total
  change 0 = _ at finalSum
  have forwardZero : n = 0#u32 := UScalar.eq_of_val_eq (by change _ = 0; omega)
  subst n
  have forwardSame := forwarding_zero edited
  subst forwarded
  exact ⟨edited⟩

/-- On an input whose scans find nothing and whose rematerialization is a no-op, every
production run (either validation mode) returns the input with count 0. The reference is a run
that did so (the concrete fixtures evaluate one with validation off). -/
theorem fixed {f g : ssa.SsaFunction} {n : U32}
    (reference : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f 0#u32 f) (checked : StaticInput f)
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f n g) : n = 0#u32 ∧ g = f := by
  obtain ⟨forwarded', unrolled', k', u', r', intermediate', ⟨edited'⟩, unroll', _, added', total'⟩ :=
    ForwardRewrite.production_stages reference
  have stepSum' := add_count added'
  have finalSum' := add_count total'
  change 0 = _ at finalSum'
  have forwardZero : k' = 0#u32 := UScalar.eq_of_val_eq (by change _ = 0; omega)
  have unrollZero : u'.val = 0 := by omega
  subst k'
  have forwardSame := forwarding_zero edited'
  subst forwarded'
  obtain ⟨forwarded, unrolled, k, u, r, intermediate, _, _, ⟨edited⟩, unrollRun, remat, added, total⟩ :=
    ForwardRewrite.production_runs run
  obtain ⟨rfl, rfl⟩ := forwarding_deterministic edited' edited
  have unrollSame := ok_injective (unroll'.symm.trans unrollRun)
  simp only [Prod.mk.injEq] at unrollSame
  obtain ⟨rfl, rfl⟩ := unrollSame
  have unrolledSame := unroll_empty checked.unroll unroll'
  subst unrolled'
  obtain ⟨rfl, rfl⟩ := BeamcProofs.Opt.Extracted.ValidatedSteps.remat_validated_fixed checked.remat remat
  have stepSum := add_count added
  have finalSum := add_count total
  refine ⟨UScalar.eq_of_val_eq ?_, rfl⟩
  change _ = 0
  change intermediate.val = 0 + u'.val at stepSum
  change n.val = intermediate.val + 0 at finalSum
  omega

/-- A function every finish phase leaves unchanged (concrete fixtures): the raw cleanup and
scheduler are no-ops, a forwarding run with validation off returned it, and its scans are empty. -/
structure Stable (f : ssa.SsaFunction) : Prop where
  cleaned : opt.rewrite.cleanup f = ok f
  scheduled : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (0#u32, f)
  forwardOff : opt.rewrite.forward_single_pred_params f
    BeamcProofs.Opt.Extracted.ValidatedSteps.offStats =
      ok (0#u32, f, BeamcProofs.Opt.Extracted.ValidatedSteps.offStats)
  checked : StaticInput f

namespace Stable

variable {f : ssa.SsaFunction}

theorem cleans (stable : Stable f) {g : ssa.SsaFunction}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo f g) : g = f :=
  BeamcProofs.Opt.Extracted.ValidatedSteps.CleansTo.fixed stable.cleaned stable.scheduled run

theorem forwards (stable : Stable f) {g : ssa.SsaFunction} {n : U32}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo f n g) : n = 0#u32 ∧ g = f :=
  FinishForwarding.fixed ⟨_, _, stable.forwardOff⟩ stable.checked run

theorem finishes (stable : Stable f) {g : ssa.SsaFunction}
    (run : ∃ st st', opt.finish_one f st = ok (g, st')) : g = f := by
  obtain ⟨_, _, run⟩ := run
  unfold opt.finish_one at run
  obtain ⟨⟨cleaned, _⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, forwarded, _⟩, forward, last⟩ := (bind_eq_ok _ _ _).mp run
  cases stable.cleans ⟨_, _, first⟩
  cases (stable.forwards ⟨_, _, forward⟩).2
  exact stable.cleans ⟨_, _, last⟩

theorem cleanupAt (stable : Stable f) {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.cleanup_then_schedule f st = ok (f, st) :=
  BeamcProofs.Opt.Extracted.ValidatedSteps.cleanup_then_schedule_off off stable.cleaned stable.scheduled

theorem forwardAt (stable : Stable f) {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.rewrite.forward_single_pred_params f st = ok (0#u32, f, st) :=
  BeamcProofs.Opt.Extracted.ValidatedSteps.forward_transfer rfl off stable.forwardOff

theorem finishAt (stable : Stable f) {st : opt.OptStats} (off : st.opt_verify_on = false) :
    opt.finish_one f st = ok (f, st) := by
  unfold opt.finish_one
  refine (bind_eq_ok _ _ _).mpr ⟨_, stable.cleanupAt off, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, stable.forwardAt off, ?_⟩
  exact stable.cleanupAt off

end Stable

end BeamcProofs.Opt.Extracted.FinishForwarding
