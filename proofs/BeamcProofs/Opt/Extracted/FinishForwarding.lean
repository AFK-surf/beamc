import BeamcProofs.Opt.Extracted.ForwardRewrite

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
    (run : opt.rewrite.forward_single_pred_params f = ok (0#u32, g)) (checked : NoCountedLoops f) :
    opt.rewrite.remat_consts f = ok (0#u32, g) := by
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
  have rematZero : r = 0#u32 := UScalar.eq_of_val_eq (by change _ = 0; omega)
  exact rematZero ▸ rematRun

theorem unchanged {f g : ssa.SsaFunction}
    (run : opt.rewrite.forward_single_pred_params f = ok (0#u32, g)) (checked : StaticInput f) :
    g = f :=
  congrArg Prod.snd (ok_injective ((remat_of_run run checked.unroll).symm.trans checked.remat))

end BeamcProofs.Opt.Extracted.FinishForwarding
