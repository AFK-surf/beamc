import BeamcProofs.Opt.Extracted.EscapeTreeChildren
import BeamcProofs.Opt.Extracted.EscapeUniqueScan
import BeamcProofs.Opt.Extracted.EscapeSanitizeRows

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Values)

private theorem unique_done {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {fx : opt.facts.Facts} {fi : Usize} {work : Values} {pos : Usize} {good : Bool}
    {out : ssa.SsaFunction × Values × Usize × Bool}
    (stop : opt.escape.unique_tree_loop.body f defs fx fi work pos good = ok (.done out)) :
    out = (f, work, pos, good) := by
  simp only [opt.escape.unique_tree_loop.body] at stop
  split at stop
  · split at stop
    · split at stop
      · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        split at stop
        · cases Result.ok_injective stop
        · obtain ⟨⟨_, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          cases Result.ok_injective stop
      · exact ControlFlow.done.inj (Result.ok_injective stop) |>.symm
    · exact ControlFlow.done.inj (Result.ok_injective stop) |>.symm
  · exact ControlFlow.done.inj (Result.ok_injective stop) |>.symm

private theorem unique_done_same {f g : ssa.SsaFunction} (same : FunctionRows SameOperands f g)
    {defs : Slice opt.cfg.DefSite} {fx : opt.facts.Facts} {fi : Usize} {work : Values} {pos : Usize}
    (stop : opt.escape.unique_tree_loop.body f defs fx fi work pos true = ok (.done (f, work, pos, true))) :
    opt.escape.unique_tree_loop.body g defs fx fi work pos true = ok (.done (g, work, pos, true)) := by
  have metadata := congrArg ssa.SsaFunction.val_types same.1
  change g.val_types = f.val_types at metadata
  simp only [opt.escape.unique_tree_loop.body, ↓reduceIte] at stop ⊢
  rw [metadata]
  split at stop
  · rename_i inside
    rw [ite_eq_left inside]
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · cases Result.ok_injective stop
      · obtain ⟨⟨_, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases Result.ok_injective stop
    · rename_i bound
      rw [ite_eq_right bound]
  · rename_i outside
    rw [ite_eq_right outside]

private theorem unique_cont_same {f g : ssa.SsaFunction} (rows : FunctionRows Clears f g)
    {defs : Slice opt.cfg.DefSite} {fx : opt.facts.Facts} {fi : Usize}
    {work next : Values} {pos j : Usize} {flag : Bool}
    (step : opt.escape.unique_tree_loop.body f defs fx fi work pos flag = ok (.cont (next, j, true))) :
    opt.escape.unique_tree_loop.body g defs fx fi work pos true = ok (.cont (next, j, true)) ∧ flag = true := by
  have same := rows.weaken (s := SameOperands) (fun _ _ pair => pair.1)
  have metadata := congrArg ssa.SsaFunction.val_types rows.1
  change g.val_types = f.val_types at metadata
  simp only [opt.escape.unique_tree_loop.body] at step ⊢
  cases flag
  · cases Result.ok_injective step
  · simp only [↓reduceIte] at step ⊢
    rw [metadata]
    split at step
    · rename_i inside
      rw [ite_eq_left inside]
      split at step
      · rename_i bound
        rw [ite_eq_left bound]
        obtain ⟨v, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨pos', inc, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨count, used, step⟩ := (bind_eq_ok _ _ _).mp step
        rw [read, bind_ok, inc, bind_ok, ← use_count_same same, used, bind_ok]
        split at step
        · cases Result.ok_injective step
        · rename_i accepted
          rw [ite_eq_right accepted]
          obtain ⟨⟨good, todo⟩, expansion, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          rw [add_children_preserved rows expansion, bind_ok]
          exact ⟨rfl, trivial⟩
      · cases Result.ok_injective step
    · cases Result.ok_injective step

unseal Result in
private theorem accepted_tree_loop {f g : ssa.SsaFunction} (rows : FunctionRows Clears f g)
    (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts) (fi : Usize) :
    ∀ state out work pos,
      loop (fun (w, i, good) => opt.escape.unique_tree_loop.body f defs fx fi w i good) state =
        ok (out, work, pos, true) →
      out = f ∧ state.2.2 = true ∧
        loop (fun (w, i, good) => opt.escape.unique_tree_loop.body g defs fx fi w i good) state =
          ok (g, work, pos, true) := by
  open Lean.Order in
  refine loop.fixpoint_induct _ (fun go => ∀ state out work pos,
    go state = ok (out, work, pos, true) →
    out = f ∧ state.2.2 = true ∧
      loop (fun (w, i, good) => opt.escape.unique_tree_loop.body g defs fx fi w i good) state =
        ok (g, work, pos, true)) ?_ ?_
  · apply Lean.Order.admissible_pi
    intro state
    apply Lean.Order.admissible_pi
    intro out
    apply Lean.Order.admissible_pi
    intro work
    apply Lean.Order.admissible_pi
    intro pos
    apply Lean.Order.admissible_apply (fun _ (r : Result (ssa.SsaFunction × Values × Usize × Bool)) =>
      r = ok (out, work, pos, true) → out = f ∧ state.2.2 = true ∧
        loop (fun (w, i, good) => opt.escape.unique_tree_loop.body g defs fx fi w i good) state =
          ok (g, work, pos, true)) state
    intro chain hchain hyp run
    exact hyp _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hchain run) rfl
  · intro go ih state out work pos run
    rcases state with ⟨old, k, flag⟩
    obtain ⟨step, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
    cases step with
    | done result =>
      have eq := unique_done advanced
      have returned : result = (out, work, pos, true) := Result.ok_injective run
      rw [returned] at eq advanced
      obtain ⟨sameFn, rest⟩ := Prod.mk.inj eq
      obtain ⟨sameWork, rest⟩ := Prod.mk.inj rest
      obtain ⟨samePos, sameFlag⟩ := Prod.mk.inj rest
      subst out
      subst old
      subst k
      subst flag
      refine ⟨rfl, rfl, ?_⟩
      rw [loop.eq_1]
      change Std.bind (opt.escape.unique_tree_loop.body g defs fx fi work pos true) _ = _
      rw [unique_done_same (rows.weaken (fun _ _ h => h.1)) advanced, bind_ok]
    | cont next =>
      obtain ⟨rfl, valid, remaining⟩ := ih next out work pos run
      rcases next with ⟨new, j, accepted⟩
      change accepted = true at valid
      subst accepted
      obtain ⟨translated, rfl⟩ := unique_cont_same rows advanced
      refine ⟨rfl, rfl, ?_⟩
      rw [loop.eq_1]
      change Std.bind (opt.escape.unique_tree_loop.body g defs fx fi old k true) _ = _
      rw [translated, bind_ok]
      exact remaining

theorem unique_tree_preserved {f g : ssa.SsaFunction} (rows : FunctionRows Clears f g)
    {defs : Slice opt.cfg.DefSite} {fx : opt.facts.Facts} {fi : Usize} {msg : ssa.ValId}
    (run : opt.escape.unique_tree f defs fx fi msg = ok true) :
    opt.escape.unique_tree g defs fx fi msg = ok true := by
  unfold opt.escape.unique_tree at run ⊢
  obtain ⟨work, entered, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [entered, bind_ok]
  obtain ⟨⟨out, result, pos, flag⟩, scanned, afterScan⟩ := (bind_eq_ok _ _ _).mp run
  cases flag
  · cases Result.ok_injective afterScan
  · change (if pos = result.len then opt.escape.unused_send_result out msg else ok false) = ok true at afterScan
    by_cases inside : pos = result.len
    · obtain ⟨original, _, same⟩ := accepted_tree_loop rows defs fx fi _ _ _ _ scanned
      rw [ite_eq_left inside, original] at afterScan
      change opt.escape.unique_tree_loop g defs fx fi work 0#usize true = ok (g, result, pos, true) at same
      rw [same, bind_ok]
      change (if pos = result.len then _ else ok false) = ok true
      rw [ite_eq_left inside]
      exact unused_send_result_preserved (rows.weaken (fun _ _ h => h.1)) afterScan
    · rw [ite_eq_right inside] at afterScan
      cases Result.ok_injective afterScan

end BeamcProofs.Opt.Extracted.EscapeFlags
