import BeamcProofs.Mach.SelectRefinement

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim.SsaToMach.PhysMachRegCheckBridge
  (validate_regalloc_w_implies_check_assignments_mach)
open BeamcProofs.Sim.SsaToMach.RegAllocSound (witnessLoc)

/-- Function selection reaches code emission only after computing liveness and
    bitstring webs and obtaining a successful production allocation. -/
theorem select_function_allocation {p : lower_rt.LowProgram} {i : Usize} {t : Target}
    {ws : Slice witness.FuncRegAllocWitness} {nt : Slice Bool} {compact : Bool}
    {f : mach.PhysMachFunction}
    (run : mach.select_function p i t ws nt compact = ok (.Ok f)) :
    ∃ (low : lower_rt.LowFunction) (live : lower_rt.Liveness) (webs : lower_rt.BsWebs)
      (w : witness.FuncRegAllocWitness) (locs : alloc.vec.Vec (Option witness.PhysLoc))
      (source : mach.RegAllocSource),
      p.functions.val[i.val]? = some low ∧
      lower_rt.compute_liveness low.ssa = ok live ∧
      lower_rt.bs_webs_lv low.ssa live = ok webs ∧
      mach.select_regalloc low.ssa live webs t ws = ok (.Ok (w, locs, source)) := by
  unfold mach.select_function mach.select_function_with_match_ctx mach.select_function_mode at run
  obtain ⟨low, hlow, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨live, hlive, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨webs, hwebs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, halloc, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    change ok (core.result.Result.Err err) = ok (.Ok f) at run
    cases Result.ok_injective run
  | Ok alloc =>
    obtain ⟨w, locs, source⟩ := alloc
    obtain ⟨inBounds, atIndex⟩ := vidx_ok _ _ _ hlow
    refine ⟨low, live, webs, w, locs, source, ?_, hlive, hwebs, halloc⟩
    rw [List.getElem?_eq_getElem inBounds, ← atIndex]

/-- Successful program selection (in either selection mode `flag`: `true`, the certified build,
    selects no jump tables) carries a per-function property through the loop with the nothrow
    flags, cold plan and entry match-context masks. -/
theorem select_and_validate_mode_preserves {p : lower_rt.LowProgram} {t : Target}
    {ws : Slice witness.FuncRegAllocWitness} {extra : Slice ssa.FuncId} {flag : Bool}
    {output : mach.PhysMachProgram}
    (P : mach.PhysMachFunction → Prop)
    (each : ∀ i nt compact mask f,
      mach.select_function_mode p i t ws nt compact mask flag = ok (.Ok f) → P f)
    (run : mach.select_and_validate_mode p t ws extra flag = ok (.Ok output)) :
    ∀ f ∈ output.functions.val, P f := by
  unfold mach.select_and_validate_mode at run
  obtain ⟨nt, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨compact, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨masks, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨functions, failure⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases failure with
  | some err => cases Result.ok_injective run
  | none =>
    have sameFns : output.functions = functions := by
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      rfl
    rw [sameFns]
    unfold mach.select_and_validate_mode_loop at loopRun
    let body := fun (s : alloc.vec.Vec mach.PhysMachFunction × Usize) =>
      mach.select_and_validate_mode_loop.body p.atom_table p.functions p.exports
        p.literals p.on_load p.records t ws flag nt compact masks s.1 s.2
    let inv := fun (s : alloc.vec.Vec mach.PhysMachFunction × Usize) => ∀ f ∈ s.1.val, P f
    let doneInv := fun (s : alloc.vec.Vec mach.PhysMachFunction × Option BeamcCore.Opt.CompileError) =>
      ∀ f ∈ s.1.val, P f
    change loop body (alloc.vec.Vec.with_capacity mach.PhysMachFunction p.functions.len, 0#usize)
      = ok (functions, none) at loopRun
    refine loop_success body inv doneInv ?_ ?_ _ _ ?_ loopRun
    · rintro ⟨acc, i⟩ ⟨next, j⟩ ih step
      simp only [body, mach.select_and_validate_mode_loop.body] at step
      split at step
      · obtain ⟨b, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨mask, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨selected, hsel, step⟩ := (bind_eq_ok _ _ _).mp step
        cases selected with
        | Err e => cases Result.ok_injective step
        | Ok f =>
          obtain ⟨appended, hp, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          intro g hg
          rw [push_ok acc f next hp, List.mem_append] at hg
          rcases hg with old | new
          · exact ih g old
          · rw [List.mem_singleton] at new
            subst g
            exact each i nt.deref b mask f (by cases p; exact hsel)
      · cases Result.ok_injective step
    · rintro ⟨acc, i⟩ ⟨last, err⟩ ih step
      simp only [body, mach.select_and_validate_mode_loop.body] at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨selected, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases selected with
        | Err e =>
          cases Result.ok_injective step
          exact ih
        | Ok f =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · cases Result.ok_injective step
        exact ih
    · simp [inv, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

/-- `select_and_validate_mode_preserves` in the production mode (jump tables allowed). -/
theorem select_and_validate_preserves {p : lower_rt.LowProgram} {t : Target}
    {ws : Slice witness.FuncRegAllocWitness} {output : mach.PhysMachProgram}
    (P : mach.PhysMachFunction → Prop)
    (each : ∀ i nt compact mask f,
      mach.select_function_with_match_ctx p i t ws nt compact mask = ok (.Ok f) → P f)
    (run : mach.select_and_validate p t ws = ok (.Ok output)) :
    ∀ f ∈ output.functions.val, P f := by
  unfold mach.select_and_validate at run
  simp only [lift, bind_ok] at run
  unfold mach.select_and_validate_with_external at run
  exact select_and_validate_mode_preserves P (fun i nt compact mask f h => each i nt compact mask f h) run

def CheckedLocations (p : lower_rt.LowProgram) (t : Target) (f : mach.PhysMachFunction) : Prop :=
  ∃ (i : Nat) (low : lower_rt.LowFunction) (locs : alloc.vec.Vec (Option witness.PhysLoc)),
    p.functions.val[i]? = some low ∧
    opt.regcheck.check_assignments_mach low.ssa.val_types.deref f.regalloc t =
      ok opt.regcheck.ASSIGN_OK ∧
    ∀ v < low.ssa.val_types.val.length, locs.val[v]? = some (witnessLoc f.regalloc v)

/-- Compose program selection with the existing assignment checker for a
    per-function certificate of the exact returned witness. -/
theorem selected_program_checked_locations
    {p : lower_rt.LowProgram} {t : Target} {ws : Slice witness.FuncRegAllocWitness}
    {output : mach.PhysMachProgram}
    (certificate : ∀ i nt compact mask f,
      mach.select_function_with_match_ctx p i t ws nt compact mask = ok (.Ok f) →
      ∃ (low : lower_rt.LowFunction) (live : lower_rt.Liveness) (webs : lower_rt.BsWebs)
        (locs : alloc.vec.Vec (Option witness.PhysLoc)),
        p.functions.val[i.val]? = some low ∧
        mach.validate_regalloc_w low.ssa live webs t f.regalloc = ok (.Ok locs))
    (run : mach.select_and_validate p t ws = ok (.Ok output)) :
    ∀ f ∈ output.functions.val, CheckedLocations p t f := by
  refine select_and_validate_preserves (CheckedLocations p t) ?_ run
  intro i nt compact mask f hsel
  obtain ⟨low, live, webs, locs, hin, checked⟩ := certificate i nt compact mask f hsel
  obtain ⟨assigns, _, _, locations, _⟩ :=
    validate_regalloc_w_implies_check_assignments_mach checked
  exact ⟨i.val, low, locs, hin, assigns, locations⟩

end BeamcProofs.Mach.SelectRefinement
