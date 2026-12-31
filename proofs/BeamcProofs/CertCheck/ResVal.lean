import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.EventBarrier

/-! # The pairing table along the walk (LV, BAR-TERMS-FRESH `valsVal`, BAR-RES-REPR `pendVal`)

`bar_res` (the paired barrier results, interned at the path start by `paired_results`) is never
changed by the tgt walk: an iteration does not touch the record, and every accepted event keeps it
(`tgtEvent_barRes`; a barrier's by `EventBarrier.tgtEvent_barrier_ps`). With the arena only growing
(`walkRun_grow`), a paired result that is a `Val` leaf at the start is one at every later state
(`resVal_run`): `CPrem.valsVal` and `pendOK_of_pendFree`'s `pendVal`, given the start's.
-/

namespace BeamcProofs.CertCheck.ResVal

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk

/-- **An accepted event keeps the pairing table.** -/
theorem tgtEvent_barRes {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ps1.bar_res = ps.bar_res := by
  cases ev with
  | Barrier step op imm args =>
    exact (BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps h).1
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl)
  | Gc _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    try simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | End _ e =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Bad x =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl

/-- **The walk keeps the pairing table.** -/
theorem walkRun_barRes {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps) : ps.bar_res = ps0.bar_res := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ he _ ih => exact (tgtEvent_barRes he).trans ih

/-- Every paired result of `ps` is a `Val` leaf or a `Fresh` flag node of `ar`. -/
def ResVal (ps : certcheck_mach.path_check.P) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ e ∈ ps.bar_res.val, ∀ v ∈ e.2.val,
    (∃ k, ar.nodes.val[v.val]? = some (.Val k)) ∨ ∃ j, ar.nodes.val[v.val]? = some (.Fresh j)

theorem ResVal.mono {ps : certcheck_mach.path_check.P} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) (h : ResVal ps ar) : ResVal ps ar' := fun e he v hv => by
  rcases h e he v hv with ⟨k, hk⟩ | ⟨j, hj⟩
  · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk⟩
  · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj⟩

/-- **`ResVal` along the walk**, from the start's: at every state an accepted path passes. -/
theorem resVal_run (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (h : WalkRun s choices f bar_cont smf_allow x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (h0 : ResVal ps0 x0.1) : ResVal ps y.1 := by
  have g := walkRun_grow R gcG (barGrows gcG) h hy
  intro e he
  rw [walkRun_barRes h] at he
  exact (h0.mono g.1) e he

/-- **`CPrem.valsVal`** at a barrier event of the walk: the barrier's paired values (its
`bar_res` entry, or none) are `Val` leaves. -/
theorem valsVal_of {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {step : Std.U32} {vals : alloc.vec.Vec Std.U32}
    (hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) (h : ResVal ps ar) :
    ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨ ∃ j, ar.nodes.val[t.val]? = some (.Fresh j) := by
  intro t ht
  rcases hv with he | ⟨e, he, -, rfl⟩
  · rw [he] at ht; cases ht
  · exact h e he t ht

/-- **`pendVal`** of `pendOK_of_pendFree`: a pending result is a `Val` leaf or a `Fresh` flag node. -/
theorem pendVal_of {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    (h : ResVal ps ar) :
    ∀ y, BeamcProofs.CertCheck.PendPin.Pend ps y →
      (∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
        ∃ j, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j) := by
  rintro y ⟨e, he, -, v, hv, rfl⟩
  exact h e he v hv

end BeamcProofs.CertCheck.ResVal
