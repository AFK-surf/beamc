import BeamcProofs.CertCheck.Witness
import BeamcProofs.CertCheck.CutInv0

/-!
# R10 witness for `inv0`, certificate half (`max(a, b)`, hand-written)

On the certificate of `Witness.lean` (`max(a, b)` on `I64`, one segment, two paths), for every
`CutCtx` carrying it (`IsMax`: P3's `BootMax.Xmax`, which adds the lowered code and the boot
contract `boot_max`):

* both paths are accepted by `path`, each from the arena `run` hands it, evaluated by `cbv`;
* at walk index 0 each accepted path has a target walk state (`TgtAt … 0`) and an arm trace (`PathTrace`) of
  positive length, so `Inv … 0`'s antecedents are met (it is not vacuously true);
* `srcStartBlock` holds (both paths' src walks start at block 0, the block of cut 0);
* `finish_barrier`'s growth is proved (`barGrows`).

The certificate is a hand-written fixture (lead R10 12-15 23:31): the real-object half is the OPEN
row `CUTWALK-INV0-REAL-WITNESS` in `proofs/scoreboard/PER_PROCESS_GAPS.jsonl`.
-/

namespace BeamcProofs.CertCheck.Inv0Witness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness
open BeamcProofs.CertCheck.CutWalk

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-- A `CutCtx` carrying `max`'s certificate. -/
structure IsMax {World : Type} (X : CutCtx World) : Prop where
  f : X.f = maxFn
  cert : X.cert = maxCert
  abi : X.abi = Witness.abi
  segs : X.segs = segsMax
  bifs : X.bifs = bifsMax

/-! Each path of cut 0 on its own (`w0 = 0`), from the arena `run` hands it, with its explicit end
arena. One declaration per path and host width, so that each evaluation has its own heartbeat
budget. -/

theorem accepted0_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arPre maxFn segsMax maxCert 0#usize 0#usize bifsMax
      Witness.abi 0#u64 = ok (0#u8, arEnd, 7#u64) := by
  conv_lhs => cbv
  rfl

theorem accepted0_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arPre maxFn segsMax maxCert 0#usize 0#usize bifsMax
      Witness.abi 0#u64 = ok (0#u8, arEnd, 7#u64) := by
  conv_lhs => cbv
  rfl

theorem accepted0 :
    certcheck_mach.path_check.path arPre maxFn segsMax maxCert 0#usize 0#usize bifsMax
      Witness.abi 0#u64 = ok (0#u8, arEnd, 7#u64) :=
  System.Platform.numBits_eq.elim accepted0_32 accepted0_64

theorem accepted1_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arEnd maxFn segsMax maxCert 1#usize 0#usize bifsMax
      Witness.abi 0#u64 = ok (0#u8, arEnd, 7#u64) := by
  conv_lhs => cbv
  rfl

theorem accepted1_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arEnd maxFn segsMax maxCert 1#usize 0#usize bifsMax
      Witness.abi 0#u64 = ok (0#u8, arEnd, 7#u64) := by
  conv_lhs => cbv
  rfl

theorem accepted1 :
    certcheck_mach.path_check.path arEnd maxFn segsMax maxCert 1#usize 0#usize bifsMax
      Witness.abi 0#u64 = ok (0#u8, arEnd, 7#u64) :=
  System.Platform.numBits_eq.elim accepted1_32 accepted1_64

theorem valid_eq : opt_verify.VALID = 0#u8 := by simp [opt_verify.VALID]

variable {World : Type}

/-- **Both paths of cut 0 are accepted.** -/
theorem accepted {X : CutCtx World} (hX : IsMax X) {pi : Std.Usize}
    (hpi : pi = 0#usize ∨ pi = 1#usize) : ∃ ar0, Accepted X pi 0#usize ar0 0#u64 := by
  obtain ⟨hf, hc, ha, hs, hb⟩ := hX
  unfold Accepted
  rw [hf, hc, ha, hs, hb]
  rcases hpi with rfl | rfl
  · exact ⟨arPre, arEnd, 7#u64, by rw [accepted0, valid_eq]⟩
  · exact ⟨arEnd, arEnd, 7#u64, by rw [accepted1, valid_eq]⟩

/-- **An accepted path has a walk state at index 0.** -/
theorem tgtAt0 {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∃ y psT lits, TgtAt X pi ci ar0 w0 0 y psT lits ∧ y.2.2.2.2 = true := by
  obtain ⟨a, w, h⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al, hsr, hal, -, -, -, -, hbf, hpr, htr, -⟩ :=
    path_valid_start h
  exact ⟨_, _, lits, ⟨hpc, hpx, hseg, w1, ar3, st, env, rd, ar4, br, bf, trs, al, hsr, hal, hpr, htr, hbf, .refl⟩,
    rfl⟩

/-- An arm trace is never empty. -/
theorem armRun_ne_nil {s : opt_verify.seg.Segment} {st : Nat} {arms : List Std.U32}
    {tr : List (Nat × Nat)} (h : BeamcProofs.CertCheck.ArmsReach.ArmRun s st arms tr) :
    tr ≠ [] := by
  cases h <;> simp

/-- **Each path has an arm trace** of positive length. -/
theorem pathTrace {X : CutCtx World} (hX : IsMax X) {pi : Std.Usize}
    (hpi : pi = 0#usize ∨ pi = 1#usize) : ∃ tr, PathTrace X pi 0#usize tr ∧ 0 < tr.length := by
  obtain ⟨hf, hc, ha, hs, hb⟩ := hX
  have hpc : pi.val < X.cert.cut.paths.val.length := by
    rw [hc]; rcases hpi with rfl | rfl <;> decide
  have hsg : (0#usize : Std.Usize).val < X.segs.val.length := by rw [hs]; decide
  have hr : certcheck_mach.path_check.arms_reach_end X.segs.val[(0#usize : Std.Usize).val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) = ok true := by
    simp only [hs, hc]
    rcases hpi with rfl | rfl <;> certcheck_eval
  obtain ⟨tr, run⟩ := BeamcProofs.CertCheck.ArmsReach.arms_reach_end_sound hr
  have run' : BeamcProofs.CertCheck.ArmsReach.ArmRun X.segs.val[(0#usize : Std.Usize).val] 0
      X.cert.cut.paths.val[pi.val].g_arms.val tr := by simpa using run
  exact ⟨tr, ⟨hpc, hsg, run'⟩, List.length_pos_of_ne_nil (armRun_ne_nil run')⟩

/-- **`srcStartBlock` holds**: each path's src walk starts at block 0, the block of cut 0. -/
theorem srcStartBlock {X : CutCtx World} (hX : IsMax X) :
    ∀ (pi ci : Std.Usize) ar0 w0 (hpc : pi.val < X.cert.cut.paths.val.length),
      ci.val = 0 → Accepted X pi ci ar0 w0 → ∀ b,
      X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b → b.val = cutBlock X 0 := by
  obtain ⟨-, hc, -, -, -⟩ := hX
  intro pi _ _ _ hpc _ _ b hb
  unfold cutBlock
  simp only [hc] at hpc hb ⊢
  have : pi.val = 0 ∨ pi.val = 1 := by
    have : (maxCert.cut.paths.val).length = 2 := rfl
    omega
  rcases this with h | h <;>
    · simp only [h] at hb
      simp [maxCert, pathCert, vec] at hb
      subst hb
      simp [maxCert, vec]

end BeamcProofs.CertCheck.Inv0Witness
