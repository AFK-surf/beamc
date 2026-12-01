/-
  Simulation of `raise`, `badmatch`, `case_end` (no `try` in the subset: the process ends with
  the exception in both semantics).
-/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem sim_raise {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {c : ExcClass} {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.raise c a))
    (hsup : supInstr nx (.raise c a) = true) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  simp only [supInstr] at hsup
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc =
      ⟨regs nx s.pc, [srcIns nx s.pc 0 a], .raise c (srcId nx s.pc 0 a)⟩ := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    split at hstep
    · exact absurd hstep (raiseExc_not_next hfr)
    · cases hstep
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at h
    | some v =>
      simp only [ha, raiseExc_done hfr, Beam.StepRes.done.injEq] at h
      subst h
      have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
      exact ⟨_, star1 s1, raise_term hb (by simp [hip]) rfl (srcEnv_val ⟨hf1, hf2⟩ hsup ha) hst⟩

/-- `error:{tag, a}` (`badmatch`, `case_end`). -/
theorem sim_raiseTag {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {tag : Nat} (hR : Rel nx code s q) (hpc : s.pc < code.size)
    (hblk : mainBlk nx code s.pc = raiseTagBlk nx s.pc a tag) (hsup : supSrc nx a = true)
    (hstep : Beam.stepBeam code s = match Beam.readSrc s a with
      | some v => Beam.raiseExc code s .error (.tuple [.atom tag, v])
      | none => .stuck) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  rw [hblk] at hb
  unfold SimStep
  rw [hstep]
  refine ⟨?_, ?_⟩
  · intro ev s' h
    split at h
    · exact absurd h (raiseExc_not_next hfr)
    · cases h
  · intro o h
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at h
    | some v =>
      simp only [ha, raiseExc_done hfr, Beam.StepRes.done.injEq] at h
      subst h
      have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
      have e1 : srcEnv nx s.pc 0 a q.env (srcId nx s.pc 0 a) = some v := srcEnv_val ⟨hf1, hf2⟩ hsup ha
      have s2 := step_set (q := st q (q.ip + 1) (srcEnv nx s.pc 0 a q.env)) (d := tmp nx s.pc 1)
        (ins := .constAtom (tmp nx s.pc 1) tag) (v := .atom tag) hb (by simp [hip, raiseTagBlk]) rfl
      have hg : Ssa.getVs (Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 1) (.atom tag))
          [tmp nx s.pc 1, srcId nx s.pc 0 a] = some [.atom tag, v] := by
        simp [Ssa.getVs, setV_same, setV_srcId _ _ _ _ _ _ _ hsup (show 0 ≠ 1 by decide), e1]
      have s3 := step_set
        (q := st q (q.ip + 1 + 1) (Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 1) (.atom tag)))
        (d := tmp nx s.pc 2) (ins := .makeTuple (tmp nx s.pc 2) [tmp nx s.pc 1, srcId nx s.pc 0 a])
        (v := .tuple [.atom tag, v]) hb (by simp [hip, raiseTagBlk])
        (by simp [Ssa.stepInstr, hg])
      exact ⟨_, star_cons s1 (star_cons s2 (star1 s3)),
        raise_term hb (by simp [hip, raiseTagBlk]) rfl (setV_same _ _ _) hst⟩

theorem sim_badmatch {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.badmatch a))
    (hsup : supInstr nx (.badmatch a) = true) : SimStep nx code s q :=
  sim_raiseTag (tag := atomBadmatch) hR (pc_lt_of_get hc) (by simp [mainBlk, hc]) hsup (by simp only [Beam.stepBeam, hc]; cases Beam.readSrc s a <;> rfl)

theorem sim_caseEnd {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.caseEnd a))
    (hsup : supInstr nx (.caseEnd a) = true) : SimStep nx code s q :=
  sim_raiseTag (tag := atomCaseClause) hR (pc_lt_of_get hc) (by simp [mainBlk, hc]) hsup (by simp only [Beam.stepBeam, hc]; cases Beam.readSrc s a <;> rfl)

end BeamcProofs.Sim.BeamToSsa
