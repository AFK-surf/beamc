/-
  Simulation of `label`, `move`, `int_code_end`, `func_info`.
-/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem sim_label {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {l : Nat}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some (.label l)) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc =
      ⟨regs nx s.pc, [], .jump (mainIdx (s.pc + 1)) (regs nx s.pc)⟩ := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc, Beam.StepRes.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨env', h1, h2⟩ := jump_main (g := f) hb (by simp [hip]) rfl hfu (by omega)
      (getVs_regs q.env nx s.pc f hf1)
    exact ⟨_, star1 h1, rel_of f hfr hfu rfl rfl h2 hf2 hrd hst⟩
  · intro o h; simp [Beam.stepBeam, hc] at h

theorem sim_move {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {src : Beam.Src} {d : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.move src (.x d)))
    (hsup : supInstr nx (.move src (.x d)) = true) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  obtain ⟨hs, hd⟩ := hsup
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc, [srcIns nx s.pc 0 src],
      .jump (mainIdx (s.pc + 1)) (regsWith nx s.pc d (srcId nx s.pc 0 src))⟩ := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases hv : Beam.readSrc s src with
    | none => simp [hv] at hstep
    | some v =>
      simp only [hv, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
      have hr : RegsOk nx s.pc s.xs q.env f := ⟨hf1, hf2⟩
      obtain ⟨env', h1, h2⟩ := jump_main
        (q := st q (q.ip + 1) (srcEnv nx s.pc 0 src q.env))
        (g := fun i => if i = d then v else f i) hb (by simp [hip]) rfl hfu (by omega)
        (getVs_regsWith (fun i hi => (srcEnv_rid _ _ _ _ _ hi).trans (hf1 i hi))
          (srcEnv_val hr hs hv))
      exact ⟨_, star_cons s1 (star1 h1), rel_of _ hfr hfu rfl rfl h2 (setX_agree hf2) hrd hst⟩
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> simp [Beam.writeReg] at h

theorem sim_intCodeEnd {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    (hc : code[s.pc]? = some .intCodeEnd) : SimStep nx code s q := by
  refine ⟨?_, ?_⟩ <;> intro _ <;> simp [Beam.stepBeam, hc]

theorem sim_funcInfo {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a b c : Nat} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.funcInfo a b c)) :
    SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, _, _, hst⟩ := hR
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc, [.constAtom (tmp nx s.pc 2) atomFunctionClause],
      .raise .error (tmp nx s.pc 2)⟩ := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    exact absurd hstep (raiseExc_not_next hfr)
  · intro o h
    simp only [Beam.stepBeam, hc, raiseExc_done hfr, Beam.StepRes.done.injEq] at h
    subst h
    have s1 := step_instr (q := q) hb (by rw [hip]; rfl)
    refine ⟨_, star1 s1, ?_⟩
    exact raise_term hb (by simp [hip]) rfl (setV_same _ _ _) hst

end BeamcProofs.Sim.BeamToSsa
