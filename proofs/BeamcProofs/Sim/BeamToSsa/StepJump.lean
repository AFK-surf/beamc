/-
  Simulation of BEAM jumps (`jumpTo`): the `RedsCheck 1` of a backward edge matches the
  BEAM reduction (`takeRed`), yield included.
-/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem jumpBlk_some {nx : Nat} {code : Beam.Code} {pc l t : Nat} {ps : List Nat}
    (h : Beam.findLabel code l = some t) :
    jumpBlk nx code pc l ps = ⟨ps, [gotoIns pc t], .jump (mainIdx t) (regs nx pc)⟩ := by
  simp [jumpBlk, h]

/-- A block `jumpBlk … pc l` entered with the registers of `pc` simulates `jumpTo code s l`. -/
theorem sim_jumpTo {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {l : Nat}
    {ps : List Nat} {f : Nat → Val} (hfr : s.frames = []) (hfu : q.func = 1)
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some (jumpBlk nx code s.pc l ps))
    (hip : q.ip = 0) (hf1 : ∀ i < nx, q.env (rid nx s.pc i) = some (f i))
    (hf2 : ∀ i < nx, ∀ w, s.xs i = some w → w = f i) (hrd : q.reds = s.reds)
    (hst : StackRel nx code s.conts q.stack) {ev : Option Beam.Event} {s' : Beam.State}
    (h : Beam.jumpTo code s l = .next ev s') :
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q' := by
  unfold Beam.jumpTo at h
  cases hl : Beam.findLabel code l with
  | none => simp [hl] at h
  | some t =>
    have htl := findLabel_lt hl
    rw [jumpBlk_some hl] at hb
    simp only [hl] at h
    have hg := getVs_regs q.env nx s.pc f hf1
    by_cases hle : t ≤ s.pc
    · simp only [hle, ↓reduceIte] at h
      have s1 := step_instr (q := q) hb (by rw [hip]; rfl)
      rw [gotoIns_step] at s1
      simp only [hle, ↓reduceIte] at s1
      by_cases hr0 : s.reds = 0
      · simp only [Beam.takeRed, hr0, ↓reduceIte, Beam.StepRes.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hq : q.reds < 1 := by omega
        simp only [hq, ↓reduceIte] at s1
        obtain ⟨env', h1, h2⟩ := jump_main
          (q := { q with reds := 4000 - 1, ip := q.ip + 1 }) (g := f) hb (by simp [hip]) rfl hfu
          (Nat.le_of_lt htl) hg
        exact ⟨_, star_ev s1 (star1 h1), rel_of f hfr hfu rfl rfl h2 hf2 rfl hst⟩
      · simp only [Beam.takeRed, hr0, ↓reduceIte, Beam.StepRes.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hq : ¬ q.reds < 1 := by omega
        simp only [hq, ↓reduceIte] at s1
        obtain ⟨env', h1, h2⟩ := jump_main
          (q := { q with reds := q.reds - 1, ip := q.ip + 1 }) (g := f) hb (by simp [hip]) rfl hfu
          (Nat.le_of_lt htl) hg
        exact ⟨_, star_cons s1 (star1 h1), rel_of f hfr hfu rfl rfl h2 hf2 (by simp [hrd]) hst⟩
    · simp only [hle, ↓reduceIte, Beam.StepRes.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have s1 := step_instr (q := q) hb (by rw [hip]; rfl)
      rw [gotoIns_step] at s1
      simp only [hle, ↓reduceIte] at s1
      obtain ⟨env', h1, h2⟩ := jump_main
        (q := { q with ip := q.ip + 1 }) (g := f) hb (by simp [hip]) rfl hfu
        (Nat.le_of_lt htl) hg
      exact ⟨_, star_cons s1 (star1 h1), rel_of f hfr hfu rfl rfl h2 hf2 hrd hst⟩

theorem sim_jump {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {l : Nat}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some (.jump l)) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc = jumpBlk nx code s.pc l (regs nx s.pc) := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    exact sim_jumpTo hfr hfu hb hip hf1 hf2 hrd hst hstep
  · intro o h
    simp only [Beam.stepBeam, hc, Beam.jumpTo] at h
    split at h
    · simp at h
    · split at h <;> simp at h

end BeamcProofs.Sim.BeamToSsa
