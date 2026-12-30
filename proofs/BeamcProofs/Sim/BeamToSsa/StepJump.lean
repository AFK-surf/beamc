/- Static jumps and the reduction charged when taking a backward edge. -/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem sim_jumpTo {nx code s q l ps}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some (jumpBlk nx code s.pc l ps))
    (hi : q.ip = 0) (hf : q.func = 1) (hh : Holds nx q.env (svOf nx s.pc) s.xs s.frames)
    (hr : q.reds = s.reds) (hs : StackRel nx code s.conts q.stack) :
    SimResult nx code q (Beam.jumpTo code s l) := by
  unfold Beam.jumpTo
  cases hl : Beam.findLabel code l with
  | none => exact SimResult.stuck
  | some t =>
    have ht := findLabel_lt hl
    by_cases hback : t ≤ s.pc
    · simp only [hback, if_true]
      let q1 := { q with ip := q.ip + 1, reds := (Beam.takeRed q.reds).2 }
      have h1 := step_reds1 hb (by simp [hi, jumpBlk, hl, gotoIns, hback])
      obtain ⟨env', h2, hh'⟩ := jump_main (q := q1) hb (by simp [q1, hi, jumpBlk, hl])
        (by simp [jumpBlk, hl]) hf (Nat.le_of_lt ht) hh
      have hstar := star_ev h1 (star1 h2)
      rw [takeRed_obs, hr] at hstar
      cases htake : Beam.takeRed s.reds with
      | mk ev reds =>
        rw [htake] at hstar
        exact SimResult.next hstar
          (rel_of hf rfl rfl hh' (by simp [st, q1, hr, htake]) hs)
    · simp only [hback, if_false]
      have h1 := step_nop (w := 0) hb (by simp [hi, jumpBlk, hl, gotoIns, hback])
      obtain ⟨env', h2, hh'⟩ := jump_main (q := st q (q.ip + 1) q.env) hb (by simp [hi, jumpBlk, hl])
        (by simp [jumpBlk, hl]) hf (Nat.le_of_lt ht) hh
      exact SimResult.next (star_cons h1 (star1 h2)) (rel_of hf rfl rfl hh' hr hs)

theorem sim_jump {nx code s q l} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.jump l)) :
    SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  exact sim_jumpTo (ps := (svOf nx s.pc).args nx) (by simpa only [mainBlk, hc] using rel_block hR hc)
    hR.ip hR.func (rel_holds hR) hR.reds hR.stack

end BeamcProofs.Sim.BeamToSsa
