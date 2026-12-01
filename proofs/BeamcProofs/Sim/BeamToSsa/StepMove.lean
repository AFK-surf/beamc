/- Moves, frame operations, and instructions that simply fall through. -/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec

theorem sim_fallthrough {nx code s q} {ins : Beam.Instr} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some ins)
    (hb : mainBlk nx code s.pc = ⟨(svOf nx s.pc).args nx, [], nextJ nx s.pc (svOf nx s.pc)⟩) :
    SimResult nx code q (.next none { s with pc := s.pc + 1 }) := by
  have hblk := rel_block hR hc
  rw [hb] at hblk
  exact sim_nextJ (q := q) (s := s) hblk hR.ip rfl hR.func (pc_lt_of_get hc)
    (rel_holds hR) hR.reds hR.stack

theorem sim_label {nx code s q l} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.label l)) :
    SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  exact sim_fallthrough hR hc (by simp [mainBlk, hc])

theorem sim_tryCase {nx code s q y} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.tryCase y)) :
    SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  exact sim_fallthrough hR hc (by simp [mainBlk, hc])

theorem sim_move {nx code s q a d} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.move a d)) (ha : srcOk nx a = true) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hv : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some v =>
    simp only
    cases hw : Beam.writeReg s d v with
    | none => exact SimResult.stuck
    | some s' =>
      have hb := rel_block hR hc
      simp only [mainBlk, hc] at hb
      have h1 := step_src (k := 0) (j := 0) hb (by simp [hR.ip])
        (by simp [srcAt, hc]) hR.frames hv
      have hread := read_src (k := 0) (q := q) (pc := s.pc) (rel_holds hR) ha hv
      let q1 := st q (q.ip + 1) (srcEnv nx s.pc 0 a v q.env)
      obtain ⟨env2, h2, hh, -⟩ := step_dst (q := q1) (pc := s.pc) (k := 4) (sv := svOf nx s.pc) hb (by simp [q1, hR.ip]) hread.holds hread.val hw
        (fun i hi => by simp only [svOf]; ids)
      obtain ⟨hred, hstack⟩ := writeReg_reds_stack hw
      exact (sim_nextJ (q := st q1 (q1.ip + 1) env2) (s := s') hb (by simp [q1, hR.ip]) rfl hR.func (pc_lt_of_get hc) hh
        (hR.reds.trans hred.symm) (hstack ▸ hR.stack)).silent h2 |>.silent h1

theorem sim_frameOp {nx code s q ins} {o : Op} {fs : List Beam.Frame}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some ins)
    (hb : mainBlk nx code s.pc = frameOpBlk nx s.pc o)
    (hp : opSem code o [encF s.frames] = some (.ok [encF fs])) :
    SimResult nx code q (.next none { s with pc := s.pc + 1, frames := fs }) := by
  have hblk := hb ▸ rel_block hR hc
  have h1 := step_prim1 (vs := [encF s.frames]) hblk
    (by rw [hR.ip]; rfl) (by simp [Ssa.getVs, hR.frames]) (by simpa [prog] using hp)
  obtain ⟨f, hregs, hx⟩ := hR.vals
  have hh : Holds nx (Ssa.setV q.env (tmp nx s.pc 2) (encF fs))
      ((svOf nx s.pc).setF (tmp nx s.pc 2)) s.xs fs :=
    ⟨⟨f, fun i hi => (setV_ne _ _ (by simp only [SV.setF, svOf]; ids)).trans (hregs i hi), hx⟩, setV_same _ _ _⟩
  let q1 := st q (q.ip + 1) (Ssa.setV q.env (tmp nx s.pc 2) (encF fs))
  exact (sim_nextJ (q := q1) (s := { s with frames := fs }) hblk (by simp [q1, hR.ip, frameOpBlk]) rfl hR.func (pc_lt_of_get hc) hh
    hR.reds hR.stack).silent h1

theorem sim_allocate {nx code s q n l} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.allocate n l)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  exact sim_frameOp (o := (.alloc n)) hR hc (by simp [mainBlk, hc]) (by simp [opSem])

theorem sim_deallocate {nx code s q n} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.deallocate n)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hf : s.frames with
  | nil => exact SimResult.stuck
  | cons fr fs => exact sim_frameOp (o := .dealloc) hR hc (by simp [mainBlk, hc]) (by simp [opSem, hf])

theorem sim_tryEnter {nx code s q y l} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.tryEnter y l)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hf : s.frames with
  | nil => exact SimResult.stuck
  | cons fr fs => exact sim_frameOp (o := (.tryEnter l)) hR hc (by simp [mainBlk, hc]) (by simp [opSem, hf])

theorem sim_tryEnd {nx code s q y} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.tryEnd y)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hf : s.frames with
  | nil => exact SimResult.stuck
  | cons fr fs =>
    simp only [hf]
    cases hh : fr.handlers with
    | nil => exact SimResult.stuck
    | cons l ls => exact sim_frameOp (o := .tryEnd) hR hc (by simp [mainBlk, hc]) (by simp [opSem, hf, hh])

end BeamcProofs.Sim.BeamToSsa
