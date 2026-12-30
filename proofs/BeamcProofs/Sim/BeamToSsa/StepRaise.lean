/- Raising instructions and the jump to the shared exception-handling blocks. -/
import BeamcProofs.Sim.BeamToSsa.Raise

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec

theorem sim_enterRaise {nx code s q blk r v cls}
    (hnx : 3 ≤ nx) (hpc : s.pc < code.size) (hri : raiseInfo nx code s.pc = some (cls, r))
    (hrne : ∀ k, 8 ≤ k → k ≤ 14 → r ≠ tmp nx s.pc k)
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some blk)
    (hi : q.ip = blk.instrs.length) (ht : blk.term = .jump (auxIdx s.pc 4) [])
    (hf : q.func = 1) (hh : Holds nx q.env (svOf nx s.pc) s.xs s.frames)
    (hv : q.env r = some v) (hr : q.reds = s.reds) (hst : StackRel nx code s.conts q.stack) :
    SimResult nx code q (Beam.raiseExc code s cls v) := by
  have haux : Ssa.blockOf (prog nx code) q.func (auxIdx s.pc 4) = some (raiseBlk code nx s.pc cls) := by
    rw [hf, blockOf_aux nx code (Nat.le_of_lt hpc) (by decide)]
    simp [auxBlk, hri]
  exact SimResult.silent (jump_empty hb hi ht haux rfl) (sim_raiseExc (q := { q with block := auxIdx s.pc 4, ip := 0 }) hnx hpc hri hrne
    hf rfl rfl hh hv hr hst)

theorem sim_funcInfo {nx code s q m f a} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.funcInfo m f a)) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  have hb := rel_block hR hc
  simp only [mainBlk, hc] at hb
  let d := tmp nx s.pc 2
  let q1 := st q (q.ip + 1) (Ssa.setV q.env d (.atom atomFunctionClause))
  have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
    step_set (ins := .constAtom d atomFunctionClause) hb (by simp [hR.ip, d]) rfl
  have hh := (rel_holds hR).setV (d := d) (.atom atomFunctionClause)
    (fun i hi => by simp only [svOf, d]; ids) (by simp only [svOf, d]; ids)
  exact (sim_enterRaise (q := q1) (r := d) hnx (pc_lt_of_get hc) (by simp [raiseInfo, hc, d])
    (fun k hk hk' => by dsimp [d]; ids) hb (by simp [q1, hR.ip]) rfl hR.func hh
    (setV_same _ _ _) hR.reds hR.stack).silent h1

theorem sim_raise {nx code s q cls a} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.raise cls a)) (ha : srcOk nx a = true) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hv : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some v =>
    have hb := rel_block hR hc
    simp only [mainBlk, hc] at hb
    let q1 := st q (q.ip + 1) (srcEnv nx s.pc 0 a v q.env)
    have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
      step_src (j := 0) (k := 0) hb (by simp [hR.ip]) (by simp [srcAt, hc]) hR.frames hv
    have hread := read_src (q := q) (pc := s.pc) (k := 0) (rel_holds hR) ha hv
    exact (sim_enterRaise (q := q1) (r := srcId nx s.pc 0 a) hnx (pc_lt_of_get hc)
      (by simp [raiseInfo, hc]) (fun k hk _ => srcId_ne ha (by omega)) hb
      (by simp [q1, hR.ip]) rfl hR.func hread.holds hread.val hR.reds hR.stack).silent h1

private theorem sim_raiseTag {nx code s q ins a tag} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some ins) (ha : srcOk nx a = true)
    (hat : srcAt code s.pc 0 = some a)
    (hb : mainBlk nx code s.pc = raiseTagBlk nx s.pc a tag)
    (hri : raiseInfo nx code s.pc = some (.error, tmp nx s.pc 2))
    (hstep : Beam.stepBeam code s = match Beam.readSrc s a with
      | none => .stuck
      | some v => Beam.raiseExc code s .error (.tuple [.atom tag, v])) : SimStep nx code s q := by
  unfold SimStep
  rw [hstep]
  cases hv : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some v =>
    have hblk := rel_block hR hc
    rw [hb] at hblk
    let d1 := tmp nx s.pc 1
    let d2 := tmp nx s.pc 2
    let q1 := st q (q.ip + 1) (srcEnv nx s.pc 0 a v q.env)
    let q2 := st q1 (q1.ip + 1) (Ssa.setV q1.env d1 (.atom tag))
    let q3 := st q2 (q2.ip + 1) (Ssa.setV q2.env d2 (.tuple [.atom tag, v]))
    have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
      step_src hblk (by simp [hR.ip, raiseTagBlk]) hat hR.frames hv
    have hread := read_src (q := q) (pc := s.pc) (k := 0) (rel_holds hR) ha hv
    have h2 : Ssa.stepSsa (prog nx code) q1 = .next none q2 :=
      step_set (q := q1) (ins := .constAtom d1 tag) hblk (by simp [q1, hR.ip, raiseTagBlk, d1]) rfl
    have hsrc : q2.env (srcId nx s.pc 0 a) = some v :=
      (setV_ne _ _ (srcId_ne ha (by decide))).trans hread.val
    have htag : q2.env d1 = some (.atom tag) := setV_same _ _ _
    have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 :=
      step_set (q := q2) (ins := .makeTuple d2 [d1, srcId nx s.pc 0 a])
        hblk (by simp [q2, q1, hR.ip, raiseTagBlk, d1, d2])
        (by simp [Ssa.stepInstr, Ssa.getVs, htag, hsrc])
    have hh := (hread.holds.setV (d := d1) (.atom tag) (fun i hi => by simp only [svOf, d1]; ids)
      (by simp only [svOf, d1]; ids)).setV (d := d2) (.tuple [.atom tag, v])
      (fun i hi => by simp only [svOf, d2]; ids) (by simp only [svOf, d2]; ids)
    exact (sim_enterRaise (q := q3) (r := d2) hnx (pc_lt_of_get hc) hri
      (fun k hk hk' => by dsimp [d2]; ids) hblk (by simp [q3, q2, q1, hR.ip, raiseTagBlk])
      rfl hR.func hh (setV_same _ _ _) hR.reds hR.stack).silent h3 |>.silent h2 |>.silent h1

theorem sim_badmatch {nx code s q a} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.badmatch a)) (ha : srcOk nx a = true) : SimStep nx code s q :=
  sim_raiseTag (tag := atomBadmatch) hnx hR hc ha (by simp [srcAt, hc]) (by simp [mainBlk, hc])
    (by simp [raiseInfo, hc]) (by simp [Beam.stepBeam, hc]; cases Beam.readSrc s a <;> rfl)

theorem sim_caseEnd {nx code s q a} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.caseEnd a)) (ha : srcOk nx a = true) : SimStep nx code s q :=
  sim_raiseTag (tag := atomCaseClause) hnx hR hc ha (by simp [srcAt, hc]) (by simp [mainBlk, hc])
    (by simp [raiseInfo, hc]) (by simp [Beam.stepBeam, hc]; cases Beam.readSrc s a <;> rfl)

end BeamcProofs.Sim.BeamToSsa
