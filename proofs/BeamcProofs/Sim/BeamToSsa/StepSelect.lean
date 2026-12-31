/- Table selection, with the reduction check on the selected backward edge. -/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec

theorem sim_selectVal {nx code s q a l table} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.selectVal a l table)) (ha : srcOk nx a = true) : SimStep nx code s q := by
  simp only [SimStep, Beam.stepBeam, hc]
  cases hv : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some v =>
    let target := match table.find? (fun c => valEqExact c.1 v) with
      | some (_, label) => label
      | none => l
    have htarget : selectLabel code s.pc v = some target := by
      simp only [selectLabel, hc, target]
      cases h : table.find? (fun c => valEqExact c.1 v) with
      | none => rfl
      | some pair => cases pair; rfl
    suffices hsim : SimResult nx code q (Beam.jumpTo code s target) by
      cases h : table.find? (fun c => valEqExact c.1 v) with
      | none => simpa [target, h] using hsim
      | some pair => cases pair; simpa [target, h] using hsim
    unfold Beam.jumpTo
    cases ht : Beam.findLabel code target with
    | none => exact SimResult.stuck
    | some t =>
      have hp := pc_lt_of_get hc
      have htl := findLabel_lt ht
      let pc := s.pc
      let sv := svOf nx pc
      let dst := tmp nx pc 19
      let cond := tmp nx pc 20
      let q1 := st q (q.ip + 1) (srcEnv nx pc 0 a v q.env)
      let e1 := Ssa.setV q1.env dst (.int (t : Int))
      let e2 := Ssa.setV e1 cond (Val.ofBool (decide (t ≤ pc)))
      let q2 := st q1 (q1.ip + 1) e2
      have hb := rel_block hR hc
      simp only [mainBlk, hc] at hb
      have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
        step_src (j := 0) (k := 0) hb (by simp [pc, hR.ip]) (by simp [pc, srcAt, hc]) hR.frames hv
      have hread := read_src (q := q) (k := 0) (pc := pc) (rel_holds hR) ha hv
      have hargs : Ssa.getVs q1.env [srcId nx pc 0 a] = some [v] := by
        simp [Ssa.getVs, show q1.env (srcId nx pc 0 a) = some v from hread.val]
      have h2 : Ssa.stepSsa (prog nx code) q1 = .next none q2 := by
        rw [step_instr (q := q1) (ins := prim [dst, cond] (.select pc) [srcId nx pc 0 a] none) hb
          (by simp [q1, pc, dst, cond, hR.ip])]
        simp [prim, Ssa.stepInstr, hargs, prog, opSem, htarget, ht, Ssa.setVs, q2, e1, e2, st, pc]
      have hh := (hread.holds.setV (d := dst) (.int (t : Int)) (fun i hi => by simp only [svOf, dst]; ids)
        (by simp only [svOf, dst]; ids)).setV (d := cond) (Val.ofBool (decide (t ≤ pc)))
        (fun i hi => by simp only [svOf, cond]; ids) (by simp only [svOf, cond]; ids)
      have hd : q2.env dst = some (.int (t : Int)) :=
        (setV_ne _ _ (by dsimp [dst, cond]; ids)).trans (setV_same _ _ _)
      have hbval : q2.env cond = some (Val.ofBool (decide (t ≤ pc))) := setV_same _ _ _
      have hterm := step_term (q := q2) hb (by simp [q2, q1, hR.ip])
      by_cases hback : t ≤ s.pc
      · simp only [hback, ite_true]
        let blk : Ssa.Block := ⟨[], [.redsCheck 1], dispatch code nx dst sv⟩
        have haux : Ssa.blockOf (prog nx code) q2.func (auxIdx pc 2) = some blk := by
          rw [show q2.func = 1 from hR.func, blockOf_aux nx code (Nat.le_of_lt hp) (by decide)]
          simp [auxBlk, pc, hc, blk, sv, dst]
        let q3 := { q2 with block := auxIdx pc 2, ip := 0 }
        have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 := by
          rw [hterm]
          simpa [Ssa.stepTerm, show q2.env (tmp nx s.pc 20) = some (Val.ofBool (decide (t ≤ pc))) from hbval,
            pc, hback, Val.ofBool] using (goto_empty (q := q2) haux rfl)
        let q4 := { q3 with ip := q3.ip + 1, reds := (Beam.takeRed q3.reds).2 }
        have h4 := step_reds1 (q := q3) haux rfl
        obtain ⟨env', h5, hh'⟩ := dispatch_main (q := q4) (tv := dst) (sv := sv) (tpc := t)
          haux rfl rfl hR.func hd htl hh
        have hstar := star_ev h4 (star1 h5)
        rw [takeRed_obs, show q3.reds = s.reds from hR.reds] at hstar
        cases htake : Beam.takeRed s.reds with
        | mk ev red =>
          rw [htake] at hstar
          exact SimResult.next (star_cons h1 (star_cons h2 (star_cons h3 hstar)))
            (rel_of hR.func rfl rfl hh' (by simp [st, q4, q3, q2, q1, hR.reds, htake]) hR.stack)
      · simp only [hback, ite_false]
        let blk : Ssa.Block := ⟨[], [], dispatch code nx dst sv⟩
        have haux : Ssa.blockOf (prog nx code) q2.func (auxIdx pc 3) = some blk := by
          rw [show q2.func = 1 from hR.func, blockOf_aux nx code (Nat.le_of_lt hp) (by decide)]
          simp [auxBlk, pc, hc, blk, sv, dst]
        let q3 := { q2 with block := auxIdx pc 3, ip := 0 }
        have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 := by
          rw [hterm]
          simpa [Ssa.stepTerm, show q2.env (tmp nx s.pc 20) = some (Val.ofBool (decide (t ≤ pc))) from hbval,
            pc, hback, Val.ofBool, atomTrue, atomFalse] using (goto_empty (q := q2) haux rfl)
        obtain ⟨env', h4, hh'⟩ := dispatch_main (q := q3) (tv := dst) (sv := sv) (tpc := t)
          haux rfl rfl hR.func hd htl hh
        exact SimResult.next (star_cons h1 (star_cons h2 (star_cons h3 (star1 h4))))
          (rel_of hR.func rfl rfl hh' hR.reds hR.stack)

end BeamcProofs.Sim.BeamToSsa
