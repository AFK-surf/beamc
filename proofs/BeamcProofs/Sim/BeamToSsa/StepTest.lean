/- Comparison, type and tuple-arity tests. -/
import BeamcProofs.Sim.BeamToSsa.StepJump

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS)

theorem sim_testTerm {nx code s q l ins neg b}
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some (testBlk nx s.pc ins neg))
    (haux : Ssa.blockOf (prog nx code) q.func (auxIdx s.pc 0) = some (jumpBlk nx code s.pc l []))
    (hi : q.ip = ins.length) (hf : q.func = 1) (hp : s.pc < code.size)
    (hv : q.env (tmp nx s.pc 2) = some (Val.ofBool b))
    (hh : Holds nx q.env (svOf nx s.pc) s.xs s.frames)
    (hr : q.reds = s.reds) (hs : StackRel nx code s.conts q.stack) :
    SimResult nx code q (Beam.test code s l (b != neg)) := by
  have hip : q.ip = (testBlk nx s.pc ins neg).instrs.length := by
    cases neg <;> simpa [testBlk] using hi
  have hterm := step_term hb hip
  by_cases h : (b != neg) = true
  · simp only [Beam.test, h, reduceIte]
    obtain ⟨env', hj, hh'⟩ := gotoEdge_main (q := q) (pc' := s.pc + 1) hf hp hh
    have he : Ssa.stepSsa (prog nx code) q = .next none { st q 0 env' with block := mainIdx (s.pc + 1) } := by
      rw [hterm]
      cases b <;> cases neg <;> simp [testBlk, Ssa.stepTerm, hv, Val.ofBool, atomTrue, atomFalse] at h ⊢ <;> exact hj
    exact SimResult.next (star1 he) (rel_of hf rfl rfl hh' hr hs)
  · simp only [Beam.test, h, ite_false]
    let q' := { q with block := auxIdx s.pc 0, ip := 0 }
    have hg : Ssa.gotoEdge (prog nx code) q (auxIdx s.pc 0) [] = .next none q' :=
      goto_empty haux (jumpBlk_params nx code s.pc l [])
    have he : Ssa.stepSsa (prog nx code) q = .next none q' := by
      rw [hterm]
      cases b <;> cases neg <;> simp [testBlk, Ssa.stepTerm, hv, Val.ofBool, atomTrue, atomFalse] at h ⊢ <;> exact hg
    exact (sim_jumpTo (q := q') haux rfl hf hh hr hs).silent he

theorem sim_test1 {nx code s q ins l a} {mk : Nat → Nat → Ssa.Instr} {test : Val → Option Bool}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some ins) (ha : srcOk nx a = true)
    (hat : srcAt code s.pc 0 = some a)
    (hblk : mainBlk nx code s.pc = testBlk nx s.pc [srcIns nx s.pc 0 0 a, mk (tmp nx s.pc 2) (srcId nx s.pc 0 a)] false)
    (haux : auxBlk nx code s.pc 0 = jumpBlk nx code s.pc l [])
    (hstep : Beam.stepBeam code s = match (Beam.readSrc s a).bind test with
      | some b => Beam.test code s l b
      | none => .stuck)
    (hop : ∀ u b (r : Ssa.State), test u = some b → r.env (srcId nx s.pc 0 a) = some u →
      Ssa.stepInstr (prog nx code) r (mk (tmp nx s.pc 2) (srcId nx s.pc 0 a)) =
        Ssa.setDst r (tmp nx s.pc 2) (Val.ofBool b)) : SimStep nx code s q := by
  unfold SimStep
  rw [hstep]
  cases hv : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some u =>
    simp only [Option.bind_some]
    cases htst : test u with
    | none => exact SimResult.stuck
    | some b =>
      have hb := rel_block hR hc
      rw [hblk] at hb
      let q1 := st q (q.ip + 1) (srcEnv nx s.pc 0 a u q.env)
      have h1 := step_src (k := 0) hb (by simp [hR.ip, testBlk]) hat hR.frames hv
      have hr := read_src (k := 0) (q := q) (pc := s.pc) (rel_holds hR) ha hv
      let q2 := st q1 (q1.ip + 1) (Ssa.setV q1.env (tmp nx s.pc 2) (Val.ofBool b))
      have h2 : Ssa.stepSsa (prog nx code) q1 = .next none q2 :=
        step_set (q := q1) hb (by simp [q1, hR.ip, testBlk]) (hop u b q1 htst hr.val)
      have haux' : Ssa.blockOf (prog nx code) q2.func (auxIdx s.pc 0) = some (jumpBlk nx code s.pc l []) := by
        rw [show q2.func = 1 from hR.func, blockOf_aux nx code (Nat.le_of_lt (pc_lt_of_get hc)) (by decide), haux]
      have hh := hr.holds.setV (d := tmp nx s.pc 2) (Val.ofBool b)
        (fun i hi => by simp only [svOf]; ids) (by simp only [svOf]; ids)
      have ht := sim_testTerm (q := q2) hb haux' (by simp [q2, q1, hR.ip]) hR.func (pc_lt_of_get hc)
        (setV_same _ _ _) hh hR.reds hR.stack
      exact (by simpa using ht.silent h2 |>.silent h1)

theorem sim_test2 {nx code s q ins l a b neg} {mk : Nat → Nat → Nat → Ssa.Instr}
    {test : Val → Val → Option Bool}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some ins)
    (ha : srcOk nx a = true) (hb : srcOk nx b = true)
    (hat : srcAt code s.pc 0 = some a) (hbt : srcAt code s.pc 1 = some b)
    (hblk : mainBlk nx code s.pc = testBlk nx s.pc [srcIns nx s.pc 0 0 a,
      srcIns nx s.pc 1 1 b, mk (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)] neg)
    (haux : auxBlk nx code s.pc 0 = jumpBlk nx code s.pc l [])
    (hstep : Beam.stepBeam code s = match Beam.readSrc s a, Beam.readSrc s b with
      | some u, some v => match test u v with
        | some r => Beam.test code s l (r != neg)
        | none => .stuck
      | _, _ => .stuck)
    (hop : ∀ u v r (q' : Ssa.State), test u v = some r →
      q'.env (srcId nx s.pc 0 a) = some u → q'.env (srcId nx s.pc 1 b) = some v →
      Ssa.stepInstr (prog nx code) q' (mk (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)) =
        Ssa.setDst q' (tmp nx s.pc 2) (Val.ofBool r)) : SimStep nx code s q := by
  unfold SimStep
  rw [hstep]
  cases hu : Beam.readSrc s a with
  | none => exact SimResult.stuck
  | some u =>
    cases hv : Beam.readSrc s b with
    | none => exact SimResult.stuck
    | some v =>
      simp only
      cases htst : test u v with
      | none => exact SimResult.stuck
      | some r =>
        have hmain := rel_block hR hc
        rw [hblk] at hmain
        let q2 := st q (q.ip + 1 + 1) (srcEnv nx s.pc 1 b v (srcEnv nx s.pc 0 a u q.env))
        have hread : Star (ssaLTS (prog nx code)) q [] q2 ∧
            q2.env (srcId nx s.pc 0 a) = some u ∧ q2.env (srcId nx s.pc 1 b) = some v ∧
            Holds nx q2.env (svOf nx s.pc) s.xs s.frames :=
          step_src2 hmain (by cases neg <;> simp [hR.ip, testBlk]) (by cases neg <;> simp [hR.ip, testBlk])
            hat hbt ha hb hu hv (rel_holds hR)
        obtain ⟨hpre, hua, hvb, hh⟩ := hread
        let q3 := st q2 (q2.ip + 1) (Ssa.setV q2.env (tmp nx s.pc 2) (Val.ofBool r))
        have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 :=
          step_set (q := q2) hmain (by cases neg <;> simp [q2, hR.ip, testBlk]) (hop u v r q2 htst hua hvb)
        have haux' : Ssa.blockOf (prog nx code) q3.func (auxIdx s.pc 0) = some (jumpBlk nx code s.pc l []) := by
          rw [show q3.func = 1 from hR.func, blockOf_aux nx code (Nat.le_of_lt (pc_lt_of_get hc)) (by decide), haux]
        have hh' := hh.setV (d := tmp nx s.pc 2) (Val.ofBool r)
          (fun i hi => by simp only [svOf]; ids) (by simp only [svOf]; ids)
        exact ((sim_testTerm (q := q3) hmain haux' (by simp [q3, q2, hR.ip]) hR.func (pc_lt_of_get hc)
          (setV_same _ _ _) hh' hR.reds hR.stack).silent h3).pre hpre

private theorem step_typeTest {nx code : _} {q : Ssa.State} {k d a : Nat} {v : Val}
    (hv : q.env a = some v) :
    Ssa.stepInstr (prog nx code) q (prim [d] (.ttest k) [a] none) =
      Ssa.setDst q d (Val.ofBool (typeTest k v)) := by
  simp [prim, Ssa.stepInstr, Ssa.getVs, hv, prog, opSem, Ssa.setVs, Ssa.setDst]

theorem sim_isInteger {nx code s q l a} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isInteger l a)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_test1 (l := l) (mk := fun d a => prim [d] (.ttest 0) [a] none)
    (test := fun v => some (typeTest 0 v)) hR hc hs (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases h : Beam.readSrc s a with
    | none => rfl
    | some v => cases v <;> rfl
  · intro u b r h hu
    cases h
    exact step_typeTest hu

theorem sim_isAtom {nx code s q l a} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isAtom l a)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_test1 (l := l) (mk := fun d a => prim [d] (.ttest 1) [a] none)
    (test := fun v => some (typeTest 1 v)) hR hc hs (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases h : Beam.readSrc s a with
    | none => rfl
    | some v => cases v <;> rfl
  · intro u b r h hu
    cases h
    exact step_typeTest hu

theorem sim_isNil {nx code s q l a} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isNil l a)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_test1 (l := l) (mk := fun d a => prim [d] (.ttest 2) [a] none)
    (test := fun v => some (typeTest 2 v)) hR hc hs (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases h : Beam.readSrc s a with
    | none => rfl
    | some v => cases v <;> rfl
  · intro u b r h hu
    cases h
    exact step_typeTest hu

theorem sim_isTuple {nx code s q l a} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isTuple l a)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_test1 (l := l) (mk := fun d a => prim [d] (.ttest 3) [a] none)
    (test := fun v => some (typeTest 3 v)) hR hc hs (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases h : Beam.readSrc s a with
    | none => rfl
    | some v => cases v <;> rfl
  · intro u b r h hu
    cases h
    exact step_typeTest hu

theorem sim_isNonemptyList {nx code s q l a} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isNonemptyList l a)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_test1 (l := l) (mk := fun d a => prim [d] (.ttest 4) [a] none)
    (test := fun v => some (typeTest 4 v)) hR hc hs (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases h : Beam.readSrc s a with
    | none => rfl
    | some v => cases v <;> rfl
  · intro u b r h hu
    cases h
    exact step_typeTest hu

private def tupleArity (n : Nat) : Val → Option Bool
  | .tuple es => some (es.length == n)
  | _ => none

theorem sim_testArity {nx code s q l a n} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.testArity l a n)) (hs : srcOk nx a = true) : SimStep nx code s q := by
  refine sim_test1 (l := l) (mk := fun d a => prim [d] (.arity n) [a] none)
    (test := tupleArity n) hR hc hs (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases h : Beam.readSrc s a with
    | none => rfl
    | some v => cases v <;> rfl
  · intro u b r h hu
    cases u <;> simp [tupleArity] at h
    subst b
    simp [prim, Ssa.stepInstr, Ssa.getVs, hu, prog, opSem, Ssa.setVs, Ssa.setDst]

theorem sim_isEqExact {nx code s q l a b} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isEqExact l a b)) (hs : (srcOk nx a && srcOk nx b) = true) : SimStep nx code s q := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  refine sim_test2 (l := l) (neg := false) (mk := Ssa.Instr.cmpEq)
    (test := fun u v => some (valEqExact u v)) hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a <;> cases Beam.readSrc s b <;> simp <;> rfl
  · intro u v r q' h hu hv
    cases h
    simp [Ssa.stepInstr, hu, hv]

theorem sim_isNeExact {nx code s q l a b} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isNeExact l a b)) (hs : (srcOk nx a && srcOk nx b) = true) : SimStep nx code s q := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  refine sim_test2 (l := l) (neg := true) (mk := Ssa.Instr.cmpEq)
    (test := fun u v => some (valEqExact u v)) hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a <;> cases Beam.readSrc s b <;> simp <;> rfl
  · intro u v r q' h hu hv
    cases h
    simp [Ssa.stepInstr, hu, hv]

theorem sim_isLt {nx code s q l a b} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isLt l a b)) (hs : (srcOk nx a && srcOk nx b) = true) : SimStep nx code s q := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  refine sim_test2 (l := l) (neg := false) (mk := Ssa.Instr.cmpLt)
    (test := Beam.intLt) hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a <;> cases Beam.readSrc s b <;> simp <;> rfl
  · intro u v r q' h hu hv
    cases u <;> cases v <;> simp [Beam.intLt] at h
    subst r
    simp [Ssa.stepInstr, hu, hv]

theorem sim_isGe {nx code s q l a b} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isGe l a b)) (hs : (srcOk nx a && srcOk nx b) = true) : SimStep nx code s q := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  refine sim_test2 (l := l) (neg := true) (mk := Ssa.Instr.cmpLt)
    (test := Beam.intLt) hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) ?_ ?_
  · simp only [Beam.stepBeam, hc]
    cases Beam.readSrc s a <;> cases Beam.readSrc s b <;> simp <;> rfl
  · intro u v r q' h hu hv
    cases u <;> cases v <;> simp [Beam.intLt] at h
    subst r
    simp [Ssa.stepInstr, hu, hv]

end BeamcProofs.Sim.BeamToSsa
