/- Fixnum arithmetic, the big-integer slow path, and guard failure or badarith. -/
import BeamcProofs.Sim.BeamToSsa.StepJump
import BeamcProofs.Sim.BeamToSsa.StepRaise

namespace BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS)

private def bothInt (u v : Val) : Prop := ∃ a b, u = .int a ∧ v = .int b

private theorem ssa_arith_nonint {p : Ssa.Program} {q : Ssa.State} {d a b fallback : Nat}
    {op : Int → Int → Int} {u v : Val} (hu : q.env a = some u) (hv : q.env b = some v)
    (hn : ¬ bothInt u v) : Ssa.arith p q d a b (some fallback) op = Ssa.enterBlock p q fallback [] := by
  unfold Ssa.arith
  rw [hu, hv]
  split
  · rename_i m n hm hn'
    simp only [Option.some.injEq] at hm hn'
    exact absurd ⟨m, n, hm, hn'⟩ hn
  · rfl
  · rename_i h; exact (h _ _ rfl rfl).elim

private theorem beam_arith_nonint {code : Beam.Code} {s : Beam.State} {l : Nat} {a b : Beam.Src}
    {d : Beam.Reg} {op : Int → Int → Int} {u v : Val} (hu : Beam.readSrc s a = some u)
    (hv : Beam.readSrc s b = some v) (hn : ¬ bothInt u v) :
    Beam.arith code s l a b d op = Beam.arithFail code s l := by
  unfold Beam.arith
  rw [hu, hv]
  split
  · rename_i m n hm hn'
    simp only [Option.some.injEq] at hm hn'
    exact absurd ⟨m, n, hm, hn'⟩ hn
  · rfl
  · rename_i h; exact (h _ _ rfl rfl).elim

private theorem sim_arithFail {nx code s q l} (hnx : 3 ≤ nx) (hp : s.pc < code.size)
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some (arithFailBlk nx code s.pc l))
    (hrInfo : l = 0 → raiseInfo nx code s.pc = some (.error, tmp nx s.pc 6))
    (hf : q.func = 1) (hi : q.ip = 0) (hh : Holds nx q.env (svOf nx s.pc) s.xs s.frames)
    (hr : q.reds = s.reds) (hs : StackRel nx code s.conts q.stack) :
    SimResult nx code q (Beam.arithFail code s l) := by
  by_cases hl : l = 0
  · simp only [Beam.arithFail, hl, ite_true]
    simp only [arithFailBlk, hl, ite_true] at hb
    let d := tmp nx s.pc 6
    let q1 := st q (q.ip + 1) (Ssa.setV q.env d (.atom atomBadarith))
    have h1 : Ssa.stepSsa (prog nx code) q = .next none q1 :=
      step_set (ins := .constAtom d atomBadarith) hb (by simp [hi, d]) rfl
    have hh' := hh.setV (d := d) (.atom atomBadarith)
      (fun i hi => by simp only [svOf, d]; ids) (by simp only [svOf, d]; ids)
    exact (sim_enterRaise (q := q1) (r := d) hnx hp (hrInfo hl)
      (fun k hk hk' => by dsimp [d]; ids) hb (by simp [q1, hi]) rfl hf hh'
      (setV_same _ _ _) hr hs).silent h1
  · simp only [Beam.arithFail, hl, ite_false]
    simp only [arithFailBlk, hl, ite_false] at hb
    exact sim_jumpTo hb hi hf hh hr hs

private theorem arithFail_params (nx : Nat) (code : Beam.Code) (pc l : Nat) :
    (arithFailBlk nx code pc l).params = [] := by
  unfold arithFailBlk
  split
  · rfl
  · exact jumpBlk_params nx code pc l []

private theorem sim_arith {nx code s q ins l a b d k}
    {mk : Nat → Nat → Nat → Option Nat → Ssa.Instr} {op : Int → Int → Int}
    (hnx : 3 ≤ nx) (hR : Rel nx code s q) (hc : code[s.pc]? = some ins)
    (ha : srcOk nx a = true) (hb : srcOk nx b = true)
    (hat : srcAt code s.pc 0 = some a) (hbt : srcAt code s.pc 1 = some b)
    (hmain : mainBlk nx code s.pc = arithMain nx s.pc a b d mk)
    (hslow : auxBlk nx code s.pc 0 = arithSlow nx s.pc a b d k)
    (hfail : auxBlk nx code s.pc 1 = arithFailBlk nx code s.pc l)
    (hraise : l = 0 → raiseInfo nx code s.pc = some (.error, tmp nx s.pc 6))
    (hbeam : Beam.stepBeam code s = Beam.arith code s l a b d op)
    (hfast : ∀ (q' : Ssa.State) dst a b ov,
      Ssa.stepInstr (prog nx code) q' (mk dst a b ov) = Ssa.arith (prog nx code) q' dst a b ov op)
    (hbig : ∀ m n, opSem code (.big k) [.int m, .int n] = some (.ok [.int (op m n)]))
    (hbad : ∀ u v, ¬ bothInt u v → opSem code (.big k) [u, v] = none) : SimStep nx code s q := by
  unfold SimStep
  rw [hbeam]
  cases hu : Beam.readSrc s a with
  | none => simp [Beam.arith, hu]; exact SimResult.stuck
  | some u =>
    cases hv : Beam.readSrc s b with
    | none => simp [Beam.arith, hu, hv]; exact SimResult.stuck
    | some v =>
      let pc := s.pc
      let av := srcId nx pc 0 a
      let bv := srcId nx pc 1 b
      let dst := tmp nx pc 2
      have hp := pc_lt_of_get hc
      have hb0 := rel_block hR hc
      rw [hmain] at hb0
      let q2 := st q (q.ip + 1 + 1) (srcEnv nx pc 1 b v (srcEnv nx pc 0 a u q.env))
      have hread : Star (ssaLTS (prog nx code)) q [] q2 ∧
          q2.env av = some u ∧ q2.env bv = some v ∧ Holds nx q2.env (svOf nx pc) s.xs s.frames :=
        step_src2 hb0 (by simp [hR.ip, arithMain, pc]) (by simp [hR.ip, arithMain, pc])
          hat hbt ha hb hu hv (rel_holds hR)
      obtain ⟨hpre, hra, hrb, hh⟩ := hread
      apply SimResult.pre hpre
      have hmainStep := step_instr (q := q2) (ins := mk dst av bv (some (auxIdx pc 0))) hb0
        (by simp [q2, hR.ip, arithMain, pc, dst, av, bv])
      rw [hfast] at hmainStep
      let qs := { q2 with block := auxIdx pc 0, ip := 0 }
      have hbs : Ssa.blockOf (prog nx code) qs.func qs.block = some (arithSlow nx pc a b d k) := by
        rw [show qs.func = 1 from hR.func, show qs.block = auxIdx pc 0 from rfl,
          blockOf_aux nx code (Nat.le_of_lt hp) (by decide), hslow]
      have hgoto : Ssa.enterBlock (prog nx code) q2 (auxIdx pc 0) [] = .next none qs := by
        simp [Ssa.enterBlock, show Ssa.blockOf (prog nx code) q2.func (auxIdx pc 0) =
          some (arithSlow nx pc a b d k) from hbs, arithSlow, Ssa.setVs, qs]
      by_cases hn : bothInt u v
      · obtain ⟨m, n, rfl, rfl⟩ := hn
        rw [Beam.arith, hu, hv]
        let result := Val.int (op m n)
        by_cases hfix : Ssa.fixnum? (op m n) = true
        · let q3 := st q2 (q2.ip + 1) (Ssa.setV q2.env dst result)
          have h3 : Ssa.stepSsa (prog nx code) q2 = .next none q3 := by
            rw [hmainStep]
            simp [Ssa.arith, hra, hrb, hfix, q3, st, result]
          have hh' := hh.setV (d := dst) result (fun i hi => by simp only [svOf, dst]; ids)
            (by simp only [svOf, dst]; ids)
          have hwrite := sim_writeNext (q := q3) (s := s) hb0
            (by simp [q3, q2, hR.ip, arithMain, pc, dst]) (by simp [q3, q2, hR.ip, arithMain])
            rfl hR.func hp hh' (setV_same _ _ _) hR.reds hR.stack
          exact hwrite.silent h3
        · have h3 : Ssa.stepSsa (prog nx code) q2 = .next none qs := by
            rw [hmainStep]
            simpa [Ssa.arith, hra, hrb, hfix] using hgoto
          let qs1 := st qs (qs.ip + 1) (Ssa.setV qs.env dst result)
          have hs1 : Ssa.stepSsa (prog nx code) qs = .next none qs1 :=
            step_prim1 (op := (Op.big k).code) (args := [av, bv]) (fl := some (auxIdx pc 1))
              (vs := [.int m, .int n]) hbs (by rfl) (by simp [Ssa.getVs, show qs.env av = _ from hra,
                show qs.env bv = _ from hrb]) (by simpa [prog, result] using hbig m n)
          have hh' := hh.setV (d := dst) result (fun i hi => by simp only [svOf, dst]; ids)
            (by simp only [svOf, dst]; ids)
          have hwrite := sim_writeNext (q := qs1) (s := s) hbs (by rfl) (by rfl) rfl hR.func hp hh'
            (setV_same _ _ _) hR.reds hR.stack
          exact hwrite.silent hs1 |>.silent h3
      · rw [beam_arith_nonint hu hv hn]
        have h3 : Ssa.stepSsa (prog nx code) q2 = .next none qs := by
          rw [hmainStep, ssa_arith_nonint hra hrb hn]
          exact hgoto
        let qf := { qs with block := auxIdx pc 1, ip := 0 }
        have hbf : Ssa.blockOf (prog nx code) qs.func (auxIdx pc 1) = some (arithFailBlk nx code pc l) := by
          rw [show qs.func = 1 from hR.func, blockOf_aux nx code (Nat.le_of_lt hp) (by decide), hfail]
        have hslowStep : Ssa.stepSsa (prog nx code) qs = .next none qf := by
          rw [step_instr (ins := prim [dst] (.big k) [av, bv] (some (auxIdx pc 1))) hbs rfl]
          have he1 : qs.env av = some u := hra
          have he2 : qs.env bv = some v := hrb
          have hprim : (prog nx code).primSem (Op.big k).code [u, v] = none := by
            simpa [prog] using hbad u v hn
          have hargs : Ssa.getVs qs.env [av, bv] = some [u, v] := by simp [Ssa.getVs, he1, he2]
          simp only [prim, Ssa.stepInstr, hargs, hprim]
          exact goto_empty (q := qs) hbf (arithFail_params nx code pc l)
        exact (sim_arithFail (q := qf) hnx hp hbf hraise hR.func rfl hh hR.reds hR.stack).silent hslowStep |>.silent h3

theorem sim_add {nx code s q l a b d} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.add l a b d)) (ha : srcOk nx a = true) (hb : srcOk nx b = true) :
    SimStep nx code s q := by
  refine sim_arith (l := l) (d := d) (k := 0) (mk := Ssa.Instr.add) (op := (· + ·))
    hnx hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) (by simp [auxBlk, hc])
    (fun h => by simp [raiseInfo, hc, h]) (by simp [Beam.stepBeam, hc])
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_
  intro u v h
  cases u <;> cases v <;> try rfl
  exact (h ⟨_, _, rfl, rfl⟩).elim

theorem sim_sub {nx code s q l a b d} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.sub l a b d)) (ha : srcOk nx a = true) (hb : srcOk nx b = true) :
    SimStep nx code s q := by
  refine sim_arith (l := l) (d := d) (k := 1) (mk := Ssa.Instr.sub) (op := (· - ·))
    hnx hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) (by simp [auxBlk, hc])
    (fun h => by simp [raiseInfo, hc, h]) (by simp [Beam.stepBeam, hc])
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_
  intro u v h
  cases u <;> cases v <;> try rfl
  exact (h ⟨_, _, rfl, rfl⟩).elim

theorem sim_mul {nx code s q l a b d} (hnx : 3 ≤ nx) (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.mul l a b d)) (ha : srcOk nx a = true) (hb : srcOk nx b = true) :
    SimStep nx code s q := by
  refine sim_arith (l := l) (d := d) (k := 2) (mk := Ssa.Instr.mul) (op := (· * ·))
    hnx hR hc ha hb (by simp [srcAt, hc]) (by simp [srcAt, hc])
    (by simp [mainBlk, hc]) (by simp [auxBlk, hc]) (by simp [auxBlk, hc])
    (fun h => by simp [raiseInfo, hc, h]) (by simp [Beam.stepBeam, hc])
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_
  intro u v h
  cases u <;> cases v <;> try rfl
  exact (h ⟨_, _, rfl, rfl⟩).elim

end BeamcProofs.Sim.BeamToSsa
