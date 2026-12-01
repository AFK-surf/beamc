/-
  Simulation of `call`, `call_only` and `return`: `CallDirect` / `TailCallDirect` of
  function 1, whose entry block charges the call's reduction (`RedsCheck 1`, matching BEAM's
  `takeRed`) and dispatches on the target pc; `Return` of all registers into the caller's
  `rets` (or `x0` out of the root activation).
-/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem setVs_append (env : Ssa.Env) :
    ∀ (xs : List Nat) (vs : List Val) (ys : List Nat) (ws : List Val), xs.length = vs.length →
      Ssa.setVs env (xs ++ ys) (vs ++ ws) = (Ssa.setVs env xs vs).bind (fun e => Ssa.setVs e ys ws)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, v :: vs, ys, ws, h => by
    simp only [List.cons_append, Ssa.setVs]
    exact setVs_append _ xs vs ys ws (by simpa using h)

theorem find_range_eq (n t : Nat) (ht : t < n) :
    (List.range n).find? (fun c : Nat => c == t) = some t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases h : t < n
    · rw [ih h]; rfl
    · have htn : t = n := by omega
      subst htn
      have : (List.range t).find? (fun c : Nat => c == t) = none := by
        rw [List.find?_eq_none]; intro c hc; simp at hc ⊢; omega
      rw [this]; simp

theorem dispatch_find (nx : Nat) (code : Beam.Code) {t : Nat} (ht : t < code.size) :
    ((List.range code.size).map fun (c : Nat) =>
        (Ssa.SwitchKey.small (c : Int), mainIdx c, regs nx (entryPc code))).find?
      (fun c => valEqExact c.1.toVal (.int (t : Int))) =
    some (Ssa.SwitchKey.small (t : Int), mainIdx t, regs nx (entryPc code)) := by
  rw [List.find?_map]
  have : ((fun c : Ssa.SwitchKey × Nat × List Nat => valEqExact c.1.toVal (.int (t : Int))) ∘
      fun (c : Nat) => (Ssa.SwitchKey.small (c : Int), mainIdx c, regs nx (entryPc code))) =
      fun c : Nat => c == t := by
    funext c
    have hi : ((c : Int) = (t : Int)) ↔ c = t := Int.ofNat_inj
    by_cases h : c = t <;> simp [Ssa.SwitchKey.toVal, valEqExact, h, hi]
  rw [this, find_range_eq _ _ ht]
  rfl

theorem step_reds1 (p : Ssa.Program) (q : Ssa.State) :
    Ssa.stepInstr p q (.redsCheck 1) =
      if q.reds < 1 then .next (some .yield) { q with reds := 4000 - 1, ip := q.ip + 1 }
      else .next none { q with reds := q.reds - 1, ip := q.ip + 1 } := rfl

/-- The entry block of function 1: charge one reduction (like BEAM's `takeRed`), then jump to
the main block of the target pc. -/
theorem dispatch_sim {nx : Nat} {code : Beam.Code} {qD : Ssa.State} {f : Nat → Val} {t : Nat}
    (hfu : qD.func = 1) (hbl : qD.block = 0) (hip : qD.ip = 0)
    (henv : ∀ i < nx, qD.env (rid nx (entryPc code) i) = some (f i))
    (ht : qD.env (tmp nx (entryPc code) 0) = some (.int (t : Int))) (htl : t < code.size) :
    ∃ q', Star (ssaLTS (prog nx code)) qD
        (((Beam.takeRed qD.reds).1.map fun _ => Obs.yield).toList) q' ∧
      q'.func = 1 ∧ q'.block = mainIdx t ∧ q'.ip = 0 ∧
      (∀ i < nx, q'.env (rid nx t i) = some (f i)) ∧ q'.reds = (Beam.takeRed qD.reds).2 ∧
      q'.stack = qD.stack := by
  have hb : Ssa.blockOf (prog nx code) qD.func qD.block = some (dispatchBlk nx code) := by
    rw [hfu, hbl]; exact blockOf_dispatch nx code
  have hg := getVs_regs qD.env nx (entryPc code) f henv
  -- the switch, from any state of the entry block at its terminator
  have sw : ∀ qR : Ssa.State, qR.func = 1 → qR.block = 0 → qR.ip = 1 → qR.env = qD.env →
      ∃ env', Ssa.stepSsa (prog nx code) qR =
          .next none { st qR 0 env' with block := mainIdx t } ∧
        ∀ i < nx, env' (rid nx t i) = some (f i) := by
    intro qR h1 h2 h3 h4
    have hbR : Ssa.blockOf (prog nx code) qR.func qR.block = some (dispatchBlk nx code) := by
      rw [h1, h2]; exact blockOf_dispatch nx code
    obtain ⟨env', g1, g2⟩ := gotoEdge_main (code := code) (q := qR) (pc' := t) h1
      (Nat.le_of_lt htl) (by rw [h4]; exact hg)
    refine ⟨env', ?_, g2⟩
    rw [step_term hbR (by rw [h3]; rfl)]
    simp only [dispatchBlk, Ssa.stepTerm, h4, ht, dispatch_find nx code htl]
    exact g1
  have s1 := step_instr (q := qD) hb (by rw [hip]; rfl)
  rw [step_reds1] at s1
  by_cases hr0 : qD.reds = 0
  · have : qD.reds < 1 := by omega
    simp only [this, ↓reduceIte] at s1
    obtain ⟨env', h1, h2⟩ := sw { qD with reds := 4000 - 1, ip := qD.ip + 1 } hfu hbl
      (by simp [hip]) rfl
    refine ⟨{ st { qD with reds := 4000 - 1, ip := qD.ip + 1 } 0 env' with block := mainIdx t },
      ?_, hfu, rfl, rfl, h2, ?_, rfl⟩
    · have := star_ev s1 (star1 h1)
      simpa [obs, Beam.takeRed, hr0] using this
    · simp [st, Beam.takeRed, hr0, Beam.contextReds]
  · have : ¬ qD.reds < 1 := by omega
    simp only [this, ↓reduceIte] at s1
    obtain ⟨env', h1, h2⟩ := sw { qD with reds := qD.reds - 1, ip := qD.ip + 1 } hfu hbl
      (by simp [hip]) rfl
    refine ⟨{ st { qD with reds := qD.reds - 1, ip := qD.ip + 1 } 0 env' with block := mainIdx t },
      ?_, hfu, rfl, rfl, h2, ?_, rfl⟩
    · have := star_cons s1 (star1 h1)
      simpa [obs, Beam.takeRed, hr0] using this
    · simp [st, Beam.takeRed, hr0]

/-- Entering function 1 with the registers `f` and the target pc `t`. -/
theorem enter_body {nx : Nat} {code : Beam.Code} {env : Ssa.Env} {f : Nat → Val} {t : Nat} :
    ∃ envD, Ssa.setVs env (dispatchBlk nx code).params
        ((List.range nx).map f ++ [.int (t : Int)]) = some envD ∧
      (∀ i < nx, envD (rid nx (entryPc code) i) = some (f i)) ∧
      envD (tmp nx (entryPc code) 0) = some (.int (t : Int)) := by
  obtain ⟨envA, h1, h2⟩ := setVs_regs env nx (entryPc code) f
  refine ⟨Ssa.setV envA (tmp nx (entryPc code) 0) (.int (t : Int)), ?_, ?_, setV_same _ _ _⟩
  · simp only [dispatchBlk]
    rw [setVs_append _ _ _ _ _ (by simp [regs]), h1]
    rfl
  · intro i hi; rw [setV_rid_tmp _ _ hi]; exact h2 i hi

theorem getVs_call_args {nx pc t : Nat} {env : Ssa.Env} {f : Nat → Val}
    (hf : ∀ i < nx, env (rid nx pc i) = some (f i)) :
    Ssa.getVs (Ssa.setV env (tmp nx pc 0) (.int (t : Int))) (regs nx pc ++ [tmp nx pc 0]) =
      some ((List.range nx).map f ++ [.int (t : Int)]) :=
  getVs_append _ _ _ _ _
    (getVs_regs _ nx pc f (fun i hi => by rw [setV_rid_tmp _ _ hi]; exact hf i hi))
    (by simp [Ssa.getVs, setV_same])

theorem sim_call {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {ar l : Nat}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some (.call ar l)) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases hl : Beam.findLabel code l with
    | none => simp [hl] at hstep
    | some t =>
      have htl := findLabel_lt hl
      cases htr : Beam.takeRed s.reds with
      | mk ev0 r0 =>
        simp only [hl, htr, Beam.StepRes.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
          rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
        have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc, [.constSmall (tmp nx s.pc 0) t,
            .callDirect (rets nx s.pc) 1 (regs nx s.pc ++ [tmp nx s.pc 0]) none],
            .jump (mainIdx (s.pc + 1)) (rets nx s.pc)⟩ := by
          simp [mainBlk, hc, hl]
        rw [hblk] at hb
        let env1 := Ssa.setV q.env (tmp nx s.pc 0) (.int (t : Int))
        have s1 := step_set (q := q) (d := tmp nx s.pc 0) (v := .int (t : Int))
          (ins := .constSmall (tmp nx s.pc 0) t) hb (by rw [hip]; rfl) rfl
        obtain ⟨envD, he1, he2, he3⟩ := enter_body (nx := nx) (code := code)
          (env := fun _ => none) (f := f) (t := t)
        let fr : Ssa.Frame := ⟨q.func, q.block, q.ip + 1 + 1, env1, rets nx s.pc, none⟩
        let qD : Ssa.State := ⟨1, 0, 0, envD, fr :: q.stack, q.reds⟩
        have s2 : Ssa.stepSsa (prog nx code) (st q (q.ip + 1) env1) = .next none qD := by
          rw [step_instr (q := st q (q.ip + 1) env1) hb (by simp [hip]; rfl)]
          simp only [Ssa.stepInstr, st_env, env1, getVs_call_args hf1, blockOf_dispatch, he1]
          rfl
        obtain ⟨q', h1, h2, h3, h4, h5, h6, h7⟩ := dispatch_sim (code := code) (qD := qD)
          (f := f) (t := t) rfl rfl rfl he2 he3 htl
        have e : Beam.takeRed qD.reds = (ev0, r0) := by
          show Beam.takeRed q.reds = _; rw [hrd, htr]
        rw [e] at h1 h6
        refine ⟨q', star_cons s1 (star_cons s2 h1), ?_⟩
        refine rel_of f hfr h2 h3 h4 h5 hf2 h6 ?_
        rw [h7]
        exact StackRel.call _ _ _ _ s.pc ar l t rfl hc hl hfu hbl (by simp [fr, hip]) rfl rfl hst
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · simp at h
    · cases h

theorem sim_callOnly {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {ar l : Nat}
    (hR : Rel nx code s q) (hc : code[s.pc]? = some (.callOnly ar l)) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases hl : Beam.findLabel code l with
    | none => simp [hl] at hstep
    | some t =>
      have htl := findLabel_lt hl
      cases htr : Beam.takeRed s.reds with
      | mk ev0 r0 =>
        simp only [hl, htr, Beam.StepRes.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
          rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
        have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc, [.constSmall (tmp nx s.pc 0) t],
            .tailCallDirect 1 (regs nx s.pc ++ [tmp nx s.pc 0])⟩ := by
          simp [mainBlk, hc, hl]
        rw [hblk] at hb
        let env1 := Ssa.setV q.env (tmp nx s.pc 0) (.int (t : Int))
        have s1 := step_set (q := q) (d := tmp nx s.pc 0) (v := .int (t : Int))
          (ins := .constSmall (tmp nx s.pc 0) t) hb (by rw [hip]; rfl) rfl
        obtain ⟨envD, he1, he2, he3⟩ := enter_body (nx := nx) (code := code)
          (env := fun _ => none) (f := f) (t := t)
        let qD : Ssa.State := ⟨1, 0, 0, envD, q.stack, q.reds⟩
        have s2 : Ssa.stepSsa (prog nx code) (st q (q.ip + 1) env1) = .next none qD := by
          rw [step_term (q := st q (q.ip + 1) env1) hb (by simp [hip])]
          simp only [Ssa.stepTerm, st_env, env1, getVs_call_args hf1, blockOf_dispatch, he1]
          rfl
        obtain ⟨q', h1, h2, h3, h4, h5, h6, h7⟩ := dispatch_sim (code := code) (qD := qD)
          (f := f) (t := t) rfl rfl rfl he2 he3 htl
        have e : Beam.takeRed qD.reds = (ev0, r0) := by
          show Beam.takeRed q.reds = _; rw [hrd, htr]
        rw [e] at h1 h6
        refine ⟨q', star_cons s1 (star_cons s2 h1), ?_⟩
        exact rel_of f hfr h2 h3 h4 h5 hf2 h6 (by rw [h7]; exact hst)
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · simp at h
    · cases h

theorem sim_ret {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    (hnx : 0 < nx) (hR : Rel nx code s q) (hc : code[s.pc]? = some .ret) :
    SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc, [], .ret (regs nx s.pc)⟩ := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  have ht := step_term hb (by simp [hip])
  have hg := getVs_regs q.env nx s.pc f hf1
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases hcs : s.conts with
    | nil => rw [hcs] at hstep; simp only at hstep; split at hstep <;> cases hstep
    | cons c cs =>
      rw [hcs] at hstep hst
      simp only [Beam.StepRes.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      generalize hqs : q.stack = stk at hst
      cases hst with
      | call _ _ fr frs p ar l t hcp hcode hl hff hfb hfi hfd hfe hrest =>
        obtain ⟨env1, hs1, hv1⟩ := setVs_map fr.env (fun i => rid nx p (nx + 4 + i)) f
          (List.range nx) List.nodup_range (fun a _ b _ h => by simpa [rid] using h)
        have s1 : Ssa.stepSsa (prog nx code) q =
            .next none ⟨1, mainIdx p, 2, env1, frs, q.reds⟩ := by
          rw [ht]
          simp only [Ssa.stepTerm, hg, hqs, hfd]
          simp only [rets] at hs1 ⊢
          rw [hs1, hff, hfb, hfi]
        have hpl := findLabel_lt hl
        have hpp := pc_lt_of_get hcode
        have hbp : Ssa.blockOf (prog nx code) 1 (mainIdx p) = some (mainBlk nx code p) :=
          blockOf_main nx code (Nat.le_of_lt hpp)
        have hblkp : mainBlk nx code p = ⟨regs nx p, [.constSmall (tmp nx p 0) t,
            .callDirect (rets nx p) 1 (regs nx p ++ [tmp nx p 0]) none],
            .jump (mainIdx (p + 1)) (rets nx p)⟩ := by
          simp [mainBlk, hcode, hl]
        rw [hblkp] at hbp
        obtain ⟨env', h1, h2⟩ := jump_main (q := ⟨1, mainIdx p, 2, env1, frs, q.reds⟩) (g := f)
          hbp rfl rfl rfl (by omega)
          (getVs_map env1 (fun i => rid nx p (nx + 4 + i)) f _
            (fun i hi => hv1 i hi))
        refine ⟨_, star_cons s1 (star1 h1), ?_⟩
        refine rel_of f hfr rfl (by simp [hcp]) rfl (by simpa [hcp] using h2) hf2 hrd hrest
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    cases hcs : s.conts with
    | cons c cs => rw [hcs] at h; cases h
    | nil =>
      rw [hcs] at h hst
      simp only at h
      cases hx : s.xs 0 with
      | none => rw [hx] at h; cases h
      | some v =>
        rw [hx] at h
        cases h
        generalize hqs : q.stack = stk at hst
        cases hst with
        | root fr hff hfb hfi hfd hfe =>
          obtain ⟨env1, hs1, hv1⟩ := setVs_map fr.env id f (List.range nx) List.nodup_range
            (fun a _ b _ h => h)
          have s1 : Ssa.stepSsa (prog nx code) q = .next none ⟨0, 0, 1, env1, [], q.reds⟩ := by
            rw [ht]
            simp only [Ssa.stepTerm, hg, hqs, hfd]
            rw [List.map_id] at hs1
            rw [hs1, hff, hfb, hfi]
          refine ⟨_, star1 s1, ?_⟩
          have hv0 : env1 0 = some (f 0) := hv1 0 (List.mem_range.mpr hnx)
          rw [step_term (blk := rootBlk nx) (blockOf_root nx code) rfl]
          simp only [rootBlk, Ssa.stepTerm, Ssa.getVs, hv0]
          rw [hf2 0 hnx v hx]
          rfl

end BeamcProofs.Sim.BeamToSsa
