/-
  Simulation of the conditional tests `is_eq_exact`, `is_ne_exact`, `is_lt`, `is_ge`,
  `is_integer`, `is_atom`, `is_nil`, `is_tuple`, `is_nonempty_list`: the boolean in
  `tmp 2` and a `Branch` to `pc+1` or to the failure block `aux1` (`jumpBlk` of the fail label).
-/
import BeamcProofs.Sim.BeamToSsa.StepJump

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem jumpTo_not_done {code : Beam.Code} {s : Beam.State} {l : Nat} {o : Outcome} :
    Beam.jumpTo code s l ≠ .done o := by
  unfold Beam.jumpTo
  split
  · simp
  · split <;> simp

theorem test_not_done {code : Beam.Code} {s : Beam.State} {l : Nat} {b : Bool} {o : Outcome} :
    Beam.test code s l b ≠ .done o := by
  unfold Beam.test
  split
  · simp
  · exact jumpTo_not_done

theorem testBlk_instrs (nx pc : Nat) (ins : List Ssa.Instr) (neg : Bool) :
    (testBlk nx pc ins neg).instrs = ins := by
  cases neg <;> rfl

/-- After the test's instructions (`tmp 2 = ofBool c`), the branch simulates
`test code s fl (c xor neg)`. -/
theorem sim_branch {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {f : Nat → Val}
    {ins : List Ssa.Instr} {neg c : Bool} {fl : Nat} (hfr : s.frames = []) (hfu : q.func = 1)
    (hbl : q.block = mainIdx s.pc) (hpc : s.pc < code.size)
    (hmain : mainBlk nx code s.pc = testBlk nx s.pc ins neg)
    (haux : aux1Blk nx code s.pc = jumpBlk nx code s.pc fl [])
    (hip : q.ip = ins.length) (hf1 : ∀ i < nx, q.env (rid nx s.pc i) = some (f i))
    (hf2 : ∀ i < nx, ∀ w, s.xs i = some w → w = f i)
    (hc : q.env (tmp nx s.pc 2) = some (Val.ofBool c)) (hrd : q.reds = s.reds)
    (hst : StackRel nx code s.conts q.stack) {ev : Option Beam.Event} {s' : Beam.State}
    (h : Beam.test code s fl (if neg then !c else c) = .next ev s') :
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q' := by
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (testBlk nx s.pc ins neg) := by
    rw [hfu, hbl, ← hmain]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have ht := step_term hb (by rw [testBlk_instrs]; exact hip)
  have hg := getVs_regs q.env nx s.pc f hf1
  -- the failure edge: enter `aux1` and take the BEAM jump
  have fail : Beam.jumpTo code s fl = .next ev s' →
      Ssa.stepSsa (prog nx code) q = .next none { q with block := aux1Idx s.pc, ip := 0 } →
      ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
        Rel nx code s' q' := by
    intro hj hs
    have hb2 : Ssa.blockOf (prog nx code) ({ q with block := aux1Idx s.pc, ip := 0 } : Ssa.State).func
        ({ q with block := aux1Idx s.pc, ip := 0 } : Ssa.State).block =
          some (jumpBlk nx code s.pc fl []) := by
      simp only [hfu, ← haux]; exact blockOf_aux1 nx code (Nat.le_of_lt hpc)
    obtain ⟨q', h1, h2⟩ := sim_jumpTo (q := { q with block := aux1Idx s.pc, ip := 0 }) hfr hfu hb2
      rfl hf1 hf2 hrd hst hj
    exact ⟨q', star_cons hs h1, h2⟩
  have hgo_aux : Ssa.gotoEdge (prog nx code) q (aux1Idx s.pc) [] =
      .next none { q with block := aux1Idx s.pc, ip := 0 } := by
    unfold Ssa.gotoEdge Ssa.enterBlock
    simp only [Ssa.getVs, hfu, blockOf_aux1 nx code (Nat.le_of_lt hpc), haux, jumpBlk_params,
      Ssa.setVs]
  -- the success edge
  have succ : (if neg then !c else c) = true → ev = none ∧ s' = { s with pc := s.pc + 1 } →
      ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
        Rel nx code s' q' := by
    intro hok ⟨hev, hs'⟩
    subst hev hs'
    obtain ⟨env', h1, h2⟩ := gotoEdge_main (code := code) (pc' := s.pc + 1) (q := q) hfu
      (by omega) hg
    have hs : Ssa.stepSsa (prog nx code) q = .next none { st q 0 env' with block := mainIdx (s.pc + 1) } := by
      rw [ht, ← h1]; cases neg <;> cases c <;> simp_all [testBlk, Ssa.stepTerm, Val.ofBool, atomTrue, atomFalse]
    exact ⟨_, star1 hs, rel_of f hfr hfu rfl rfl h2 hf2 hrd hst⟩
  unfold Beam.test at h
  by_cases hok : (if neg then !c else c) = true
  · rw [if_pos hok] at h
    simp only [Beam.StepRes.next.injEq] at h
    exact succ hok ⟨h.1.symm, h.2.symm⟩
  · rw [if_neg hok] at h
    have hs' : Ssa.stepSsa (prog nx code) q = .next none { q with block := aux1Idx s.pc, ip := 0 } := by
      rw [ht, ← hgo_aux]; cases neg <;> cases c <;> simp_all [testBlk, Ssa.stepTerm, Val.ofBool, atomTrue, atomFalse]
    exact fail h hs'

/-- Two-operand test: `[srcIns a, srcIns b, ins]` with `ins` defining `tmp 2 = ofBool c`. -/
theorem sim_test2 {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a b : Beam.Src} {fl : Nat} {neg c : Bool} {ins : Ssa.Instr} {va vb : Val}
    (hR : Rel nx code s q) (hpc : s.pc < code.size)
    (hmain : mainBlk nx code s.pc =
      testBlk nx s.pc [srcIns nx s.pc 0 a, srcIns nx s.pc 1 b, ins] neg)
    (haux : aux1Blk nx code s.pc = jumpBlk nx code s.pc fl [])
    (hsa : supSrc nx a = true) (hsb : supSrc nx b = true)
    (hva : Beam.readSrc s a = some va) (hvb : Beam.readSrc s b = some vb)
    (hins : ∀ q' : Ssa.State, q'.env (srcId nx s.pc 0 a) = some va →
      q'.env (srcId nx s.pc 1 b) = some vb →
      Ssa.stepInstr (prog nx code) q' ins = Ssa.setDst q' (tmp nx s.pc 2) (Val.ofBool c))
    {ev : Option Beam.Event} {s' : Beam.State}
    (h : Beam.test code s fl (if neg then !c else c) = .next ev s') :
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q' := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hb : Ssa.blockOf (prog nx code) q.func q.block =
      some (testBlk nx s.pc [srcIns nx s.pc 0 a, srcIns nx s.pc 1 b, ins] neg) := by
    rw [hfu, hbl, ← hmain]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have r2 := run_src2 (q := q) hb (by rw [hip, testBlk_instrs]; rfl)
    (by rw [hip, testBlk_instrs]; rfl)
  obtain ⟨e1, e2, e3⟩ := src2_vals (pc := s.pc) ⟨hf1, hf2⟩ hsa hsb hva hvb
  have s3 := step_set (q := st q (q.ip + 2) (srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env)))
    (d := tmp nx s.pc 2) (v := Val.ofBool c) hb (by simp [hip, testBlk_instrs]) (hins _ e1 e2)
  obtain ⟨q', h1, h2⟩ := sim_branch
    (q := st q (q.ip + 2 + 1)
      (Ssa.setV (srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env)) (tmp nx s.pc 2) (Val.ofBool c)))
    hfr hfu hbl hpc hmain haux (by simp [hip])
    (fun i hi => by simp only [st_env]; rw [setV_rid_tmp _ _ hi]; exact e3 i hi) hf2
    (setV_same _ _ _) hrd hst h
  exact ⟨q', by simpa using Star.trans r2 (star_cons s3 h1), h2⟩

/-- One-operand test: `[srcIns a, ins]` with `ins` defining `tmp 2 = ofBool c`. -/
theorem sim_test1 {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {fl : Nat} {c : Bool} {ins : Ssa.Instr} {va : Val}
    (hR : Rel nx code s q) (hpc : s.pc < code.size)
    (hmain : mainBlk nx code s.pc = testBlk nx s.pc [srcIns nx s.pc 0 a, ins] false)
    (haux : aux1Blk nx code s.pc = jumpBlk nx code s.pc fl [])
    (hsa : supSrc nx a = true) (hva : Beam.readSrc s a = some va)
    (hins : ∀ q' : Ssa.State, q'.env (srcId nx s.pc 0 a) = some va →
      Ssa.stepInstr (prog nx code) q' ins = Ssa.setDst q' (tmp nx s.pc 2) (Val.ofBool c))
    {ev : Option Beam.Event} {s' : Beam.State} (h : Beam.test code s fl c = .next ev s') :
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q' := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hb : Ssa.blockOf (prog nx code) q.func q.block =
      some (testBlk nx s.pc [srcIns nx s.pc 0 a, ins] false) := by
    rw [hfu, hbl, ← hmain]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have s1 := step_srcIns (q := q) hb (by rw [hip, testBlk_instrs]; rfl)
  have e1 : srcEnv nx s.pc 0 a q.env (srcId nx s.pc 0 a) = some va := srcEnv_val ⟨hf1, hf2⟩ hsa hva
  have s2 := step_set (q := st q (q.ip + 1) (srcEnv nx s.pc 0 a q.env))
    (d := tmp nx s.pc 2) (v := Val.ofBool c) hb (by simp [hip, testBlk_instrs]) (hins _ e1)
  obtain ⟨q', h1, h2⟩ := sim_branch
    (q := st q (q.ip + 1 + 1) (Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 2) (Val.ofBool c)))
    (neg := false) hfr hfu hbl hpc hmain haux (by simp [hip])
    (fun i hi => by
      simp only [st_env]; rw [setV_rid_tmp _ _ hi]; exact (srcEnv_rid _ _ _ _ _ hi).trans (hf1 i hi))
    hf2 (setV_same _ _ _) hrd hst (by simpa using h)
  exact ⟨q', star_cons s1 (star_cons s2 h1), h2⟩

theorem intLt_some {u v : Val} {r : Bool} (h : Beam.intLt u v = some r) :
    ∃ m n, u = .int m ∧ v = .int n ∧ r = decide (m < n) := by
  unfold Beam.intLt at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem sim_isEqExact {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a b : Beam.Src} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isEqExact fl a b))
    (hsup : supInstr nx (.isEqExact fl a b) = true) : SimStep nx code s q := by
  simp only [supInstr, Bool.and_eq_true] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some u =>
      cases hb : Beam.readSrc s b with
      | none => simp [ha, hb] at hstep
      | some v =>
        simp only [ha, hb] at hstep
        exact sim_test2 (fl := fl) (neg := false) (c := valEqExact u v)
          (ins := .cmpEq (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)) hR hpc
          (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup.1 hsup.2 ha hb
          (fun q' h1 h2 => by simp [Ssa.stepInstr, h1, h2]) (by simpa using hstep)
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · exact absurd h test_not_done
    · simp at h

theorem sim_isNeExact {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a b : Beam.Src} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isNeExact fl a b))
    (hsup : supInstr nx (.isNeExact fl a b) = true) : SimStep nx code s q := by
  simp only [supInstr, Bool.and_eq_true] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some u =>
      cases hb : Beam.readSrc s b with
      | none => simp [ha, hb] at hstep
      | some v =>
        simp only [ha, hb] at hstep
        exact sim_test2 (fl := fl) (neg := true) (c := valEqExact u v)
          (ins := .cmpEq (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)) hR hpc
          (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup.1 hsup.2 ha hb
          (fun q' h1 h2 => by simp [Ssa.stepInstr, h1, h2]) (by simpa using hstep)
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · exact absurd h test_not_done
    · simp at h

theorem sim_isLt {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a b : Beam.Src} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isLt fl a b))
    (hsup : supInstr nx (.isLt fl a b) = true) : SimStep nx code s q := by
  simp only [supInstr, Bool.and_eq_true] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some u =>
      cases hb : Beam.readSrc s b with
      | none => simp [ha, hb] at hstep
      | some v =>
        cases hl : Beam.intLt u v with
        | none => simp [ha, hb, hl] at hstep
        | some r =>
          simp only [ha, hb, hl] at hstep
          obtain ⟨m, n, rfl, rfl, rfl⟩ := intLt_some hl
          exact sim_test2 (fl := fl) (neg := false) (c := decide (m < n))
            (ins := .cmpLt (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)) hR hpc
            (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup.1 hsup.2 ha hb
            (fun q' h1 h2 => by simp [Ssa.stepInstr, h1, h2]) (by simpa using hstep)
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · split at h
      · exact absurd h test_not_done
      · simp at h
    · simp at h

theorem sim_isGe {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a b : Beam.Src} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isGe fl a b))
    (hsup : supInstr nx (.isGe fl a b) = true) : SimStep nx code s q := by
  simp only [supInstr, Bool.and_eq_true] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some u =>
      cases hb : Beam.readSrc s b with
      | none => simp [ha, hb] at hstep
      | some v =>
        cases hl : Beam.intLt u v with
        | none => simp [ha, hb, hl] at hstep
        | some r =>
          simp only [ha, hb, hl] at hstep
          obtain ⟨m, n, rfl, rfl, rfl⟩ := intLt_some hl
          exact sim_test2 (fl := fl) (neg := true) (c := decide (m < n))
            (ins := .cmpLt (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)) hR hpc
            (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup.1 hsup.2 ha hb
            (fun q' h1 h2 => by simp [Ssa.stepInstr, h1, h2]) (by simpa using hstep)
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · split at h
      · exact absurd h test_not_done
      · simp at h
    · simp at h

/-- The type tests through `Prim` op `k` with the boolean `t va`. -/
theorem sim_typeTest {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl k : Nat} {a : Beam.Src} {t : Val → Bool} (hR : Rel nx code s q) (hpc : s.pc < code.size)
    (hmain : mainBlk nx code s.pc =
      testBlk nx s.pc [srcIns nx s.pc 0 a, .prim [tmp nx s.pc 2] k [srcId nx s.pc 0 a] none] false)
    (haux : aux1Blk nx code s.pc = jumpBlk nx code s.pc fl [])
    (hsa : supSrc nx a = true) (hk : ∀ v, primSem k [v] = some (.ok [Val.ofBool (t v)]))
    {va : Val} (hva : Beam.readSrc s a = some va)
    {ev : Option Beam.Event} {s' : Beam.State} (h : Beam.test code s fl (t va) = .next ev s') :
    ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
      Rel nx code s' q' :=
  sim_test1 hR hpc hmain haux hsa hva
    (fun q' h1 => by simp [Ssa.stepInstr, Ssa.getVs, h1, prog, hk, Ssa.setVs, Ssa.setDst]) h

theorem sim_isInteger {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.isInteger fl a))
    (hsup : supInstr nx (.isInteger fl a) = true) : SimStep nx code s q := by
  simp only [supInstr] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      have h' : Beam.test code s fl (isIntV va) = .next ev s' := by
        cases va <;> simpa [ha, isIntV] using hstep
      exact sim_typeTest (fl := fl) (k := 3) (t := isIntV) hR hpc (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup
        (fun v => by simp [primSem]) ha h'
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> first | exact absurd h test_not_done | simp at h

theorem sim_isAtom {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.isAtom fl a))
    (hsup : supInstr nx (.isAtom fl a) = true) : SimStep nx code s q := by
  simp only [supInstr] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      have h' : Beam.test code s fl (isAtomV va) = .next ev s' := by
        cases va <;> simpa [ha, isAtomV] using hstep
      exact sim_typeTest (fl := fl) (k := 4) (t := isAtomV) hR hpc (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup
        (fun v => by simp [primSem]) ha h'
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> first | exact absurd h test_not_done | simp at h

theorem sim_isNil {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.isNil fl a))
    (hsup : supInstr nx (.isNil fl a) = true) : SimStep nx code s q := by
  simp only [supInstr] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      have h' : Beam.test code s fl (isNilV va) = .next ev s' := by
        cases va <;> simpa [ha, isNilV] using hstep
      exact sim_typeTest (fl := fl) (k := 5) (t := isNilV) hR hpc (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup
        (fun v => by simp [primSem]) ha h'
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> first | exact absurd h test_not_done | simp at h

theorem sim_isTuple {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a : Beam.Src} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.isTuple fl a))
    (hsup : supInstr nx (.isTuple fl a) = true) : SimStep nx code s q := by
  simp only [supInstr] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      simp only [ha] at hstep
      exact sim_typeTest (fl := fl) (k := 6) (t := Beam.isTupleVal) hR hpc (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup
        (fun v => by simp [primSem]) ha hstep
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> first | exact absurd h test_not_done | simp at h

theorem sim_isNonemptyList {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {fl : Nat} {a : Beam.Src} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.isNonemptyList fl a))
    (hsup : supInstr nx (.isNonemptyList fl a) = true) : SimStep nx code s q := by
  simp only [supInstr] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      have h' : Beam.test code s fl (isConsV va) = .next ev s' := by
        cases va <;> simpa [ha, isConsV] using hstep
      exact sim_typeTest (fl := fl) (k := 7) (t := isConsV) hR hpc (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) hsup
        (fun v => by simp [primSem]) ha h'
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> first | exact absurd h test_not_done | simp at h

end BeamcProofs.Sim.BeamToSsa
