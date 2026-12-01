/-
  Simulation of the data instructions: `get_tuple_element`, `put_tuple2`, `get_list`,
  `get_hd`, `get_tl`, `put_list`.
-/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-- `get_tuple_element`. -/
theorem sim_getTupleElement {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {i d : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getTupleElement a i (.x d)))
    (hsup : supInstr nx (.getTupleElement a i (.x d)) = true) : SimStep nx code s q := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  obtain ⟨hs, hd⟩ := hsup
  have hpc := pc_lt_of_get hc
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc,
      [srcIns nx s.pc 0 a, .tupleGet (tmp nx s.pc 2) (srcId nx s.pc 0 a) i],
      .jump (mainIdx (s.pc + 1)) (regsWith nx s.pc d (tmp nx s.pc 2))⟩ := by
    simp [mainBlk, hc]
  rw [hblk] at hb
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      cases va with
      | tuple es =>
        cases hv : es[i]? with
        | none => simp [ha, hv] at hstep
        | some v =>
          simp only [ha, hv, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
          have v1 : srcEnv nx s.pc 0 a q.env (srcId nx s.pc 0 a) = some (.tuple es) :=
            srcEnv_val ⟨hf1, hf2⟩ hs ha
          have s2 := step_set (q := st q (q.ip + 1) (srcEnv nx s.pc 0 a q.env))
            (d := tmp nx s.pc 2) (v := v) hb
            (by simp only [st_ip, hip]; rfl) (by simp [Ssa.stepInstr, v1, hv])
          obtain ⟨env', h1, h2⟩ := jump_main
            (q := st q (q.ip + 1 + 1) (Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 2) v))
            (g := fun j => if j = d then v else f j) hb (by simp [hip]) rfl hfu (by omega)
            (getVs_regsWith (fun j hj => by
              simp only [st_env]
              rw [setV_rid_tmp _ _ hj]
              exact (srcEnv_rid _ _ _ _ _ hj).trans (hf1 j hj)) (setV_same _ _ _))
          exact ⟨_, star_cons s1 (star_cons s2 (star1 h1)),
            rel_of _ hfr hfu rfl rfl h2 (setX_agree hf2) hrd hst⟩
      | _ => simp [ha] at hstep
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · split at h <;> simp [Beam.writeReg] at h
    · simp at h

/-- Generic one-operand data instruction: `[srcIns a, ins]; jump (pc+1) (x_d := tmp 2)` where
`ins` defines `tmp 2 := v` from the operand value `va`. -/
theorem sim_src_set {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {d : Nat} {ins : Ssa.Instr} {va v : Val} (hR : Rel nx code s q)
    (hpc : s.pc < code.size)
    (hblk : mainBlk nx code s.pc = ⟨regs nx s.pc, [srcIns nx s.pc 0 a, ins],
      .jump (mainIdx (s.pc + 1)) (regsWith nx s.pc d (tmp nx s.pc 2))⟩)
    (hs : supSrc nx a = true) (hd : d < nx) (ha : Beam.readSrc s a = some va)
    (hins : ∀ q' : Ssa.State, q'.env (srcId nx s.pc 0 a) = some va →
      Ssa.stepInstr (prog nx code) q' ins = Ssa.setDst q' (tmp nx s.pc 2) v) :
    ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧
      Rel nx code { s with xs := Beam.setX s.xs d v, pc := s.pc + 1 } q' := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
    rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  rw [hblk] at hb
  have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
  have v1 : srcEnv nx s.pc 0 a q.env (srcId nx s.pc 0 a) = some va := srcEnv_val ⟨hf1, hf2⟩ hs ha
  have s2 := step_set (q := st q (q.ip + 1) (srcEnv nx s.pc 0 a q.env))
    (d := tmp nx s.pc 2) (v := v) hb (by simp only [st_ip, hip]; rfl) (hins _ v1)
  obtain ⟨env', h1, h2⟩ := jump_main
    (q := st q (q.ip + 1 + 1) (Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 2) v))
    (g := fun j => if j = d then v else f j) hb (by simp [hip]) rfl hfu (by omega)
    (getVs_regsWith (fun j hj => by
      simp only [st_env]
      rw [setV_rid_tmp _ _ hj]
      exact (srcEnv_rid _ _ _ _ _ hj).trans (hf1 j hj)) (setV_same _ _ _))
  exact ⟨_, star_cons s1 (star_cons s2 (star1 h1)),
    rel_of _ hfr hfu rfl rfl h2 (setX_agree hf2) hrd hst⟩

theorem sim_getHd {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {d : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getHd a (.x d)))
    (hsup : supInstr nx (.getHd a (.x d)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      cases va with
      | cons hv tv =>
        simp only [ha, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact sim_src_set (ins := .consHead (tmp nx s.pc 2) (srcId nx s.pc 0 a)) hR hpc (by simp [mainBlk, hc]) hsup.1 hsup.2 ha
          (fun q' h => by simp [Ssa.stepInstr, h])
      | _ => simp [ha] at hstep
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> simp [Beam.writeReg] at h

theorem sim_getTl {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {d : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getTl a (.x d)))
    (hsup : supInstr nx (.getTl a (.x d)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      cases va with
      | cons hv tv =>
        simp only [ha, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact sim_src_set (ins := .consTail (tmp nx s.pc 2) (srcId nx s.pc 0 a)) hR hpc (by simp [mainBlk, hc]) hsup.1 hsup.2 ha
          (fun q' h => by simp [Ssa.stepInstr, h])
      | _ => simp [ha] at hstep
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h <;> simp [Beam.writeReg] at h

theorem readSrcs_getVs {nx pc : Nat} {s : Beam.State} {env : Ssa.Env} {f : Nat → Val}
    (hr : RegsOk nx pc s.xs env f) :
    ∀ (es : List Beam.Src) (vs : List Val), es.all (isX nx) = true →
      Beam.readSrcs s es = some vs → Ssa.getVs env (es.map (srcId nx pc 0)) = some vs
  | [], vs, _, h => by simp [Beam.readSrcs] at h; subst h; rfl
  | e :: es, vs, hall, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [Beam.readSrcs] at h
    cases he : Beam.readSrc s e with
    | none => simp [he] at h
    | some v =>
      cases hes : Beam.readSrcs s es with
      | none => simp [he, hes] at h
      | some vs' =>
        simp [he, hes] at h
        subst h
        have hs : supSrc nx e = true := by
          cases e with
          | reg r => cases r <;> simp_all [isX, supSrc]
          | _ => simp [isX] at hall
        have h1 : env (srcId nx pc 0 e) = some v := by
          have := srcEnv_val (k := 0) hr hs he
          cases e with
          | reg r => cases r <;> simp_all [srcEnv]
          | _ => simp [isX] at hall
        simp [Ssa.getVs, h1, readSrcs_getVs hr es vs' hall.2 hes]

theorem sim_putTuple2 {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {es : List Beam.Src} {d : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.putTuple2 (.x d) es))
    (hsup : supInstr nx (.putTuple2 (.x d) es) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases hvs : Beam.readSrcs s es with
    | none => simp [hvs] at hstep
    | some vs =>
      simp only [hvs, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
      have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
        rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
      have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc,
          [.makeTuple (tmp nx s.pc 2) (es.map (srcId nx s.pc 0))],
          .jump (mainIdx (s.pc + 1)) (regsWith nx s.pc d (tmp nx s.pc 2))⟩ := by
        simp [mainBlk, hc]
      rw [hblk] at hb
      have hg := readSrcs_getVs ⟨hf1, hf2⟩ es vs hsup.2 hvs
      have s1 := step_set (q := q) (d := tmp nx s.pc 2) (v := .tuple vs) hb
        (by rw [hip]; rfl) (by simp [Ssa.stepInstr, hg])
      obtain ⟨env', h1, h2⟩ := jump_main
        (q := st q (q.ip + 1) (Ssa.setV q.env (tmp nx s.pc 2) (.tuple vs)))
        (g := fun j => if j = d then .tuple vs else f j) hb (by simp [hip]) rfl hfu (by omega)
        (getVs_regsWith (fun j hj => by
          simp only [st_env]
          rw [setV_rid_tmp _ _ hj]
          exact hf1 j hj) (setV_same _ _ _))
      exact ⟨_, star_cons s1 (star1 h1),
        rel_of _ hfr hfu rfl rfl h2 (setX_agree hf2) hrd hst⟩
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · split at h <;> simp at h
    · simp at h

theorem sim_getList {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a : Beam.Src} {h t : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.getList a (.x h) (.x t)))
    (hsup : supInstr nx (.getList a (.x h) (.x t)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  obtain ⟨⟨hs, hh⟩, ht⟩ := hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      cases va with
      | cons hv tv =>
        simp only [ha, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
        have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
          rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
        have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc,
            [srcIns nx s.pc 0 a, .consHead (tmp nx s.pc 1) (srcId nx s.pc 0 a),
              .consTail (tmp nx s.pc 2) (srcId nx s.pc 0 a)],
            .jump (mainIdx (s.pc + 1)) (regsWith2 nx s.pc h (tmp nx s.pc 1) t (tmp nx s.pc 2))⟩ := by
          simp [mainBlk, hc]
        rw [hblk] at hb
        have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
        have v1 : srcEnv nx s.pc 0 a q.env (srcId nx s.pc 0 a) = some (.cons hv tv) :=
          srcEnv_val ⟨hf1, hf2⟩ hs ha
        have s2 := step_set (q := st q (q.ip + 1) (srcEnv nx s.pc 0 a q.env))
          (d := tmp nx s.pc 1) (v := hv) hb (by simp only [st_ip, hip]; rfl)
          (by simp [Ssa.stepInstr, v1])
        have v2 : Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 1) hv (srcId nx s.pc 0 a) =
            some (.cons hv tv) := by rw [setV_srcId _ _ _ _ _ _ _ hs (by decide)]; exact v1
        have s3 := step_set
          (q := st q (q.ip + 1 + 1) (Ssa.setV (srcEnv nx s.pc 0 a q.env) (tmp nx s.pc 1) hv))
          (d := tmp nx s.pc 2) (v := tv) hb (by simp only [st_ip, hip]; rfl)
          (by simp [Ssa.stepInstr, v2])
        obtain ⟨env', h1, h2⟩ := jump_main
          (q := st q (q.ip + 1 + 1 + 1) (Ssa.setV (Ssa.setV (srcEnv nx s.pc 0 a q.env)
            (tmp nx s.pc 1) hv) (tmp nx s.pc 2) tv))
          (g := fun j => if j = t then tv else if j = h then hv else f j) hb (by simp [hip]) rfl hfu
          (by omega)
          (getVs_regsWith2 (fun j hj => by
            simp only [st_env]
            rw [setV_rid_tmp _ _ hj, setV_rid_tmp _ _ hj]
            exact (srcEnv_rid _ _ _ _ _ hj).trans (hf1 j hj))
            (by simp only [st_env]; rw [setV_tmp_tmp _ _ (by decide)]; exact setV_same _ _ _)
            (setV_same _ _ _))
        exact ⟨_, star_cons s1 (star_cons s2 (star_cons s3 (star1 h1))),
          rel_of _ hfr hfu rfl rfl h2 (setX_agree (setX_agree hf2)) hrd hst⟩
      | _ => simp [ha] at hstep
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · split at h
      · split at h <;> simp at h
      · simp at h
    · simp at h

theorem sim_putList {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State}
    {a b : Beam.Src} {d : Nat} (hR : Rel nx code s q)
    (hc : code[s.pc]? = some (.putList a b (.x d)))
    (hsup : supInstr nx (.putList a b (.x d)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  obtain ⟨⟨hsa, hsb⟩, hd⟩ := hsup
  have hpc := pc_lt_of_get hc
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    simp only [Beam.stepBeam, hc] at hstep
    cases ha : Beam.readSrc s a with
    | none => simp [ha] at hstep
    | some va =>
      cases hb' : Beam.readSrc s b with
      | none => simp [ha, hb'] at hstep
      | some vb =>
        simp only [ha, hb', Beam.writeReg, Beam.StepRes.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
        have hb : Ssa.blockOf (prog nx code) q.func q.block = some (mainBlk nx code s.pc) := by
          rw [hfu, hbl]; exact blockOf_main nx code (Nat.le_of_lt hpc)
        have hblk : mainBlk nx code s.pc = ⟨regs nx s.pc,
            [srcIns nx s.pc 0 a, srcIns nx s.pc 1 b,
              .makeCons (tmp nx s.pc 2) (srcId nx s.pc 0 a) (srcId nx s.pc 1 b)],
            .jump (mainIdx (s.pc + 1)) (regsWith nx s.pc d (tmp nx s.pc 2))⟩ := by
          simp [mainBlk, hc]
        rw [hblk] at hb
        have hr : RegsOk nx s.pc s.xs q.env f := ⟨hf1, hf2⟩
        have s1 := step_srcIns (q := q) hb (by rw [hip]; rfl)
        have s2 := step_srcIns (q := st q (q.ip + 1) (srcEnv nx s.pc 0 a q.env)) hb
          (by simp only [st_ip, hip]; rfl)
        have hr1 : RegsOk nx s.pc s.xs (srcEnv nx s.pc 0 a q.env) f :=
          ⟨fun j hj => (srcEnv_rid _ _ _ _ _ hj).trans (hf1 j hj), hf2⟩
        have va2 : srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env) (srcId nx s.pc 0 a) = some va := by
          rw [srcEnv_srcId _ _ _ _ _ _ _ hsa (by decide)]; exact srcEnv_val hr hsa ha
        have vb2 : srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env) (srcId nx s.pc 1 b) = some vb :=
          srcEnv_val hr1 hsb hb'
        have s3 := step_set
          (q := st q (q.ip + 1 + 1) (srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env)))
          (d := tmp nx s.pc 2) (v := .cons va vb) hb (by simp only [st_ip, hip]; rfl)
          (by simp [Ssa.stepInstr, va2, vb2])
        obtain ⟨env', h1, h2⟩ := jump_main
          (q := st q (q.ip + 1 + 1 + 1) (Ssa.setV (srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env))
            (tmp nx s.pc 2) (.cons va vb)))
          (g := fun j => if j = d then .cons va vb else f j) hb (by simp [hip]) rfl hfu (by omega)
          (getVs_regsWith (fun j hj => by
            simp only [st_env]
            rw [setV_rid_tmp _ _ hj, srcEnv_rid _ _ _ _ _ hj, srcEnv_rid _ _ _ _ _ hj]
            exact hf1 j hj) (setV_same _ _ _))
        simp only [st_st] at s2
        exact ⟨_, star_cons s1 (star_cons s2 (star_cons s3 (star1 h1))),
          rel_of _ hfr hfu rfl rfl h2 (setX_agree hf2) hrd hst⟩
  · intro o h
    simp only [Beam.stepBeam, hc] at h
    split at h
    · split at h <;> simp at h
    · simp at h

end BeamcProofs.Sim.BeamToSsa
