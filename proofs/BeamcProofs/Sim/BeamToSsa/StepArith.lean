/-
  Simulation of `gc_bif '+'/'-'/'*'`: the fixnum fast path (`Add`/`Sub`/`Mul`), the bignum
  slow path behind the overflow edge (`Prim`), and the failure path (non-integer operand):
  `error:badarith` without a fail label, else the jump to it.
-/
import BeamcProofs.Sim.BeamToSsa.StepJump

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem prog_primSem (nx : Nat) (code : Beam.Code) : (prog nx code).primSem = primSem := rfl

/-- Both operands are integers. -/
def bothInt (u v : Val) : Prop := ∃ m n, u = .int m ∧ v = .int n

theorem ssa_arith_nonint {p : Ssa.Program} {q : Ssa.State} {d l r ob : Nat}
    {op : Int → Int → Int} {u v : Val} (hl : q.env l = some u) (hr : q.env r = some v)
    (hn : ¬ bothInt u v) : Ssa.arith p q d l r (some ob) op = Ssa.enterBlock p q ob [] := by
  unfold Ssa.arith
  rw [hl, hr]
  split
  · rename_i a b h1 h2
    simp only [Option.some.injEq] at h1 h2
    exact absurd ⟨a, b, h1, h2⟩ hn
  · rfl
  · rename_i h; exact (h _ _ rfl rfl).elim

theorem beam_arith_nonint {code : Beam.Code} {s : Beam.State} {fl : Nat} {a b : Beam.Src}
    {d : Beam.Reg} {op : Int → Int → Int} {u v : Val} (hl : Beam.readSrc s a = some u)
    (hr : Beam.readSrc s b = some v) (hn : ¬ bothInt u v) :
    Beam.arith code s fl a b d op = Beam.arithFail code s fl := by
  unfold Beam.arith
  rw [hl, hr]
  split
  · rename_i m n h1 h2
    simp only [Option.some.injEq] at h1 h2
    exact absurd ⟨m, n, h1, h2⟩ hn
  · rfl
  · rename_i h; exact (h _ _ rfl rfl).elim

theorem arithSlow_shape (nx pc : Nat) (a b : Beam.Src) (d op : Nat) :
    (arithSlow nx pc a b d op).params = [] := rfl

/-- The fail block of a `gc_bif` entered with the registers of `pc` simulates `arithFail`. -/
theorem sim_arithFail {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {fl : Nat}
    {f : Nat → Val} (hfr : s.frames = []) (hfu : q.func = 1)
    (hb : Ssa.blockOf (prog nx code) q.func q.block = some (arithFailBlk nx code s.pc fl))
    (hip : q.ip = 0) (hf1 : ∀ i < nx, q.env (rid nx s.pc i) = some (f i))
    (hf2 : ∀ i < nx, ∀ w, s.xs i = some w → w = f i) (hrd : q.reds = s.reds)
    (hst : StackRel nx code s.conts q.stack) :
    (∀ ev s', Beam.arithFail code s fl = .next ev s' →
      ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
        Rel nx code s' q') ∧
    (∀ o, Beam.arithFail code s fl = .done o →
      ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ Ssa.stepSsa (prog nx code) q' = .done o) := by
  unfold Beam.arithFail
  by_cases h0 : fl = 0
  · refine ⟨fun ev s' h => ?_, fun o h => ?_⟩
    · simp only [h0, ↓reduceIte, raiseExc_done hfr] at h; cases h
    simp only [h0, ↓reduceIte, raiseExc_done hfr] at h
    cases h
    rw [show arithFailBlk nx code s.pc fl = ⟨[], [.constAtom (tmp nx s.pc 3) atomBadarith],
      .raise .error (tmp nx s.pc 3)⟩ by simp [arithFailBlk, h0]] at hb
    have s1 := step_instr (q := q) hb (by rw [hip]; rfl)
    exact ⟨_, star1 s1, raise_term hb (by simp [hip]) rfl (setV_same _ _ _) hst⟩
  · simp only [h0, ↓reduceIte]
    rw [show arithFailBlk nx code s.pc fl = jumpBlk nx code s.pc fl [] by simp [arithFailBlk, h0]] at hb
    refine ⟨fun ev s' h => sim_jumpTo hfr hfu hb hip hf1 hf2 hrd hst h, fun o h => ?_⟩
    unfold Beam.jumpTo at h
    split at h
    · cases h
    · split at h <;> cases h

/-- Generic `gc_bif` arithmetic. -/
theorem sim_arith {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {fl : Nat}
    {a b : Beam.Src} {d opc : Nat} {op : Int → Int → Int}
    {mk : Nat → Nat → Nat → Option Nat → Ssa.Instr} (hR : Rel nx code s q)
    (hpc : s.pc < code.size) (hmain : mainBlk nx code s.pc = arithMain nx s.pc a b d mk)
    (haux1 : aux1Blk nx code s.pc = arithSlow nx s.pc a b d opc)
    (haux2 : aux2Blk nx code s.pc = arithFailBlk nx code s.pc fl)
    (hsa : supSrc nx a = true) (hsb : supSrc nx b = true) (hd : d < nx)
    (hmk : ∀ q' x y z ov, Ssa.stepInstr (prog nx code) q' (mk x y z ov) =
      Ssa.arith (prog nx code) q' x y z ov op)
    (hok : ∀ m n, primSem opc [.int m, .int n] = some (.ok [.int (op m n)]))
    (hbad : ∀ u v, ¬ bothInt u v → primSem opc [u, v] = none) :
    (∀ ev s', Beam.arith code s fl a b (.x d) op = .next ev s' →
      ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
        Rel nx code s' q') ∧
    (∀ o, Beam.arith code s fl a b (.x d) op = .done o →
      ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ Ssa.stepSsa (prog nx code) q' = .done o) := by
  obtain ⟨hfr, hfu, hbl, hip, ⟨f, hf1, hf2⟩, hrd, hst⟩ := hR
  have hb : Ssa.blockOf (prog nx code) q.func q.block = some (arithMain nx s.pc a b d mk) := by
    rw [hfu, hbl, ← hmain]; exact blockOf_main nx code (Nat.le_of_lt hpc)
  have hb1 : Ssa.blockOf (prog nx code) 1 (aux1Idx s.pc) = some (arithSlow nx s.pc a b d opc) := by
    rw [← haux1]; exact blockOf_aux1 nx code (Nat.le_of_lt hpc)
  have hb2 : Ssa.blockOf (prog nx code) 1 (aux2Idx s.pc) = some (arithFailBlk nx code s.pc fl) := by
    rw [← haux2]; exact blockOf_aux2 nx code (Nat.le_of_lt hpc)
  have r2 := run_src2 (q := q) hb (by rw [hip]; rfl) (by rw [hip]; rfl)
  -- the state after the two operands
  let env2 := srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env)
  let q2 := st q (q.ip + 2) env2
  have hins : Ssa.stepSsa (prog nx code) q2 = Ssa.arith (prog nx code) q2 (tmp nx s.pc 2)
      (srcId nx s.pc 0 a) (srcId nx s.pc 1 b) (some (aux1Idx s.pc)) op := by
    rw [step_instr (q := q2) hb (by simp [q2, hip, arithMain]; rfl), hmk]
  -- entering the slow path keeps `env2`
  have henter1 : Ssa.enterBlock (prog nx code) q2 (aux1Idx s.pc) [] =
      .next none { q2 with block := aux1Idx s.pc, ip := 0 } := by
    simp [Ssa.enterBlock, q2, st, hfu, hb1, arithSlow, Ssa.setVs]
  have hregs2 : ∀ i < nx, env2 (rid nx s.pc i) = some (f i) := fun i hi => by
    simp only [env2]; rw [srcEnv_rid _ _ _ _ _ hi, srcEnv_rid _ _ _ _ _ hi]; exact hf1 i hi
  refine ⟨?_, ?_⟩
  · intro ev s' hstep
    cases ha : Beam.readSrc s a with
    | none => simp [Beam.arith, ha] at hstep
    | some u =>
      cases hbv : Beam.readSrc s b with
      | none => simp [Beam.arith, ha, hbv] at hstep
      | some v =>
        obtain ⟨e1, e2, -⟩ := src2_vals (pc := s.pc) ⟨hf1, hf2⟩ hsa hsb ha hbv
        by_cases hint : bothInt u v
        · obtain ⟨m, n, rfl, rfl⟩ := hint
          simp only [Beam.arith, ha, hbv, Beam.writeReg, Beam.StepRes.next.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          by_cases hfix : Ssa.fixnum? (op m n) = true
          · have s3 : Ssa.stepSsa (prog nx code) q2 =
                .next none (st q2 (q2.ip + 1) (Ssa.setV env2 (tmp nx s.pc 2) (.int (op m n)))) := by
              rw [hins]; simp [Ssa.arith, q2, env2, e1, e2, hfix, st]
            obtain ⟨env', h1, h2⟩ := jump_main
              (q := st q2 (q2.ip + 1) (Ssa.setV env2 (tmp nx s.pc 2) (.int (op m n))))
              (g := fun j => if j = d then .int (op m n) else f j) hb (by simp [q2, hip, arithMain])
              rfl hfu (by omega)
              (getVs_regsWith (fun j hj => by
                simp only [st_env]; rw [setV_rid_tmp _ _ hj]; exact hregs2 j hj) (setV_same _ _ _))
            exact ⟨_, star_pre r2 (star_cons s3 (star1 h1)),
              rel_of _ hfr hfu rfl rfl h2 (setX_agree hf2) hrd hst⟩
          · let qa : Ssa.State := { q2 with block := aux1Idx s.pc, ip := 0 }
            have s3 : Ssa.stepSsa (prog nx code) q2 = .next none qa := by
              rw [hins, ← henter1]; simp [Ssa.arith, q2, env2, e1, e2, hfix, st]
            have hba : Ssa.blockOf (prog nx code) qa.func qa.block =
                some (arithSlow nx s.pc a b d opc) := by simp [qa, q2, st, hfu, hb1]
            have s4 : Ssa.stepSsa (prog nx code) qa =
                .next none (st qa 1 (Ssa.setV env2 (tmp nx s.pc 2) (.int (op m n)))) := by
              rw [step_instr hba (by rfl)]
              simp [Ssa.stepInstr, qa, q2, env2, st, Ssa.getVs, e1, e2, prog_primSem, hok, Ssa.setVs]
            obtain ⟨env', h1, h2⟩ := jump_main
              (q := st qa 1 (Ssa.setV env2 (tmp nx s.pc 2) (.int (op m n))))
              (g := fun j => if j = d then .int (op m n) else f j) hba (by simp [arithSlow])
              rfl (by simp [qa, q2, hfu]) (by omega)
              (getVs_regsWith (fun j hj => by
                simp only [st_env]; rw [setV_rid_tmp _ _ hj]; exact hregs2 j hj) (setV_same _ _ _))
            exact ⟨_, star_pre r2 (star_cons s3 (star_cons s4 (star1 h1))),
              rel_of _ hfr (by simp [qa, q2, hfu]) rfl rfl h2 (setX_agree hf2) hrd hst⟩
        · rw [beam_arith_nonint ha hbv hint] at hstep
          let qa : Ssa.State := { q2 with block := aux1Idx s.pc, ip := 0 }
          have s3 : Ssa.stepSsa (prog nx code) q2 = .next none qa := by
            rw [hins, ssa_arith_nonint (q := q2) e1 e2 hint, henter1]
          have hba : Ssa.blockOf (prog nx code) qa.func qa.block =
              some (arithSlow nx s.pc a b d opc) := by simp [qa, q2, st, hfu, hb1]
          let qf : Ssa.State := { qa with block := aux2Idx s.pc, ip := 0 }
          have s4 : Ssa.stepSsa (prog nx code) qa = .next none qf := by
            rw [step_instr hba (by rfl)]
            have hg : Ssa.getVs (srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env))
                [srcId nx s.pc 0 a, srcId nx s.pc 1 b] = some [u, v] := by
              simp [Ssa.getVs, e1, e2]
            simp only [Ssa.stepInstr, qa, q2, env2, st, hg, prog_primSem,
              hbad u v hint, Ssa.enterBlock, hfu, hb2, qf, arithSlow]
            have : (arithFailBlk nx code s.pc fl).params = [] := by
              unfold arithFailBlk; split
              · rfl
              · exact jumpBlk_params _ _ _ _ _
            simp [this, Ssa.setVs]
          have hbf : Ssa.blockOf (prog nx code) qf.func qf.block =
              some (arithFailBlk nx code s.pc fl) := by simp [qf, qa, q2, st, hfu, hb2]
          obtain ⟨q', h1, h2⟩ := (sim_arithFail (q := qf) hfr (by simp [qf, qa, q2, hfu]) hbf rfl
            (fun i hi => by simp only [qf, qa, q2, st]; exact hregs2 i hi) hf2 hrd hst).1 ev s' hstep
          exact ⟨q', star_pre r2 (star_cons s3 (star_cons s4 h1)), h2⟩
  · intro o hstep
    cases ha : Beam.readSrc s a with
    | none => simp [Beam.arith, ha] at hstep
    | some u =>
      cases hbv : Beam.readSrc s b with
      | none => simp [Beam.arith, ha, hbv] at hstep
      | some v =>
        obtain ⟨e1, e2, -⟩ := src2_vals (pc := s.pc) ⟨hf1, hf2⟩ hsa hsb ha hbv
        by_cases hint : bothInt u v
        · obtain ⟨m, n, rfl, rfl⟩ := hint
          simp [Beam.arith, ha, hbv, Beam.writeReg] at hstep
        · rw [beam_arith_nonint ha hbv hint] at hstep
          let qa : Ssa.State := { q2 with block := aux1Idx s.pc, ip := 0 }
          have s3 : Ssa.stepSsa (prog nx code) q2 = .next none qa := by
            rw [hins, ssa_arith_nonint (q := q2) e1 e2 hint, henter1]
          have hba : Ssa.blockOf (prog nx code) qa.func qa.block =
              some (arithSlow nx s.pc a b d opc) := by simp [qa, q2, st, hfu, hb1]
          let qf : Ssa.State := { qa with block := aux2Idx s.pc, ip := 0 }
          have s4 : Ssa.stepSsa (prog nx code) qa = .next none qf := by
            rw [step_instr hba (by rfl)]
            have hg : Ssa.getVs (srcEnv nx s.pc 1 b (srcEnv nx s.pc 0 a q.env))
                [srcId nx s.pc 0 a, srcId nx s.pc 1 b] = some [u, v] := by
              simp [Ssa.getVs, e1, e2]
            simp only [Ssa.stepInstr, qa, q2, env2, st, hg, prog_primSem,
              hbad u v hint, Ssa.enterBlock, hfu, hb2, qf, arithSlow]
            have : (arithFailBlk nx code s.pc fl).params = [] := by
              unfold arithFailBlk; split
              · rfl
              · exact jumpBlk_params _ _ _ _ _
            simp [this, Ssa.setVs]
          have hbf : Ssa.blockOf (prog nx code) qf.func qf.block =
              some (arithFailBlk nx code s.pc fl) := by simp [qf, qa, q2, st, hfu, hb2]
          obtain ⟨q', h1, h2⟩ := (sim_arithFail (q := qf) hfr (by simp [qf, qa, q2, hfu]) hbf rfl
            (fun i hi => by simp only [qf, qa, q2, st]; exact hregs2 i hi) hf2 hrd hst).2 o hstep
          exact ⟨q', star_pre r2 (star_cons s3 (star_cons s4 h1)), h2⟩

theorem primSem_add_bad (u v : Val) (h : ¬ bothInt u v) : primSem opAdd [u, v] = none := by
  cases u <;> cases v <;> simp_all [primSem, opAdd, bothInt]

theorem primSem_sub_bad (u v : Val) (h : ¬ bothInt u v) : primSem opSub [u, v] = none := by
  cases u <;> cases v <;> simp_all [primSem, opSub, bothInt]

theorem primSem_mul_bad (u v : Val) (h : ¬ bothInt u v) : primSem opMul [u, v] = none := by
  cases u <;> cases v <;> simp_all [primSem, opMul, bothInt]

theorem sim_add {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {fl : Nat}
    {a b : Beam.Src} {d : Nat} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.add fl a b (.x d)))
    (hsup : supInstr nx (.add fl a b (.x d)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  have := sim_arith (fl := fl) (opc := opAdd) (mk := .add) hR (pc_lt_of_get hc)
    (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) (by simp [aux2Blk, hc]) hsup.1.1 hsup.1.2
    hsup.2 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) primSem_add_bad
  simp only [SimStep, Beam.stepBeam, hc]; exact this

theorem sim_sub {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {fl : Nat}
    {a b : Beam.Src} {d : Nat} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.sub fl a b (.x d)))
    (hsup : supInstr nx (.sub fl a b (.x d)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  have := sim_arith (fl := fl) (opc := opSub) (mk := .sub) hR (pc_lt_of_get hc)
    (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) (by simp [aux2Blk, hc]) hsup.1.1 hsup.1.2
    hsup.2 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) primSem_sub_bad
  simp only [SimStep, Beam.stepBeam, hc]; exact this

theorem sim_mul {nx : Nat} {code : Beam.Code} {s : Beam.State} {q : Ssa.State} {fl : Nat}
    {a b : Beam.Src} {d : Nat} (hR : Rel nx code s q) (hc : code[s.pc]? = some (.mul fl a b (.x d)))
    (hsup : supInstr nx (.mul fl a b (.x d)) = true) : SimStep nx code s q := by
  simp only [supInstr, supX, Bool.and_eq_true, decide_eq_true_eq] at hsup
  have := sim_arith (fl := fl) (opc := opMul) (mk := .mul) hR (pc_lt_of_get hc)
    (by simp [mainBlk, hc]) (by simp [aux1Blk, hc]) (by simp [aux2Blk, hc]) hsup.1.1 hsup.1.2
    hsup.2 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) primSem_mul_bad
  simp only [SimStep, Beam.stepBeam, hc]; exact this

end BeamcProofs.Sim.BeamToSsa
