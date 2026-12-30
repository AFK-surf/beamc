/-
  Raising an exception at `pc` (side blocks 4 .. 7): the `unwind` primitive finds the handler
  in the encoded frame stack; uncaught exceptions end the process like BEAM, caught ones set
  `x0 .. x2` and resume at the handler, here or after unwinding the dropped return points.
-/
import BeamcProofs.Sim.BeamToSsa.Returns

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

theorem propagate_done {nx : Nat} {code : Beam.Code} {p : Ssa.Program} {q : Ssa.State}
    {cs : List Beam.Cont} (hst : StackRel nx code cs q.stack) (cls : ExcClass) (v : Val) :
    Ssa.propagate p q cls v = .done (.exc cls v) := by
  unfold Ssa.propagate
  suffices ∀ cs frs, StackRel nx code cs frs → Ssa.propagate.go p q cls v frs = .done (.exc cls v) from
    this _ _ hst
  intro cs frs h
  induction h with
  | root fr _ _ _ he => simp [Ssa.propagate.go, he]
  | call c cs fr frs p a l t _ _ _ _ _ _ _ he _ ih => simp [Ssa.propagate.go, he, ih]

/-- The BEAM register file after a caught exception. -/
def caughtXs (xs : Nat → Option Val) (cls : ExcClass) (v : Val) : Nat → Option Val :=
  Beam.setX (Beam.setX (Beam.setX xs 0 (.atom (Beam.classAtom cls))) 1 v) 2 .nil

def caughtF (f : Nat → Val) (cls : ExcClass) (v : Val) : Nat → Val := fun i =>
  if i = 2 then .nil else if i = 1 then v else if i = 0 then .atom (Beam.classAtom cls) else f i

theorem caught_agree {nx : Nat} {xs : Nat → Option Val} {f : Nat → Val} {cls v}
    (hx : ∀ i < nx, ∀ w, xs i = some w → w = f i) :
    ∀ i < nx, ∀ w, caughtXs xs cls v i = some w → w = caughtF f cls v i := by
  intro i hi w h
  simp only [caughtXs, Beam.setX, caughtF] at h ⊢
  by_cases h2 : i = 2
  · simp [h2] at h ⊢; exact h.symm
  · by_cases h1 : i = 1
    · simp [h1] at h ⊢; exact h.symm
    · by_cases h0 : i = 0
      · simp [h0] at h ⊢; exact h.symm
      · simp [h2, h1, h0] at h ⊢; exact hx i hi w h

/-- **Raising at `pc`.** From the start of side block 4 with the registers and frames of `pc`
and the reason `v`, the SSA program simulates `Beam.raiseExc`. -/
theorem sim_raiseExc {nx : Nat} {code : Beam.Code} (hnx : 3 ≤ nx) {pc : Nat} (hpc : pc < code.size)
    {cls : ExcClass} {r : Nat} (hri : raiseInfo nx code pc = some (cls, r))
    (hrne : ∀ k, 8 ≤ k → k ≤ 14 → r ≠ tmp nx pc k)
    {s : Beam.State} {q : Ssa.State} {v : Val} (hf : q.func = 1) (hbl : q.block = auxIdx pc 4)
    (hip : q.ip = 0) (hh : Holds nx q.env (svOf nx pc) s.xs s.frames) (hr : q.env r = some v)
    (hrd : q.reds = s.reds) (hst : StackRel nx code s.conts q.stack) :
    (∀ ev s', Beam.raiseExc code s cls v = .next ev s' →
      ∃ q', Star (ssaLTS (prog nx code)) q ((ev.map fun _ => Obs.yield).toList) q' ∧
        Rel nx code s' q') ∧
    (∀ o, Beam.raiseExc code s cls v = .done o →
      ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ Ssa.stepSsa (prog nx code) q' = .done o) := by
  have hbAux : ∀ j, j < 8 → 4 ≤ j → Ssa.blockOf (prog nx code) 1 (auxIdx pc j) = some
      (if j = 4 then raiseBlk code nx pc cls else if j = 5 then uncaughtBlk nx pc cls r
       else if j = 6 then localBlk code nx pc r else upBlk nx pc r) := by
    intro j hj h4
    rw [blockOf_aux nx code (Nat.le_of_lt hpc) hj]
    simp [auxBlk, h4, hri]
  have hb4 : Ssa.blockOf (prog nx code) q.func q.block = some (raiseBlk code nx pc cls) := by
    rw [hf, hbl, hbAux 4 (by omega) (by omega)]; simp
  obtain ⟨⟨f, hf1, hf2⟩, hF⟩ := hh
  change q.env (fid nx pc) = some (encF s.frames) at hF
  -- the BEAM side, through `unwindK`
  rw [show Beam.raiseExc code s cls v = match Beam.unwind s.frames s.conts with
    | none => .done (.exc cls v)
    | some (h, fs, cs) => match Beam.findLabel code h with
      | none => .stuck
      | some pc' => .next none { s with
          pc := pc', frames := fs, conts := cs, xs := caughtXs s.xs cls v } from rfl, unwind_eq]
  cases hu : unwindK s.frames with
  | none =>
    -- uncaught: block 5 raises, which ends the process
    refine ⟨fun _ _ h => by simp at h, fun o ho => ?_⟩
    simp at ho; subst ho
    let q5 : Ssa.State := { q with block := auxIdx pc 5, ip := 0 }
    have s1 : Ssa.stepSsa (prog nx code) q = .next none q5 := by
      rw [step_instr hb4 (by rw [hip]; rfl)]
      simp [Ssa.stepInstr, prim, Ssa.getVs, hF, show (prog nx code).primSem = primSem code from rfl, opSem, hu, Ssa.enterBlock, hf,
        hbAux 5 (by omega) (by omega), uncaughtBlk, Ssa.setVs, q5]
    refine ⟨q5, star1 s1, ?_⟩
    rw [step_term (blk := uncaughtBlk nx pc cls r) (by simp [q5, hf, hbAux 5 (by omega) (by omega)]) rfl]
    simp [uncaughtBlk, Ssa.stepTerm, q5, hr]
    exact propagate_done (q := q5) hst cls v
  | some p =>
    obtain ⟨h, fs', k⟩ := p
    cases hl : Beam.findLabel code h with
    | none => exact ⟨fun _ _ h => by simp [hl] at h, fun _ h => by simp [hl] at h⟩
    | some t =>
      have htl := findLabel_lt hl
      refine ⟨fun ev s' hs => ?_, fun _ h => by simp [hl] at h⟩
      simp [hl] at hs
      obtain ⟨rfl, rfl⟩ := hs
      -- the unwind primitive, then the class atom and `[]`
      let env1 := Ssa.setV (Ssa.setV (Ssa.setV q.env (tmp nx pc 8) (.int (t : Int)))
        (tmp nx pc 9) (encF fs')) (tmp nx pc 10) (.int (k : Int))
      have s1 : Ssa.stepSsa (prog nx code) q = .next none (st q (q.ip + 1) env1) := by
        rw [step_instr hb4 (by rw [hip]; rfl)]
        simp [Ssa.stepInstr, prim, Ssa.getVs, hF, prog, opSem, hu, hl, Ssa.setVs, env1, st]
      let env3 := Ssa.setV (Ssa.setV env1 (tmp nx pc 12) (.atom (Beam.classAtom cls)))
        (tmp nx pc 13) .nil
      have s2 := step_set (q := st q (q.ip + 1) env1) (d := tmp nx pc 12)
        (v := .atom (Beam.classAtom cls)) (ins := .constAtom (tmp nx pc 12) (Beam.classAtom cls)) hb4 (by simp [hip, raiseBlk]) rfl
      have s3 := step_set (q := st q (q.ip + 1 + 1) (Ssa.setV env1 (tmp nx pc 12) (.atom (Beam.classAtom cls))))
        (d := tmp nx pc 13) (v := .nil) (ins := .constNil (tmp nx pc 13)) hb4 (by simp [hip, raiseBlk]) rfl
      -- what the caught state vector holds
      have e_reg : ∀ i < nx, env3 ((svCaught nx pc r).r i) = some (caughtF f cls v i) := by
        intro i hi
        simp only [svCaught, SV.setF, SV.setR, caughtF, env3, env1]
        by_cases h2 : i = 2
        · simp [h2, setV_same]
        · by_cases h1 : i = 1
          · simp [h1]
            rw [setV_ne _ _ (hrne 13 (by omega) (by omega)), setV_ne _ _ (hrne 12 (by omega) (by omega)),
              setV_ne _ _ (hrne 10 (by omega) (by omega)), setV_ne _ _ (hrne 9 (by omega) (by omega)),
              setV_ne _ _ (hrne 8 (by omega) (by omega))]
            exact hr
          · by_cases h0 : i = 0
            · simp [h0]
              rw [setV_ne _ _ (by ids), setV_same]
            · simp only [h2, h1, h0, ite_false, svOf]
              rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids), setV_ne _ _ (by ids),
                setV_ne _ _ (by ids), setV_ne _ _ (by ids)]
              exact hf1 i hi
      have e_F : env3 (svCaught nx pc r).f = some (encF fs') := by
        simp only [svCaught, SV.setF, SV.setR, env3, env1]
        rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids), setV_ne _ _ (by ids), setV_same]
      have hcaught : Holds nx env3 (svCaught nx pc r) (caughtXs s.xs cls v) fs' :=
        ⟨⟨caughtF f cls v, e_reg, caught_agree hf2⟩, e_F⟩
      have hk : env3 (tmp nx pc 10) = some (.int (k : Int)) := by
        simp only [env3, env1]; rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids), setV_same]
      have ht8 : env3 (tmp nx pc 8) = some (.int (t : Int)) := by
        simp only [env3, env1]
        rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids), setV_ne _ _ (by ids), setV_ne _ _ (by ids)]
        exact setV_same _ _ _
      let q3 := st q (q.ip + 1 + 1 + 1) env3
      have hpre : Star (ssaLTS (prog nx code)) q [] q3 :=
        star_cons s1 (star_cons s2 (star_cons s3 (Star.refl _)))
      by_cases hk0 : k = 0
      · subst hk0
        let q6 : Ssa.State := { q3 with block := auxIdx pc 6, ip := 0 }
        have s4 : Ssa.stepSsa (prog nx code) q3 = .next none q6 := by
          rw [step_term (q := q3) hb4 (by simp [q3, hip, raiseBlk])]
          simp [raiseBlk, Ssa.stepTerm, q3, hk, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge,
            Ssa.getVs, Ssa.enterBlock, hf, hbAux 6 (by omega) (by omega), localBlk, Ssa.setVs, q6]
        have hb6 : Ssa.blockOf (prog nx code) q6.func q6.block = some (localBlk code nx pc r) := by
          simp [q6, q3, hf, hbAux 6 (by omega) (by omega)]
        obtain ⟨env', g1, g2⟩ := dispatch_main (q := q6) (tv := tmp nx pc 8) (tpc := t)
          hb6 rfl rfl (by simp [q6, q3, hf]) (by simpa [q6, q3] using ht8) htl hcaught
        exact ⟨_, star_pre hpre (star_cons s4 (star1 g1)),
          rel_of (by simp [st, q6, q3, hf]) rfl rfl g2 (by simp [st, q6, q3, hrd]) (by simpa [q6, q3] using hst)⟩
      · let q7 : Ssa.State := { q3 with block := auxIdx pc 7, ip := 0 }
        have s4 : Ssa.stepSsa (prog nx code) q3 = .next none q7 := by
          rw [step_term (q := q3) hb4 (by simp [q3, hip, raiseBlk])]
          have hne : ¬ ((0 : Int) = (k : Int)) := by omega
          simp [raiseBlk, Ssa.stepTerm, q3, hk, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge,
            Ssa.getVs, Ssa.enterBlock, hf, hbAux 7 (by omega) (by omega), upBlk, Ssa.setVs, q7, hne]
        have hb7 : Ssa.blockOf (prog nx code) q7.func q7.block = some (upBlk nx pc r) := by
          simp [q7, q3, hf, hbAux 7 (by omega) (by omega)]
        have s5 := step_prim1 (q := q7) (vs := [.int (k : Int)]) (v := .int ((k - 1 : Nat) : Int))
          hb7 (by rfl) (by simp [Ssa.getVs, q7, q3, hk]) (by simp [prog, opSem]; omega)
        let env5 := Ssa.setV env3 (tmp nx pc 11) (.int ((k - 1 : Nat) : Int))
        have s6 := step_set (q := st q7 (q7.ip + 1) env5) (d := tmp nx pc 14) (v := .int 1) (ins := .constSmall (tmp nx pc 14) 1)
          hb7 (by simp [q7, upBlk]) rfl
        let q8 := st q7 (q7.ip + 1 + 1) (Ssa.setV env5 (tmp nx pc 14) (.int 1))
        have hret : AtRet nx code q8 (upBlk nx pc r)
            ((svCaught nx pc r).args nx ++ [tmp nx pc 14, tmp nx pc 11, tmp nx pc 8])
            (caughtF f cls v) fs' 1 (k - 1 : Nat) t := by
          refine ⟨by simp [q8, q7, q3, hf], hb7, by simp [q8, q7, upBlk], rfl, ?_⟩
          have hne14 : ∀ i < nx, (svCaught nx pc r).r i ≠ tmp nx pc 14 := by
            intro i hi; simp only [svCaught, SV.setF, SV.setR, svOf]
            split
            · ids
            · split
              · exact hrne 14 (by omega) (by omega)
              · split <;> ids
          have hne11 : ∀ i < nx, (svCaught nx pc r).r i ≠ tmp nx pc 11 := by
            intro i hi; simp only [svCaught, SV.setF, SV.setR, svOf]
            split
            · ids
            · split
              · exact hrne 11 (by omega) (by omega)
              · split <;> ids
          have hfne : ∀ j, j ≠ 9 → (svCaught nx pc r).f ≠ tmp nx pc j := by
            intro j hj; simp only [svCaught, SV.setF]; ids
          simp only [q8, st_env, retVals]
          refine getVs_append _ _ _ _ _
            (getVs_sv _ nx _ (caughtF f cls v) _ (fun i hi => ?_) ?_) ?_
          · simp only [env5]
            rw [setV_ne _ _ (hne14 i hi), setV_ne _ _ (hne11 i hi)]; exact e_reg i hi
          · simp only [env5]
            rw [setV_ne _ _ (hfne 14 (by omega)), setV_ne _ _ (hfne 11 (by omega))]; exact e_F
          · have a1 : Ssa.setV env5 (tmp nx pc 14) (.int 1) (tmp nx pc 11) =
                some (.int ((k - 1 : Nat) : Int)) := by
              simp only [env5]; rw [setV_ne _ _ (by ids), setV_same]
            have a2 : Ssa.setV env5 (tmp nx pc 14) (.int 1) (tmp nx pc 8) = some (.int (t : Int)) := by
              simp only [env5]; rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids)]; exact ht8
            simp [Ssa.getVs, setV_same, a1, a2]
        obtain ⟨q', h1, h2, h3, h4, h5, h6, h7⟩ := ret_unwind (by omega) _ _ hst q8 _ _
          (caughtF f cls v) fs' (k - 1) t (by simp [q8, q7, q3]) hret htl
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at h7
        refine ⟨q', star_pre hpre (star_cons s4 (star_cons s5 (star_cons s6 h1))), ?_⟩
        obtain ⟨⟨f', hregs, hagree⟩, hframes⟩ := h5
        exact rel_of h2 h3 h4
          ⟨⟨f', hregs, fun i hi w hw => (caught_agree hf2 i hi w hw).trans (hagree i hi _ rfl)⟩, hframes⟩
          (by rw [h6]; simp [q8, q7, q3, hrd]) h7

end BeamcProofs.Sim.BeamToSsa
