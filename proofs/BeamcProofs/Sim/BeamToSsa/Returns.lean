/-
  Returns of function 1: a normal return (`mode = 0`) continues after the BEAM `call`, or
  ends the root activation with `x0`; an unwinding return (`mode = 1`) drops `r + 1` return
  points (BEAM `unwind`'s `cs.tail` per dropped frame) and resumes at the handler pc.
-/
import BeamcProofs.Sim.BeamToSsa.Calls

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-- What a related SSA state at a `Return` of function 1 carries. -/
structure AtRet (nx : Nat) (code : Beam.Code) (q : Ssa.State) (blk : Ssa.Block) (args : List Nat)
    (f : Nat → Val) (fs : List Beam.Frame) (m r t : Int) : Prop where
  func : q.func = 1
  hb : Ssa.blockOf (prog nx code) q.func q.block = some blk
  ip : q.ip = blk.instrs.length
  term : blk.term = .ret args
  vals : Ssa.getVs q.env args = some (retVals nx f (encF fs) m r t)

theorem step_ret {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block} {args : List Nat}
    {f : Nat → Val} {fs : List Beam.Frame} {m r t : Int} (h : AtRet nx code q blk args f fs m r t) (fr : Ssa.Frame)
    (frs : List Ssa.Frame) (hs : q.stack = fr :: frs) (env1 : Ssa.Env)
    (he : Ssa.setVs fr.env fr.dsts (retVals nx f (encF fs) m r t) = some env1) :
    Ssa.stepSsa (prog nx code) q =
      .next none ⟨fr.func, fr.block, fr.ip, env1, frs, q.reds⟩ := by
  rw [step_term h.hb h.ip, h.term]
  simp [Ssa.stepTerm, h.vals, hs, he]

/-- The call frame of `p` after a return: at its `switch` on the mode. -/
theorem callFrame_blk {nx : Nat} {code : Beam.Code} {p a l t0 : Nat}
    (hc : code[p]? = some (.call a l)) (hl : Beam.findLabel code l = some t0) :
    Ssa.blockOf (prog nx code) 1 (mainIdx p) = some
      ⟨(svOf nx p).args nx, [.constSmall (tmp nx p 16) t0, .constAtom (tmp nx p 17) atomTrue,
          .callDirect (rets nx p) 1 (callArgs nx p (svOf nx p)) none],
        .switch (retId nx p (nx + 1)) [(.small 0, mainIdx (p + 1), (svRet nx p).args nx)]
          (auxIdx p 0) []⟩ := by
  rw [blockOf_main nx code (Nat.le_of_lt (pc_lt_of_get hc))]
  simp [mainBlk, hc, hl]

/-- **Normal return into a call frame**: continue after the BEAM `call`. -/
theorem ret_normal_call {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block}
    {args : List Nat} {f : Nat → Val} {fs : List Beam.Frame} (h : AtRet nx code q blk args f fs 0 0 0) {c : Beam.Cont}
    {cs : List Beam.Cont} (hst : StackRel nx code (c :: cs) q.stack) :
    ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ q'.func = 1 ∧ q'.block = mainIdx c.pc ∧
      q'.ip = 0 ∧ Holds nx q'.env (svOf nx c.pc) (fun i => some (f i)) fs ∧ q'.reds = q.reds ∧
      StackRel nx code cs q'.stack := by
  generalize hqs : q.stack = stk at hst
  cases hst with
  | call _ _ fr frs p a l t0 hcp hcode hl hff hfb hfi hfd hfe hrest =>
    obtain ⟨env1, e1, hh, hm, -, -, -⟩ := ret_bind nx p fr.env f fs 0 0 0
    have s1 := step_ret h fr frs hqs env1 (by rw [hfd]; exact e1)
    let q1 : Ssa.State := ⟨fr.func, fr.block, fr.ip, env1, frs, q.reds⟩
    have hb1 : Ssa.blockOf (prog nx code) q1.func q1.block =
        Ssa.blockOf (prog nx code) 1 (mainIdx p) := by simp [q1, hff, hfb]
    rw [callFrame_blk (nx := nx) hcode hl] at hb1
    obtain ⟨env', g1, g2⟩ := gotoEdge_main (code := code) (q := q1) (pc' := p + 1) (by simp [q1, hff])
      (by have := pc_lt_of_get hcode; omega) hh
    have s2 : Ssa.stepSsa (prog nx code) q1 = .next none { st q1 0 env' with block := mainIdx (p + 1) } := by
      rw [step_term hb1 (by simp [q1, hfi])]
      simp [Ssa.stepTerm, q1, hm, Ssa.SwitchKey.toVal, valEqExact]
      exact g1
    refine ⟨_, star_cons s1 (star1 s2), by simp [st, q1, hff], by simp [hcp], rfl, ?_, rfl, hrest⟩
    rw [hcp]; exact g2

/-- **Normal return out of the root activation**: the process ends with `x0`. -/
theorem ret_normal_root {nx : Nat} {code : Beam.Code} {q : Ssa.State} {blk : Ssa.Block}
    {args : List Nat} {f : Nat → Val} {fs : List Beam.Frame} (hnx : 0 < nx) (h : AtRet nx code q blk args f fs 0 0 0)
    (hst : StackRel nx code [] q.stack) :
    ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧
      Ssa.stepSsa (prog nx code) q' = .done (.val (f 0)) := by
  generalize hqs : q.stack = stk at hst
  cases hst with
  | root fr hff hbi hfd hfe =>
    obtain ⟨env1, e1, e2⟩ := setVs_range fr.env (nx + 4) id (fun a b h => h) _
      (retVals_length nx f (encF fs) 0 0 0)
    have s1 := step_ret h fr [] hqs env1 (by rw [hfd]; simpa [rootRets] using e1)
    obtain ⟨g1, g2, g3, g4, g5⟩ := retVals_get nx f (encF fs) 0 0 0
    have hm : env1 (nx + 1) = some (.int 0) := by
      have := e2 (nx + 1) (by omega); simpa [g3] using this
    have h0 : env1 0 = some (f 0) := by
      have := e2 0 (by omega); simpa [g1 0 hnx] using this
    let q1 : Ssa.State := ⟨fr.func, fr.block, fr.ip, env1, [], q.reds⟩
    have hsw : Ssa.stepSsa (prog nx code) q1 = .next none ⟨0, 1, 0, env1, [], q.reds⟩ := by
      rcases hbi with ⟨hb, hi⟩ | ⟨hb, hi⟩
      · rw [step_term (blk := ⟨[], [.callDirect (rootRets nx) 1 [] none], rootSwitch nx⟩)
          (by simp [q1, hff, hb, blockOf_root, rootFunc]) (by simp [q1, hi])]
        simp [rootSwitch, Ssa.stepTerm, hm, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge,
          Ssa.getVs, Ssa.enterBlock, blockOf_root, rootFunc, Ssa.setVs, q1, hff]
      · rw [step_term (blk := ⟨[], [.constAtom (nx + 4) atomFalse,
            .callDirect (rootRets nx) 1 (rootCallArgs nx) none], rootSwitch nx⟩)
          (by simp [q1, hff, hb, blockOf_root, rootFunc]) (by simp [q1, hi])]
        simp [rootSwitch, Ssa.stepTerm, hm, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge,
          Ssa.getVs, Ssa.enterBlock, blockOf_root, rootFunc, Ssa.setVs, q1, hff]
    refine ⟨_, star_cons s1 (star1 hsw), ?_⟩
    rw [step_term (blk := ⟨[], [], .ret [0]⟩) (by simp [blockOf_root, rootFunc]) rfl]
    simp [Ssa.stepTerm, Ssa.getVs, h0]

theorem callAux (nx : Nat) (code : Beam.Code) {p a l : Nat} (hc : code[p]? = some (.call a l)) :
    Ssa.blockOf (prog nx code) 1 (auxIdx p 0) = some
      ⟨[], [], .switch (retId nx p (nx + 2)) [(.small 0, auxIdx p 1, [])] (auxIdx p 2) []⟩ ∧
    Ssa.blockOf (prog nx code) 1 (auxIdx p 1) = some
      ⟨[], [], dispatch code nx (retId nx p (nx + 3)) (svRet nx p)⟩ ∧
    Ssa.blockOf (prog nx code) 1 (auxIdx p 2) = some
      ⟨[], [prim [tmp nx p 11] .dec [retId nx p (nx + 2)] none],
        .ret ((svRet nx p).args nx ++ [retId nx p (nx + 1), tmp nx p 11, retId nx p (nx + 3)])⟩ := by
  have hp := Nat.le_of_lt (pc_lt_of_get hc)
  refine ⟨?_, ?_, ?_⟩ <;> rw [blockOf_aux nx code hp (by decide)] <;> simp [auxBlk, hc]

/-- **Unwinding return**: drop `r + 1` return points, then resume at handler pc `t`. -/
theorem ret_unwind {nx : Nat} {code : Beam.Code} (hnx : 0 < nx) :
    ∀ (cs : List Beam.Cont) (frs : List Ssa.Frame), StackRel nx code cs frs →
    ∀ (q : Ssa.State) (blk : Ssa.Block) (args : List Nat) (f : Nat → Val)
      (fs : List Beam.Frame) (r t : Nat), q.stack = frs →
      AtRet nx code q blk args f fs 1 r t → t < code.size →
      ∃ q', Star (ssaLTS (prog nx code)) q [] q' ∧ q'.func = 1 ∧ q'.block = mainIdx t ∧
        q'.ip = 0 ∧ Holds nx q'.env (svOf nx t) (fun i => some (f i)) fs ∧ q'.reds = q.reds ∧
        StackRel nx code (cs.drop (r + 1)) q'.stack := by
  intro cs frs hst
  induction hst with
  | root fr hff hbi hfd hfe =>
    intro q blk args f fs r t hqs h ht
    obtain ⟨env1, e1, e2⟩ := setVs_range fr.env (nx + 4) id (fun a b h => h) _
      (retVals_length nx f (encF fs) 1 r t)
    have s1 := step_ret h fr [] hqs env1 (by rw [hfd]; simpa [rootRets] using e1)
    obtain ⟨g1, g2, g3, g4, g5⟩ := retVals_get nx f (encF fs) 1 r t
    have hm : env1 (nx + 1) = some (.int 1) := by have := e2 (nx + 1) (by omega); simpa [g3] using this
    let q2 : Ssa.State := ⟨0, 2, 0, env1, [], q.reds⟩
    have hsw : Ssa.stepSsa (prog nx code) ⟨fr.func, fr.block, fr.ip, env1, [], q.reds⟩ =
        .next none q2 := by
      rcases hbi with ⟨hb, hi⟩ | ⟨hb, hi⟩
      · rw [step_term (blk := ⟨[], [.callDirect (rootRets nx) 1 [] none], rootSwitch nx⟩)
          (by simp [hff, hb, blockOf_root, rootFunc]) (by simp [hi])]
        simp [rootSwitch, Ssa.stepTerm, hm, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge,
          Ssa.getVs, Ssa.enterBlock, blockOf_root, rootFunc, Ssa.setVs, q2, hff]
      · rw [step_term (blk := ⟨[], [.constAtom (nx + 4) atomFalse,
            .callDirect (rootRets nx) 1 (rootCallArgs nx) none], rootSwitch nx⟩)
          (by simp [hff, hb, blockOf_root, rootFunc]) (by simp [hi])]
        simp [rootSwitch, Ssa.stepTerm, hm, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge,
          Ssa.getVs, Ssa.enterBlock, blockOf_root, rootFunc, Ssa.setVs, q2, hff]
    have hb2 : Ssa.blockOf (prog nx code) q2.func q2.block = some ⟨[], [.constAtom (nx + 4) atomFalse,
        .callDirect (rootRets nx) 1 (rootCallArgs nx) none], rootSwitch nx⟩ := by
      simp [q2, blockOf_root, rootFunc]
    have s3 := step_set (q := q2) (d := nx + 4) (v := .atom atomFalse) hb2 (by rfl) rfl
    -- the call arguments: registers, frames, handler pc, resume flag
    have hargs : Ssa.getVs (Ssa.setV env1 (nx + 4) (.atom atomFalse)) (rootCallArgs nx) =
        some (svVals nx f (encF fs) ++ [.int (t : Int), .atom atomFalse]) := by
      have hv : ∀ i (hi : i < nx + 4), Ssa.setV env1 (nx + 4) (.atom atomFalse) i =
          some ((retVals nx f (encF fs) 1 r t)[i]'(by simp [retVals, svVals]; omega)) := by
        intro i hi; rw [setV_ne _ _ (by omega)]; exact e2 i hi
      have hregs : Ssa.getVs (Ssa.setV env1 (nx + 4) (.atom atomFalse)) (List.range (nx + 1)) =
          some (svVals nx f (encF fs)) := by
        have : svVals nx f (encF fs) = (List.range (nx + 1)).map fun i =>
            if i < nx then f i else encF fs := by
          apply List.ext_getElem (by simp [svVals])
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          by_cases hi : i < nx
          · simp [svVals, hi, List.getElem_append_left]
          · have : i = nx := by simp at h2; omega
            subst this; simp [svVals]
        have hm := getVs_map (Ssa.setV env1 (nx + 4) (.atom atomFalse)) id
          (fun i => if i < nx then f i else encF fs) (List.range (nx + 1)) (fun i hi => by
            have hi' := List.mem_range.mp hi
            simp only [id]
            rw [hv i (by omega)]
            by_cases h : i < nx
            · simp [h, g1 i h]
            · have : i = nx := by omega
              subst this; simp [g2])
        rw [List.map_id] at hm
        rw [this]; exact hm
      simp only [rootCallArgs]
      refine getVs_append _ _ _ _ _ hregs ?_
      simp [Ssa.getVs, hv (nx + 3) (by omega), g5, setV_same]
    obtain ⟨envD, -, hset, hok⟩ := enter_func1 nx code _ _ f fs t (.atom atomFalse) hargs
    let q3 : Ssa.State := st q2 (q2.ip + 1) (Ssa.setV env1 (nx + 4) (.atom atomFalse))
    let qD : Ssa.State := ⟨1, 0, 0, envD, [⟨0, 2, 2, Ssa.setV env1 (nx + 4) (.atom atomFalse),
      rootRets nx, none⟩], q.reds⟩
    have s4 : Ssa.stepSsa (prog nx code) q3 = .next none qD := by
      rw [step_instr (q := q3) hb2 (by rfl)]
      simp [Ssa.stepInstr, q3, st, hargs, blockOf_entry, hset, qD, q2]
    obtain ⟨q', h1, h2, h3, h4, h5, h6, h7⟩ := entry_resume (hok _ _) ht
    refine ⟨q', star_cons s1 (star_cons hsw (star_cons s3 (star_cons s4 h1))), h2, h3, h4, h5,
      by rw [h6], ?_⟩
    rw [h7]
    exact StackRel.root _ rfl (Or.inr ⟨rfl, rfl⟩) rfl rfl
  | call c cs fr frs p a l t0 hcp hcode hl hff hfb hfi hfd hfe hrest ih =>
    intro q blk args f fs r t hqs h ht
    obtain ⟨env1, e1, hh, hm, hr, htv, hregs⟩ := ret_bind nx p fr.env f fs 1 r t
    have s1 := step_ret h fr frs hqs env1 (by rw [hfd]; exact e1)
    obtain ⟨hA0, hA1, hA2⟩ := callAux nx code hcode
    let q1 : Ssa.State := ⟨fr.func, fr.block, fr.ip, env1, frs, q.reds⟩
    have hb1 : Ssa.blockOf (prog nx code) q1.func q1.block =
        Ssa.blockOf (prog nx code) 1 (mainIdx p) := by simp [q1, hff, hfb]
    rw [callFrame_blk (nx := nx) hcode hl] at hb1
    let qa : Ssa.State := { q1 with block := auxIdx p 0, ip := 0 }
    have s2 : Ssa.stepSsa (prog nx code) q1 = .next none qa := by
      rw [step_term hb1 (by simp [q1, hfi])]
      simp [Ssa.stepTerm, q1, hm, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge, Ssa.getVs,
        Ssa.enterBlock, hff, hA0, Ssa.setVs, qa]
    have hba : Ssa.blockOf (prog nx code) qa.func qa.block =
        Ssa.blockOf (prog nx code) 1 (auxIdx p 0) := by simp [qa, q1, hff]
    rw [hA0] at hba
    by_cases hr0 : r = 0
    · subst hr0
      let qb : Ssa.State := { q1 with block := auxIdx p 1, ip := 0 }
      have s3 : Ssa.stepSsa (prog nx code) qa = .next none qb := by
        rw [step_term hba rfl]
        simp [Ssa.stepTerm, qa, q1, hr, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge, Ssa.getVs,
          Ssa.enterBlock, hff, hA1, Ssa.setVs, qb]
      have hbb : Ssa.blockOf (prog nx code) qb.func qb.block =
          Ssa.blockOf (prog nx code) 1 (auxIdx p 1) := by simp [qb, q1, hff]
      rw [hA1] at hbb
      obtain ⟨env', g1, g2⟩ := dispatch_main (q := qb) (tv := retId nx p (nx + 3)) (tpc := t)
        hbb rfl rfl (by simp [qb, q1, hff]) (by simpa [qb, q1] using htv) ht hh
      refine ⟨_, star_cons s1 (star_cons s2 (star_cons s3 (star1 g1))), by simp [st, qb, q1, hff],
        rfl, rfl, g2, rfl, ?_⟩
      simpa using hrest
    · let qc : Ssa.State := { q1 with block := auxIdx p 2, ip := 0 }
      have s3 : Ssa.stepSsa (prog nx code) qa = .next none qc := by
        rw [step_term hba rfl]
        have hne : ¬ ((0 : Int) = (r : Int)) := by omega
        simp [Ssa.stepTerm, qa, q1, hr, Ssa.SwitchKey.toVal, valEqExact, Ssa.gotoEdge, Ssa.getVs,
          Ssa.enterBlock, hff, hA2, Ssa.setVs, qc, hne]
      have hbc : Ssa.blockOf (prog nx code) qc.func qc.block =
          Ssa.blockOf (prog nx code) 1 (auxIdx p 2) := by simp [qc, q1, hff]
      rw [hA2] at hbc
      have s4 := step_prim1 (q := qc) (vs := [.int (r : Int)]) (v := .int ((r - 1 : Nat) : Int)) hbc
        (by rfl) (by simp [Ssa.getVs, qc, q1, hr]) (by simp [prog, opSem]; omega)
      let qd := st qc (qc.ip + 1) (Ssa.setV qc.env (tmp nx p 11) (.int ((r - 1 : Nat) : Int)))
      have hret : AtRet nx code qd ⟨[], [prim [tmp nx p 11] .dec [retId nx p (nx + 2)] none],
          .ret ((svRet nx p).args nx ++ [retId nx p (nx + 1), tmp nx p 11, retId nx p (nx + 3)])⟩
          ((svRet nx p).args nx ++ [retId nx p (nx + 1), tmp nx p 11, retId nx p (nx + 3)])
          f fs 1 (r - 1 : Nat) t := by
        refine ⟨by simp [qd, qc, q1, hff], hbc, rfl, rfl, ?_⟩
        have hF := hh.2
        simp only [qd, qc, q1, st_env, retVals]
        refine getVs_append _ _ _ _ _ (getVs_sv _ nx (svRet nx p) f _ (fun i hi => ?_) ?_) ?_
        · simp only [svRet]; rw [setV_ne _ _ (by ids)]; exact hregs i hi
        · simp only [svRet]; rw [setV_ne _ _ (by ids)]; exact hF
        · have h1' : Ssa.setV env1 (tmp nx p 11) (.int ((r - 1 : Nat) : Int)) (retId nx p (nx + 1)) =
              some (.int 1) := by rw [setV_ne _ _ (by ids)]; exact hm
          have h3' : Ssa.setV env1 (tmp nx p 11) (.int ((r - 1 : Nat) : Int)) (retId nx p (nx + 3)) =
              some (.int t) := by rw [setV_ne _ _ (by ids)]; exact htv
          simp [Ssa.getVs, h1', h3', setV_same]
      obtain ⟨q', h1, h2, h3, h4, h5, h6, h7⟩ := ih qd _ _ f fs (r - 1) t (by simp [qd, qc, q1, st]) hret ht
      refine ⟨q', star_cons s1 (star_cons s2 (star_cons s3 (star_cons s4 h1))), h2, h3, h4, h5,
        by rw [h6]; simp [qd, qc, q1], ?_⟩
      have : r - 1 + 1 = r := by omega
      rw [this] at h7
      simpa using h7

end BeamcProofs.Sim.BeamToSsa
