/-
  The call protocol of the translation: entering function 1 (charging the call's reduction,
  or resuming at an exception handler), normal returns (`mode = 0`), and exception unwinding
  across activations (`mode = 1`, `r` more return points to drop, handler pc `t`).
-/
import BeamcProofs.Sim.BeamToSsa.Common

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-! ## Entering function 1 -/

theorem entry_bind (nx : Nat) (code : Beam.Code) (f : Nat → Val) (F : Val) (t : Nat) (fl : Val) :
    ∃ envD, Ssa.setVs (fun _ => none) (entryBlk nx code).params
        (svVals nx f F ++ [.int (t : Int), fl]) = some envD ∧
      (∀ i < nx, envD (rid (entryPc code) i) = some (f i)) ∧
      envD (fid nx (entryPc code)) = some F ∧
      envD (tmp nx (entryPc code) 16) = some (.int (t : Int)) ∧
      envD (tmp nx (entryPc code) 17) = some fl := by
  obtain ⟨envA, h1, h2, h3⟩ := setVs_sv (fun _ => none) nx (entryPc code) f F
  refine ⟨Ssa.setV (Ssa.setV envA (tmp nx (entryPc code) 16) (.int (t : Int)))
      (tmp nx (entryPc code) 17) fl, ?_, fun i hi => ?_, ?_, ?_, setV_same _ _ _⟩
  · simp only [entryBlk]
    rw [setVs_append _ _ _ _ _ (by simp [SV.args, svVals]), h1]
    rfl
  · rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids)]; exact h2 i hi
  · rw [setV_ne _ _ (by ids), setV_ne _ _ (by ids)]; exact h3
  · rw [setV_ne _ _ (by ids)]; exact setV_same _ _ _

/-- The entry state of function 1 holding registers `f`, frames `fs`, target `t`, flag `fl`. -/
structure EntryOK (nx : Nat) (code : Beam.Code) (qD : Ssa.State) (f : Nat → Val)
    (fs : List Beam.Frame) (t : Nat) (fl : Val) : Prop where
  func : qD.func = 1
  block : qD.block = 0
  ip : qD.ip = 0
  regs : ∀ i < nx, qD.env (rid (entryPc code) i) = some (f i)
  frames : qD.env (fid nx (entryPc code)) = some (encF fs)
  target : qD.env (tmp nx (entryPc code) 16) = some (.int (t : Int))
  flag : qD.env (tmp nx (entryPc code) 17) = some fl

/-- A call: charge one reduction like BEAM's `takeRed`, then go to the main block of `t`. -/
theorem entry_call {nx : Nat} {code : Beam.Code} {qD : Ssa.State} {f : Nat → Val} {fs} {t : Nat}
    (h : EntryOK nx code qD f fs t (.atom atomTrue)) (ht : t < code.size) :
    ∃ q', Star (ssaLTS (prog nx code)) qD
        (((Beam.takeRed qD.reds).1.map fun _ => Obs.yield).toList) q' ∧
      q'.func = 1 ∧ q'.block = mainIdx t ∧ q'.ip = 0 ∧
      Holds nx q'.env (svOf nx t) (fun i => some (f i)) fs ∧
      q'.reds = (Beam.takeRed qD.reds).2 ∧ q'.stack = qD.stack := by
  have hb : Ssa.blockOf (prog nx code) qD.func qD.block = some (entryBlk nx code) := by
    rw [h.func, h.block]; exact blockOf_entry nx code
  let qA : Ssa.State := { qD with block := auxIdx (entryPc code) 0, ip := 0 }
  have s1 : Ssa.stepSsa (prog nx code) qD = .next none qA := by
    rw [step_term hb (by rw [h.ip]; rfl)]
    simp [entryBlk, Ssa.stepTerm, h.flag, atomTrue, Ssa.gotoEdge, Ssa.getVs, Ssa.enterBlock,
      h.func, blockOf_entryAux nx code (j := 0) (by decide), entryAux, Ssa.setVs, qA]
  have hbA : Ssa.blockOf (prog nx code) qA.func qA.block = some (entryAux nx code 0) := by
    simp only [qA, h.func]; exact blockOf_entryAux nx code (by decide)
  have hh : Holds nx qA.env (svOf nx (entryPc code)) (fun i => some (f i)) fs :=
    ⟨⟨f, h.regs, fun i _ w hw => by simp at hw; exact hw.symm⟩, h.frames⟩
  have s2 := step_instr (q := qA) hbA (by rfl)
  by_cases hr0 : qD.reds = 0
  · have hlt : qA.reds < 1 := by simp [qA, hr0]
    let qB : Ssa.State := { qA with reds := 4000 - 1, ip := qA.ip + 1 }
    have s2' : Ssa.stepSsa (prog nx code) qA = .next (some .yield) qB := by
      rw [s2]; simp [Ssa.stepInstr, entryAux, hlt, qB]; rfl
    obtain ⟨env', h1, h2⟩ := dispatch_main (q := qB) (tv := tmp nx (entryPc code) 16) (tpc := t) (sv := svOf nx (entryPc code)) hbA
      (by simp [qB, qA, h.ip, entryAux]) (by simp [entryAux]) (by simp [qB, qA, h.func])
      (by simp [qB, qA, h.target]) ht hh
    refine ⟨{ st qB 0 env' with block := mainIdx t }, ?_, by simp [st, qB, qA, h.func], rfl, rfl,
      h2, ?_, rfl⟩
    · have := star_cons s1 (star_ev s2' (star1 h1))
      simpa [obs, Beam.takeRed, hr0] using this
    · simp [st, qB, Beam.takeRed, hr0, Beam.contextReds]
  · have hlt : ¬ qA.reds < 1 := by simp [qA]; omega
    let qB : Ssa.State := { qA with reds := qA.reds - 1, ip := qA.ip + 1 }
    have s2' : Ssa.stepSsa (prog nx code) qA = .next none qB := by
      rw [s2]; simp [Ssa.stepInstr, entryAux, hlt, qB]
    obtain ⟨env', h1, h2⟩ := dispatch_main (q := qB) (tv := tmp nx (entryPc code) 16) (tpc := t) (sv := svOf nx (entryPc code)) hbA
      (by simp [qB, qA, h.ip, entryAux]) (by simp [entryAux]) (by simp [qB, qA, h.func])
      (by simp [qB, qA, h.target]) ht hh
    refine ⟨{ st qB 0 env' with block := mainIdx t }, ?_, by simp [st, qB, qA, h.func], rfl, rfl,
      h2, ?_, rfl⟩
    · have := star_cons s1 (star_cons s2' (star1 h1))
      simpa [obs, Beam.takeRed, hr0] using this
    · simp [st, qB, qA, Beam.takeRed, hr0]

/-- A resumption at an exception handler: no reduction. -/
theorem entry_resume {nx : Nat} {code : Beam.Code} {qD : Ssa.State} {f : Nat → Val} {fs} {t : Nat}
    (h : EntryOK nx code qD f fs t (.atom atomFalse)) (ht : t < code.size) :
    ∃ q', Star (ssaLTS (prog nx code)) qD [] q' ∧
      q'.func = 1 ∧ q'.block = mainIdx t ∧ q'.ip = 0 ∧
      Holds nx q'.env (svOf nx t) (fun i => some (f i)) fs ∧ q'.reds = qD.reds ∧
      q'.stack = qD.stack := by
  have hb : Ssa.blockOf (prog nx code) qD.func qD.block = some (entryBlk nx code) := by
    rw [h.func, h.block]; exact blockOf_entry nx code
  let qA : Ssa.State := { qD with block := auxIdx (entryPc code) 1, ip := 0 }
  have s1 : Ssa.stepSsa (prog nx code) qD = .next none qA := by
    rw [step_term hb (by rw [h.ip]; rfl)]
    simp [entryBlk, Ssa.stepTerm, h.flag, atomTrue, atomFalse, Ssa.gotoEdge, Ssa.getVs,
      Ssa.enterBlock, h.func, blockOf_entryAux nx code (j := 1) (by decide), entryAux, Ssa.setVs, qA]
  have hbA : Ssa.blockOf (prog nx code) qA.func qA.block = some (entryAux nx code 1) := by
    simp only [qA, h.func]; exact blockOf_entryAux nx code (by decide)
  have hh : Holds nx qA.env (svOf nx (entryPc code)) (fun i => some (f i)) fs :=
    ⟨⟨f, h.regs, fun i _ w hw => by simp at hw; exact hw.symm⟩, h.frames⟩
  obtain ⟨env', h1, h2⟩ := dispatch_main (q := qA) (tv := tmp nx (entryPc code) 16) (tpc := t) (sv := svOf nx (entryPc code)) hbA
    (by simp [qA, entryAux]) (by simp [entryAux]) (by simp [qA, h.func])
    (by simp [qA, h.target]) ht hh
  exact ⟨_, star_cons s1 (star1 h1), by simp [st, qA, h.func], rfl, rfl, h2, rfl, rfl⟩

/-- Calling function 1 (`CallDirect` / `TailCallDirect`) binds an `EntryOK` state. -/
theorem enter_func1 (nx : Nat) (code : Beam.Code) (env : Ssa.Env) (args : List Nat)
    (f : Nat → Val) (fs : List Beam.Frame) (t : Nat) (fl : Val)
    (ha : Ssa.getVs env args = some (svVals nx f (encF fs) ++ [.int (t : Int), fl])) :
    ∃ envD, Ssa.getVs env args = some (svVals nx f (encF fs) ++ [.int (t : Int), fl]) ∧
      Ssa.setVs (fun _ => none) (entryBlk nx code).params
        (svVals nx f (encF fs) ++ [.int (t : Int), fl]) = some envD ∧
      ∀ (stk : List Ssa.Frame) (r : Nat),
        EntryOK nx code ⟨1, 0, 0, envD, stk, r⟩ f fs t fl := by
  obtain ⟨envD, e1, e2, e3, e4, e5⟩ := entry_bind nx code f (encF fs) t fl
  exact ⟨envD, ha, e1, fun stk r => ⟨rfl, rfl, rfl, e2, e3, e4, e5⟩⟩

/-! ## Returns -/

/-- The value of each result id after binding `rets` (or the root's result ids). -/
theorem setVs_range (env : Ssa.Env) (n : Nat) (g : Nat → Nat) (hg : ∀ a b, g a = g b → a = b)
    (vals : List Val) (hl : vals.length = n) :
    ∃ env', Ssa.setVs env ((List.range n).map g) vals = some env' ∧
      ∀ i (hi : i < n), env' (g i) = some (vals[i]'(by omega)) := by
  obtain ⟨env', h1, h2⟩ := setVs_map env g (fun i => vals.getD i .nil) (List.range n)
    List.nodup_range (fun a _ b _ h => hg a b h)
  have hv : (List.range n).map (fun i => vals.getD i .nil) = vals := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [hv] at h1
  refine ⟨env', h1, fun i hi => ?_⟩
  rw [h2 i (List.mem_range.mpr hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < vals.length by omega)]

/-- The return vector of function 1. -/
def retVals (nx : Nat) (f : Nat → Val) (F : Val) (m r t : Int) : List Val :=
  svVals nx f F ++ [.int m, .int r, .int t]

theorem retVals_length (nx : Nat) (f : Nat → Val) (F : Val) (m r t : Int) :
    (retVals nx f F m r t).length = nx + 4 := by
  simp [retVals, svVals]

theorem retVals_get (nx : Nat) (f : Nat → Val) (F : Val) (m r t : Int) :
    (∀ i (hi : i < nx), (retVals nx f F m r t)[i]'(by simp [retVals, svVals]; omega) = f i) ∧
    (retVals nx f F m r t)[nx]'(by simp [retVals, svVals]) = F ∧
    (retVals nx f F m r t)[nx + 1]'(by simp [retVals, svVals]) = .int m ∧
    (retVals nx f F m r t)[nx + 2]'(by simp [retVals, svVals]) = .int r ∧
    (retVals nx f F m r t)[nx + 3]'(by simp [retVals, svVals]) = .int t := by
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [retVals, svVals, List.getElem_append_left, List.getElem_append_right, *]

/-- After a return into a call frame of `p`, the result ids hold the return vector. -/
theorem ret_bind (nx p : Nat) (env : Ssa.Env) (f : Nat → Val) (fs : List Beam.Frame) (m r t : Int) :
    ∃ env', Ssa.setVs env (rets nx p) (retVals nx f (encF fs) m r t) = some env' ∧
      Holds nx env' (svRet nx p) (fun i => some (f i)) fs ∧
      env' (retId nx p (nx + 1)) = some (.int m) ∧ env' (retId nx p (nx + 2)) = some (.int r) ∧
      env' (retId nx p (nx + 3)) = some (.int t) ∧
      ∀ i < nx, env' (retId nx p i) = some (f i) := by
  obtain ⟨env', h1, h2⟩ := setVs_range env (nx + 4) (retId nx p)
    (fun a b h => by simpa [retId, rid, Nat.pair_eq_pair] using h) _ (retVals_length nx f (encF fs) m r t)
  obtain ⟨g1, g2, g3, g4, g5⟩ := retVals_get nx f (encF fs) m r t
  have e0 : ∀ i < nx, env' (retId nx p i) = some (f i) := fun i hi => by
    rw [h2 i (by omega), g1 i hi]
  refine ⟨env', h1, ⟨⟨f, e0, fun i _ w hw => by simp at hw; exact hw.symm⟩, ?_⟩, ?_, ?_, ?_, e0⟩
  · show env' (retId nx p nx) = _; rw [h2 nx (by omega), g2]
  · rw [h2 (nx + 1) (by omega), g3]
  · rw [h2 (nx + 2) (by omega), g4]
  · rw [h2 (nx + 3) (by omega), g5]

end BeamcProofs.Sim.BeamToSsa
