/-
  The BEAM-to-CoreSSA reference translation forward-simulates every constructor of
  `Beam.Instr`. The bound `nx` sizes the supplied x-register vector. The encoded
  frame stack carries y registers and handlers through calls, returns and branches.
  Calls and taken backward edges reproduce the BEAM reduction and yield exactly.
-/
import BeamcProofs.Sim.BeamToSsa.StepArith
import BeamcProofs.Sim.BeamToSsa.StepCall
import BeamcProofs.Sim.BeamToSsa.StepData
import BeamcProofs.Sim.BeamToSsa.StepMove
import BeamcProofs.Sim.BeamToSsa.StepSelect
import BeamcProofs.Sim.BeamToSsa.StepTest
import BeamcProofs.Sim.BeamToSsa.StepTuple

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS beamLTS Obs SimBeamToSsa)

theorem simStep_all {nx code} (hsup : Supported nx code) {s : Beam.State} {q : Ssa.State}
    (hR : Rel nx code s q) : SimStep nx code s q := by
  obtain ⟨hnx, hok⟩ := hsup
  cases hc : code[s.pc]? with
  | none =>
    simpa only [SimStep, Beam.stepBeam, hc] using (SimResult.stuck (nx := nx) (code := code) (q := q))
  | some ins =>
    have hs := hok s.pc ins hc
    cases ins with
    | label l => exact sim_label hR hc
    | funcInfo m f a => exact sim_funcInfo hnx hR hc
    | intCodeEnd =>
      simpa only [SimStep, Beam.stepBeam, hc] using (SimResult.stuck (nx := nx) (code := code) (q := q))
    | move a d => exact sim_move hR hc (Bool.and_eq_true_iff.mp hs).1
    | call a l => exact sim_call hR hc
    | callOnly a l => exact sim_callOnly hR hc
    | callLast a l n => exact sim_callLast hR hc
    | ret => exact sim_ret (by omega) hR hc
    | allocate n l => exact sim_allocate hR hc
    | deallocate n => exact sim_deallocate hR hc
    | jump l => exact sim_jump hR hc
    | isEqExact l a b => exact sim_isEqExact hR hc hs
    | isNeExact l a b => exact sim_isNeExact hR hc hs
    | isLt l a b => exact sim_isLt hR hc hs
    | isGe l a b => exact sim_isGe hR hc hs
    | isInteger l a => exact sim_isInteger hR hc hs
    | isAtom l a => exact sim_isAtom hR hc hs
    | isNil l a => exact sim_isNil hR hc hs
    | isTuple l a => exact sim_isTuple hR hc hs
    | isNonemptyList l a => exact sim_isNonemptyList hR hc hs
    | testArity l a n => exact sim_testArity hR hc hs
    | selectVal a l table => exact sim_selectVal hR hc hs
    | getTupleElement a i d => exact sim_getTupleElement hR hc (Bool.and_eq_true_iff.mp hs).1
    | putTuple2 d es => exact sim_putTuple2 hR hc (Bool.and_eq_true_iff.mp hs).2
    | getList a h t => exact sim_getList hR hc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1
    | getHd a d => exact sim_getHd hR hc (Bool.and_eq_true_iff.mp hs).1
    | getTl a d => exact sim_getTl hR hc (Bool.and_eq_true_iff.mp hs).1
    | putList a b d =>
      obtain ⟨⟨ha, hb⟩, -⟩ := Bool.and_eq_true_iff.mp hs |>.imp Bool.and_eq_true_iff.mp id
      exact sim_putList hR hc ha hb
    | add l a b d =>
      obtain ⟨⟨ha, hb⟩, -⟩ := Bool.and_eq_true_iff.mp hs |>.imp Bool.and_eq_true_iff.mp id
      exact sim_add hnx hR hc ha hb
    | sub l a b d =>
      obtain ⟨⟨ha, hb⟩, -⟩ := Bool.and_eq_true_iff.mp hs |>.imp Bool.and_eq_true_iff.mp id
      exact sim_sub hnx hR hc ha hb
    | mul l a b d =>
      obtain ⟨⟨ha, hb⟩, -⟩ := Bool.and_eq_true_iff.mp hs |>.imp Bool.and_eq_true_iff.mp id
      exact sim_mul hnx hR hc ha hb
    | badmatch a => exact sim_badmatch hnx hR hc hs
    | caseEnd a => exact sim_caseEnd hnx hR hc hs
    | raise cls a => exact sim_raise hnx hR hc hs
    | tryEnter y l => exact sim_tryEnter hR hc
    | tryEnd y => exact sim_tryEnd hR hc
    | tryCase y => exact sim_tryCase hR hc

/-- BEAM-to-CoreSSA forward simulation, including the exact yield trace of each source step. -/
theorem beamToSsa_sim {nx code} (hsup : Supported nx code) :
    SimBeamToSsa code (prog nx code) (Rel nx code) := by
  constructor
  · rintro s q hR e s' ⟨ev, hstep, rfl⟩
    exact (simStep_all hsup hR).1 ev s' hstep
  · intro s q o hR hfin
    exact (simStep_all hsup hR).2 o hfin

/-- Every BEAM state without pending returns has a corresponding CoreSSA start state.
Undefined x registers may be filled with `[]`. -/
theorem init_rel (nx : Nat) (code : Beam.Code) (s : Beam.State)
    (hcs : s.conts = []) : ∃ q, Rel nx code s q := by
  let f : Nat → Val := fun i => (s.xs i).getD .nil
  obtain ⟨env, -, henv, hF⟩ := setVs_sv (fun _ => none) nx s.pc f (encF s.frames)
  let fr : Ssa.Frame := ⟨0, 0, 1, fun _ => none, rootRets nx, none⟩
  let q : Ssa.State := ⟨1, mainIdx s.pc, 0, env, [fr], s.reds⟩
  refine ⟨q, rfl, rfl, rfl, ⟨f, henv, ?_⟩, hF, rfl, ?_⟩
  · intro i _ v hv
    simp [f, hv]
  · rw [hcs]
    exact StackRel.root fr rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl

/-- Every BEAM trace is reproduced by CoreSSA from a related state. -/
theorem beamToSsa_trace {nx code} (hsup : Supported nx code)
    {s0 s : Beam.State} {tr : List Obs} (hs : Star (beamLTS code) s0 tr s)
    {q0 : Ssa.State} (h0 : Rel nx code s0 q0) :
    ∃ q, Star (ssaLTS (prog nx code)) q0 tr q ∧ Rel nx code s q :=
  (beamToSsa_sim hsup).trace_preserved hs q0 h0

/-- A terminating BEAM execution is matched with the same trace and outcome. -/
theorem beamToSsa_outcome {nx code} (hsup : Supported nx code)
    {s0 s : Beam.State} {tr : List Obs} {o : Outcome} (hs : Star (beamLTS code) s0 tr s)
    (hf : (beamLTS code).final s o) (hcs : s0.conts = []) :
    ∃ q0, Rel nx code s0 q0 ∧ ∃ q, Star (ssaLTS (prog nx code)) q0 tr q ∧
      (ssaLTS (prog nx code)).final q o := by
  obtain ⟨q0, h0⟩ := init_rel nx code s0 hcs
  exact ⟨q0, h0, (beamToSsa_sim hsup).outcome_preserved hs hf q0 h0⟩

end BeamcProofs.Sim.BeamToSsa
