/-
  **First cross-layer simulation: BEAM → CoreSSA** (`Spec.Mach.SimBeamToSsa`).

  For BEAM code in the covered subset (`Supported nx code`: x registers below `nx`, the
  instructions listed in `Sim/BeamToSsa/Defs.lean`), the CoreSSA program `prog nx code`
  forward-simulates the BEAM reference interpreter (`Spec.Beam.stepBeam`) under the relation
  `Rel nx code`: every BEAM step is matched by CoreSSA steps with the **same observable trace**
  (the scheduler yields of the reduction points: calls, tail calls and backward jumps / branches
  each execute `RedsCheck 1`), and every terminating BEAM run ends with the **same outcome**
  (return value or uncaught exception) in CoreSSA.

  Main results: `beamToSsa_sim` (the `ForwardSim` instance), `init_rel` (every BEAM start state
  without frames has a related CoreSSA state), `beamToSsa_trace` and `beamToSsa_outcome`.
-/
import BeamcProofs.Sim.BeamToSsa.StepMove
import BeamcProofs.Sim.BeamToSsa.StepData
import BeamcProofs.Sim.BeamToSsa.StepTest
import BeamcProofs.Sim.BeamToSsa.StepArith
import BeamcProofs.Sim.BeamToSsa.StepRaise
import BeamcProofs.Sim.BeamToSsa.StepCall

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS beamLTS Obs ForwardSim SimBeamToSsa)

/-- Every BEAM state of supported code is simulated one step at a time. -/
theorem simStep_all {nx : Nat} {code : Beam.Code} (hsup : Supported nx code) (hnx : 0 < nx)
    {s : Beam.State} {q : Ssa.State} (hR : Rel nx code s q) : SimStep nx code s q := by
  cases hc : code[s.pc]? with
  | none =>
    refine ⟨?_, ?_⟩ <;> intro _ <;> simp [Beam.stepBeam, hc]
  | some ins =>
    have hs := hsup s.pc ins hc
    cases ins with
    | label l => exact sim_label hR hc
    | funcInfo a b c => exact sim_funcInfo hR hc
    | intCodeEnd => exact sim_intCodeEnd hc
    | move src d =>
      cases d with
      | x d => exact sim_move hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | call a l => exact sim_call hR hc
    | callOnly a l => exact sim_callOnly hR hc
    | ret => exact sim_ret hnx hR hc
    | jump l => exact sim_jump hR hc
    | isEqExact f a b => exact sim_isEqExact hR hc hs
    | isNeExact f a b => exact sim_isNeExact hR hc hs
    | isLt f a b => exact sim_isLt hR hc hs
    | isGe f a b => exact sim_isGe hR hc hs
    | isInteger f a => exact sim_isInteger hR hc hs
    | isAtom f a => exact sim_isAtom hR hc hs
    | isNil f a => exact sim_isNil hR hc hs
    | isTuple f a => exact sim_isTuple hR hc hs
    | isNonemptyList f a => exact sim_isNonemptyList hR hc hs
    | getTupleElement a i d =>
      cases d with
      | x d => exact sim_getTupleElement hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | putTuple2 d es =>
      cases d with
      | x d => exact sim_putTuple2 hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | getList a h t =>
      cases h with
      | x h =>
        cases t with
        | x t => exact sim_getList hR hc hs
        | y _ => simp [supInstr, supX] at hs
      | y _ => simp [supInstr, supX] at hs
    | getHd a d =>
      cases d with
      | x d => exact sim_getHd hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | getTl a d =>
      cases d with
      | x d => exact sim_getTl hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | putList a b d =>
      cases d with
      | x d => exact sim_putList hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | add f a b d =>
      cases d with
      | x d => exact sim_add hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | sub f a b d =>
      cases d with
      | x d => exact sim_sub hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | mul f a b d =>
      cases d with
      | x d => exact sim_mul hR hc hs
      | y _ => simp [supInstr, supX] at hs
    | badmatch a => exact sim_badmatch hR hc hs
    | caseEnd a => exact sim_caseEnd hR hc hs
    | raise c a => exact sim_raise hR hc hs
    | callLast _ _ _ => simp [supInstr] at hs
    | allocate _ _ => simp [supInstr] at hs
    | deallocate _ => simp [supInstr] at hs
    | testArity _ _ _ => simp [supInstr] at hs
    | selectVal _ _ _ => simp [supInstr] at hs
    | tryEnter _ _ => simp [supInstr] at hs
    | tryEnd _ => simp [supInstr] at hs
    | tryCase _ => simp [supInstr] at hs

/-- **BEAM → CoreSSA forward simulation** (`SimBeamToSsa code (prog nx code) (Rel nx code)`). -/
theorem beamToSsa_sim {nx : Nat} {code : Beam.Code} (hsup : Supported nx code) (hnx : 0 < nx) :
    SimBeamToSsa code (prog nx code) (Rel nx code) := by
  constructor
  · rintro s q hR e s' ⟨ev, hstep, rfl⟩
    exact (simStep_all hsup hnx hR).1 ev s' hstep
  · intro s q o hR hfin
    exact (simStep_all hsup hnx hR).2 o hfin

/-- The CoreSSA start state of a BEAM state without frames or pending returns. -/
def initState (nx : Nat) (code : Beam.Code) (s : Beam.State) (env : Ssa.Env) : Ssa.State :=
  ⟨1, mainIdx s.pc, 0, env, [⟨0, 0, 1, fun _ => none, List.range nx, none⟩], s.reds⟩

/-- Every BEAM start state (no frames, no pending returns) has a related CoreSSA state: the
registers bound in the main block of its pc (undefined BEAM registers hold `[]`). -/
theorem init_rel (nx : Nat) (code : Beam.Code) (s : Beam.State) (hfr : s.frames = [])
    (hcs : s.conts = []) : ∃ q, Rel nx code s q := by
  let f : Nat → Val := fun i => (s.xs i).getD .nil
  obtain ⟨env, -, henv⟩ := setVs_regs (fun _ => none) nx s.pc f
  refine ⟨initState nx code s env, hfr, rfl, rfl, rfl, ⟨f, henv, ?_⟩, rfl, ?_⟩
  · intro i _ w h; simp [f, h]
  · rw [hcs]; exact StackRel.root _ rfl rfl rfl rfl rfl

/-- **Trace preservation**: every observable trace of the BEAM reference interpreter from a
start state is a trace of the translated CoreSSA program from a related state. -/
theorem beamToSsa_trace {nx : Nat} {code : Beam.Code} (hsup : Supported nx code) (hnx : 0 < nx)
    {s0 s : Beam.State} {tr : List Obs} (hs : Star (beamLTS code) s0 tr s) {q0 : Ssa.State}
    (h0 : Rel nx code s0 q0) :
    ∃ q, Star (ssaLTS (prog nx code)) q0 tr q ∧ Rel nx code s q :=
  (beamToSsa_sim hsup hnx).trace_preserved hs q0 h0

/-- **Outcome preservation**: a BEAM run that returns a value or ends with an exception is
matched by a CoreSSA run with the same trace and the same outcome. -/
theorem beamToSsa_outcome {nx : Nat} {code : Beam.Code} (hsup : Supported nx code) (hnx : 0 < nx)
    {s0 s : Beam.State} {tr : List Obs} {o : Outcome} (hs : Star (beamLTS code) s0 tr s)
    (hf : (beamLTS code).final s o) (hfr : s0.frames = []) (hcs : s0.conts = []) :
    ∃ q0, Rel nx code s0 q0 ∧ ∃ q, Star (ssaLTS (prog nx code)) q0 tr q ∧
      (ssaLTS (prog nx code)).final q o := by
  obtain ⟨q0, h0⟩ := init_rel nx code s0 hfr hcs
  exact ⟨q0, h0, (beamToSsa_sim hsup hnx).outcome_preserved hs hf q0 h0⟩

end BeamcProofs.Sim.BeamToSsa
