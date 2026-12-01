/-
  CoreSSA to an allocated reference machine. Value ids are replaced by register
  and slot operands, and live values are related across block moves and suspended
  calls. Physical Eterm words enter the proof through the safepoint root view.
-/
import BeamcProofs.Sim.SsaToMach.Simulation
import BeamcProofs.Sim.SsaToMach.Initial
import BeamcProofs.Sim.SsaToMach.Preemption
import BeamcProofs.Sim.SsaToMach.GC
import BeamcProofs.Sim.SsaToMach.RegCheck
import BeamcProofs.Sim.SsaToMach.Fixnum
import BeamcProofs.Sim.BeamToSsa

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (LTS Star Obs ForwardSim beamLTS CompilerCorrect SimMachToIsa compilerCorrect_of)

abbrev SimBeamToMach (code : Beam.Code) (M : LTS) (R : Beam.State → M.St → Prop) :=
  ForwardSim (beamLTS code) M R

def BeamRel (nx : Nat) (code : Beam.Code) (a : Layout) (s : Beam.State) (m : State) : Prop :=
  ∃ q, BeamToSsa.Rel nx code s q ∧ Rel (BeamToSsa.prog nx code) a q m

/-- Compose the full BEAM reference translation with allocation and machine lowering. -/
theorem beamToMach_sim {nx : Nat} {code : Beam.Code} {a : Layout}
    (hs : BeamToSsa.Supported nx code) (ha : Checked (BeamToSsa.prog nx code) a) :
    SimBeamToMach code (machLTS (lower (BeamToSsa.prog nx code) a.place)) (BeamRel nx code a) :=
  (BeamToSsa.beamToSsa_sim hs).comp (ssaToMach_sim ha)

theorem beamToMach_trace {nx : Nat} {code : Beam.Code} {a : Layout}
    (hs : BeamToSsa.Supported nx code) (ha : Checked (BeamToSsa.prog nx code) a)
    {s0 s : Beam.State} {tr : List Obs} (h : Star (beamLTS code) s0 tr s) {m0 : State}
    (h0 : BeamRel nx code a s0 m0) :
    ∃ m, Star (machLTS (lower (BeamToSsa.prog nx code) a.place)) m0 tr m ∧ BeamRel nx code a s m :=
  (beamToMach_sim hs ha).trace_preserved h m0 h0

theorem beamToMach_outcome {nx : Nat} {code : Beam.Code} {a : Layout}
    (hs : BeamToSsa.Supported nx code) (ha : Checked (BeamToSsa.prog nx code) a)
    {s0 s : Beam.State} {tr : List Obs} {o : Outcome} (h : Star (beamLTS code) s0 tr s)
    (hf : (beamLTS code).final s o) {m0 : State} (h0 : BeamRel nx code a s0 m0) :
    ∃ m, Star (machLTS (lower (BeamToSsa.prog nx code) a.place)) m0 tr m ∧
      (machLTS (lower (BeamToSsa.prog nx code) a.place)).final m o :=
  (beamToMach_sim hs ha).outcome_preserved h hf m0 h0

/-- The composition also has a concrete initial machine for every BEAM start state. -/
theorem beamToMach_init (nx : Nat) (code : Beam.Code) (s : Beam.State) (hs : s.conts = []) :
    ∃ m, BeamRel nx code allSpill s m := by
  obtain ⟨q, hq⟩ := BeamToSsa.init_rel nx code s hs
  obtain ⟨m, hm⟩ := allSpill_init (BeamToSsa.prog nx code) q
  exact ⟨m, q, hq, hm⟩

/-- A machine-to-ISA simulation can complete the vertical chain directly. -/
theorem compilerCorrect_of_machine {nx : Nat} {code : Beam.Code} {a : Layout} {I : LTS}
    (hs : BeamToSsa.Supported nx code) (ha : Checked (BeamToSsa.prog nx code) a)
    {RI : State → I.St → Prop}
    (hi : SimMachToIsa (machLTS (lower (BeamToSsa.prog nx code) a.place)) I RI)
    {s0 : Beam.State} {m0 : State} {i0 : I.St}
    (h0 : BeamRel nx code a s0 m0) (hr : RI m0 i0) : CompilerCorrect code I s0 i0 := by
  obtain ⟨_, hq, hm⟩ := h0
  exact compilerCorrect_of (BeamToSsa.beamToSsa_sim hs) (ssaToMach_sim ha) hi hq hm hr

end BeamcProofs.Sim.SsaToMach
