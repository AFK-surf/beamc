/- Compose the reference frontend, allocation, and checked integer instruction selection. -/
import BeamcProofs.Sim.SsaToMach
import BeamcProofs.Sim.EndToEnd.Selection

namespace BeamcProofs.Sim.EndToEnd

open Spec
open Spec.Mach (CompilerCorrect Star beamLTS)

abbrev lowerBeam (nx : Nat) (code : Beam.Code) (a : SsaToMach.Layout) :=
  SsaToMach.lower (BeamToSsa.prog nx code) a.place

theorem compiler_correct_selected {nx code a legal ops sel inv I k matchIsa s0 m0}
    (hs : BeamToSsa.Supported nx code) (ha : SsaToMach.Checked (BeamToSsa.prog nx code) a)
    (chosen : @Selected legal (lowerBeam nx code a) ops sel inv)
    (emit : Spec.Mach.ForwardSim (machLTS ops) I matchIsa)
    (obs : Observations chosen I k matchIsa)
    (hstart : SsaToMach.BeamRel nx code a s0 m0)
    (hr : Representable sel m0) (hinv : inv m0)
    (init : MState → I.St) (hi : matchIsa (initialMachine sel m0) (init (initialMachine sel m0))) :
    CompilerCorrect code (observed I k) s0 (init (initialMachine sel m0)) :=
  SsaToMach.compilerCorrect_of_machine hs ha (selected_observed_sim chosen emit obs) hstart
    ⟨hinv, initialMachine sel m0, initialMachine_aligned hr, hi⟩

theorem compiler_correct_raw_trace {I k code s0 i0 tr s}
    (hc : CompilerCorrect code (observed I k) s0 i0) (h : Star (beamLTS code) s0 tr s) :
    ∃ i, Star I i0 [] i := by
  obtain ⟨R, hs, hi⟩ := hc
  obtain ⟨i, hr, _⟩ := hs.trace_preserved h i0 hi
  exact ⟨i, observed_raw hr⟩

/-- Build the related allocated initial state from a BEAM start, using any checked
allocation whose synthetic reference frame can be initialized. -/
theorem beam_initial {nx : Nat} {code : Beam.Code} {a : SsaToMach.Layout}
    (ha : SsaToMach.Checked (BeamToSsa.prog nx code) a) (s : Beam.State) (hs : s.conts = [])
    (hf : ∀ q, BeamToSsa.Rel nx code s q → ∀ f ∈ q.stack,
      SsaToMach.FrameReady (BeamToSsa.prog nx code) a f) :
    ∃ m, SsaToMach.BeamRel nx code a s m := by
  obtain ⟨q, hq⟩ := BeamToSsa.init_rel nx code s hs
  obtain ⟨m, hm⟩ := SsaToMach.init_rel ha q (hf q hq)
  exact ⟨m, q, hq, hm⟩

end BeamcProofs.Sim.EndToEnd
