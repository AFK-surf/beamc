import BeamcProofs.Frontend.DecodeToFullBeam
import BeamcProofs.Sim.BeamToSsa.FullPreemption
import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Sim.BeamToSsa

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Frontend Spec FullMachine
open FullTrace
open BeamcProofs.Opt.FullPassSound
open Mach (QuietRun ReductionCertificate RedsContract)

def decodeToFullSsa (link : Linkage) (bytes : Slice U8) :
    Result (core.result.Result (Option FullSsa.Program) CompileError) := do
  let decoded ← decodeToFullBeam link bytes
  match decoded with
  | .Err err => ok (.Err err)
  | .Ok p => ok (.Ok (p.map compile))

/-- Byte semantics runs the bounded-index interpretation of the successful
extracted decoding. Unsupported inputs have no reference-program derivation. -/
def ByteProgram (link : Linkage) (bytes : Slice U8) (program : FullBeam.Program) : Prop :=
  ∃ m, beam.decode_module bytes = ok (.Ok m) ∧ DecodedModuleRefines link m program

def byteTraces (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (initial : State World) : Trace → Prop :=
  fun trace => ∃ program, ByteProgram link bytes program ∧
    ∃ fuel, (TracedStep.run (FullBeam.step runtime program) fuel initial).1 = trace

def byteInfinite (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (initial : State World) (states : Nat → State World) (events : Nat → Trace) : Prop :=
  ∃ program, ByteProgram link bytes program ∧
    InfiniteExecution (FullBeam.step runtime program) initial states events

theorem byteProgram_unique {link : Linkage} {bytes : Slice U8} {p q : FullBeam.Program}
    (hp : ByteProgram link bytes p) (hq : ByteProgram link bytes q) : p = q := by
  obtain ⟨m, hm, hp⟩ := hp
  obtain ⟨n, hn, hq⟩ := hq
  cases decode_module_unique hm hn
  exact decodedModuleRefines_unique hp hq

theorem decodeToFullSsa_of_byteProgram {link : Linkage} {bytes : Slice U8}
    {program : FullBeam.Program} (h : ByteProgram link bytes program) :
    decodeToFullSsa link bytes = ok (.Ok (some (compile program))) := by
  obtain ⟨m, decoded, projected⟩ := h
  simp only [decodeToFullSsa, decodeToFullBeam_of_decoded decoded projected, bind_ok,
    Option.map_some]

/-- Finite traces, infinite executions and the certificate-based quiet-run
bound of reference SSA. The certificate and reduction contract apply to the
decoded source machine and are transported by exact step simulation. -/
structure ByteTraceRefinement (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (p : FullBeam.Program) : Prop where
  finite : ∀ initial,
    TraceRefines
      (fun trace => ∃ fuel, (TracedStep.run (FullSsa.step runtime (compile p)) fuel initial).1 = trace)
      (byteTraces link bytes runtime initial)
  infinite : ∀ initial states events,
    InfiniteExecution (FullSsa.step runtime (compile p)) initial states events ↔
      byteInfinite link bytes runtime initial states events
  preemption : ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
      (rankBound : Nat),
    ReductionCertificate (reductionMachine (FullBeam.step runtime p) pointId edges checks)
      rankBound →
    RedsContract (reductionMachine (FullBeam.step runtime p) pointId edges checks) →
    ∀ {n : Nat} {s s' : State World},
      QuietRun (reductionMachine (FullSsa.step runtime (compile p)) pointId edges checks) n s s' →
      n ≤ s.process.reds * (rankBound + 1) + rankBound

theorem beam_bytes_to_full_ssa_refines (link : Linkage) (bytes : Slice U8)
    (runtime : Runtime World) (m : beam.BeamModule)
    (decoded : beam.decode_module bytes = ok (.Ok m))
    (supported : Representable link m) :
    ∃ program, ByteProgram link bytes program ∧
      decodeToFullSsa link bytes = ok (.Ok (some (compile program))) ∧
      ByteTraceRefinement link bytes runtime program := by
  obtain ⟨program, hp⟩ := supported
  have hbytes : ByteProgram link bytes program := ⟨m, decoded, hp⟩
  refine ⟨program, hbytes, decodeToFullSsa_of_byteProgram hbytes, ?_⟩
  constructor
  · intro initial trace h
    exact ⟨program, hbytes, trace_refines runtime program initial trace h⟩
  · intro initial states events
    rw [infinite_execution_simulates]
    refine ⟨fun run => ⟨program, hbytes, run⟩, ?_⟩
    rintro ⟨source, hs, run⟩
    rwa [byteProgram_unique hs hbytes] at run
  · intro pointId edges checks rankBound cert contract n s s' run
    exact ssa_bounded_preemption runtime program pointId edges checks rankBound cert contract run

def decodeToOptFullSsa (passes : List CertifiedPass) (link : Linkage) (bytes : Slice U8) :
    Result (core.result.Result (Option FullSsa.Program) CompileError) := do
  let decoded ← decodeToFullSsa link bytes
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok program => ok (.Ok (program.map (optimize passes)))

structure ByteOptTraceRefinement (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (source : FullBeam.Program) (target : FullSsa.Program) : Prop where
  finite : ∀ initial, ObservableTraceRefines
    (executionTraces runtime target initial) (byteTraces link bytes runtime initial)
  infinite : ∀ initial states events,
    InfiniteRun (FullSsa.step runtime target) initial states events →
      ∃ originStates originEvents, byteInfinite link bytes runtime initial originStates originEvents ∧
        ∀ visible, VisiblePrefix originEvents visible ↔ VisiblePrefix events visible
  preemption : ∀ (pointId : State World → Nat) (edges : Nat → Nat → Prop) (checks : Nat → Prop)
      (rankBound : Nat),
    ReductionCertificate (reductionMachine (FullBeam.step runtime source) pointId edges checks)
      rankBound →
    RedsContract (reductionMachine (FullBeam.step runtime source) pointId edges checks) →
    ∀ {steps : Nat} {before after : State World},
      QuietRun (reductionMachine (FullSsa.step runtime target) pointId edges checks)
        steps before after →
      steps ≤ before.process.reds * (rankBound + 1) + rankBound

theorem beam_bytes_to_opt_full_ssa_refines (passes : List CertifiedPass) (link : Linkage)
    (bytes : Slice U8) (runtime : Runtime World) (m : beam.BeamModule)
    (decoded : beam.decode_module bytes = ok (.Ok m))
    (supported : Representable link m) :
    ∃ source, ByteProgram link bytes source ∧
      decodeToOptFullSsa passes link bytes = ok (.Ok (some (optimize passes (compile source)))) ∧
      ByteOptTraceRefinement link bytes runtime source (optimize passes (compile source)) := by
  obtain ⟨source, hbytes, decodeSsa, frontend⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have pipeline := full_opt_pipeline_sound passes runtime (compile source)
  refine ⟨source, hbytes, ?_, ?_⟩
  · simp only [decodeToOptFullSsa, decodeSsa, bind_ok, Option.map_some]
  · constructor
    · intro initial
      exact (pipeline.finite initial).trans
        (ObservableTraceRefines.of_traceRefines (frontend.finite initial))
    · intro initial states events execution
      obtain ⟨originStates, originEvents, originExecution, prefixes⟩ :=
        pipeline.infinite initial states events execution
      exact ⟨originStates, originEvents,
        (frontend.infinite initial originStates originEvents).mp originExecution, prefixes⟩
    · intro pointId edges checks rankBound cert contract steps before after run
      rw [← reductionMachine_simulates runtime source pointId edges checks] at cert contract
      exact pipeline.preemption pointId edges checks rankBound cert contract run

end BeamcProofs.Sim.BeamToSsa
