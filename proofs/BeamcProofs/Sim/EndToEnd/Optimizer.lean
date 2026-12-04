import BeamcProofs.Opt.Extracted.PipelineDriverChecks
import BeamcProofs.Opt.Extracted.PipelineDriverProduction
import BeamcProofs.Opt.FullPassSound.All12.EmittedIsa
import BeamcProofs.Sim.EndToEnd.FullTrace

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result
open BeamcProofs.Spec
open FullMachine (State)
open Opt.FullPassSound (ObservableTraceRefines eraseRuntimeEvents eraseRuntimeEvents_append
  eraseRuntimeEvents_eraseYields MachOpSelection)
open BeamcProofs.Opt.Extracted
open Opt.Extracted.Pipeline (DriverProjection ProductionDriverInputs
  optimize_program_refines_linked optimize_program_with_stats_refines_linked
  optimize_program_checks optimize_program_with_stats_checks)
open BeamToSsa (ByteProgram byteTraces)
open BeamToSsa.FullTrace (compile run_simulates)

inductive SelectedTermination {S : Type} (group : S → Trace → S → Prop)
    (stops : S → Trace → Final → Prop) : S → Trace → Final → Prop where
  | finish {s trace final} : stops s trace final → SelectedTermination group stops s trace final
  | step {s t first rest final} : group s first t → SelectedTermination group stops t rest final →
      SelectedTermination group stops s (first ++ rest) final

/-- Replay the terminating instruction groups in the reference machine,
preserving the exact return or exit and the language-level events. -/
theorem TraceSelection.terminates {World : Type} {isa : Mach.LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    (selected : TraceSelection isa abi runtime reds costs machStep)
    {native : EventState isa.St World} {trace : Trace} {final : Final}
    (run : SelectedTermination selected.group selected.stops native trace final)
    {start : State World} (initial : selected.represents start native) :
    ∃ fuel events, TracedStep.run machStep fuel start = (events, some (.inl final)) ∧
      eraseRuntimeEvents events = eraseRuntimeEvents trace := by
  induction run generalizing start with
  | finish stops =>
    obtain ⟨events, returned, same⟩ := selected.finish _ _ _ _ initial stops
    have observes := congrArg eraseRuntimeEvents same
    rw [eraseRuntimeEvents_eraseYields, eraseRuntimeEvents_eraseYields] at observes
    exact ⟨1, events, by simp only [TracedStep.run, returned], observes.symm⟩
  | step group _ ih =>
    obtain ⟨next, first, advanced, related, same⟩ := selected.step _ _ _ _ initial group
    obtain ⟨fuel, rest, finished, agrees⟩ := ih related
    have head := congrArg eraseRuntimeEvents same
    rw [eraseRuntimeEvents_eraseYields, eraseRuntimeEvents_eraseYields] at head
    exact ⟨fuel + 1, first ++ rest, by simp only [TracedStep.run, advanced, finished],
      by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, ← head, agrees]⟩

/-- Success of either public extracted optimizer entry point. -/
inductive OptimizerResult (p : BeamcCore.Opt.ssa.SsaProgram) (plan : BeamcCore.Opt.witness.ProgramWitness)
    (q : BeamcCore.Opt.ssa.SsaProgram) : Prop where
  | plain : BeamcCore.Opt.opt.optimize_program p plan = ok (.Ok q) → OptimizerResult p plan q
  | withStats {stats : BeamcCore.Opt.opt.OptStats} :
      BeamcCore.Opt.opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) → OptimizerResult p plan q

theorem OptimizerResult.checks {p q plan} (ran : OptimizerResult p plan q) :
    BeamcCore.Opt.opt.wf.check_program p = ok (.Ok ()) ∧
      ∃ facts, BeamcCore.Opt.opt.facts.check p plan.value_facts.deref = ok facts := by
  cases ran with
  | plain ran => exact optimize_program_checks ran
  | withStats ran => exact optimize_program_with_stats_checks ran

private theorem OptimizerResult.refines {World : Type} {ctx : DriverProjection World}
    {runtime : Runtime World} (inputs : ProductionDriverInputs ctx runtime)
    {p q plan} (ran : OptimizerResult p plan q)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p (ctx.external p) = some source)
    (after : CoreToFullSsa.program q (ctx.external q) = some target) :
    ForwardRewrite.Refines runtime source target (ctx.entry source) (ctx.entry target) := by
  cases ran with
  | plain ran => exact optimize_program_refines_linked inputs ran before after
  | withStats ran => exact optimize_program_with_stats_refines_linked inputs ran before after

/-- A certificate is tied to one successful production invocation, both of
its checked CoreSSA projections, and the actual states at those entries.
The frontend may assign different PCs and slots than the optimizer projection. -/
structure VerifiedOptimizerRun {World : Type} (runtime : Runtime World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (plan : BeamcCore.Opt.witness.ProgramWitness)
    (q : BeamcCore.Opt.ssa.SsaProgram) (source target : FullSsa.Program) (start finish : State World) :
    Prop where
  run : OptimizerResult p plan q
  linked : ∃ (externalBefore externalAfter : FullMachine.Exports) (input : FullSsa.Program) (entry : State World),
    CoreToFullSsa.program p externalBefore = some input ∧
    CoreToFullSsa.program q externalAfter = some target ∧
    ForwardRewrite.Refines runtime source input start entry ∧
    ForwardRewrite.Refines runtime input target entry finish

theorem VerifiedOptimizerRun.refines {World : Type} {runtime : Runtime World}
    {p plan q source target} {start finish : State World}
    (checked : VerifiedOptimizerRun runtime p plan q source target start finish) :
    ForwardRewrite.Refines runtime source target start finish := by
  obtain ⟨_, _, _, _, _, _, frontend, optimized⟩ := checked.linked
  exact frontend.trans optimized

/-- The uniform production-site proof remains available as a constructor for
the certificate. Its frontend bridge may be reflexive for identical projections. -/
theorem VerifiedOptimizerRun.of_driver {World : Type} {runtime : Runtime World}
    {ctx : DriverProjection World} (inputs : ProductionDriverInputs ctx runtime)
    {p plan q source input target} {start : State World} (ran : OptimizerResult p plan q)
    (before : CoreToFullSsa.program p (ctx.external p) = some input)
    (after : CoreToFullSsa.program q (ctx.external q) = some target)
    (frontend : ForwardRewrite.Refines runtime source input start (ctx.entry input)) :
    VerifiedOptimizerRun runtime p plan q source target start (ctx.entry target) :=
  ⟨ran, ctx.external p, ctx.external q, input, ctx.entry input, before, after, frontend,
    ran.refines inputs before after⟩

/-- The decoded BEAM source and its entry describe the same execution in
the finite-prefix and terminating-run guarantees. -/
structure SelectedBeamRefinement {World : Type} {isa : Mach.LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    (selected : TraceSelection isa abi runtime reds costs machStep)
    (native : EventState isa.St World) (link : Frontend.Linkage) (bytes : Slice U8)
    (source : FullBeam.Program) (start : State World) : Prop where
  finite : ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
    (byteTraces link bytes runtime start)
  terminal : ∀ {trace final}, SelectedTermination selected.group selected.stops native trace final →
    ∃ fuel events, TracedStep.run (FullBeam.step runtime source) fuel start = (events, some (.inl final)) ∧
      eraseRuntimeEvents events = eraseRuntimeEvents trace

private theorem selected_optimized_beam_refines {World : Type} {runtime : Runtime World}
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    {source : FullBeam.Program} {target : FullSsa.Program} {start optimizedStart : State World}
    {link bytes} (decoded : ByteProgram link bytes source)
    (optSound : ForwardRewrite.Refines runtime (compile source) target start optimizedStart)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime target layout))
    {native} (initial : selected.represents optimizedStart native) :
    SelectedBeamRefinement selected native link bytes source start := by
  constructor
  · intro trace run
    have backend := ObservableTraceRefines.of_externalTraceRefines (selected_backend_trace selected initial)
    obtain ⟨events, certified, agrees⟩ := optSound.1 trace (backend trace run)
    exact ⟨events, ⟨source, decoded, BeamToSsa.FullTrace.trace_refines runtime source start events certified⟩, agrees⟩
  · intro trace final terminated
    obtain ⟨fuel, events, resolved, observes⟩ := selected.terminates terminated initial
    rw [show SsaToMach.FullTrace.step runtime target layout = FullSsa.step runtime target
      from funext (SsaToMach.FullTrace.step_correct runtime target layout)] at resolved
    obtain ⟨beforeFuel, beforeEvents, finished, same⟩ := optSound.2 fuel events final resolved
    rw [run_simulates] at finished
    exact ⟨beforeFuel, beforeEvents, finished, same.trans observes⟩

open beamc_core
open Mach (ForwardSim)

/-- The calling convention and representation at one selected Mach boundary
must agree whenever the concrete machine state represents multiple Mach states. -/
structure SelectionABI {World : Type} {ops : List mach.MachOp} {runtime : Runtime World} {machStep}
    {S : Type} (selection : MachOpSelection ops runtime machStep)
    (abi : EventABI S World) (agrees : MState → S → Prop) : Prop where
  group : ∀ {a b next cpu trace w w'}, agrees a cpu → agrees b cpu →
    selection.group (b, w) trace (next, w') →
    ∀ {src}, selection.represents src (a, w) → selection.represents src (b, w)
  stop : ∀ {a b cpu trace final w}, agrees a cpu → agrees b cpu →
    selection.stops (b, w) trace final →
    ∀ {src}, selection.represents src (a, w) → selection.represents src (b, w)
  returns : ∀ {m cpu w v}, agrees m cpu →
    selection.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v
  exits : ∀ {m cpu w e}, agrees m cpu →
    selection.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e

/-- Every selected group has a matching path in the emitted bytes, and
every selected return or exit is a terminal boundary there. -/
structure EmitsSelection {World : Type} {ops : List mach.MachOp} {runtime : Runtime World}
    {machStep} {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St}
    (selection : MachOpSelection ops runtime machStep) (agrees : MState → isa.St → Prop)
    (native : TraceSelection isa abi runtime reds (fun _ => none) machStep) : Prop where
  group : ∀ {m next cpu trace w w'}, selection.group (m, w) trace (next, w') → agrees m cpu →
    ∃ cpu', native.group ⟨cpu, w⟩ trace ⟨cpu', w'⟩ ∧ agrees next cpu'
  stop : ∀ {m cpu trace final w}, selection.stops (m, w) trace final → agrees m cpu →
    native.stops ⟨cpu, w⟩ trace final

private theorem link_selection {World : Type} {ops : List mach.MachOp} {runtime : Runtime World}
    {machStep} {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St}
    {selection : MachOpSelection ops runtime machStep} {agrees : MState → isa.St → Prop}
    (links : SelectionABI selection abi agrees) (simulation : ForwardSim (machLTS ops) isa agrees)
    {src : State World} {machine : MState} {cpu : isa.St}
    (entry : selection.represents src (machine, src.process.world)) (initial : agrees machine cpu) :
    ∃ native : TraceSelection isa abi runtime reds (fun _ => none) machStep,
      native.represents src ⟨cpu, src.process.world⟩ ∧ EmitsSelection selection agrees native := by
  let native : TraceSelection isa abi runtime reds (fun _ => none) machStep :=
    selection.toTraceSelection (matchIsa := agrees)
      (fun _ _ _ _ _ _ _ first second group _ related => links.group first second group related)
      (fun _ _ _ _ _ _ first second stop _ related => links.stop first second stop related)
      (fun _ _ _ _ matching returned => links.returns matching returned)
      (fun _ _ _ _ matching exited => links.exits matching exited)
  refine ⟨native, ⟨machine, entry, initial⟩, ?_⟩
  constructor
  · intro m next current trace w w' group matchesCurrent
    obtain ⟨_, _, paths⟩ := selection.groupPath _ _ _ group
    obtain ⟨cpu', path, matchesNext⟩ := simulation.trace_preserved paths current matchesCurrent
    exact ⟨cpu', ⟨m, next, group, matchesCurrent, matchesNext, path⟩, matchesNext⟩
  · intro m _ _ _ _ stopped related
    exact ⟨m, stopped, related⟩

/-- Compose the extracted optimizer with the exact x86-64 bytes emitted
from the selected Mach operations. The source projection ties the decoded
BEAM program to the input of that optimizer invocation. -/
theorem beam_opt_to_x86_refines {World : Type} {runtime : Runtime World}
    {p q plan} {source : FullBeam.Program} {target : FullSsa.Program}
    {start optimizedStart : State World} {link bytes}
    (decoded : ByteProgram link bytes source)
    (checked : VerifiedOptimizerRun runtime p plan q (compile source) target start optimizedStart)
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (base : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → FragX86 op)
    (localLabels : LocalLabels ops.val labels.val)
    (bufferFit : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (offsetFit : 10 * ops.val.length < 2147483648)
    (abi : EventABI X86St World) (layout : SsaToMach.FullTrace.Placement)
    (selection : MachOpSelection ops.val runtime (SsaToMach.FullTrace.step runtime target layout))
    (machine : MState) (startPc : machine.pc = 0) (initialFlags : machine.mulOverflow = none)
    (entry : selection.represents optimizedStart (machine, optimizedStart.process.world))
    (links : ∀ address, SelectionABI selection abi (X86Match address)) :
    ∃ out e address,
      ∃ selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) (fun _ => none)
          (SsaToMach.FullTrace.step runtime target layout),
        encode.x86_64.emit_ops e0 ops labels safepoints base = ok (out, e) ∧
        out.bad = false ∧ (x86Init address machine).pc = e0.buf.val.length ∧
        ForwardSim (machLTS ops.val) (x86LTS e.buf.val) (X86Match address) ∧
        EmitsSelection selection (X86Match address) selected ∧
        SelectedBeamRefinement selected ⟨x86Init address machine, optimizedStart.process.world⟩
          link bytes source start := by
  obtain ⟨out, e, address, emitted, success, origin, simulation⟩ :=
    x86_emit_ops_sim e0 ops labels safepoints base fragment localLabels bufferFit offsetFit
  obtain ⟨selected, initial, groups⟩ :=
    link_selection (reds := x86RedsBackend e.buf.val) (links address) simulation entry
      (x86Init_match address machine initialFlags)
  exact ⟨out, e, address, selected, emitted, success, by simpa only [x86Init, startPc] using origin,
    simulation, groups, selected_optimized_beam_refines decoded checked.refines selected initial⟩

/-- AArch64 uses the same optimizer and Mach group argument. The encoder
proof accounts for any pending compare/branch fusion between groups. -/
theorem beam_opt_to_a64_refines {World : Type} {runtime : Runtime World}
    {p q plan} {source : FullBeam.Program} {target : FullSsa.Program}
    {start optimizedStart : State World} {link bytes}
    (decoded : ByteProgram link bytes source)
    (checked : VerifiedOptimizerRun runtime p plan q (compile source) target start optimizedStart)
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (base : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → FragA64 op)
    (localLabels : LocalLabels ops.val labels.val)
    (bufferFit : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (offsetFit : 20 * ops.val.length < 1048576)
    (abi : EventABI A64St World) (layout : SsaToMach.FullTrace.Placement)
    (selection : MachOpSelection ops.val runtime (SsaToMach.FullTrace.step runtime target layout))
    (machine : MState) (startPc : machine.pc = 0) (initialFlags : machine.mulOverflow = none)
    (entry : selection.represents optimizedStart (machine, optimizedStart.process.world))
    (links : ∀ (address : Nat → Nat) pending, pending 0 = none → pending ops.val.length = none →
      SelectionABI selection abi (A64FusedMatch address pending)) :
    ∃ out e address pending,
      ∃ selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) (fun _ => none)
          (SsaToMach.FullTrace.step runtime target layout),
        encode.aarch64.emit_ops e0 ops labels safepoints base = ok (out, e) ∧
        out.bad = false ∧ (a64Init address machine).pc = e0.buf.val.length ∧ pending 0 = none ∧
        pending ops.val.length = none ∧
        ForwardSim (machLTS ops.val) (a64LTS e.buf.val) (A64FusedMatch address pending) ∧
        EmitsSelection selection (A64FusedMatch address pending) selected ∧
        SelectedBeamRefinement selected ⟨a64Init address machine, optimizedStart.process.world⟩
          link bytes source start := by
  obtain ⟨out, e, address, pending, emitted, success, origin, first, last, simulation⟩ :=
    a64_emit_ops_sim e0 ops labels safepoints base fragment localLabels bufferFit offsetFit
  have aligned : A64FusedMatch address pending machine (a64Init address machine) :=
    (a64_fused_match_boundary (startPc ▸ first)).mpr (a64Init_match address machine initialFlags)
  obtain ⟨selected, initial, groups⟩ :=
    link_selection (reds := a64RedsBackend e.buf.val) (links address pending first last) simulation entry aligned
  exact ⟨out, e, address, pending, selected, emitted, success, by simpa only [a64Init, startPc] using origin,
    first, last, simulation, groups,
    selected_optimized_beam_refines decoded checked.refines selected initial⟩

end BeamcProofs.Sim.EndToEnd
