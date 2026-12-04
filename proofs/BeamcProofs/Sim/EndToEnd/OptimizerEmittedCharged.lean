import BeamcProofs.Sim.EndToEnd.OptimizerCharged
import BeamcProofs.Sim.EndToEnd.ChargedSelection

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result beamc_core
open BeamcProofs.Spec FullMachine BeamToSsa
open BeamToSsa.FullTrace (compile)
open Opt.FullPassSound (MachOpSelection)

/-- The x86-64 emitter and its patched layout supply the raw simulation
and the concrete reduction steps. The Mach selection supplies the source
correspondence and separates each ordinary prefix from the debit address. -/
theorem beam_opt_to_x86_emitted_charged_refines {World : Type} {runtime : Runtime World}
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
    (groups : MachReductionGroups selection 14#u8)
    (machine : MState) (startPc : machine.pc = 0) (initialFlags : machine.mulOverflow = none)
    (entry : selection.represents optimizedStart (machine, optimizedStart.process.world))
    (links : ∀ address, SelectionABI selection abi (X86Match address))
    (quiet : ∀ out e address, encode.x86_64.emit_ops e0 ops labels safepoints base = ok (out, e) →
      X86Layout ops.val e.buf.val address → address 0 = e0.buf.val.length →
      groups.prefixesQuiet (I := x86LTS e.buf.val) (x86RedsBackend e.buf.val) address (X86Match address)) :
    ∃ out e address, ∃ native : TraceSelection (x86LTS e.buf.val) abi runtime
        (x86RedsBackend e.buf.val) (groups.costs address) (SsaToMach.FullTrace.step runtime target layout),
      encode.x86_64.emit_ops e0 ops labels safepoints base = ok (out, e) ∧
      out.bad = false ∧ (x86Init address machine).pc = e0.buf.val.length ∧
      X86Layout ops.val e.buf.val address ∧
      EmitsChargedSelection selection (X86Match address) native ∧
      SelectedBeamRefinement native ⟨x86Init address machine, optimizedStart.process.world⟩ link bytes source start ∧
      ∀ {rankBound}, Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine (groups.costs address)) rankBound →
        BoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (groups.costs address) rankBound := by
  obtain ⟨out, e, address, emitted, valid, origin, placed⟩ :=
    x86_emit_ops_layout e0 ops labels safepoints base fragment localLabels bufferFit offsetFit
  obtain ⟨native, initial, realized⟩ := link_charged_selection (I := x86LTS e.buf.val) (reds := x86RedsBackend e.buf.val) groups address
    (links address) (sim_x86_of_layout placed) (quiet _ _ _ emitted placed origin) (fun h => h.1)
    (fun _ check h => placed.reduction h check) entry (x86Init_match address machine initialFlags)
  obtain ⟨sound, bound⟩ := beam_opt_to_x86_charged_refines decoded checked native initial (groups.costs_pos address)
  exact ⟨out, e, address, native, emitted, valid, by simpa only [x86Init, startPc] using origin,
    placed, realized, sound, bound⟩

/-- AArch64 uses the patched layout at a non-fused debit boundary. The
same Mach certificate then supplies the charged trace and its refinement. -/
theorem beam_opt_to_a64_emitted_charged_refines {World : Type} {runtime : Runtime World}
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
    (groups : MachReductionGroups selection 27#u8)
    (machine : MState) (startPc : machine.pc = 0) (initialFlags : machine.mulOverflow = none)
    (entry : selection.represents optimizedStart (machine, optimizedStart.process.world))
    (links : ∀ code address pending, A64Layout ops.val code address pending →
      pending 0 = none → pending ops.val.length = none →
      SelectionABI selection abi (A64FusedMatch address pending))
    (phase : ∀ code address pending, A64Layout ops.val code address pending → pending groups.index = none)
    (quiet : ∀ out e address pending, encode.aarch64.emit_ops e0 ops labels safepoints base = ok (out, e) →
      A64Layout ops.val e.buf.val address pending → address 0 = e0.buf.val.length →
      groups.prefixesQuiet (I := a64LTS e.buf.val) (a64RedsBackend e.buf.val) address (A64FusedMatch address pending)) :
    ∃ out e address pending, ∃ native : TraceSelection (a64LTS e.buf.val) abi runtime
        (a64RedsBackend e.buf.val) (groups.costs address) (SsaToMach.FullTrace.step runtime target layout),
      encode.aarch64.emit_ops e0 ops labels safepoints base = ok (out, e) ∧
      out.bad = false ∧ (a64Init address machine).pc = e0.buf.val.length ∧
      pending 0 = none ∧ pending ops.val.length = none ∧
      A64Layout ops.val e.buf.val address pending ∧
      EmitsChargedSelection selection (A64FusedMatch address pending) native ∧
      SelectedBeamRefinement native ⟨a64Init address machine, optimizedStart.process.world⟩ link bytes source start ∧
      ∀ {rankBound}, Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine (groups.costs address)) rankBound →
        BoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (groups.costs address) rankBound := by
  obtain ⟨out, e, address, pending, emitted, valid, origin, first, last, placed⟩ :=
    a64_emit_ops_layout e0 ops labels safepoints base fragment localLabels bufferFit offsetFit
  have aligned := (a64_fused_match_boundary (startPc ▸ first)).mpr (a64Init_match address machine initialFlags)
  obtain ⟨native, initial, realized⟩ := link_charged_selection (I := a64LTS e.buf.val) (reds := a64RedsBackend e.buf.val) groups address
    (links _ address pending placed first last) (sim_a64_of_layout placed) (quiet _ _ _ _ emitted placed origin) (fun h => h.1)
    (fun location check h => placed.reduction (location.symm ▸ phase _ _ _ placed) h check) entry aligned
  obtain ⟨sound, bound⟩ := beam_opt_to_a64_charged_refines decoded checked native initial (groups.costs_pos address)
  exact ⟨out, e, address, pending, native, emitted, valid, by simpa only [a64Init, startPc] using origin,
    first, last, placed, realized, sound, bound⟩

end BeamcProofs.Sim.EndToEnd
