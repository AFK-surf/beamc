import BeamcProofs.Sim.EndToEnd.Optimizer

/-! The optimizer premise uses the existing production driver. The new
`GvnDriverSite.of_checked`, `LicmDriverSite.of_checked`,
`dualabi_function_checks`, and `MultiReturnSite.worker_rewrite` lemmas are
available for future integration into `ProductionDriverInputs`. -/

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std
open BeamcProofs.Spec FullMachine BeamToSsa
open BeamToSsa.FullTrace (compile)

/-- A positive charge map and a bounded rank on the decoded CFG give both
the reduction-step bound and an instruction-by-instruction execution of
the same interval. A reduction step may account for two instructions. -/
def BoundedPreemption (isa : Mach.LTS) (reds : RedsBackend isa.St)
    (costs : Nat → Option Nat) (rankBound : Nat) : Prop :=
  ∀ {n s tr t}, EventReductionRun reds costs n s tr t → Event.evYield ∉ tr →
    n ≤ redsNat (reds.counter s) * (rankBound + 1) + rankBound ∧
    ∃ instructions, instructions ≤ 2 * n ∧ InstructionRun isa instructions s t

private theorem bounded_preemption {isa : Mach.LTS} {reds : RedsBackend isa.St}
    {costs : Nat → Option Nat} {rankBound : Nat}
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (rank : Mach.ReductionCertificate (reds.machine costs) rankBound)
    (ordinary : ∀ s t, reds.ordinary s t → isa.step s none t)
    (debit : ∀ s cost t, reds.check s cost false t → ∃ mid, isa.step s none mid ∧ isa.step mid none t) :
    BoundedPreemption isa reds costs rankBound :=
  fun run quiet => ⟨run.bounded quiet positive rank, reds.expand_quiet costs ordinary debit (run.quiet quiet)⟩

theorem x86_bounded_preemption {code costs rankBound}
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (rank : Mach.ReductionCertificate ((x86RedsBackend code).machine costs) rankBound) :
    BoundedPreemption (x86LTS code) (x86RedsBackend code) costs rankBound := by
  apply bounded_preemption positive rank
  · intro s t ordinary
    change X86Ordinary code s t at ordinary
    obtain ⟨_, _, fetched, decoded, _, executed⟩ := ordinary
    exact x86_step fetched decoded executed
  · intro _ _ _ check
    exact x86_reduction_steps check

theorem a64_bounded_preemption {code costs rankBound}
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (rank : Mach.ReductionCertificate ((a64RedsBackend code).machine costs) rankBound) :
    BoundedPreemption (a64LTS code) (a64RedsBackend code) costs rankBound := by
  apply bounded_preemption positive rank
  · intro s t ordinary
    change A64Ordinary code s t at ordinary
    obtain ⟨_, _, fetched, decoded, _, executed⟩ := ordinary
    exact a64_step fetched decoded executed
  · intro _ _ _ check
    exact a64_reduction_steps check

/-- At an exhausted counter, a positive check permits no further
uninterrupted step. This local bound is independent of the global CFG rank. -/
theorem exhausted_check_quiet_length {S : Type} {reds : RedsBackend S} {costs : Nat → Option Nat}
    {n : Nat} {s t : S} {tr : Trace}
    (run : EventReductionRun reds costs n s tr t) (quiet : Event.evYield ∉ tr)
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost)
    (check : (costs (reds.pc s)).isSome = true)
    (exhausted : redsNat (reds.counter s) = 0) : n = 0 := by
  cases run with
  | nil => rfl
  | @cons s mid _ _ taken _ first _ =>
    cases taken with
    | true => exact (quiet (by simp [yieldTrace])).elim
    | false =>
      have spent := (reds.contract costs positive).toRedsContract.atReds s mid first check
      change redsNat (reds.counter mid) < redsNat (reds.counter s) at spent
      rw [exhausted] at spent
      exact (Nat.not_lt_zero _ spent).elim

/-- The x86-64 refinement composes a checked optimizer run with a
`TraceSelection` certificate for `code`, including its charge map `costs`.
The caller supplies the correspondence to the optimized target and establishes
any emitter provenance separately. The uncharged theorem constructs its selection from
`MachOpSelection` via `x86_emit_ops_sim`. The preemption bound uses a rank
certificate for the same bytes and charge map. -/
theorem beam_opt_to_x86_charged_refines {World : Type} {runtime : Runtime World}
    {p q plan} {source : FullBeam.Program} {target : FullSsa.Program}
    {start optimizedStart : State World} {link bytes}
    (decoded : ByteProgram link bytes source)
    (checked : VerifiedOptimizerRun runtime p plan q (compile source) target start optimizedStart)
    {code : List U8}
    {abi : EventABI X86St World} {layout : SsaToMach.FullTrace.Placement}
    {costs : Nat → Option Nat}
    (selected : TraceSelection (x86LTS code) abi runtime (x86RedsBackend code) costs
      (SsaToMach.FullTrace.step runtime target layout))
    {native : EventState X86St World} (entry : selected.represents optimizedStart native)
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost) :
    SelectedBeamRefinement selected native link bytes source start ∧
      ∀ {rankBound}, Mach.ReductionCertificate ((x86RedsBackend code).machine costs) rankBound →
        BoundedPreemption (x86LTS code) (x86RedsBackend code) costs rankBound :=
  ⟨selected_optimized_beam_refines decoded checked.refines selected entry,
    fun rank => x86_bounded_preemption positive rank⟩

/-- The AArch64 refinement takes a `TraceSelection` for `code` and `costs`
as a certificate relating execution to the optimized target. The caller
establishes any emitter provenance separately. The uncharged theorem constructs its
selection from `MachOpSelection` via `a64_emit_ops_sim`. The preemption bound
concerns `x27` and uses a rank certificate for the same bytes and charge map. -/
theorem beam_opt_to_a64_charged_refines {World : Type} {runtime : Runtime World}
    {p q plan} {source : FullBeam.Program} {target : FullSsa.Program}
    {start optimizedStart : State World} {link bytes}
    (decoded : ByteProgram link bytes source)
    (checked : VerifiedOptimizerRun runtime p plan q (compile source) target start optimizedStart)
    {code : List U8}
    {abi : EventABI A64St World} {layout : SsaToMach.FullTrace.Placement}
    {costs : Nat → Option Nat}
    (selected : TraceSelection (a64LTS code) abi runtime (a64RedsBackend code) costs
      (SsaToMach.FullTrace.step runtime target layout))
    {native : EventState A64St World} (entry : selected.represents optimizedStart native)
    (positive : ∀ pc cost, costs pc = some cost → 1 ≤ cost) :
    SelectedBeamRefinement selected native link bytes source start ∧
      ∀ {rankBound}, Mach.ReductionCertificate ((a64RedsBackend code).machine costs) rankBound →
        BoundedPreemption (a64LTS code) (a64RedsBackend code) costs rankBound :=
  ⟨selected_optimized_beam_refines decoded checked.refines selected entry,
    fun rank => a64_bounded_preemption positive rank⟩

end BeamcProofs.Sim.EndToEnd
