import BeamcProofs.Opt.FullPassSound.SymbolicFullTrace
import BeamcProofs.Sim.SsaToMach.LowerRtHeap
import BeamcProofs.Sim.SsaToMach.LowerRtBackedge
import BeamcProofs.Sim.SsaToMach.LowerRtEmitted

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result BeamcCore.Opt beamc_core
open BeamcProofs.Spec
open BeamcProofs.Ssa (pp)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge (FullTraceRefines)
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace
open SsaToMach.CheckedBlock
open SsaToMach.CycleReductions (functionRankBound localPoints ReachableBoundedPreemption
  x86_reachable_preemption a64_reachable_preemption)
open SsaToMach.LowerRtPlacement (CheckedLowering)

/-- Locate the selected entry in the actual projection of the optimizer's
output with the checked function installed in its original slot. The
finite trace bridge is the semantic obligation for that lowering. -/
structure PlacedEntry {World : Type} (runtime : Runtime World)
    (q : ssa.SsaProgram) (slot : Usize) (withHeap : ssa.SsaFunction) (external : FullMachine.Exports)
    (optimized lowered : FullSsa.Program) (start entry : FullMachine.State World)
    (base block : Nat) : Prop where
  optimizedProgram : CoreToFullSsa.program q external = some optimized
  loweredProgram : CoreToFullSsa.program (replaceFunction q slot withHeap) external = some lowered
  functionAt : CoreToFullSsa.ModuleFunctionAt (replaceFunction q slot withHeap) withHeap base
  blockInFunction : block < withHeap.blocks.val.length
  entryAt : entry.frame.point = ⟨withHeap.mod_atom.val, CoreToFullSsa.blockPc withHeap base block⟩
  finite : ObservableTraceRefines (executionTraces runtime lowered entry)
    (executionTraces runtime optimized start)

private theorem Site.source_return {World : Type} {runtime : Runtime World}
    {p : FullSsa.Program} {entry : FullMachine.State World} {I : Mach.LTS}
    (site : Site p runtime entry) (placement : SsaToMach.FullTrace.Placement) (value : Bool)
    {reds : RedsBackend I.St} {reload result address cpu}
    (run : site.Refines placement value I reds reload result address cpu) :
    observableTraces (executionTraces runtime p entry) [.evReturn (.int (site.word value).bv.toInt)] := by
  obtain ⟨trace, _, _, _, executed, _, _, _, _, _, _, _, _, _, exactTrace⟩ := run
  have step := funext (SsaToMach.FullTrace.step_correct runtime p placement)
  rw [step] at executed
  refine ⟨_, ⟨4, congrArg Prod.fst executed⟩, ?_⟩
  rw [eraseRuntimeEvents_append, exactTrace]
  cases decide (entry.process.reds < site.cost.val) <;> rfl

/-- Link the real optimizer invocation, the checked lowering of its selected
function and the emitted conditional-return site. The return observed on the
two byte streams is a finite observation of the input program. The native
rank lifts the second cycle check through each site's decoded quiet phases. -/
theorem optimize_with_stats_to_native_site
    {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    {program : ssa.SsaProgram → FullSsa.Program} {initial : ssa.SsaProgram → FullMachine.State World}
    (passes : PassFullTraceRefinements runtime program initial)
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)))
    {slot : Usize} (found : slot.val < q.functions.val.length)
    {withReds rebuilt floated withHeap : ssa.SsaFunction}
    (checks : CheckedLowering q.functions.val[slot.val] withReds rebuilt floated withHeap)
    {external : FullMachine.Exports} {lowered : FullSsa.Program} {entry : FullMachine.State World}
    {base block : Nat}
    (linked : PlacedEntry runtime q slot withHeap external (program q) lowered (initial q) entry base block)
    (site : Site lowered runtime entry) (placement : SsaToMach.FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (x86Flags : X86Flags) (a64Flags : NZCV)
    (stack : StackWindow) (atStart : m.pc = 0) (flags : m.mulOverflow = none)
    (x86Counter : (m.regs 14).toInt = entry.process.reds)
    (a64Counter : (m.regs 27).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value))
    (encoded : m.regs 1 = boolWord value) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) ∧
    observableTraces (executionTraces runtime (program p) (initial p))
      [.evReturn (.int (site.word value).bv.toInt)] ∧
    (∃ out e address,
      ∃ quiet : QuietLayout (x86RedsBackend e.buf.val) (site.byteCosts address) (address 0) 8,
        encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ address 16 = e.buf.val.length ∧
        site.Refines placement value (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
          (x86Reload clobber x86Flags stack) (fun cpu => cpu.r 0) address (x86Init address m) ∧
        ReachableBoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
          (site.byteCosts address) quiet.inside (8 * functionRankBound withHeap + 7)) ∧
    (∃ out e address,
      ∃ quiet : QuietLayout (a64RedsBackend e.buf.val) (site.byteCosts address) (address 0) 11,
        encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ address 16 = e.buf.val.length ∧
        site.Refines placement value (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
          (a64Reload clobber a64Flags stack) (fun cpu => cpu.x 0) address (a64Init address m) ∧
        ReachableBoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
          (site.byteCosts address) quiet.inside (11 * functionRankBound withHeap + 10)) := by
  have optRefines := extracted_optimize_program_with_stats_fullTraceRefines runtime passes ran
  obtain ⟨rank⟩ := checks.certificate (localPoints withHeap) (fun _ _ edge => edge) (fun _ charge => charge)
  obtain ⟨xout, xe, xaddr, xquiet, xemit, xok, xend, xrun, _, _, _, _⟩ :=
    site.x86_with_preemption placement m value clobber x86Flags stack atStart flags x86Counter tested encoded
  obtain ⟨aout, ae, aaddr, aquiet, aemit, aok, aend, arun, _, _, _, _⟩ :=
    site.a64_with_preemption placement m value clobber a64Flags stack atStart flags a64Counter tested encoded
  let xphase := xquiet.atSourcePoint (localPoints withHeap) (pp block 0)
  let aphase := aquiet.atSourcePoint (localPoints withHeap) (pp block 0)
  have xpreempt : ReachableBoundedPreemption (x86LTS xe.buf.val) (x86RedsBackend xe.buf.val)
      (site.byteCosts xaddr) xquiet.inside (8 * functionRankBound withHeap + 7) :=
    x86_reachable_preemption (fun seen step => xquiet.closed seen step)
      (site.byteCosts_positive xaddr) (xphase.liftCertificate rank)
  have apreempt : ReachableBoundedPreemption (a64LTS ae.buf.val) (a64RedsBackend ae.buf.val)
      (site.byteCosts aaddr) aquiet.inside (11 * functionRankBound withHeap + 10) :=
    a64_reachable_preemption (fun seen step => aquiet.closed seen step)
      (site.byteCosts_positive aaddr) (aphase.liftCertificate rank)
  exact ⟨optRefines, optRefines.finite _ (linked.finite _ (Site.source_return site placement value xrun)),
    ⟨xout, xe, xaddr, xquiet, xemit, xok, xend, xrun, xpreempt⟩,
    ⟨aout, ae, aaddr, aquiet, aemit, aok, aend, arun, apreempt⟩⟩

end BeamcProofs.Sim.EndToEnd
