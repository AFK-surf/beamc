import BeamcProofs.Opt.FullPassSound.SymbolicFullTrace
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLink
import BeamcProofs.Sim.SsaToMach.LowerRtHeap
import BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
import BeamcProofs.Sim.SsaToMach.LowerRtLiteralTrace
import BeamcProofs.Sim.SsaToMach.LowerRtBackedge
import BeamcProofs.Sim.SsaToMach.LowerRtEmitted

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result BeamcCore.Opt beamc_core
open BeamcProofs.Spec
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge (FullTraceRefines)
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace
open SsaToMach.CheckedBlock
open SsaToMach.CycleReductions (localPoints HoistedBackedge X86BackedgeEmitted A64BackedgeEmitted
  x86_hoisted_backedge a64_hoisted_backedge)
open SsaToMach.LowerRtPlacement (CheckedLowering insert_cycle_reductions_layout
  elide_float_checks_of_no_arith)
open SsaToMach.LowerRtReductionLink (ExternalOutside EntryAgreement inserted_finite rebuilt_finite
  replacement_at replace_twice)
open BeamcCore.LowerRt.lower_rt.literal_placement (has_large_pool)

/-- Locate the selected entry in the actual projection of the optimizer's
output with the checked function installed in its original slot. -/
structure PlacedEntry {World : Type}
    (q : ssa.SsaProgram) (slot : Usize) (withHeap : ssa.SsaFunction) (external : FullMachine.Exports)
    (optimized lowered : FullSsa.Program) (entry : FullMachine.State World)
    (base block : Nat) : Prop where
  optimizedProgram : CoreToFullSsa.program q external = some optimized
  loweredProgram : CoreToFullSsa.program (replaceFunction q slot withHeap) external = some lowered
  functionAt : CoreToFullSsa.ModuleFunctionAt (replaceFunction q slot withHeap) withHeap base
  blockInFunction : block < withHeap.blocks.val.length
  entryAt : entry.frame.point = ⟨withHeap.mod_atom.val, CoreToFullSsa.blockPc withHeap base block⟩

/-- The selected reduction check is read from the linked code at the PC
of the actual CoreSSA block in the replacement function. -/
def PlacedEntry.site {World : Type} {runtime : Runtime World}
    {q : ssa.SsaProgram} {slot : Usize} {withHeap : ssa.SsaFunction} {external : FullMachine.Exports}
    {optimized lowered : FullSsa.Program} {entry : FullMachine.State World} {base block : Nat}
    (linked : PlacedEntry q slot withHeap external optimized lowered entry base block)
    (found : slot.val < q.functions.val.length) (body : SiteBody lowered runtime entry)
    (head : (withHeap.blocks.val[block]'linked.blockInFunction).instrs.val[0]? =
      some (.RedsCheck body.cost)) : Site lowered runtime entry where
  toSiteBody := body
  check := by
    have row : (replaceFunction q slot withHeap).functions.val[slot.val]? = some withHeap := by
      simp only [replaceFunction, alloc.vec.Vec.set_val_eq, List.getElem?_set_self found]
    obtain ⟨code, _, _⟩ := Gvn.linked_reference_function_at linked.loweredProgram
      (List.mem_of_getElem? row) linked.functionAt
    obtain ⟨actual, read, translated⟩ :=
      code.instruction_at (List.getElem?_eq_getElem linked.blockInFunction) head
    change some (.control (.checkReductions body.cost.val)) = some actual at translated
    have same := (Option.some.inj translated).symm
    subst actual
    rw [FullMachine.State.currentModule, linked.entryAt]
    simpa only [Nat.add_zero] using read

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

/-- CoreToFullSsa does not translate checked float arithmetic, the only
instruction the extracted float-check pass rewrites. Successful linking
therefore proves this pass is the identity on the current reference fragment. -/
theorem elide_float_checks_of_projection
    {q : ssa.SsaProgram} {f floated : ssa.SsaFunction} {external : FullMachine.Exports}
    {program : FullSsa.Program}
    (member : f ∈ q.functions.val) (projection : CoreToFullSsa.program q external = some program)
    (run : BeamcCore.LowerRt.lower_rt.elide_float_checks f = ok floated) : floated = f := by
  apply elide_float_checks_of_no_arith _ run
  obtain ⟨_, code, _, _⟩ := Gvn.linked_reference_function projection member
  intro block inFunction dsts op args fail present
  obtain ⟨_, blockAt⟩ := List.mem_iff_getElem?.mp inFunction
  obtain ⟨_, instructionAt⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨_, _, translated⟩ := code.instruction_at blockAt instructionAt
  change none = some _ at translated
  cases translated

/-- The linked reduction and heap passes discharge the first two stages.
The float pass is the identity on projected code, and a small literal pool
uses the rebuilt entry directly. -/
private theorem PlacedEntry.finite_at {World : Type} {runtime : Runtime World}
    {q : ssa.SsaProgram} {slot : Usize} {withReds rebuilt floated withHeap : ssa.SsaFunction}
    {external : FullMachine.Exports}
    {optimized lowered redsProgram heapProgram : FullSsa.Program}
    {start redsEntry heapEntry entry : FullMachine.State World} {base block : Nat}
    (linked : PlacedEntry q slot withHeap external optimized lowered entry base block)
    {f : ssa.SsaFunction} (atSlot : q.functions.val[slot.val]? = some f)
    (checks : CheckedLowering f withReds rebuilt floated withHeap)
    (redProjection : CoreToFullSsa.program (replaceFunction q slot withReds) external = some redsProgram)
    (heapProjection : CoreToFullSsa.program (replaceFunction q slot rebuilt) external = some heapProgram)
    (outside : ExternalOutside external f.mod_atom.val)
    (related : EntryAgreement .reductions atSlot withReds start redsEntry)
    (heapRelated : EntryAgreement .heap (replacement_at atSlot withReds) rebuilt redsEntry heapEntry)
    (smallEntry : has_large_pool floated = ok false → heapEntry = entry)
    (literalRefines : has_large_pool floated = ok true →
      ObservableTraceRefines (executionTraces runtime lowered entry)
        (executionTraces runtime heapProgram heapEntry)) :
    ObservableTraceRefines (executionTraces runtime lowered entry)
      (executionTraces runtime optimized start) := by
  have reductions := inserted_finite runtime atSlot checks.inserted outside linked.optimizedProgram
    redProjection related
  have moduleEq := congrArg ssa.SsaFunction.mod_atom (insert_cycle_reductions_layout checks.inserted).1
  change withReds.mod_atom = f.mod_atom at moduleEq
  have outsideHeap : ExternalOutside external withReds.mod_atom.val := by rwa [moduleEq]
  have heapChecks := rebuilt_finite runtime (replacement_at atSlot withReds) checks.rebuiltChecks
    outsideHeap redProjection (by simpa only [replace_twice] using heapProjection) heapRelated
  have rest : ObservableTraceRefines (executionTraces runtime lowered entry)
      (executionTraces runtime heapProgram heapEntry) := by
    cases checks.sunk with
    | small guard =>
      have same := elide_float_checks_of_projection
        (List.mem_of_getElem? (replacement_at atSlot rebuilt)) heapProjection checks.elided
      have codeEq : lowered = heapProgram := by
        have linkedFinal := linked.loweredProgram
        rw [same] at linkedFinal
        exact Option.some.inj (linkedFinal.symm.trans heapProjection)
      rw [codeEq, smallEntry guard]
      exact fun _ trace => trace
    | large guard _ => exact literalRefines guard
  exact fun _ trace => reductions _ (heapChecks _ (rest _ trace))

/-- A small pool leaves the function intact and permits a linked start at
a selected block, as used by the bounded native return-site theorem. -/
theorem PlacedEntry.finite_small {World : Type} {runtime : Runtime World}
    {q : ssa.SsaProgram} {slot : Usize} {withReds rebuilt floated withHeap : ssa.SsaFunction}
    {external : FullMachine.Exports} {optimized lowered redsProgram heapProgram : FullSsa.Program}
    {start redsEntry heapEntry entry : FullMachine.State World} {base block : Nat}
    (linked : PlacedEntry q slot withHeap external optimized lowered entry base block)
    {f : ssa.SsaFunction} (atSlot : q.functions.val[slot.val]? = some f)
    (checks : CheckedLowering f withReds rebuilt floated withHeap)
    (redProjection : CoreToFullSsa.program (replaceFunction q slot withReds) external = some redsProgram)
    (heapProjection : CoreToFullSsa.program (replaceFunction q slot rebuilt) external = some heapProgram)
    (outside : ExternalOutside external f.mod_atom.val)
    (related : EntryAgreement .reductions atSlot withReds start redsEntry)
    (heapRelated : EntryAgreement .heap (replacement_at atSlot withReds) rebuilt redsEntry heapEntry)
    (small : has_large_pool floated = ok false) (sameEntry : heapEntry = entry) :
    ObservableTraceRefines (executionTraces runtime lowered entry)
      (executionTraces runtime optimized start) :=
  linked.finite_at atSlot checks redProjection heapProjection outside related heapRelated
    (fun _ => sameEntry) (fun large => Bool.noConfusion (Result.ok_injective (small.symm.trans large)))

open Gvn (ReferenceExternalEntries instructionCount)
open SsaToMach.LowerRtPlacement (rebuild_heap_checks_layout)

/-- At a linked function entry every LowerRt phase refines finite
observations, for either size of literal pool. The SSA verifier facts are
used at the actual linked reads of definitions that the planner moves. -/
theorem PlacedEntry.finite {World : Type} {runtime : Runtime World}
    {q : ssa.SsaProgram} {slot : Usize} {withReds rebuilt floated withHeap : ssa.SsaFunction}
    {external : FullMachine.Exports} {optimized lowered redsProgram heapProgram : FullSsa.Program}
    {start redsEntry : FullMachine.State World} {base : Nat}
    (call : ExportedCall) (process : Process World)
    {heapPoint loweredPoint : FullMachine.Point}
    (linked : PlacedEntry q slot withHeap external optimized lowered
      (FullMachine.State.initial loweredPoint process call.args) base 0)
    {f : ssa.SsaFunction} (atSlot : q.functions.val[slot.val]? = some f)
    (checks : CheckedLowering f withReds rebuilt floated withHeap)
    (redProjection : CoreToFullSsa.program (replaceFunction q slot withReds) external = some redsProgram)
    (heapProjection : CoreToFullSsa.program (replaceFunction q slot rebuilt) external = some heapProgram)
    (outside : ExternalOutside external f.mod_atom.val)
    (related : EntryAgreement .reductions atSlot withReds start redsEntry)
    (heapRelated : EntryAgreement .heap (replacement_at atSlot withReds) rebuilt redsEntry
      (FullMachine.State.initial heapPoint process call.args))
    (checked : ssa.verify.verify_code rebuilt = ok 0#u8)
    (rowsFit : rebuilt.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount rebuilt.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments rebuilt = ok graph → graph.slist.val.length < 2 ^ 32)
    (heapEntries : ReferenceExternalEntries (replaceFunction q slot rebuilt) external)
    (loweredEntries : ReferenceExternalEntries (replaceFunction q slot withHeap) external)
    (validHeap : call.ValidFor heapProgram) (validLowered : call.ValidFor lowered)
    (startsHeap : call.entry heapProgram = some heapPoint)
    (startsLowered : call.entry lowered = some loweredPoint) :
    ObservableTraceRefines
      (executionTraces runtime lowered (FullMachine.State.initial loweredPoint process call.args))
      (executionTraces runtime optimized start) := by
  have same := elide_float_checks_of_projection
    (List.mem_of_getElem? (replacement_at atSlot rebuilt)) heapProjection checks.elided
  apply linked.finite_at atSlot checks redProjection heapProjection outside related heapRelated
  · intro small
    cases checks.sunk with
    | small _ =>
      rw [same] at linked
      have equal := Option.some.inj (heapProjection.symm.trans linked.loweredProgram)
      rw [equal, startsLowered] at startsHeap
      cases Option.some.inj startsHeap
      rfl
    | large large _ =>
      exact Bool.noConfusion (Result.ok_injective (small.symm.trans large))
  · intro guard
    cases checks.sunk with
    | small small =>
      exact Bool.noConfusion (Result.ok_injective (small.symm.trans guard))
    | large large run =>
      obtain ⟨moves, flags, plan, applied⟩ := run
      rw [same] at large plan applied
      have redsModule := congrArg ssa.SsaFunction.mod_atom
        (insert_cycle_reductions_layout checks.inserted).1
      have heapModule := congrArg ssa.SsaFunction.mod_atom
        (rebuild_heap_checks_layout checks.rebuiltChecks).1
      change withReds.mod_atom = f.mod_atom at redsModule
      change rebuilt.mod_atom = withReds.mod_atom at heapModule
      have outsideHeap : ExternalOutside external rebuilt.mod_atom.val := by rwa [heapModule, redsModule]
      exact SsaToMach.LowerRtLiteralTrace.apply_moves_finite runtime (replacement_at atSlot rebuilt)
        large plan applied checked rowsFit fits edgesFit outsideHeap
        heapEntries (by simpa only [replace_twice] using loweredEntries) heapProjection
        (by simpa only [replace_twice] using linked.loweredProgram)
        call process validHeap validLowered startsHeap startsLowered

/-- Link the real optimizer invocation, checked lowering with a small literal
pool and the emitted conditional-return and backedge regions. The input
to `CheckedLowering` is already split or has no wide operations. Conditional
returns retain their local instruction bounds. The emitted backedges lift
the rank from the second production cycle check. -/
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
    (linked : PlacedEntry q slot withHeap external (program q) lowered entry base block)
    {redsProgram heapProgram : FullSsa.Program} {redsEntry heapEntry : FullMachine.State World}
    (redProjection : CoreToFullSsa.program (replaceFunction q slot withReds) external = some redsProgram)
    (heapProjection : CoreToFullSsa.program (replaceFunction q slot rebuilt) external = some heapProgram)
    (outside : ExternalOutside external (q.functions.val[slot.val]'found).mod_atom.val)
    (related : EntryAgreement .reductions (List.getElem?_eq_getElem found) withReds (initial q) redsEntry)
    (heapRelated : EntryAgreement .heap (replacement_at (List.getElem?_eq_getElem found) withReds)
      rebuilt redsEntry heapEntry)
    (small : has_large_pool floated = ok false)
    (sameEntry : heapEntry = entry)
    (body : SiteBody lowered runtime entry)
    (head : (withHeap.blocks.val[block]'linked.blockInFunction).instrs.val[0]? =
      some (.RedsCheck body.cost))
    {loopCost : U32} (region : HoistedBackedge withHeap loopCost)
    (placement : SsaToMach.FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (x86Flags : X86Flags) (a64Flags : NZCV)
    (stack : StackWindow) (atStart : m.pc = 0) (flags : m.mulOverflow = none)
    (x86Counter : (m.regs 14).toInt = entry.process.reds)
    (a64Counter : (m.regs 27).toInt = entry.process.reds)
    (tested : body.condition.read entry.frame.regs = some (.bool value))
    (encoded : m.regs 1 = boolWord value) :
    let site := linked.site found body head
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) ∧
    observableTraces (executionTraces runtime (program p) (initial p))
      [.evReturn (.int (site.word value).bv.toInt)] ∧
    (∃ out e address,
      ∃ quiet : QuietLayout (x86RedsBackend e.buf.val) (site.byteCosts address) (address 0) 8,
        encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ address 16 = e.buf.val.length ∧
        site.Refines placement value (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
          (x86Reload clobber x86Flags stack) (fun cpu => cpu.r 0) address (x86Init address m) ∧
        SiteQuietBounds (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
          (site.byteCosts address) quiet.inside (address 3) 5 7) ∧
    (∃ out e address,
      ∃ quiet : QuietLayout (a64RedsBackend e.buf.val) (site.byteCosts address) (address 0) 11,
        encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ address 16 = e.buf.val.length ∧
        site.Refines placement value (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
          (a64Reload clobber a64Flags stack) (fun cpu => cpu.x 0) address (a64Init address m) ∧
        SiteQuietBounds (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
          (site.byteCosts address) quiet.inside (address 3) 8 10) ∧
    X86BackedgeEmitted withHeap loopCost ∧ A64BackedgeEmitted withHeap loopCost := by
  dsimp only
  let site := linked.site found body head
  have optRefines := extracted_optimize_program_with_stats_fullTraceRefines runtime passes ran
  obtain ⟨rank⟩ := checks.certificate (localPoints withHeap) (fun _ _ edge => edge) (fun _ charge => charge)
  obtain ⟨xout, xe, xaddr, xquiet, xemit, xok, xend, xrun, _, _, _, xbound⟩ :=
    site.x86_with_preemption placement m value clobber x86Flags stack atStart flags x86Counter tested encoded
  obtain ⟨aout, ae, aaddr, aquiet, aemit, aok, aend, arun, _, _, _, abound⟩ :=
    site.a64_with_preemption placement m value clobber a64Flags stack atStart flags a64Counter tested encoded
  have lowerRefines := linked.finite_small (runtime := runtime) (List.getElem?_eq_getElem found) checks
    redProjection heapProjection outside related heapRelated small sameEntry
  exact ⟨optRefines, optRefines.finite _ (lowerRefines _
      (Site.source_return site placement value xrun)),
    ⟨xout, xe, xaddr, xquiet, xemit, xok, xend, xrun, xbound⟩,
    ⟨aout, ae, aaddr, aquiet, aemit, aok, aend, arun, abound⟩,
    x86_hoisted_backedge region rank, a64_hoisted_backedge region rank⟩

end BeamcProofs.Sim.EndToEnd
