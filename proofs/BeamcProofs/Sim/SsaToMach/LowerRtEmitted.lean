import BeamcProofs.Sim.SsaToMach.LowerRtPreemption
import BeamcProofs.Sim.SsaToMach.LowerRtPlacement
import BeamcProofs.Sim.SsaToMach.CheckedBlockBytes

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt beamc_core
open BeamcProofs.Spec
open BeamcProofs.Ssa (ppEdge ppReds)
open CycleReductions (Collects ReachableBoundedPreemption functionRankBound verify_cycle_x86_preemption verify_cycle_a64_preemption)
open EndToEnd (PhaseProjection reachableQuietMachine x86Init a64Init)

/-- The selected block starts with its reduction check. Use the emitter's
patched address for that check in the native run. -/
def Site.byteCosts (site : Site p runtime entry) (address : Nat → Nat) (pc : Nat) : Option Nat :=
  if pc = address 0 then some site.nativeCost else none

theorem Site.byteCosts_positive (site : Site p runtime entry) (address : Nat → Nat) :
    ∀ pc cost, site.byteCosts address pc = some cost → 1 ≤ cost := by
  intro pc cost found
  unfold Site.byteCosts at found
  split at found
  · cases Option.some.inj found
    exact (ReductionPlacement.emittedCost_positive site.positive).1
  · cases found

theorem Site.byteCosts_at_entry (site : Site p runtime entry) (address : Nat → Nat) :
    site.byteCosts address (address 0) = some (ReductionPlacement.emittedCost site.cost.val) := by
  simp [Site.byteCosts, Site.nativeCost]

/-- A checked emission executes its actual grouped debit at the patched
entry address. The production hoist and the source trace retain the full
U32 cost, while the native cost map uses the clipped immediate. -/
theorem Site.hoisted_byte_step (site : Site p runtime entry) (placement : FullTrace.Placement)
    {value : Bool} {I : Mach.LTS} {backend : RedsBackend I.St}
    {reload : I.St → I.St} {result : I.St → BitVec 64} {address : Nat → Nat} {cpu : I.St}
    {block : ssa.SsaBlock} {out : alloc.vec.Vec ssa.SsaInstr}
    (hoisted : lower_rt.hoist_reds block site.cost = ok out)
    (atEntry : backend.pc cpu = address 0)
    (refines : site.Refines placement value I backend reload result address cpu) :
    out.val[0]? = some (.RedsCheck site.cost) ∧
    let taken := decide (entry.process.reds ≤ site.nativeCost)
    ∃ trace debit,
      FullTrace.step runtime p placement entry = .next trace (entry.charge runtime site.cost.val).2.advance ∧
      RedsStep backend (site.byteCosts address) cpu (redsEvent taken) debit ∧
      Opt.FullPassSound.eraseYields trace = Opt.FullPassSound.eraseYields (yieldTrace taken) := by
  have head : out.val[0]? = some (.RedsCheck site.cost) := by
    rw [LowerRtPlacement.hoist_reds_rows_of_ok hoisted, ite_eq_left site.positive]
    rfl
  obtain ⟨trace, debit, _, _, _, check, _, _, _, _, _, _, _, quiet, exactTrace⟩ := refines
  subst trace
  exact ⟨head, _, debit, CheckedControl.charge_step site.check,
    .check (atEntry.symm ▸ site.byteCosts_at_entry address) check, quiet⟩

section CheckedFunction

variable {f : ssa.SsaFunction} {collectEdges : ssa.SsaFunction → Aeneas.Std.Result lower_rt.EdgeList}
  (collects : ∀ edges, collectEdges f = ok edges → ∃ rows, Collects f edges rows)
  (vertices : f.blocks.val.length ≤ UScalar.max .U32 + 1)
  (instrs : ∀ block ∈ f.blocks.val, block.instrs.val.length ≤ U32.max)
  (accepted : lower_rt.verify_cycle_reductions collectEdges f = ok (.Ok ()))
  {source : Mach.RedsMachine}
  (projects : ∀ u v, source.edge u v → ppEdge f u v)
  (charges : ∀ u, ppReds f u → source.isRedsNode u)

include collects vertices instrs accepted projects charges

/-- The emitted x86 block has its source trace and cold-return semantics,
and a quiet-run bound on the same bytes and check address. The function's
selection supplies the CFG projection for those emitted addresses. -/
theorem Site.x86_with_preemption (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : X86Flags) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 14).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value)
    (project : ∀ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) →
      out.bad = false →
      ∃ inside : Nat → Prop, inside (address 0) ∧
        (∀ {s t}, inside s.pc → RedsStep (x86RedsBackend e.buf.val) (site.byteCosts address) s none t →
          inside t.pc) ∧ Nonempty (PhaseProjection source (reachableQuietMachine ((x86RedsBackend e.buf.val).machine (site.byteCosts address)) inside))) :
    ∃ out e address, ∃ inside : Nat → Prop,
    ∃ phase : PhaseProjection source (reachableQuietMachine ((x86RedsBackend e.buf.val).machine (site.byteCosts address)) inside),
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ inside (address 0) ∧
      site.Refines placement value (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
        (x86Reload clobber coldFlags stack) (fun cpu => cpu.r 0) address (x86Init address m) ∧
      ReachableBoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (site.byteCosts address) inside
        (phase.bound (functionRankBound f)) := by
  obtain ⟨out, e, address, emitted, valid, execution⟩ :=
    site.x86 placement m value clobber coldFlags stack initial flags counter tested encoded
  obtain ⟨inside, within, closed, ⟨phase⟩⟩ := project out e address emitted valid
  exact ⟨out, e, address, inside, phase, emitted, valid, within, execution,
    verify_cycle_x86_preemption collects vertices instrs accepted projects charges closed phase
      (site.byteCosts_positive address)⟩

/-- The AArch64 emitter gives the corresponding cold-return refinement
and quiet-run bound for the same emitted prefix. -/
theorem Site.a64_with_preemption (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : NZCV) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 27).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value)
    (project : ∀ out e address,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) →
      out.bad = false →
      ∃ inside : Nat → Prop, inside (address 0) ∧
        (∀ {s t}, inside s.pc → RedsStep (a64RedsBackend e.buf.val) (site.byteCosts address) s none t →
          inside t.pc) ∧ Nonempty (PhaseProjection source (reachableQuietMachine ((a64RedsBackend e.buf.val).machine (site.byteCosts address)) inside))) :
    ∃ out e address, ∃ inside : Nat → Prop,
    ∃ phase : PhaseProjection source (reachableQuietMachine ((a64RedsBackend e.buf.val).machine (site.byteCosts address)) inside),
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ inside (address 0) ∧
      site.Refines placement value (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
        (a64Reload clobber coldFlags stack) (fun cpu => cpu.x 0) address (a64Init address m) ∧
      ReachableBoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (site.byteCosts address) inside
        (phase.bound (functionRankBound f)) := by
  obtain ⟨out, e, address, emitted, valid, execution⟩ :=
    site.a64 placement m value clobber coldFlags stack initial flags counter tested encoded
  obtain ⟨inside, within, closed, ⟨phase⟩⟩ := project out e address emitted valid
  exact ⟨out, e, address, inside, phase, emitted, valid, within, execution,
    verify_cycle_a64_preemption collects vertices instrs accepted projects charges closed phase
      (site.byteCosts_positive address)⟩

end CheckedFunction

end BeamcProofs.Sim.SsaToMach.CheckedBlock

namespace BeamcProofs.Sim.SsaToMach.LowerRtPlacement

open Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt beamc_core
open BeamcProofs.Spec

/-- The head row of a successful production hoist supplies the check used
by the selected debit instructions, once the placement identifies that row
in FullSsa. -/
theorem hoisted_entry_reduction {World : Type} {runtime : Runtime World}
    {p : FullSsa.Program} {layout : FullTrace.Placement} {s : FullMachine.State World}
    {block : ssa.SsaBlock} {cost : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    {ops rest : List beamc_core.mach.MachOp} {m : MState} {reg : U8}
    {cold : U32} {target : Nat}
    (hoisted : lower_rt.hoist_reds block cost = ok out) (positive : 0 < cost.val)
    (placed : (p.blocks s.currentModule)[s.frame.point.pc]? = (out.val.map checkRow).head?)
    (compiled : ops.drop m.pc = CheckedControl.reductionOps reg (ReductionPlacement.debitImmediate cost.val) cold ++ rest)
    (coldAt : LabelAt ops cold target) (counter : (m.regs reg.val).toInt = s.process.reds) :
    let debit := ReductionPlacement.debitImmediate cost.val
    let taken := decide (s.process.reds ≤ ReductionPlacement.emittedCost cost.val)
    ∃ trace, FullTrace.step runtime p layout s = .next trace (s.charge runtime cost.val).2.advance ∧
      MachReduction ops reg debit m taken
        (if taken then (machDebit reg debit m).goto target else (machDebit reg debit m).adv) ∧
      Opt.FullPassSound.eraseYields trace = Opt.FullPassSound.eraseYields (yieldTrace taken) := by
  have head : (out.val.map checkRow).head? = some (.control (.checkReductions cost.val)) := by
    rw [hoist_reds hoisted]
    simp [ReductionPlacement.placeCost, Nat.ne_of_gt positive]
  exact CheckedControl.source_reduction_placed positive (placed.trans head) compiled coldAt counter

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
