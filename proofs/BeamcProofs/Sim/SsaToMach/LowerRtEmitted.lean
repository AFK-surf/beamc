import BeamcProofs.Sim.SsaToMach.LowerRtPlacement
import BeamcProofs.Sim.SsaToMach.CheckedX86Quiet
import BeamcProofs.Sim.SsaToMach.CheckedA64Quiet

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt beamc_core
open BeamcProofs.Spec
open EndToEnd (x86Init a64Init)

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

/-- Construct the checked site from the head of the translated production
hoist. The remaining selection data supplies the conditional and return arms. -/
def Site.ofHoisted {World : Type} {runtime : Runtime World}
    {entry : FullMachine.State World} (body : SiteBody p runtime entry)
    {block : ssa.SsaBlock} {out : alloc.vec.Vec ssa.SsaInstr}
    (hoisted : lower_rt.hoist_reds block body.cost = ok out)
    (placed : (p.blocks entry.currentModule)[entry.frame.point.pc]? =
      (out.val.map LowerRtPlacement.checkRow).head?) : Site p runtime entry where
  toSiteBody := body
  check := placed.trans (LowerRtPlacement.hoisted_checkRow_head hoisted body.positive)

/-- A checked emission executes its actual grouped debit at the patched
entry address. The production hoist and the source trace retain the full
U32 cost, while the native cost map uses the clipped immediate. -/
theorem Site.hoisted_byte_step {World : Type} {runtime : Runtime World}
    {entry : FullMachine.State World} (body : SiteBody p runtime entry) (placement : FullTrace.Placement)
    {value : Bool} {I : Mach.LTS} {backend : RedsBackend I.St}
    {reload : I.St → I.St} {result : I.St → BitVec 64} {address : Nat → Nat} {cpu : I.St}
    {block : ssa.SsaBlock} {out : alloc.vec.Vec ssa.SsaInstr}
    (hoisted : lower_rt.hoist_reds block body.cost = ok out)
    (placed : (p.blocks entry.currentModule)[entry.frame.point.pc]? =
      (out.val.map LowerRtPlacement.checkRow).head?)
    (atEntry : backend.pc cpu = address 0)
    (refines : (Site.ofHoisted body hoisted placed).Refines placement value I backend reload result address cpu) :
    let site := Site.ofHoisted body hoisted placed
    out.val[0]? = some (ssa.SsaInstr.RedsCheck site.cost) ∧
    let taken := decide (entry.process.reds ≤ site.nativeCost)
    ∃ trace debit,
      FullTrace.step runtime p placement entry = .next trace (entry.charge runtime site.cost.val).2.advance ∧
      RedsStep backend (site.byteCosts address) cpu (redsEvent taken) debit ∧
      Opt.FullPassSound.eraseYields trace = Opt.FullPassSound.eraseYields (yieldTrace taken) := by
  let site := Site.ofHoisted body hoisted placed
  have head : out.val[0]? = some (ssa.SsaInstr.RedsCheck site.cost) := by
    rw [LowerRtPlacement.hoist_reds_rows_of_ok hoisted, ite_eq_left body.positive]
    rfl
  obtain ⟨trace, debit, _, _, _, check, _, _, _, _, _, _, _, quiet, exactTrace⟩ := refines
  subst trace
  exact ⟨head, _, debit, CheckedControl.charge_step site.check,
    .check (atEntry.symm ▸ site.byteCosts_at_entry address) check, quiet⟩

/-- The emitted x86 block has its source trace and cold-return semantics,
and tight instruction bounds on the emitted bytes. The quiet region covers
the comparison, both branch arms and the restored cold path. -/
theorem Site.x86_with_preemption (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : X86Flags) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 14).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    ∃ out e address, ∃ quiet : QuietLayout (x86RedsBackend e.buf.val) (site.byteCosts address) (address 0) 8,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 16 = e.buf.val.length ∧
      site.Refines placement value (x86LTS e.buf.val) (x86RedsBackend e.buf.val)
        (x86Reload clobber coldFlags stack) (fun cpu => cpu.r 0) address (x86Init address m) ∧
      quiet.inside (address 3) ∧ quiet.inside (address 8) ∧ quiet.inside (address 9) ∧
      SiteQuietBounds (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (site.byteCosts address) quiet.inside
        (address 3) 5 7 := by
  obtain ⟨out, e, address, emitted, valid, stop, layout, quiet, atCompare, atLoad, atRetry, rank⟩ :=
    site.x86_quiet_layout
  have execution := site.x86_refines_layout placement m value clobber coldFlags stack
    initial flags counter tested encoded layout
  refine ⟨out, e, address, quiet, emitted, valid, stop, execution, atCompare, atLoad, atRetry, ?_⟩
  refine quiet.site_bounds (L := x86LTS e.buf.val) rank ?_ (fun check => x86_reduction_steps check)
  intro s t ordinary
  obtain ⟨_, _, fetch, decode, _, executed⟩ := ordinary
  exact x86_step fetch decode executed

/-- The AArch64 emitter gives the corresponding cold-return refinement
and quiet-run bound for the same emitted prefix. -/
theorem Site.a64_with_preemption (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : NZCV) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 27).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    ∃ out e address, ∃ quiet : QuietLayout (a64RedsBackend e.buf.val) (site.byteCosts address) (address 0) 11,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧ address 16 = e.buf.val.length ∧
      site.Refines placement value (a64LTS e.buf.val) (a64RedsBackend e.buf.val)
        (a64Reload clobber coldFlags stack) (fun cpu => cpu.x 0) address (a64Init address m) ∧
      quiet.inside (address 3) ∧ quiet.inside (address 8) ∧ quiet.inside (address 9) ∧
      SiteQuietBounds (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (site.byteCosts address) quiet.inside
        (address 3) 8 10 := by
  obtain ⟨out, e, address, _, emitted, valid, stop, first, layout, quiet, atCompare, atLoad, atRetry, rank⟩ :=
    site.a64_quiet_layout
  have execution := site.a64_refines_layout placement m value clobber coldFlags stack
    initial flags counter tested encoded first layout
  refine ⟨out, e, address, quiet, emitted, valid, stop, execution, atCompare, atLoad, atRetry, ?_⟩
  refine quiet.site_bounds (L := a64LTS e.buf.val) rank ?_ (fun check => a64_reduction_steps check)
  intro s t ordinary
  obtain ⟨_, _, fetch, decode, _, executed⟩ := ordinary
  exact a64_step fetch decode executed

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
  exact CheckedControl.source_reduction_placed positive
    (placed.trans (hoisted_checkRow_head hoisted positive)) compiled coldAt counter

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
