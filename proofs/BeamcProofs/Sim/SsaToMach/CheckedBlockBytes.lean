import BeamcProofs.Sim.SsaToMach.CheckedBlock
import BeamcProofs.Sim.EndToEnd.X86
import BeamcProofs.Sim.EndToEnd.A64

namespace BeamcProofs.Sim.SsaToMach.CheckedBlock

open Aeneas.Std Result beamc_core
open BeamcProofs.Spec
open BeamcProofs.Sim.EndToEnd (x86Init x86Init_match a64Init a64Init_match)
open Opt.FullPassSound (eraseYields)

private def labelPc (l : U32) : Nat :=
  match l.val with
  | 0 => 2
  | 1 => 6
  | 2 => 8
  | 3 => 11
  | _ => 14

private theorem locatedLabel (site : Site p runtime entry) {reds : U8} {i : Nat} {l : U32}
    (atLabel : LabelAt (site.ops reds).val l i) : i = labelPc l ∧ l.val < 5 := by
  have bound : i < 15 := getSome_lt atLabel
  unfold LabelAt at atLabel
  interval_cases i <;> change some _ = some (mach.MachOp.Label l) at atLabel <;> cases atLabel <;> decide

private theorem labels (site : Site p runtime entry) (reds : U8) :
    LocalLabels (site.ops reds).val 5 := by
  constructor
  · intro _ _ found
    exact (locatedLabel site found).2
  · intro _ _ _ a b
    exact (locatedLabel site a).1.trans (locatedLabel site b).1.symm
  · intro i cc l found
    have bound : i < 15 := getSome_lt found
    interval_cases i <;> change some _ = some (localBranchOp cc l) at found <;>
      cases cc <;> unfold localBranchOp at found <;> cases found <;>
      first | exact ⟨2, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨14, rfl⟩

private theorem x86Fragment (site : Site p runtime entry) (i : Nat) (op : mach.MachOp)
    (found : (site.ops 14#u8).val[i]? = some op) : FragX86 op := by
  have bound : i < 15 := getSome_lt found
  interval_cases i <;> change some _ = some op at found <;> cases found <;>
    first | exact .inr (fun _ _ => rfl) | trivial |
      exact (by decide : (0 : Nat) < 16) | exact (by decide : (1 : Nat) < 16) |
      exact (by decide : (14 : Nat) < 16)

private theorem a64Fragment (site : Site p runtime entry) (i : Nat) (op : mach.MachOp)
    (found : (site.ops 27#u8).val[i]? = some op) : FragA64 op := by
  have bound : i < 15 := getSome_lt found
  interval_cases i <;> change some _ = some op at found <;> cases found <;>
    first | exact .inr (fun _ _ => rfl) | trivial

def x86Reload (cpu : X86St) : X86St :=
  cpu.write 14 abi.CONTEXT_REDS.bv

def a64Reload (cpu : A64St) : A64St :=
  { cpu with x := Function.update cpu.x 27 abi.CONTEXT_REDS.bv }

private theorem x86Reload_match {address m cpu} (matched : X86Match address m cpu) :
    X86Match address (refill 14#u8 m) (x86Reload cpu) := by
  refine ⟨matched.1, fun r tracked => ?_, ?_, matched.2.mem, ?_⟩
  · exact x86_write_regs matched.2 14#u8 _ (by decide) r tracked
  · simp [refill, MState.setFlags]
  · simp [refill, MState.setFlags]

private theorem a64Reload_match {address pending m cpu} (phase : pending m.pc = none)
    (matched : A64FusedMatch address pending m cpu) :
    A64FusedMatch address pending (refill 27#u8 m) (a64Reload cpu) := by
  have ordinary := (a64_fused_match_boundary phase).mp matched
  have registers := rel_write_keep ordinary.2 (d := 27) (.inl (by unfold A64Reg; decide)) abi.CONTEXT_REDS.bv
  apply (a64_fused_match_boundary (m := refill 27#u8 m) (s := a64Reload cpu) phase).mpr
  refine ⟨ordinary.1, registers.1, ?_, registers.sp, registers.mem, ?_⟩
  · simp [refill, MState.setFlags]
  · simp [refill, MState.setFlags]

/-- A byte run consists of the actual debit and branch, the modeled runtime
return on the taken edge, and actual instructions up to the return boundary.
The trace records the scheduling observation from the decoded branch. -/
def Site.Refines (site : Site p runtime entry) (placement : FullTrace.Placement) (value : Bool)
    (I : Mach.LTS) (reds : RedsBackend I.St) (reload : I.St → I.St)
    (result : I.St → BitVec 64) (address : Nat → Nat) (cpu : I.St) : Prop :=
  let taken := decide (entry.process.reds ≤ site.cost.val.toNat)
  let ret := FullVal.int (site.word value).bv.toInt
  ∃ trace debit last,
    TracedStep.run (FullTrace.step runtime p placement) 4 entry =
      (trace ++ [.evReturn ret], some (.inl (.returned ret))) ∧
    reds.check cpu site.cost.val.toNat taken debit ∧
    reds.pc debit = address (if taken then 6 else 2) ∧
    (taken = true → reds.counter (reload debit) = abi.CONTEXT_REDS.bv) ∧
    Mach.Star I (if taken then reload debit else debit) [] last ∧
    reds.pc last = address 14 ∧ result last = (site.word value).bv ∧
    eraseYields trace = eraseYields (yieldTrace taken) ∧
    (entry.process.reds ≠ site.cost.val.toNat → trace = yieldTrace taken)

private theorem Site.linkBytes (site : Site p runtime entry) (placement : FullTrace.Placement)
    {I : Mach.LTS} {reds : U8} {backend : RedsBackend I.St} {address : Nat → Nat}
    {agree : MState → I.St → Prop} {reload : I.St → I.St} {result : I.St → BitVec 64}
    (sim : Mach.ForwardSim (Sim.machLTS (site.ops reds).val) I agree)
    (pc : ∀ {m cpu}, agree m cpu → backend.pc cpu = address m.pc)
    (returnReg : ∀ {m cpu}, m.pc = 14 → agree m cpu → result cpu = m.regs 0)
    (reloadMatch : ∀ {m cpu}, m.pc = 6 → agree m cpu → agree (refill reds m) (reload cpu))
    (reloadCounter : ∀ cpu, backend.counter (reload cpu) = abi.CONTEXT_REDS.bv)
    (check : ∀ {m n cpu taken}, m.pc = 0 → agree m cpu →
      MachReduction (site.ops reds).val reds site.cost m taken n →
      ∃ last, backend.check cpu site.cost.val.toNat taken last ∧ agree n last)
    {m : MState} {cpu : I.St} {value : Bool}
    (initial : m.pc = 0) (matched : agree m cpu)
    (counter : (m.regs reds.val).toInt = entry.process.reds) (counterReg : reds.val ≠ 1)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    site.Refines placement value I backend reload result address cpu := by
  let taken := decide (entry.process.reds ≤ site.cost.val.toNat)
  obtain ⟨trace, debited, final, source, reduced, atDebit, continueMach, atFinal, returned, quiet, exactTrace⟩ :=
    site.execute placement initial counter counterReg tested encoded
  obtain ⟨debit, decoded, debitMatch⟩ := check initial matched reduced
  have position : debited.pc = if taken then 6 else 2 := by cases h : taken <;> simpa [taken, h] using atDebit
  have follows : agree (if taken then refill reds debited else debited) (if taken then reload debit else debit) := by
    cases h : taken
    · simpa [h] using debitMatch
    · simpa [h] using reloadMatch (by simpa [h] using position) debitMatch
  obtain ⟨last, continueNative, finalMatch⟩ := sim.trace_preserved continueMach _ follows
  exact ⟨trace, debit, last, source, decoded, (pc debitMatch).trans (congrArg address position),
    fun _ => reloadCounter debit, continueNative, (pc finalMatch).trans (congrArg address atFinal),
    (returnReg atFinal finalMatch).trans returned, quiet, exactTrace⟩

/-- Successful extraction of the x86 emitter layout supplies the debit and
branch bytes and the remaining instruction path. -/
theorem Site.x86 (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 14).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    ∃ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      site.Refines placement value (x86LTS e.buf.val) (x86RedsBackend e.buf.val) x86Reload
        (fun cpu => cpu.r 0) address (x86Init address m) := by
  obtain ⟨out, e, address, emitted, valid, _, placed⟩ :=
    x86_emit_ops_layout ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32
      (x86Fragment site) (labels site _) (by change 150 < U32.max; scalar_tac) (by change 150 < 2147483648; decide)
  refine ⟨out, e, address, emitted, valid, ?_⟩
  refine site.linkBytes (reds := 14#u8) (backend := x86RedsBackend e.buf.val) (reload := x86Reload)
    placement (sim_x86_of_layout placed) (fun h => h.1)
    (fun _ h => h.2.regs 0 (by decide)) (fun _ h => x86Reload_match h)
    (fun cpu => by simp [x86RedsBackend, x86Reload, X86St.write]) ?_ initial
    (x86Init_match address m flags) counter (by decide) tested encoded
  intro before after cpu taken _ matching reduced
  change ∃ last, X86Reduction e.buf.val cpu site.cost.val.toNat taken last ∧ X86Match address after last
  exact placed.reduction matching reduced

set_option maxRecDepth 4096 in
/-- The AArch64 layout starts, suspends, and returns outside a fused move. -/
theorem Site.a64 (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 27).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    ∃ out e address,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      site.Refines placement value (a64LTS e.buf.val) (a64RedsBackend e.buf.val) a64Reload
        (fun cpu => cpu.x 0) address (a64Init address m) := by
  obtain ⟨out, e, address, pending, emitted, valid, _, first, _, placed⟩ :=
    a64_emit_ops_layout ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32
      (a64Fragment site) (labels site _) (by change 300 < U32.max; scalar_tac)
      (by change 300 < 1048576; decide)
  have cold : pending 6 = none := (placed.label 6 1#u32 rfl).1
  have finish : pending 14 = none := (placed.label 14 4#u32 rfl).1
  refine ⟨out, e, address, emitted, valid, ?_⟩
  refine site.linkBytes (reds := 27#u8) (backend := a64RedsBackend e.buf.val) (reload := a64Reload)
    placement (sim_a64_of_layout placed) (fun h => h.1)
    (fun pos h => ((a64_fused_match_boundary (pos.symm ▸ finish)).mp h).2.regs 0 (by unfold A64Reg; decide))
    (fun pos h => a64Reload_match (pos.symm ▸ cold) h)
    (fun _ => by simp [a64RedsBackend, a64Reload])
    ?_ initial ((a64_fused_match_boundary (initial.symm ▸ first)).mpr (a64Init_match address m flags))
    counter (by decide) tested encoded
  intro before after cpu taken pos matching reduced
  change ∃ last, A64Reduction e.buf.val cpu site.cost.val.toNat taken last ∧ A64FusedMatch address pending after last
  exact placed.reduction (pos.symm ▸ first) matching reduced

end BeamcProofs.Sim.SsaToMach.CheckedBlock
