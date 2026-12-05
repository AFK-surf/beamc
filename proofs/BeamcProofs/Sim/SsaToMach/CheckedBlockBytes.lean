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
  | 2 => 10
  | 3 => 13
  | _ => 16

private theorem locatedLabel (site : Site p runtime entry) {reds : U8} {i : Nat} {l : U32}
    (atLabel : LabelAt (site.ops reds).val l i) : i = labelPc l ∧ l.val < 5 := by
  have bound : i < 17 := getSome_lt atLabel
  unfold LabelAt at atLabel
  interval_cases i <;> change some _ = some (mach.MachOp.Label l) at atLabel <;> cases atLabel <;> decide

theorem labels (site : Site p runtime entry) (reds : U8) :
    LocalLabels (site.ops reds).val 5 := by
  constructor
  · intro _ _ found
    exact (locatedLabel site found).2
  · intro _ _ _ a b
    exact (locatedLabel site a).1.trans (locatedLabel site b).1.symm
  · intro i cc l found
    have bound : i < 17 := getSome_lt found
    interval_cases i <;> change some _ = some (localBranchOp cc l) at found <;>
      cases cc <;> unfold localBranchOp at found <;> cases found <;>
      first | exact ⟨2, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨16, rfl⟩

theorem x86Fragment (site : Site p runtime entry) (i : Nat) (op : mach.MachOp)
    (found : (site.ops 14#u8).val[i]? = some op) : FragX86 op := by
  have bound : i < 17 := getSome_lt found
  interval_cases i <;> change some _ = some op at found <;> cases found <;>
    first | exact .inr (fun _ _ => rfl) | trivial |
      exact (by decide : (0 : Nat) < 16) | exact (by decide : (1 : Nat) < 16) |
      exact (by decide : (14 : Nat) < 16) |
      exact (show X86Tracked 1 ∧ (4 : Nat) < 16 from ⟨.inl (by decide), by decide⟩)

theorem a64Fragment (site : Site p runtime entry) (i : Nat) (op : mach.MachOp)
    (found : (site.ops 27#u8).val[i]? = some op) : FragA64 op := by
  have bound : i < 17 := getSome_lt found
  interval_cases i <;> change some _ = some op at found <;> cases found <;>
    first | exact .inr (fun _ _ => rfl) | trivial |
      exact (show A64Tracked 1 ∧ A64Base 31 from ⟨.inl (by unfold A64Reg; decide), .inr rfl⟩)

def x86Reload (clobber : Nat → BitVec 64) (flags : X86Flags)
    (stack : StackWindow) (cpu : X86St) : X86St :=
  { cpu with
    r := fun r => refillReg 14#u8 clobber r (cpu.r r)
    flags
    mem := coldStack stack (cpu.r 4) cpu.mem }

def a64Reload (clobber : Nat → BitVec 64) (flags : NZCV) (stack : StackWindow) (cpu : A64St) : A64St :=
  { cpu with
    x := fun r => refillReg 27#u8 clobber r (cpu.x r)
    nzcv := flags
    mem := coldStack stack cpu.sp cpu.mem }

private theorem x86Reload_match (clobber : Nat → BitVec 64) (flags : X86Flags)
    (stack : StackWindow) {address m cpu}
    (matched : X86Match address m cpu) :
    X86Match address (refill 14#u8 clobber stack m) (x86Reload clobber flags stack cpu) := by
  refine ⟨matched.1, fun r tracked => ?_, ?_, ?_, ?_⟩
  · change refillReg 14#u8 clobber r (cpu.r r) = refillReg 14#u8 clobber r (m.regs r)
    rw [matched.2.tracked r tracked]
  · simp [refill]
  · change coldStack stack (cpu.r 4) cpu.mem =
      coldStack stack (m.regs 4) m.mem
    rw [matched.2.regs 4 (by decide), matched.2.mem]
  · simp [refill]

private theorem a64Reload_match (clobber : Nat → BitVec 64) (flags : NZCV)
    (stack : StackWindow) {address pending m cpu}
    (phase : pending m.pc = none) (matched : A64FusedMatch address pending m cpu) :
    A64FusedMatch address pending (refill 27#u8 clobber stack m) (a64Reload clobber flags stack cpu) := by
  have ordinary := (a64_fused_match_boundary phase).mp matched
  apply (a64_fused_match_boundary (m := refill 27#u8 clobber stack m) (s := a64Reload clobber flags stack cpu) phase).mpr
  refine ⟨ordinary.1, fun r tracked => ?_, ?_, ?_, ?_, ?_⟩
  · change refillReg 27#u8 clobber r (cpu.x r) = refillReg 27#u8 clobber r (m.regs r)
    rw [ordinary.2.tracked r tracked]
  · simp [refill]
  · change cpu.sp = refillReg 27#u8 clobber (stackReg 27#u8).val (m.regs 31)
    rw [refillStack clobber (by decide)]
    exact ordinary.2.sp
  · change coldStack stack cpu.sp cpu.mem = coldStack stack (m.regs 31) m.mem
    rw [ordinary.2.sp, ordinary.2.mem]
  · simp [refill]

private theorem storePhase {src base : U8} {off : I32} {before after words}
    (effect : A64StraightEffect (.Store src base off) before after words) :
    after = none := by
  cases effect <;> rfl

/-- A byte run consists of the actual debit and branch, the modeled runtime
return on the taken edge, and actual instructions up to the return boundary.
The cold run saves its live word before Yield and restores it after Yield.
The source trace charges the full cost. The decoded branch uses the clipped
native immediate, and the language observations agree after erasing yields. -/
def Site.Refines (site : Site p runtime entry) (placement : FullTrace.Placement) (value : Bool)
    (I : Mach.LTS) (reds : RedsBackend I.St) (reload : I.St → I.St)
    (result : I.St → BitVec 64) (address : Nat → Nat) (cpu : I.St) : Prop :=
  let taken := decide (entry.process.reds ≤ site.nativeCost)
  let ret := FullVal.int (site.word value).bv.toInt
  ∃ trace debit saved last,
    TracedStep.run (FullTrace.step runtime p placement) 4 entry =
      (trace ++ [.evReturn ret], some (.inl (.returned ret))) ∧
    reds.check cpu site.nativeCost taken debit ∧
    reds.pc debit = address (if taken then 6 else 2) ∧
    Mach.Star I debit [] saved ∧
    reds.pc saved = address (if taken then 8 else 2) ∧
    (taken = true → reds.counter (reload saved) = abi.CONTEXT_REDS.bv) ∧
    Mach.Star I (if taken then reload saved else saved) [] last ∧
    reds.pc last = address 16 ∧ result last = (site.word value).bv ∧
    eraseYields trace = eraseYields (yieldTrace taken) ∧
    trace = yieldTrace (decide (entry.process.reds < site.cost.val))

private theorem Site.linkBytes (site : Site p runtime entry) (placement : FullTrace.Placement)
    (clobber : Nat → BitVec 64) (stack : StackWindow)
    {I : Mach.LTS} {reds : U8} {backend : RedsBackend I.St} {address : Nat → Nat}
    {agree : MState → I.St → Prop} {reload : I.St → I.St} {result : I.St → BitVec 64}
    (sim : Mach.ForwardSim (Sim.machLTS (site.ops reds).val) I agree)
    (pc : ∀ {m cpu}, agree m cpu → backend.pc cpu = address m.pc)
    (returnReg : ∀ {m cpu}, m.pc = 16 → agree m cpu → result cpu = m.regs 0)
    (reloadMatch : ∀ {m cpu}, m.pc = 8 → agree m cpu → agree (refill reds clobber stack m) (reload cpu))
    (reloadCounter : ∀ cpu, backend.counter (reload cpu) = abi.CONTEXT_REDS.bv)
    (check : ∀ {m n cpu taken}, m.pc = 0 → agree m cpu →
      MachReduction (site.ops reds).val reds site.debit m taken n →
      ∃ last, backend.check cpu site.nativeCost taken last ∧ agree n last)
    {m : MState} {cpu : I.St} {value : Bool}
    (initial : m.pc = 0) (matched : agree m cpu)
    (counter : (m.regs reds.val).toInt = entry.process.reds) (counterReg : reds.val ≠ 1)
    (stackNe : (stackReg reds).val ≠ reds.val)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    site.Refines placement value I backend reload result address cpu := by
  let taken := decide (entry.process.reds ≤ site.nativeCost)
  obtain ⟨trace, debited, stored, final, source, reduced, atDebit, saveMach, atStore,
      continueMach, atFinal, returned, quiet, exactTrace⟩ :=
    site.execute placement initial counter counterReg stackNe clobber stack tested encoded
  obtain ⟨debit, decoded, debitMatch⟩ := check initial matched reduced
  obtain ⟨saved, saveNative, savedMatch⟩ := sim.trace_preserved saveMach debit debitMatch
  have position : debited.pc = if taken then 6 else 2 := by cases h : taken <;> simpa [taken, h] using atDebit
  have follows : agree (if taken then refill reds clobber stack stored else stored)
      (if taken then reload saved else saved) := by
    cases h : taken
    · simpa [h] using savedMatch
    · simpa [h] using reloadMatch (by simpa [taken, h] using atStore) savedMatch
  obtain ⟨last, continueNative, finalMatch⟩ := sim.trace_preserved continueMach _ follows
  exact ⟨trace, debit, saved, last, source, decoded, (pc debitMatch).trans (congrArg address position),
    saveNative, (pc savedMatch).trans (congrArg address atStore), fun _ => reloadCounter saved,
    continueNative, (pc finalMatch).trans (congrArg address atFinal),
    (returnReg atFinal finalMatch).trans returned, quiet, exactTrace⟩

theorem Site.x86_refines_layout (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : X86Flags) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 14).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value)
    {code : List U8} {address : Nat → Nat}
    (placed : X86Layout (site.ops 14#u8).val code address) :
    site.Refines placement value (x86LTS code) (x86RedsBackend code) (x86Reload clobber coldFlags stack)
        (fun cpu => cpu.r 0) address (x86Init address m) := by
  refine site.linkBytes (reds := 14#u8) (backend := x86RedsBackend code) (reload := x86Reload clobber coldFlags stack)
    placement clobber stack (sim_x86_of_layout placed) (fun h => h.1)
    (fun _ h => h.2.regs 0 (by decide)) (fun _ h => x86Reload_match clobber coldFlags stack h)
    (fun _ => by simp [x86RedsBackend, x86Reload, refillReg]) ?_ initial
    (x86Init_match address m flags) counter (by decide) (by unfold stackReg; decide) tested encoded
  intro before after cpu taken _ matching reduced
  change ∃ last, X86Reduction code cpu site.nativeCost taken last ∧ X86Match address after last
  rw [← site.debit_val]
  exact placed.reduction matching reduced

/-- Successful extraction of the x86 emitter layout supplies the debit and
branch bytes and the remaining instruction path. -/
theorem Site.x86 (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : X86Flags) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 14).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    ∃ out e address,
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      site.Refines placement value (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (x86Reload clobber coldFlags stack)
        (fun cpu => cpu.r 0) address (x86Init address m) := by
  obtain ⟨out, e, address, emitted, valid, _, placed⟩ :=
    x86_emit_ops_layout ⟨alloc.vec.Vec.new _⟩ (site.ops 14#u8) 5#u32 0#usize 0#u32
      (x86Fragment site) (labels site _) (by change 170 < U32.max; scalar_tac) (by change 170 < 2147483648; decide)
  exact ⟨out, e, address, emitted, valid,
    site.x86_refines_layout placement m value clobber coldFlags stack initial flags counter tested encoded placed⟩

set_option maxRecDepth 4096 in
theorem Site.a64_refines_layout (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : NZCV) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 27).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value)
    {code : List U8} {address : Nat → Nat} {pending : Nat → A64PendingMove}
    (first : pending 0 = none)
    (placed : A64Layout (site.ops 27#u8).val code address pending) :
    site.Refines placement value (a64LTS code) (a64RedsBackend code) (a64Reload clobber coldFlags stack)
        (fun cpu => cpu.x 0) address (a64Init address m) := by
  obtain ⟨_, _, _, store, _⟩ :=
    placed.straight 7 (.Store 1#u8 (stackReg 27#u8) saveOffset) rfl trivial
  have afterSave : pending 8 = none := storePhase store
  have finish : pending 16 = none := (placed.label 16 4#u32 rfl).1
  refine site.linkBytes (reds := 27#u8) (backend := a64RedsBackend code) (reload := a64Reload clobber coldFlags stack)
    placement clobber stack (sim_a64_of_layout placed) (fun h => h.1)
    (fun pos h => ((a64_fused_match_boundary (pos.symm ▸ finish)).mp h).2.regs 0 (by unfold A64Reg; decide))
    (fun pos h => a64Reload_match clobber coldFlags stack (pos.symm ▸ afterSave) h)
    (fun _ => by simp [a64RedsBackend, a64Reload, refillReg])
    ?_ initial ((a64_fused_match_boundary (initial.symm ▸ first)).mpr (a64Init_match address m flags))
    counter (by decide) (by unfold stackReg; decide) tested encoded
  intro before after cpu taken pos matching reduced
  change ∃ last, A64Reduction code cpu site.nativeCost taken last ∧ A64FusedMatch address pending after last
  rw [← site.debit_val]
  exact placed.reduction (pos.symm ▸ first) matching reduced

set_option maxRecDepth 2048 in
/-- The AArch64 layout starts, suspends, and returns outside a fused move. -/
theorem Site.a64 (site : Site p runtime entry) (placement : FullTrace.Placement)
    (m : MState) (value : Bool) (clobber : Nat → BitVec 64) (coldFlags : NZCV) (stack : StackWindow)
    (initial : m.pc = 0) (flags : m.mulOverflow = none)
    (counter : (m.regs 27).toInt = entry.process.reds)
    (tested : site.condition.read entry.frame.regs = some (.bool value)) (encoded : m.regs 1 = boolWord value) :
    ∃ out e address,
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      site.Refines placement value (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (a64Reload clobber coldFlags stack)
        (fun cpu => cpu.x 0) address (a64Init address m) := by
  obtain ⟨out, e, address, pending, emitted, valid, _, first, _, placed⟩ :=
    a64_emit_ops_layout ⟨alloc.vec.Vec.new _⟩ (site.ops 27#u8) 5#u32 0#usize 0#u32
      (a64Fragment site) (labels site _) (by change 340 < U32.max; scalar_tac)
      (by change 340 < 1048576; decide)
  exact ⟨out, e, address, emitted, valid,
    site.a64_refines_layout placement m value clobber coldFlags stack initial flags counter tested encoded first placed⟩

end BeamcProofs.Sim.SsaToMach.CheckedBlock
