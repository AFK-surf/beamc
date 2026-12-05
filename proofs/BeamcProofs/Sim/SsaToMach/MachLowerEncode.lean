import BeamcProofs.Sim.SsaToMach.MachLowerLocations
import BeamcProofs.Sim.SsaToMach.MachLowerMoves
import BeamcProofs.Sim.MachToIsa.X86Program
import BeamcProofs.Sim.MachToIsa.A64Program

namespace BeamcProofs.Sim.SsaToMach.MachLowerEncode

open Aeneas.Std Aeneas.Std.Result BeamcCore.Opt BeamcCore.Opt.RegProofs
open BeamcProofs.Spec.Mach
open BeamcProofs.X86 (Em)
open beamc_core
open BeamcProofs.Sim.SsaToMach.RegAllocSound
open BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc

/-- The encoder numbers the FP bank from 32 and addresses spills relative to SP. -/
def readLocation (regs : Nat → BitVec 64) (mem : Memory) (sp : BitVec 64) :
    Loc → BitVec 64
  | .gpr r => regs r
  | .fpr r => regs (32 + r)
  | .slot off => mem.read64 (sp + BitVec.ofNat 64 off)

theorem x86_location_read {m : MState} {cpu : X86St}
    {ty : ssa.ValType} {frame : U32} {loc : witness.PhysLoc}
    (okLoc : MachLocOK .LinuxX86_64 ty frame loc) (matched : RegsRelX86 m cpu) :
    readLocation cpu.r cpu.mem (cpu.r 4) (physLocToMachLoc loc) =
      readLocation m.regs m.mem (m.regs 4) (physLocToMachLoc loc) := by
  cases loc with
  | SpillSlot off =>
    simp only [physLocToMachLoc, readLocation, matched.mem, matched.regs 4 (by decide)]
  | Reg r =>
    by_cases general : r.val < 32
    · have valid : r.val < 16 := by
        simp [MachLocOK, general, allowed] at okLoc
        omega
      simpa only [physLocToMachLoc, ite_eq_left general, readLocation] using matched.regs _ valid
    · have valid : X86Fpr r.val := by
        simp [MachLocOK, general, allowed, X86Fpr] at okLoc ⊢
        omega
      have index : 32 + (r.val - 32) = r.val := by omega
      simpa only [physLocToMachLoc, ite_eq_right general, readLocation, index]
        using matched.tracked r.val (.inr valid)

theorem a64_location_read {t : Target} {m : MState} {cpu : A64St}
    {ty : ssa.ValType} {frame : U32} {loc : witness.PhysLoc}
    (arch : t ≠ .LinuxX86_64) (okLoc : MachLocOK t ty frame loc)
    (matched : RegsRel m cpu) :
    readLocation cpu.x cpu.mem cpu.sp (physLocToMachLoc loc) =
      readLocation m.regs m.mem (m.regs 31) (physLocToMachLoc loc) := by
  cases loc with
  | SpillSlot off =>
    simp only [physLocToMachLoc, readLocation, matched.mem, matched.sp]
  | Reg r =>
    by_cases general : r.val < 32
    · have valid : A64Reg r.val := by
        cases t <;> simp [MachLocOK, general, allowed, A64Reg] at arch okLoc ⊢ <;> omega
      simpa only [physLocToMachLoc, ite_eq_left general, readLocation] using matched.regs _ valid
    · have valid : A64Fpr r.val := by
        cases t <;> simp [MachLocOK, general, allowed, A64Fpr] at arch okLoc ⊢ <;> omega
      have index : 32 + (r.val - 32) = r.val := by omega
      simpa only [physLocToMachLoc, ite_eq_right general, readLocation, index]
        using matched.tracked r.val (.inr valid)

/-- The suffix built by the production parallel mover consists of straight-line
operations in the encoder's Mach semantics. -/
theorem parallel_move_straight {before after : BeamcCore.Mach.mach.Sel}
    {src dst : Slice BeamcCore.Mach.mach.MLoc}
    (run : BeamcCore.Mach.mach.parallel_move before src dst = ok after) :
    let source := if before.in_cold then before.cold else before.ops
    let target := if before.in_cold then after.cold else after.ops
    ∃ moves, target.val = source.val ++ moves ∧ ∀ op ∈ moves, Straight op := by
  have extension := MachLowerMoves.parallel_move_extension run
  have straight : ∀ op, MachLowerMoves.MoveOp op → Straight op := by
    intro op move
    cases op <;> simp_all [MachLowerMoves.MoveOp, Straight]
  by_cases cold : before.in_cold = true
  · simp only [ite_eq_left cold] at extension ⊢
    obtain ⟨moves, appended, kinds⟩ := extension.2
    exact ⟨moves, appended, fun op member => straight op (kinds op member)⟩
  · simp only [ite_eq_right cold] at extension ⊢
    obtain ⟨moves, appended, kinds⟩ := extension.2
    exact ⟨moves, appended, fun op member => straight op (kinds op member)⟩

theorem x86_validated_location_read {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {w : witness.FuncRegAllocWitness}
    {locs : Aeneas.Std.alloc.vec.Vec (Option witness.PhysLoc)}
    {slot : Nat} {loc : witness.PhysLoc} {m : MState} {cpu : X86St}
    (checked : BeamcCore.Mach.mach.validate_regalloc_w f live webs .LinuxX86_64 w = ok (.Ok locs))
    (atSlot : locs.val[slot]? = some (some loc)) (matched : RegsRelX86 m cpu) :
    readLocation cpu.r cpu.mem (cpu.r 4) (physLocToMachLoc loc) =
      readLocation m.regs m.mem (m.regs 4) (physLocToMachLoc loc) := by
  obtain ⟨_, _, valid⟩ := MachLowerLocations.validate_regalloc_w_locations checked slot loc atSlot
  exact x86_location_read valid matched

theorem a64_validated_location_read {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {w : witness.FuncRegAllocWitness} {t : Target}
    {locs : Aeneas.Std.alloc.vec.Vec (Option witness.PhysLoc)}
    {slot : Nat} {loc : witness.PhysLoc} {m : MState} {cpu : A64St}
    (arch : t ≠ .LinuxX86_64)
    (checked : BeamcCore.Mach.mach.validate_regalloc_w f live webs t w = ok (.Ok locs))
    (atSlot : locs.val[slot]? = some (some loc)) (matched : RegsRel m cpu) :
    readLocation cpu.x cpu.mem cpu.sp (physLocToMachLoc loc) =
      readLocation m.regs m.mem (m.regs 31) (physLocToMachLoc loc) := by
  obtain ⟨_, _, valid⟩ := MachLowerLocations.validate_regalloc_w_locations checked slot loc atSlot
  exact a64_location_read arch valid matched

/-- A location agreement established by selection transfers across the emitted x86 layout. -/
theorem x86_emitted_phys_read {addr : Nat → Nat} {m : MState} {cpu : X86St}
    {phys : PhysMach} {ty : ssa.ValType} {frame : U32} {loc : witness.PhysLoc}
    (matched : X86Match addr m cpu) (okLoc : MachLocOK .LinuxX86_64 ty frame loc)
    (selected : readLocation m.regs m.mem (m.regs 4) (physLocToMachLoc loc) =
      (phys.read (physLocToMachLoc loc)).toBitVec) :
    readLocation cpu.r cpu.mem (cpu.r 4) (physLocToMachLoc loc) =
      (phys.read (physLocToMachLoc loc)).toBitVec :=
  (x86_location_read okLoc matched.2).trans selected

/-- At an AArch64 layout boundary where no move is deferred, every selected location is readable. -/
theorem a64_emitted_phys_read {addr : Nat → Nat} {pending : Nat → A64PendingMove}
    {t : Target} {m : MState} {cpu : A64St}
    {phys : PhysMach} {ty : ssa.ValType} {frame : U32} {loc : witness.PhysLoc}
    (arch : t ≠ .LinuxX86_64) (boundary : pending m.pc = none)
    (matched : A64FusedMatch addr pending m cpu) (okLoc : MachLocOK t ty frame loc)
    (selected : readLocation m.regs m.mem (m.regs 31) (physLocToMachLoc loc) =
      (phys.read (physLocToMachLoc loc)).toBitVec) :
    readLocation cpu.x cpu.mem cpu.sp (physLocToMachLoc loc) =
      (phys.read (physLocToMachLoc loc)).toBitVec :=
  (a64_location_read arch okLoc ((a64_fused_match_boundary boundary).mp matched).2).trans selected

/-- Run the extracted x86 encoder on the same op list used by the Mach execution.
The resulting native execution preserves the final physical location readings. -/
theorem x86_emit_ops_phys_trace (e0 : Em) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (primBase : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → FragX86 op)
    (localLabels : LocalLabels ops.val labels.val)
    (bufferBound : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (branchBound : 10 * ops.val.length < 2147483648)
    {m final : MState} {cpu : X86St} {trace : List Obs} {phys : PhysMach} {frame : U32}
    (run : Star (BeamcProofs.Sim.machLTS ops.val) m trace final)
    (entry : m.pc = 0) (start : cpu.pc = e0.buf.val.length) (registers : RegsRelX86 m cpu)
    (selected : ∀ ty loc, MachLocOK .LinuxX86_64 ty frame loc →
      readLocation final.regs final.mem (final.regs 4) (physLocToMachLoc loc) =
        (phys.read (physLocToMachLoc loc)).toBitVec) :
    ∃ out e, ∃ addr : Nat → Nat, ∃ cpu',
      encode.x86_64.emit_ops e0 ops labels safepoints primBase = ok (out, e) ∧
      out.bad = false ∧ Star (x86LTS e.buf.val) cpu trace cpu' ∧ cpu'.pc = addr final.pc ∧
      ∀ ty loc, MachLocOK .LinuxX86_64 ty frame loc →
        readLocation cpu'.r cpu'.mem (cpu'.r 4) (physLocToMachLoc loc) =
          (phys.read (physLocToMachLoc loc)).toBitVec := by
  obtain ⟨out, e, addr, emitted, valid, base, sim⟩ :=
    x86_emit_ops_sim e0 ops labels safepoints primBase fragment localLabels bufferBound branchBound
  have initial : X86Match addr m cpu := ⟨by rw [entry, base, start], registers⟩
  obtain ⟨cpu', path, matched⟩ := sim.trace_preserved run cpu initial
  exact ⟨out, e, addr, cpu', emitted, valid, path, matched.1,
    fun ty loc okLoc => x86_emitted_phys_read matched okLoc (selected ty loc okLoc)⟩

/-- At any boundary with no pending fusion, the AArch64 trace ends with the
same physical reads as the Mach execution. The program end is such a boundary. -/
theorem a64_emit_ops_phys_trace (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (primBase : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → FragA64 op)
    (localLabels : LocalLabels ops.val labels.val)
    (bufferBound : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (branchBound : 20 * ops.val.length < 1048576)
    {t : Target} (arch : t ≠ .LinuxX86_64)
    {m final : MState} {cpu : A64St} {trace : List Obs} {phys : PhysMach} {frame : U32}
    (run : Star (BeamcProofs.Sim.machLTS ops.val) m trace final)
    (entry : m.pc = 0) (start : cpu.pc = e0.buf.val.length) (registers : RegsRel m cpu)
    (selected : ∀ ty loc, MachLocOK t ty frame loc →
      readLocation final.regs final.mem (final.regs 31) (physLocToMachLoc loc) =
        (phys.read (physLocToMachLoc loc)).toBitVec) :
    ∃ out e, ∃ addr : Nat → Nat, ∃ pending : Nat → A64PendingMove, ∃ cpu',
      encode.aarch64.emit_ops e0 ops labels safepoints primBase = ok (out, e) ∧
      out.bad = false ∧ Star (a64LTS e.buf.val) cpu trace cpu' ∧ cpu'.pc = addr final.pc ∧
      pending ops.val.length = none ∧
      (pending final.pc = none → ∀ ty loc, MachLocOK t ty frame loc →
        readLocation cpu'.x cpu'.mem cpu'.sp (physLocToMachLoc loc) =
          (phys.read (physLocToMachLoc loc)).toBitVec) := by
  obtain ⟨out, e, addr, pending, emitted, valid, base, noEntry, noExit, sim⟩ :=
    a64_emit_ops_sim e0 ops labels safepoints primBase fragment localLabels bufferBound branchBound
  have initial : A64FusedMatch addr pending m cpu :=
    (a64_fused_match_boundary (by rwa [entry])).mpr ⟨by rw [entry, base, start], registers⟩
  obtain ⟨cpu', path, matched⟩ := sim.trace_preserved run cpu initial
  exact ⟨out, e, addr, pending, cpu', emitted, valid, path, matched.1, noExit,
    fun boundary ty loc okLoc => a64_emitted_phys_read arch boundary matched okLoc (selected ty loc okLoc)⟩

end BeamcProofs.Sim.SsaToMach.MachLowerEncode
