import BeamcProofs.Sim.SsaToMach.MachLowerParallel
import BeamcProofs.Sim.SsaToMach.MachLowerEncode

namespace BeamcProofs.Sim.SsaToMach.MachLowerParallelEncode

open Aeneas.Std Aeneas.Std.Result
open beamc_core BeamcProofs.Spec.Mach
open BeamcProofs.X86 (Em)
open MachLowerMoveEffects MachLowerMoveValues MachLowerParallel

def readable (tracked : Nat → Prop) : MoveCell → Prop
  | .reg r => tracked r
  | .word _ => True

def readWord (regs : Nat → BitVec 64) (mem : Memory) : MoveCell → BitVec 64
  | .reg r => regs r
  | .word addr => mem.read64 addr

def a64ReadableReg (r : Nat) : Prop := A64Tracked r ∨ r = 31

def a64MoveReg (s : A64St) (r : Nat) : BitVec 64 :=
  if r = 31 then s.sp else s.x r

private theorem a64_move_reg_agreement {m : MState} {s : A64St}
    (matched : RegsRel m s) (r : Nat) (tracked : a64ReadableReg r) :
    a64MoveReg s r = m.regs r := by
  rcases tracked with (gpr | fpr) | rfl
  · simp [a64MoveReg, show r ≠ 31 by have := gpr.1; omega, matched.regs _ gpr]
  · simp [a64MoveReg, show r ≠ 31 by have := fpr.1; omega, matched.tracked _ (.inr fpr)]
  · simpa [a64MoveReg] using matched.sp

private theorem read_agreement {tracked : Nat → Prop} {m : MState}
    {regs : Nat → BitVec 64} {memory : Memory}
    (matchRegs : ∀ r, tracked r → regs r = m.regs r) (matchMemory : memory = m.mem)
    {cell : MoveCell} (valid : readable tracked cell) : readWord regs memory cell = readCell m cell := by
  cases cell with
  | reg r => exact matchRegs r valid
  | word _ => simp [readWord, readCell, matchMemory]

def ISAWordTransfer (regs : BeamcCore.Mach.mach.MoveRegs) (base : MoveBases)
    (srcs dsts : List BeamcCore.Mach.mach.MLoc) (tracked : Nat → Prop)
    (entry exit : MoveCell → BitVec 64) : Prop :=
  (∀ (i : Nat) src dst, srcs[i]? = some src → dsts[i]? = some dst →
    readable tracked (cellOf base src) → readable tracked (cellOf base dst) →
      exit (cellOf base dst) = entry (cellOf base src)) ∧
  (∀ cell, readable tracked cell → ProtectedCell regs base dsts cell → exit cell = entry cell)

private theorem transferred {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List BeamcCore.Mach.mach.MLoc} {m : MState} {before after : Ops}
    (sound : SimultaneousMove regs base srcs dsts m before after)
    {pc : Nat} {tracked : Nat → Prop} {entry exit : MoveCell → BitVec 64}
    (start : ∀ cell, readable tracked cell → entry cell = readCell m cell)
    (finish : ∀ cell, readable tracked cell →
      exit cell = readCell ((applyMoveOps m (after.val.drop before.val.length)).goto pc) cell) :
    ISAWordTransfer regs base srcs dsts tracked entry exit := by
  refine ⟨?_, ?_⟩
  · intro i src dst atSrc atDst rs rd
    rw [finish _ rd, start _ rs]
    change readMoveLoc base (applyMoveOps m (after.val.drop before.val.length)) dst = readMoveLoc base m src
    exact sound.assigned i src dst atSrc atDst
  · intro cell valid unaffected
    rw [finish _ valid, start _ valid]
    cases cell <;> exact sound.untouched _ unaffected

private theorem suffix_trace {m : MState} {before after : Ops}
    (ops : Slice mach.MachOp) (code : ops.val = after.val.drop before.val.length)
    (entry : m.pc = 0) (executable : ∀ op ∈ ops.val, MoveExecutable op) :
    Star (BeamcProofs.Sim.machLTS ops.val) m []
      ((applyMoveOps m (after.val.drop before.val.length)).goto ops.val.length) := by
  have programEq : [] ++ ops.val ++ [] = ops.val := by simp
  have trace := programEq ▸ move_trace [] ops.val [] m entry executable
  rw [← code]
  simpa only [List.length_nil, Nat.zero_add] using trace

/-- Running the real x86-64 emission of the mover's suffix implements the
same simultaneous copies and preserves the same untouched physical words. -/
theorem x86_emit_parallel_move {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List BeamcCore.Mach.mach.MLoc} {m : MState} {before after : Ops}
    (sound : SimultaneousMove regs base srcs dsts m before after)
    (e0 : Em) (ops : Slice mach.MachOp) (code : ops.val = after.val.drop before.val.length)
    (labels : U32) (safepoints : Usize) (primBase : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → FragX86 op)
    (executable : ∀ op ∈ ops.val, MoveExecutable op) (localLabels : LocalLabels ops.val labels.val)
    (bufferBound : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (branchBound : 10 * ops.val.length < 2147483648)
    {cpu : X86St} (entry : m.pc = 0) (start : cpu.pc = e0.buf.val.length) (initial : RegsRelX86 m cpu) :
    ∃ out e, ∃ addr : Nat → Nat, ∃ cpu' : X86St,
      encode.x86_64.emit_ops e0 ops labels safepoints primBase = ok (out, e) ∧
      out.bad = false ∧ Star (x86LTS e.buf.val) cpu [] cpu' ∧ cpu'.pc = addr ops.val.length ∧
      ISAWordTransfer regs base srcs dsts X86Tracked (readWord cpu.r cpu.mem) (readWord cpu'.r cpu'.mem) := by
  obtain ⟨out, e, addr, emitted, valid, entryAddr, sim⟩ :=
    x86_emit_ops_sim e0 ops labels safepoints primBase fragment localLabels bufferBound branchBound
  have matchEntry : X86Match addr m cpu := ⟨by rw [entry, entryAddr, start], initial⟩
  obtain ⟨cpu', path, matched⟩ :=
    sim.trace_preserved (suffix_trace (before := before) (after := after) ops code entry executable)
      cpu matchEntry
  exact ⟨out, e, addr, cpu', emitted, valid, path, matched.1,
    transferred sound (fun _ => read_agreement initial.tracked initial.mem)
      (fun _ => read_agreement matched.2.tracked matched.2.mem)⟩

/-- Running the real AArch64 emission of the mover's suffix implements the
same word transfers at the completed fusion boundary. -/
theorem a64_emit_parallel_move {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List BeamcCore.Mach.mach.MLoc} {m : MState} {before after : Ops}
    (sound : SimultaneousMove regs base srcs dsts m before after)
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (code : ops.val = after.val.drop before.val.length)
    (labels : U32) (safepoints : Usize) (primBase : U32)
    (fragment : ∀ (i : Nat) op, ops.val[i]? = some op → FragA64 op)
    (executable : ∀ op ∈ ops.val, MoveExecutable op) (localLabels : LocalLabels ops.val labels.val)
    (bufferBound : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (branchBound : 20 * ops.val.length < 1048576)
    {cpu : A64St} (entry : m.pc = 0) (start : cpu.pc = e0.buf.val.length) (initial : RegsRel m cpu) :
    ∃ out e, ∃ addr : Nat → Nat, ∃ cpu' : A64St,
      encode.aarch64.emit_ops e0 ops labels safepoints primBase = ok (out, e) ∧
      out.bad = false ∧ Star (a64LTS e.buf.val) cpu [] cpu' ∧ cpu'.pc = addr ops.val.length ∧
      ISAWordTransfer regs base srcs dsts a64ReadableReg
        (readWord (a64MoveReg cpu) cpu.mem) (readWord (a64MoveReg cpu') cpu'.mem) := by
  obtain ⟨out, e, addr, pending, emitted, valid, entryAddr, noEntry, noExit, sim⟩ :=
    a64_emit_ops_sim e0 ops labels safepoints primBase fragment localLabels bufferBound branchBound
  have matchEntry : A64FusedMatch addr pending m cpu :=
    (a64_fused_match_boundary (by rwa [entry])).mpr ⟨by rw [entry, entryAddr, start], initial⟩
  obtain ⟨cpu', path, matched⟩ :=
    sim.trace_preserved (suffix_trace (before := before) (after := after) ops code entry executable)
      cpu matchEntry
  have final := ((a64_fused_match_boundary noExit).mp matched).2
  exact ⟨out, e, addr, cpu', emitted, valid, path, matched.1,
    transferred sound (fun _ => read_agreement (a64_move_reg_agreement initial) initial.mem)
      (fun _ => read_agreement (a64_move_reg_agreement final) final.mem)⟩

end BeamcProofs.Sim.SsaToMach.MachLowerParallelEncode
