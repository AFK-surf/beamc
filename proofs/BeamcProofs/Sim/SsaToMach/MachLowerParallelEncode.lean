import BeamcProofs.Sim.SsaToMach.MachLowerParallel
import BeamcProofs.Sim.SsaToMach.MachLowerMoveOperands

namespace BeamcProofs.Sim.SsaToMach.MachLowerParallelEncode

open Aeneas.Std Aeneas.Std.Result
open beamc_core BeamcProofs.Spec.Mach
open BeamcProofs.X86 (Em)
open BeamcCore.Opt (Target)
open MachLowerMoveEffects MachLowerMoveValues MachLowerParallel
open MachLowerLocations MachLowerMoveOperands MachLowerA64Moves
open MachLowerMoves (moveOps putMove loadMove extraAddress)

def readable (tracked : Nat → Prop) : MoveCell → Prop
  | .reg r => tracked r
  | .word _ => True

def readWord (regs : Nat → BitVec 64) (mem : Memory) : MoveCell → BitVec 64
  | .reg r => regs r
  | .word addr => mem.read64 addr

def a64ReadableReg (r : Nat) : Prop := MoveTracked r ∨ r = 31

def a64MoveReg (s : A64St) (r : Nat) : BitVec 64 :=
  if r = 31 then s.sp else s.x r

private theorem a64_move_reg_agreement {m : MState} {s : A64St}
    (matched : MoveRegsRel m s) (r : Nat) (tracked : a64ReadableReg r) :
    a64MoveReg s r = m.regs r := by
  rcases tracked with (gpr | fpr) | rfl
  · simp [a64MoveReg, show r ≠ 31 by have := gpr.1; omega, matched.tracked _ (.inl gpr)]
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
theorem x86_emit_parallel_move {ri : mach.RegInfo} {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List BeamcCore.Mach.mach.MLoc} {m : MState} {before after : Ops}
    (sound : SimultaneousMove regs base srcs dsts m before after)
    (e0 : Em) (ops : Slice mach.MachOp) (code : ops.val = after.val.drop before.val.length)
    (labels : U32) (safepoints : Usize) (primBase : U32)
    {spill frame : U32} {types : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {locs : alloc.vec.Vec (Option BeamcCore.Opt.witness.PhysLoc)}
    (regInfo : BeamcCore.Mach.mach.reg_info .LinuxX86_64 = ok ri)
    (moveRegs : BeamcCore.Mach.mach.MoveRegs.new ri = ok regs)
    (locations : LocationsOK .LinuxX86_64 spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ BeamcCore.Mach.mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs ++ dsts, MoveLocation ri locs loc)
    (bufferBound : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (branchBound : 10 * ops.val.length < 2147483648)
    {cpu : X86St} (entry : m.pc = 0) (start : cpu.pc = e0.buf.val.length) (initial : RegsRelX86 m cpu) :
    ∃ out e, ∃ addr : Nat → Nat, ∃ cpu' : X86St,
      encode.x86_64.emit_ops e0 ops labels safepoints primBase = ok (out, e) ∧
      out.bad = false ∧ Star (x86LTS e.buf.val) cpu [] cpu' ∧ cpu'.pc = addr ops.val.length ∧
      ISAWordTransfer regs base srcs dsts X86Tracked (readWord cpu.r cpu.mem) (readWord cpu'.r cpu'.mem) := by
  obtain ⟨fragment, executable, localLabels⟩ :
      (∀ (i : Nat) op, ops.val[i]? = some op → FragX86 op) ∧
        (∀ op ∈ ops.val, MoveExecutable op) ∧ LocalLabels ops.val labels.val := by
    rw [code]
    exact x86_parallel_operands regInfo moveRegs locations spillFits frameFits inputs sound labels.val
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
same word transfers. The move suffix emits one word per operation. -/
theorem a64_emit_parallel_move {t : Target} {ri : mach.RegInfo} {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List BeamcCore.Mach.mach.MLoc} {m : MState} {before after : Ops}
    (sound : SimultaneousMove regs base srcs dsts m before after)
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (code : ops.val = after.val.drop before.val.length)
    (labels : U32) (safepoints : Usize) (primBase : U32)
    {spill frame : U32} {types : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {locs : alloc.vec.Vec (Option BeamcCore.Opt.witness.PhysLoc)}
    (arch : t ≠ .LinuxX86_64) (regInfo : BeamcCore.Mach.mach.reg_info t = ok ri)
    (moveRegs : BeamcCore.Mach.mach.MoveRegs.new ri = ok regs)
    (locations : LocationsOK t spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ BeamcCore.Mach.mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs ++ dsts, MoveLocation ri locs loc)
    (bufferBound : e0.buf.val.length + 4 * ops.val.length ≤ U32.max)
    {cpu : A64St} (start : cpu.pc = e0.buf.val.length) (initial : MoveRegsRel m cpu) :
    ∃ out e, ∃ cpu' : A64St,
      encode.aarch64.emit_ops e0 ops labels safepoints primBase = ok (out, e) ∧
      out.bad = false ∧ Star (a64LTS e.buf.val) cpu [] cpu' ∧
      cpu'.pc = e0.buf.val.length + 4 * ops.val.length ∧
      cpu'.nzcv = cpu.nzcv ∧ ISAWordTransfer regs base srcs dsts a64ReadableReg
        (readWord (a64MoveReg cpu) cpu.mem) (readWord (a64MoveReg cpu') cpu'.mem) := by
  have fragment : ∀ (i : Nat) op, ops.val[i]? = some op → MoveFragment op := by
    rw [code]
    exact (a64_parallel_operands arch regInfo moveRegs locations spillFits frameFits inputs sound labels.val).1
  obtain ⟨out, e, cpu', emitted, valid, path, last, flags, final⟩ :=
    emit_moves e0 ops labels safepoints primBase fragment bufferBound start initial
  refine ⟨out, e, cpu', emitted, valid, path, last, flags,
    transferred (pc := 0) sound (fun _ => read_agreement (a64_move_reg_agreement initial) initial.mem) ?_⟩
  intro cell readable
  rw [← code]
  have same := read_agreement (a64_move_reg_agreement final) final.mem readable
  cases cell <;> exact same

private theorem hot_move_boundary_positions {before after : MachLowerMoveValues.Ops}
    {whole : Slice mach.MachOp} {moved tail : List mach.MachOp}
    (appended : after.val = before.val ++ moved)
    (embedded : whole.val = after.val ++ tail)
    {i : Nat} {op : mach.MachOp} (inSuffix : before.val.length ≤ i)
    (atExit : i + 1 = after.val.length) (lastMove : after.val[i]? = some op) :
    moved[i - before.val.length]? = some op ∧
      whole.val[i]? = some op ∧ whole.val[i + 1]? = tail.head? := by
  refine ⟨?_, ?_, ?_⟩
  · rwa [appended, List.getElem?_append_right inSuffix] at lastMove
  · rw [embedded, List.getElem?_append_left (by omega)]
    exact lastMove
  · rw [embedded, atExit, List.getElem?_append_right (by omega), Nat.sub_self]
    cases tail <;> rfl

/-- A nonempty hot parallel move appends its proven suffix to the selector.
If the last operation is a register move, its following operation in the
whole function cannot fuse across the boundary under the stated contract. -/
theorem a64_parallel_move_hot_boundary {before after : BeamcCore.Mach.mach.Sel}
    {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases} {m : MState}
    {srcs dsts : Slice BeamcCore.Mach.mach.MLoc}
    (regsRun : BeamcCore.Mach.mach.MoveRegs.new before.ri = ok regs)
    (layout : BatchLayout regs base srcs.val dsts.val) (bases : MoveBaseAgreement regs base m)
    (run : BeamcCore.Mach.mach.parallel_move before srcs dsts = ok after) (hot : before.in_cold = false)
    {whole : Slice mach.MachOp} {tail : List mach.MachOp}
    (embedded : whole.val = after.ops.val ++ tail)
    (boundary : ∀ next, tail.head? = some next → NoMoveFusion next)
    {i : Nat} {d s : U8} (inSuffix : before.ops.val.length ≤ i)
    (atExit : i + 1 = after.ops.val.length) (lastMove : after.ops.val[i]? = some (.MovRR d s))
    (e : encode.aarch64.A64Emitter) :
    ∃ moved, whole.val = before.ops.val ++ moved ++ tail ∧
      moved[i - before.ops.val.length]? = some (.MovRR d s) ∧
      whole.val[i]? = some (.MovRR d s) ∧ whole.val[i + 1]? = tail.head? ∧
      (∀ next, tail.head? = some next → e.fuse_mov d s next = ok (false, e)) := by
  have sound := parallel_move_sound regsRun layout bases run
  simp only [hot, Bool.false_eq_true, ite_false] at sound
  obtain ⟨moved, appended, _⟩ := sound.suffix
  obtain ⟨atMove, inWhole, atNext⟩ := hot_move_boundary_positions appended embedded inSuffix atExit lastMove
  exact ⟨moved, by rw [embedded, appended], atMove, inWhole, atNext,
    fun next head => fuse_mov_at_boundary e d s (boundary next head)⟩

/-- Emit any operation of the production hot move directly in the function
slice. The next operation after the slice can be a call, branch or jump. -/
theorem a64_emit_parallel_move_window {t : Target} {ri : mach.RegInfo}
    {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {before after : BeamcCore.Mach.mach.Sel} {m : MState}
    {srcs dsts : Slice BeamcCore.Mach.mach.MLoc}
    (target : t ≠ .LinuxX86_64) (regInfo : BeamcCore.Mach.mach.reg_info t = ok ri)
    (sameBank : before.ri = ri) (regsRun : BeamcCore.Mach.mach.MoveRegs.new ri = ok regs)
    (layout : BatchLayout regs base srcs.val dsts.val) (bases : MoveBaseAgreement regs base m)
    (run : BeamcCore.Mach.mach.parallel_move before srcs dsts = ok after) (hot : before.in_cold = false)
    {spill frame : U32} {types : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {locs : alloc.vec.Vec (Option BeamcCore.Opt.witness.PhysLoc)}
    (locations : LocationsOK t spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ BeamcCore.Mach.mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs.val ++ dsts.val, MoveLocation ri locs loc)
    {whole : Slice mach.MachOp} {tail : List mach.MachOp}
    (embedded : whole.val = after.ops.val ++ tail) {i : Usize}
    (boundary : i.val + 1 = after.ops.val.length →
      ∀ next, tail.head? = some next → NoMoveFusion next)
    (afterPrefix : before.ops.val.length ≤ i.val) (inside : i.val < after.ops.val.length)
    (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState) (primBase : U32)
    (room : e.buf.val.length + 4 ≤ U32.max) :
    ∃ op e' word, after.ops.val[i.val]? = some op ∧
      encode.aarch64.emit_op e st whole i primBase = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ BeamcProofs.le32 word ∧ MoveWord op word := by
  have sound := parallel_move_sound (sameBank.symm ▸ regsRun) layout bases run
  simp only [hot, Bool.false_eq_true, ite_false] at sound
  obtain ⟨moved, appended, _⟩ := sound.suffix
  have starts : whole.val = before.ops.val ++ moved ++ tail := by rw [embedded, appended]
  have valid : ∀ (k : Nat) op, moved[k]? = some op → MoveFragment op := by
    have checked := (a64_parallel_operands target regInfo regsRun locations spillFits frameFits inputs sound 0).1
    rwa [appended, List.drop_left] at checked
  have kWithin : i.val - before.ops.val.length < moved.length := by
    rw [appended, List.length_append] at inside
    omega
  obtain ⟨op, e', word, located, emitted, bytes, sound⟩ :=
    emit_move_window starts valid (i := i) (by omega)
      (fun last => boundary (by simpa only [appended, List.length_append] using last))
      kWithin e st primBase room
  exact ⟨op, e', word, by rwa [appended, List.getElem?_append_right afterPrefix], emitted, bytes, sound⟩


private theorem copy_reg_operands {regs : BeamcCore.Mach.mach.MoveRegs}
    {src dst : BeamcCore.Mach.mach.MLoc} {d r : U8}
    (copy : mach.MachOp.MovRR d r ∈ moveOps regs src dst) : src = .Reg r ∧ dst = .Reg d := by
  cases src <;> cases dst <;> simp only [moveOps, loadMove, putMove, extraAddress] at copy
  case Reg.Reg original source =>
    split at copy
    · simp at copy
    · have operands : d = source ∧ r = original := by simpa using copy
      exact ⟨congrArg _ operands.2.symm, congrArg _ operands.1.symm⟩
  all_goals simp at copy

private theorem a64_copy_regs {t : Target} {ri : mach.RegInfo} {regs : BeamcCore.Mach.mach.MoveRegs}
    {base : MoveBases} {srcs dsts : List BeamcCore.Mach.mach.MLoc}
    (arch : t ≠ .LinuxX86_64) (regInfo : BeamcCore.Mach.mach.reg_info t = ok ri)
    (regsRun : BeamcCore.Mach.mach.MoveRegs.new ri = ok regs)
    (layout : BatchLayout regs base srcs dsts) {d r : U8}
    (operands : CopyOperands regs srcs dsts (.MovRR d r))
    (fragment : MoveFragment (.MovRR d r)) : A64Tracked d.val ∧ A64Tracked r.val := by
  have ip1 : regs.s0.val = 17 := by
    cases t <;> simp only [BeamcCore.Mach.mach.reg_info] at regInfo <;>
      cases Result.ok_injective regInfo <;> cases Result.ok_injective regsRun <;>
      first | exact (arch rfl).elim | simp [beamc_core.mach.A64_REGS]
  obtain ⟨source, atSrc, dest, atDst, emitted⟩ := operands
  obtain ⟨rfl, rfl⟩ := copy_reg_operands emitted
  have tracks {reg : U8} (present : BeamcCore.Mach.mach.MLoc.Reg reg ∈ srcs ++ dsts ++ [.Reg regs.s1])
      (valid : MoveTracked reg.val) : A64Tracked reg.val := by
    refine valid.imp (fun gpr => ⟨gpr.1, gpr.2, ?_⟩) id
    have distinct : reg.val ≠ regs.s0.val := by
      rcases List.mem_append.mp present with input | scratch
      · exact (layout.noScratch _ input).1
      · exact (congrArg UScalar.val (BeamcCore.Mach.mach.MLoc.Reg.inj
          (List.mem_singleton.mp scratch))) ▸ layout.scratch.scratches.symm
    rwa [ip1] at distinct
  exact ⟨tracks (by rw [List.append_assoc]; exact List.mem_append_right _ atDst) fragment.1,
    tracks atSrc fragment.2⟩

/-- The last register copy in a production hot move suffix may fuse with an
ALU successor, such as the first consumer of a call return value. A register
copy never uses AArch64's x17 address temporary, so the existing fused layout
relation applies to the pair. -/
theorem a64_emit_parallel_move_last {t : Target} {ri : mach.RegInfo}
    {regs : BeamcCore.Mach.mach.MoveRegs} {base : MoveBases}
    {before after : BeamcCore.Mach.mach.Sel} {m : MState}
    {srcs dsts : Slice BeamcCore.Mach.mach.MLoc}
    (target : t ≠ .LinuxX86_64) (regInfo : BeamcCore.Mach.mach.reg_info t = ok ri)
    (sameBank : before.ri = ri) (regsRun : BeamcCore.Mach.mach.MoveRegs.new ri = ok regs)
    (layout : BatchLayout regs base srcs.val dsts.val) (bases : MoveBaseAgreement regs base m)
    (run : BeamcCore.Mach.mach.parallel_move before srcs dsts = ok after) (hot : before.in_cold = false)
    {spill frame : U32} {types : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {locs : alloc.vec.Vec (Option BeamcCore.Opt.witness.PhysLoc)}
    (locations : LocationsOK t spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ BeamcCore.Mach.mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs.val ++ dsts.val, MoveLocation ri locs loc)
    {whole : Slice mach.MachOp} {next : mach.MachOp} {tail : List mach.MachOp}
    (embedded : whole.val = after.ops.val ++ next :: tail) (successor : FragA64 next)
    {i : Usize} {d r : U8} (inSuffix : before.ops.val.length ≤ i.val)
    (atExit : i.val + 1 = after.ops.val.length)
    (lastMove : after.ops.val[i.val]? = some (.MovRR d r))
    (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState) (primBase : U32)
    (room : e.buf.val.length + 20 ≤ U32.max) :
    (e.fuse_mov d r next = ok (false, e) ∧
      ∃ e' word, encode.aarch64.emit_op e st whole i primBase = ok (1#usize, e', st) ∧
        e'.buf.val = e.buf.val ++ BeamcProofs.le32 word ∧ MoveWord (.MovRR d r) word) ∨
    (∃ e', e.fuse_mov d r next = ok (true, e') ∧
      encode.aarch64.emit_op e st whole i primBase = ok (2#usize, e', st) ∧
      A64Emission (.MovRR d r) e st e st none (some (d, r)) ∧
      A64Emission next e st e' st (some (d, r)) none) := by
  have sound := parallel_move_sound (sameBank.symm ▸ regsRun) layout bases run
  simp only [hot, Bool.false_eq_true, ite_false] at sound
  obtain ⟨moved, appended, _⟩ := sound.suffix
  obtain ⟨atSuffix, atMove, atNext⟩ := hot_move_boundary_positions appended embedded inSuffix atExit lastMove
  have atEmitted : (after.ops.val.drop before.ops.val.length)[i.val - before.ops.val.length]? =
      some (.MovRR d r) := by simpa only [appended, List.drop_left] using atSuffix
  have copied := sound.operands _ (List.mem_of_getElem? atEmitted)
  have fragment := (a64_parallel_operands target regInfo regsRun locations spillFits frameFits inputs sound 0).1
    _ _ atEmitted
  obtain ⟨dst, src⟩ := a64_copy_regs target regInfo regsRun layout copied fragment
  exact emit_move_with_successor e st whole i primBase d r next atMove atNext dst src successor room

end BeamcProofs.Sim.SsaToMach.MachLowerParallelEncode
