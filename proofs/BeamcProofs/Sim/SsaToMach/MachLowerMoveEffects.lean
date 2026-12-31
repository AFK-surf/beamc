import BeamcProofs.Sim.SsaToMach.MachLowerMoves
import BeamcProofs.Sim.MachToIsa.Effects
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects

open Aeneas.Std Aeneas.Std.Result
open BeamcCore.Mach
open BeamcProofs.Spec.Mach
open MachLowerMoves

/-- The three bases used for machine-word moves. The overflow base is stored
in the real process context and is loaded by the generated move. -/
structure MoveBases where
  stack : BitVec 64
  context : BitVec 64
  extra : BitVec 64

structure MoveBaseAgreement (regs : mach.MoveRegs) (base : MoveBases) (m : MState) : Prop where
  stack : m.regs regs.sp.val = base.stack
  context : m.regs regs.ctx.val = base.context
  extra : m.mem.read64 (base.context + 232#64) = base.extra

structure MoveScratchSeparate (regs : mach.MoveRegs) : Prop where
  scratchStack : regs.s0.val ≠ regs.sp.val
  scratchContext : regs.s0.val ≠ regs.ctx.val
  extraStack : regs.s1.val ≠ regs.sp.val
  extraContext : regs.s1.val ≠ regs.ctx.val
  scratches : regs.s0.val ≠ regs.s1.val

/-- A store into XExtra uses S1 for the pointer. The source of such a store
must be available before S1 is overwritten. -/
def XExtraSourceOK (regs : mach.MoveRegs) (src dst : mach.MLoc) : Prop :=
  match dst with
  | .XExtra _ => ∀ reg, src = .Reg reg → reg.val ≠ regs.s1.val
  | _ => True

def applyMoveOps (m : MState) (ops : List beamc_core.mach.MachOp) : MState :=
  ops.foldl (fun state op => effOp op state) m

theorem applyMoveOps_append (m : MState) (a b : List beamc_core.mach.MachOp) :
    applyMoveOps m (a ++ b) = applyMoveOps (applyMoveOps m a) b :=
  List.foldl_append

inductive MoveCell where
  | reg (id : Nat)
  | word (address : BitVec 64)

def cellOf (base : MoveBases) : mach.MLoc → MoveCell
  | .Reg r => .reg r.val
  | .Slot o => .word (base.stack + o.bv.signExtend 64)
  | .Ctx o => .word (base.context + o.bv.signExtend 64)
  | .XExtra o => .word (base.extra + o.bv.signExtend 64)

def readCell (m : MState) : MoveCell → BitVec 64
  | .reg r => m.regs r
  | .word a => m.mem.read64 a

def readMoveLoc (base : MoveBases) (m : MState) (loc : mach.MLoc) : BitVec 64 :=
  readCell m (cellOf base loc)

def IsExtra : mach.MLoc → Prop
  | .XExtra _ => True
  | _ => False

def CellsDisjoint : MoveCell → MoveCell → Prop
  | .reg r, .reg s => r ≠ s
  | .word a, .word b =>
    ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j
  | _, _ => True

private theorem read64_write64_disjoint (m : Memory) (a b word : BitVec 64)
    (disjoint : CellsDisjoint (.word a) (.word b)) :
    (m.write64 b word).read64 a = m.read64 a := by
  have keep (i : Nat) (inRange : i < 8) :
      (m.write64 b word) (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) := by
    unfold Memory.write64
    have outside : ∀ j ∈ List.range 8, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
      fun j member => disjoint i inRange j (List.mem_range.mp member)
    generalize List.range 8 = offsets at *
    induction offsets generalizing m with
    | nil => rfl
    | cons j tail ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun k member => outside k (List.mem_cons_of_mem _ member))]
      exact Function.update_of_ne (outside j (List.mem_cons_self ..)) _ m
  have firstByte : (m.write64 b word) a = m a := by simpa using keep 0 (by decide)
  change
    (m.write64 b word) (a + BitVec.ofNat 64 7) ++
    (m.write64 b word) (a + BitVec.ofNat 64 6) ++
    (m.write64 b word) (a + BitVec.ofNat 64 5) ++
    (m.write64 b word) (a + BitVec.ofNat 64 4) ++
    (m.write64 b word) (a + BitVec.ofNat 64 3) ++
    (m.write64 b word) (a + BitVec.ofNat 64 2) ++
    (m.write64 b word) (a + BitVec.ofNat 64 1) ++ (m.write64 b word) a =
    m (a + BitVec.ofNat 64 7) ++ m (a + BitVec.ofNat 64 6) ++ m (a + BitVec.ofNat 64 5) ++
    m (a + BitVec.ofNat 64 4) ++ m (a + BitVec.ofNat 64 3) ++ m (a + BitVec.ofNat 64 2) ++
    m (a + BitVec.ofNat 64 1) ++ m a
  rw [firstByte, keep 1 (by decide), keep 2 (by decide), keep 3 (by decide),
    keep 4 (by decide), keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- Every actual emitted single move stores exactly the source word, including
loads through the overflow pointer, memory-to-memory copies, and copies to an
architectural register from either register bank. -/
theorem move_ops_value (regs : mach.MoveRegs) (base : MoveBases) (m : MState)
    (bases : MoveBaseAgreement regs base m) (scratch : MoveScratchSeparate regs)
    (src dst : mach.MLoc) (safe : XExtraSourceOK regs src dst) :
    readMoveLoc base (applyMoveOps m (moveOps regs src dst)) dst = readMoveLoc base m src := by
  obtain ⟨stack, context, extra⟩ := bases
  have spareStack := scratch.scratchStack.symm
  have spareContext := scratch.scratchContext.symm
  have tempStack := scratch.extraStack.symm
  have tempContext := scratch.extraContext.symm
  cases src <;> cases dst <;>
    simp only [moveOps, MachLowerMoves.putMove, MachLowerMoves.loadMove,
      MachLowerMoves.extraAddress, applyMoveOps, readMoveLoc, readCell, cellOf,
      List.foldl_cons, List.foldl_nil]
  case' Reg.Reg src dst =>
    by_cases equal : dst = src
    · subst dst; simp
    · simp [equal, effOp, MState.set]
  case' Reg.XExtra src offset =>
    have free := safe src rfl
    simp [effOp, MState.load64, MState.addr, MState.set, MState.store64, context, extra,
      free, Memory.read64_write64_same]
  case' XExtra.Reg off dst =>
    split <;> simp [effOp, MState.load64, MState.addr, MState.set, context, extra]
  all_goals
    simp [effOp, MState.load64, MState.addr, MState.set, MState.store64, stack, context, extra,
      spareStack, spareContext, tempStack, tempContext, scratch.scratches, Ne.symm scratch.scratches,
      Memory.read64_write64_same]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- A generated move preserves a word disjoint from its destination and the two
scratch registers. The statement covers the overflow pointer itself. -/
theorem move_ops_preserves (regs : mach.MoveRegs) (base : MoveBases) (m : MState)
    (bases : MoveBaseAgreement regs base m) (scratch : MoveScratchSeparate regs)
    (src dst : mach.MLoc) (cell : MoveCell)
    (apart : CellsDisjoint cell (cellOf base dst))
    (rs0 : CellsDisjoint cell (.reg regs.s0.val))
    (rs1 : IsExtra dst → CellsDisjoint cell (.reg regs.s1.val)) :
    readCell (applyMoveOps m (moveOps regs src dst)) cell = readCell m cell := by
  obtain ⟨stack, context, extra⟩ := bases
  have spareStack := scratch.scratchStack.symm
  have spareContext := scratch.scratchContext.symm
  have tempStack := scratch.extraStack.symm
  have tempContext := scratch.extraContext.symm
  cases src <;> cases dst <;> cases cell <;>
    simp only [moveOps, MachLowerMoves.putMove, MachLowerMoves.loadMove,
      MachLowerMoves.extraAddress, applyMoveOps, readCell, List.foldl_cons, List.foldl_nil]
  all_goals
    simp only [cellOf, CellsDisjoint, IsExtra, true_implies, false_implies] at apart rs0 rs1
  all_goals
    try split
    all_goals
      simp [effOp, MState.load64, MState.addr, MState.set, MState.store64, stack, context, extra,
        spareStack, spareContext, tempStack, tempContext, apart, rs0, rs1,
        scratch.scratches, Ne.symm scratch.scratches]
  all_goals exact read64_write64_disjoint _ _ _ _ apart

theorem move_ops_bases (regs : mach.MoveRegs) (base : MoveBases) (m : MState)
    (bases : MoveBaseAgreement regs base m) (scratch : MoveScratchSeparate regs)
    (src dst : mach.MLoc)
    (stack : CellsDisjoint (.reg regs.sp.val) (cellOf base dst))
    (context : CellsDisjoint (.reg regs.ctx.val) (cellOf base dst))
    (extra : CellsDisjoint (.word (base.context + 232#64)) (cellOf base dst)) :
    MoveBaseAgreement regs base (applyMoveOps m (moveOps regs src dst)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (move_ops_preserves regs base m bases scratch src dst _ stack
      scratch.scratchStack.symm (fun _ => scratch.extraStack.symm)).trans bases.stack
  · exact (move_ops_preserves regs base m bases scratch src dst _ context
      scratch.scratchContext.symm (fun _ => scratch.extraContext.symm)).trans bases.context
  · exact (move_ops_preserves regs base m bases scratch src dst _ extra trivial (fun _ => trivial)).trans bases.extra

theorem emit_move_value {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {src dst : mach.MLoc} {ops output : alloc.vec.Vec beamc_core.mach.MachOp}
    (run : mach.emit_move_into ops regs src dst = ok output)
    (bases : MoveBaseAgreement regs base m) (scratch : MoveScratchSeparate regs)
    (safe : XExtraSourceOK regs src dst) :
    ∃ suffix, output.val = ops.val ++ suffix ∧
      readMoveLoc base (applyMoveOps m suffix) dst = readMoveLoc base m src := by
  exact ⟨moveOps regs src dst, emit_move_into_ops run,
    move_ops_value regs base m bases scratch src dst safe⟩

def MoveExecutable : beamc_core.mach.MachOp → Prop
  | .MovRR dst src => (IsGpr dst ∨ IsFpr dst) ∧ (IsGpr src ∨ IsFpr src)
  | .Load dst src _ | .Store dst src _ => (IsGpr dst ∨ IsFpr dst) ∧ IsGpr src
  | _ => False

private theorem move_step {m : MState} {program : List beamc_core.mach.MachOp}
    {op : beamc_core.mach.MachOp} (atPc : program[m.pc]? = some op)
    (valid : MoveExecutable op) : MachStep program m (effOp op m).adv := by
  cases op <;> try contradiction
  case MovRR =>
    rcases valid with ⟨gprDst | fprDst, gprSrc | fprSrc⟩
    · exact .movRR atPc gprDst gprSrc
    · exact .movGF atPc gprDst fprSrc
    · exact .movFG atPc fprDst gprSrc
    · exact .movFF atPc fprDst fprSrc
  case Load =>
    rcases valid with ⟨gpr | fpr, base⟩
    · exact .load atPc gpr base
    · exact .loadF atPc fpr base
  case Store =>
    rcases valid with ⟨gpr | fpr, base⟩
    · exact .store atPc gpr base
    · exact .storeF atPc fpr base

private theorem move_step_goto (op : beamc_core.mach.MachOp) (m : MState) (pc : Nat)
    (valid : MoveExecutable op) : effOp op (m.goto pc) = (effOp op m).goto pc := by
  cases op <;> first | rfl | contradiction

private theorem applyMoveOps_goto (moves : List beamc_core.mach.MachOp) (m : MState) (pc : Nat)
    (valid : ∀ op ∈ moves, MoveExecutable op) :
    applyMoveOps (m.goto pc) moves = (applyMoveOps m moves).goto pc := by
  induction moves generalizing m with
  | nil => rfl
  | cons first more ih =>
    simp only [applyMoveOps, List.foldl_cons]
    rw [move_step_goto first m pc (valid first (by simp))]
    exact ih _ (fun op member => valid op (List.mem_cons_of_mem _ member))

/-- The emitted word copies form a silent trace in the existing Mach LTS.
The program prefix only determines the starting PC. -/
theorem move_trace (prefixOps moves tail : List beamc_core.mach.MachOp) (m : MState)
    (entry : m.pc = prefixOps.length) (valid : ∀ op ∈ moves, MoveExecutable op) :
    Star (machLTS (prefixOps ++ moves ++ tail)) m []
      ((applyMoveOps m moves).goto (prefixOps.length + moves.length)) := by
  induction moves generalizing prefixOps m with
  | nil =>
    have same : m.goto m.pc = m := by cases m; rfl
    simpa only [applyMoveOps, List.foldl_nil, List.length_nil, Nat.add_zero, ← entry, same]
      using (Star.refl (L := machLTS (prefixOps ++ [] ++ tail)) m)
  | cons op moves ih =>
    have executable := valid op (List.mem_cons_self ..)
    have nextValid : ∀ op ∈ moves, MoveExecutable op :=
      fun op member => valid op (List.mem_cons_of_mem _ member)
    have atPc : (prefixOps ++ (op :: moves) ++ tail)[m.pc]? = some op := by
      rw [entry, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have atNext : (effOp op m).adv.pc = (prefixOps ++ [op]).length := by
      simp [MState.adv, entry]
    have rest : Star (machLTS (prefixOps ++ (op :: moves) ++ tail)) (effOp op m).adv []
        ((applyMoveOps (effOp op m).adv moves).goto ((prefixOps ++ [op]).length + moves.length)) := by
      have same : (prefixOps ++ [op]) ++ moves ++ tail = prefixOps ++ (op :: moves) ++ tail := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact same ▸ ih (prefixOps ++ [op]) (effOp op m).adv atNext nextValid
    have forward := Star.step (L := machLTS (prefixOps ++ (op :: moves) ++ tail))
      (e := none) ⟨rfl, move_step atPc executable⟩ rest
    have advanced : (effOp op m).adv = (effOp op m).goto ((effOp op m).pc + 1) := rfl
    rw [advanced, applyMoveOps_goto moves _ _ nextValid] at forward
    simpa [applyMoveOps, MState.goto, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using forward

end BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
