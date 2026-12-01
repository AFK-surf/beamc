/-
`SimMachToIsa`: the bridge from the abstract machine code (`mach::MachOp` sequences, the input
of the encoders) to the encoded ISA bytes.

* `MachStep` / `machLTS`: small-step semantics of a function's `MachOp`s (the **integer
  fragment**: `Label`, GPR `MovRR`, `MovRI`, `AluRR`, `AluRI`, `CmpRR`, `CmpRI`, `Jmp`, `Jcc`
  with the integer conditions). Every other op (memory, calls, runtime calls, floats, shifts,
  ...) has no step in this model yet, so the simulation obligation for it is vacuous: the
  theorems built on this file cover exactly the fragment above.
* Flags are the operands of the last compare / subtraction (`cmpCond`), which is how both
  backends' condition codes are read (`Flags.condHolds_sub`).
* `RedsContractCost` / `mach_bounded_preemption_cost`: the reduction contract with the real
  per-check cost (`AluRI Sub reds, c`, `c = min(cost, 4095) ≥ 1`), and bounded preemption under it;
  built on the shared `Spec.Mach.RedsContract`.
-/
import BeamcProofs.Spec.MachSpec
import BeamcProofs.Sim.MachToIsa.Flags

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec.Mach

/-! ## Machine-level semantics (integer fragment) -/

/-- Machine state: op index, physical registers (by encoder register number), and the operands
of the last flag-setting compare/subtraction (`none`: flags unknown). -/
structure MState where
  pc : Nat
  regs : Nat → BitVec 64
  flags : Option (BitVec 64 × BitVec 64)

def MState.set (m : MState) (r : Nat) (v : BitVec 64) : MState :=
  { m with regs := Function.update m.regs r v }

/-- Advance to the next op. -/
def MState.adv (m : MState) : MState := { m with pc := m.pc + 1 }

def MState.setFlags (m : MState) (f : Option (BitVec 64 × BitVec 64)) : MState :=
  { m with flags := f }

def MState.goto (m : MState) (k : Nat) : MState := { m with pc := k }

/-- `dst = dst op src` (two-address ALU forms of `MachOp`). -/
def aluVal : mach.AluOp → BitVec 64 → BitVec 64 → BitVec 64
  | .Add, a, b => a + b
  | .Sub, a, b => a - b
  | .And, a, b => a &&& b
  | .Or, a, b => a ||| b
  | .Xor, a, b => a ^^^ b
  | .Mul, a, b => a * b

/-- Flags after an ALU op: only `Sub` leaves compare-readable flags (`a` vs `b`). -/
def aluFlags : mach.AluOp → BitVec 64 → BitVec 64 → Option (BitVec 64 × BitVec 64)
  | .Sub, a, b => some (a, b)
  | _, _, _ => none

/-- Both encoders mask the shift count to six bits for 64-bit operands. -/
def shiftVal : mach.ShiftOp → BitVec 64 → Nat → BitVec 64
  | .Shl, a, n => a <<< n
  | .Shr, a, n => a >>> n
  | .Sar, a, n => a.sshiftRight n

def MState.shift (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) : MState :=
  (m.set d (shiftVal op (m.regs n) (amt.val % 64))).setFlags none

/-- `ops[k]` is `Label l`. -/
def LabelAt (ops : List mach.MachOp) (l : Std.U32) (k : Nat) : Prop :=
  ops[k]? = some (.Label l)

/-- General-purpose registers (`< FPR_BASE = 32`). -/
def IsGpr (r : Std.U8) : Prop := r.val < 32

/-- One step of the machine code `ops` (integer fragment). -/
inductive MachStep (ops : List mach.MachOp) : MState → MState → Prop where
  | label {m l} : ops[m.pc]? = some (.Label l) → MachStep ops m m.adv
  | movRR {m d s} : ops[m.pc]? = some (.MovRR d s) → IsGpr d → IsGpr s →
      MachStep ops m (m.set d.val (m.regs s.val)).adv
  | movRI {m d imm} : ops[m.pc]? = some (.MovRI d imm) → IsGpr d →
      MachStep ops m (m.set d.val imm.bv).adv
  | aluRR {m op d s} : ops[m.pc]? = some (.AluRR op d s) → IsGpr d → IsGpr s →
      MachStep ops m ((m.set d.val (aluVal op (m.regs d.val) (m.regs s.val))).setFlags
        (aluFlags op (m.regs d.val) (m.regs s.val))).adv
  | aluRI {m op d imm} : ops[m.pc]? = some (.AluRI op d imm) → IsGpr d →
      MachStep ops m ((m.set d.val (aluVal op (m.regs d.val) (imm.bv.signExtend 64))).setFlags
        (aluFlags op (m.regs d.val) (imm.bv.signExtend 64))).adv
  | shift {m op d amt} : ops[m.pc]? = some (.Shift op d amt) → IsGpr d →
      MachStep ops m (m.shift op d.val d.val amt).adv
  | cmpRR {m a b} : ops[m.pc]? = some (.CmpRR a b) → IsGpr a → IsGpr b →
      MachStep ops m (m.setFlags (some (m.regs a.val, m.regs b.val))).adv
  | cmpRI {m a imm} : ops[m.pc]? = some (.CmpRI a imm) → IsGpr a →
      MachStep ops m (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv
  | jmp {m l k} : ops[m.pc]? = some (.Jmp l) → LabelAt ops l k → MachStep ops m (m.goto k)
  | jccTaken {m c l k a b} : ops[m.pc]? = some (.Jcc c l) → m.flags = some (a, b) →
      cmpCond c a b = some true → LabelAt ops l k → MachStep ops m (m.goto k)
  | jccNot {m c l a b} : ops[m.pc]? = some (.Jcc c l) → m.flags = some (a, b) →
      cmpCond c a b = some false → MachStep ops m m.adv

/-- The machine code of one function as an LTS (no observable events and no final states in
the integer fragment). -/
def machLTS (ops : List mach.MachOp) : LTS where
  St := MState
  step m e m' := e = none ∧ MachStep ops m m'
  final _ _ := False

/-! ## Reductions with the real check cost -/

/-- Reduction accounting at the actual positive cost of each check. -/
structure RedsContractCost (M : RedsMachine) (cost : Nat → Nat) : Prop where
  follows : ∀ s e s', M.step s e s' → M.edge (M.pc s) (M.pc s')
  costPos : ∀ n, M.isRedsNode n → 1 ≤ cost n
  atReds : ∀ s s', M.step s none s' → M.isRedsNode (M.pc s) → M.reds s' + cost (M.pc s) = M.reds s
  notReds : ∀ s s', M.step s none s' → ¬ M.isRedsNode (M.pc s) → M.reds s' = M.reds s

/-- Exact cost accounting implies the shared strict-decrease contract. -/
theorem RedsContractCost.toRedsContract {M : RedsMachine} {cost : Nat → Nat}
    (h : RedsContractCost M cost) : RedsContract M := by
  refine ⟨h.follows, ?_, h.notReds⟩
  intro s s' hstep hnode
  have := h.atReds s s' hstep hnode
  have := h.costPos _ hnode
  omega

theorem mach_bounded_preemption_cost (M : RedsMachine) (R : Nat) (c : ReductionCertificate M R)
    {cost : Nat → Nat} (hm : RedsContractCost M cost) :
    ∀ n s s', QuietRun M n s s' → n ≤ M.reds s * (R + 1) + R :=
  mach_bounded_preemption M R c hm.toRedsContract

end BeamcProofs.Sim
