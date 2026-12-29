/-
`SimMachToIsa`: the bridge from the abstract machine code (`mach::MachOp` sequences, the input
of the encoders) to the encoded ISA bytes.

* `MachStep` / `machLTS`: small-step semantics of local `MachOp`s, including
  integer operations and branches, byte swaps and rotates, bit-preserving scalar floating moves and
  spills, portable integer/binary64 conversions, and scalar binary64 arithmetic.
* Flags are the operands of the last compare / subtraction (`cmpCond`), which is how both
  backends' condition codes are read (`Flags.condHolds_sub`).
* `RedsContractCost` / `mach_bounded_preemption_cost`: the reduction contract with the real
  per-check cost (`AluRI Sub reds, c`, `c = min(cost, 4095) ≥ 1`), and bounded preemption under it;
  built on the shared `Spec.Mach.RedsContract`.
-/
import BeamcProofs.Spec.MachSpec
import BeamcProofs.Sim.MachToIsa.Flags
import BeamcProofs.Sim.MachToIsa.Memory
import BeamcProofs.Sim.MachToIsa.FloatArithmetic
import BeamcProofs.Sim.MachToIsa.FloatCompare
import BeamcProofs.Sim.MachToIsa.SignedMultiply

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec.Mach

/-! ## Machine-level semantics -/

/-- Flags left by an operation other than a compare or subtraction (read by later
`MachStep` rules through `FlagSrc.condition`; `none` = no such flags). A logical op on a target
whose `and`/`or`/`xor` set the flags leaves exactly the flags of `cmp r, 0`, so it is recorded in
`MState.flags` as `(r, 0)` instead (`MachConsts.logicFlags`). -/
inductive FlagSrc where
  /-- `a + b`: zero and signed overflow readable (`Eq`/`Ne`/`Ovf`/`NoOvf`). -/
  | add (a b : BitVec 64)
  /-- A shift result `r` by a nonzero count: only zero readable (`Eq`/`Ne`). -/
  | zero (r : BitVec 64)
  /-- A binary64 comparison (`Comparison.condition`: `Unord`/`Ord`/`Ult`/`Uge`). -/
  | fcmp (order : F64.Comparison)
  /-- A checked signed 64-bit multiply (`MulOvf`): only `MulOvf` readable. -/
  | mul (ov : Bool)

/-- The conditions each flag source answers (`none`: the condition reads a flag the source does
not define). -/
def FlagSrc.condition : FlagSrc → mach.Cond → Option Bool
  | .add a b, .Eq => some (decide (a + b = 0))
  | .add a b, .Ne => some (decide (a + b ≠ 0))
  | .add a b, .Ovf => some (decide ((a + b).toInt ≠ a.toInt + b.toInt))
  | .add a b, .NoOvf => some (decide ((a + b).toInt = a.toInt + b.toInt))
  | .zero r, .Eq => some (decide (r = 0))
  | .zero r, .Ne => some (decide (r ≠ 0))
  | .fcmp order, c => order.condition c
  | .mul ov, .MulOvf => some ov
  | _, _ => none

/-- The scratch pair of `DivRem` (`S0 = S0 / S1`) and whether the expansion leaves saved words
below RSP: x86-64 `⟨10, 11, true⟩` (`r10`, `r11`, `push rax; push rdx`), AArch64
`⟨17, 15, false⟩` (`x17`, `x15`, `encode/aarch64.rs` `S0` / `S1`). -/
structure DivConfig where
  s0 : Nat
  s1 : Nat
  /-- x86-64: the expansion pushes RAX and RDX, so the 16 bytes below RSP are overwritten.
  The Mach memory model does not describe the stack limit; this relies on the backend's
  existing assumption that the per-process stack has room below RSP for the expansion (the
  Rust side counts DivRem's 24-byte peak and excludes it from call outlining,
  `encode/x86_64.rs` `classify_call_outline_op`). -/
  save : Bool

/-- How the target expands `FloatNeg`: x86-64 builds the sign mask in its FP scratch `fs1`
(`⟨some 47⟩`, `pcmpeqd`/`psllq`, so `fs1` holds the mask afterwards); AArch64 uses `fneg` and
clobbers nothing (`⟨none⟩`). -/
structure FnegConfig where
  scratch : Option Nat

/-- Constants of the current function's machine code: global primitive-descriptor ids, symbol
addresses, the `DivRem` and `FloatNeg` target configurations, and which ALU/shift ops set the
flags on the target. -/
structure MachConsts where
  /-- Global primitive-descriptor id of each of the current function's local descriptors
  (`PrimTable` patches it into `emit_primitive_id`'s immediate). -/
  prims : Std.U32 → BitVec 64 := fun _ => 0
  syms : mach.SymRef → BitVec 64 := fun _ => 0
  /-- The target's `DivRem` configuration. There is no default: a state whose function has no
  configured target takes no `DivRem` step. -/
  div : Option DivConfig := none
  /-- The target's `FloatNeg` expansion; no default, as for `div`. -/
  fneg : Option FnegConfig := none
  /-- `and`/`or`/`xor` set the flags `cmp r, 0` would (x86-64: `true`, `peephole.rs`
  `CmpZeroFlags::All`; AArch64 `and`/`orr`/`eor`: `false`). `false` is the conservative
  default: the flags are then unknown. -/
  logicFlags : Bool := false
  /-- A shift by a nonzero count sets ZF from the result (x86-64: `true`, `CmpZeroFlags::ZeroOnly`;
  AArch64 `ubfm`/`sbfm`: `false`). -/
  shiftFlags : Bool := false

instance : Inhabited MachConsts := ⟨{}⟩

/-- Machine state: op index, physical registers (by encoder register number), and the operands
of the last flag-setting compare/subtraction (`none`: flags unknown). -/
structure MState where
  pc : Nat
  regs : Nat → BitVec 64
  flags : Option (BitVec 64 × BitVec 64)
  mem : Memory := fun _ => 0
  mulOverflow : Option Bool := none
  xflags : Option FlagSrc := none
  env : MachConsts := {}

def MState.set (m : MState) (r : Nat) (v : BitVec 64) : MState :=
  { m with regs := Function.update m.regs r v }

/-- Advance to the next op. -/
def MState.adv (m : MState) : MState := { m with pc := m.pc + 1 }

def MState.setFlags (m : MState) (f : Option (BitVec 64 × BitVec 64)) : MState :=
  { m with flags := f, mulOverflow := none, xflags := none }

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

def MState.addr (m : MState) (base : Nat) (off : Std.I32) : BitVec 64 :=
  m.regs base + off.bv.signExtend 64

def MState.load64 (m : MState) (d base : Nat) (off : Std.I32) : MState :=
  m.set d (m.mem.read64 (m.addr base off))

def MState.store64 (m : MState) (src base : Nat) (off : Std.I32) : MState :=
  { m with mem := m.mem.write64 (m.addr base off) (m.regs src) }

/-- Both encoders mask the shift count to six bits for 64-bit operands. -/
def shiftVal : mach.ShiftOp → BitVec 64 → Nat → BitVec 64
  | .Shl, a, n => a <<< n
  | .Shr, a, n => a >>> n
  | .Sar, a, n => a.sshiftRight n

/-- The four bytes of a 32-bit word in reverse order. -/
def bswap32 (a : BitVec 32) : BitVec 32 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8

/-- The eight bytes of a 64-bit word in reverse order. -/
def bswap64 (a : BitVec 64) : BitVec 64 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8 ++
    a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.extractLsb' 56 8

/-- `MachOp::Bswap`: all eight bytes, or the low four with the upper half cleared. -/
def bswapVal (wide : Bool) (a : BitVec 64) : BitVec 64 :=
  if wide then bswap64 a else (bswap32 (a.setWidth 32)).setWidth 64

/-- `MachOp::RorRI`: both encoders mask the rotate count to six bits. -/
def rorVal (a : BitVec 64) (amt : Std.U8) : BitVec 64 := a.rotateRight (amt.val % 64)

/-- `MachOp::DivRem`: signed division truncated toward zero (`rem = false`) or its remainder,
which has the dividend's sign (`rem = true`). -/
def divRemVal (rem : Bool) (a b : BitVec 64) : BitVec 64 := if rem then a.srem b else a.sdiv b

/-- The selector's guarantees for `DivRem` on the target's scratch pair (`env.div`, which
must be configured): a non-zero divisor and no `MIN / -1`. -/
def MState.divCfg (m : MState) : DivConfig := m.env.div.getD ⟨0, 0, false⟩

def MState.divDefined (m : MState) : Prop :=
  m.env.div.isSome ∧ m.regs m.divCfg.s1 ≠ 0 ∧
    (m.regs m.divCfg.s0 ≠ BitVec.intMin 64 ∨ m.regs m.divCfg.s1 ≠ -1)

/-- `DivRem`: `S0 := S0 / S1` (or `%`), flags forgotten. On x86-64 (`save`) the
expansion's `push rax; push rdx` leave the old RAX and RDX at `RSP-8` / `RSP-16`. -/
def MState.divRem (m : MState) (rem : Bool) : MState :=
  { (m.set m.divCfg.s0 (divRemVal rem (m.regs m.divCfg.s0) (m.regs m.divCfg.s1))).setFlags none with
    mem := if m.divCfg.save then
        (m.mem.write64 (m.regs 4 - 8) (m.regs 0)).write64 (m.regs 4 - 8 - 8) (m.regs 2)
      else m.mem }

/-- The binary64 sign bit. -/
def signMask : BitVec 64 := 0x8000000000000000#64

/-- The scratch register `FloatNeg` leaves the sign mask in (`none` on AArch64). -/
def MState.fnegScratch (m : MState) : Option Nat := m.env.fneg.bind (·.scratch)

/-- `FloatNeg` needs a configured target and operands other than the scratch register
(`mach.rs`: "neither operand is `fs1`"). -/
def MState.fnegDefined (m : MState) (d s : Nat) : Prop :=
  m.env.fneg.isSome ∧ ∀ f, m.fnegScratch = some f → d ≠ f ∧ s ≠ f

/-- `FloatNeg`: `d := s` with the sign bit flipped (also for NaNs: both `xorpd` and AArch64
`FNEG` flip the bit), and the sign mask left in the target's scratch register. -/
def MState.floatNeg (m : MState) (d s : Nat) : MState :=
  let r := m.set d (m.regs s ^^^ signMask)
  match m.fnegScratch with
  | some f => r.set f signMask
  | none => r

theorem MState.floatNeg_with_pc (m : MState) (k d s : Nat) :
    ({ m with pc := k } : MState).floatNeg d s = { m.floatNeg d s with pc := k } := by
  unfold MState.floatNeg MState.fnegScratch
  cases m.env.fneg.bind (·.scratch) <;> rfl

theorem MState.floatNeg_env (m : MState) (d s : Nat) : (m.floatNeg d s).env = m.env := by
  unfold MState.floatNeg; split <;> rfl

/-- The sizes `MachOp::LoadIdx` is defined for (both encoders' `ldr`/`movzx` forms). -/
def LoadIdxSize (size : Std.U8) : Prop := size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8

def MState.shift (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) : MState :=
  let r := shiftVal op (m.regs n) (amt.val % 64)
  let base := (m.set d r).setFlags none
  if m.env.shiftFlags ∧ amt.val % 64 ≠ 0 then { base with xflags := some (.zero r) } else base

/-- `AluRR`/`AluRI` `d := a op b`: `Sub` leaves the flags of `cmp a, b`; `Add` the flags of
`a + b` (both targets: x86-64 `add`, AArch64 `adds`/`subs` of the negated immediate); a logical
op the flags of `cmp r, 0` where the target sets them (`env.logicFlags`); `Mul` none. -/
def MState.alu (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) : MState :=
  let r := aluVal op a b
  let base := (m.set d r).setFlags (aluFlags op a b)
  match op with
  | .Add => { base with xflags := some (.add a b) }
  | .And | .Or | .Xor => if m.env.logicFlags then base.setFlags (some (r, 0)) else base
  | _ => base

@[simp] theorem MState.alu_pc (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).pc = m.pc := by
  cases op <;> simp only [MState.alu] <;> (try split) <;> rfl

theorem MState.alu_env (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).env = m.env := by
  cases op <;> simp only [MState.alu] <;> (try split) <;> rfl

/-- `alu` overwrites `d`: an earlier write of `d` is forgotten. -/
theorem MState.alu_set_same (m : MState) (op : mach.AluOp) (d : Nat) (v a b : BitVec 64) :
    (m.set d v).alu op d a b = m.alu op d a b := by
  cases op <;> simp only [MState.alu, MState.set, MState.setFlags, Function.update_idem]

/-- `shift` overwrites `d`. -/
theorem MState.shift_set_same (m : MState) (op : mach.ShiftOp) (d n : Nat) (v : BitVec 64)
    (amt : Std.U8) (hn : (m.set d v).regs n = m.regs n) :
    (m.set d v).shift op d n amt = m.shift op d n amt := by
  simp only [MState.shift, hn]
  simp only [MState.set, MState.setFlags, Function.update_idem]

theorem MState.alu_adv (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    m.adv.alu op d a b = (m.alu op d a b).adv := by
  by_cases h : m.env.logicFlags <;>
    cases op <;> simp [MState.alu, MState.adv, MState.set, MState.setFlags, h]

@[simp] theorem MState.alu_regs (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).regs = Function.update m.regs d (aluVal op a b) := by
  cases op <;> simp only [MState.alu, MState.set, MState.setFlags] <;> (try split) <;> rfl

@[simp] theorem MState.alu_mem (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).mem = m.mem := by
  cases op <;> simp only [MState.alu, MState.set, MState.setFlags] <;> (try split) <;> rfl

@[simp] theorem MState.shift_regs (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).regs = Function.update m.regs d (shiftVal op (m.regs n) (amt.val % 64)) := by
  simp only [MState.shift, MState.set, MState.setFlags]; split <;> rfl

@[simp] theorem MState.shift_mem (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).mem = m.mem := by
  simp only [MState.shift, MState.set, MState.setFlags]; split <;> rfl

@[simp] theorem MState.shift_flags (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).flags = none := by
  simp only [MState.shift, MState.set, MState.setFlags]; split <;> rfl

@[simp] theorem MState.shift_mulOverflow (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).mulOverflow = none := by
  simp only [MState.shift, MState.set, MState.setFlags]; split <;> rfl

/-- The ALU, shift and `FloatNeg` effects do not read the op index. -/
theorem MState.alu_with_pc (m : MState) (k : Nat) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    ({ m with pc := k } : MState).alu op d a b = { m.alu op d a b with pc := k } := by
  by_cases h : m.env.logicFlags <;>
    cases op <;> simp [MState.alu, MState.set, MState.setFlags, h]

theorem MState.shift_with_pc (m : MState) (k : Nat) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    ({ m with pc := k } : MState).shift op d n amt = { m.shift op d n amt with pc := k } := by
  by_cases h1 : m.env.shiftFlags <;> by_cases h2 : amt.val % 64 = 0 <;>
    simp [MState.shift, MState.set, MState.setFlags, h1, h2]

@[simp] theorem MState.shift_pc (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).pc = m.pc := by
  simp only [MState.shift]; split <;> rfl

@[simp] theorem MState.shift_env (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).env = m.env := by
  simp only [MState.shift]; split <;> rfl

/-- `FloatCmp a b`: the comparison order of the two binary64 words. -/
def MState.fcmp (m : MState) (a b : Nat) : MState :=
  { m.setFlags none with xflags := some (.fcmp (F64.compareWords (m.regs a) (m.regs b))) }

def MState.mulOvf (m : MState) (d src : Nat) : MState :=
  let result := m.set d (m.regs d * m.regs src)
  { result with
    flags := none
    mulOverflow := some (mulOverflow64 (m.regs d) (m.regs src))
    xflags := none }

def MState.condition (m : MState) : mach.Cond → Option Bool
  | .MulOvf =>
    match m.flags, m.xflags with
    | none, none => m.mulOverflow
    | none, some x => x.condition .MulOvf
    | some _, _ => none
  | c =>
    match m.flags with
    | some (a, b) => cmpCond c a b
    | none => m.xflags.bind (·.condition c)

/-- **Unchanged without a flag source**: with `xflags = none` the condition is the one before
`FlagSrc` existed (compare operands, or the multiply overflow). -/
theorem MState.condition_cmp (m : MState) (c : mach.Cond) (h : c ≠ .MulOvf)
    (hx : m.xflags = none) :
    m.condition c = m.flags.bind (fun (a, b) => cmpCond c a b) := by
  cases c <;> first | contradiction |
    (simp only [MState.condition]; split <;> simp_all)

/-- A compare's operands take precedence: `setFlags` clears the flag source. -/
theorem MState.condition_of_flags (m : MState) (c : mach.Cond) (h : c ≠ .MulOvf) {a b}
    (hf : m.flags = some (a, b)) : m.condition c = cmpCond c a b := by
  cases c <;> first | contradiction | (simp only [MState.condition, hf])

theorem MState.condition_of_xflags (m : MState) (c : mach.Cond) (h : c ≠ .MulOvf) {src}
    (hf : m.flags = none) (hx : m.xflags = some src) : m.condition c = src.condition c := by
  cases c <;> first | contradiction | (simp only [MState.condition, hf, hx, Option.bind_some])

def MachIntCond (c : mach.Cond) : Prop :=
  c = .MulOvf ∨ ∀ a b, (cmpCond c a b).isSome

def boolWord (r : Bool) : BitVec 64 := if r then 1 else 0

/-- `ops[k]` is `Label l`. -/
def LabelAt (ops : List mach.MachOp) (l : Std.U32) (k : Nat) : Prop :=
  ops[k]? = some (.Label l)

/-- The first op at or after `pc` that is not a `Label` (`ops.length` past the end). A block of
the first hop is `Label* op`: its non-label op is `nextNonLabel ops pc`. -/
def nextNonLabel (ops : List mach.MachOp) (pc : Nat) : Nat :=
  if h : pc < ops.length then
    match ops[pc] with
    | .Label _ => nextNonLabel ops (pc + 1)
    | _ => pc
  else pc
termination_by ops.length - pc

/-- A `Label` step keeps `nextNonLabel`. -/
theorem nextNonLabel_label {ops : List mach.MachOp} {pc : Nat} {l : Std.U32}
    (h : ops[pc]? = some (.Label l)) : nextNonLabel ops (pc + 1) = nextNonLabel ops pc := by
  have lt : pc < ops.length := (List.getElem?_eq_some_iff.mp h).1
  have get : ops[pc] = .Label l := (List.getElem?_eq_some_iff.mp h).2
  conv => rhs; rw [nextNonLabel]
  simp only [lt, ↓reduceDIte, get]

/-- At an op that is not a `Label`, `nextNonLabel` is the op itself. -/
theorem nextNonLabel_of_not_label {ops : List mach.MachOp} {pc : Nat} {op : mach.MachOp}
    (h : ops[pc]? = some op) (nl : ∀ l, op ≠ .Label l) : nextNonLabel ops pc = pc := by
  have lt : pc < ops.length := (List.getElem?_eq_some_iff.mp h).1
  have get : ops[pc] = op := (List.getElem?_eq_some_iff.mp h).2
  rw [nextNonLabel]
  simp only [lt, ↓reduceDIte, get]
  try (cases op <;> first | rfl | exact absurd rfl (nl _))

/-- General-purpose registers (`< FPR_BASE = 32`). -/
def IsGpr (r : Std.U8) : Prop := r.val < 32

/-- Mach register numbers encode scalar floating lanes above the GPR file. -/
def IsFpr (r : Std.U8) : Prop := 32 ≤ r.val ∧ r.val < 64

/-- One step of a local machine program. -/
inductive MachStep (ops : List mach.MachOp) : MState → MState → Prop where
  | label {m l} : ops[m.pc]? = some (.Label l) → MachStep ops m m.adv
  | movRR {m d s} : ops[m.pc]? = some (.MovRR d s) → IsGpr d → IsGpr s →
      MachStep ops m (m.set d.val (m.regs s.val)).adv
  | movFF {m d s} : ops[m.pc]? = some (.MovRR d s) → IsFpr d → IsFpr s →
      MachStep ops m (m.set d.val (m.regs s.val)).adv
  | movFG {m d s} : ops[m.pc]? = some (.MovRR d s) → IsFpr d → IsGpr s →
      MachStep ops m (m.set d.val (m.regs s.val)).adv
  | movGF {m d s} : ops[m.pc]? = some (.MovRR d s) → IsGpr d → IsFpr s →
      MachStep ops m (m.set d.val (m.regs s.val)).adv
  | movRI {m d imm} : ops[m.pc]? = some (.MovRI d imm) → IsGpr d →
      MachStep ops m (m.set d.val imm.bv).adv
  | load {m d b off} : ops[m.pc]? = some (.Load d b off) → IsGpr d → IsGpr b →
      MachStep ops m (m.load64 d.val b.val off).adv
  | store {m r b off} : ops[m.pc]? = some (.Store r b off) → IsGpr r → IsGpr b →
      MachStep ops m (m.store64 r.val b.val off).adv
  | loadF {m d b off} : ops[m.pc]? = some (.Load d b off) → IsFpr d → IsGpr b →
      MachStep ops m (m.load64 d.val b.val off).adv
  | storeF {m r b off} : ops[m.pc]? = some (.Store r b off) → IsFpr r → IsGpr b →
      MachStep ops m (m.store64 r.val b.val off).adv
  | lea {m d b off} : ops[m.pc]? = some (.Lea d b off) → IsGpr d → IsGpr b →
      MachStep ops m (m.set d.val (m.addr b.val off)).adv
  | aluRR {m op d s} : ops[m.pc]? = some (.AluRR op d s) → IsGpr d → IsGpr s →
      MachStep ops m (m.alu op d.val (m.regs d.val) (m.regs s.val)).adv
  | aluRI {m op d imm} : ops[m.pc]? = some (.AluRI op d imm) → IsGpr d →
      MachStep ops m (m.alu op d.val (m.regs d.val) (imm.bv.signExtend 64)).adv
  | mulOvf {m d r} : ops[m.pc]? = some (.MulOvf d r) → IsGpr d → IsGpr r →
      MachStep ops m (m.mulOvf d.val r.val).adv
  | shift {m op d amt} : ops[m.pc]? = some (.Shift op d amt) → IsGpr d →
      MachStep ops m (m.shift op d.val d.val amt).adv
  | bswap {m d wide} : ops[m.pc]? = some (.Bswap d wide) → IsGpr d →
      MachStep ops m (m.set d.val (bswapVal wide (m.regs d.val))).adv
  /-- The rotate forgets the flags: x86-64 `ror` rewrites CF (and OF for a count of one). -/
  | rorRI {m d amt} : ops[m.pc]? = some (.RorRI d amt) → IsGpr d →
      MachStep ops m ((m.set d.val (rorVal (m.regs d.val) amt)).setFlags none).adv
  | loadIdx {m d b i size} : ops[m.pc]? = some (.LoadIdx d b i size) → IsGpr d → IsGpr b →
      IsGpr i → LoadIdxSize size →
      MachStep ops m (m.set d.val (m.mem.readSized (m.regs b.val + m.regs i.val) size.val)).adv
  | floatNeg {m d s} : ops[m.pc]? = some (.FloatNeg d s) → IsFpr d → IsFpr s →
      m.fnegDefined d.val s.val → MachStep ops m (m.floatNeg d.val s.val).adv
  | divRem {m rem} : ops[m.pc]? = some (.DivRem rem) → m.divDefined →
      MachStep ops m (m.divRem rem).adv
  /-- The symbol's address is a constant of the function (`env.syms`). -/
  | leaSym {m d sym} : ops[m.pc]? = some (.LeaSym d sym) → IsGpr d →
      MachStep ops m (m.set d.val (m.env.syms sym)).adv
  /-- The descriptor's global id is a constant of the function (`env.prims`). -/
  | primDesc {m d l} : ops[m.pc]? = some (.PrimDesc d l) → IsGpr d →
      MachStep ops m (m.set d.val (m.env.prims l)).adv
  | floatCmp {m a b} : ops[m.pc]? = some (.FloatCmp a b) → IsFpr a → IsFpr b →
      MachStep ops m (m.fcmp a.val b.val).adv
  | floatBin {m op d a b} : ops[m.pc]? = some (.FloatBin op d a b) →
      IsFpr d → IsFpr a → IsFpr b → F64.binEnabled op (m.regs a.val) (m.regs b.val) →
      MachStep ops m (m.set d.val (F64.binWord op (m.regs a.val) (m.regs b.val))).adv
  | floatSqrt {m d a} : ops[m.pc]? = some (.FloatSqrt d a) →
      IsFpr d → IsFpr a → F64.sqrtEnabled (m.regs a.val) →
      MachStep ops m (m.set d.val (F64.sqrtWord (m.regs a.val))).adv
  | intToFloat {m d s} : ops[m.pc]? = some (.IntToFloat d s) → IsFpr d → IsGpr s →
      MachStep ops m (m.set d.val (F64.ofSigned (m.regs s.val))).adv
  | floatToInt {m d s} : ops[m.pc]? = some (.FloatToInt d s) → IsGpr d → IsFpr s →
      F64.truncInRange (m.regs s.val) →
      MachStep ops m (m.set d.val (F64.truncWord (m.regs s.val))).adv
  | cmpRR {m a b} : ops[m.pc]? = some (.CmpRR a b) → IsGpr a → IsGpr b →
      MachStep ops m (m.setFlags (some (m.regs a.val, m.regs b.val))).adv
  | cmpRI {m a imm} : ops[m.pc]? = some (.CmpRI a imm) → IsGpr a →
      MachStep ops m (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv
  | setCC {m c d r} : ops[m.pc]? = some (.SetCC c d) → IsGpr d → m.condition c = some r →
      MachStep ops m (m.set d.val (boolWord r)).adv
  | jmp {m l k} : ops[m.pc]? = some (.Jmp l) → LabelAt ops l k → MachStep ops m (m.goto k)
  | jccTaken {m c l k} : ops[m.pc]? = some (.Jcc c l) → m.condition c = some true →
      LabelAt ops l k → MachStep ops m (m.goto k)
  | jccNot {m c l} : ops[m.pc]? = some (.Jcc c l) → m.condition c = some false →
      MachStep ops m m.adv

/-- Every local step other than `Store` and `DivRem` keeps the memory. -/
theorem MachStep.mem_eq_of_not_write {ops : List mach.MachOp} {m m' : MState}
    (h : MachStep ops m m') (ns : ∀ r b off, ops[m.pc]? ≠ some (.Store r b off))
    (nd : ∀ rem, ops[m.pc]? ≠ some (.DivRem rem)) : m'.mem = m.mem := by
  cases h with
  | store hop _ _ => exact absurd hop (ns _ _ _)
  | storeF hop _ _ => exact absurd hop (ns _ _ _)
  | divRem hop _ => exact absurd hop (nd _)
  | floatNeg =>
    simp only [MState.adv, MState.floatNeg]
    split <;> rfl
  | _ => first
    | rfl
    | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto, MState.alu_mem]

/-- No step changes the function's constants (`env`): they are fixed when the function is
entered (`MachEv` switches them on call / return / tail edges). -/
theorem MachStep.env_eq {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    m'.env = m.env := by
  cases h <;> first | rfl | exact MState.floatNeg_env _ _ _ | exact MState.alu_env _ _ _ _ _ |
    exact MState.shift_env _ _ _ _ _

/-- The local machine program as an LTS. Return and scheduler observations enter at its boundary. -/
def machLTS (ops : List mach.MachOp) : LTS where
  St := MState
  step m e m' := e = none ∧ MachStep ops m m'
  final _ _ := False

/-- The constants are the same at both ends of every local run. -/
theorem machLTS_env_eq {ops : List mach.MachOp} {m m' : MState} {tr : List Obs}
    (h : Spec.Mach.Star (machLTS ops) m tr m') : m'.env = m.env := by
  refine Spec.Mach.Star.rec (L := machLTS ops)
    (motive := fun a _ b _ => (b : MState).env = (a : MState).env) (fun _ => rfl) ?_ h
  intro _ _ _ _ _ hs _ ih
  exact ih.trans hs.2.env_eq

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
