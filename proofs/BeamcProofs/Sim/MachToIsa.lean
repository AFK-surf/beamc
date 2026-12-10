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
`MachStep` rules; `none` = no such flags). -/
inductive FlagSrc where
  /-- `a + b` (signed overflow and carry readable). -/
  | add (a b : BitVec 64)
  /-- A logical or shift result `r` (zero and sign readable). -/
  | logic (r : BitVec 64)
  /-- A binary64 comparison. -/
  | fcmp (order : F64.Comparison)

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

/-- Constants of the current function's machine code: global primitive-descriptor ids, symbol
addresses, and the scratch registers of `DivRem`. -/
structure MachConsts where
  /-- Global primitive-descriptor id of each of the current function's local descriptors
  (`PrimTable` patches it into `emit_primitive_id`'s immediate). -/
  prims : Std.U32 → BitVec 64 := fun _ => 0
  syms : mach.SymRef → BitVec 64 := fun _ => 0
  /-- The target's `DivRem` configuration. There is no default: a state whose function has no
  configured target takes no `DivRem` step. -/
  div : Option DivConfig := none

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

def MState.shift (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) : MState :=
  (m.set d (shiftVal op (m.regs n) (amt.val % 64))).setFlags none

def MState.mulOvf (m : MState) (d src : Nat) : MState :=
  let result := m.set d (m.regs d * m.regs src)
  { result with
    flags := none
    mulOverflow := some (mulOverflow64 (m.regs d) (m.regs src))
    xflags := none }

def MState.condition (m : MState) : mach.Cond → Option Bool
  | .MulOvf => m.mulOverflow
  | c => m.flags.bind (fun (a, b) => cmpCond c a b)

theorem MState.condition_cmp (m : MState) (c : mach.Cond) (h : c ≠ .MulOvf) :
    m.condition c = m.flags.bind (fun (a, b) => cmpCond c a b) := by
  cases c <;> first | rfl | contradiction

def MachIntCond (c : mach.Cond) : Prop :=
  c = .MulOvf ∨ ∀ a b, (cmpCond c a b).isSome

def boolWord (r : Bool) : BitVec 64 := if r then 1 else 0

/-- `ops[k]` is `Label l`. -/
def LabelAt (ops : List mach.MachOp) (l : Std.U32) (k : Nat) : Prop :=
  ops[k]? = some (.Label l)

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
      MachStep ops m ((m.set d.val (aluVal op (m.regs d.val) (m.regs s.val))).setFlags
        (aluFlags op (m.regs d.val) (m.regs s.val))).adv
  | aluRI {m op d imm} : ops[m.pc]? = some (.AluRI op d imm) → IsGpr d →
      MachStep ops m ((m.set d.val (aluVal op (m.regs d.val) (imm.bv.signExtend 64))).setFlags
        (aluFlags op (m.regs d.val) (imm.bv.signExtend 64))).adv
  | mulOvf {m d r} : ops[m.pc]? = some (.MulOvf d r) → IsGpr d → IsGpr r →
      MachStep ops m (m.mulOvf d.val r.val).adv
  | shift {m op d amt} : ops[m.pc]? = some (.Shift op d amt) → IsGpr d →
      MachStep ops m (m.shift op d.val d.val amt).adv
  | bswap {m d wide} : ops[m.pc]? = some (.Bswap d wide) → IsGpr d →
      MachStep ops m (m.set d.val (bswapVal wide (m.regs d.val))).adv
  /-- The rotate forgets the flags: x86-64 `ror` rewrites CF (and OF for a count of one). -/
  | rorRI {m d amt} : ops[m.pc]? = some (.RorRI d amt) → IsGpr d →
      MachStep ops m ((m.set d.val (rorVal (m.regs d.val) amt)).setFlags none).adv
  | divRem {m rem} : ops[m.pc]? = some (.DivRem rem) → m.divDefined →
      MachStep ops m (m.divRem rem).adv
  /-- The symbol's address is a constant of the function (`env.syms`). -/
  | leaSym {m d sym} : ops[m.pc]? = some (.LeaSym d sym) → IsGpr d →
      MachStep ops m (m.set d.val (m.env.syms sym)).adv
  /-- The descriptor's global id is a constant of the function (`env.prims`). -/
  | primDesc {m d l} : ops[m.pc]? = some (.PrimDesc d l) → IsGpr d →
      MachStep ops m (m.set d.val (m.env.prims l)).adv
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

/-- No step changes the function's constants (`env`): they are fixed when the function is
entered (`MachEv` switches them on call / return / tail edges). -/
theorem MachStep.env_eq {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    m'.env = m.env := by
  cases h <;> rfl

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
