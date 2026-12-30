/- Shared Mach effects and extracted slice access for both code generators. -/
import BeamcProofs.Sim.MachToIsa

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core

theorem update_update (f : Nat → BitVec 64) (d : Nat) (a b : BitVec 64) :
    Function.update (Function.update f d a) d b = Function.update f d b := by
  funext k; by_cases h : k = d <;> simp [Function.update, h]

def effAluRR3 (op : mach.AluOp) (d n sr : Nat) (m : MState) : MState :=
  m.alu op d (m.regs n) (m.regs sr)

def effAluRI3 (op : mach.AluOp) (d n : Nat) (imm : Std.I32) (m : MState) : MState :=
  m.alu op d (m.regs n) (imm.bv.signExtend 64)

def effAluRR (op : mach.AluOp) (d sr : Nat) := effAluRR3 op d d sr

def effAluRI (op : mach.AluOp) (d : Nat) := effAluRI3 op d d

def effCmp (a : Nat) (v : BitVec 64) (m : MState) : MState := m.setFlags (some (m.regs a, v))

/-- Effect of a straight-line fragment op on registers and flags. -/
def effOp : mach.MachOp → MState → MState
  | .MovRR d s, m => m.set d.val (m.regs s.val)
  | .MovRI d imm, m => m.set d.val imm.bv
  | .Load d b off, m => m.load64 d.val b.val off
  | .Store r b off, m => m.store64 r.val b.val off
  | .Lea d b off, m => m.set d.val (m.addr b.val off)
  | .AluRR op d s, m => effAluRR op d.val s.val m
  | .AluRI op d imm, m => effAluRI op d.val imm m
  | .MulOvf d s, m => m.mulOvf d.val s.val
  | .Shift op d amt, m => m.shift op d.val d.val amt
  | .Bswap d wide, m => m.set d.val (bswapVal wide (m.regs d.val))
  | .RorRI d amt, m => (m.set d.val (rorVal (m.regs d.val) amt)).setFlags none
  | .DivRem rem, m => m.divRem rem
  | .LeaSym d sym, m => m.set d.val (m.env.syms sym)
  | .PrimDesc d l, m => m.set d.val (m.env.prims l)
  | .LoadIdx d b i size, m => m.set d.val (m.mem.readSized (m.regs b.val + m.regs i.val) size.val)
  | .FloatNeg d s, m => m.floatNeg d.val s.val
  | .FloatCmp a b, m => m.fcmp a.val b.val
  | .FloatBin op d a b, m => m.set d.val (F64.binWord op (m.regs a.val) (m.regs b.val))
  | .FloatSqrt d a, m => m.set d.val (F64.sqrtWord (m.regs a.val))
  | .IntToFloat d s, m => m.set d.val (F64.ofSigned (m.regs s.val))
  | .FloatToInt d s, m => m.set d.val (F64.truncWord (m.regs s.val))
  | .CmpRR a b, m => effCmp a.val (m.regs b.val) m
  | .CmpRI a imm, m => effCmp a.val (imm.bv.signExtend 64) m
  | .SetCC c d, m =>
    match m.condition c with
    | none => m
    | some r => m.set d.val (boolWord r)
  | _, m => m

theorem MState.divRem_pc (m : MState) (rem : Bool) : (m.divRem rem).pc = m.pc := rfl

theorem MState.floatNeg_pc (m : MState) (d s : Nat) : (m.floatNeg d s).pc = m.pc := by
  unfold MState.floatNeg; split <;> rfl

@[simp] theorem effOp_pc (op : mach.MachOp) (m : MState) : (effOp op m).pc = m.pc := by
  cases op
  case AluRR => exact MState.alu_pc _ _ _ _ _
  case AluRI => exact MState.alu_pc _ _ _ _ _
  case Shift => exact MState.shift_pc _ _ _ _ _
  case FloatNeg => exact MState.floatNeg_pc _ _ _
  case DivRem => exact MState.divRem_pc _ _
  all_goals first | rfl | (simp only [effOp]; split <;> rfl)

/-- A SetCC source step requires a condition whose truth value is defined. -/
def EffPre (op : mach.MachOp) (m : MState) : Prop :=
  match op with
  | .SetCC c _ => (m.condition c).isSome
  | .FloatBin op _ a b => F64.binEnabled op (m.regs a.val) (m.regs b.val)
  | .FloatSqrt _ a => F64.sqrtEnabled (m.regs a.val)
  | .FloatToInt _ s => F64.truncInRange (m.regs s.val)
  | .DivRem _ => m.divDefined
  | .LoadIdx _ _ _ size => LoadIdxSize size
  | .FloatNeg d s => m.fnegDefined d.val s.val
  | _ => True

/-- Straight-line ops (no label, no branch). -/
def Straight : mach.MachOp → Prop
  | .Label _ | .Jmp _ | .Jcc _ _ => False
  | _ => True

theorem slice_index_ok' {α} (s : Slice α) (i : Std.Usize) (x : α) (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  rw [show s[i]? = s.val[i.val]? from rfl, h]

theorem result_spec_ok {α : Type} {r : Result α} {P : α → Prop} (h : WP.spec r P) :
    ∃ x, r = ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok _).mp h⟩
  | vis e k => simp at h
  | div => simp at h

def localBranchOp (c : Option mach.Cond) (l : Std.U32) : mach.MachOp :=
  match c with
  | none => .Jmp l
  | some cc => .Jcc cc l

theorem branch_op_inj {cc cc' l l'} (h : localBranchOp cc l = localBranchOp cc' l') :
    cc = cc' ∧ l = l' := by
  cases cc <;> cases cc' <;> simp [localBranchOp] at h ⊢ <;> exact h

/-- Every local branch refers to one source label of a valid table index. -/
structure LocalLabels (ops : List mach.MachOp) (numLabels : Nat) : Prop where
  inRange : ∀ i l, LabelAt ops l i → l.val < numLabels
  unique : ∀ i j l, LabelAt ops l i → LabelAt ops l j → i = j
  target : ∀ (i : Nat) cc l, ops[i]? = some (localBranchOp cc l) → ∃ j, LabelAt ops l j

theorem getSome_lt {α} {values : List α} {i : Nat} {x : α} (h : values[i]? = some x) :
    i < values.length := by
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem vec_index_at {α} (v : alloc.vec.Vec α) (i : Std.Usize) (x : α)
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  exact slice_index_ok' v.slice i x h

end BeamcProofs.Sim
