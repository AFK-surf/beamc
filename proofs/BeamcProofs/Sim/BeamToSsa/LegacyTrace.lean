import BeamcProofs.Spec.BeamSpec
import BeamcProofs.Spec.SsaSpec
import BeamcProofs.Sim.BeamToSsa.FullTrace

namespace BeamcProofs.Sim.BeamToSsa.FullTrace

open BeamcProofs.Spec FullMachine

/-- The arithmetic fragment shared by the original BEAM semantics, its fixnum SSA
fast path, and the extended trace semantics. -/
inductive IntOp where
  | add | sub | mul

def IntOp.eval : IntOp → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def IntOp.prim : IntOp → Prim
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def IntOp.beam : IntOp → Nat → Beam.Src → Beam.Src → Beam.Reg → Beam.Instr
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def IntOp.ssa : IntOp → Nat → Nat → Nat → Option Nat → Ssa.Instr
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- Phase 2 register and value environments embed pointwise. -/
def embedRegs (regs : Nat → Option Val) : RegFile :=
  fun slot => (regs slot).map FullVal.ofVal

@[simp] theorem embedRegs_setX (regs : Nat → Option Val) (dst : Nat) (val : Val) :
    embedRegs (Beam.setX regs dst val) = (embedRegs regs).write dst (FullVal.ofVal val) := by
  funext slot
  by_cases h : dst = slot
  · subst slot
    simp [embedRegs, Beam.setX, RegFile.write]
  · simp [embedRegs, Beam.setX, RegFile.write, h, Ne.symm h]

@[simp] theorem embedRegs_setV (regs : Ssa.Env) (dst : Nat) (val : Val) :
    embedRegs (Ssa.setV regs dst val) = (embedRegs regs).write dst (FullVal.ofVal val) := by
  funext slot
  by_cases h : dst = slot
  · subst slot
    simp [embedRegs, Ssa.setV, RegFile.write]
  · simp [embedRegs, Ssa.setV, RegFile.write, h, Ne.symm h]

/-- On integer operands the original BEAM instruction and the traced primitive
both write the same unbounded result and leave the reduction budget unchanged. -/
theorem legacyBeam_integer_arith (runtime : Runtime World) (p : FullBeam.Program)
    (code : Beam.Code) (old : Beam.State) (state : State World) (op : IntOp)
    (lhs rhs dst fail : Nat) (a b : Int)
    (left : old.xs lhs = some (.int a)) (right : old.xs rhs = some (.int b))
    (hRegs : state.frame.regs = embedRegs old.xs)
    (hOp : code[old.pc]? = some (op.beam fail (.reg (.x lhs)) (.reg (.x rhs)) (.x dst))) :
    let updated := Beam.setX old.xs dst (.int (op.eval a b))
    Beam.stepBeam code old = .next none { old with pc := old.pc + 1, xs := updated } ∧
    FullBeam.exec runtime p state (.exec op.prim [.reg lhs, .reg rhs] [dst]) =
      .next [] (state.advance.withRegs (embedRegs updated)) := by
  have left' : state.frame.regs lhs = some (.int a) := by simp [hRegs, embedRegs, left, FullVal.ofVal]
  have right' : state.frame.regs rhs = some (.int b) := by simp [hRegs, embedRegs, right, FullVal.ofVal]
  have write (value : Int) :
      embedRegs (Beam.setX old.xs dst (.int value)) =
        state.frame.regs.write dst (.int value) := by simp [hRegs, FullVal.ofVal]
  constructor
  · cases op <;> simp [Beam.stepBeam, hOp, IntOp.beam, IntOp.eval, Beam.arith,
      Beam.readSrc, Beam.readReg, Beam.writeReg, left, right]
  · cases op <;> simp [FullBeam.exec, FullBeam.Src.read, left', right',
      IntOp.prim, IntOp.eval, Prim.eval, write] <;> rfl

/-- The original SSA fast path agrees with the extended primitive whenever the
integer result stays inside the fixnum range. Beyond that range Phase 2 takes
the overflow edge while the extended primitive evaluates the unbounded result. -/
theorem legacySsa_integer_arith (runtime : Runtime World) (p : Ssa.Program)
    (old : Ssa.State) (state : State World) (op : IntOp)
    (lhs rhs dst : Nat) (overflow : Option Nat) (a b : Int)
    (left : old.env lhs = some (.int a)) (right : old.env rhs = some (.int b))
    (fits : Ssa.fixnum? (op.eval a b) = true)
    (hRegs : state.frame.regs = embedRegs old.env) :
    let updated := Ssa.setV old.env dst (.int (op.eval a b))
    Ssa.stepInstr p old (op.ssa dst lhs rhs overflow) =
      .next none { old with ip := old.ip + 1, env := updated } ∧
    FullSsa.execPrim runtime state ⟨op.prim, [.param (lhs + 1), .param (rhs + 1)], [dst], none⟩ =
      .next [] (state.advance.withRegs (embedRegs updated)) := by
  have left' : state.frame.regs lhs = some (.int a) := by simp [hRegs, embedRegs, left, FullVal.ofVal]
  have right' : state.frame.regs rhs = some (.int b) := by simp [hRegs, embedRegs, right, FullVal.ofVal]
  have write (value : Int) :
      embedRegs (Ssa.setV old.env dst (.int value)) =
        state.frame.regs.write dst (.int value) := by simp [hRegs, FullVal.ofVal]
  constructor
  · cases op <;> simp_all [IntOp.ssa, IntOp.eval, Ssa.stepInstr, Ssa.arith]
  · cases op <;> simp [FullSsa.execPrim, FullSsa.Operand.read, left', right', bindResults_simulates,
      IntOp.prim, IntOp.eval, Prim.eval, write] <;> rfl

end BeamcProofs.Sim.BeamToSsa.FullTrace
