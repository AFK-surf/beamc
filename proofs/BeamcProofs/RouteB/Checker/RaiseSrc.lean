import BeamcProofs.CertCheck.RaiseProgram
import BeamcProofs.Top.F0.External
import BeamcProofs.Top.Pipeline
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.RouteB.Checker.CutUnwindEntry

/-!
# The source's run that raises (`CUT-WITNESS`: `STEP-RAISED`, `WHOLE-STEP`; P1)

`f(error)` of `CertCheck/RaiseProgram.lean` in the lowered program's meaning (`programExt` of its SSA), under every
runtime and world. `run` is every step, `ends` the end: `error:function_clause`, raised in `g` through `f`'s frame.
The rows before the raise are silent; the last but one is `g`'s line row.
-/

namespace BeamcProofs.RouteB.Checker.RaiseSrc

open BeamcProofs.CertCheck.RaiseProgram (low gSsa fSsa atomTable)
open BeamcProofs.CertCheck.Witness (vec)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (step_raise_noHandler)
open BeamcProofs.Spec FullMachine FullSsa

/-- The program before selection: the lowered functions' SSA. -/
def ssaProg : BeamcCore.Opt.ssa.SsaProgram where
  atom_table := low.atom_table
  functions := vec [gSsa, fSsa]
  exports := low.exports
  literals := low.literals
  on_load := low.on_load
  records := low.records

/-- It imports the F0 builtins, by their names. -/
def external : Exports := fun m f a =>
  if F0Builtin (atomTable.val.getD m "") (atomTable.val.getD f "") a then .builtin else .undefined

set_option maxRecDepth 8192 in
theorem isSome : (programExt ssaProg external none).isSome = true := by decide +kernel

def code : FullSsa.Program := (programExt ssaProg external none).get isSome

theorem code_eq : programExt ssaProg external none = some code := (Option.some_get isSome).symm

/-- The rows of the module: `g` from 0, `f` from 9. -/
def rows : Array Block := #[
  .control (.checkReductions 1),
  .control (.condBr (.constant (.bool true)) ⟨5, [(2, .param 1)]⟩ ⟨5, [(2, .param 1)]⟩),
  .prim ⟨.discard, [.constant .nil], [], none⟩,
  .prim ⟨.move, [.constant (.atom 8)], [3], none⟩,
  .control (.throwException .error (.param 4) (.constant .nil)),
  .prim ⟨.move, [.constant (.atom 33)], [4], none⟩,
  .ext (.primitive (.comparison atomTable.val .eqExact) [.param 3, .param 5] [5] none),
  .control (.condBr (.param 6) ⟨8, []⟩ ⟨2, []⟩),
  .control (.retMany [.param 3]),
  .control (.checkReductions 1),
  .control (.condBr (.constant (.bool true)) ⟨11, [(2, .param 1)]⟩ ⟨11, [(2, .param 1)]⟩),
  .control (.callDirect 0 [.param 3] (.keepMany [4])),
  .prim ⟨.move, [.constant (.atom 2)], [5], none⟩,
  .control (.retMany [.param 6])]

set_option maxRecDepth 8192 in
theorem code_rows : code.blocks 31 = rows := by rfl

/-! ## The states -/

variable {W : Type}

/-- The argument: the atom `error` (3). -/
def arg : FullVal := .atom 3

/-- A function's registers at its entry. -/
def entry : RegFile := fun n => [arg][n]?
/-- `f`'s registers in block 1. -/
def fRegs : RegFile := entry.write 2 arg
def g1 : RegFile := entry.write 2 arg
def g2 : RegFile := g1.write 4 (.atom 33)
def g3 : RegFile := g2.write 5 (.bool false)
def g4 : RegFile := g3.write 3 (.atom 8)

/-- `f`, waiting for `g`. -/
def cont : Continuation := ⟨⟨⟨31, 12⟩, fRegs, [], none⟩, 0, some [4], none⟩

def proc (w : W) (reds : Nat) : Process W := ⟨⟨0, 0, 0, 0⟩, reds, #[], {}, w⟩

def at' (w : W) (pc : Nat) (regs : RegFile) (stack : List Continuation) (reds : Nat) : State W :=
  ⟨⟨⟨31, pc⟩, regs, [], none⟩, stack, proc w reds⟩

section
variable (w : W)

/-- At `f`: the reduction check. -/
def t0 : State W := at' w 9 entry [] 4000
/-- At `f`: the jump to its block 1. -/
def t1 : State W := at' w 10 entry [] 3999
/-- At `f`: the call of `g`. -/
def t2 : State W := at' w 11 fRegs [] 3999
/-- At `g`: the reduction check. -/
def t3 : State W := at' w 0 entry [cont] 3998
/-- At `g`: the jump to block 2. -/
def t4 : State W := at' w 1 entry [cont] 3997
/-- At `g`: the constant `a`. -/
def t5 : State W := at' w 5 g1 [cont] 3997
/-- At `g`: the comparison. -/
def t6 : State W := at' w 6 g2 [cont] 3997
/-- At `g`: the branch, to the arm that raises. -/
def t7 : State W := at' w 7 g3 [cont] 3997
/-- At `g`: the line row (silent). -/
def t8 : State W := at' w 2 g3 [cont] 3996
/-- At `g`: the constant `function_clause`. -/
def t9 : State W := at' w 3 g3 [cont] 3996
/-- At `g`: the raise. -/
def t10 : State W := at' w 4 g4 [cont] 3996

theorem t0_initial : t0 w = State.initial ⟨31, 9⟩ (proc w 4000) [arg] := rfl

/-! ## The run -/

variable {runtime : Runtime W}

/-- The step at a row of the module. -/
theorem step_row {s : State W} {b : Block} (m : s.frame.point.modAtom = 31) (h : rows[s.frame.point.pc]? = some b) :
    FullSsa.step runtime code s = exec runtime code s b := by
  unfold FullSsa.step
  rw [show s.currentModule = 31 from m, code_rows, h]

local macro "src " n:num : tactic =>
  `(tactic| (rw [step_row (b := rows[$n]'(by decide)) rfl rfl]; rfl))

theorem step_t0 : FullSsa.step runtime code (t0 w) = .next [] (t1 w) := by
  src 9

theorem step_t1 : FullSsa.step runtime code (t1 w) = .next [] (t2 w) := by
  src 10

theorem step_t2 : FullSsa.step runtime code (t2 w) = .next [] (t3 w) := by
  src 11

theorem step_t3 : FullSsa.step runtime code (t3 w) = .next [] (t4 w) := by
  src 0

theorem step_t4 : FullSsa.step runtime code (t4 w) = .next [] (t5 w) := by
  src 1

theorem step_t5 : FullSsa.step runtime code (t5 w) = .next [] (t6 w) := by
  src 5

/-- `error` is not `a`. -/
theorem cmp_eval (process : Process W) :
    ExtPrim.eval runtime 31 process (.comparison atomTable.val .eqExact) [arg, .atom 33] =
      .values [.bool false] process := by
  have h : ExtCmp.eqExact.result atomTable.val arg (.atom 33) = some false := by
    simp [ExtCmp.result, arg, FullVal.exactEq]
  simp only [ExtPrim.eval, h]

theorem step_t6 : FullSsa.step runtime code (t6 w) = .next [] (t7 w) := by
  rw [step_row (b := rows[6]'(by decide)) rfl rfl]
  show execExtPrimitive runtime (t6 w) (.comparison atomTable.val .eqExact) [.param 3, .param 5] [5]
    (fun next exc => next.raise exc) = _
  unfold execExtPrimitive
  rw [show [Operand.param 3, .param 5].mapM (Operand.read (t6 w).frame.regs) = some [arg, .atom 33] from rfl]
  dsimp only
  rw [show (t6 w).currentModule = 31 from rfl, cmp_eval]
  rfl

theorem step_t7 : FullSsa.step runtime code (t7 w) = .next [] (t8 w) := by
  src 7

theorem step_t8 : FullSsa.step runtime code (t8 w) = .next [] (t9 w) := by
  src 2

theorem step_t9 : FullSsa.step runtime code (t9 w) = .next [] (t10 w) := by
  src 3


def states : List (State W) := [t0 w, t1 w, t2 w, t3 w, t4 w, t5 w, t6 w, t7 w, t8 w, t9 w, t10 w]

def S (j : Nat) : State W := (states w).getD j (t10 w)

/-- **Every step before the raise**, with no event. -/
theorem run : ∀ j < 10, FullSsa.step runtime code (S w j) = .next [] (S w (j + 1)) := by
  intro j hj
  interval_cases j
  · exact step_t0 w
  · exact step_t1 w
  · exact step_t2 w
  · exact step_t3 w
  · exact step_t4 w
  · exact step_t5 w
  · exact step_t6 w
  · exact step_t7 w
  · exact step_t8 w
  · exact step_t9 w

/-- **The raise ends the run**, through `f`'s frame. -/
theorem ends : FullSsa.step runtime code (S w 10) =
    .done [.evExit ⟨.error, .atom 8, .nil⟩] (.exited ⟨.error, .atom 8, .nil⟩) :=
  step_raise_noHandler runtime code (t10 w) (reason := .param 4) (by
      show (code.blocks 31)[4]? = _
      rw [code_rows]; rfl) rfl
    ⟨rfl, by intro c hc; cases List.mem_singleton.mp hc; exact ⟨rfl, rfl⟩⟩

end

end BeamcProofs.RouteB.Checker.RaiseSrc
