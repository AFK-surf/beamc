import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

/-! **`STOPS-F0` (Front C, G5).** A reachable agreeing pair of an F0 program whose source does not
continue is a stop site. From a handler-free entry the pair is a frame placement or a pending
block label (`F0PlacedOrLabel`); a pending label and the placed `label` / `line` / `int_code_end`
and `move` always continue or get stuck, and safety rules out stuck. What stops is a main-frame
`return`, a tail `call_ext_only` to a builtin that returns to an empty stack, raises, or an
undefined import, and the `func_info` raise (`FuncInfoStopF0`, proved in `Top/LiftHopF0FuncInfo.lean`). The target sides come from C3's placed-dispatch
lemmas (`return_target`, `call_ext_only_closes`, `closed_target`) and the stop lemmas of
`LiftStopSites`. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

/-- A safe start never reaches a stuck state. -/
theorem safe_not_stuck {step : State World → TracedStep (State World)} {entry s : State World}
    (safe : SafeFrom step entry) (reached : ProgramSimulation.Reachable step entry s) :
    step s ≠ .stuck := by
  obtain ⟨trace, steps⟩ := reached
  have segment : ∃ n, BeamcProofs.Opt.FullPassSound.Segment step entry n trace s := by
    clear safe
    induction steps with
    | refl => exact ⟨0, .nil _⟩
    | next first _ ih =>
      obtain ⟨n, rest⟩ := ih
      exact ⟨n + 1, .cons first rest⟩
  obtain ⟨n, segment⟩ := segment
  exact safe n trace s segment.resume

/-- A source with no instruction at the frame's point is stuck. -/
theorem stuck_of_fetch_none {runtime : Runtime World} {p : LiftGuard.SourceProgram} {s : State World}
    (none : p.fetch s.frame.point = none) : LiftGuard.sourceStep runtime p s = .stuck := by
  cases p with
  | reference old =>
    simp only [LiftGuard.SourceProgram.fetch, Option.map_eq_none_iff] at none
    simp [LiftGuard.sourceStep, FullBeam.step, State.currentModule, none]
  | extended tables code =>
    simp only [LiftGuard.SourceProgram.fetch] at none
    simp [LiftGuard.sourceStep, State.currentModule, none]

/-- A prepended step continues exactly when the step does. -/
theorem prepend_stuck {α : Type} {x : TracedStep α} {tr : Trace} (h : x.prepend tr = .stuck) :
    x = .stuck := by
  cases x <;> simp [TracedStep.prepend] at h ⊢

/-- **The `func_info` stop (Front C; proved by `funcInfoStopF0`, `Top/LiftHopF0FuncInfo.lean`).** A placement at the `func_info` (2) of an F0
program, on a handler-free state, is a stop site: the source raises `function_clause`, the
target runs the lifted constant row and throws it. -/
def FuncInfoStopF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (s t : State World) (ins : beam.BeamInstr),
    Setting runtime core real lifted folded → F0Only real →
    (site : FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 2 →
    folded.fetch s.frame.point =
      some (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))) →
    s.frame.handlers = [] → (∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []) →
    StatesAgree core lifted s t →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-- The image of `jump`, `raise` and `move` is itself. -/
theorem image_self {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {ins : FullBeam.Instr} {instruction : LiftGuard.SourceInstruction}
    (shape : (∃ pc, ins = .jump pc) ∨ (∃ c r tr, ins = .raise c r tr) ∨ (∃ src dst, ins = .exec .move [src] [dst]))
    (image : SourceImage real point (.reference ins) instruction) :
    instruction = .reference ins := by
  rw [image]
  rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords,
      LiftSourceNames.canonicalPrimitive]

end BeamcProofs.Top.LiftF0Sites
