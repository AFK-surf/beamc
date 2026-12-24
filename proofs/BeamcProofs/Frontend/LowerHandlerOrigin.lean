import Batteries.Tactic.OpenPrivate
import BeamcProofs.Frontend.DecodeToFullBeam

/-!
# Which instructions lower to a handler push

Only `try` (104) lowers to `tryEnter`, only `catch` (62) to `catchEnter`, each to its label operand's
source PC (`lowerSingle_push`, `lowerInstruction_push`).
-/

set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std beamc_core beam
open Spec

open private lowerSingle inert callExt callLocal arguments lowerComparison lowerBits lowerStructured
  lowerFloat lowerBitsExtra lowerRecords lowerFrameAndTypes typeTest comparison floatOp lowerNifStart
  matchCommands lowerMatchCommand MatchCommand registerOperand from BeamcProofs.Frontend.DecodeInstructions

/-- The handler push an instruction performs, if any: `(isCatch, target)`. -/
def pushOf : FullBeam.Instr → Option (Bool × Nat)
  | .tryEnter _ target => some (false, target)
  | .catchEnter _ target => some (true, target)
  | _ => none

set_option hygiene false in
/-- Split every operand match of `hb` and evaluate the binds down to `pushOf` of a constructor;
the helpers then `push_peel`. -/
macro "push_free" : tactic => `(tactic| (
  all_goals (repeat' split at hb)
  all_goals (try simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_none,
    Option.bind_assoc, pushOf, inert, typeTest, reduceCtorEq] at hb)
  all_goals (try simp [Option.bind_eq_some_iff, pushOf, typeTest] at hb)))

set_option hygiene false in
/-- Take apart a fact `hm : … = some w` about the helper's result `w` until `w` is a constructor
(then `hb : pushOf w = some v` is false) or the fact is contradictory. -/
macro "peel_hm" : tactic => `(tactic| (repeat (first
  | (subst hm; simp only [pushOf, reduceCtorEq] at hb)
  | (simp only [reduceCtorEq] at hm; done)
  | (simp only [Option.some.injEq] at hm)
  | (split at hm)
  | (simp only [Option.bind_eq_some_iff] at hm; obtain ⟨_, _, hm⟩ := hm)
  | (obtain ⟨_, _, hm⟩ := hm))))

set_option hygiene false in
/-- One peel: an existential witness and its fact. -/
macro "peel_step" : tactic => `(tactic| (obtain ⟨_, hm, hb⟩ := hb; (try peel_hm) <;>
  (try simp only [pushOf, reduceCtorEq] at hb)))

set_option hygiene false in
/-- Peel the existentials `push_free` leaves, splitting each inner match. -/
macro "push_peel" : tactic => `(tactic| (
  all_goals (try (repeat (first | peel_step | (obtain ⟨_, hb⟩ := hb))))
  all_goals (try peel_hm)
  all_goals (try simp [pushOf] at hb)))

/-- A lowering helper's result is no handler push, from `(helper).bind pushOf` never succeeding. -/
theorem push_free_of {o : Option FullBeam.Instr} {a : FullBeam.Instr} (h : o = some a)
    (never : ∀ v, o.bind pushOf ≠ some v) : pushOf a = none := by
  cases hp : pushOf a with
  | none => rfl
  | some v => exact absurd (by rw [h]; exact hp) (never v)

theorem lowerNifStart_free {ctx : Context} {pc : Nat} {a : FullBeam.Instr}
    (h : lowerNifStart ctx pc = some a) : pushOf a = none :=
  push_free_of h fun v hb => by unfold lowerNifStart at hb; push_free; push_peel

theorem callLocal_free {ctx : Context} {n : U64} {t : BeamArg} {mode : FullMachine.CallMode} {a : FullBeam.Instr}
    (h : callLocal ctx n t mode = some a) : pushOf a = none :=
  push_free_of h fun v hb => by unfold callLocal at hb; push_free; push_peel

theorem callExt_free {ctx : Context} {n i : U64} {mode : FullMachine.CallMode} {a : FullBeam.Instr}
    (h : callExt ctx n i mode = some a) : pushOf a = none :=
  push_free_of h fun v hb => by unfold callExt at hb; push_free; push_peel

theorem lowerBif_free {ctx : Context} {fail : Option Nat} {i : U64} {args : List BeamArg}
    {dst : BeamArg} {a : FullBeam.Instr}
    (h : lowerBif ctx fail i args dst = some a) : pushOf a = none :=
  push_free_of h fun v hb => by unfold lowerBif at hb; push_free; push_peel

theorem lowerBif0_free {ctx : Context} {i : U64} {dst : BeamArg} {a : FullBeam.Instr}
    (h : lowerBif0 ctx i dst = some a) : pushOf a = none :=
  push_free_of h fun v hb => by unfold lowerBif0 at hb; push_free; push_peel

theorem lowerComparison_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerComparison ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by unfold lowerComparison at hb; push_free; push_peel

theorem lowerBits_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerBits ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    unfold lowerBits at hb
    push_free
    push_peel

theorem lowerStructured_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerStructured ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    unfold lowerStructured at hb
    push_free
    push_peel

theorem lowerFloat_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerFloat ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    unfold lowerFloat at hb
    push_free
    push_peel

theorem lowerBitsExtra_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerBitsExtra ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    unfold lowerBitsExtra at hb
    push_free
    push_peel

theorem lowerRecords_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerRecords ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    unfold lowerRecords at hb
    push_free
    push_peel

theorem lowerFrameAndTypes_free {ctx : Context} {op : Nat} {args : List BeamArg} {a : FullBeam.Instr}
    (h : lowerFrameAndTypes ctx op args = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    unfold lowerFrameAndTypes at hb
    push_free
    push_peel

/-- **Only `try` / `catch` push a handler**, to the source PC of their label operand. -/
theorem lowerSingle_push {ctx : Context} {pc op : Nat} {args : List BeamArg} {x : FullBeam.Instr}
    {isCatch : Bool} {target : Nat}
    (h : lowerSingle ctx pc op args = some x) (pushed : pushOf x = some (isCatch, target)) :
    op = (if isCatch then 62 else 104) ∧
      ∃ slot label, args = [slot, label] ∧ ctx.jumpTarget label = some target := by
  have hb : (lowerSingle ctx pc op args).bind pushOf = some (isCatch, target) := by
    rw [h]; exact pushed
  clear h pushed
  unfold lowerSingle at hb
  split at hb
  push_free
  all_goals first
    | (obtain ⟨-, jt, rfl⟩ := hb; exact ⟨by simp, _, _, rfl, jt⟩)
    | (exfalso
       obtain ⟨a, ha, hp⟩ := hb
       have hp' : pushOf a = some (isCatch, target) := hp
       have free : pushOf a = none := by
         first
           | exact lowerNifStart_free ha
           | exact callLocal_free ha
           | exact callExt_free ha
           | exact lowerBif_free ha
           | exact lowerBif0_free ha
       rw [free] at hp'
       cases hp')
    | (exfalso
       obtain ⟨f, -, a, ha, hp⟩ := hb
       have hp' : pushOf a = some (isCatch, target) := hp
       rw [lowerBif_free ha] at hp'
       cases hp')
    | (exfalso
       obtain ⟨a, chain, hp⟩ := hb
       have free : pushOf a = none := by
         rcases chain with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩⟩⟩⟩
         · exact lowerComparison_free h
         · exact lowerBits_free h
         · exact lowerStructured_free h
         · exact lowerFloat_free h
         · exact lowerBitsExtra_free h
         · exact lowerRecords_free h
         · exact lowerFrameAndTypes_free h
       have hp' : pushOf a = some (isCatch, target) := hp
       rw [free] at hp'
       cases hp')


theorem lowerMatchCommand_free {ctx : Context} {fail : Option Nat} {c : MatchCommand} {a : FullBeam.Instr}
    (h : lowerMatchCommand ctx fail c = some a) : pushOf a = none :=
  push_free_of h fun v hb => by
    cases c <;> simp only [lowerMatchCommand] at hb
    push_free
    push_peel

theorem mapM_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {y : β}
    (run : xs.mapM f = some ys) (member : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  have rel := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction rel with
  | nil => simp at member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨x, inside, related⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ inside, related⟩

/-- **Only `try` / `catch` lower to a handler push**, to the source PC of their label operand. -/
theorem lowerInstruction_push {ctx : Context} {pc : Nat} {ins : BeamInstr} {is : List FullBeam.Instr}
    {x : FullBeam.Instr} {isCatch : Bool} {target : Nat}
    (run : lowerInstruction ctx pc ins = some is) (member : x ∈ is)
    (pushed : pushOf x = some (isCatch, target)) :
    ins.opcode.val = (if isCatch then 62 else 104) ∧
      ∃ slot label, ins.args.val = [slot, label] ∧ ctx.jumpTarget label = some target := by
  unfold lowerInstruction at run
  split at run
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨t, -, rfl⟩ := run
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [pushOf] at pushed
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨fail, -, src, -, cmds, -, rest, restRun, rfl⟩ := run
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [pushOf] at pushed
    · obtain ⟨c, -, hc⟩ := mapM_mem restRun inRest
      rw [lowerMatchCommand_free hc] at pushed
      cases pushed
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp run
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact lowerSingle_push hy pushed

/-- A label lowers to `jump (pc + 1)`. -/
theorem lowerInstruction_label {ctx : Context} {pc : Nat} {ins : BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 1) (ref : lowerInstruction ctx pc ins = some is) : is = [.jump (pc + 1)] := by
  simp only [lowerInstruction, op] at ref
  generalize ins.args.val = args at ref
  simp only [lowerSingle, inert] at ref
  split at ref <;> simp_all

/-- A `try_case` lowers to one `tryCase`. -/
theorem lowerInstruction_tryCase {ctx : Context} {pc : Nat} {ins : BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 106) (ref : lowerInstruction ctx pc ins = some is) :
    ∃ slot, is = [.tryCase slot] := by
  simp only [lowerInstruction, op] at ref
  generalize ins.args.val = args at ref
  simp only [lowerSingle] at ref
  split at ref
  · simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ref
    obtain ⟨_, ⟨r, -, rfl⟩, rfl⟩ := ref
    exact ⟨r, rfl⟩
  · simp at ref

/-- A `catch_end` lowers to one `catchEnd`. -/
theorem lowerInstruction_catchEnd {ctx : Context} {pc : Nat} {ins : BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 63) (ref : lowerInstruction ctx pc ins = some is) :
    ∃ slot, is = [.catchEnd slot] := by
  simp only [lowerInstruction, op] at ref
  generalize ins.args.val = args at ref
  simp only [lowerSingle] at ref
  split at ref
  · simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ref
    obtain ⟨_, ⟨r, -, rfl⟩, rfl⟩ := ref
    exact ⟨r, rfl⟩
  · simp at ref

/-- Every lowering is as long as `instructionWidth` reserves. -/
theorem lowerInstruction_width {ctx : Context} {pc : Nat} {ins : BeamInstr} {is : List FullBeam.Instr}
    (run : lowerInstruction ctx pc ins = some is) : is.length = instructionWidth ctx.module ins := by
  unfold lowerInstruction at run
  unfold instructionWidth
  split at run
  · rename_i target op args
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨t, -, rfl⟩ := run
    simp [op]
  · rename_i fail context list op args
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨f, -, src, -, cmds, cmdsRun, rest, restRun, rfl⟩ := run
    simp only [op, args, cmdsRun, Option.map_some, Option.getD_some, List.length_cons]
    rw [(List.mapM_eq_some_iff_forall₂.mp restRun).length_eq]
    omega
  · rename_i op args not24 not182
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp run
    split
    · rename_i other op24
      exfalso
      rw [op24] at hy
      have notOne : ∀ t, ins.args.val ≠ [t] := fun t same => not24 t op24 same
      generalize ins.args.val = args at hy notOne
      rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ |
        ⟨a9, _ | ⟨a10, more⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals first
        | exact notOne _ rfl
        | (simp [lowerSingle, lowerComparison, lowerBits, lowerStructured, lowerFloat, lowerBitsExtra,
            lowerRecords, lowerFrameAndTypes, comparison, floatOp] at hy; done)
    · rename_i list op182 args182
      exact absurd args182 (not182 _ _ _ op182)
    · rfl

end BeamcProofs.Frontend
