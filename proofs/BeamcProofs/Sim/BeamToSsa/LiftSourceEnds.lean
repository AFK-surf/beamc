import BeamcProofs.Sim.BeamToSsa.LiftBifFields
import BeamcProofs.Sim.BeamToSsa.LiftCloseFields
import BeamcProofs.Sim.BeamToSsa.LiftSourceWrites

/-! # What a decoded instruction is, by its opcode

The lifter ends a block after the opcodes in `enders`. `lowerSource_shape` proves that the last source piece of such
an instruction never goes to the next point: it raises, returns, tail-calls, or branches to its listed label. It
also gives the pieces of `move`, of a marked BIF call, and of the instructions that do nothing. -/

set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace BeamcProofs.Sim.BeamToSsa.LiftSourceEnds

open Aeneas Aeneas.Std beamc_core beam
open BeamcProofs.Frontend BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine hiding callLocal callExt
open BeamcProofs.Sim.BeamToSsa.LiftSourceWrites
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceInstruction lowerSource decodeTypeGuard decodeData decodeSelect
  decodeRaise decodeTrim)

open private lowerSingle inert callExt callLocal lowerComparison lowerBits lowerStructured lowerFloat
  lowerBitsExtra lowerRecords lowerFrameAndTypes typeTest comparison floatOp lowerNifStart matchCommands
  lowerMatchCommand MatchCommand MatchCommand.get MatchCommand.tail from BeamcProofs.Frontend.DecodeInstructions
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- The opcodes that end a block (`LiftCloseFields.terminatorOpcode`). -/
abbrev enders : List Nat := [2, 5, 6, 8, 19, 24, 25, 59, 60, 61, 72, 73, 74, 78, 107, 108, 113, 180]

/-- The opcodes of the BIF calls the type analysis can mark (`LiftBifFields.bifOpcode`). -/
abbrev bifs : List Nat := [10, 11, 124, 125, 152, 185]

/-- A pushed handler starts at the label in the second operand. -/
def Pushes (ctx : Context) (op : Nat) (args : List BeamArg) : FullBeam.Instr → Prop
  | .tryEnter _ t | .catchEnter _ t => (op = 104 ∨ op = 62) ∧ ∃ b, args[1]? = some b ∧ ctx.jumpTarget b = some t
  | _ => True

/-- The opcode is none of those `Shape` says something about. -/
abbrev Quiet (op : Nat) : Prop := op ∉ enders ∧ op ≠ 136 ∧ op ∉ bifs ∧ op ≠ 64 ∧ op ≠ 1 ∧ op ≠ 3

theorem not_terminator {op : U16} (quiet : op.val ∉ enders) : LiftCloseFields.terminatorOpcode op = false := by
  have away : ∀ n, n ∈ enders → op.bv ≠ BitVec.ofNat 16 n := by
    intro n member same
    have small : n < 2 ^ 16 := (by decide : ∀ n ∈ enders, n < 2 ^ 16) n member
    have value : op.val = n := by
      have nats := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at nats
      exact nats
    exact quiet (by rw [value]; exact member)
  unfold LiftCloseFields.terminatorOpcode
  simp only [decide_eq_false (away 2 (by decide)), decide_eq_false (away 5 (by decide)),
    decide_eq_false (away 6 (by decide)), decide_eq_false (away 8 (by decide)), decide_eq_false (away 19 (by decide)),
    decide_eq_false (away 24 (by decide)), decide_eq_false (away 25 (by decide)),
    decide_eq_false (away 59 (by decide)), decide_eq_false (away 60 (by decide)),
    decide_eq_false (away 61 (by decide)), decide_eq_false (away 72 (by decide)),
    decide_eq_false (away 73 (by decide)), decide_eq_false (away 74 (by decide)),
    decide_eq_false (away 78 (by decide)), decide_eq_false (away 107 (by decide)),
    decide_eq_false (away 108 (by decide)), decide_eq_false (away 113 (by decide)),
    decide_eq_false (away 180 (by decide)), Bool.or_false]

theorem not_bif {op : U16} (quiet : op.val ∉ bifs) : LiftBifFields.bifOpcode op = false := by
  have away : ∀ n, n ∈ bifs → op.bv ≠ BitVec.ofNat 16 n := by
    intro n member same
    have small : n < 2 ^ 16 := (by decide : ∀ n ∈ bifs, n < 2 ^ 16) n member
    have value : op.val = n := by
      have nats := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at nats
      exact nats
    exact quiet (by rw [value]; exact member)
  unfold LiftBifFields.bifOpcode
  simp only [decide_eq_false (away 10 (by decide)), decide_eq_false (away 11 (by decide)),
    decide_eq_false (away 124 (by decide)), decide_eq_false (away 125 (by decide)),
    decide_eq_false (away 152 (by decide)), decide_eq_false (away 185 (by decide)), Bool.or_false]

/-- The instruction never goes to the next point; it can branch to its listed label. -/
def Stops (ctx : Context) (op : Nat) (args : List BeamArg) : FullBeam.Instr → Prop
  | .exec prim _ _ fail => prim = .reRaise ∧ fail = none
  | .jump t | .wait t => BranchListed ctx op args t
  | .callLocal _ _ mode | .callExt _ _ _ mode | .callFun _ _ mode | .apply _ _ _ mode => mode = .tail
  | .ret _ | .raise _ _ _ | .tryCaseEnd _ => True
  | _ => False

/-- What the opcode says about the last piece of a reference lowering. -/
structure Shape (ctx : Context) (pc op : Nat) (args : List BeamArg) (x : FullBeam.Instr) : Prop where
  ends : op ∈ enders → Stops ctx op args x
  trim : op ≠ 136
  call : op ∈ bifs → ∃ prim srcs d fail, x = .exec prim srcs [d] fail
  move : op = 64 → ∃ a b src d, args = [a, b] ∧ ctx.src a = some src ∧ register b = some d ∧
    x = .exec .move [src] [d]
  inert : op = 1 ∨ op = 3 → x = .jump (pc + 1)

theorem Quiet.shape {ctx : Context} {pc op : Nat} {args : List BeamArg} {x : FullBeam.Instr} (quiet : Quiet op) :
    Shape ctx pc op args x :=
  ⟨fun h => absurd h quiet.1, quiet.2.1, fun h => absurd h quiet.2.2.1, fun h => absurd h quiet.2.2.2.1,
    fun h => absurd h (not_or.mpr quiet.2.2.2.2)⟩

theorem comparison_quiet {op : Nat} {kind : Comparison} (run : comparison op = some kind) : Quiet op := by
  unfold comparison at run
  split at run
  all_goals first
    | (cases run; done)
    | decide

theorem floatOp_quiet {op : Nat} {kind : FloatOp} (run : floatOp op = some kind) : Quiet op := by
  unfold floatOp at run
  split at run
  all_goals first
    | (cases run; done)
    | decide

/-- Close the goal of one decoded instruction. -/
macro "ends_shape" : tactic => `(tactic| (
  (try subst_vars)
  first
    | exact Quiet.shape (comparison_quiet (by assumption))
    | exact Quiet.shape (floatOp_quiet (by assumption))
    | exact Quiet.shape (by decide)
    | (refine ⟨?_, ?_, ?_, ?_, ?_⟩
       · first
           | exact fun h => absurd h (by decide)
           | exact fun _ => trivial
           | exact fun _ => ⟨rfl, rfl⟩
           | exact fun _ => rfl
           | exact fun _ => ⟨_, rfl, by assumption, .inl List.mem_cons_self⟩
       · decide
       · first
           | exact fun h => absurd h (by decide)
           | exact fun _ => ⟨_, _, _, _, rfl⟩
       · first
           | exact fun h => absurd h (by decide)
           | exact fun _ => ⟨_, _, _, _, rfl, by assumption, by assumption, rfl⟩
       · first
           | exact fun h => absurd h (by decide)
           | exact fun _ => rfl)))

macro "shape" : tactic => `(tactic| (
  refine ⟨?_, ?_⟩
  · ends_shape
  · (try subst_vars)
    first
      | exact trivial
      | exact ⟨by decide, _, rfl, by assumption⟩))

/-- What one decoded instruction of the front end is. -/
def Piece (ctx : Context) (pc op : Nat) (args : List BeamArg) (x : FullBeam.Instr) : Prop :=
  Shape ctx pc op args x ∧ Pushes ctx op args x

section
variable {ctx : Context} {pc op : Nat} {args : List BeamArg}

theorem comparison_shape : Gives (lowerComparison ctx op args) (Piece ctx pc op args) := by
  unfold lowerComparison
  walk_all
  all_goals shape

theorem bits_shape : Gives (lowerBits ctx op args) (Piece ctx pc op args) := by
  unfold lowerBits
  walk_all
  all_goals shape

theorem structured_shape : Gives (lowerStructured ctx op args) (Piece ctx pc op args) := by
  unfold lowerStructured
  walk_all
  all_goals shape

theorem float_shape : Gives (lowerFloat ctx op args) (Piece ctx pc op args) := by
  unfold lowerFloat
  walk_all
  all_goals shape

theorem bitsExtra_shape : Gives (lowerBitsExtra ctx op args) (Piece ctx pc op args) := by
  unfold lowerBitsExtra
  walk_all
  all_goals shape

theorem records_shape : Gives (lowerRecords ctx op args) (Piece ctx pc op args) := by
  unfold lowerRecords
  walk_all
  all_goals shape

theorem frame_shape : Gives (lowerFrameAndTypes ctx op args) (Piece ctx pc op args) := by
  unfold lowerFrameAndTypes
  walk_all
  all_goals shape

theorem single_shape : Gives (lowerSingle ctx pc op args) (Piece ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals first
    | with_reducible exact gives_or comparison_shape (gives_or bits_shape (gives_or structured_shape
        (gives_or float_shape (gives_or bitsExtra_shape (gives_or records_shape frame_shape)))))
    | (unfold inert
       walk_all
       all_goals shape)
    | (walk_all
       all_goals shape)

end

/-- **The last piece of a reference lowering has the shape of its opcode.** -/
theorem instruction_shape {ctx : Context} {pc : Nat} {ins : BeamInstr} {row : List FullBeam.Instr}
    (run : lowerInstruction ctx pc ins = some row) (i : Nat) (x : FullBeam.Instr) (found : row[i]? = some x)
    (last : i + 1 = row.length) : Shape ctx pc ins.opcode.val ins.args.val x := by
  unfold lowerInstruction at run
  split at run
  · rename_i target op args
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨t, goes, rfl⟩ := run
    rw [op, args]
    match i, found, last with
    | 0, _, last => simp at last
    | 1, found, _ =>
      obtain rfl := Option.some.inj found
      exact ⟨fun _ => ⟨target, rfl, goes, .inl List.mem_cons_self⟩, by decide, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | i + 2, found, _ => simp at found
  · rename_i fail context list op args
    rw [op]
    exact Quiet.shape (by decide)
  · obtain ⟨y, one, rfl⟩ := Option.map_eq_some_iff.mp run
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      exact (single_shape y one).1
    | i + 1, found => simp at found

theorem command_exec {ctx : Context} {fail : Option Nat} {c : BsMatchCommand} :
    Gives (lowerMatchCommand ctx fail c) (fun x => ∃ prim srcs dsts f, x = .exec prim srcs dsts f) := by
  cases c <;> unfold lowerMatchCommand <;> walk
  all_goals exact ⟨_, _, _, _, rfl⟩

/-- **Every pushed handler starts at the label in the second operand.** -/
theorem instruction_pushes {ctx : Context} {pc : Nat} {ins : BeamInstr} {row : List FullBeam.Instr}
    (run : lowerInstruction ctx pc ins = some row) (i : Nat) (x : FullBeam.Instr) (found : row[i]? = some x) :
    Pushes ctx ins.opcode.val ins.args.val x := by
  unfold lowerInstruction at run
  split at run
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨t, goes, rfl⟩ := run
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      exact trivial
    | 1, found =>
      obtain rfl := Option.some.inj found
      exact trivial
    | i + 2, found => simp at found
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨f, goes, src, -, cmds, split, rest, restRun, rfl⟩ := run
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      exact trivial
    | i + 1, found =>
      have found : rest[i]? = some x := by simpa using found
      obtain ⟨c, _, one⟩ := mapM_mem restRun (List.mem_of_getElem? found)
      obtain ⟨_, _, _, _, rfl⟩ := command_exec x one
      exact trivial
  · obtain ⟨y, one, rfl⟩ := Option.map_eq_some_iff.mp run
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      exact (single_shape y one).2
    | i + 1, found => simp at found

/-- What the opcode says about the last piece of a source instruction. -/
def SourceShape (ctx : Context) (pc op : Nat) (args : List BeamArg) : SourceInstruction → Prop
  | .reference x => Shape ctx pc op args x
  | .guard _ | .data _ => Quiet op
  | _ => op ≠ 64 ∧ op ∉ bifs

theorem guard_quiet {ctx : Context} {ins : BeamInstr} :
    Gives (decodeTypeGuard ctx ins) (fun _ => Quiet ins.opcode.val) := by
  have kinds : ∀ {kind}, decodeTypeGuardKind ins = some kind → Quiet ins.opcode.val := by
    intro kind run
    unfold decodeTypeGuardKind at run
    generalize ins.opcode.val = op at run ⊢
    split at run
    all_goals first
      | (cases run; done)
      | (subst_vars; decide)
  unfold decodeTypeGuard
  walk
  all_goals exact kinds (by assumption)

theorem data_quiet {ctx : Context} {ins : BeamInstr} :
    Gives (decodeData ctx ins) (fun _ => Quiet ins.opcode.val) := by
  unfold decodeData
  generalize ins.opcode.val = op
  generalize ins.args.val = args
  walk
  all_goals
    (try subst_vars)
    decide

/-- **The last piece of a decoded source instruction has the shape of its opcode.** -/
theorem lowerSource_shape {ctx : Context} {pc : Nat} {ins : BeamInstr} {row : List SourceInstruction}
    (run : lowerSource ctx pc ins = some row) (i : Nat) (x : SourceInstruction) (found : row[i]? = some x)
    (last : i + 1 = row.length) : SourceShape ctx pc ins.opcode.val ins.args.val x := by
  have sole : ∀ {y : SourceInstruction}, [y][i]? = some x → x = y := fun {y} found =>
    List.mem_singleton.mp (List.mem_of_getElem? found)
  unfold lowerSource at run
  split at run
  · rename_i pieces lowered
    cases run
    rw [List.getElem?_map] at found
    obtain ⟨y, inner, rfl⟩ := Option.map_eq_some_iff.mp found
    exact instruction_shape lowered i y inner (by rw [List.length_map] at last; exact last)
  · split at run
    · rename_i g decoded
      cases run
      obtain rfl := sole found
      exact guard_quiet g decoded
    · split at run
      · rename_i d decoded
        cases run
        obtain rfl := sole found
        exact data_quiet d decoded
      · split at run
        · rename_i s decoded
          cases run
          obtain rfl := sole found
          show ins.opcode.val ≠ 64 ∧ ins.opcode.val ∉ bifs
          rcases (select_lies s decoded).opcode with op | op <;> (rw [op]; decide)
        · split at run
          · rename_i r decoded
            cases run
            obtain rfl := sole found
            show ins.opcode.val ≠ 64 ∧ ins.opcode.val ∉ bifs
            rcases raise_lies decoded with op | op | op | op <;> (rw [op]; decide)
          · obtain ⟨t, decoded, rfl⟩ := Option.map_eq_some_iff.mp run
            obtain rfl := sole found
            show ins.opcode.val ≠ 64 ∧ ins.opcode.val ∉ bifs
            rw [(trim_lies decoded).1]
            decide

/-- **Every pushed handler of a source row starts at the label in the second operand.** -/
theorem lowerSource_pushes {ctx : Context} {pc : Nat} {ins : BeamInstr} {row : List SourceInstruction}
    (run : lowerSource ctx pc ins = some row) (i : Nat) (x : FullBeam.Instr)
    (found : row[i]? = some (.reference x)) : Pushes ctx ins.opcode.val ins.args.val x := by
  have sole : ∀ {y : SourceInstruction}, [y][i]? = some (.reference x) → .reference x = y := fun {y} found =>
    List.mem_singleton.mp (List.mem_of_getElem? found)
  unfold lowerSource at run
  split at run
  · rename_i pieces lowered
    cases run
    rw [List.getElem?_map] at found
    obtain ⟨y, inner, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    exact instruction_pushes lowered i _ inner
  · split at run
    · cases run
      cases sole found
    · split at run
      · cases run
        cases sole found
      · split at run
        · cases run
          cases sole found
        · split at run
          · cases run
            cases sole found
          · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp run
            cases sole found

/-! ## The two primitives the shapes name -/

variable {World : Type}

theorem reRaise_fails {runtime : Runtime World} {caller : Nat} {process process' : Process World}
    {values results : List FullVal} {trace : Trace} :
    Prim.reRaise.eval runtime caller process values ≠ .values results process' trace := by
  intro run
  change evalIndependent runtime process .reRaise values = _ at run
  rcases values with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals first
    | (cases run; done)
    | (simp [evalIndependent] at run; done)

theorem move_result {runtime : Runtime World} {caller : Nat} {process process' : Process World} {v : FullVal}
    {results : List FullVal} {trace : Trace}
    (run : Prim.move.eval runtime caller process [v] = .values results process' trace) : results = [v] := by
  change evalIndependent runtime process .move [v] = _ at run
  cases run
  rfl

end BeamcProofs.Sim.BeamToSsa.LiftSourceEnds
