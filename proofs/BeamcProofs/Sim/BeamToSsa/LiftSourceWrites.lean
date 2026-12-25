import BeamcProofs.Frontend.LowerHandlerOrigin
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchSource
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftTypeWrites

/-! # What a decoded instruction writes and where it goes, in terms of its operands

The source decoder turns an operand into a register slot or a program point. `SourceLies` says that every register
a decoded instruction writes, and every point it branches to, comes from an operand that `effectTable` lists: the
operands the lifter's effect row covers (`LiftTypeWrites.effect_covers`). `lowerSource_lies` proves it for every
instruction the source decoder accepts. -/

set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace BeamcProofs.Sim.BeamToSsa.LiftSourceWrites

open Aeneas Aeneas.Std beamc_core beam
open BeamcProofs.Frontend BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine hiding callLocal callExt
open BeamcProofs.Sim.BeamToSsa.LiftTypeWrites (effectTable)
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceInstruction SourceSelect lowerSource decodeTypeGuard decodeData
  decodeSelect decodeRaise decodeTrim)

open private lowerSingle inert callExt callLocal lowerComparison lowerBits lowerStructured lowerFloat
  lowerBitsExtra lowerRecords lowerFrameAndTypes typeTest comparison floatOp lowerNifStart matchCommands
  lowerMatchCommand MatchCommand MatchCommand.get MatchCommand.tail pairs from BeamcProofs.Frontend.DecodeInstructions
open private decodeTypeGuardKind selectCases from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! ## The operands -/

/-- The register slot an operand names, a float register included. -/
def slotOfArg (b : BeamArg) : Option Nat := (register b).or (floatRegister b)

theorem slot_register {b : BeamArg} {w : Nat} (named : register b = some w) : slotOfArg b = some w := by
  rw [slotOfArg, named]
  rfl

theorem slot_float {b : BeamArg} {w : Nat} (named : floatRegister b = some w) : slotOfArg b = some w := by
  cases b with
  | FReg r => exact named
  | _ => exact absurd named (by simp [floatRegister])

/-- The destination of a `bs_match` command. -/
def commandDst : BsMatchCommand → Option BeamArg
  | MatchCommand.get _ _ _ _ dst => some dst
  | MatchCommand.tail dst => some dst
  | _ => none

/-- A written slot comes from a listed operand, or is one of the X registers the opcode always writes. -/
inductive WriteListed (ctx : Context) (op : Nat) (args : List BeamArg) (w : Nat) : Prop
  | operand (i : Nat) (b : BeamArg) (found : args[i]? = some b) (slot : slotOfArg b = some w)
      (listed : i ∈ (effectTable op args.length).1)
  | low (listed : w ∈ (effectTable op args.length).2.1)
  | init (same : op = 172) (l : alloc.vec.Vec BeamArg) (found : args[0]? = some (.List l)) (b : BeamArg)
      (member : b ∈ l.val) (slot : register b = some w)
  | pair (same : op = 158 ∨ op = 188) (l : alloc.vec.Vec BeamArg) (found : args[2]? = some (.List l)) (m : Nat)
      (b : BeamArg) (odd : m % 2 = 1) (inList : l.val[m]? = some b) (slot : register b = some w)
  | scratch (same : op = 182) (slot : w = 2048)
  | command (same : op = 182) (l : alloc.vec.Vec BeamArg) (found : args[2]? = some (.List l))
      (cs : List BsMatchCommand) (split : bsMatchCommands ctx.module l.val = some cs) (c : BsMatchCommand)
      (member : c ∈ cs) (b : BeamArg) (dst : commandDst c = some b) (slot : register b = some w)

/-- A branch goes to the label in the first operand, and the opcode is one whose row lists it. -/
def BranchListed (ctx : Context) (op : Nat) (args : List BeamArg) (t : Nat) : Prop :=
  ∃ b, args[0]? = some b ∧ ctx.jumpTarget b = some t ∧
    (0 ∈ (effectTable op args.length).2.2 ∨ op = 158 ∨ op = 188 ∨ op = 182)

/-- A point right after a `func_info`. -/
def EntryTarget (ctx : Context) (t : Nat) : Prop :=
  ∃ (index : Nat) (info : BeamInstr), index ≠ 0 ∧ ctx.module.code.val[index - 1]? = some info ∧
    info.opcode.val = 2 ∧ ctx.offsets[index]? = some t

/-- The registers an instruction writes in the running frame when it goes to its next point. `catch_end` writes x0
only after a caught exception and is treated with it. -/
def writesOf : FullBeam.Instr → List Nat
  | .exec _ _ dsts _ => dsts
  | .callLocal _ _ mode | .callExt _ _ _ mode | .callFun _ _ mode | .apply _ _ _ mode => mode.writes
  | .tryCase _ => [0, 1, 2]
  | _ => []

/-- The points an instruction can branch to with its registers unchanged. -/
def targetsOf : FullBeam.Instr → List Nat
  | .exec _ _ _ fail => fail.toList
  | .jump t | .wait t | .waitTimeout t _ => [t]
  | _ => []

def callsOf : FullBeam.Instr → List Nat
  | .callLocal t _ _ => [t]
  | _ => []

/-- What the operands say about an instruction of the reference machine. -/
structure Lies (ctx : Context) (pc op : Nat) (args : List BeamArg) (x : FullBeam.Instr) : Prop where
  writes : ∀ w ∈ writesOf x, WriteListed ctx op args w
  branches : ∀ t ∈ targetsOf x, (t = pc + 1 ∧ x = .jump (pc + 1)) ∨ BranchListed ctx op args t
  calls : ∀ t ∈ callsOf x, EntryTarget ctx t

/-! ## Rules -/

section
variable {ctx : Context} {pc op : Nat} {args : List BeamArg}

/-- Every result of an optional computation has the property. -/
def Gives {α : Type} (o : Option α) (P : α → Prop) : Prop := ∀ a, o = some a → P a

theorem gives_none {α : Type} {P : α → Prop} : Gives none P := fun _ run => by cases run

theorem gives_some {α : Type} {P : α → Prop} {a : α} (holds : P a) : Gives (some a) P := fun b run => by
  cases run
  exact holds

theorem gives_bind {α β : Type} {P : β → Prop} {o : Option α} {f : α → Option β}
    (rest : ∀ a, o = some a → Gives (f a) P) : Gives (o.bind f) P := fun b run => by
  obtain ⟨a, first, second⟩ := Option.bind_eq_some_iff.mp run
  exact rest a first b second

theorem gives_or {α : Type} {P : α → Prop} {a b : Option α} (left : Gives a P) (right : Gives b P) :
    Gives (a <|> b) P := fun x run => by
  cases a with
  | none => exact right x run
  | some y => exact left x run

theorem no_member {P : Prop} {t : Nat} (member : t ∈ ([] : List Nat)) : P := absurd member List.not_mem_nil

/-- Follow a decoder down to its results. -/
macro "walk" : tactic => `(tactic| (
  (try dsimp only [Option.bind_eq_bind, Option.pure_def])
  repeat' (first
    | with_reducible exact gives_none
    | with_reducible refine gives_some ?_
    | with_reducible refine gives_bind fun _ _ => ?_
    | split)))

theorem lies_exec {prim : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (writes : ∀ w ∈ dsts, WriteListed ctx op args w) (branches : ∀ t, fail = some t → BranchListed ctx op args t) :
    Lies ctx pc op args (.exec prim srcs dsts fail) :=
  ⟨writes, fun t member => .inr (branches t (Option.mem_toList.mp member)), fun t member => no_member member⟩

theorem lies_plain {x : FullBeam.Instr} (targets : targetsOf x = []) (calls : callsOf x = [])
    (writes : ∀ w ∈ writesOf x, WriteListed ctx op args w) : Lies ctx pc op args x :=
  ⟨writes, fun t member => (by rw [targets] at member; cases member),
    fun t member => (by rw [calls] at member; cases member)⟩

theorem lies_next : Lies ctx pc op args (.jump (pc + 1)) :=
  ⟨fun w member => (no_member member), fun t member => .inl ⟨List.mem_singleton.mp member, rfl⟩,
    fun t member => (no_member member)⟩

theorem lies_to {x : FullBeam.Instr} {t : Nat} (writes : writesOf x = []) (calls : callsOf x = [])
    (targets : targetsOf x = [t]) (branch : BranchListed ctx op args t) : Lies ctx pc op args x :=
  ⟨fun w member => (by rw [writes] at member; cases member),
    fun u member => (by rw [targets] at member; obtain rfl := List.mem_singleton.mp member; exact .inr branch),
    fun t member => (by rw [calls] at member; cases member)⟩

theorem lies_callLocal {t : Nat} {srcs : List FullBeam.Src} {mode : CallMode}
    (writes : ∀ w ∈ mode.writes, WriteListed ctx op args w) (entry : EntryTarget ctx t) :
    Lies ctx pc op args (.callLocal t srcs mode) :=
  ⟨writes, fun t member => (no_member member), fun u member => (by
    obtain rfl := List.mem_singleton.mp member
    exact entry)⟩

theorem writes_nil : ∀ w ∈ ([] : List Nat), WriteListed ctx op args w := fun _ member => no_member member

theorem writes_low {ds : List Nat} (listed : ∀ w ∈ ds, w ∈ (effectTable op args.length).2.1) :
    ∀ w ∈ ds, WriteListed ctx op args w := fun w member => .low (listed w member)

theorem writes_one (i : Nat) {b : BeamArg} {d : Nat} (found : args[i]? = some b) (slot : slotOfArg b = some d)
    (listed : i ∈ (effectTable op args.length).1) : ∀ w ∈ [d], WriteListed ctx op args w := fun w member => by
  obtain rfl := List.mem_singleton.mp member
  exact .operand i b found slot listed

theorem writes_two (i j : Nat) {b c : BeamArg} {d e : Nat} (found : args[i]? = some b) (found' : args[j]? = some c)
    (slot : slotOfArg b = some d) (slot' : slotOfArg c = some e) (listed : i ∈ (effectTable op args.length).1)
    (listed' : j ∈ (effectTable op args.length).1) : ∀ w ∈ [d, e], WriteListed ctx op args w := fun w member => by
  rcases List.mem_cons.mp member with rfl | later
  · exact .operand i b found slot listed
  · obtain rfl := List.mem_singleton.mp later
    exact .operand j c found' slot' listed'

theorem pairs_odd {α : Type} : ∀ (l : List α) {fields : List (α × α)}, pairs l = some fields → ∀ p ∈ fields,
    ∃ m, m % 2 = 1 ∧ l[m]? = some p.2
  | [], fields, run, p, member => by
    simp only [pairs, Option.some.injEq] at run
    subst run
    cases member
  | [_], fields, run, p, member => by simp [pairs] at run
  | key :: value :: rest, fields, run, p, member => by
    simp only [pairs, Option.map_eq_some_iff] at run
    obtain ⟨tail, inner, rfl⟩ := run
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨1, rfl, rfl⟩
    · obtain ⟨m, odd, found⟩ := pairs_odd rest inner p later
      exact ⟨m + 2, by omega, by simpa using found⟩

theorem writes_pairs {l : alloc.vec.Vec BeamArg} {fields : List (BeamArg × BeamArg)} {ds : List Nat}
    (found : args[2]? = some (.List l)) (split : pairs l.val = some fields)
    (run : fields.mapM (register ∘ Prod.snd) = some ds) (same : op = 158 ∨ op = 188) :
    ∀ w ∈ ds, WriteListed ctx op args w := fun w member => by
  obtain ⟨p, inside, slot⟩ := mapM_mem run member
  obtain ⟨m, odd, inList⟩ := pairs_odd _ split p inside
  exact .pair same l found m p.2 odd inList slot

theorem register_of_yRegister {b : BeamArg} {w : Nat} (named : yRegister b = some w) : register b = some w := by
  cases b with
  | YReg r => exact named
  | _ => exact absurd named (by simp [yRegister])

theorem writes_inits {l : alloc.vec.Vec BeamArg} {ds : List Nat} (found : args[0]? = some (.List l))
    (run : l.val.mapM yRegister = some ds) (same : op = 172) : ∀ w ∈ ds, WriteListed ctx op args w :=
  fun w member => by
    obtain ⟨b, inside, slot⟩ := mapM_mem run member
    exact .init same l found b inside (register_of_yRegister slot)

theorem jump_of_fail {b : BeamArg} {f : Option Nat} {t : Nat} (goes : ctx.failTarget b = some f)
    (real : f = some t) : ctx.jumpTarget b = some t := by
  subst real
  cases b with
  | Label v =>
    simp only [Context.failTarget] at goes
    simp only [Context.jumpTarget]
    split at goes
    · cases goes
    · rename_i nonzero
      rw [if_neg nonzero]
      obtain ⟨u, found, same⟩ := Option.map_eq_some_iff.mp goes
      cases same
      exact found
  | _ => simp [Context.failTarget] at goes

theorem branches_none : ∀ t, (none : Option Nat) = some t → BranchListed ctx op args t := fun _ same => by cases same

/-- `no_fail` and `resume` leave no failure target. -/
theorem branches_absent {f : Option Nat} (absent : (some none : Option (Option Nat)) = some f) :
    ∀ t, f = some t → BranchListed ctx op args t := fun _ real => by
  rw [← Option.some.inj absent] at real
  cases real

theorem branches_fail {b : BeamArg} {f : Option Nat} (found : args[0]? = some b) (goes : ctx.failTarget b = some f)
    (listed : 0 ∈ (effectTable op args.length).2.2 ∨ op = 158 ∨ op = 188 ∨ op = 182) :
    ∀ t, f = some t → BranchListed ctx op args t := fun _ real => ⟨b, found, jump_of_fail goes real, listed⟩

theorem branches_jump {b : BeamArg} {u : Nat} (found : args[0]? = some b) (goes : ctx.jumpTarget b = some u)
    (listed : 0 ∈ (effectTable op args.length).2.2 ∨ op = 158 ∨ op = 188 ∨ op = 182) :
    ∀ t, some u = some t → BranchListed ctx op args t := fun _ real => by
  cases real
  exact ⟨b, found, goes, listed⟩

theorem branches_real {b : BeamArg} {f : Option Nat} (found : args[0]? = some b)
    (goes : (ctx.jumpTarget b).map some = some f)
    (listed : 0 ∈ (effectTable op args.length).2.2 ∨ op = 158 ∨ op = 188 ∨ op = 182) :
    ∀ t, f = some t → BranchListed ctx op args t := fun t real => by
  obtain ⟨u, target, same⟩ := Option.map_eq_some_iff.mp goes
  rw [real] at same
  cases same
  exact ⟨b, found, target, listed⟩

theorem comparison_listed {kind : Comparison} (run : comparison op = some kind) (n : Nat) :
    0 ∈ (effectTable op n).2.2 := by
  unfold comparison at run
  split at run
  all_goals first
    | (cases run; done)
    | exact List.mem_cons_self

theorem floatOp_listed {kind : FloatOp} (run : floatOp op = some kind) (n : Nat) :
    3 ∈ (effectTable op n).1 := by
  unfold floatOp at run
  split at run
  all_goals first
    | (cases run; done)
    | exact List.mem_cons_self

/-- A position is in the table of a known opcode. -/
macro "in_table" : tactic => `(tactic| first
  | exact List.mem_cons_self
  | exact List.mem_cons_of_mem _ List.mem_cons_self
  | exact Or.inl List.mem_cons_self
  | exact Or.inr (Or.inl rfl)
  | exact Or.inr (Or.inr (Or.inl rfl))
  | exact Or.inl (comparison_listed (by assumption) _)
  | exact floatOp_listed (by assumption) _
  | (simp [effectTable]; done))

macro "write_at" i:num : tactic => `(tactic| exact writes_one $i rfl
  (by first | exact slot_register (by assumption) | exact slot_float (by assumption)) (by in_table))

/-- Every destination comes from a listed operand. -/
macro "writes_listed" : tactic => `(tactic| first
  | exact writes_nil
  | write_at 0 | write_at 1 | write_at 2 | write_at 3 | write_at 4 | write_at 5 | write_at 6 | write_at 7
  | exact writes_low fun _ member => member
  | (refine writes_low ?_; simp [effectTable, writesOf, CallMode.writes]; done)
  | exact writes_pairs rfl (by assumption) (by assumption) (by simp)
  | exact writes_inits rfl (by assumption) rfl)

macro "branches_listed" : tactic => `(tactic| first
  | exact branches_none
  | exact branches_absent (by assumption)
  | exact branches_fail rfl (by assumption) (by in_table)
  | exact branches_jump rfl (by assumption) (by in_table)
  | exact branches_real rfl (by assumption) (by in_table))

/-- Close the goal of one decoded instruction. -/
macro "lies" : tactic => `(tactic| (
  (try subst_vars)
  first
    | exact lies_next
    | (refine lies_exec ?_ ?_
       · writes_listed
       · branches_listed)
    | exact lies_to rfl rfl rfl ⟨_, rfl, by assumption, by in_table⟩
    | (refine lies_callLocal ?_ (by assumption)
       writes_listed)
    | (refine lies_plain rfl rfl ?_
       writes_listed)
    | (refine lies_exec ?_ ?_
       · writes_listed
       · branches_listed)))

/-! ## The helpers of the front end -/

theorem entry_of {index t : Nat} {info : BeamInstr} {D : Prop} (found : ctx.module.code.val[index - 1]? = some info)
    (inside : ¬ index = 0) (is : ¬ (info.opcode.val ≠ 2 ∨ D)) (at' : ctx.offsets[index]? = some t) :
    EntryTarget ctx t :=
  ⟨index, info, inside, found, Classical.byContradiction fun other => is (.inl other), at'⟩

theorem gives_callLocal {arity : U64} {target : BeamArg} {mode : CallMode} {P : FullBeam.Instr → Prop}
    (holds : ∀ t srcs, EntryTarget ctx t → P (.callLocal t srcs mode)) :
    Gives (callLocal ctx arity target mode) P := by
  unfold callLocal
  walk
  all_goals exact holds _ _ (entry_of (by assumption) (by assumption) (by assumption) (by assumption))

theorem gives_callExt {arity index : U64} {mode : CallMode} {P : FullBeam.Instr → Prop}
    (holds : ∀ m f srcs, P (.callExt m f srcs mode)) : Gives (callExt ctx arity index mode) P := by
  unfold callExt
  walk
  all_goals exact holds _ _ _

theorem gives_nifStart {P : FullBeam.Instr → Prop} (holds : ∀ m f srcs, P (.nifStart m f srcs)) :
    Gives (lowerNifStart ctx pc) P := by
  unfold lowerNifStart
  walk
  all_goals exact holds _ _ _

theorem gives_bif {fail : Option Nat} {i : U64} {operands : List BeamArg} {dst : BeamArg}
    {P : FullBeam.Instr → Prop} (holds : ∀ prim srcs d, register dst = some d → P (.exec prim srcs [d] fail)) :
    Gives (lowerBif ctx fail i operands dst) P := by
  unfold lowerBif
  walk
  all_goals exact holds _ _ _ (by assumption)

theorem gives_bif0 {i : U64} {dst : BeamArg} {P : FullBeam.Instr → Prop}
    (holds : ∀ prim d, register dst = some d → P (.exec prim [] [d] none)) : Gives (lowerBif0 ctx i dst) P := by
  unfold lowerBif0
  walk
  all_goals exact holds _ _ (by assumption)

theorem gives_typeTest {test : TypeTest} {fail : BeamArg} {operands : List BeamArg} {P : FullBeam.Instr → Prop}
    (holds : ∀ srcs t, ctx.jumpTarget fail = some t → P (.exec (.typeTest test) srcs [] (some t))) :
    Gives (typeTest ctx test fail operands) P := by
  unfold typeTest
  walk
  all_goals exact holds _ _ (by assumption)

/-- `walk`, with the helpers of the front end. -/
macro "walk_all" : tactic => `(tactic| (
  (try dsimp only [Option.bind_eq_bind, Option.pure_def])
  repeat' (first
    | with_reducible exact gives_none
    | with_reducible refine gives_some ?_
    | with_reducible refine gives_bind fun _ _ => ?_
    | with_reducible refine gives_typeTest fun _ _ _ => ?_
    | with_reducible refine gives_bif fun _ _ _ _ => ?_
    | with_reducible refine gives_bif0 fun _ _ _ => ?_
    | with_reducible refine gives_callLocal fun _ _ _ => ?_
    | with_reducible refine gives_callExt fun _ _ _ => ?_
    | with_reducible refine gives_nifStart fun _ _ _ => ?_
    | split)))

/-! ## The groups of the front end -/

theorem comparison_lies : Gives (lowerComparison ctx op args) (Lies ctx pc op args) := by
  unfold lowerComparison
  walk_all
  all_goals lies

theorem bits_lies : Gives (lowerBits ctx op args) (Lies ctx pc op args) := by
  unfold lowerBits
  walk_all
  all_goals lies

theorem structured_lies : Gives (lowerStructured ctx op args) (Lies ctx pc op args) := by
  unfold lowerStructured
  walk_all
  all_goals lies

theorem float_lies : Gives (lowerFloat ctx op args) (Lies ctx pc op args) := by
  unfold lowerFloat
  walk_all
  all_goals lies

theorem bitsExtra_lies : Gives (lowerBitsExtra ctx op args) (Lies ctx pc op args) := by
  unfold lowerBitsExtra
  walk_all
  all_goals lies

theorem records_lies : Gives (lowerRecords ctx op args) (Lies ctx pc op args) := by
  unfold lowerRecords
  walk_all
  all_goals lies

theorem frame_lies : Gives (lowerFrameAndTypes ctx op args) (Lies ctx pc op args) := by
  unfold lowerFrameAndTypes
  walk_all
  all_goals lies

theorem single_lies : Gives (lowerSingle ctx pc op args) (Lies ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals first
    | with_reducible exact gives_or comparison_lies (gives_or bits_lies (gives_or structured_lies (gives_or float_lies
        (gives_or bitsExtra_lies (gives_or records_lies frame_lies)))))
    | (unfold inert
       walk_all
       all_goals lies)
    | (walk_all
       all_goals lies)

theorem command_lies {fail : Option Nat} {c : BsMatchCommand}
    (dests : ∀ b, commandDst c = some b → ∀ w, register b = some w → WriteListed ctx op args w)
    (branches : ∀ t, fail = some t → BranchListed ctx op args t) :
    Gives (lowerMatchCommand ctx fail c) (Lies ctx pc op args) := by
  have one : ∀ {b : BeamArg} {d : Nat}, commandDst c = some b → register b = some d →
      ∀ w ∈ [d], WriteListed ctx op args w := fun same slot w member => by
    obtain rfl := List.mem_singleton.mp member
    exact dests _ same _ slot
  cases c <;> unfold lowerMatchCommand <;> walk
  all_goals
    refine lies_exec ?_ ?_
    · first
        | exact writes_nil
        | exact one rfl (by assumption)
    · first
        | exact branches_none
        | exact branches

end

/-- **Every piece of a lowered instruction writes and branches as its operands say.** -/
theorem instruction_lies {ctx : Context} {pc : Nat} {ins : BeamInstr} {row : List FullBeam.Instr}
    (run : lowerInstruction ctx pc ins = some row) (i : Nat) (x : FullBeam.Instr) (found : row[i]? = some x) :
    Lies ctx (pc + i) ins.opcode.val ins.args.val x := by
  unfold lowerInstruction at run
  split at run
  · rename_i target op args
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨t, goes, rfl⟩ := run
    rw [op, args]
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      exact lies_exec writes_nil branches_none
    | 1, found =>
      obtain rfl := Option.some.inj found
      exact lies_to rfl rfl rfl ⟨target, rfl, goes, .inl List.mem_cons_self⟩
    | i + 2, found => simp at found
  · rename_i fail context list op args
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨f, goes, src, -, cmds, split, rest, restRun, rfl⟩ := run
    rw [op, args]
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      refine lies_exec (fun w member => ?_) branches_none
      exact .scratch rfl (List.mem_singleton.mp member)
    | i + 1, found =>
      have found : rest[i]? = some x := by simpa using found
      obtain ⟨c, member, one⟩ := mapM_mem restRun (List.mem_of_getElem? found)
      exact command_lies (fun b dst w slot => .command rfl list rfl cmds split c member b dst slot)
        (branches_fail rfl goes (.inr (.inr (.inr rfl)))) x one
  · obtain ⟨y, one, rfl⟩ := Option.map_eq_some_iff.mp run
    match i, found with
    | 0, found =>
      obtain rfl := Option.some.inj found
      exact single_lies y one
    | i + 1, found => simp at found

/-! ## The extended decoders -/

section
variable {ctx : Context} {ins : BeamInstr}

theorem guardKind_listed {kind : LiftGuard.TypeGuard × Nat} (run : decodeTypeGuardKind ins = some kind) (n : Nat) :
    0 ∈ (effectTable ins.opcode.val n).2.2 := by
  unfold decodeTypeGuardKind at run
  generalize ins.opcode.val = op at run ⊢
  split at run
  all_goals first
    | (cases run; done)
    | (subst_vars; exact List.mem_cons_self)

theorem guard_lies : Gives (decodeTypeGuard ctx ins)
    (fun g => BranchListed ctx ins.opcode.val ins.args.val g.failure) := by
  unfold decodeTypeGuard
  walk
  all_goals exact ⟨_, by assumption, jump_of_fail (by assumption) (by assumption),
    .inl (guardKind_listed (by assumption) _)⟩

theorem data_lies : Gives (decodeData ctx ins)
    (fun d => ∀ w ∈ d.writes, WriteListed ctx ins.opcode.val ins.args.val w) := by
  unfold decodeData
  generalize ins.opcode.val = op
  generalize ins.args.val = args
  walk
  all_goals
    (try subst_vars)
    first
      | write_at 2
      | exact writes_two 1 2 rfl rfl (slot_register (by assumption)) (slot_register (by assumption)) (by in_table)
          (by in_table)
      | exact writes_two 0 1 rfl rfl (slot_register (by assumption)) (slot_register (by assumption)) (by in_table)
          (by in_table)

/-- The points of a `select`: the second operand, and the labels at the odd positions of the list. -/
structure SelectListed (ctx : Context) (op : Nat) (args : List BeamArg) (x : SourceSelect) : Prop where
  opcode : op = 59 ∨ op = 60
  fallback : ∃ b, args[1]? = some b ∧ ctx.jumpTarget b = some x.fallback
  cases : ∃ l, args[2]? = some (.List l) ∧ ∀ p ∈ x.cases, ∃ m b, m % 2 = 1 ∧ l.val[m]? = some b ∧
    ctx.jumpTarget b = some p.2

theorem selectCases_odd : ∀ (l : List BeamArg) {cases : List (FullBeam.Src × Nat)}, selectCases ctx l = some cases →
    ∀ p ∈ cases, ∃ m b, m % 2 = 1 ∧ l[m]? = some b ∧ ctx.jumpTarget b = some p.2
  | [], cases, run, p, member => by
    simp only [selectCases, Option.some.injEq] at run
    subst run
    cases member
  | [_], cases, run, p, member => by
    simp only [selectCases, Option.some.injEq] at run
    subst run
    cases member
  | key :: label :: rest, cases, run, p, member => by
    simp only [selectCases, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨src, -, t, goes, tail, inner, rfl⟩ := run
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨1, label, rfl, rfl, goes⟩
    · obtain ⟨m, b, odd, found, goes⟩ := selectCases_odd rest inner p later
      exact ⟨m + 2, b, by omega, by simpa using found, goes⟩

theorem select_lies : Gives (decodeSelect ctx ins) (SelectListed ctx ins.opcode.val ins.args.val) := by
  intro x run
  unfold decodeSelect at run
  simp only [Option.bind_eq_bind, Option.pure_def] at run
  split at run
  all_goals first
    | (simp at run; done)
    | (have opcode : ins.opcode.val = 59 ∨ ins.opcode.val = 60 := by
         first | exact .inl (by assumption) | exact .inr (by assumption)
       simp only [Option.bind_some] at run
       split at run
       · rename_i value fail entries more args
         simp only [Option.bind_eq_some_iff, Option.some.injEq] at run
         obtain ⟨src, -, cases, caseRun, t, goes, rfl⟩ := run
         exact ⟨opcode, ⟨fail, by rw [args]; rfl, goes⟩, entries, by rw [args]; rfl, selectCases_odd _ caseRun⟩
       · cases run)

end

/-- What the operands say about an instruction of the source machine. -/
def SourceLies (ctx : Context) (pc op : Nat) (args : List BeamArg) : SourceInstruction → Prop
  | .reference x => Lies ctx pc op args x
  | .guard g => BranchListed ctx op args g.failure
  | .data d => ∀ w ∈ d.writes, WriteListed ctx op args w
  | .select x => SelectListed ctx op args x
  | .trim x => op = 136 ∧ x.count ≤ 1024 ∧ ∃ count remaining, args = [.Unsigned count, .Unsigned remaining] ∧
      x.count = count.val
  | .raise _ => op = 72 ∨ op = 73 ∨ op = 74 ∨ op = 180
  | .missingClosure | .tailClosure _ _ => False

theorem trim_lies {ins : BeamInstr} {x : LiftGuard.SourceTrim} (run : decodeTrim ins = some x) :
    ins.opcode.val = 136 ∧ x.count ≤ 1024 ∧ ∃ count remaining, ins.args.val = [.Unsigned count, .Unsigned remaining] ∧
      x.count = count.val := by
  unfold decodeTrim at run
  split at run
  · rename_i count remaining op args
    split at run
    · rename_i few
      cases run
      exact ⟨op, by show count.val ≤ 1024; omega, count, remaining, args, rfl⟩
    · cases run
  · cases run

theorem raise_lies {ctx : Context} {ins : BeamInstr} {x : LiftGuard.SourceRaise} (run : decodeRaise ctx ins = some x) :
    ins.opcode.val = 72 ∨ ins.opcode.val = 73 ∨ ins.opcode.val = 74 ∨ ins.opcode.val = 180 := by
  unfold decodeRaise at run
  generalize ins.opcode.val = op at run ⊢
  dsimp only at run
  split at run
  all_goals first
    | (cases run; done)
    | (subst_vars; simp; done)

/-- **Every piece of a decoded source instruction writes and branches as its operands say.** -/
theorem lowerSource_lies {ctx : Context} {pc : Nat} {ins : BeamInstr} {row : List SourceInstruction}
    (run : lowerSource ctx pc ins = some row) (i : Nat) (x : SourceInstruction) (found : row[i]? = some x) :
    SourceLies ctx (pc + i) ins.opcode.val ins.args.val x := by
  have sole : ∀ {y : SourceInstruction}, [y][i]? = some x → x = y := fun {y} found =>
    List.mem_singleton.mp (List.mem_of_getElem? found)
  unfold lowerSource at run
  split at run
  · rename_i pieces lowered
    cases run
    rw [List.getElem?_map] at found
    obtain ⟨y, inner, rfl⟩ := Option.map_eq_some_iff.mp found
    exact instruction_lies lowered i y inner
  · split at run
    · rename_i g decoded
      cases run
      obtain rfl := sole found
      exact guard_lies g decoded
    · split at run
      · rename_i d decoded
        cases run
        obtain rfl := sole found
        exact data_lies d decoded
      · split at run
        · rename_i s decoded
          cases run
          obtain rfl := sole found
          exact select_lies s decoded
        · split at run
          · rename_i r decoded
            cases run
            obtain rfl := sole found
            exact raise_lies decoded
          · obtain ⟨t, decoded, rfl⟩ := Option.map_eq_some_iff.mp run
            obtain rfl := sole found
            exact trim_lies decoded

end BeamcProofs.Sim.BeamToSsa.LiftSourceWrites
