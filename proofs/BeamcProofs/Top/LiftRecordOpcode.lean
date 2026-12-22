import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopGeneric

/-! # Which opcodes start with a record primitive (G4 `record` family)

`record_opcode`: a lowering that starts with a primitive of the `record` family comes from
`update_record` 181, `get_record_elements` 188, `put_record` 189 or `get_record_field` 191. So a
condition on those opcodes' operands is a condition on the bytecode, not on placements.
-/

namespace BeamcProofs.Top.LiftRecordOpcode

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs

set_option maxHeartbeats 2000000

/-- The primitives of the `record` family. -/
def RecordPrim : Prim → Prop
  | .putRecord .. | .updateRecord .. | .getRecordElements .. | .getRecordField .. | .updateNativeRecord ..
  | .createRecord .. | .createRecordPending .. => True
  | _ => False

/-- A reference instruction that runs a record primitive. -/
def RecordInstr : FullBeam.Instr → Prop
  | .exec op _ _ _ => RecordPrim op
  | _ => False

/-- A lowering that never yields a record instruction. -/
def NoRecord (o : Option FullBeam.Instr) : Prop := ∀ i, o = some i → ¬ RecordInstr i

theorem noRecord_none : NoRecord none := fun _ h => by cases h

theorem noRecord_some {i : FullBeam.Instr} (h : ¬ RecordInstr i) : NoRecord (some i) := fun j e => by
  obtain rfl := Option.some.inj e
  exact h

theorem noRecord_pure {i : FullBeam.Instr} (h : ¬ RecordInstr i) : NoRecord (pure i) := noRecord_some h

theorem noRecord_bind {α : Type} {o : Option α} {f : α → Option FullBeam.Instr} (h : ∀ a, NoRecord (f a)) :
    NoRecord (o >>= f) := fun i e => by
  obtain ⟨a, _, e⟩ := Option.bind_eq_some_iff.mp e
  exact h a i e

theorem noRecord_orElse {a b : Option FullBeam.Instr} (ha : NoRecord a) (hb : NoRecord b) :
    NoRecord (a <|> b) := fun i e => by
  cases a with
  | none => exact hb i (by simpa using e)
  | some x => exact ha i (by simpa using e)

open private arguments arithmetic callExt callLocal inert lowerBits lowerStructured typeTest
  lowerFrameAndTypes noFail floatOp lowerFloat lowerBitsExtra lowerRecords lowerComparison lowerNifStart
  lowerSingle comparison from BeamcProofs.Frontend.DecodeInstructions

/-- One step through a lowering: every leaf is `none` or a known instruction that is no record. -/
local macro "no_record" : tactic => `(tactic|
  repeat' first
    | exact noRecord_none
    | exact noRecord_pure (fun h => h)
    | exact noRecord_some (fun h => h)
    | (refine noRecord_bind fun _ => ?_)
    | split
    | (dsimp only))

theorem noRecord_typeTest (ctx : Frontend.Context) (test : TypeTest) (fail : beam.BeamArg)
    (args : List beam.BeamArg) : NoRecord (typeTest ctx test fail args) := by
  unfold typeTest
  no_record

theorem arithmetic_noRecord {m f : String} {op : Prim} (h : arithmetic m f = some op) : ¬ RecordPrim op := by
  unfold arithmetic at h
  split at h
  · cases h
  · split at h <;> first | (cases h; exact fun h => h) | cases h

theorem noRecord_lowerBif (ctx : Frontend.Context) (fail : Option Nat) (i : U64) (args : List beam.BeamArg)
    (dst : beam.BeamArg) : NoRecord (Frontend.lowerBif ctx fail i args dst) := by
  unfold Frontend.lowerBif
  refine noRecord_bind fun e => ?_
  obtain ⟨modAtom, funAtom, arity⟩ := e
  dsimp only
  split
  · exact noRecord_none
  refine noRecord_bind fun modName => noRecord_bind fun funName => noRecord_bind fun srcs =>
    noRecord_bind fun d => noRecord_pure ?_
  show ¬ RecordPrim _
  split
  · cases h : arithmetic modName funName with
    | none => exact fun h => h
    | some op => exact arithmetic_noRecord h
  · split <;> exact fun h => h

theorem noRecord_callExt (ctx : Frontend.Context) (a i : U64) (mode : CallMode) : NoRecord (callExt ctx a i mode) := by
  unfold callExt
  no_record

theorem noRecord_callLocal (ctx : Frontend.Context) (a : U64) (t : beam.BeamArg) (mode : CallMode) :
    NoRecord (callLocal ctx a t mode) := by
  unfold callLocal
  no_record

theorem noRecord_lowerNifStart (ctx : Frontend.Context) (pc : Nat) : NoRecord (lowerNifStart ctx pc) := by
  unfold lowerNifStart
  no_record

theorem noRecord_lowerComparison (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    NoRecord (lowerComparison ctx op args) := by
  unfold lowerComparison
  no_record

theorem noRecord_lowerBits (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    NoRecord (lowerBits ctx op args) := by
  unfold lowerBits
  no_record

theorem noRecord_lowerStructured (ctx : Frontend.Context) {op : Nat} (args : List beam.BeamArg)
    (h : ¬ (op = 181 ∨ op = 188 ∨ op = 189 ∨ op = 191)) : NoRecord (lowerStructured ctx op args) := by
  unfold lowerStructured
  repeat' first
    | exact absurd (by decide) h
    | exact noRecord_none
    | exact noRecord_pure (fun h => h)
    | (refine noRecord_bind fun _ => ?_)
    | (refine noRecord_pure ?_; show ¬ RecordPrim (if _ then _ else _); split <;> exact fun h => h)
    | split
    | (dsimp only)

theorem noRecord_lowerBitsExtra (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    NoRecord (lowerBitsExtra ctx op args) := by
  unfold lowerBitsExtra
  dsimp only
  no_record

theorem noRecord_lowerRecords (ctx : Frontend.Context) {op : Nat} (args : List beam.BeamArg)
    (h : ¬ (op = 181 ∨ op = 188 ∨ op = 189 ∨ op = 191)) : NoRecord (lowerRecords ctx op args) := by
  unfold lowerRecords
  repeat' first
    | exact absurd (by decide) h
    | exact noRecord_none
    | exact noRecord_pure (fun h => h)
    | (refine noRecord_bind fun _ => ?_)
    | split
    | (dsimp only)

theorem noRecord_lowerFrameAndTypes (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    NoRecord (lowerFrameAndTypes ctx op args) := by
  unfold lowerFrameAndTypes
  repeat' first
    | exact noRecord_none
    | exact noRecord_typeTest _ _ _ _
    | exact noRecord_pure (fun h => h)
    | exact noRecord_some (fun h => h)
    | (refine noRecord_bind fun _ => ?_)
    | split
    | (dsimp only)

theorem noRecord_lowerFloat (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    NoRecord (lowerFloat ctx op args) := by
  unfold lowerFloat
  no_record

theorem noRecord_lowerSingle (ctx : Frontend.Context) (pc : Nat) {op : Nat} (args : List beam.BeamArg)
    (h : ¬ (op = 181 ∨ op = 188 ∨ op = 189 ∨ op = 191)) : NoRecord (lowerSingle ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals
    repeat' first
      | exact noRecord_none
      | exact noRecord_lowerBif _ _ _ _ _
      | exact noRecord_callExt _ _ _ _
      | exact noRecord_callLocal _ _ _ _
      | exact noRecord_lowerNifStart _ _
      | exact noRecord_orElse (noRecord_lowerComparison _ _ _) (noRecord_orElse (noRecord_lowerBits _ _ _)
          (noRecord_orElse (noRecord_lowerStructured _ _ h) (noRecord_orElse (noRecord_lowerFloat _ _ _)
            (noRecord_orElse (noRecord_lowerBitsExtra _ _ _) (noRecord_orElse (noRecord_lowerRecords _ _ h)
              (noRecord_lowerFrameAndTypes _ _ _))))))
      | exact noRecord_pure (fun h => h)
      | exact noRecord_some (fun h => h)
      | (refine noRecord_bind fun _ => ?_)
      | split
      | (dsimp only)

/-- **Only the opcodes 181, 188, 189 and 191 start with a record primitive.** -/
theorem record_opcode {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction ctx pc ins = some l) {first : FullBeam.Instr} (head : l.head? = some first)
    (record : RecordInstr first) :
    ins.opcode.val = 181 ∨ ins.opcode.val = 188 ∨ ins.opcode.val = 189 ∨ ins.opcode.val = 191 := by
  by_contra outside
  unfold Frontend.lowerInstruction at low
  split at low
  · obtain ⟨target, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain rfl := Option.some.inj low
    obtain rfl := Option.some.inj head
    exact record
  · obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain rfl := Option.some.inj low
    obtain rfl := Option.some.inj head
    exact record
  · obtain ⟨i, single, rfl⟩ := Option.map_eq_some_iff.mp low
    obtain rfl := Option.some.inj head
    exact noRecord_lowerSingle ctx pc _ outside i single record

/-- A record source instruction is the image of a lowered record instruction. -/
theorem image_record {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {f : FullBeam.Instr} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference f) instruction) (family : instrFamily instruction = .record) :
    RecordInstr f := by
  unfold SourceImage at image
  cases f with
  | exec op a w fl =>
    cases op
    case makeFun f =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
      | none =>
        rw [h] at image
        subst image
        cases family
      | some mapped =>
        rw [h] at image
        subst image
        cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
          Option.some.injEq] at h
        all_goals first
          | (subst h; cases family; done)
          | (obtain ⟨_, _, rfl⟩ := h; cases family)
    all_goals first
      | exact trivial
      | (exfalso; subst image; cases family)
  | callFun fn args mode =>
    exfalso
    simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
    subst image
    unfold LiftIndirect.foldInstruction at family
    split at family
    · split at family <;> cases family
    · cases family
  | _ => exfalso; subst image; cases family

end BeamcProofs.Top.LiftRecordOpcode
