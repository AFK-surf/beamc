import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopGeneric

/-! # Which opcodes start with a `receive` instruction

`received_lowering`: in the reference front end, a lowering that starts with an instruction of the family `receive` is
that of `loop_rec_end` (24), or is that one instruction and comes from the one opcode `ReceiveOrigin` names. The walk is
that of `LiftOpcodeOrigin`, with a table for this family alone.
-/

namespace BeamcProofs.Top.LiftReceiveOrigin

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs

set_option maxHeartbeats 2000000

/-- The opcode a `receive` primitive comes from where the lowering is one instruction (`recvNext` never is); `True` for
every other primitive. -/
def PrimOrigin (op : Nat) : Prim → Prop
  | .send => op = 20
  | .removeMessage => op = 21
  | .recvTimeout => op = 22
  | .loopRec => op = 23
  | .recvNext => False
  | .recvMarkerBind => op = 173
  | .recvMarkerClear => op = 174
  | .recvMarkerReserve => op = 175
  | .recvMarkerUse => op = 176
  | _ => True

/-- The opcode a `receive` instruction comes from. -/
def ReceiveOrigin (op : Nat) : FullBeam.Instr → Prop
  | .exec p _ _ _ => PrimOrigin op p
  | .wait _ => op = 25
  | .waitTimeout _ _ => op = 26
  | _ => True

/-- Every instruction a lowering yields has its `ReceiveOrigin`. -/
def Traced (op : Nat) (o : Option FullBeam.Instr) : Prop := ∀ i, o = some i → ReceiveOrigin op i

theorem traced_none {op : Nat} : Traced op none := fun _ h => by cases h

theorem traced_some {op : Nat} {i : FullBeam.Instr} (h : ReceiveOrigin op i) : Traced op (some i) := fun j e => by
  obtain rfl := Option.some.inj e
  exact h

theorem traced_pure {op : Nat} {i : FullBeam.Instr} (h : ReceiveOrigin op i) : Traced op (pure i) := traced_some h

theorem traced_bind {op : Nat} {α : Type} {o : Option α} {f : α → Option FullBeam.Instr}
    (h : ∀ a, Traced op (f a)) : Traced op (o >>= f) := fun i e => by
  obtain ⟨a, _, e⟩ := Option.bind_eq_some_iff.mp e
  exact h a i e

theorem traced_orElse {op : Nat} {a b : Option FullBeam.Instr} (ha : Traced op a) (hb : Traced op b) :
    Traced op (a <|> b) := fun i e => by
  cases a with
  | none => exact hb i (by simpa using e)
  | some x => exact ha i (by simpa using e)

open private arguments arithmetic callExt callLocal lowerBits lowerStructured typeTest lowerFrameAndTypes
  floatOp lowerFloat lowerBitsExtra lowerRecords comparison lowerComparison lowerNifStart lowerSingle
  from BeamcProofs.Frontend.DecodeInstructions

/-- The origin of a known instruction under a known opcode. -/
local macro "origin_leaf" : tactic => `(tactic| first | exact trivial | exact rfl)

/-- One walk through a lowering. -/
local macro "trace" : tactic => `(tactic|
  repeat' first
    | exact traced_none
    | (refine traced_pure ?_; origin_leaf; done)
    | (refine traced_some ?_; origin_leaf; done)
    | (refine traced_bind fun _ => ?_)
    | (refine traced_pure ?_; show PrimOrigin _ (if _ then _ else _); split <;> exact trivial)
    | split
    | (dsimp only))

theorem traced_typeTest (op : Nat) (ctx : Frontend.Context) (test : TypeTest) (fail : beam.BeamArg)
    (args : List beam.BeamArg) : Traced op (typeTest ctx test fail args) := by
  unfold typeTest
  exact traced_bind fun _ => traced_bind fun _ => traced_pure trivial

theorem arithmetic_origin {op : Nat} {m f : String} {p : Prim} (h : arithmetic m f = some p) : PrimOrigin op p := by
  unfold arithmetic at h
  split at h
  · cases h
  · split at h <;> first | (cases h; exact trivial) | cases h

theorem traced_lowerBif (op : Nat) (ctx : Frontend.Context) (fail : Option Nat) (i : U64)
    (args : List beam.BeamArg) (dst : beam.BeamArg) : Traced op (Frontend.lowerBif ctx fail i args dst) := by
  unfold Frontend.lowerBif
  refine traced_bind fun e => ?_
  obtain ⟨modAtom, funAtom, arity⟩ := e
  dsimp only
  split
  · exact traced_none
  refine traced_bind fun modName => traced_bind fun funName => traced_bind fun srcs =>
    traced_bind fun d => traced_pure ?_
  show PrimOrigin op _
  split
  · cases h : arithmetic modName funName with
    | none => exact trivial
    | some p => exact arithmetic_origin h
  · split <;> exact trivial

theorem traced_lowerBif0 (op : Nat) (ctx : Frontend.Context) (i : U64) (dst : beam.BeamArg) :
    Traced op (Frontend.lowerBif0 ctx i dst) := by
  unfold Frontend.lowerBif0
  trace

theorem traced_callExt (op : Nat) (ctx : Frontend.Context) (a i : U64) (mode : CallMode) :
    Traced op (callExt ctx a i mode) := by
  unfold callExt
  trace

theorem traced_callLocal (op : Nat) (ctx : Frontend.Context) (a : U64) (t : beam.BeamArg) (mode : CallMode) :
    Traced op (callLocal ctx a t mode) := by
  unfold callLocal
  trace

theorem traced_lowerNifStart (op : Nat) (ctx : Frontend.Context) (pc : Nat) : Traced op (lowerNifStart ctx pc) := by
  unfold lowerNifStart
  trace

theorem traced_lowerComparison (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerComparison ctx op args) := by
  unfold lowerComparison
  trace

theorem traced_lowerBits (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerBits ctx op args) := by
  unfold lowerBits
  trace

theorem createExternal_origin (op : Nat) (ctx : Frontend.Context) (m n : Nat) (keys : List Nat) :
    PrimOrigin op (ctx.createExternal m n keys) := by
  unfold Frontend.Context.createExternal
  split <;> exact trivial

theorem traced_lowerStructured (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerStructured ctx op args) := by
  unfold lowerStructured
  repeat' first
    | exact traced_none
    | (refine traced_pure ?_; origin_leaf)
    | exact traced_pure (createExternal_origin _ ctx _ _ _)
    | (refine traced_bind fun _ => ?_)
    | split

theorem traced_lowerBitsExtra (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerBitsExtra ctx op args) := by
  unfold lowerBitsExtra
  dsimp only
  trace

theorem traced_lowerRecords (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerRecords ctx op args) := by
  unfold lowerRecords
  trace

theorem traced_lowerFrameAndTypes (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerFrameAndTypes ctx op args) := by
  unfold lowerFrameAndTypes
  repeat' first
    | exact traced_none
    | exact traced_typeTest _ _ _ _ _
    | (refine traced_pure ?_; origin_leaf)
    | (refine traced_bind fun _ => ?_)
    | split

theorem traced_lowerFloat (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerFloat ctx op args) := by
  unfold lowerFloat
  trace

theorem traced_lowerSingle (ctx : Frontend.Context) (pc op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerSingle ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals
    repeat' first
      | exact traced_none
      | exact traced_lowerBif _ _ _ _ _ _
      | exact traced_lowerBif0 _ _ _ _
      | exact traced_callExt _ _ _ _ _
      | exact traced_callLocal _ _ _ _ _
      | exact traced_lowerNifStart _ _ _
      | exact traced_orElse (traced_lowerComparison _ _ _) (traced_orElse (traced_lowerBits _ _ _)
          (traced_orElse (traced_lowerStructured _ _ _) (traced_orElse (traced_lowerFloat _ _ _)
            (traced_orElse (traced_lowerBitsExtra _ _ _) (traced_orElse (traced_lowerRecords _ _ _)
              (traced_lowerFrameAndTypes _ _ _))))))
      | (refine traced_pure ?_; origin_leaf)
      | (refine traced_bind fun _ => ?_)
      | split

/-- **How an instruction of the family `receive` lowers.** -/
theorem received_lowering {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    {first : FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some (first :: l))
    (family : LiftHopGeneric.instrFamily (.reference first) = .receive) :
    (ins.opcode.val = 24 ∧ first = .exec .recvNext [] [] ∧ ∃ label target, ins.args.val = [label] ∧
      ctx.jumpTarget label = some target ∧ l = [.jump target]) ∨
      (ReceiveOrigin ins.opcode.val first ∧ l = [] ∧ lowerSingle ctx pc ins.opcode.val ins.args.val = some first) := by
  unfold Frontend.lowerInstruction at low
  split at low
  · rename_i label is args
    obtain ⟨target, at_, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj low)
    exact .inl ⟨is, rfl, label, target, args, at_, rfl⟩
  · exfalso
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨rfl, _⟩ := List.cons.inj (Option.some.inj low)
    cases family
  · obtain ⟨i, single, same⟩ := Option.map_eq_some_iff.mp low
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact .inr ⟨traced_lowerSingle ctx pc _ _ i single, rfl, single⟩

end BeamcProofs.Top.LiftReceiveOrigin
