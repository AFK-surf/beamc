import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopGeneric

/-! # Which opcodes start with a primitive of a G4 group

`lowered_origin`: in the reference front end, a lowering that starts with a primitive of the families `arith`,
`binary`, `map` or `record` comes from the opcodes `Origin` names, and some primitives of those families (the
optimizer's) start none. So a condition on those opcodes' operands is a condition on the bytecode, not on
placements. One walk over the front end serves them all.
-/

namespace BeamcProofs.Top.LiftOpcodeOrigin

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs

set_option maxHeartbeats 2000000

/-- The opcodes a primitive can come from: `False` for a primitive no lowering starts with, `True` for the
primitives no caller asks about. -/
def Origin (op : Nat) : Prim → Prop
  | .floatBox | .floatLoad | .floatFromTerm | .floatNegate | .floatArith _ => 96 ≤ op ∧ op ≤ 102
  | .putRecord .. | .updateRecord .. | .getRecordElements .. | .getRecordField .. | .updateNativeRecord ..
  | .createRecord .. | .createRecordPending .. => op = 181 ∨ op = 188 ∨ op = 189 ∨ op = 191
  | .bsGetUtf .. | .bsGetFloat .. => op = 118 ∨ (138 ≤ op ∧ op ≤ 143)
  | .tupleSet .. => op = 67
  | .move => op = 17 ∨ op = 64 ∨ op = 133 ∨ op = 182
  | .add | .sub | .mul => op = 11 ∨ op = 125
  | .makeTuple => op = 164
  | .tupleGet .. => op = 66
  | .consHead => op = 162
  | .consTail => op = 163
  | .requireExact => op = 43
  | .requireComparison .. => (39 ≤ op ∧ op ≤ 42) ∨ op = 44
  | .typeTest .. => (45 ≤ op ∧ op ≤ 47) ∨ (49 ≤ op ∧ op ≤ 51) ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 115 ∨ op = 129 ∨ op = 159 ∨ op = 186 ∨ op = 187 ∨ op = 190
  | .bsStartMatch => op = 166 ∨ op = 170
  | .bsStartMatchNoFail => op = 170
  | .bsGetInteger .. => op = 117
  | .bsGetBinary .. | .bsGetBinaryAll .. => op = 119
  | .bsSkip .. => op = 120
  | .bsEnsure .. => op = 121 ∨ op = 131
  | .bsMatchBits .. => op = 132
  | .bsGetTail => op = 165
  | .bsGetPosition => op = 167
  | .bsSetPosition => op = 168
  | .bsCreateBin .. => op = 177
  | .callSizeBif .. => op = 10 ∨ op = 124
  | .callBif .. => op ∈ [10, 11, 124, 125, 152, 185]
  | .callTotalBif .. => op = 9
  | .gcSafepoint .. => op = 13 ∨ op = 16
  | .nilFill .. => op = 172
  | .makeFun .. => op = 171
  | .putMapAssoc => op = 154
  | .putMapExact => op = 155
  | .hasMapFields => op = 156 ∨ op = 157
  | .getMapElements => op = 158
  | .reRaise => op = 108
  | .buildStacktrace => op = 160
  | .rawRaise => op = 161
  | .discard | .intDiv .. | .intRem .. | .isFloat .. | .boxI64 | .unboxI64 | .floatUnbox | .checkedI64 ..
  | .wrapI64 .. | .cmpI64Lt | .cmpI64Eq | .cmpI64LtTerm | .cmpI64EqTerm | .fixnumChecked ..
  | .bsEnsureAtLeast .. | .bsTestTail .. => False
  | _ => True

/-- The opcodes whose lowering is a `jump`: `jump` itself and the bytecodes the reference machine steps over. -/
def jumpOpcodes : List Nat := [1, 3, 12, 18, 61, 149, 153, 183, 184]

/-- `Origin` of a reference instruction. -/
def InstrOrigin (op : Nat) : FullBeam.Instr → Prop
  | .exec p _ _ _ => Origin op p
  | .jump _ => op ∈ jumpOpcodes
  | .redsCheck _ => False
  | .ret _ => op = 19
  | .callLocal .. => op = 4 ∨ op = 5 ∨ op = 6
  | .callExt .. => op = 7 ∨ op = 8 ∨ op = 78
  | .callFun .. => op = 75 ∨ op = 178
  | .apply .. => op = 112 ∨ op = 113
  | .nifStart .. => op = 179
  | .raise .. => op = 2
  | .catchEnter .. => op = 62
  | .catchEnd _ => op = 63
  | .tryEnter .. => op = 104
  | .tryEnd _ => op = 105
  | .tryCase _ => op = 106
  | .tryCaseEnd _ => op = 107
  | _ => True

/-- Every instruction a lowering yields has its `Origin`. -/
def Traced (op : Nat) (o : Option FullBeam.Instr) : Prop := ∀ i, o = some i → InstrOrigin op i

theorem traced_none {op : Nat} : Traced op none := fun _ h => by cases h

theorem traced_some {op : Nat} {i : FullBeam.Instr} (h : InstrOrigin op i) : Traced op (some i) := fun j e => by
  obtain rfl := Option.some.inj e
  exact h

theorem traced_pure {op : Nat} {i : FullBeam.Instr} (h : InstrOrigin op i) : Traced op (pure i) := traced_some h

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
local macro "origin_leaf" : tactic => `(tactic|
  first
    | exact trivial
    | exact rfl
    | (simp only [InstrOrigin, Origin]; done)
    | (simp only [InstrOrigin, Origin]; omega)
    | (simp only [InstrOrigin, Origin]; decide)
    | (show _ ∈ jumpOpcodes; decide))

/-- One step through a lowering. -/
local macro "trace" : tactic => `(tactic|
  repeat' first
    | exact traced_none
    | (refine traced_pure ?_; origin_leaf; done)
    | (refine traced_some ?_; origin_leaf; done)
    | (refine traced_bind fun _ => ?_)
    | split
    | (dsimp only))

/-- `trace` for a lowering whose only instruction has the origin `origin`. -/
local macro "walk_to " origin:term : tactic => `(tactic|
  repeat' first
    | exact traced_none
    | exact traced_pure $origin
    | (refine traced_bind fun _ => ?_)
    | split
    | (dsimp only))

theorem traced_typeTest (op : Nat) (ctx : Frontend.Context) (test : TypeTest) (fail : beam.BeamArg)
    (args : List beam.BeamArg) (origin : Origin op (.typeTest test)) :
    Traced op (typeTest ctx test fail args) := by
  unfold typeTest
  exact traced_bind fun _ => traced_bind fun _ => traced_pure origin

theorem arithmetic_origin {op : Nat} {m f : String} {p : Prim} (two : op = 11 ∨ op = 125)
    (h : arithmetic m f = some p) : Origin op p := by
  unfold arithmetic at h
  split at h
  · cases h
  · split at h <;> first | (cases h; exact two) | cases h

theorem traced_lowerBif (op : Nat) (ctx : Frontend.Context) (fail : Option Nat) (i : U64)
    (args : List beam.BeamArg) (dst : beam.BeamArg) (one : args.length = 1 → op = 10 ∨ op = 124)
    (two : args.length = 2 → op = 11 ∨ op = 125) (call : op ∈ [10, 11, 124, 125, 152, 185]) :
    Traced op (Frontend.lowerBif ctx fail i args dst) := by
  unfold Frontend.lowerBif
  refine traced_bind fun e => ?_
  obtain ⟨modAtom, funAtom, arity⟩ := e
  dsimp only
  split
  · exact traced_none
  rename_i same
  have length : args.length = arity := Decidable.of_not_not same
  refine traced_bind fun modName => traced_bind fun funName => traced_bind fun srcs =>
    traced_bind fun d => traced_pure ?_
  show Origin op _
  split
  · rename_i isTwo
    cases h : arithmetic modName funName with
    | none => exact call
    | some p => exact arithmetic_origin (two (length.trans isTwo)) h
  · split
    · rename_i sized
      simp only [Bool.and_eq_true, decide_eq_true_eq] at sized
      exact one (length.trans sized.1.1)
    · exact call

theorem traced_lowerBif0 (ctx : Frontend.Context) (i : U64) (dst : beam.BeamArg) :
    Traced 9 (Frontend.lowerBif0 ctx i dst) := by
  unfold Frontend.lowerBif0
  trace

theorem traced_callExt (op : Nat) (ctx : Frontend.Context) (a i : U64) (mode : CallMode)
    (listed : op = 7 ∨ op = 8 ∨ op = 78) : Traced op (callExt ctx a i mode) := by
  unfold callExt
  walk_to listed

theorem traced_callLocal (op : Nat) (ctx : Frontend.Context) (a : U64) (t : beam.BeamArg) (mode : CallMode)
    (listed : op = 4 ∨ op = 5 ∨ op = 6) : Traced op (callLocal ctx a t mode) := by
  unfold callLocal
  walk_to listed

theorem traced_lowerNifStart (ctx : Frontend.Context) (pc : Nat) : Traced 179 (lowerNifStart ctx pc) := by
  unfold lowerNifStart
  trace

theorem comparison_range {op : Nat} {k : Comparison} (h : comparison op = some k) :
    (39 ≤ op ∧ op ≤ 42) ∨ op = 44 := by
  unfold comparison at h
  split at h <;> first | omega | cases h

theorem traced_lowerComparison (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerComparison ctx op args) := by
  unfold lowerComparison
  split
  · intro i e
    obtain ⟨k, kind, e⟩ := Option.bind_eq_some_iff.mp e
    have range := comparison_range kind
    have rest : Traced op (some i) := by
      rw [← e]
      exact traced_bind fun _ => traced_bind fun _ => traced_bind fun _ => traced_pure range
    exact rest i rfl
  · exact traced_none

theorem traced_lowerBits (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerBits ctx op args) := by
  unfold lowerBits
  trace

theorem createExternal_origin (ctx : Frontend.Context) (m n : Nat) (keys : List Nat) :
    Origin 189 (ctx.createExternal m n keys) := by
  unfold Frontend.Context.createExternal
  split <;> exact .inr (.inr (.inl rfl))

theorem traced_lowerStructured (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerStructured ctx op args) := by
  unfold lowerStructured
  repeat' first
    | exact traced_none
    | (refine traced_pure ?_; origin_leaf; done)
    | (refine traced_some ?_; origin_leaf; done)
    | exact traced_pure (createExternal_origin ctx _ _ _)
    | (refine traced_bind fun _ => ?_)
    | (refine traced_pure ?_; show Origin _ (if _ then _ else _)
       split <;> first | (exfalso; omega) | exact rfl | (simp only [Origin]; omega))
    | split
    | (dsimp only)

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
    | (refine traced_typeTest _ _ _ _ _ ?_; origin_leaf; done)
    | (refine traced_pure ?_; origin_leaf; done)
    | (refine traced_some ?_; origin_leaf; done)
    | (refine traced_bind fun _ => ?_)
    | split
    | (dsimp only)

theorem floatOp_range {op : Nat} {k : FloatOp} (h : floatOp op = some k) : 96 ≤ op ∧ op ≤ 102 := by
  unfold floatOp at h
  split at h <;> first | exact ⟨by decide, by decide⟩ | cases h

theorem traced_lowerFloat (ctx : Frontend.Context) (op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerFloat ctx op args) := by
  unfold lowerFloat
  split
  case h_4 =>
    intro i e
    obtain ⟨k, kind, e⟩ := Option.bind_eq_some_iff.mp e
    have range := floatOp_range kind
    have rest : Traced op (some i) := by
      rw [← e]
      split
      · exact traced_none
      · exact traced_bind fun _ => traced_bind fun _ => traced_bind fun _ => traced_pure range
    exact rest i rfl
  all_goals trace

theorem traced_lowerSingle (ctx : Frontend.Context) (pc op : Nat) (args : List beam.BeamArg) :
    Traced op (lowerSingle ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals
    repeat' first
      | exact traced_none
      | exact traced_lowerBif _ _ _ _ _ _ (by simp) (by simp) (by decide)
      | exact traced_lowerBif0 _ _ _
      | exact traced_callExt _ _ _ _ _ (by decide)
      | exact traced_callLocal _ _ _ _ _ (by decide)
      | exact traced_lowerNifStart _ _
      | exact traced_orElse (traced_lowerComparison _ _ _) (traced_orElse (traced_lowerBits _ _ _)
          (traced_orElse (traced_lowerStructured _ _ _) (traced_orElse (traced_lowerFloat _ _ _)
            (traced_orElse (traced_lowerBitsExtra _ _ _) (traced_orElse (traced_lowerRecords _ _ _)
              (traced_lowerFrameAndTypes _ _ _))))))
      | (refine traced_pure ?_; origin_leaf; done)
      | (refine traced_some ?_; origin_leaf; done)
      | (refine traced_bind fun _ => ?_)
      | split
      | (dsimp only)

/-- **The first instruction of a lowering has its `Origin`.** -/
theorem lowered_origin {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction ctx pc ins = some l) {first : FullBeam.Instr} (head : l.head? = some first) :
    InstrOrigin ins.opcode.val first := by
  unfold Frontend.lowerInstruction at low
  split at low
  · obtain ⟨target, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain rfl := Option.some.inj low
    obtain rfl := Option.some.inj head
    exact trivial
  · obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
    obtain rfl := Option.some.inj low
    obtain rfl := Option.some.inj head
    simp only [InstrOrigin, Origin]
    omega
  · obtain ⟨i, single, rfl⟩ := Option.map_eq_some_iff.mp low
    obtain rfl := Option.some.inj head
    exact traced_lowerSingle ctx pc _ _ i single

end BeamcProofs.Top.LiftOpcodeOrigin
