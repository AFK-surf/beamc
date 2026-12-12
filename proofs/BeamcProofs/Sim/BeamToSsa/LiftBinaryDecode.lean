import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! Decoding the `binary` family (G4): which bytecode instruction the reference front end lowered
to a binary source instruction (`bs*`, `callBitstringSize`).

`lowerSource ctx pc ins = some (.reference i :: rest)` with `i` a binary-family instruction
(`binaryReference`) fixes the opcode, the operand shape and the operand decoding (`Decoded`), and
the lowering is a single piece (`rest = []`): the multi-piece `bs_match` (182) starts with a
`move` (`lowerInstruction`), so its pieces are not reached from a placement's first piece (they
are G4-bsmatch's, through `PendingPieces`). -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftBinaryDecode

open Aeneas Aeneas.Std beamc_core beam
open Spec
open FullMachine hiding callLocal callExt
open BeamcProofs.Frontend
open private lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes callLocal callExt typeTest arithmetic bitsFlags atomName
  lowerBinSegments from BeamcProofs.Frontend.DecodeInstructions

/-- The binary-family primitives (`LiftHopGeneric.primFamily … = .binary`). -/
def binaryPrim : Prim → Bool
  | .bsStartMatch | .bsEnsure .. | .bsEnsureAtLeast .. | .bsTestTail .. | .bsGetInteger ..
  | .bsGetBinary .. | .bsGetPosition | .bsGetTail | .bsMatchBits .. | .bsSetPosition | .bsSkip ..
  | .bsCreateBin .. | .callBitstringSize .. | .bsGetUtf .. | .bsGetFloat .. | .bsGetBinaryAll .. =>
    true
  | _ => false

/-- The binary-family reference instructions. -/
def binaryReference : FullBeam.Instr → Bool
  | .exec op _ _ _ => binaryPrim op
  | _ => false

/-- The opcodes `lowerBits` decodes. -/
def bitsOp (op : Nat) : Bool :=
  op ∈ [166, 170, 117, 119, 120, 121, 131, 132, 165, 167, 168, 177]

/-- The opcodes `lowerBitsExtra` decodes to a binary instruction. -/
def bitsExtraOp (op : Nat) : Bool :=
  op ∈ [118, 138, 139, 140, 141, 142, 143]

/-- The bytecode instruction behind a binary-family reference instruction: the arm of the
reference front end that produced it. The operand decoding of each opcode is read off that arm
where a site needs it. -/
inductive Decoded (ctx : Context) : Nat → List BeamArg → FullBeam.Instr → Prop
  | bits {op : Nat} {args : List BeamArg} {i : FullBeam.Instr} :
      bitsOp op = true → lowerBits ctx op args = some i → Decoded ctx op args i
  | extra {op : Nat} {args : List BeamArg} {i : FullBeam.Instr} :
      bitsExtraOp op = true → lowerBitsExtra ctx op args = some i → Decoded ctx op args i
  /-- `bit_size` / `byte_size` through `bif1` (10) or `gc_bif1` (124). -/
  | bif {op pc : Nat} {args : List BeamArg} {i : FullBeam.Instr} :
      (op = 10 ∨ op = 124) → lowerSingle ctx pc op args = some i → Decoded ctx op args i

/-- No outcome of a lowering is a binary-family instruction. -/
def NoBinary (o : Option FullBeam.Instr) : Prop := ∀ i, o = some i → binaryReference i = false

theorem noBinary_none : NoBinary none := by
  intro i h
  cases h

theorem noBinary_some {i : FullBeam.Instr} (h : binaryReference i = false) : NoBinary (some i) := by
  intro j hj
  cases hj
  exact h

theorem noBinary_bind {α : Type} {x : Option α} {f : α → Option FullBeam.Instr}
    (h : ∀ a, NoBinary (f a)) : NoBinary (x >>= f) := by
  intro i hi
  cases x with
  | none => cases hi
  | some a => exact h a i hi

theorem noBinary_orElse {a b : Option FullBeam.Instr} (ha : NoBinary a) (hb : NoBinary b) :
    NoBinary (a <|> b) := by
  intro i hi
  cases a with
  | none => exact hb i hi
  | some x => exact ha i hi

theorem orElse_some {α : Type} {a b : Option α} {x : α} (h : (a <|> b) = some x) :
    a = some x ∨ (a = none ∧ b = some x) := by
  cases a with
  | none => exact .inr ⟨rfl, h⟩
  | some y => exact .inl h

theorem NoBinary.contra {o : Option FullBeam.Instr} {i : FullBeam.Instr} (n : NoBinary o)
    (h : o = some i) (tagged : binaryReference i = true) : False := by
  rw [n i h] at tagged
  cases tagged

theorem arithmetic_getD (modName funName : String) (modAtom funAtom : Nat) :
    binaryPrim ((arithmetic modName funName).getD (.callBif modAtom funAtom)) = false := by
  unfold arithmetic
  split
  · rfl
  · split <;> rfl

theorem createExternal_binaryPrim (ctx : Context) (modAtom nameAtom : Nat) (keys : List Nat) :
    binaryPrim (ctx.createExternal modAtom nameAtom keys) = false := by
  unfold Context.createExternal
  split <;> rfl

/-- Closes `NoBinary e` for an arm built from binds, matches, conditionals and non-binary
results. -/
macro "no_binary" : tactic => `(tactic| repeat (first
  | exact noBinary_none
  | (apply noBinary_some; rfl)
  | (apply noBinary_some; exact arithmetic_getD _ _ _ _)
  | (apply noBinary_some; exact createExternal_binaryPrim _ _ _ _)
  | (apply noBinary_bind; intro _)
  | (apply noBinary_orElse)
  | split
  | (dsimp only)))

/-- A BIF call that is not unary is never `callBitstringSize`. -/
theorem noBinary_lowerBif (ctx : Context) (fail : Option Nat) (i : U64) (args : List BeamArg)
    (dst : BeamArg) (arity : args.length ≠ 1) : NoBinary (lowerBif ctx fail i args dst) := by
  intro j h
  unfold lowerBif at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨modAtom, funAtom, n⟩, _, h⟩ := h
  split at h
  · cases h
  · rename_i same
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
    have : n ≠ 1 := fun one => arity (by simp_all)
    simp only [binaryReference]
    split
    · exact arithmetic_getD _ _ _ _
    · split
      · rename_i unary
        simp_all
      · rfl

theorem noBinary_callLocal (ctx : Context) (arity : U64) (targetArg : BeamArg) (mode : CallMode) :
    NoBinary (callLocal ctx arity targetArg mode) := by
  unfold callLocal
  no_binary

theorem noBinary_callExt (ctx : Context) (arity index : U64) (mode : CallMode) :
    NoBinary (callExt ctx arity index mode) := by
  unfold callExt
  no_binary

theorem noBinary_typeTest (ctx : Context) (test : TypeTest) (fail : BeamArg) (args : List BeamArg) :
    NoBinary (typeTest ctx test fail args) := by
  unfold typeTest
  no_binary

theorem noBinary_comparison (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoBinary (lowerComparison ctx op args) := by
  unfold lowerComparison
  no_binary

theorem noBinary_structured (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoBinary (lowerStructured ctx op args) := by
  unfold lowerStructured
  no_binary

theorem noBinary_float (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoBinary (lowerFloat ctx op args) := by
  unfold lowerFloat
  no_binary

theorem noBinary_records (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoBinary (lowerRecords ctx op args) := by
  unfold lowerRecords
  no_binary

theorem noBinary_frameAndTypes (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoBinary (lowerFrameAndTypes ctx op args) := by
  unfold lowerFrameAndTypes
  repeat (first
    | exact noBinary_typeTest _ _ _ _
    | exact noBinary_none
    | (apply noBinary_some; rfl)
    | (apply noBinary_bind; intro _)
    | split
    | (dsimp only))

/-- `lowerBits` decodes only its opcodes. -/
theorem lowerBits_op {ctx : Context} {op : Nat} {args : List BeamArg} {i : FullBeam.Instr}
    (h : lowerBits ctx op args = some i) : bitsOp op = true := by
  unfold lowerBits at h
  split at h <;> first | rfl | cases h

/-- Outside its binary opcodes, `lowerBitsExtra` produces no binary instruction. -/
theorem noBinary_bitsExtra (ctx : Context) (op : Nat) (args : List BeamArg)
    (other : bitsExtraOp op = false) : NoBinary (lowerBitsExtra ctx op args) := by
  unfold lowerBitsExtra
  split
  all_goals first
    | (exfalso; simp_all [bitsExtraOp]; done)
    | no_binary

/-- A binary-family instruction from the single-instruction lowering is decoded. -/
theorem lowerSingle_decoded {ctx : Context} {pc op : Nat} {args : List BeamArg} {i : FullBeam.Instr}
    (h : lowerSingle ctx pc op args = some i) (tagged : binaryReference i = true) :
    Decoded ctx op args i := by
  by_cases isBif : op = 10 ∨ op = 124
  · exact .bif isBif h
  have h10 : op ≠ 10 := fun e => isBif (.inl e)
  have h124 : op ≠ 124 := fun e => isBif (.inr e)
  unfold lowerSingle at h
  split at h
  all_goals first
    | (exfalso; first | contradiction | omega)
    | skip
  all_goals first
    | (rcases orElse_some h with hc | ⟨_, h⟩
       · exact (NoBinary.contra (noBinary_comparison _ _ _) hc tagged).elim
       rcases orElse_some h with hb | ⟨_, h⟩
       · exact .bits (lowerBits_op hb) hb
       rcases orElse_some h with hs | ⟨_, h⟩
       · exact (NoBinary.contra (noBinary_structured _ _ _) hs tagged).elim
       rcases orElse_some h with hf | ⟨_, h⟩
       · exact (NoBinary.contra (noBinary_float _ _ _) hf tagged).elim
       rcases orElse_some h with he | ⟨_, h⟩
       · by_cases extra : bitsExtraOp op = true
         · exact .extra extra he
         · exact (NoBinary.contra (noBinary_bitsExtra _ _ _ (by simpa using extra)) he tagged).elim
       rcases orElse_some h with hr | ⟨_, h⟩
       · exact (NoBinary.contra (noBinary_records _ _ _) hr tagged).elim
       · exact (NoBinary.contra (noBinary_frameAndTypes _ _ _) h tagged).elim)
    | (exact (NoBinary.contra (by
        repeat (first
          | exact noBinary_lowerBif _ _ _ _ _ (by simp)
          | exact noBinary_callLocal _ _ _ _
          | exact noBinary_callExt _ _ _ _
          | exact noBinary_none
          | (apply noBinary_some; rfl)
          | (apply noBinary_bind; intro _)
          | split
          | (dsimp only))) h tagged).elim)

/-- A binary-family instruction from the reference front end is decoded, and is the only piece. -/
theorem lowerInstruction_decoded {ctx : Context} {pc : Nat} {ins : BeamInstr} {i : FullBeam.Instr}
    {rest : List FullBeam.Instr} (h : lowerInstruction ctx pc ins = some (i :: rest))
    (tagged : binaryReference i = true) :
    Decoded ctx ins.opcode.val ins.args.val i ∧ rest = [] := by
  unfold lowerInstruction at h
  generalize ins.opcode.val = op at h ⊢
  generalize ins.args.val = args at h ⊢
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      List.cons.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    cases tagged
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      List.cons.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h
    cases tagged
  · simp only [Option.map_eq_some_iff, List.cons.injEq] at h
    obtain ⟨j, lowered, rfl, rfl⟩ := h
    exact ⟨lowerSingle_decoded lowered tagged, rfl⟩

/-- A binary-family reference piece of the source lowering is decoded, and is the only piece. -/
theorem lowerSource_decoded {ctx : Context} {pc : Nat} {ins : BeamInstr} {i : FullBeam.Instr}
    {rest : List LiftGuard.SourceInstruction}
    (h : LiftGuard.lowerSource ctx pc ins = some (.reference i :: rest))
    (tagged : binaryReference i = true) :
    Decoded ctx ins.opcode.val ins.args.val i ∧ rest = [] := by
  unfold LiftGuard.lowerSource at h
  split at h
  · rename_i instructions lowered
    cases instructions with
    | nil => cases h
    | cons j js =>
      simp only [List.map_cons, Option.some.injEq, List.cons.injEq,
        LiftGuard.SourceInstruction.reference.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨decoded, empty⟩ := lowerInstruction_decoded lowered tagged
      subst empty
      exact ⟨decoded, rfl⟩
  · repeat' split at h
    all_goals simp at h

end BeamcProofs.Sim.BeamToSsa.LiftBinaryDecode
