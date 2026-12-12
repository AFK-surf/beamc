import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! Decoding the `try` family (G4): which bytecode instruction the reference front end lowered
to a `try`/`catch`/raise source instruction.

`lowerSource ctx pc ins = some (.reference i :: rest)` with `i` one of the try-family reference
instructions (`tryReference`) fixes the opcode, the operand shape and the operand decoding
(`Decoded`), and the lowering is a single piece (`rest = []`). Every other arm of the front end
produces no try-family instruction (`NoTry`). -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftTryDecode

open Aeneas Aeneas.Std beamc_core beam
open Spec
open FullMachine hiding callLocal callExt
open BeamcProofs.Frontend
open private lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra
  lowerRecords lowerFrameAndTypes callLocal callExt typeTest arithmetic
  from BeamcProofs.Frontend.DecodeInstructions

/-- The try-family primitives. -/
def tryPrim : Prim → Bool
  | .reRaise | .rawRaise | .buildStacktrace => true
  | _ => false

/-- The try-family reference instructions. -/
def tryReference : FullBeam.Instr → Bool
  | .tryEnter .. | .tryEnd _ | .tryCase _ | .tryCaseEnd _ | .catchEnter .. | .catchEnd _
  | .raise .. => true
  | .exec op _ _ _ => tryPrim op
  | _ => false

/-- The bytecode instruction behind a try-family reference instruction. -/
inductive Decoded (ctx : Context) : Nat → List BeamArg → FullBeam.Instr → Prop
  | tryEnter {a b : BeamArg} {slot target : Nat} :
      register a = some slot → ctx.jumpTarget b = some target →
      Decoded ctx 104 [a, b] (.tryEnter slot target)
  | catchEnter {a b : BeamArg} {slot target : Nat} :
      register a = some slot → ctx.jumpTarget b = some target →
      Decoded ctx 62 [a, b] (.catchEnter slot target)
  | tryEnd {a : BeamArg} {slot : Nat} : register a = some slot → Decoded ctx 105 [a] (.tryEnd slot)
  | catchEnd {a : BeamArg} {slot : Nat} : register a = some slot → Decoded ctx 63 [a] (.catchEnd slot)
  | tryCase {a : BeamArg} {slot : Nat} : register a = some slot → Decoded ctx 106 [a] (.tryCase slot)
  | tryCaseEnd {a : BeamArg} {src : FullBeam.Src} :
      ctx.src a = some src → Decoded ctx 107 [a] (.tryCaseEnd src)
  | reRaise {a b : BeamArg} {x y : FullBeam.Src} :
      ctx.src a = some x → ctx.src b = some y → Decoded ctx 108 [a, b] (.exec .reRaise [x, y] [])
  | buildStacktrace : Decoded ctx 160 [] (.exec .buildStacktrace [.reg 0] [0])
  | rawRaise : Decoded ctx 161 [] (.exec .rawRaise [.reg 0, .reg 1, .reg 2] [0])
  | funcInfo {m f : U32} {n : U64} :
      Decoded ctx 2 [.Atom m, .Atom f, .Unsigned n] (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))

/-- No outcome of the lowering is a try-family instruction. -/
def NoTry (o : Option FullBeam.Instr) : Prop := ∀ i, o = some i → tryReference i = false

theorem noTry_none : NoTry none := by
  intro i h
  cases h

theorem noTry_some {i : FullBeam.Instr} (h : tryReference i = false) : NoTry (some i) := by
  intro j hj
  cases hj
  exact h

theorem noTry_bind {α : Type} {x : Option α} {f : α → Option FullBeam.Instr}
    (h : ∀ a, NoTry (f a)) : NoTry (x >>= f) := by
  intro i hi
  cases x with
  | none => cases hi
  | some a => exact h a i hi

theorem noTry_orElse {a b : Option FullBeam.Instr} (ha : NoTry a) (hb : NoTry b) :
    NoTry (a <|> b) := by
  intro i hi
  cases a with
  | none => exact hb i hi
  | some x => exact ha i hi

theorem NoTry.contra {o : Option FullBeam.Instr} {i : FullBeam.Instr} (n : NoTry o) (h : o = some i)
    (tagged : tryReference i = true) : False := by
  rw [n i h] at tagged
  cases tagged

theorem arithmetic_getD (modName funName : String) (modAtom funAtom : Nat) :
    tryPrim ((arithmetic modName funName).getD (.callBif modAtom funAtom)) = false := by
  unfold arithmetic
  split
  · rfl
  · split <;> rfl

theorem createExternal_tryPrim (ctx : Context) (modAtom nameAtom : Nat) (keys : List Nat) :
    tryPrim (ctx.createExternal modAtom nameAtom keys) = false := by
  unfold Context.createExternal
  split <;> rfl

/-- Closes `NoTry e` for an arm built from binds, matches, conditionals and non-try results. -/
macro "no_try" : tactic => `(tactic| repeat (first
  | exact noTry_none
  | (apply noTry_some; rfl)
  | (apply noTry_some; exact arithmetic_getD _ _ _ _)
  | (apply noTry_some; exact createExternal_tryPrim _ _ _ _)
  | (apply noTry_bind; intro _)
  | (apply noTry_orElse)
  | split
  | (dsimp only)))

theorem noTry_lowerBif (ctx : Context) (fail : Option Nat) (i : U64) (args : List BeamArg)
    (dst : BeamArg) : NoTry (lowerBif ctx fail i args dst) := by
  unfold lowerBif
  no_try

theorem noTry_callLocal (ctx : Context) (arity : U64) (targetArg : BeamArg) (mode : CallMode) :
    NoTry (callLocal ctx arity targetArg mode) := by
  unfold callLocal
  no_try

theorem noTry_callExt (ctx : Context) (arity index : U64) (mode : CallMode) :
    NoTry (callExt ctx arity index mode) := by
  unfold callExt
  no_try

theorem noTry_typeTest (ctx : Context) (test : TypeTest) (fail : BeamArg) (args : List BeamArg) :
    NoTry (typeTest ctx test fail args) := by
  unfold typeTest
  no_try

theorem noTry_comparison (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoTry (lowerComparison ctx op args) := by
  unfold lowerComparison
  no_try

theorem noTry_bits (ctx : Context) (op : Nat) (args : List BeamArg) : NoTry (lowerBits ctx op args) := by
  unfold lowerBits
  no_try

theorem noTry_structured (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoTry (lowerStructured ctx op args) := by
  unfold lowerStructured
  no_try

theorem noTry_float (ctx : Context) (op : Nat) (args : List BeamArg) : NoTry (lowerFloat ctx op args) := by
  unfold lowerFloat
  no_try

theorem noTry_bitsExtra (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoTry (lowerBitsExtra ctx op args) := by
  unfold lowerBitsExtra
  no_try

theorem noTry_records (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoTry (lowerRecords ctx op args) := by
  unfold lowerRecords
  no_try

theorem noTry_frameAndTypes (ctx : Context) (op : Nat) (args : List BeamArg) :
    NoTry (lowerFrameAndTypes ctx op args) := by
  unfold lowerFrameAndTypes
  repeat (first
    | exact noTry_typeTest _ _ _ _
    | exact noTry_none
    | (apply noTry_some; rfl)
    | (apply noTry_bind; intro _)
    | split
    | (dsimp only))

/-- Outside the try-family opcodes, the single-instruction lowering produces no try instruction. -/
theorem noTry_other (ctx : Context) (pc op : Nat) (args : List BeamArg)
    (h2 : op ≠ 2) (h62 : op ≠ 62) (h63 : op ≠ 63) (h104 : op ≠ 104) (h105 : op ≠ 105)
    (h106 : op ≠ 106) (h107 : op ≠ 107) (h108 : op ≠ 108) (h160 : op ≠ 160) (h161 : op ≠ 161) :
    NoTry (lowerSingle ctx pc op args) := by
  unfold lowerSingle
  split
  all_goals first
    | (exfalso; first | contradiction | omega)
    | (repeat (first
        | exact noTry_lowerBif _ _ _ _ _
        | exact noTry_callLocal _ _ _ _
        | exact noTry_callExt _ _ _ _
        | exact noTry_none
        | (apply noTry_some; rfl)
        | (apply noTry_bind; intro _)
        | (apply noTry_orElse)
        | exact noTry_comparison _ _ _
        | exact noTry_bits _ _ _
        | exact noTry_structured _ _ _
        | exact noTry_float _ _ _
        | exact noTry_bitsExtra _ _ _
        | exact noTry_records _ _ _
        | exact noTry_frameAndTypes _ _ _
        | split
        | (dsimp only)))

/-- A try-family instruction from the single-instruction lowering is decoded. -/
theorem lowerSingle_decoded {ctx : Context} {pc op : Nat} {args : List BeamArg} {i : FullBeam.Instr}
    (h : lowerSingle ctx pc op args = some i) (tagged : tryReference i = true) :
    Decoded ctx op args i := by
  by_cases h2 : op = 2
  · subst h2
    simp only [lowerSingle] at h
    split at h
    · cases h
      exact .funcInfo
    all_goals cases h
  by_cases h62 : op = 62
  · subst h62
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨slot, hs, target, ht, rfl⟩ := h
      exact .catchEnter hs ht
    · cases h
  by_cases h63 : op = 63
  · subst h63
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨slot, hs, rfl⟩ := h
      exact .catchEnd hs
    · cases h
  by_cases h104 : op = 104
  · subst h104
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨slot, hs, target, ht, rfl⟩ := h
      exact .tryEnter hs ht
    · cases h
  by_cases h105 : op = 105
  · subst h105
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨slot, hs, rfl⟩ := h
      exact .tryEnd hs
    · cases h
  by_cases h106 : op = 106
  · subst h106
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨slot, hs, rfl⟩ := h
      exact .tryCase hs
    · cases h
  by_cases h107 : op = 107
  · subst h107
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨src, hs, rfl⟩ := h
      exact .tryCaseEnd hs
    · cases h
  by_cases h108 : op = 108
  · subst h108
    simp only [lowerSingle] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .reRaise hx hy
    · cases h
  by_cases h160 : op = 160
  · subst h160
    simp only [lowerSingle] at h
    split at h
    · cases h
      exact .buildStacktrace
    · cases h
  by_cases h161 : op = 161
  · subst h161
    simp only [lowerSingle] at h
    split at h
    · cases h
      exact .rawRaise
    · cases h
  exact (NoTry.contra (noTry_other ctx pc op args h2 h62 h63 h104 h105 h106 h107 h108 h160 h161) h
    tagged).elim

/-- A try-family instruction from the reference front end is decoded, and is the only piece. -/
theorem lowerInstruction_decoded {ctx : Context} {pc : Nat} {ins : BeamInstr} {i : FullBeam.Instr}
    {rest : List FullBeam.Instr} (h : lowerInstruction ctx pc ins = some (i :: rest))
    (tagged : tryReference i = true) :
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

/-- A try-family reference piece of the source lowering is decoded, and is the only piece. -/
theorem lowerSource_decoded {ctx : Context} {pc : Nat} {ins : BeamInstr} {i : FullBeam.Instr}
    {rest : List LiftGuard.SourceInstruction}
    (h : LiftGuard.lowerSource ctx pc ins = some (.reference i :: rest))
    (tagged : tryReference i = true) :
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


/-- A source raise piece comes from `decodeRaise`, which only fires on the fixed-raise opcodes. -/
theorem lowerSource_raise_opcode {ctx : Context} {pc : Nat} {ins : BeamInstr}
    {r : LiftGuard.SourceRaise} {rest : List LiftGuard.SourceInstruction}
    (h : LiftGuard.lowerSource ctx pc ins = some (.raise r :: rest)) :
    ins.opcode.val = 72 ∨ ins.opcode.val = 73 ∨ ins.opcode.val = 74 ∨ ins.opcode.val = 180 := by
  have found : ∃ x, LiftGuard.decodeRaise ctx ins = some x := by
    unfold LiftGuard.lowerSource at h
    split at h
    · rename_i l _
      exfalso
      cases l <;> simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · exact ⟨_, by assumption⟩
            · simp at h
  obtain ⟨x, hx⟩ := found
  unfold LiftGuard.decodeRaise at hx
  split at hx <;> simp_all

end BeamcProofs.Sim.BeamToSsa.LiftTryDecode
