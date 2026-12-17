import BeamcProofs.ScalarEval
import BeamcProofs.Sim.BeamToSsa.DecodeBridge
import BeamcProofs.Sim.SsaToMach.FullTrace
import BeamcProofs.Opt.FullPassSound.Licm.ProgramPass
import BeamcProofs.Opt.FullPassSound.Dce.ProgramPass
import BeamcProofs.Opt.FullPassSound.Fold.PrimitiveTransfer
import BeamcProofs.Opt.FullPassSound.Fold.BuiltinReturns
import BeamcProofs.Opt.FullPassSound.Fold.FactsLinkage
import BeamcProofs.Opt.FactsCheckSound
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullSsa FullMachine Extracted
open Frontend Sim.BeamToSsa

private def vector {α : Type} (values : List α) (size : values.length ≤ 4294967295 := by simp) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from values (by
    have limit := usize_max_ge
    rw [UScalar.max_USize_eq] at limit
    exact size.trans limit)

private def fixture (left right : I64) : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 25#u32
  fun_atom := 26#u32
  arity := 0#u16
  conv := .Boxed
  param_types := vector []
  ret_types := vector [.Term]
  val_types := vector [.Term, .Term, .Term]
  blocks := vector [{
    id := 0#u32
    params := vector []
    instrs := vector [.ConstSmall 1#u32 left, .ConstSmall 2#u32 right,
      .Add 0#u32 1#u32 2#u32 none]
    term := .Return (vector [0#u32])
  }]
}

private def atomNames : List String :=
  ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
    "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
    "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
    "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
    "fold_fixture", "sum", "erlang", "+"]

private def link : Linkage where
  names := atomNames
  builtin := fun m f a => m == 27 && f == 28 && a == 2

private def core (f : ssa.SsaFunction) : ssa.SsaProgram := {
  functions := vector [f] (by simp)
  atom_table := vector atomNames (by decide)
  exports := vector [(25#u32, 26#u32, 0#u32, 0#u32)]
  literals := vector []
  on_load := vector []
  records := vector []
}

private def facts : opt.facts.Facts := {
  vals := vector [vector [.Any, .Any, .Any]]
  rets := vector [vector [.Any]]
  exec := vector [⟨vector [1#u64]⟩]
  accepted := ⟨vector [0#u64]⟩
}

private def runtime : Runtime Unit := {
  atoms := ⟨0, 1⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  sliceReds := 1
  invokeBif := fun _ _ => (.returned .nil, ())
  send := fun _ _ _ message => (.returned message, ())
  wait := fun _ _ _ => (.blocked, ())
}

set_option maxRecDepth 4000 in
private def bytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB8#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x1E#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0xC0#u8, 0x66#u8, 0x6F#u8, 0x6C#u8, 0x64#u8, 0x5F#u8, 0x66#u8, 0x69#u8, 0x78#u8, 0x74#u8, 0x75#u8, 0x72#u8,
    0x65#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8, 0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8,
    0x10#u8, 0x2B#u8, 0x00#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x2A#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xB5#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x00#u8, 0x01#u8, 0x20#u8, 0x40#u8, 0x21#u8, 0x13#u8, 0x40#u8, 0x31#u8, 0x23#u8, 0x0B#u8, 0x05#u8,
    0x00#u8, 0x13#u8, 0x23#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x4C#u8, 0x6F#u8, 0x63#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x54#u8, 0x79#u8, 0x70#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x0A#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x1F#u8, 0xFF#u8, 0x00#u8, 0x00#u8 ] (by
      change 192 ≤ Usize.max
      scalar_tac)

private def placement : Sim.SsaToMach.FullTrace.Placement where
  place := fun _ slot => .slot (slot * 8)
  slot := fun _ loc => match loc with
    | .slot offset => some (offset / 8)
    | _ => none
  recover := by intro module slot; simp

private def atEntry (program : FullSsa.Program) (native : Bool)
    (environment : Runtime Unit := runtime) : Option Trace := do
  let point ← (ExportedCall.mk 25 26 []).entry program
  let process : Process Unit := ⟨⟨0, 0, 0, 0⟩, 1, #[], {}, ()⟩
  let step := if native then Sim.SsaToMach.FullTrace.step environment program placement
    else FullSsa.step environment program
  return (TracedStep.run step 14 (.initial point process [])).1

-- The bytecode fixture is OTP 29's fold_fixture:sum/0. Select its arithmetic
-- fragment after the decoded entry preamble and read the actual literals.
private def decodedAdd (program : FullSsa.Program) : Option (I64 × I64) := do
  let point ← (ExportedCall.mk 25 26 []).entry program
  let code := program.blocks point.modAtom
  let .prim ⟨.move, [.constant (.int left)], [1], none⟩ ← code[point.pc + 1]? | none
  let .prim ⟨.move, [.constant (.int right)], [2], none⟩ ← code[point.pc + 2]? | none
  let .prim ⟨.add, [.param 2, .param 3], [0], none⟩ ← code[point.pc + 3]? | none
  let .control (.ret (.param 1)) ← code[point.pc + 4]? | none
  if left = 2 ∧ right = 3 then some (2#i64, 3#i64) else none

private def optimizeDecodedAdd : Option (Nat × Int × Nat × Trace × Trace) := do
  let .ok (.Ok (some decoded)) := (decodeToFullSsa link bytes).match | none
  let (left, right) ← decodedAdd decoded
  let input := core (fixture left right)
  let .ok checked := (ssa.verify.verify_code (fixture left right)).match | none
  let .ok (_, gvn) := (opt.gvn.gvn input 0#usize).match | none
  let .ok (_, licm, facts') := (opt.licm.licm gvn 0#usize facts).match | none
  let .ok (folded, facts'') := (opt.fold.fold_function licm 0#usize facts' true).match | none
  let f : ssa.SsaFunction ← folded.functions.val[0]?
  let b : ssa.SsaBlock ← f.blocks.val[0]?
  let ssa.SsaInstr.ConstSmall dst constant ← b.instrs.val[2]? | none
  if dst ≠ 0#u32 then none else
  let .ok (peephole, _) := (opt.fold.peephole folded 0#usize facts'').match | none
  let funAfter : ssa.SsaFunction ← peephole.functions.val[0]?
  let .ok compacted := (opt.rewrite.dce funAfter).match | none
  let optimized := { peephole with functions := vector [compacted] (by simp) }
  let native ← CoreToFullSsa.program (funIndex := none) optimized (fun _ _ _ => .undefined)
  let sourceTrace ← atEntry decoded false
  let targetTrace ← atEntry native true
  let rowAfter : ssa.SsaBlock ← compacted.blocks.val[0]?
  return (checked.val, constant.val, rowAfter.instrs.val.length, sourceTrace, targetTrace)

private def returnsInteger (expected : Int) : Trace → Bool
  | [.evReturn (.int value)] => value == expected
  | _ => false

#guard match optimizeDecodedAdd with
  | some (0, 5, 1, source, outputEvents) => returnsInteger 5 source && returnsInteger 5 outputEvents
  | _ => false

private def combinedFixture : ssa.SsaFunction :=
  { fixture 2#i64 3#i64 with
    arity := 1#u16
    param_types := vector [.Term]
    val_types := vector [.Term, .Term, .Term, .Term, .I64, .Term, .Term, .Term]
    blocks := vector [
      { id := 0#u32, params := vector [0#u32], instrs := vector [
          .ConstSmall 1#u32 2#i64, .ConstSmall 2#u32 3#i64, .Add 3#u32 1#u32 2#u32 none,
          .UnboxI64 4#u32 0#u32 1#u32, .BoxI64 5#u32 4#u32,
          .MakeTuple 6#u32 (vector [3#u32, 5#u32]) false],
        term := .Return (vector [6#u32]) },
      { id := 1#u32, params := vector [], instrs := vector [.ConstNil 7#u32],
        term := .Return (vector [7#u32]) }] }

private def combinedFacts : opt.facts.Facts := {
  vals := vector [vector [.Any, .Any, .Any, .Any, .Any, .Any, .Any, .Any]]
  rets := vector [vector [.Any]]
  exec := vector [⟨vector [3#u64]⟩]
  accepted := ⟨vector [0#u64]⟩
}

private def traceArgument (input : ssa.SsaProgram) (arg : FullVal) (native : Bool) : Option Trace := do
  let linked ← CoreToFullSsa.program (funIndex := none) input (fun _ _ _ => .undefined)
  let point ← (ExportedCall.mk 25 26 [arg]).entry linked
  let process : Process Unit := ⟨⟨0, 0, 0, 0⟩, 1, #[], {}, ()⟩
  let step := if native then Sim.SsaToMach.FullTrace.step runtime linked placement
    else FullSsa.step runtime linked
  return (TracedStep.run step 24 (.initial point process [arg])).1

private def combinedObservation (arg : FullVal) :
    Option (Nat × Option Int × Nat × Option Trace × Option Trace) := do
  let input := { core combinedFixture with exports := vector [(25#u32, 26#u32, 1#u32, 0#u32)] }
  let .ok code := (ssa.verify.verify_code combinedFixture).match | none
  let .ok (folded, facts') := (opt.fold.fold_function input 0#usize combinedFacts true).match | none
  let .ok (optimized, _) := (opt.fold.peephole folded 0#usize facts').match | none
  let foldedFn : ssa.SsaFunction ← folded.functions.val.head?
  let foldedRow : ssa.SsaBlock ← foldedFn.blocks.val.head?
  let didFold := match foldedRow.instrs.val[2]? with
    | some (ssa.SsaInstr.ConstSmall _ value) => some value.val
    | _ => none
  let updatedFn : ssa.SsaFunction ← optimized.functions.val.head?
  let updatedRow : ssa.SsaBlock ← updatedFn.blocks.val.head?
  return (code.val, didFold, updatedRow.instrs.val.length, traceArgument input arg false,
    traceArgument optimized arg true)

#guard match combinedObservation (.int 7) with
  | some (0, some 5, 5,
      some [.evReturn (.tuple [.int leftA, .int leftB])],
      some [.evReturn (.tuple [.int rightA, .int rightB])]) =>
    leftA == 5 && leftB == 7 && rightA == 5 && rightB == 7
  | _ => false

#guard match combinedObservation (.atom 1) with
  | some (0, some 5, 5, some [.evReturn .nil], some [.evReturn .nil]) => true
  | _ => false

private def expandedArithmetic : Option (Nat × Nat × Option Trace × Option Trace) := do
  let ceiling := 576460752303423487#i64
  let input := core (fixture ceiling 1#i64)
  let initial := { facts with vals := vector [vector [
    .Any, .SmallInt ceiling ceiling, .SmallInt 1#i64 1#i64]] (by simp) }
  let .ok verified := (ssa.verify.verify_code (fixture ceiling 1#i64)).match | none
  let .ok (optimized, _) := (opt.fold.peephole input 0#usize initial).match | none
  let before ← CoreToFullSsa.program (funIndex := none) input (fun _ _ _ => .undefined)
  let after ← CoreToFullSsa.program (funIndex := none) optimized (fun _ _ _ => .undefined)
  let f : ssa.SsaFunction ← optimized.functions.val.head?
  let b : ssa.SsaBlock ← f.blocks.val.head?
  let ssa.SsaInstr.Add raw _ _ none ← b.instrs.val[4]? | none
  let ssa.SsaInstr.BoxI64 dst source ← b.instrs.val[5]? | none
  if dst = 0#u32 ∧ source = raw then
    return (verified.val, b.instrs.val.length, atEntry before false, atEntry after true)
  else none

#guard match expandedArithmetic with
  | some (0, 6, some source, some outputEvents) =>
    returnsInteger 576460752303423488 source && returnsInteger 576460752303423488 outputEvents
  | _ => false

private def floatTypeTestFixture (slotType : ssa.ValType) (writer : ssa.SsaInstr) : ssa.SsaFunction :=
  { fixture 0#i64 0#i64 with
    val_types := vector [.Term, slotType, .Bool, .Term, .Term]
    blocks := vector [
      { id := 0#u32, params := vector [], instrs := vector [
          .ConstLiteral 0#u32 0#u32, writer,
          .Prim (vector [2#u32]) (.TypeTest .Float) (vector [1#u32]) none]
        term := .Branch 2#u32 1#u32 (vector []) 2#u32 (vector []) },
      { id := 1#u32, params := vector [], instrs := vector [.ConstSmall 3#u32 5#i64]
        term := .Return (vector [3#u32]) },
      { id := 2#u32, params := vector [], instrs := vector [.ConstSmall 4#u32 9#i64]
        term := .Return (vector [4#u32]) }] }

private def floatTestFacts : opt.facts.Facts :=
  { facts with
    vals := vector [vector [.Any, .Any, .Any, .Any, .Any]]
    exec := vector [⟨vector [7#u64]⟩] }

private def typedFloatLiteral : Option (Nat × Nat × Option Trace × Option Trace) := do
  let bits := 4607182418800017408#u64
  let fn := floatTypeTestFixture .F64 (.Prim (vector [1#u32]) .FloatUnbox (vector [0#u32]) none)
  let input := { core fn with literals := vector [.FloatBits bits] }
  let .ok sourceCheck := (ssa.verify.verify_code fn).match | none
  let .ok (optimized, _) := (opt.fold.peephole input 0#usize floatTestFacts).match | none
  let actual : ssa.SsaFunction ← optimized.functions.val.head?
  let .ok targetCheck := (ssa.verify.verify_code actual).match | none
  let b : ssa.SsaBlock ← actual.blocks.val.head?
  let ssa.SsaInstr.ConstFloatBits dst literal ← b.instrs.val[1]? | none
  if dst ≠ 1#u32 ∨ literal ≠ bits then none else
  let before ← CoreToFullSsa.program (funIndex := none) input (fun _ _ _ => .undefined)
  let after ← CoreToFullSsa.program (funIndex := none) optimized (fun _ _ _ => .undefined)
  return (sourceCheck.val, targetCheck.val, atEntry before false, atEntry after true)

-- This fixture reads the rewritten slot through the real reference type test.
#guard match typedFloatLiteral with
  | some (0, 0, some source, some outputEvents) =>
    returnsInteger 9 source && returnsInteger 9 outputEvents
  | _ => false

private def floatFromTermCore (literal : Option U64) (guarded : Bool) : ssa.SsaProgram :=
  let entry : ssa.SsaBlock := {
    id := 0#u32
    params := if literal.isSome then vector [] else vector [1#u32]
    instrs := if literal.isSome then vector [
      .ConstLiteral 1#u32 0#u32,
      .Prim (vector [2#u32]) .FloatFromTerm (vector [1#u32]) none,
      .Prim (vector [0#u32]) .FloatBox (vector [2#u32]) none]
    else vector [
      .Prim (vector [2#u32]) .FloatFromTerm (vector [1#u32]) (if guarded then some 1#u32 else none),
      .Prim (vector [0#u32]) .FloatBox (vector [2#u32]) none]
    term := .Return (vector [0#u32])
  }
  let failure : ssa.SsaBlock := {
    id := 1#u32
    params := vector []
    instrs := vector [.ConstSmall 3#u32 7#i64]
    term := .Return (vector [3#u32])
  }
  let fn := { fixture 0#i64 0#i64 with
    arity := if literal.isSome then 0#u16 else 1#u16
    param_types := if literal.isSome then vector [] else vector [.Term]
    val_types := vector [.Term, .Term, .F64, .Term]
    blocks := if guarded then vector [entry, failure] else vector [entry] }
  { core fn with
    exports := vector [(25#u32, 26#u32, if literal.isSome then 0#u32 else 1#u32, 0#u32)]
    literals := match literal with
      | none => vector []
      | some bits => vector [.FloatBits bits] }

private def returnsFloatBits (bits : UInt64) : Trace → Bool
  | [.evReturn (.floatBits value)] => value == bits
  | _ => false

private def floatFromTermLiteral : Option (Trace × Trace) := do
  let bits := 0x8000000000000000#u64
  let input := floatFromTermCore (some bits) false
  let beforeFn ← input.functions.val.head?
  let .ok beforeCheck := (ssa.verify.verify_code beforeFn).match | none
  let initial := { facts with vals := vector [vector [.Any, .Any, .Any, .Any]] }
  let .ok (output, _) := (opt.fold.peephole input 0#usize initial).match | none
  let afterFn ← output.functions.val.head?
  let .ok afterCheck := (ssa.verify.verify_code afterFn).match | none
  let row ← afterFn.blocks.val.head?
  let .ConstFloatBits dst value ← row.instrs.val[1]? | none
  if beforeCheck ≠ 0#u8 ∨ afterCheck ≠ 0#u8 ∨ dst ≠ 2#u32 ∨ value ≠ bits then none else
  let before ← CoreToFullSsa.program (funIndex := none) input (fun _ _ _ => .undefined)
  let after ← CoreToFullSsa.program (funIndex := none) output (fun _ _ _ => .undefined)
  return (← atEntry before false, ← atEntry after true)

#guard match floatFromTermLiteral with
  | some (before, after) =>
    returnsFloatBits 0x8000000000000000 before && returnsFloatBits 0x8000000000000000 after
  | _ => false

private def convertedBits (value : FullVal) (bits : UInt64) : Bool :=
  let input := floatFromTermCore none false
  (traceArgument input value false).any (returnsFloatBits bits) &&
    (traceArgument input value true).any (returnsFloatBits bits)

-- A fixnum halfway between adjacent doubles rounds to the even significand.
#guard convertedBits (.int (2 ^ 53 + 1)) 0x4340000000000000

-- A bignum rounds once from its exact value, as OTP 29.1.2 `big_to_double`.
-- Rounding the high limb first would give 2^117 for this magnitude; OTP gives
-- `trunc(float(N)) - (1 bsl 117) =:= 1 bsl 65`.
#guard convertedBits (.int ((2 ^ 53 + 1) * 2 ^ 64 + 1)) 0x4740000000000001
#guard convertedBits (.int (-((2 ^ 53 + 1) * 2 ^ 64 + 1))) 0xC740000000000001

private def raisesBadarith : Option Trace → Bool
  | some [.evExit ⟨.error, .atom 6, .nil⟩] => true
  | _ => false

#guard raisesBadarith (traceArgument (floatFromTermCore none false) (.int (2 ^ 1024)) false)
#guard raisesBadarith (traceArgument (floatFromTermCore none false) (.atom 1) true)

#guard (traceArgument (floatFromTermCore none true) (.atom 1) false).any (returnsInteger 7)

private def boxedFloatTypeTest : Option (Nat × Nat × Option Trace × Option Trace) := do
  let bits := 4607182418800017408#u64
  let fn := floatTypeTestFixture .Term (.ConstFloatBits 1#u32 bits)
  let input := { core fn with literals := vector [.FloatBits bits] }
  let .ok sourceCheck := (ssa.verify.verify_code fn).match | none
  let .ok (optimized, _) := (opt.fold.fold_function input 0#usize floatTestFacts true).match | none
  let actual : ssa.SsaFunction ← optimized.functions.val.head?
  let .ok targetCheck := (ssa.verify.verify_code actual).match | none
  let row : ssa.SsaBlock ← actual.blocks.val.head?
  let ssa.SsaTerm.Jump destination _ := row.term | none
  if destination ≠ 1#u32 then none else
  let before ← CoreToFullSsa.program (funIndex := none) input (fun _ _ _ => .undefined)
  let after ← CoreToFullSsa.program (funIndex := none) optimized (fun _ _ _ => .undefined)
  return (sourceCheck.val, targetCheck.val, atEntry before false, atEntry after true)

#guard match boxedFloatTypeTest with
  | some (0, 0, some source, some outputEvents) =>
    returnsInteger 5 source && returnsInteger 5 outputEvents
  | _ => false

private def boxedComparison : Option (Nat × Nat × Option Trace × Option Trace) := do
  let fn := { fixture 2#i64 2#i64 with
    val_types := vector [.Term, .I64, .I64]
    blocks := vector [{
      id := 0#u32
      params := vector []
      instrs := vector [.ConstSmall 1#u32 2#i64, .ConstSmall 2#u32 2#i64, .CmpEq 0#u32 1#u32 2#u32]
      term := .Return (vector [0#u32])
    }] }
  let input := core fn
  let .ok beforeCheck := (ssa.verify.verify_code fn).match | none
  let .ok (optimized, _) := (opt.fold.fold_function input 0#usize facts true).match | none
  let updated ← optimized.functions.val.head?
  let .ok afterCheck := (ssa.verify.verify_code updated).match | none
  let row ← updated.blocks.val.head?
  let .ConstAtom dst atom ← row.instrs.val[2]? | none
  if dst ≠ 0#u32 ∨ atom ≠ 1#u32 then none else
  let before ← CoreToFullSsa.program (funIndex := none) input (fun _ _ _ => .undefined)
  let after ← CoreToFullSsa.program (funIndex := none) optimized (fun _ _ _ => .undefined)
  return (beforeCheck.val, afterCheck.val, atEntry before false, atEntry after true)

#guard match boxedComparison with
  | some (0, 0, some [.evReturn (.atom 1)], some [.evReturn (.atom 1)]) => true
  | _ => false

private def inlinedBif : Option (Trace × Trace) := do
  let fn := { fixture 2#i64 2#i64 with blocks := vector [{
    id := 0#u32
    params := vector []
    instrs := vector [.ConstSmall 1#u32 2#i64, .CallBif 0#u32 27#u32 28#u32 (vector [1#u32]) none]
    term := .Return (vector [0#u32]) }] }
  let input := { core fn with atom_table := vector (atomNames.set 28 "bnot") (by decide) }
  let .ok (optimized, _) := (opt.fold.fold_function input 0#usize facts true).match | none
  let updated ← optimized.functions.val.head?
  let row ← updated.blocks.val.head?
  let .Prim destinations (.Bif .Bnot modAtom funAtom) _ none ← row.instrs.val[1]? | none
  if destinations.val ≠ [0#u32] ∨ modAtom ≠ 27#u32 ∨ funAtom ≠ 28#u32 then none else
  let external : Exports := fun m f a => if m = 27 ∧ f = 28 ∧ a = 1 then .builtin else .undefined
  let environment := { runtime with invokeBif := fun _ request =>
    match request.args with
    | [.int 2] => (.returned (.int (-3)), ())
    | _ => (.raised ⟨.error, .atom atomBadarg, .nil⟩, ()) }
  let before ← CoreToFullSsa.program (funIndex := none) input external
  let after ← CoreToFullSsa.program (funIndex := none) optimized external
  let source ← atEntry before false environment
  let target ← atEntry after true environment
  return (eraseInternalEvents source, eraseInternalEvents target)

private def observesBnot : Trace → Bool
  | [.evBif none 27 28 [.int 2] (.returned (.int (-3))), .evReturn (.int (-3))] => true
  | _ => false

#guard match inlinedBif with
  | some (source, outputEvents) => observesBnot source && observesBnot outputEvents
  | _ => false

private def tupleSizeAtoms : alloc.vec.Vec String :=
  vector (atomNames.set 28 "tuple_size" ++ ["load_nif"]) (by decide)

#guard match (opt.fold.inline_bif_of tupleSizeAtoms.deref 27#u32 28#u32 1#usize).match with
  | .ok (some .TupleSize) => true
  | _ => false

private def tupleSizeRuntime (value : FullVal) : Runtime Unit :=
  { runtime with atoms := ⟨27, 29⟩, invokeBif := fun _ request =>
      if request.modAtom = 27 ∧ request.funAtom = 28 ∧ request.args.length = 1 then (.returned value, ())
      else (.raised ⟨.error, .atom atomBadarg, .nil⟩, ()) }

private def foldedTupleSize (returned : FullVal) (overridden : Bool := false) : Option (Trace × Trace) := do
  let fn := { fixture 2#i64 2#i64 with
    val_types := vector [.Term, .Term, .Term, .Term]
    blocks := vector [{
      id := 0#u32
      params := vector []
      instrs := vector [
        .MakeTuple 1#u32 (vector []) false,
        .Prim (vector [2#u32]) (.Bif .TupleSize 27#u32 28#u32) (vector [1#u32]) none,
        .ConstSmall 3#u32 0#i64, .Mul 0#u32 2#u32 3#u32 none]
      term := .Return (vector [0#u32]) }] }
  let input := { core fn with atom_table := tupleSizeAtoms }
  let input := if overridden then
    let shadow := { fixture 2#i64 2#i64 with
      id := 1#u32
      mod_atom := 27#u32
      fun_atom := 28#u32
      arity := 1#u16
      param_types := vector [.Term]
      val_types := vector [.Term, .Term]
      blocks := vector [{
        id := 0#u32
        params := vector [1#u32]
        instrs := vector [.ConstAtom 0#u32 1#u32]
        term := .Return (vector [0#u32]) }] }
    { input with functions := vector [fn, shadow] }
  else input
  let initial := { facts with vals := vector [vector [.Any, .Any, .Any, .Any]] }
  let .ok verified := (ssa.verify.verify_code fn).match | none
  if verified ≠ 0#u8 then none else
  let .ok (optimized, _) := (opt.fold.fold_function input 0#usize initial true).match | none
  let updated ← optimized.functions.val.head?
  let .ok verifiedAfter := (ssa.verify.verify_code updated).match | none
  if verifiedAfter ≠ 0#u8 then none else
  let row ← updated.blocks.val.head?
  let .ConstSmall dst value ← row.instrs.val[3]? | none
  if dst ≠ 0#u32 ∨ value ≠ 0#i64 then none else
  let external : Exports := fun m f a =>
    if m = 27 ∧ f = 28 ∧ a = 1 then
      if overridden then .function 0 else .builtin
    else .undefined
  let environment := tupleSizeRuntime returned
  let before ← CoreToFullSsa.program (funIndex := none) input external
  let after ← CoreToFullSsa.program (funIndex := none) optimized external
  if before.atomTable[27]? ≠ some "erlang" ∨ before.atomTable[29]? ≠ some "load_nif" then none else
  let source ← atEntry before false environment
  let target ← atEntry after (!overridden) environment
  return (eraseInternalEvents source, eraseInternalEvents target)

example : BifFactResult .TupleSize (.int 0) := ⟨0, rfl, by decide, by decide⟩

example : ¬ BifFactResult .TupleSize (.atom 1) := by
  rintro ⟨_, incompatible, _, _⟩
  cases incompatible

-- The premise has a model on this atom table: the runtime that reads the pure-BIF table through it.
example : BuiltinReturns tupleSizeAtoms.deref
    ({ runtime with atomNames := tupleSizeAtoms.val } : Runtime Unit) :=
  BuiltinReturns.of_atomNames rfl

-- A runtime that does not read the table (no atom names) breaks it.
example : ¬ BuiltinReturns tupleSizeAtoms.deref (tupleSizeRuntime (.int 0)) := by
  intro contract
  have := congrArg List.length contract
  simp [tupleSizeRuntime, runtime, tupleSizeAtoms, vector, alloc.vec.Vec.from_val, atomNames] at this

#guard match foldedTupleSize (.int 0) with
  | some ([.evBif none 27 28 [.tuple []] (.returned (.int 0)), .evReturn (.int 0)],
      [.evBif none 27 28 [.tuple []] (.returned (.int 0)), .evReturn (.int 0)]) => true
  | _ => false

#guard match foldedTupleSize (.atom 1) with
  | some ([.evBif none 27 28 [.tuple []] (.returned (.atom 1)), .evExit ⟨.error, .atom 6, .nil⟩],
      [.evBif none 27 28 [.tuple []] (.returned (.atom 1)), .evReturn (.int 0)]) => true
  | _ => false

-- A resolver that lets an ordinary export shadow the builtin violates
-- the production link condition even when the builtin oracle is sound.
#guard match foldedTupleSize (.int 0) true with
  | some ([.evExit ⟨.error, .atom 6, .nil⟩], [.evReturn (.int 0)]) => true
  | _ => false

-- With the runtime reading the table, `tuple_size/1` is a value: no oracle, no event, and a lying
-- oracle cannot reach it. Source and target agree.
private def foldedTupleSizePure (returned : FullVal) : Option (Trace × Trace) := do
  let _ ← foldedTupleSize returned
  let fn := { fixture 2#i64 2#i64 with
    val_types := vector [.Term, .Term, .Term, .Term]
    blocks := vector [{
      id := 0#u32
      params := vector []
      instrs := vector [
        .MakeTuple 1#u32 (vector []) false,
        .Prim (vector [2#u32]) (.Bif .TupleSize 27#u32 28#u32) (vector [1#u32]) none,
        .ConstSmall 3#u32 0#i64, .Mul 0#u32 2#u32 3#u32 none]
      term := .Return (vector [0#u32]) }] }
  let input := { core fn with atom_table := tupleSizeAtoms }
  let initial := { facts with vals := vector [vector [.Any, .Any, .Any, .Any]] }
  let .ok (optimized, _) := (opt.fold.fold_function input 0#usize initial true).match | none
  let external : Exports := fun m f a => if m = 27 ∧ f = 28 ∧ a = 1 then .builtin else .undefined
  let environment := { tupleSizeRuntime returned with atomNames := tupleSizeAtoms.val }
  let before ← CoreToFullSsa.program (funIndex := none) input external
  let after ← CoreToFullSsa.program (funIndex := none) optimized external
  let source ← atEntry before false environment
  let target ← atEntry after true environment
  return (eraseInternalEvents source, eraseInternalEvents target)

#guard match foldedTupleSizePure (.atom 1) with
  | some ([.evReturn (.int 0)], [.evReturn (.int 0)]) => true
  | _ => false

-- The production checker accepts the claim from the only declared call
-- to the internal worker. A synthetic external alias would bypass it.
private def privateCaller : ssa.SsaFunction := { fixture 2#i64 0#i64 with
  val_types := vector [.Term, .Term]
  blocks := vector [{
    id := 0#u32
    params := vector []
    instrs := vector [.ConstSmall 1#u32 2#i64, .CallDirect (vector [0#u32]) 1#u32 (vector [1#u32]) none]
    term := .Return (vector [0#u32]) }] }

private def privateWorker : ssa.SsaFunction := { fixture 2#i64 0#i64 with
  id := 1#u32
  fun_atom := 29#u32
  arity := 1#u16
  param_types := vector [.Term]
  blocks := vector [{
    id := 0#u32
    params := vector [1#u32]
    instrs := vector [.ConstSmall 2#u32 0#i64, .Mul 0#u32 1#u32 2#u32 none]
    term := .Return (vector [0#u32]) }] }

private def privateEntryCore : ssa.SsaProgram := { core privateCaller with
  functions := vector [privateCaller, privateWorker]
  atom_table := vector (atomNames ++ ["worker", "alternate", "load_nif"]) (by decide) }

private def privateEntryFacts : opt.facts.Facts := {
  vals := vector [vector [.Any, .SmallInt 2#i64 2#i64],
    vector [.Any, .SmallInt 2#i64 2#i64, .Any]]
  rets := vector [vector [.Any], vector [.Any]]
  exec := vector [⟨vector [1#u64]⟩, ⟨vector [1#u64]⟩]
  accepted := ⟨vector [3#u64]⟩
}

private def verifiesPrivateEntry (f : ssa.SsaFunction) : Bool :=
  match (ssa.verify.verify_code f).match with
  | .ok result => result == 0#u8
  | _ => false

private def checksPrivateEntry (fi : Usize) (fn : ssa.SsaFunction) : Bool :=
  match (opt.cfg.def_sites fn).match with
  | .ok defs =>
    let marks : opt.facts.Marks := ⟨⟨vector [0#u64]⟩, false, vector []⟩
    match (opt.facts.check_function privateEntryCore fi defs.deref privateEntryFacts marks).match with
    | .ok (false, _) => true
    | _ => false
  | _ => false

private def privateEntryAlias : Exports := fun m f a =>
  if m = 25 ∧ f = 30 ∧ a = 1 then
    .function (CoreToFullSsa.blockPc privateCaller 0 privateCaller.blocks.val.length)
  else .undefined

private def runPrivateEntry (program : FullSsa.Program) (functionName : Nat) (arguments : List FullVal) : Option Trace := do
  let entry ← (ExportedCall.mk 25 functionName arguments).entry program
  let process : Process Unit := ⟨⟨0, 0, 0, 0⟩, 1, #[], {}, ()⟩
  let environment := { runtime with atoms := ⟨27, 31⟩ }
  return (TracedStep.run (FullSsa.step environment program) 20 (.initial entry process arguments)).1

private def privateEntryTraces : Option (Trace × Trace × Trace × Trace) := do
  let before ← CoreToFullSsa.program (funIndex := none) privateEntryCore privateEntryAlias
  let .ok (optimized, _) := (opt.fold.fold_function privateEntryCore 1#usize privateEntryFacts true).match | none
  let after ← CoreToFullSsa.program (funIndex := none) optimized privateEntryAlias
  let updated ← optimized.functions.val[1]?
  if !verifiesPrivateEntry updated then none else
  let block ← updated.blocks.val[0]?
  let .ConstSmall dst number ← block.instrs.val[1]? | none
  if dst ≠ 0#u32 ∨ number ≠ 0#i64 then none else
  let callerBefore ← runPrivateEntry before 26 []
  let callerAfter ← runPrivateEntry after 26 []
  let aliasBefore ← runPrivateEntry before 30 [.atom 1]
  let aliasAfter ← runPrivateEntry after 30 [.atom 1]
  return (callerBefore, callerAfter, aliasBefore, aliasAfter)

#guard verifiesPrivateEntry privateCaller && verifiesPrivateEntry privateWorker
#guard checksPrivateEntry 0#usize privateCaller && checksPrivateEntry 1#usize privateWorker
#guard match privateEntryTraces with
  | some ([.evReturn (.int 0)], [.evReturn (.int 0)],
      [.evExit ⟨.error, .atom 6, .nil⟩], [.evReturn (.int 0)]) => true
  | _ => false

example : ¬ FoldExternalEntries privateEntryCore privateEntryAlias := by
  intro declared
  obtain ⟨id, _, selected, _, _⟩ := declared 25 30 1
    (CoreToFullSsa.blockPc privateCaller 0 privateCaller.blocks.val.length) (by rfl)
  have undeclared : (CoreToFullSsa.programLink (funIndex := none) privateEntryCore).exportId 25 30 1 = none := rfl
  rw [undeclared] at selected
  cases selected

example : FoldExternalEntries privateEntryCore (fun _ _ _ => .undefined) :=
  FoldExternalEntries.of_builtin_or_missing (by intros; exact .inr rfl)

end BeamcProofs.Opt.FullPassSound.Fold
