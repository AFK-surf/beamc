import BeamcProofs.Frontend.DecodeValues

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std beamc_core beam
open Spec FullMachine

set_option Elab.async false
set_option maxHeartbeats 2000000

structure Context where
  link : Linkage
  module : BeamModule
  modAtom : Nat
  literals : List (Option FullVal)
  offsets : Array Nat

def Context.src (ctx : Context) := source ctx.link ctx.module ctx.literals

def Context.atom (ctx : Context) : BeamArg → Option Nat
  | .Atom i => atomId ctx.link ctx.module i.val
  | _ => none

def Context.pc (ctx : Context) (label : Nat) : Option Nat := do
  let index ← target ctx.module label
  ctx.offsets[index]?

def Context.jumpTarget (ctx : Context) : BeamArg → Option Nat
  | .Label v => if v.val = 0 then none else ctx.pc v.val
  | _ => none

def Context.failTarget (ctx : Context) : BeamArg → Option (Option Nat)
  | .Label v => if v.val = 0 then some none else (ctx.pc v.val).map some
  | _ => none

private def arguments (arity : Nat) : Option (List FullBeam.Src) :=
  if arity ≤ 255 then some ((List.range arity).map FullBeam.Src.reg) else none

def Context.import (ctx : Context) (i : Nat) : Option (Nat × Nat × Nat) := do
  let e ← ctx.module.imports.val[i]?
  return (← atomId ctx.link ctx.module e.mod_atom.val,
    ← atomId ctx.link ctx.module e.fun_atom.val, e.arity.val)

private def arithmetic (modName funName : String) : Option Prim :=
  if modName != "erlang" then none
  else match funName with
    | "+" => some .add
    | "-" => some .sub
    | "*" => some .mul
    | _ => none

/-- The decoder's `+ - *` are exactly the calls `Runtime.bifStep` evaluates as `arithBifOutcome`. -/
theorem arithmetic_eq_pureArith (modName funName : String) :
    arithmetic modName funName = (pureArithByName modName funName 2).map I64Op.boxedPrim := by
  unfold arithmetic pureArithByName
  by_cases erlang : modName = "erlang"
  · subst modName
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, and_self]
    split
    · rfl
    · rfl
    · rfl
    · rename_i plus minus times
      rw [ite_eq_right plus, ite_eq_right minus, ite_eq_right times]
      rfl
  · simp [erlang]

def lowerBif (ctx : Context) (fail : Option Nat) (i : U64)
    (args : List BeamArg) (dst : BeamArg) : Option FullBeam.Instr := do
  let (modAtom, funAtom, arity) ← ctx.import i.val
  if args.length ≠ arity then none else
    let modName ← ctx.link.names[modAtom]?
    let funName ← ctx.link.names[funAtom]?
    let op :=
      if arity = 2 then
        (arithmetic modName funName).getD (.callBif modAtom funAtom)
      else if arity = 1 && modName == "erlang" &&
          (funName == "bit_size" || funName == "byte_size" || funName == "tuple_size" || funName == "trunc" ||
            funName == "round" || funName == "ceil" || funName == "floor") then
        .callSizeBif modAtom funAtom
      else
        .callBif modAtom funAtom
    return .exec op (← args.mapM ctx.src) [← register dst] fail

/-- `bif0`: `erlang:self/0` or `erlang:node/0`, and no other import. OTP 29.1.2's loader has a rule for these two
only (`emu/ops.tab:984-985`, `jit/x86/ops.tab:695-696`, `jit/arm/ops.tab:751-752`). -/
def lowerBif0 (ctx : Context) (i : U64) (dst : BeamArg) : Option FullBeam.Instr := do
  let (modAtom, funAtom, arity) ← ctx.import i.val
  let modName ← ctx.link.names[modAtom]?
  let funName ← ctx.link.names[funAtom]?
  if arity = 0 ∧ modName = "erlang" ∧ (funName = "self" ∨ funName = "node") then
    return .exec (.callTotalBif modAtom funAtom) [] [← register dst] none
  else none

private def callExt (ctx : Context) (arity index : U64) (mode : CallMode) :
    Option FullBeam.Instr := do
  let (modAtom, funAtom, expected) ← ctx.import index.val
  if arity.val ≠ expected then none else
    return .callExt modAtom funAtom (← arguments expected) mode

private def callLocal (ctx : Context) (arity : U64) (targetArg : BeamArg)
    (mode : CallMode) : Option FullBeam.Instr := do
  let .Label label ← some targetArg | none
  if label.val = 0 then none else
    let index ← target ctx.module label.val
    if index = 0 then none else
      let info ← ctx.module.code.val[index - 1]?
      let [.Atom _, .Atom _, .Unsigned declared] := info.args.val | none
      if info.opcode.val ≠ 2 ∨ declared.val ≠ arity.val then none else
        return .callLocal (← ctx.offsets[index]?) (← arguments arity.val) mode

private def pairs : List α → Option (List (α × α))
  | [] => some []
  | key :: value :: rest => (pairs rest).map ((key, value) :: ·)
  | [_] => none

private def inert (pc : Nat) : FullBeam.Instr := .jump (pc + 1)

/-- Segment flags as `beam_asm:flag_to_bit/1` encodes them: little 2,
signed 4, native 16. The loader's `NativeEndian` (`erts/emulator/beam/
generators.tab:43`) turns native into the host order, little endian on
every target of this compiler. -/
private def bitsFlags (ctx : Context) : BeamArg → Option (Endian × Bool)
  | .Unsigned flags =>
    if flags.val &&& 22 = flags.val then
      some (if flags.val.testBit 1 || flags.val.testBit 4 then .little else .big,
        flags.val.testBit 2)
    else none
  | .Nil => some (.big, false)
  | .LiteralRef i => do
    let flags ← ctx.literals[i.val]?.join
    let rec go : FullVal → Option (Endian × Bool)
      | .nil => some (.big, false)
      | .cons (.atom a) rest => do
        let (endian, signed) ← go rest
        match ctx.link.names[a]? with
        | some "little" | some "native" => some (.little, signed)
        | some "signed" => some (endian, true)
        | some "big" | some "unsigned" => some (endian, signed)
        | _ => none
      | _ => none
    go flags
  | _ => none

private def atomName (m : BeamModule) : BeamArg → Option String
  | .Atom a => m.atoms.val[a.val]?
  | _ => none

private def stringBytes (ctx : Context) (offset count : Nat) : Option (List UInt8) :=
  if offset + count ≤ ctx.module.strings.length then
    some (((ctx.module.strings.val.drop offset).take count).map fun byte => UInt8.ofNat byte.val)
  else none

private def nonnegativeImmediate : BeamArg → Option Nat
  | .Unsigned value => some value.val
  | .LiteralInt value => if 0 ≤ value.val then some value.val.toNat else none
  | _ => none

private def lowerBinSegment (ctx : Context) (kind : String) (unit : Nat)
    (flags value size : BeamArg) : Option (BinSegment × List FullBeam.Src) := do
  let (endian, _) ← bitsFlags ctx flags
  match kind with
  | "string" =>
    let offset ← nonnegativeImmediate value
    let length ← nonnegativeImmediate size
    return (.string (← stringBytes ctx offset length), [])
  | "append" | "private_append" =>
    return (.bits (.defaultSize unit), [← ctx.src value])
  | "utf8" => return (.utf8, [← ctx.src value])
  | "utf16" => return (.utf16 endian, [← ctx.src value])
  | "utf32" => return (.utf32 endian, [← ctx.src value])
  | "integer" =>
    return (.integer (.fromOperand unit) endian, [← ctx.src value, ← ctx.src size])
  | "binary" =>
    -- The loader resolves a literal `all` (`BSC_BINARY_ALL`); a run-time atom is a `badarg`.
    let size' : SegmentSize := if atomName ctx.module size = some "all" then .wholeFromOperand unit
      else .fromOperand unit
    return (.bits size', [← ctx.src value, ← ctx.src size])
  | "float" =>
    return (.float (.fromOperand unit) endian, [← ctx.src value, ← ctx.src size])
  | _ => none

/-- OTP emits the byte count of a string segment as an integer literal.
A nonnegative literal still denotes a slice of the module string table. -/
theorem lower_string_segment_literal_size (ctx : Context) (offset : U64) (size : I64)
    (nonnegative : 0 ≤ size.val)
    (inBounds : offset.val + size.val.toNat ≤ ctx.module.strings.length) :
    lowerBinSegment ctx "string" 8 .Nil (.Unsigned offset) (.LiteralInt size) =
      some (.string (((ctx.module.strings.val.drop offset.val).take size.val.toNat).map
        fun byte => UInt8.ofNat byte.val), []) := by
  simp [lowerBinSegment, bitsFlags, nonnegativeImmediate, nonnegative, stringBytes, inBounds]

private def lowerBinSegments (ctx : Context) :
    List BeamArg → Option (List BinSegment × List FullBeam.Src)
  | [] => some ([], [])
  | kind :: segment :: unit :: flags :: value :: size :: rest => do
    -- The segment index and unit are encoded as integer operands.
    let _ ← nonnegativeImmediate segment
    let unit ← nonnegativeImmediate unit
    let (segment, args) ← lowerBinSegment ctx (← atomName ctx.module kind) unit flags value size
    let (tail, restArgs) ← lowerBinSegments ctx rest
    return (segment :: tail, args ++ restArgs)
  | _ => none

/-- `bs_start_match4` (170) with `no_fail` or `resume` is `bsStartMatchNoFail`. For `resume` OTP 29.1.2
requires a match context (`beam_validator`), and on a context the start returns the context itself, as the
move of the 64-bit loader and the `no_fail` of the 32-bit one (`ops.tab`) do. On a bitstring `resume` makes a
new context here, as `no_fail` does. The 64-bit loader would move the bitstring, but the validator rejects
that program. On any other operand the start is `.malformed`. -/
private def lowerBits (ctx : Context) (op : Nat) (args : List BeamArg) : Option FullBeam.Instr :=
  match op, args with
  | 166, [fail, src, .Unsigned _, dst] => do
    return .exec .bsStartMatch [← ctx.src src] [← register dst] (← ctx.failTarget fail)
  | 170, [fail, .Unsigned _, src, dst] => do
    match fail with
    | .Atom i =>
      if ctx.module.atoms.val[i.val]? = some "no_fail" ∨ ctx.module.atoms.val[i.val]? = some "resume" then
        return .exec .bsStartMatchNoFail [← ctx.src src] [← register dst]
      else none
    | _ => return .exec .bsStartMatch [← ctx.src src] [← register dst] (← ctx.failTarget fail)
  | 117, [fail, ctxArg, .Unsigned _, size, .Unsigned unit, flags, dst] => do
    let (endian, signed) ← bitsFlags ctx flags
    return .exec (.bsGetInteger unit.val endian signed)
      [← ctx.src ctxArg, ← ctx.src size] [← register dst] (← ctx.failTarget fail)
  | 119, [fail, ctxArg, .Unsigned _, size, .Unsigned unit, flags, dst] => do
    let _ ← bitsFlags ctx flags
    if atomName ctx.module size = some "all" then
      return .exec (.bsGetBinaryAll unit.val) [← ctx.src ctxArg] [← register dst]
        (← ctx.failTarget fail)
    return .exec (.bsGetBinary unit.val)
      [← ctx.src ctxArg, ← ctx.src size] [← register dst] (← ctx.failTarget fail)
  | 120, [fail, ctxArg, size, .Unsigned unit, flags] => do
    let _ ← bitsFlags ctx flags
    return .exec (.bsSkip unit.val) [← ctx.src ctxArg, ← ctx.src size] [] (← ctx.failTarget fail)
  | 121, [fail, ctxArg, .Unsigned width] => do
    return .exec (.bsEnsure width.val none) [← ctx.src ctxArg] [] (← ctx.failTarget fail)
  | 131, [fail, ctxArg, .Unsigned unit] => do
    return .exec (.bsEnsure 0 (some unit.val)) [← ctx.src ctxArg] [] (← ctx.failTarget fail)
  | 132, [fail, ctxArg, .Unsigned width, .Unsigned offset] => do
    let byteCount := (width.val + 7) / 8
    let bytes ← stringBytes ctx offset.val byteCount
    let expected : BitSlice := ⟨(BitSlice.ofBytes bytes).bits.take width.val⟩
    return .exec (.bsMatchBits expected) [← ctx.src ctxArg] [] (← ctx.failTarget fail)
  | 165, [ctxArg, dst, .Unsigned _] => do
    return .exec .bsGetTail [← ctx.src ctxArg] [← register dst]
  | 167, [ctxArg, dst, .Unsigned _] => do
    return .exec .bsGetPosition [← ctx.src ctxArg] [← register dst]
  | 168, [ctxArg, pos] => do
    return .exec .bsSetPosition [← ctx.src ctxArg, ← ctx.src pos] []
  | 177, [fail, _, .Unsigned _, .Unsigned _, dst, .List args] => do
    let (segments, args) ← lowerBinSegments ctx args.val
    return .exec (.bsCreateBin segments) args [← register dst] (← ctx.failTarget fail)
  | _, _ => none

/-- The declaration of a record of this module from its `Recs` chunk. -/
def Context.layoutNamed (ctx : Context) (nameAtom : Nat) : Option RecordLayout := do
  let record ← ctx.module.records.val.find? fun r =>
    atomId ctx.link ctx.module r.name_atom.val == some nameAtom
  let defaults ← (record.field_atoms.val.zip record.field_defaults.val).mapM
    fun (key, value) => do
      let field ← atomId ctx.link ctx.module key.val
      -- A field without a default must be set at creation (OTP `novalue`).
      let value ← match value with
        | none => some none
        | some value => (immediate ctx.link ctx.module ctx.literals value).map some
      return (field, value)
  return ⟨ctx.modAtom, nameAtom, if record.exported then .exportedFields else .privateFields,
    defaults⟩

/-- A local creation names a record of this module by atom
(`gen.create_local_record`, OTP 29.1.2 `generators.tab:255`); the exported
flag is not checked. -/
def Context.recordLayout (ctx : Context) (arg : BeamArg) : Option RecordLayout := do
  let nameAtom ← match arg with
    | .Atom i =>
      if ctx.module.atoms.val[i.val]? = some "_" then none else ctx.atom arg
    | _ => none
  ctx.layoutNamed nameAtom

/-- A `{M, N}` creation (`erl_create_native_record`, `erl_record.c:344`) uses the
exported declaration of `(M, N)`; an undeclared or unexported one raises
`{badrecord, {M, N}}`. -/
def exportedLayout (layout : Option RecordLayout) : Option RecordLayout :=
  layout.filter fun layout => layout.visibility == .exportedFields

/-- The `{M, N}` creation instruction: a record of this module resolves here; a record of
another module is left pending until the whole program is linked
(`LiftSourceNames.projectModules`). -/
def Context.createExternal (ctx : Context) (modAtom nameAtom : Nat) (keys : List Nat) : Prim :=
  if modAtom = ctx.modAtom then .createRecord (exportedLayout (ctx.layoutNamed nameAtom)) modAtom nameAtom keys
  else .createRecordPending modAtom nameAtom keys

private def lowerStructured (ctx : Context) (op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op, args with
  | 154, [fail, map, dst, .Unsigned _, .List changes]
  | 155, [fail, map, dst, .Unsigned _, .List changes] => do
    let _ ← pairs changes.val
    return .exec (if op = 154 then .putMapAssoc else .putMapExact)
      ((← ctx.src map) :: (← changes.val.mapM ctx.src)) [← register dst] (← ctx.failTarget fail)
  | 156, [fail, map] => do
    -- A field guard with no requested keys tests only that the operand is a map.
    let failure ← (← ctx.failTarget fail)
    return .exec .hasMapFields [← ctx.src map] [] (some failure)
  | 157, [fail, map, .List keys] => do
    return .exec .hasMapFields ((← ctx.src map) :: (← keys.val.mapM ctx.src))
      [] (← ctx.failTarget fail)
  | 158, [fail, map, .List fields] => do
    let fields ← pairs fields.val
    return .exec .getMapElements ((← ctx.src map) :: (← fields.mapM (ctx.src ∘ Prod.fst)))
      (← fields.mapM (register ∘ Prod.snd)) (← ctx.failTarget fail)
  | 188, [fail, record, .List fields] => do
    let fields ← pairs fields.val
    return .exec (.getRecordElements (← fields.mapM (ctx.atom ∘ Prod.fst)))
      [← ctx.src record] (← fields.mapM (register ∘ Prod.snd)) (← ctx.failTarget fail)
  -- OTP 29.1.2 `ops.tab`: creation with an atom id is local, with a `{M, N}`
  -- id external; an update (`Src=xy`) ignores the id.
  | 189, [fail, id, record, dst, .Unsigned _, .List fields] => do
    let fields ← pairs fields.val
    let keys ← fields.mapM (ctx.atom ∘ Prod.fst)
    let values ← fields.mapM (ctx.src ∘ Prod.snd)
    let dst ← register dst
    let fail ← ctx.failTarget fail
    match record with
    | .Nil =>
      match id with
      | .LiteralRef i => do
        let .tuple [.atom modAtom, .atom nameAtom] ← ctx.literals[i.val]?.join | none
        pure (.exec (ctx.createExternal modAtom nameAtom keys) values [dst] fail)
      | _ => pure (.exec (.putRecord (← ctx.recordLayout id) true keys) values [dst] fail)
    | _ => pure (.exec (.updateNativeRecord keys) (.reg (← register record) :: values) [dst] fail)
  | 181, [.Atom _, .Unsigned size, record, dst, .List updates] => do
    let updates ← pairs updates.val
    let indices ← updates.mapM fun (index, _) =>
      match index with
      | .Unsigned i => if 0 < i.val ∧ i.val ≤ size.val then some (i.val - 1) else none
      | _ => none
    return .exec (.updateRecord size.val indices)
      ((← ctx.src record) :: (← updates.mapM (ctx.src ∘ Prod.snd))) [← register dst]
  | _, _ => none

-- F-A: frame management / type tests / timeout (OTP 29.1.2)

/-- The heap need of `test_heap` and `allocate_heap`, as the OTP 29.1.2 loader
computes it (`erts/emulator/beam/beam_file.c:2230-2278`,
`marshal_allocation_list`). An allocation list has at most three entries; kind 0
counts words, kind 1 floats (`FLOAT_SIZE_OBJECT` = 2 words on 64-bit targets,
`erl_term.h:526`) and kind 2 funs (`ERL_FUN_SIZE` = 2 words, `erl_fun.h:65-99`).
The loader rejects any other kind and any sum above `ERTS_SINT32_MAX`. -/
def allocationWords (items : List (U32 × U32)) : Option Nat :=
  if items.length ≤ 3 then go items 0 else none
where
  go : List (U32 × U32) → Nat → Option Nat
    | [], sum => some sum
    | (kind, number) :: rest, sum => do
      if number.val > 2147483647 / 3 then none else
      let size ← match kind.val with
        | 0 => some 1
        | 1 => some 2
        | 2 => some 2
        | _ => none
      let total := sum + size * number.val
      if total > 2147483647 then none else go rest total

def heapNeed : BeamArg → Option Nat
  | .Unsigned words => some words.val
  | .AllocList items => allocationWords items.val
  | _ => none

/-- `init_yregs` names plain Y registers only (`beam_validator.erl:429-437`). -/
def yRegister : BeamArg → Option Nat
  | .YReg r => if r.val < 1024 then some (1024 + r.val) else none
  | _ => none

/-- A type test branches to a real label: `beam_validator:type_test/4` rejects
the exception label 0 (`beam_validator.erl:1917-1921`). -/
private def typeTest (ctx : Context) (test : TypeTest) (fail : BeamArg)
    (args : List BeamArg) : Option FullBeam.Instr := do
  return .exec (.typeTest test) (← args.mapM ctx.src) [] (some (← ctx.jumpTarget fail))

/-- Native-record tests load only with a register operand (`emu/ops.tab:1631-1664`). -/
private def registerOperand (arg : BeamArg) : Option BeamArg :=
  (register arg).map fun _ => arg

private def lowerFrameAndTypes (ctx : Context) (op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op, args with
  -- `allocate_heap` 13 is `allocate` (inert in this machine, see opcode 12)
  -- followed by the heap test of `test_heap` (`genop.tab:98-103`).
  | 13, [.Unsigned _, heap, .Unsigned _] => do
    return .exec (.gcSafepoint (← heapNeed heap)) [] []
  | 22, [] => some (.exec .recvTimeout [] [])
  | 172, [.List regs] => do
    let dsts ← regs.val.mapM yRegister
    return .exec (.nilFill dsts.length) [] dsts
  | 45, [fail, src] => typeTest ctx .integer fail [src]
  | 46, [fail, src] => typeTest ctx .float fail [src]
  | 47, [fail, src] => typeTest ctx .number fail [src]
  | 49, [fail, src] => typeTest ctx .pid fail [src]
  | 50, [fail, src] => typeTest ctx .reference fail [src]
  | 51, [fail, src] => typeTest ctx .port fail [src]
  | 53, [fail, src] => typeTest ctx .binary fail [src]
  | 55, [fail, src] => typeTest ctx .list fail [src]
  | 77, [fail, src] => typeTest ctx .function fail [src]
  | 114, [fail, src] => typeTest ctx .boolean fail [src]
  | 115, [fail, src, arity] => typeTest ctx .functionArity fail [src, arity]
  | 129, [fail, src] => typeTest ctx .bitstring fail [src]
  -- The emulator compares the arity word and then reads element 1, so a
  -- zero arity is outside the instruction (`instrs.tab:1023-1030`).
  | 159, [fail, src, .Unsigned arity, tag@(.Atom _)] => do
    if arity.val = 0 then none else
      typeTest ctx (.taggedTuple arity.val (← ctx.atom tag)) fail [src]
  | 186, [fail, src] => do
    typeTest ctx .anyNativeRecord fail [← registerOperand src]
  | 187, [fail, src, modArg@(.Atom _), nameArg@(.Atom _)] => do
    typeTest ctx (.nativeRecord (← ctx.atom modArg) (← ctx.atom nameArg)) fail
      [← registerOperand src]
  | 190, [fail, src, scope] => do
    let scopeName ← atomName ctx.module scope
    typeTest ctx (.recordAccessible (if scopeName = "external" then none else some ctx.modAtom))
      fail [← registerOperand src]
  | _, _ => none

-- F-B: float group (OTP 29.1.2 genop 96–102; 94/95 are obsolete and rejected).

/-- Float registers `{fr,N}` with `N < MAX_REG` (`beam_file.c`, tag `z`/2)
occupy slots after the X/Y registers and the match-context scratch slot. -/
def floatRegister : BeamArg → Option Nat
  | .FReg r => if r.val < 1024 then some (2049 + r.val) else none
  | _ => none

/-- The `p` operand: a label operand of zero, meaning no failure label. -/
private def noFail : BeamArg → Bool
  | .Label v => v.val = 0
  | _ => false

private def floatOp : Nat → Option FloatOp
  | 98 => some .add
  | 99 => some .sub
  | 100 => some .mul
  | 101 => some .div
  | _ => none

/-- OTP 29.1.2 `ops.tab` (emu and JIT):
`fmove Arg=l Dst=d => fstore`, `fmove Arg=dq Dst=l => fload`,
`fconv` from a register, literal, integer, atom or nil,
`fadd p FR1 FR2 FR3 => i_fadd …` (likewise `fsub`/`fmul`/`fdiv`) and
`fnegate p FR1 FR2 => i_fnegate …`. A nonzero failure label matches no
transformation and the loader rejects the module. -/
private def lowerFloat (ctx : Context) (op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op, args with
  | 96, [src, dst] =>
    match floatRegister src, floatRegister dst with
    | some fr, none => do
      return .exec .floatBox [.reg fr] [← register dst]
    | none, some fr => do
      let src ← match src with
        | .XReg _ | .YReg _ | .TypedReg .. | .LiteralRef _ => ctx.src src
        | _ => none
      return .exec .floatLoad [src] [fr]
    | _, _ => none
  | 97, [src, dst] => do
    let fr ← floatRegister dst
    let src ← match src with
      | .FReg _ | .Label _ | .List _ | .AllocList _ => none
      | _ => ctx.src src
    return .exec .floatFromTerm [src] [fr]
  | 102, [fail, a, dst] => do
    if !noFail fail then none else
    return .exec .floatNegate [.reg (← floatRegister a)] [← floatRegister dst]
  | op, [fail, a, b, dst] => do
    let kind ← floatOp op
    if !noFail fail then none else
    return .exec (.floatArith kind) [.reg (← floatRegister a), .reg (← floatRegister b)]
      [← floatRegister dst]
  | _, _ => none

-- F-B: bitstring group.

/-- OTP 29.1.2 `ops.tab` (emu and JIT): the UTF, float and writable-buffer
match instructions take a real failure label (`Fail=f`) and a match context
in an X or Y register. `bs_skip_utf*` read and discard. `bs_get_utf32` is a
32-bit integer read followed by `i_bs_validate_unicode_retract`. `bs_init_writable`
replaces x0 with an empty writable bitstring, using x0 only as a size hint
(`erts_bs_init_writable`, `erl_bits.c:2021`). -/
private def lowerBitsExtra (ctx : Context) (op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  let realFail (fail : BeamArg) : Option (Option Nat) := (ctx.jumpTarget fail).map some
  let context (ms : BeamArg) : Option FullBeam.Src := (register ms).map .reg
  match op, args with
  | 138, [fail, ms, .Unsigned _, .Unsigned _, dst] => do
    return .exec (.bsGetUtf .utf8 false) [← context ms] [← register dst] (← realFail fail)
  | 139, [fail, ms, .Unsigned _, .Unsigned _] => do
    return .exec (.bsGetUtf .utf8 true) [← context ms] [] (← realFail fail)
  | 140, [fail, ms, .Unsigned _, flags, dst] => do
    let (endian, _) ← bitsFlags ctx flags
    return .exec (.bsGetUtf (.utf16 endian) false) [← context ms] [← register dst]
      (← realFail fail)
  | 141, [fail, ms, .Unsigned _, flags] => do
    let (endian, _) ← bitsFlags ctx flags
    return .exec (.bsGetUtf (.utf16 endian) true) [← context ms] [] (← realFail fail)
  | 142, [fail, ms, .Unsigned _, flags, dst] => do
    let (endian, _) ← bitsFlags ctx flags
    return .exec (.bsGetUtf (.utf32 endian) false) [← context ms] [← register dst]
      (← realFail fail)
  | 143, [fail, ms, .Unsigned _, flags] => do
    let (endian, _) ← bitsFlags ctx flags
    return .exec (.bsGetUtf (.utf32 endian) true) [← context ms] [] (← realFail fail)
  | 118, [fail, ms, .Unsigned _, size, .Unsigned unit, flags, dst] => do
    let (endian, _) ← bitsFlags ctx flags
    return .exec (.bsGetFloat unit.val endian) [← context ms, ← ctx.src size]
      [← register dst] (← realFail fail)
  | 133, [] => some (.exec .move [.lit (.bitstring ⟨[]⟩)] [0])
  | _, _ => none

-- F-B: tuple and record group.

/-- OTP 29.1.2 `ops.tab`: `set_tuple_element s S P` stores into the tuple
held in an X/Y register; and `get_record_field Fail Src Id Field Dst` with an
atom id (`_` or a local record name) or a `{Module, Name}` literal. -/
private def lowerRecords (ctx : Context) (op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op, args with
  | 67, [src, tuple, .Unsigned index] => do
    let slot ← register tuple
    return .exec (.tupleSet index.val) [.reg slot, ← ctx.src src] [slot]
  | 191, [fail, src, id, field, dst] => do
    let ref ← match id with
      | .Atom i =>
        if ctx.module.atoms.val[i.val]? = some "_" then some .any
        else (ctx.atom id).map .local
      | .LiteralRef i => do
        let .tuple [.atom modAtom, .atom nameAtom] ← ctx.literals[i.val]?.join | none
        some (.external modAtom nameAtom)
      | _ => none
    return .exec (.getRecordField ref (← ctx.atom field)) [← ctx.src src]
      [← register dst] (← ctx.failTarget fail)
  | _, _ => none

private def comparison : Nat → Option Comparison
  | 39 => some .lt
  | 40 => some .ge
  | 41 => some .eq
  | 42 => some .ne
  | 44 => some .neExact
  | _ => none

private def lowerComparison (ctx : Context) (op : Nat) : List BeamArg → Option FullBeam.Instr
  | [fail, a, b] => do
    let kind ← comparison op
    return .exec (.requireComparison kind ctx.link.names)
      [← ctx.src a, ← ctx.src b] [] (← ctx.failTarget fail)
  | _ => none

/-- `nif_start` (opcode 179, no operands) of the function it opens: the stub `M:F/A` with `M`
the module's own atom and `F`, `A` from the nearest `func_info` before it, its arguments
`x0 .. x(A-1)`, as `lift.rs` `lift_nif_start` (`mc.mod_atom`, `fi.fun_atom`, `fi.arity`). -/
private def lowerNifStart (ctx : Context) (pc : Nat) : Option FullBeam.Instr := do
  let index ← ctx.offsets.findIdx? (· = pc)
  let info ← ((ctx.module.code.val.take index).reverse.find? (·.opcode.val = 2))
  let [.Atom _, .Atom funArg, .Unsigned arity] := info.args.val | none
  let funAtom ← atomId ctx.link ctx.module funArg.val
  return .nifStart ctx.modAtom funAtom (← arguments arity.val)

private def lowerSingle (ctx : Context) (pc op : Nat) (args : List BeamArg) :
    Option FullBeam.Instr :=
  match op with
  | 1 => do
    let [.Unsigned _] := args | none
    some (inert pc)
  -- The reference machine stores Y slots in its frame. Frame management is
  -- implicit in calls and returns, while instructions still use separate Y slots.
  | 12 => do
    let [.Unsigned _, .Unsigned _] := args | none
    some (inert pc)
  | 18 => do
    let [.Unsigned _] := args | none
    some (inert pc)
  | 153 => do
    let [_] := args | none
    some (inert pc)
  -- `on_load` (149, no operands) marks the module's on-load function. It has no effect in the
  -- function body: `lift.rs` lifts it to nothing, as it does `line`.
  | 149 => do
    let [] := args | none
    some (inert pc)
  | 179 => do
    let [] := args | none
    lowerNifStart ctx pc
  | 183 => do
    let [_, _] := args | none
    some (inert pc)
  | 184 => do
    let [_, _, _, _] := args | none
    some (inert pc)
  | 2 => do -- func_info
    let [.Atom _, .Atom _, .Unsigned _] := args | none
    some (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))
  | 3 => do
    let [] := args | none
    some (inert pc)                          -- int_code_end, beyond final instruction
  | 4 => do
    let [.Unsigned n, target] := args | none
    callLocal ctx n target (.keep 0)
  | 5 => do
    let [.Unsigned n, target, .Unsigned _] := args | none
    callLocal ctx n target .tail
  | 6 => do
    let [.Unsigned n, target] := args | none
    callLocal ctx n target .tail
  | 7 => do
    let [.Unsigned n, .Unsigned i] := args | none
    callExt ctx n i (.keep 0)
  | 8 => do
    let [.Unsigned n, .Unsigned i, .Unsigned _] := args | none
    callExt ctx n i .tail
  | 78 => do
    let [.Unsigned n, .Unsigned i] := args | none
    callExt ctx n i .tail
  | 9 => do
    let [.Unsigned i, dst] := args | none
    lowerBif0 ctx i dst
  | 10 => do
    let [fail, .Unsigned i, a, dst] := args | none
    lowerBif ctx (← ctx.failTarget fail) i [a] dst
  | 11 => do
    let [fail, .Unsigned i, a, b, dst] := args | none
    lowerBif ctx (← ctx.failTarget fail) i [a, b] dst
  | 185 => do
    let [fail, .Unsigned i, a, b, c, dst] := args | none
    lowerBif ctx (← ctx.failTarget fail) i [a, b, c] dst
  | 124 => do
    let [fail, .Unsigned _, .Unsigned i, a, dst] := args | none
    lowerBif ctx (← ctx.failTarget fail) i [a] dst
  | 125 => do
    let [fail, .Unsigned _, .Unsigned i, a, b, dst] := args | none
    lowerBif ctx (← ctx.failTarget fail) i [a, b] dst
  | 152 => do
    let [fail, .Unsigned _, .Unsigned i, a, b, c, dst] := args | none
    lowerBif ctx (← ctx.failTarget fail) i [a, b, c] dst
  | 16 => do
    let [heap, .Unsigned _] := args | none
    some (.exec (.gcSafepoint (← heapNeed heap)) [] [])
  | 17 => do
    let [dst] := args | none
    return .exec .move [.lit .nil] [← register dst]
  | 19 => do
    let [] := args | none
    some (.ret (.reg 0))
  | 20 => do
    let [] := args | none
    some (.exec .send [.reg 0, .reg 1] [0])
  | 21 => do
    let [] := args | none
    some (.exec .removeMessage [] [])
  | 23 => do
    let [fail, dst] := args | none
    return .exec .loopRec [] [← register dst] (some (← ctx.jumpTarget fail))
  | 25 => do
    let [resume] := args | none
    return .wait (← ctx.jumpTarget resume)
  | 26 => do
    let [resume, duration] := args | none
    return .waitTimeout (← ctx.jumpTarget resume) (← ctx.src duration)
  | 43 => do
    let [fail, a, b] := args | none
    return .exec .requireExact [← ctx.src a, ← ctx.src b] [] (← ctx.failTarget fail)
  | 61 => do
    let [target] := args | none
    return .jump (← ctx.jumpTarget target)
  | 62 => do
    let [slot, target] := args | none
    return .catchEnter (← register slot) (← ctx.jumpTarget target)
  | 63 => do
    let [slot] := args | none
    return .catchEnd (← register slot)
  | 64 => do
    let [src, dst] := args | none
    return .exec .move [← ctx.src src] [← register dst]
  | 66 => do
    let [src, .Unsigned index, dst] := args | none
    return .exec (.tupleGet index.val) [← ctx.src src] [← register dst]
  | 162 => do
    let [src, dst] := args | none
    return .exec .consHead [← ctx.src src] [← register dst]
  | 163 => do
    let [src, dst] := args | none
    return .exec .consTail [← ctx.src src] [← register dst]
  | 164 => do
    let [dst, .List values] := args | none
    return .exec .makeTuple (← values.val.mapM ctx.src) [← register dst]
  | 75 => do
    let [.Unsigned n] := args | none
    return .callFun (.reg n.val) (← arguments n.val) (.keep 0)
  | 104 => do
    let [slot, target] := args | none
    return .tryEnter (← register slot) (← ctx.jumpTarget target)
  | 105 => do
    let [slot] := args | none
    return .tryEnd (← register slot)
  | 106 => do
    let [slot] := args | none
    return .tryCase (← register slot)
  | 107 => do
    let [arg] := args | none
    return .tryCaseEnd (← ctx.src arg)
  | 108 => do
    let [trace, reason] := args | none
    return .exec .reRaise [← ctx.src trace, ← ctx.src reason] []
  | 112 => do
    let [.Unsigned n] := args | none
    return .apply (.reg n.val) (.reg (n.val + 1)) (← arguments n.val) (.keep 0)
  | 113 => do
    let [.Unsigned n, .Unsigned _] := args | none
    return .apply (.reg n.val) (.reg (n.val + 1)) (← arguments n.val) .tail
  | 160 => do
    let [] := args | none
    some (.exec .buildStacktrace [.reg 0] [0])
  | 161 => do
    let [] := args | none
    some (.exec .rawRaise [.reg 0, .reg 1, .reg 2] [0])
  | 171 => do
    let [.Unsigned index, dst, .List captured] := args | none
    let f ← ctx.module.funs.val[index.val]?
    if captured.length ≠ f.num_free.val then none else
      let funRef := FunRef.local ctx.modAtom f.index.val (f.arity.val - f.num_free.val)
      return .exec (.makeFun funRef) (← captured.val.mapM ctx.src) [← register dst]
  | 173 => do
    let [marker, reference] := args | none
    return .exec .recvMarkerBind [← ctx.src marker, ← ctx.src reference] []
  | 174 => do
    let [reference] := args | none
    return .exec .recvMarkerClear [← ctx.src reference] []
  | 175 => do
    let [dst] := args | none
    return .exec .recvMarkerReserve [] [← register dst]
  | 176 => do
    let [reference] := args | none
    return .exec .recvMarkerUse [← ctx.src reference] []
  | 178 => do
    let [_, .Unsigned n, f] := args | none
    return .callFun (← ctx.src f) (← arguments n.val) (.keep 0)
  -- `<|>` nests to the right, so only the last group may stay unreduced on
  -- symbolic operands: the frame and type-test group, whose lowering
  -- `Top/LoaderShape` unfolds, comes last. The groups take disjoint opcodes.
  | _ => lowerComparison ctx op args <|> lowerBits ctx op args <|> lowerStructured ctx op args
      <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|> lowerRecords ctx op args
      <|> lowerFrameAndTypes ctx op args

private inductive MatchCommand where
  | ensure (width : Nat) (unit : Option Nat)
  | get (binary : Bool) (flags size : BeamArg) (unit : Nat) (dst : BeamArg)
  | skip (size : BeamArg)
  | tail (dst : BeamArg)
  | equal (width value : Nat)

private def matchCommands (m : BeamModule) : List BeamArg → Option (List MatchCommand)
  | [] => some []
  | cmd :: rest =>
    match atomName m cmd, rest with
    | some "ensure_at_least", .Unsigned width :: .Unsigned unit :: rest =>
      (matchCommands m rest).map (.ensure width.val (some unit.val) :: ·)
    | some "ensure_exactly", .Unsigned width :: rest =>
      (matchCommands m rest).map (.ensure width.val none :: ·)
    | some "integer", .Unsigned _ :: flags :: size :: .Unsigned unit :: dst :: rest =>
      (matchCommands m rest).map (.get false flags size unit.val dst :: ·)
    | some "binary", .Unsigned _ :: flags :: size :: .Unsigned unit :: dst :: rest =>
      (matchCommands m rest).map (.get true flags size unit.val dst :: ·)
    | some "skip", size :: rest =>
      (matchCommands m rest).map (.skip size :: ·)
    | some "get_tail", _ :: _ :: dst :: rest =>
      (matchCommands m rest).map (.tail dst :: ·)
    | some "=:=", _ :: .Unsigned width :: .Unsigned value :: rest =>
      if width.val ≤ 64 ∧ value.val < 2 ^ width.val then
        (matchCommands m rest).map (.equal width.val value.val :: ·)
      else none
    | _, _ => none
termination_by args => args.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- X and Y register operands address only the first 2048 slots. The scratch
slot snapshots the match context across writes to operand registers. -/
private def matchContextSlot : Nat := 2048

private def lowerMatchCommand (ctx : Context) (fail : Option Nat) :
    MatchCommand → Option FullBeam.Instr
  | .ensure width unit => some (.exec (.bsEnsure width unit) [.reg matchContextSlot] [] fail)
  | .get binary flags size unit dst => do
    let (endian, signed) ← bitsFlags ctx flags
    let op := if binary then .bsGetBinary unit else .bsGetInteger unit endian signed
    return .exec op [.reg matchContextSlot, ← ctx.src size] [← register dst]
  | .skip size => do
    return .exec (.bsSkip 1) [.reg matchContextSlot, ← ctx.src size] []
  | .tail dst => do
    return .exec .bsGetTail [.reg matchContextSlot] [← register dst]
  | .equal width value =>
    some (.exec (.bsMatchBits (BitSlice.encodeInteger .big width value))
      [.reg matchContextSlot] [] fail)

/-- `loop_rec_end` advances the mailbox cursor and then jumps. Its two
operations occupy consecutive points in the reference program. A combined
bit match similarly reserves one step for its context and one per command. -/
def instructionWidth (m : BeamModule) (ins : BeamInstr) : Nat :=
  match ins.opcode.val, ins.args.val with
  | 24, _ => 2
  | 182, [_, _, .List args] => 1 + ((matchCommands m args.val).map List.length).getD 0
  | _, _ => 1

def lowerInstruction (ctx : Context) (pc : Nat) (ins : BeamInstr) :
    Option (List FullBeam.Instr) :=
  match ins.opcode.val, ins.args.val with
  | 24, [target] => return [.exec .recvNext [] [], .jump (← ctx.jumpTarget target)]
  | 182, [fail, context, .List args] => do
    let fail ← ctx.failTarget fail
    let context ← ctx.src context
    let commands ← matchCommands ctx.module args.val
    return .exec .move [context] [matchContextSlot] :: (← commands.mapM (lowerMatchCommand ctx fail))
  | op, args => (lowerSingle ctx pc op args).map fun i => [i]

theorem lower_move (ctx : Context) (pc : Nat) (ins : BeamInstr) (src dst : BeamArg)
    (op : ins.opcode.val = 64) (args : ins.args.val = [src, dst]) :
    lowerInstruction ctx pc ins = ((do return .exec .move [← ctx.src src] [← register dst]) :
        Option FullBeam.Instr).map (· :: []) := by
  simp only [lowerInstruction, op, args, lowerSingle]

theorem lower_gc_bif2 (ctx : Context) (pc : Nat) (ins : BeamInstr)
    (label : BeamArg) (live index : U64) (src₁ src₂ dst : BeamArg)
    (op : ins.opcode.val = 125)
    (args : ins.args.val = [label, .Unsigned live, .Unsigned index, src₁, src₂, dst]) :
    lowerInstruction ctx pc ins =
      ((ctx.failTarget label).bind fun fail => lowerBif ctx fail index [src₁, src₂] dst).map
        (· :: []) := by
  simp only [lowerInstruction, op, args, lowerSingle]
  rfl

theorem lower_loop_rec_end (ctx : Context) (pc : Nat) (ins : BeamInstr) (label : BeamArg)
    (op : ins.opcode.val = 24) (args : ins.args.val = [label]) :
    lowerInstruction ctx pc ins = (do return [.exec .recvNext [] [],
      .jump (← ctx.jumpTarget label)]) := by
  simp [lowerInstruction, op, args]


/-! ### The F0 opcodes lower (`DECODE-PROJ` on the narrow build) -/

theorem lower_label_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (v : U64)
    (op : ins.opcode.val = 1) (args : ins.args.val = [.Unsigned v]) :
    (lowerInstruction ctx pc ins).isSome := by
  simp [lowerInstruction, op, args, lowerSingle]

theorem lower_func_info_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (a b : U32) (u : U64)
    (op : ins.opcode.val = 2) (args : ins.args.val = [.Atom a, .Atom b, .Unsigned u]) :
    (lowerInstruction ctx pc ins).isSome := by
  simp [lowerInstruction, op, args, lowerSingle]

theorem lower_int_code_end_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr)
    (op : ins.opcode.val = 3) (args : ins.args.val = []) :
    (lowerInstruction ctx pc ins).isSome := by
  simp [lowerInstruction, op, args, lowerSingle]

theorem lower_return_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr)
    (op : ins.opcode.val = 19) (args : ins.args.val = []) :
    (lowerInstruction ctx pc ins).isSome := by
  simp [lowerInstruction, op, args, lowerSingle]

theorem lower_line_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (a : BeamArg)
    (op : ins.opcode.val = 153) (args : ins.args.val = [a]) :
    (lowerInstruction ctx pc ins).isSome := by
  simp [lowerInstruction, op, args, lowerSingle]

theorem lower_test_heap_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (heap : BeamArg) (live : U64)
    (op : ins.opcode.val = 16) (args : ins.args.val = [heap, .Unsigned live])
    (need : (heapNeed heap).isSome) :
    (lowerInstruction ctx pc ins).isSome := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp need
  simp [lowerInstruction, op, args, lowerSingle, hw]

theorem lower_move_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (src dst : BeamArg)
    (op : ins.opcode.val = 64) (args : ins.args.val = [src, dst])
    (hsrc : (ctx.src src).isSome) (hdst : (register dst).isSome) :
    (lowerInstruction ctx pc ins).isSome := by
  rw [lower_move ctx pc ins src dst op args]
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsrc
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdst
  simp [hs, hd]

theorem lower_call_ext_only_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (n i : U64)
    (op : ins.opcode.val = 78) (args : ins.args.val = [.Unsigned n, .Unsigned i])
    {modAtom funAtom : Nat} (imported : ctx.import i.val = some (modAtom, funAtom, n.val))
    (small : n.val ≤ 255) :
    (lowerInstruction ctx pc ins).isSome := by
  simp [lowerInstruction, op, args, lowerSingle, callExt, imported, arguments, small]

/-- A local tail call (`call_last` 5, `call_only` 6) lowers when its label resolves to the
position after a `func_info` of its arity. -/
theorem lower_call_local_isSome (ctx : Context) (pc : Nat) (ins : BeamInstr) (n : U64) (lab : U32)
    (shape : ins.opcode.val = 5 ∧ (∃ z, ins.args.val = [.Unsigned n, .Label lab, .Unsigned z]) ∨
      ins.opcode.val = 6 ∧ ins.args.val = [.Unsigned n, .Label lab] ∨
      ins.opcode.val = 4 ∧ ins.args.val = [.Unsigned n, .Label lab])
    {index : Nat} {info : BeamInstr} {x y : U32} {declared : U64}
    (nz : lab.val ≠ 0) (tgt : target ctx.module lab.val = some index) (inz : index ≠ 0)
    (infoAt : ctx.module.code.val[index - 1]? = some info)
    (iargs : info.args.val = [.Atom x, .Atom y, .Unsigned declared]) (iop : info.opcode.val = 2)
    (decl : declared.val = n.val) (off : index < ctx.offsets.size) (small : n.val ≤ 255) :
    (lowerInstruction ctx pc ins).isSome := by
  have body : ∀ mode, (callLocal ctx n (.Label lab) mode).isSome := by
    intro mode
    simp [callLocal, nz, tgt, inz, infoAt, iargs, iop, decl, off, arguments, small]
  rcases shape with ⟨op, z, args⟩ | ⟨op, args⟩ | ⟨op, args⟩
  · simpa [lowerInstruction, op, args, lowerSingle] using body .tail
  · simpa [lowerInstruction, op, args, lowerSingle] using body .tail
  · simpa [lowerInstruction, op, args, lowerSingle] using body (.keep 0)

end BeamcProofs.Frontend
