/-
Native Lean differential-fuzzing runner for the BEAM frontend bridge and
`FullBeamSpec` (`lake exe beam_diff_runner`).

Reads serialized `BeamModule` + decoded `EtfTerm` records produced by
`tools/diff-fuzz/beamc-fuzz-helper decode-beam` (which calls the exact
`beamc_core::beam::decode_module` and `beamc_core::beam::etf::decode_etf`
functions extracted into `BeamcCore.Beam.Funs`), then executes the real
Lean `BeamcProofs.Frontend.etfValue` and the source program of the top-level theorem
(`Top/Pipeline.lean` `SourceProgramOf`): the extracted `lift_prepare` on the module, then
`LiftSourceNames.projectModules` and `canonicalModules`, run by `LiftGuard.sourceStep`.

Differences from the theorem's statement, which the reports state: the module bytes are
decoded and the literal table is decoded to ETF terms by the same extracted
`decode_module` / `decode_etf` compiled natively in the helper (not their Lean models),
the program is the single generated module, and `TracedStep.run` with bounded fuel stands
for the theorem's observation through `resumeStep`.
-/
import BeamcProofs.Frontend.DecodeToFullBeam
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames

open Aeneas Aeneas.Std
open beamc_core beam
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Frontend

namespace BeamcProofs.DiffFuzz.BeamRunner

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexBytesAux : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | a :: b :: rest, acc => do
    let hi ← hexDigitVal a
    let lo ← hexDigitVal b
    parseHexBytesAux rest (UInt8.ofNat (hi * 16 + lo) :: acc)
  | [_], _ => none

private def parseHexBytes (s : String) : Option (List UInt8) :=
  if s == "-" then some [] else parseHexBytesAux s.toList []

private def decodeHexString (s : String) : Option String := do
  let bs ← parseHexBytes s
  String.fromUTF8? (ByteArray.mk bs.toArray)

private def hexChars : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

private def hexEncodeBytes (bs : List UInt8) : String :=
  let chars := bs.foldl (fun acc b =>
    hexChars.getD (b.toNat % 16) '0' :: hexChars.getD (b.toNat / 16) '0' :: acc) []
  String.ofList chars.reverse

private def hexEncodeString (s : String) : String :=
  hexEncodeBytes s.toUTF8.data.toList

private def toHexFixed (n : Nat) (digits : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 16) (hexChars.getD (v % 16) '0' :: acc)
  String.ofList (go digits n [])

private def mkVec {α : Type} (xs : List α) : Option (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

private def u8Of (b : UInt8) : Std.U8 := ⟨BitVec.ofNat 8 b.toNat⟩
private def u16Of (n : Nat) : Std.U16 := ⟨BitVec.ofNat 16 n⟩
private def u32Of (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
private def u64Of (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩
private def i64Of (n : Int) : Std.I64 := ⟨BitVec.ofInt 64 n⟩

structure Cursor where
  toks : Array String
  pos : Nat

private abbrev ParseM := StateT Cursor Option

private def nextTok : ParseM String := fun c =>
  if h : c.pos < c.toks.size then some (c.toks[c.pos], { c with pos := c.pos + 1 })
  else none

private def nextNat : ParseM Nat := do
  let s ← nextTok
  match s.toNat? with
  | some n => pure n
  | none => failure

private def nextInt : ParseM Int := do
  let s ← nextTok
  match s.toInt? with
  | some n => pure n
  | none => failure

private def nextHexStr : ParseM String := do
  let s ← nextTok
  match decodeHexString s with
  | some str => pure str
  | none => failure

private def nextHexU8s : ParseM (List Std.U8) := do
  let s ← nextTok
  match parseHexBytes s with
  | some bs => pure (bs.map u8Of)
  | none => failure

private def parseMany {α : Type} (n : Nat) (p : ParseM α) : ParseM (List α) :=
  match n with
  | 0 => pure []
  | k + 1 => do
    let x ← p
    let xs ← parseMany k p
    pure (x :: xs)

private def parseArgFuel : Nat → ParseM BeamArg
  | 0 => failure
  | fuel + 1 => do
    let tag ← nextTok
    match tag with
    | "LI" => return .LiteralInt (i64Of (← nextInt))
    | "BI" =>
      let bs ← nextHexU8s
      match mkVec bs with
      | some v => return .BigInt v
      | none => failure
    | "AT" => return .Atom (u32Of (← nextNat))
    | "XR" => return .XReg (u32Of (← nextNat))
    | "YR" => return .YReg (u32Of (← nextNat))
    | "FR" => return .FReg (u32Of (← nextNat))
    | "LB" => return .Label (u32Of (← nextNat))
    | "LR" => return .LiteralRef (u32Of (← nextNat))
    | "FB" => return .FloatBits (u64Of (← nextNat))
    | "LS" =>
      let len ← nextNat
      let xs ← parseMany len (parseArgFuel fuel)
      match mkVec xs with
      | some v => return .List v
      | none => failure
    | "AL" =>
      let len ← nextNat
      let xs ← parseMany len (do
        let k ← nextNat
        let v ← nextNat
        pure (u32Of k, u32Of v))
      match mkVec xs with
      | some v => return .AllocList v
      | none => failure
    | "TR" =>
      let r ← nextNat
      let isY ← nextNat
      let ty ← nextNat
      return .TypedReg (u32Of r) (isY != 0) (u32Of ty)
    | "UN" => return .Unsigned (u64Of (← nextNat))
    | "NL" => return .Nil
    | "CH" => return .Char (u32Of (← nextNat))
    | _ => failure

private def parseEtfNode : ParseM etf.EtfNode := do
  let tag ← nextTok
  match tag with
  | "I" => return .Int (i64Of (← nextInt))
  | "B" =>
    let neg ← nextNat
    let bs ← nextHexU8s
    match mkVec bs with
    | some v => return .BigInt (neg != 0) v
    | none => failure
  | "A" => return .Atom (← nextHexStr)
  | "N" => return .Nil
  | "F" => return .FloatBits (u64Of (← nextNat))
  | "T" =>
    let len ← nextNat
    let fs ← parseMany len (do return u32Of (← nextNat))
    match mkVec fs with
    | some v => return .Tuple v
    | none => failure
  | "C" =>
    let h ← nextNat
    let t ← nextNat
    return .Cons (u32Of h) (u32Of t)
  | "Y" =>
    let bs ← nextHexU8s
    let bits ← nextNat
    match mkVec bs with
    | some v => return .Binary v (u64Of bits)
    | none => failure
  | "M" =>
    let len ← nextNat
    let ks ← parseMany len (do return u32Of (← nextNat))
    let vs ← parseMany len (do return u32Of (← nextNat))
    match mkVec ks, mkVec vs with
    | some kv, some vv => return .Map kv vv
    | _, _ => failure
  | "E" =>
    let m ← nextNat; let f ← nextNat; let a ← nextNat
    return .Export (u32Of m) (u32Of f) (u32Of a)
  | "R" =>
    let flags ← nextNat; let m ← nextNat; let nm ← nextNat; let len ← nextNat
    let fs ← parseMany len (do return u32Of (← nextNat))
    let vs ← parseMany len (do return u32Of (← nextNat))
    match mkVec fs, mkVec vs with
    | some fv, some vv =>
      return .NativeRecord (u8Of (UInt8.ofNat flags)) (u32Of m) (u32Of nm) fv vv
    | _, _ => failure
  | _ => failure

private def parseModuleRecord :
    ParseM (String × String × BeamModule × List (Option etf.EtfTerm)) := do
  let hdr ← nextTok
  if hdr != "MOD" then failure
  let id ← nextTok
  let entryFun ← nextHexStr
  let modName ← nextHexStr
  let numAtoms ← nextNat
  let atoms ← parseMany numAtoms nextHexStr
  let numExports ← nextNat
  let exports ← parseMany numExports (do
    let f ← nextNat; let a ← nextNat; let l ← nextNat
    pure (⟨u32Of f, u32Of a, u32Of l⟩ : ExportEntry))
  let numImports ← nextNat
  let imports ← parseMany numImports (do
    let m ← nextNat; let f ← nextNat; let a ← nextNat
    pure (⟨u32Of m, u32Of f, u32Of a⟩ : ImportEntry))
  let numFuns ← nextNat
  let funs ← parseMany numFuns (do
    let f ← nextNat; let a ← nextNat; let l ← nextNat
    let idx ← nextNat; let nf ← nextNat; let u ← nextNat
    pure (⟨u32Of f, u32Of a, u32Of l, u32Of idx, u32Of nf, u32Of u⟩ : FunEntry))
  let numLits ← nextNat
  let etfLits ← parseMany numLits (do
    let okFlag ← nextNat
    if okFlag == 0 then pure none
    else
      let root ← nextNat
      let nNodes ← nextNat
      let nodes ← parseMany nNodes parseEtfNode
      match mkVec nodes with
      | some nv => pure (some (⟨nv, u32Of root⟩ : etf.EtfTerm))
      | none => failure)
  let numRecs ← nextNat
  let recs ← parseMany numRecs (do
    let nm ← nextNat
    let exp ← nextNat
    let nF ← nextNat
    let fAtoms ← parseMany nF (do return u32Of (← nextNat))
    let fDefs ← parseMany nF (do
      let present ← nextNat
      if present == 0 then pure none
      else pure (some (← parseArgFuel 16)))
    match mkVec fAtoms, mkVec fDefs with
    | some fav, some fdv =>
      pure (⟨u32Of nm, exp != 0, fav, fdv⟩ : NativeRecordDef)
    | _, _ => failure)
  let strings ← nextHexU8s
  let numCode ← nextNat
  let code ← parseMany numCode (do
    let op ← nextNat
    let nArgs ← nextNat
    let args ← parseMany nArgs (parseArgFuel 16)
    match mkVec args with
    | some av => pure (⟨u16Of op, av⟩ : BeamInstr)
    | none => failure)
  let emptyBytes ← match mkVec ([] : List Std.U8) with | some v => pure v | none => failure
  let emptyLines ← match mkVec ([] : List LineEntry) with | some v => pure v | none => failure
  let emptyLocals ← match mkVec ([] : List ExportEntry) with | some v => pure v | none => failure
  let emptyFiles ← match mkVec ([] : List String) with | some v => pure v | none => failure
  let emptyNifs ← match mkVec ([] : List (Std.U32 × Std.U32)) with | some v => pure v | none => failure
  let dummyLits ← match mkVec (etfLits.map fun _ => emptyBytes) with
    | some v => pure v | none => failure
  match mkVec atoms, mkVec exports, mkVec imports, mkVec funs, mkVec recs, mkVec code, mkVec strings with
  | some atomsV, some exportsV, some importsV, some funsV, some recsV, some codeV, some stringsV =>
    let m : BeamModule := {
      «name» := modName
      atoms := atomsV
      exports := exportsV
      imports := importsV
      funs := funsV
      literals := dummyLits
      records := recsV
      lines := emptyLines
      type_chunk := emptyBytes
      code := codeV
      max_opcode := u32Of 200
      label_count := u32Of 0
      function_count := u32Of 0
      locals := emptyLocals
      strings := stringsV
      line_files := emptyFiles
      meta_chunk := emptyBytes
      attr_chunk := emptyBytes
      cinf_chunk := emptyBytes
      on_load := none
      nifs := emptyNifs
      code_format := u32Of 0
    }
    pure (id, entryFun, m, etfLits)
  | _, _, _, _, _, _, _ => failure

/-! ## Dynamic Linkage & Standard Erlang BIF Runtime -/

private def baseAtoms : List String := [
  "false", "true", "ok", "error", "undefined", "badarg", "badarith",
  "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
  "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
  "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
  "erlang", "load_nif", "try_clause", "EXIT", "infinity", "timeout_value", "all"
]

private def collectEtfAtoms (lits : List (Option etf.EtfTerm)) : List String :=
  lits.foldl (fun acc opt =>
    match opt with
    | none => acc
    | some t =>
      t.nodes.val.foldl (fun acc2 node =>
        match node with
        | .Atom s => if acc2.contains s then acc2 else acc2 ++ [s]
        | _ => acc2) acc) []

private def buildAtomNames (m : BeamModule) (lits : List (Option etf.EtfTerm)) : List String :=
  let withMod := m.atoms.val.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) baseAtoms
  let extra := collectEtfAtoms lits
  extra.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) withMod

/-- First-order stdlib functions the module-level corpus calls (`diff_beam.py`, v1 section).
The linkage makes them builtins, so the environment answers them like BIFs: here OTP itself
(`tools/diff-fuzz/bif_oracle.py`). beamc compiles the real stdlib code. Functions whose
results depend on map iteration order beyond small maps are left out. -/
private def stdlibPure (modName funName : String) (arity : Nat) : Bool :=
  match modName, funName, arity with
  | "lists", "reverse", 1 | "lists", "reverse", 2 | "lists", "seq", 2 | "lists", "seq", 3 => true
  | "lists", "sort", 1 | "lists", "usort", 1 | "lists", "nth", 2 | "lists", "sum", 1 => true
  | "lists", "max", 1 | "lists", "min", 1 | "lists", "last", 1 | "lists", "append", 2 => true
  | "lists", "flatten", 1 | "lists", "member", 2 | "lists", "keyfind", 3 => true
  | "lists", "zip", 2 | "lists", "duplicate", 2 | "lists", "sublist", 2 => true
  | "lists", "sublist", 3 | "lists", "delete", 2 | "lists", "keysort", 2 | "lists", "split", 2 => true
  | "maps", "get", 2 | "maps", "get", 3 | "maps", "put", 3 | "maps", "from_list", 1 => true
  | "maps", "merge", 2 | "maps", "remove", 2 | "maps", "find", 2 | "maps", "is_key", 2 => true
  | "maps", "size", 1 | "maps", "keys", 1 | "maps", "to_list", 1 => true
  | _, _, _ => false

private def supportedBif (modName funName : String) (arity : Nat) : Bool :=
  if modName != "erlang" then stdlibPure modName funName arity
  else match funName, arity with
  | "+", 2 | "-", 2 | "*", 2 | "div", 2 | "rem", 2 => true
  | "+", 1 | "-", 1 | "abs", 1 | "bnot", 1 => true
  | "band", 2 | "bor", 2 | "bxor", 2 | "bsl", 2 | "bsr", 2 => true
  | "==", 2 | "/=", 2 | "=:=", 2 | "=/=", 2 | "<", 2 | ">", 2 | "=<", 2 | ">=", 2 => true
  | "not", 1 | "and", 2 | "or", 2 | "xor", 2 => true
  | "max", 2 | "min", 2 => true
  | "hd", 1 | "tl", 1 | "length", 1 | "++", 2 | "--", 2 => true
  | "tuple_size", 1 | "element", 2 | "setelement", 3 | "make_tuple", 2 => true
  | "get_module_info", 2 => true
  | "byte_size", 1 | "bit_size", 1 => true
  | "map_size", 1 | "map_get", 2 | "is_map_key", 2 => true
  | "is_integer", 1 | "is_float", 1 | "is_number", 1 | "is_atom", 1 | "is_boolean", 1 => true
  | "is_tuple", 1 | "is_list", 1 | "is_map", 1 | "is_binary", 1 | "is_bitstring", 1 => true
  | "is_function", 1 | "is_pid", 1 | "is_reference", 1 => true
  | "throw", 1 | "error", 1 | "exit", 1 | "self", 0 | "make_ref", 0 => true
  | "send_after", 3 => true
  | _, _ => false

structure FuzzWorld where
  pending : List (Bool × FullVal) := []
  /-- What `erlang:send_after/3` sends to this process, with the times asked for, earliest first. Only a wait brings
  it: a poll that finds nothing, then, unless the wait's own timeout is shorter than that time, a second poll with
  the earliest message. Time passes nowhere else, so a program's timeouts have to be far from its messages' times.
  A wait that no scan preceded (a clauseless `receive after`) begins with a poll of its own (`Runtime.waitIn`). -/
  later : List (Int × FullVal) := []
  /-- The last look found nothing: a timed wait ends at once, unless a message of `later` comes before. -/
  idle : Bool := false
  /-- The process was suspended until the next message of `later` (`runKeep`): the next look finds it. -/
  woken : Bool := false
  nextRef : Nat := 1
  /-- OTP's answers to this module's pure BIF calls, in call order (`SF_BIF_ANSWERS`). The
  run takes the k-th answer for the k-th call; `runLine` then checks that each answer was
  given for that very request (`requestKey`). -/
  answers : Array BifOutcome := #[]
  /-- Every pure BIF request in call order, with the outcome the run used. -/
  log : Array (BifRequest × BifOutcome) := #[]
  /-- A speculative answer raised: the run stops here until OTP answers. -/
  halted : Bool := false
  /-- The program's modules and their exports (atom ids), for `erlang:get_module_info`, which
  the runtime answers from the loaded program (F0's builtins, `Spec/F0Builtins.lean`). -/
  modules : List (Nat × List (Nat × Nat)) := []

/-- A look: what was sent before, or, once the process was suspended for it, the next message of `later`. -/
def FuzzWorld.look (world : FuzzWorld) : List (Bool × FullVal) × FuzzWorld :=
  match world.pending, world.woken, world.later with
  | [], true, (_, msg) :: rest => ([(false, msg)], { world with later := rest, idle := false, woken := false })
  | pending, _, _ => (pending, { world with pending := [], idle := pending.isEmpty, woken := false })

/-- The poll that left `world` found nothing, and no message of `later` comes within `ms`. -/
def FuzzWorld.expired (world : FuzzWorld) (ms : Nat) : Bool :=
  world.idle && !world.later.any fun (time, _) => decide (time ≤ (ms : Int))

private def selfPid : EntityId := ⟨0, 0, 1, 0⟩

private def boolVal (b : Bool) : FullVal := .atom (if b then atomTrue else atomFalse)

private def badarithExc : Exception := ⟨.error, .atom atomBadarith, .nil⟩
private def badargExc : Exception := ⟨.error, .atom atomBadarg, .nil⟩

private def erlangListLengthAux : FullVal → Nat → Option Nat
  | .nil, acc => some acc
  | .cons _ t, acc => erlangListLengthAux t (acc + 1)
  | _, _ => none

private def erlangListAppend : FullVal → FullVal → Option FullVal
  | .nil, ys => some ys
  | .cons h t, ys => (erlangListAppend t ys).map (.cons h ·)
  | _, _ => none

private def erlangListRemoveOne (x : FullVal) : FullVal → Option FullVal
  | .nil => some .nil
  | .cons h t =>
    if h.exactEq x then some t
    else (erlangListRemoveOne x t).map (.cons h ·)
  | _ => none

private def erlangListSub : FullVal → FullVal → Option FullVal
  | xs, .nil => some xs
  | xs, .cons h t => do
    let xs' ← erlangListRemoveOne h xs
    erlangListSub xs' t
  | _, _ => none

private def intBitOp (f : Bool → Bool → Bool) (a b : Int) : Int :=
  -- Two's complement bitwise operation over arbitrary-precision integers.
  let width := max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 4
  let mask : Int := (2 : Int) ^ width
  let ua : Nat := (a % mask).toNat
  let ub : Nat := (b % mask).toNat
  let signA := a < 0
  let signB := b < 0
  let resSign := f signA signB
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, i, acc =>
      let bit := f (ua.testBit i) (ub.testBit i)
      let acc' := if bit then acc + 2 ^ i else acc
      go k (i + 1) acc'
  let raw := go width 0 0
  if resSign then (raw : Int) - mask else (raw : Int)

private def intShiftLeft (a : Int) (n : Int) : Option Int :=
  if n == 0 then some a
  else if n > 0 then
    if n.toNat > 4096 then none else some (a * (2 : Int) ^ n.toNat)
  else
    let k := (-n).toNat
    if k > 4096 then some (if a < 0 then -1 else 0)
    else some (Int.fdiv a ((2 : Int) ^ k))

private def evalBif (names : List String) (world : FuzzWorld) (req : BifRequest) :
    BifOutcome × FuzzWorld :=
  let modName := names[req.modAtom]?.getD ""
  let funName := names[req.funAtom]?.getD ""
  if modName != "erlang" then
    (.raised ⟨.error, .atom atomUndef, .nil⟩, world)
  else
    match funName, req.args with
    | "+", [.int a, .int b] => (.returned (.int (a + b)), world)
    | "-", [.int a, .int b] => (.returned (.int (a - b)), world)
    | "*", [.int a, .int b] => (.returned (.int (a * b)), world)
    | "+", [.int a] => (.returned (.int a), world)
    | "-", [.int a] => (.returned (.int (-a)), world)
    | "abs", [.int a] => (.returned (.int a.natAbs), world)
    | "div", [.int a, .int b] =>
      if b == 0 then (.raised badarithExc, world)
      else (.returned (.int (Int.tdiv a b)), world)
    | "rem", [.int a, .int b] =>
      if b == 0 then (.raised badarithExc, world)
      else (.returned (.int (Int.tmod a b)), world)
    | "bnot", [.int a] => (.returned (.int (-a - 1)), world)
    | "band", [.int a, .int b] => (.returned (.int (intBitOp (· && ·) a b)), world)
    | "bor", [.int a, .int b] => (.returned (.int (intBitOp (· || ·) a b)), world)
    | "bxor", [.int a, .int b] => (.returned (.int (intBitOp (· != ·) a b)), world)
    | "bsl", [.int a, .int b] =>
      match intShiftLeft a b with
      | some r => (.returned (.int r), world)
      | none => (.raised badarithExc, world)
    | "bsr", [.int a, .int b] =>
      match intShiftLeft a (-b) with
      | some r => (.returned (.int r), world)
      | none => (.raised badarithExc, world)
    | "+", [_, _] | "-", [_, _] | "*", [_, _] | "div", [_, _] | "rem", [_, _]
    | "band", [_, _] | "bor", [_, _] | "bxor", [_, _] | "bsl", [_, _] | "bsr", [_, _]
    | "+", [_] | "-", [_] | "bnot", [_] =>
      (.raised badarithExc, world)
    | "abs", [_] => (.raised badargExc, world)
    | "=:=", [a, b] => (.returned (boolVal (a.exactEq b)), world)
    | "=/=", [a, b] => (.returned (boolVal (!a.exactEq b)), world)
    | "==", [a, b] =>
      match a.compareTerm names b with
      | some ord => (.returned (boolVal (ord == .eq)), world)
      | none => (.returned (boolVal (a.exactEq b)), world)
    | "/=", [a, b] =>
      match a.compareTerm names b with
      | some ord => (.returned (boolVal (ord != .eq)), world)
      | none => (.returned (boolVal (!a.exactEq b)), world)
    | "<", [a, b] =>
      match a.compareTerm names b with
      | some ord => (.returned (boolVal (ord == .lt)), world)
      | none => (.raised badargExc, world)
    | ">", [a, b] =>
      match a.compareTerm names b with
      | some ord => (.returned (boolVal (ord == .gt)), world)
      | none => (.raised badargExc, world)
    | "=<", [a, b] =>
      match a.compareTerm names b with
      | some ord => (.returned (boolVal (ord != .gt)), world)
      | none => (.raised badargExc, world)
    | ">=", [a, b] =>
      match a.compareTerm names b with
      | some ord => (.returned (boolVal (ord != .lt)), world)
      | none => (.raised badargExc, world)
    | "max", [a, b] =>
      match a.compareTerm names b with
      | some .lt => (.returned b, world)
      | some _ => (.returned a, world)
      | none => (.raised badargExc, world)
    | "min", [a, b] =>
      match a.compareTerm names b with
      | some .gt => (.returned b, world)
      | some _ => (.returned a, world)
      | none => (.raised badargExc, world)
    | "not", [.atom a] =>
      if a == atomTrue then (.returned (boolVal false), world)
      else if a == atomFalse then (.returned (boolVal true), world)
      else (.raised badargExc, world)
    | "not", [_] => (.raised badargExc, world)
    | "and", [.atom a, .atom b] =>
      if (a == atomTrue || a == atomFalse) && (b == atomTrue || b == atomFalse) then
        (.returned (boolVal (a == atomTrue && b == atomTrue)), world)
      else (.raised badargExc, world)
    | "and", [_, _] => (.raised badargExc, world)
    | "or", [.atom a, .atom b] =>
      if (a == atomTrue || a == atomFalse) && (b == atomTrue || b == atomFalse) then
        (.returned (boolVal (a == atomTrue || b == atomTrue)), world)
      else (.raised badargExc, world)
    | "or", [_, _] => (.raised badargExc, world)
    | "xor", [.atom a, .atom b] =>
      if (a == atomTrue || a == atomFalse) && (b == atomTrue || b == atomFalse) then
        (.returned (boolVal (a != b)), world)
      else (.raised badargExc, world)
    | "xor", [_, _] => (.raised badargExc, world)
    | "hd", [.cons h _] => (.returned h, world)
    | "hd", [_] => (.raised badargExc, world)
    | "tl", [.cons _ t] => (.returned t, world)
    | "tl", [_] => (.raised badargExc, world)
    | "length", [xs] =>
      match erlangListLengthAux xs 0 with
      | some n => (.returned (.int n), world)
      | none => (.raised badargExc, world)
    | "++", [xs, ys] =>
      match erlangListAppend xs ys with
      | some r => (.returned r, world)
      | none => (.raised badargExc, world)
    | "--", [xs, ys] =>
      match erlangListSub xs ys with
      | some r => (.returned r, world)
      | none => (.raised badargExc, world)
    | "tuple_size", [.tuple es] => (.returned (.int es.length), world)
    | "tuple_size", [_] => (.raised badargExc, world)
    | "element", [.int idx, .tuple es] =>
      if 1 ≤ idx && idx.toNat ≤ es.length then
        match es[idx.toNat - 1]? with
        | some v => (.returned v, world)
        | none => (.raised badargExc, world)
      else (.raised badargExc, world)
    | "element", [_, _] => (.raised badargExc, world)
    | "setelement", [.int idx, .tuple es, v] =>
      if 1 ≤ idx && idx.toNat ≤ es.length then
        (.returned (.tuple (es.set (idx.toNat - 1) v)), world)
      else (.raised badargExc, world)
    | "setelement", [_, _, _] => (.raised badargExc, world)
    | "make_tuple", [.int n, v] =>
      if 0 ≤ n && n ≤ 1024 then (.returned (.tuple (List.replicate n.toNat v)), world)
      else (.raised badargExc, world)
    | "make_tuple", [_, _] => (.raised badargExc, world)
    | "byte_size", [.bitstring s] => (.returned (.int ((s.bits.length + 7) / 8)), world)
    | "byte_size", [_] => (.raised badargExc, world)
    | "bit_size", [.bitstring s] => (.returned (.int s.bits.length), world)
    | "bit_size", [_] => (.raised badargExc, world)
    | "map_size", [.map es] => (.returned (.int es.length), world)
    | "map_size", [v] => (.raised ⟨.error, .tuple [.atom atomBadmap, v], .nil⟩, world)
    | "map_get", [k, .map es] =>
      match es.findSome? (fun (ek, ev) => if ek.exactEq k then some ev else none) with
      | some v => (.returned v, world)
      | none => (.raised ⟨.error, .tuple [.atom atomBadkey, k], .nil⟩, world)
    | "map_get", [_, v] => (.raised ⟨.error, .tuple [.atom atomBadmap, v], .nil⟩, world)
    | "is_map_key", [k, .map es] =>
      let found := es.any fun (ek, _) => ek.exactEq k
      (.returned (boolVal found), world)
    | "is_map_key", [_, v] => (.raised ⟨.error, .tuple [.atom atomBadmap, v], .nil⟩, world)
    | "is_integer", [v] => (.returned (boolVal (match v with | .int _ => true | _ => false)), world)
    | "is_float", [v] => (.returned (boolVal (match v with | .floatBits _ => true | _ => false)), world)
    | "is_number", [v] => (.returned (boolVal (match v with | .int _ | .floatBits _ => true | _ => false)), world)
    | "is_atom", [v] => (.returned (boolVal (match v with | .atom _ => true | _ => false)), world)
    | "is_boolean", [v] =>
      (.returned (boolVal (match v with | .atom a => a == atomTrue || a == atomFalse | _ => false)), world)
    | "is_tuple", [v] => (.returned (boolVal (match v with | .tuple _ => true | _ => false)), world)
    | "is_list", [v] => (.returned (boolVal (match v with | .nil | .cons .. => true | _ => false)), world)
    | "is_map", [v] => (.returned (boolVal (match v with | .map _ => true | _ => false)), world)
    | "is_binary", [v] =>
      (.returned (boolVal (match v with | .bitstring s => s.isBinary | _ => false)), world)
    | "is_bitstring", [v] => (.returned (boolVal (match v with | .bitstring _ => true | _ => false)), world)
    | "is_function", [v] => (.returned (boolVal (match v with | .fn .. => true | _ => false)), world)
    | "is_pid", [v] => (.returned (boolVal (match v with | .pid _ => true | _ => false)), world)
    | "is_reference", [v] => (.returned (boolVal (match v with | .ref _ => true | _ => false)), world)
    | "throw", [r] => (.raised ⟨.throw, r, .nil⟩, world)
    | "error", [r] => (.raised ⟨.error, r, .nil⟩, world)
    | "exit", [r] => (.raised ⟨.exit, r, .nil⟩, world)
    | "self", [] => (.returned (.pid selfPid), world)
    -- Only the keys every runtime agrees on: `module` and `exports` (the others describe the
    -- object file: attributes, compile, md5, functions).
    | "get_module_info", [.atom m, .atom key] =>
      match world.modules.lookup m, names[key]? with
      | some _, some "module" => (.returned (.atom m), world)
      | some exports, some "exports" =>
        (.returned (exports.foldr (fun (f, a) acc => .cons (.tuple [.atom f, .int a]) acc) .nil), world)
      | _, _ => (.raised badargExc, world)
    | "make_ref", [] =>
      let r : EntityId := ⟨0, 0, world.nextRef, 0⟩
      (.returned (.ref r), { world with nextRef := world.nextRef + 1 })
    | "send_after", [.int time, .pid dest, msg] =>
      if 0 ≤ time && dest == selfPid then
        let (before, after) := world.later.span (·.1 ≤ time)
        (.returned (.ref ⟨0, 0, world.nextRef, 0⟩),
          { world with nextRef := world.nextRef + 1, later := before ++ (time, msg) :: after })
      else (.raised badargExc, world)
    | _, _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, world)

private def bitsToBytesPad (bits : List Bool) : List UInt8 :=
  let rec go : Nat → List Bool → List UInt8 → List UInt8
    | 0, _, acc => acc.reverse
    | _, [], acc => acc.reverse
    | fuel + 1, bs, acc =>
      let chunk := bs.take 8
      let byte := (List.range chunk.length).foldl (fun v i =>
        if chunk.getD i false then v + 2 ^ (7 - i) else v) 0
      go fuel (bs.drop 8) (UInt8.ofNat byte :: acc)
  go ((bits.length + 7) / 8) bits []

/-- BIFs that read or change the process world stay with the runner's world model. -/
private def worldBif (modName funName : String) : Bool :=
  modName == "erlang" && (funName == "self" || funName == "make_ref" || funName == "node" || funName == "put" ||
    funName == "get" || funName == "erase" || funName == "process_info" || funName == "send" ||
    funName == "get_module_info" || funName == "send_after")

/-- Pure BIFs take OTP's answer when one is recorded; otherwise `evalBif` answers
speculatively and the request is reported for OTP to answer in the next round. A
speculative exception is not raised: the run halts so that a wrong guess never
steers control flow. -/
private def oracleBif (names : List String) (world : FuzzWorld) (req : BifRequest) :
    BifOutcome × FuzzWorld :=
  if world.halted || worldBif (names[req.modAtom]?.getD "") (names[req.funAtom]?.getD "") then evalBif names world req
  else
    let k := world.log.size
    match world.answers[k]? with
    | some out => (out, { world with log := world.log.push (req, out) })
    | none =>
      let (out, world') := evalBif names world req
      let world' := { world' with log := world'.log.push (req, out) }
      match out with
      | .raised _ => (.returned .nil, { world' with halted := true })
      | .returned _ => (out, world')

/-! ### Term text for the OTP oracle (`scripts/specfuzz/sfterm.py`) -/

private def sfHex2 (b : UInt8) : String :=
  String.ofList [hexChars.getD (b.toNat / 16) '0', hexChars.getD (b.toNat % 16) '0']

partial def sfEncode (names : List String) : FullVal → Option String
  | .int n => some s!"I{n}"
  | .floatBits b => some s!"F{toHexFixed b.toNat 16}"
  | .atom id => names[id]?.map fun n => "A" ++ hexEncodeString n
  | .nil => some "N"
  | .cons h t => do return s!"L({← sfEncode names h},{← sfEncode names t})"
  | .tuple es => do return "T(" ++ ",".intercalate (← es.mapM (sfEncode names)) ++ ")"
  | .map es => do
    -- Bindings in the order of their keys' text, as `sfterm.encode` writes them: the text
    -- (and the answers file keyed by it) does not depend on the spec's map order.
    let parts ← es.mapM fun (k, v) => do return (← sfEncode names k, ← sfEncode names v)
    let parts := (parts.toArray.qsort (fun a b => a.1 < b.1)).toList
    return "M(" ++ ",".intercalate (parts.map fun (k, v) => k ++ "," ++ v) ++ ")"
  | .bitstring sl => some s!"B{sl.bits.length}:{hexEncodeBytes (bitsToBytesPad sl.bits)}"
  | _ => none

abbrev SfM := StateT (Array String) Option

private def sfIntern (n : String) : SfM Nat := do
  let names ← get
  match names.toList.idxOf? n with
  | some i => return i
  | none => set (names.push n); return names.size

private def sfSpan (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then let (a, b) := sfSpan p cs; (c :: a, b) else ([], c :: cs)

private def isHexC (c : Char) : Bool := (hexDigitVal c).isSome

instance : Inhabited (SfM α) := ⟨failure⟩

mutual
partial def sfTerm : List Char → SfM (FullVal × List Char)
  | 'I' :: cs => do
    let (w, rest) := sfSpan (fun c => c == '-' || c.isDigit) cs
    return (.int (← (String.ofList w).toInt?), rest)
  | 'F' :: cs => do
    let (w, rest) := sfSpan isHexC cs
    let bs ← parseHexBytes (String.ofList w)
    return (.floatBits (UInt64.ofNat (bs.foldl (fun a b => 256 * a + b.toNat) 0)), rest)
  | 'A' :: cs => do
    let (w, rest) := sfSpan isHexC cs
    let n ← decodeHexString (if w.isEmpty then "-" else String.ofList w)
    return (.atom (← sfIntern n), rest)
  | 'N' :: rest => return (.nil, rest)
  | 'L' :: rest => do
    let ([h, t], rest) ← sfArgs rest | failure
    return (.cons h t, rest)
  | 'T' :: rest => do
    let (es, rest) ← sfArgs rest
    return (.tuple es, rest)
  | 'M' :: rest => do
    let (es, rest) ← sfArgs rest
    return (.map (FullVal.canonPairs (sfPairs es)), rest)
  | 'B' :: cs => do
    let (n, rest) := sfSpan Char.isDigit cs
    let ':' :: rest := rest | failure
    let (w, rest) := sfSpan isHexC rest
    let bytes ← parseHexBytes (if w.isEmpty then "-" else String.ofList w)
    return (.bitstring ⟨((BitSlice.ofBytes bytes).bits).take (String.ofList n).toNat!⟩, rest)
  | _ => failure

partial def sfArgs : List Char → SfM (List FullVal × List Char)
  | '(' :: ')' :: rest => return ([], rest)
  | '(' :: rest => sfItems rest []
  | _ => failure

partial def sfItems (cs : List Char) (acc : List FullVal) : SfM (List FullVal × List Char) := do
  let (t, rest) ← sfTerm cs
  match rest with
  | ',' :: rest => sfItems rest (acc ++ [t])
  | ')' :: rest => return (acc ++ [t], rest)
  | _ => failure

partial def sfPairs : List FullVal → List (FullVal × FullVal)
  | k :: v :: rest => (k, v) :: sfPairs rest
  | _ => []
end

/-- `V <term>` or `X <class> <reason>` from the OTP oracle. -/
def sfOutcome (line : String) : SfM BifOutcome := do
  match (line.splitOn " ").filter (· ≠ "") with
  | ["V", t] =>
    let (v, []) ← sfTerm t.toList | failure
    return .returned v
  | ["X", cls, r] =>
    let (v, []) ← sfTerm r.toList | failure
    let c ← match cls with
      | "error" => pure ExcClass.error | "exit" => pure .exit | "throw" => pure .throw
      | _ => failure
    return .raised ⟨c, v, .nil⟩
  | _ => failure

private def fmtValFuel (names : List String) : Nat → FullVal → String
  | 0, _ => "DEPTH"
  | fuel + 1, v =>
    match v with
    | .int n => s!"I:{n}"
    | .floatBits b => s!"F:{toHexFixed b.toNat 16}"
    | .atom id => s!"A:{hexEncodeString (names[id]?.getD s!"#{id}")}"
    | .nil => "[]"
    | .cons h t => s!"C({fmtValFuel names fuel h},{fmtValFuel names fuel t})"
    | .tuple es =>
      let inner := ",".intercalate (es.map (fmtValFuel names fuel))
      s!"T({inner})"
    | .bitstring s =>
      s!"B({s.bits.length}:{hexEncodeBytes (bitsToBytesPad s.bits)})"
    | .map es =>
      let pairs := es.map fun (k, val) => s!"{fmtValFuel names fuel k}=>{fmtValFuel names fuel val}"
      let sorted := (pairs.toArray.qsort (· < ·)).toList
      let inner := ",".intercalate sorted
      s!"M({inner})"
    | .fn .. => "FN"
    | .record m n _ fs =>
      let inner := ",".intercalate (fs.map fun (k, val) =>
        s!"{hexEncodeString (names[k]?.getD "")}:{fmtValFuel names fuel val}")
      s!"REC({hexEncodeString (names[m]?.getD "")},{hexEncodeString (names[n]?.getD "")},{inner})"
    | .pid _ => "PID"
    | .port _ => "PORT"
    | .ref _ => "REF"
    | .matchCtx _ => "MCTX"
    | .rawStacktrace _ _ => "RAWST"
    | .i64 x => s!"I64:{x.toInt}"
    | .f64 b => s!"F64:{toHexFixed b.toNat 16}"
    | .bool b => s!"BOOL:{b}"

private def fmtExcClass : ExcClass → String
  | .throw => "throw"
  | .error => "error"
  | .exit => "exit"

private def fmtTraceSummary (tr : Trace) : String :=
  let (bifs, sends, recvs, calls, yields) := tr.foldl (fun (b, s, r, c, y) ev =>
    match ev with
    | .evBif .. => (b + 1, s, r, c, y)
    | .evSend .. => (b, s + 1, r, c, y)
    | .evRecv .. => (b, s, r + 1, c, y)
    | .evFunCall .. | .evApply .. => (b, s, r, c + 1, y)
    | .evYield => (b, s, r, c, y + 1)
    | _ => (b, s, r, c, y)) (0, 0, 0, 0, 0)
  s!"bif={bifs},send={sends},recv={recvs},call={calls},yield={yields}"

private def diagnoseSkip (link : Linkage) (m : BeamModule) (lits : List (Option FullVal)) : String :=
  if !tablesAccepted m then "tables_rejected"
  else
    match moduleContext link m lits with
    | none => "module_context_failed"
    | some ctx =>
      let badOps := m.code.val.zipIdx.foldl (fun acc (ins, i) =>
        match ctx.offsets[i]? with
        | none => acc
        | some pc =>
          -- The source semantics of the top-level theorem: the reference lowering
          -- plus the `LiftGuard` source extensions (type guards, data moves, selects, …).
          match Sim.BeamToSsa.LiftGuard.lowerSource ctx pc ins with
          | some _ => acc
          | none =>
            let op := ins.opcode.val
            if acc.contains op then acc else acc ++ [op]) []
      if !badOps.isEmpty then
        let csv := ",".intercalate (badOps.map toString)
        s!"unsupported_opcodes:{csv}"
      else "project_modules_failed"

private def uniqueOpcodes (m : BeamModule) : String :=
  let ops := m.code.val.foldl (fun acc ins =>
    let op := ins.opcode.val
    if acc.contains op then acc else acc ++ [op]) []
  ",".intercalate ((ops.toArray.qsort (· < ·)).toList.map toString)

/-- `TracedStep.run` that also returns the last state before the result and stops after a
step whose oracle answer was a halted speculation. A suspended wait is polled again, as the scheduler does: after the
poll a wait begins with, which suspends whatever the time, as it is; after a later one with the next message of `later`
there (`woken`), or not at all where none is left. -/
private def runKeep (step : State FuzzWorld → TracedStep (State FuzzWorld)) :
    Nat → State FuzzWorld → Trace × Option (Final ⊕ State FuzzWorld) × State FuzzWorld
  | 0, s => ([], some (.inr s), s)
  | fuel + 1, s =>
    match step s with
    | .stuck => ([], none, s)
    | .done tr final => (tr, some (.inl final), s)
    | .blocked tr suspended =>
      if suspended.process.world.later.isEmpty && s.process.mailbox.since.isSome then (tr, some (.inr suspended), suspended)
      else
        let woken := s.process.mailbox.since.isSome
        let (rest, result, last) := runKeep step fuel
          { suspended with process := { suspended.process with world := { suspended.process.world with woken } } }
        (tr ++ rest, result, last)
    | .next tr s' =>
      if s'.process.world.halted then (tr, some (.inr s'), s')
      else
        let (rest, result, last) := runKeep step fuel s'
        (tr ++ rest, result, last)

/-- The atoms of the decoded literal terms, for the atom table. -/
private def etfAtoms (lits : List (alloc.vec.Vec Std.U8)) : List (Option etf.EtfTerm) :=
  lits.map fun bytes =>
    match (etf.decode_etf bytes.slice).match with
    | .ok (.Ok term) => some term
    | _ => none

/-- A `RAW <id> <entry fun hex> <module bytes hex>` line: the module is decoded by the
extracted `decode_module` (as `SourceOfModules` does) with its reflection chunks dropped
(`stripReflection`), and its literal table by `Frontend.literalValues`. -/
private def decodeRaw (bytesHex : String) : Except String BeamModule :=
  match parseHexBytes bytesHex >>= fun bs => mkVec (bs.map u8Of) with
  | none => .error "bad_hex"
  | some v =>
    match (beam.decode_module v.slice).match with
    | .ok (.Ok m) =>
      .ok { m with attr_chunk := alloc.vec.Vec.new Std.U8, cinf_chunk := alloc.vec.Vec.new Std.U8 }
    | .ok (.Err _) => .error "decode_module_rejected"
    | _ => .error "decode_module_failed"

/-- A request as text: module and function (hex), arity, arguments (`sfterm`; `?` where a
value has no term syntax). `REQ` lines and the answers file use it to tie an answer to the
request it answers. -/
private def requestKey (names : List String) (m f : Nat) (args : List FullVal) : String :=
  s!"{hexEncodeString (names[m]?.getD "")} {hexEncodeString (names[f]?.getD "")} {args.length}" ++
    String.join (args.map fun a => " " ++ (sfEncode names a).getD "?")

/-- The pid the module-level corpus passes as `Sink`: its sends are the observed trace. -/
private def sinkPid : EntityId := ⟨0, 0, 2, 0⟩

/-- Entry arguments: `P` is the sink pid, anything else an `sfterm` term. -/
private def sfEntryArg (tok : String) : SfM FullVal :=
  if tok == "P" then pure (.pid sinkPid)
  else do
    let (v, rest) ← sfTerm tok.toList
    if rest.isEmpty then pure v else failure

/-- The pure BIF requests of a run, in call order, with the outcome the run used. Read from
the trace rather than the world: the world of a step that ends the process is not kept. -/
private def pureRequests (names : List String) (tr : Trace) :
    List (Nat × Nat × List FullVal × BifOutcome) :=
  tr.filterMap fun ev => match ev with
    | .evBif _ m f args out =>
      if worldBif (names[m]?.getD "") (names[f]?.getD "") then none else some (m, f, args, out)
    | _ => none

/-- The call of a request text (`requestKey`) is a value of the specification (`pureOutcome`), so the run never
asks for it. -/
private def pureKey (key : String) : Bool :=
  match key.splitOn " " with
  | modHex :: funHex :: arity :: _ =>
    match decodeHexString modHex, decodeHexString funHex, arity.toNat? with
    | some modName, some funName, some n =>
      (pureOutcome [modName, funName] 0 1 (List.replicate n .nil)).isSome
    | _, _, _ => false
  | _ => false

/-- One program. `RAW <id> <entry fun hex> <module hex>[,<module hex>…] [<arg>…]`: the first
module holds the entry, called with the given arguments. `answers` are OTP's outcomes for
its pure BIF calls (`V …` / `X …` lines, in call order); those to a call that is a value of
the specification are skipped (`pureKey`); past them `evalBif` answers
speculatively and each such request is printed as a `REQ` line for
`tools/diff-fuzz/bif_oracle.py`. With a sink argument the result is `{Result, Sends}`,
`Sends` being the messages sent to the sink in order (what the OTP dispatcher reports). -/
private def runLine (recorded : List (String × String)) (line : String) : String :=
  let answers := recorded.filter fun (key, _) => !pureKey key
  let toks := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
  match toks with
  | "RAW" :: id :: entryHex :: modsHex :: argToks =>
    match decodeHexString entryHex, (modsHex.splitOn ",").mapM decodeRaw with
    | none, _ => s!"PARSE_ERR {id}"
    | _, .error reason => s!"SKIP {id} {reason} -"
    | _, .ok [] => s!"PARSE_ERR {id}"
    | some entryFun, .ok (m :: others) =>
    let opsCsv := uniqueOpcodes m
    -- `SourceProgramOf`: lift_prepare; the atom namespace is the lifter's atom table (the
    -- one `preparedModule` checks module atoms against); literalValues, projectModules,
    -- canonicalModules.
    let prepared? : Except String (List String × Sim.BeamToSsa.LiftGuard.SourceProgram) :=
      match mkVec (m :: others) with
      | none => .error "program_vec"
      | some mods =>
        -- `Result` is an interaction tree; `Result.match` observes its head.
        match (BeamcCore.Lift.ssa.program.lift_prepare ⟨mods⟩).match with
        | .ok (.Ok plan) =>
          let names := plan.ctx.atoms.names.val
          let link : Linkage := {
            names := names
            builtin := fun mId fId arity =>
              supportedBif (names[mId]?.getD "") (names[fId]?.getD "") arity
          }
          match ((m :: others).mapM fun mod => literalValues link mod.literals.val).match with
          | .ok litss =>
            match Sim.BeamToSsa.LiftSourceNames.projectModules link plan
                (fun i => litss.getD i []) with
            | some (raw, modNames) =>
              .ok (names, Sim.BeamToSsa.LiftSourceNames.canonicalModules modNames raw)
            | none => .error (diagnoseSkip link m (litss.getD 0 []))
          | _ => .error "literal_values_failed"
        | .ok (.Err _) => .error "lift_prepare_rejected"
        | _ => .error "lift_prepare_failed"
    -- Atoms the runtime record names but the program never mentions get fresh ids after
    -- the lifter's table, so that results print them by name.
    let names := match prepared? with
      | .ok (n, _) =>
        n ++ (["erlang", "load_nif", "try_clause", "EXIT", "infinity", "timeout_value", "all"].filter
          fun a => !n.contains a)
      | .error _ => []
    -- Entry arguments, then OTP's recorded BIF answers; atoms they introduce get ids after
    -- the table.
    let decoded : Option ((List FullVal × Array BifOutcome) × Array String) :=
      (do
        let args ← argToks.mapM sfEntryArg
        let outs ← answers.mapM fun (p : String × String) => sfOutcome p.2
        return (args, outs.toArray)).run names.toArray
    match prepared?, decoded with
    | .error reason, _ => s!"SKIP {id} {reason} {opsCsv}"
    | _, none => s!"PARSE_ERR {id}"
    | .ok (_, program), some ((entryArgs, answered), extended) =>
      let names := extended.toList
      let atomOf := fun (n : String) => (names.idxOf? n).getD (names.length + 1000)
      let modAtom := (names.idxOf? m.«name»).getD 0
      let funAtom := (names.idxOf? entryFun).getD 0
      let runtime : Runtime FuzzWorld := {
        atoms := ⟨atomOf "erlang", atomOf "load_nif"⟩
        tryClauseAtom := atomOf "try_clause"
        exceptionExitAtom := atomOf "EXIT"
        infinityAtom := atomOf "infinity"
        timeoutValueAtom := atomOf "timeout_value"
        allAtom := atomOf "all"
        invokeBif := oracleBif names
        atomNames := names
        send := fun world sender dest msg =>
          match dest with
          | .pid destPid =>
            if destPid == sender then
              (.returned msg, { world with pending := world.pending ++ [(false, msg)] })
            else (.returned msg, world)
          | _ => (.raised badargExc, world)
        expired := fun world _ ms => world.expired ms
        look := fun world _ => some world.look
      }
      -- `SourceBoot` looks the entry up in `source.tables.exports`.
      match program.tables.exports modAtom funAtom entryArgs.length with
      | .function pc =>
        -- A name the table lacks gets its own id past the table, so two never share one.
        let wanted := (m :: others).flatMap fun mod =>
          mod.«name» :: mod.exports.val.map fun e => (mod.atoms.val[e.fun_atom.val]?).getD ""
        let unknown := (wanted.filter fun n => !names.contains n).eraseDups
        let atomIdOf := fun (n : String) =>
          (names.idxOf? n).getD (names.length + 1000 + unknown.idxOf n)
        let modules := (m :: others).map fun mod =>
          (atomIdOf mod.«name», mod.exports.val.map fun e =>
            (atomIdOf ((mod.atoms.val[e.fun_atom.val]?).getD ""), e.arity.val))
        let world0 : FuzzWorld := { answers := answered, modules }
        let init : State FuzzWorld :=
          State.initial ⟨modAtom, pc⟩ ⟨selfPid, 4000, #[], {}, world0⟩ entryArgs
        let (tr, res, last) := runKeep (Sim.BeamToSsa.LiftGuard.sourceStep runtime program) 20000 init
        let trSum := fmtTraceSummary tr
        let sends := tr.filterMap fun ev => match ev with
          | .evSend _ (.pid p) msg => if p == sinkPid then some msg else none
          | _ => none
        let observed := fun (v : FullVal) =>
          if argToks.contains "P" then
            FullVal.tuple [v, sends.foldr FullVal.cons FullVal.nil]
          else v
        let result := match res with
          | none => s!"STUCK {id} {trSum} {opsCsv}"
          | some (.inr _) => s!"TIMEOUT_OR_BLOCKED {id} {trSum} {opsCsv}"
          | some (.inl (.returned val)) =>
            s!"RET {id} {fmtValFuel names 64 (observed val)} {trSum} {opsCsv}"
          | some (.inl (.exited exc)) =>
            s!"EXC {id} {fmtExcClass exc.cls} {fmtValFuel names 64 (observed exc.reason)} {trSum} {opsCsv}"
        let reqs := pureRequests names tr
        -- The k-th answer must have been given for the k-th request of this very run: an
        -- answers file from another runner, spec or corpus is not used silently.
        let stale := (reqs.zip answers).zipIdx.find?
          fun (x : ((Nat × Nat × List FullVal × BifOutcome) × (String × String)) × Nat) =>
            let ((mA, fA, args, _), (key, _)) := x.1
            requestKey names mA fA args != key
        if last.process.world.log.size > reqs.length then
          s!"ORACLE_DESYNC {id} {last.process.world.log.size} {reqs.length}"
        else if let some (_, k) := stale then
          s!"ORACLE_DESYNC {id} answer {k} was given for another request"
        else if reqs.length ≤ answered.size then result
        else
          let enc := fun (v : FullVal) => (sfEncode names v).getD "?"
          let lines := (reqs.drop answered.size).zipIdx.map fun ((mA, fA, args, out), i) =>
            let outText := match out with
              | .returned v => s!"V {enc v}"
              | .raised e => s!"X {fmtExcClass e.cls} {enc e.reason}"
            s!"REQ {id} {recorded.length + i} {requestKey names mA fA args} | {outText}"
          "\n".intercalate (s!"PEND {id} {result}" :: lines)
      | _ => s!"NO_ENTRY {id} {opsCsv}"
  | _ => "PARSE_ERR"

end BeamcProofs.DiffFuzz.BeamRunner

/-- `SF_BIF_ANSWERS` names a file of `id k <request> | V term` / `id k <request> | X class
reason` lines: OTP's outcomes for each module's pure BIF calls, each with the request it
answers (`tools/diff-fuzz/bif_oracle.py`). -/
def BeamcProofs.DiffFuzz.BeamRunner.runMain : IO Unit := do
  let answerLines : Array (String × Nat × String × String) ←
    match (← IO.getEnv "SF_BIF_ANSWERS") with
    | none => pure #[]
    | some path => do
      let ls ← IO.FS.lines path
      pure (ls.filterMap fun l => match l.splitOn " | " with
        | [head, out] => match head.splitOn " " with
          | id :: k :: req => some (id, k.toNat!, " ".intercalate req, out)
          | _ => none
        | _ => none)
  let answersOf := fun (id : String) =>
    ((answerLines.filter (·.1 == id)).qsort (fun a b => a.2.1 < b.2.1)).toList.map (·.2.2)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      if trimmed.startsWith "#" then
        -- The stream header (seed, count, digest) is echoed for diff_beam.py to check.
        stdout.putStrLn trimmed
      else if trimmed.startsWith "DECODE_ERR " then
        stdout.putStrLn trimmed
      else
        let id := ((trimmed.splitOn " ").getD 1 "")
        stdout.putStrLn (BeamcProofs.DiffFuzz.BeamRunner.runLine (answersOf id) trimmed)
