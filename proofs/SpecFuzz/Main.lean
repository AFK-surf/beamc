import BeamcProofs.Spec.FullPrim
import BeamcProofs.Opt.FullPassSound.Fold.InlineBifOutcome

/-!
# Differential runner for the reference primitives

Reads `Id\tPrim\tArgs` lines (format in `scripts/specfuzz/sfterm.py`), evaluates each
case with `Spec.Prim.eval` and prints `Id\tV <values>`, `Id\tX <class> <reason>` or
`Id\tS` (the specification is stuck: `PrimOutcome.malformed`).

This file only parses, prints and sequences calls to the specification. It must not
reimplement any primitive semantics: every result comes from `Prim.eval`.
-/

namespace SpecFuzz

open BeamcProofs.Spec

/-! ## Atom table -/

/-- ABI well-known atoms in id order (`beamc_core::abi_names::WELL_KNOWN_ATOM_NAMES`),
followed by the atoms the runtime record names. -/
def initialAtoms : Array String := #[
  "false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch",
  "function_clause", "case_clause", "if_clause", "undef", "badarity", "badfun", "badmap",
  "badkey", "badrecord", "system_limit", "normal", "kill", "killed", "exit", "throw", "nil",
  "dynamic_code_loading_disabled",
  "all", "erlang", "load_nif", "try_clause", "EXIT", "infinity", "timeout_value",
  "badfield", "novalue", "sfcases", "sfrec", "pt", "hid", "x", "y", "a"]

abbrev M := StateT (Array String) (Except String)

def intern (atomName : String) : M Nat := do
  let names ← get
  match names.toList.idxOf? atomName with
  | some i => return i
  | none => set (names.push atomName); return names.size

def idOf (atomName : String) : Nat := (initialAtoms.toList.idxOf? atomName).getD 0

def runtime : Runtime Unit where
  atoms := ⟨idOf "erlang", idOf "load_nif"⟩
  tryClauseAtom := idOf "try_clause"
  exceptionExitAtom := idOf "EXIT"
  infinityAtom := idOf "infinity"
  timeoutValueAtom := idOf "timeout_value"
  allAtom := idOf "all"
  badfieldAtom := idOf "badfield"
  novalueAtom := idOf "novalue"
  -- BIFs are an oracle the specification does not define; none is exercised here.
  invokeBif := fun w _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, w)
  send := fun w _ _ _ => (.raised ⟨.error, .atom atomBadarg, .nil⟩, w)
  wait := fun w _ _ => (.blocked, w)

def process0 : Process Unit :=
  { pid := ⟨0, 0, 0, 0⟩, reds := 4000, heap := #[], mailbox := {}, world := () }

/-! ## Term syntax -/

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexBytes (s : List Char) : Except String (List UInt8) :=
  match s with
  | [] => .ok []
  | a :: b :: rest => do
    let (some x, some y) := (hexDigit a, hexDigit b) | .error s!"bad hex {String.ofList s}"
    return UInt8.ofNat (16 * x + y) :: (← hexBytes rest)
  | _ => .error "odd hex length"

def hexNat (s : List Char) : Except String Nat :=
  s.foldlM (fun acc c => match hexDigit c with
    | some d => .ok (16 * acc + d)
    | none => .error s!"bad hex digit {c}") 0

def span (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then let (a, b) := span p cs; (c :: a, b) else ([], c :: cs)

def isHex (c : Char) : Bool := (hexDigit c).isSome

def bytesToBits (n : Nat) (bytes : List UInt8) : List Bool :=
  ((BitSlice.ofBytes bytes).bits).take n

def recordFields : List FullVal → Except String (List (Nat × FullVal))
  | [] => .ok []
  | .atom k :: v :: rest => return (k, v) :: (← recordFields rest)
  | _ => .error "record fields"

def pairs : List FullVal → Except String (List (FullVal × FullVal))
  | [] => .ok []
  | k :: v :: rest => return (k, v) :: (← pairs rest)
  | [_] => .error "odd map entry list"

instance : Inhabited (M α) := ⟨throw "unreachable"⟩

mutual
partial def term : List Char → M (FullVal × List Char)
  | 'I' :: cs => do
    let (w, rest) := span (fun c => c == '-' || c.isDigit) cs
    match (String.ofList w).toInt? with
    | some n => return (.int n, rest)
    | none => throw s!"bad integer {String.ofList w}"
  | 'P' :: cs => do
    let (k, rest) := span Char.isDigit cs
    let ':' :: rest := rest | throw "power syntax"
    let (d, rest) := span (fun c => c == '-' || c.isDigit) rest
    match (String.ofList k).toNat?, (String.ofList d).toInt? with
    | some k, some d => return (.int (((2 ^ k : Nat) : Int) + d), rest)
    | _, _ => throw "bad power"
  | 'F' :: cs => do
    let (w, rest) := span isHex cs
    if w.length ≠ 16 then throw "float needs 16 hex digits"
    return (.floatBits (UInt64.ofNat (← hexNat w)), rest)
  | 'i' :: cs => do
    let (w, rest) := span (fun c => c == '-' || c.isDigit) cs
    match (String.ofList w).toInt? with
    | some n => return (.i64 (Int64.ofInt n), rest)
    | none => throw "bad i64"
  | 'f' :: cs => do
    let (w, rest) := span isHex cs
    if w.length ≠ 16 then throw "f64 needs 16 hex digits"
    return (.f64 (UInt64.ofNat (← hexNat w)), rest)
  | 'b' :: c :: rest => return (.bool (c == '1'), rest)
  | 'A' :: cs => do
    let (w, rest) := span isHex cs
    let bytes ← hexBytes w
    match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some atomName => return (.atom (← intern atomName), rest)
    | none => throw "bad utf8 atom"
  | 'N' :: rest => return (.nil, rest)
  | 'L' :: rest => do
    let (args, rest) ← argList rest
    match args with
    | [h, t] => return (.cons h t, rest)
    | _ => throw "cons arity"
  | 'T' :: rest => do
    let (args, rest) ← argList rest
    return (.tuple args, rest)
  | 'M' :: rest => do
    let (args, rest) ← argList rest
    return (.map (← pairs args), rest)
  | 'R' :: rest => do
    let (args, rest) ← argList rest
    match args with
    | .atom m :: .atom n :: .atom e :: fields =>
      let fields ← recordFields fields
      return (.record m n (if e == idOf "true" then .exportedFields else .privateFields) fields, rest)
    | _ => throw "record syntax"
  | 'B' :: cs => do
    let (n, rest) := span Char.isDigit cs
    let ':' :: rest := rest | throw "bitstring syntax"
    let (w, rest) := span isHex rest
    let bits := (String.ofList n).toNat!
    if w.length ≠ 2 * ((bits + 7) / 8) then throw "bitstring payload length"
    return (.bitstring ⟨bytesToBits bits (← hexBytes w)⟩, rest)
  | cs => throw s!"bad term at {String.ofList (cs.take 20)}"

partial def argList : List Char → M (List FullVal × List Char)
  | '(' :: ')' :: rest => return ([], rest)
  | '(' :: rest => argItems rest []
  | _ => throw "expected ("

partial def argItems (cs : List Char) (acc : List FullVal) : M (List FullVal × List Char) := do
  let (t, rest) ← term cs
  match rest with
  | ',' :: rest => argItems rest (acc ++ [t])
  | ')' :: rest => return (acc ++ [t], rest)
  | _ => throw "expected , or )"
end

partial def terms : List Char → M (List FullVal)
  | [] => return []
  | ' ' :: rest => terms rest
  | cs => do
    let (t, rest) ← term cs
    return t :: (← terms rest)

def hex2 (b : UInt8) : String :=
  let d := fun (n : Nat) => "0123456789abcdef".toList[n]!
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

def hex16 (w : UInt64) : String :=
  String.join ((List.range 8).reverse.map fun i => hex2 (UInt8.ofNat ((w.toNat >>> (8 * i)) % 256)))

def bitsHex (bits : List Bool) : String :=
  let padded := bits ++ List.replicate ((8 - bits.length % 8) % 8) false
  let rec go : List Bool → String
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let byte := [b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun acc b => 2 * acc + b.toNat) 0
      hex2 (UInt8.ofNat byte) ++ go rest
    | _ => ""
  go padded

partial def render (names : Array String) : FullVal → String
  | .int n => s!"I{n}"
  | .floatBits b => s!"F{hex16 b}"
  | .atom a => "A" ++ String.join ((names[a]?.getD s!"#{a}").toUTF8.data.toList.map hex2)
  | .nil => "N"
  | .cons h t => s!"L({render names h},{render names t})"
  | .tuple es => "T(" ++ ",".intercalate (es.map (render names)) ++ ")"
  | .map es => "M(" ++ ",".intercalate (es.map fun (k, v) => render names k ++ "," ++ render names v) ++ ")"
  | .bitstring s => s!"B{s.bits.length}:{bitsHex s.bits}"
  | .i64 v => s!"i{v.toInt}"
  | .f64 b => s!"f{hex16 b}"
  | .bool b => if b then "b1" else "b0"
  | .matchCtx a => s!"?ctx{a}"
  | .record m n vis fields =>
    let e := if vis == .exportedFields then "true" else "false"
    "R(" ++ ",".intercalate ([render names (.atom m), render names (.atom n),
      render names (.atom (idOf e))] ++ fields.map fun (k, v) => render names (.atom k) ++ "," ++ render names v) ++ ")"
  | .fn .. => "?fn" | .pid _ => "?pid" | .port _ => "?port"
  | .ref _ => "?ref" | .rawStacktrace .. => "?rawstack"

def showClass : ExcClass → String
  | .error => "error" | .exit => "exit" | .throw => "throw"

def showOutcome (names : Array String) : PrimOutcome Unit → String
  | .values vs _ _ => "V" ++ String.join (vs.map fun v => " " ++ render names v)
  | .failed e _ _ => s!"X {showClass e.cls} {render names e.reason}"
  | .malformed => "S"

/-! ## Primitive syntax -/

def endian : String → Except String Endian
  | "big" => .ok .big
  | "little" => .ok .little
  | e => .error s!"bad endian {e}"

/-- `kind:unit:endian[:hint]`; the trailing hint only shapes the OTP source. -/
def segment (tok : String) : M BinSegment := do
  match tok.splitOn ":" with
  | "integer" :: u :: e :: _ => return .integer (.fromOperand u.toNat!) (← endian e)
  | "float" :: u :: e :: _ => return .float (.fromOperand u.toNat!) (← endian e)
  -- A literal `all` size is a separate operand kind (`lowerBinSegment`); a run-time
  -- size, even the atom `all`, is `fromOperand`.
  | ["binary", u, "all"] => return .bits (.wholeFromOperand u.toNat!)
  | "binary" :: u :: _ => return .bits (.fromOperand u.toNat!)
  | "append" :: u :: _ => return .bits (.defaultSize u.toNat!)
  | ["utf8"] => return .utf8
  | ["utf16", e] => return .utf16 (← endian e)
  | ["utf32", e] => return .utf32 (← endian e)
  | ["string", h] => return .string (← hexBytes h.toList)
  | _ => throw s!"bad segment {tok}"

def comparison : String → Except String Comparison
  | "lt" => .ok .lt | "ge" => .ok .ge | "eq" => .ok .eq | "ne" => .ok .ne
  | "neExact" => .ok .neExact
  | c => .error s!"bad comparison {c}"

def i64op : String → Except String I64Op
  | "add" => .ok .add | "sub" => .ok .sub | "mul" => .ok .mul
  | c => .error s!"bad i64 op {c}"

/-- The native records of `scripts/specfuzz/erlgen.py` (`sfcases`) and `sfrec.erl`,
as the frontend's `Context.recordLayout` reads them from the record chunk. -/
def layout (r : String) : M RecordLayout := do
  match r.splitOn ":" with
  | ["sfcases", "pt"] | ["sfrec", "pt"] =>
    let [m, _] := r.splitOn ":" | throw "unreachable"
    return ⟨← intern m, ← intern "pt", .exportedFields, [(← intern "x", none), (← intern "y", some (.int 0))]⟩
  | ["sfrec", "hid"] =>
    return ⟨← intern "sfrec", ← intern "hid", .privateFields, [(← intern "a", some (.int 1))]⟩
  | _ => throw s!"unknown record layout {r}"

/-- Comparison prims carry the final atom table, so they are built after the operands. -/
def prim (names : Array String) (tokens : List String) : M Prim := do
  match tokens with
  | ["add"] => return .add
  | ["sub"] => return .sub
  | ["mul"] => return .mul
  | ["intDiv"] => return .intDiv false
  | ["intRem"] => return .intRem false
  | ["intDivRaw"] => return .intDiv true
  | ["intRemRaw"] => return .intRem true
  -- `isFloat` into a `Bool` register (raw result); `isFloat boxed` into a `Term` one.
  | ["isFloat"] => return .isFloat false
  | ["isFloat", "boxed"] => return .isFloat true
  | ["floatFromTerm"] => return .floatFromTerm
  | ["floatBox"] => return .floatBox
  | ["floatUnbox"] => return .floatUnbox
  | ["boxI64"] => return .boxI64
  | ["floatLoad"] => return .floatLoad
  | ["floatArith", "add"] => return .floatArith .add
  | ["floatArith", "sub"] => return .floatArith .sub
  | ["floatArith", "mul"] => return .floatArith .mul
  | ["floatArith", "div"] => return .floatArith .div
  | ["floatNegate"] => return .floatNegate
  | ["tupleSet", i] => return .tupleSet i.toNat!
  | ["getRecordField", r, f] =>
    let ref ← match r.splitOn ":" with
      | ["any"] => pure RecordRef.any
      | ["local", n] => pure (.local (← intern n))
      | ["remote", m, n] => pure (.external (← intern m) (← intern n))
      | _ => throw s!"bad record ref {r}"
    return .getRecordField ref (← intern f)
  | "putRecordNew" :: r :: fs => return .putRecord (← layout r) true (← fs.mapM intern)
  | "putRecordUpd" :: r :: fs => return .putRecord (← layout r) false (← fs.mapM intern)
  | "updateNativeRecord" :: fs => return .updateNativeRecord (← fs.mapM intern)
  | "getRecordElements" :: fs => return .getRecordElements (← fs.mapM intern)
  | ["unboxI64"] => return .unboxI64
  | ["checkedI64", op] => return .checkedI64 (← i64op op)
  | ["wrapI64", op] => return .wrapI64 (← i64op op)
  | ["cmpI64Lt"] => return .cmpI64Lt
  | ["cmpI64Eq"] => return .cmpI64Eq
  | ["cmpI64LtTerm"] => return .cmpI64LtTerm
  | ["cmpI64EqTerm"] => return .cmpI64EqTerm
  | ["exact"] => return .requireExact
  | ["typeTest", t] =>
    let test ← match t.splitOn ":" with
      | ["integer"] => pure TypeTest.integer | ["float"] => pure .float
      | ["number"] => pure .number | ["pid"] => pure .pid | ["reference"] => pure .reference
      | ["port"] => pure .port | ["binary"] => pure .binary | ["list"] => pure .list
      | ["function"] => pure .function | ["boolean"] => pure .boolean
      | ["functionArity"] => pure .functionArity | ["bitstring"] => pure .bitstring
      | ["atom"] => pure .atom | ["nil"] => pure .nil | ["nonEmptyList"] => pure .nonEmptyList
      | ["tuple"] => pure .tuple | ["map"] => pure .map
      | ["taggedTuple", n, tag] => pure (.taggedTuple n.toNat! (← intern tag))
      | _ => throw s!"bad type test {t}"
    return .typeTest test
  | ["cmp", op] => return .requireComparison (← comparison op) names.toList
  | ["tupleGet", i] => return .tupleGet i.toNat!
  | ["consHead"] => return .consHead
  | ["consTail"] => return .consTail
  | ["makeTuple"] => return .makeTuple
  | ["putMapAssoc"] => return .putMapAssoc
  | ["putMapExact"] => return .putMapExact
  | ["getMapElements"] => return .getMapElements
  | ["hasMapFields"] => return .hasMapFields
  | "bsCreateBin" :: segs => return .bsCreateBin (← segs.mapM segment)
  | _ => throw s!"unknown prim {" ".intercalate tokens}"

/-! ## Bit-syntax matching

`bsMatch` cases chain the primitives that the frontend emits for one `bs_match`
instruction: `bsStartMatch`, then one primitive per command. Commands are
`int:unit:endian:signed` (size operand), `bin:unit` (size operand), `skip:unit` (size
operand), `tail`, `ensure:width` (exact) and `atleast:width:unit`. The output is the list
of extracted values, or the atom `nomatch` when any primitive takes its failure exit. -/
def matchCommand (tok : String) : M (Prim × Bool × Bool) := do
  -- (primitive, consumes a size operand, produces a value)
  match tok.splitOn ":" with
  | ["int", u, e, s] => return (.bsGetInteger u.toNat! (← endian e) (s == "signed"), true, true)
  | ["bin", u] => return (.bsGetBinary u.toNat!, true, true)
  | ["skip", u] => return (.bsSkip u.toNat!, true, false)
  | ["tail"] => return (.bsGetTail, false, true)
  | ["utf8"] => return (.bsGetUtf .utf8 false, false, true)
  | ["utf16", e] => return (.bsGetUtf (.utf16 (← endian e)) false, false, true)
  | ["utf32", e] => return (.bsGetUtf (.utf32 (← endian e)) false, false, true)
  | ["skiputf8"] => return (.bsGetUtf .utf8 true, false, false)
  | ["float", u, e] => return (.bsGetFloat u.toNat! (← endian e), true, true)
  | ["binall", u] => return (.bsGetBinaryAll u.toNat!, false, true)
  | ["ensure", w] => return (.bsEnsure w.toNat! none, false, false)
  | ["atleast", w, u] => return (.bsEnsure w.toNat! (some u.toNat!), false, false)
  | _ => throw s!"bad match command {tok}"

def runMatch (names : Array String) (cmds : List String) (args : List FullVal) : M String := do
  let subject :: sizes := args | throw "bsMatch needs a subject"
  let cmds ← cmds.mapM matchCommand
  let start := Prim.eval runtime 0 process0 .bsStartMatch [subject]
  let .values [ctx] p _ := start
    | match start with
      | .failed .. =>
        let noMatchAtom ← intern "nomatch"
        return s!"V {render (← get) (.atom noMatchAtom)}"
      | _ => return showOutcome names start
  let rec go (p : Process Unit) (cmds : List (Prim × Bool × Bool)) (sizes : List FullVal)
      (acc : List FullVal) : M String := do
    match cmds with
    | [] =>
      let table ← get
      return "V" ++ String.join (acc.map fun v => " " ++ render table v)
    | (op, sized, _) :: rest =>
      let (opArgs, sizes) ← if sized then
          match sizes with
          | s :: more => pure ([ctx, s], more)
          | [] => throw "missing size operand"
        else pure ([ctx], sizes)
      match Prim.eval runtime 0 p op opArgs with
      | .values vs p' _ => go p' rest sizes (acc ++ vs)
      | .failed .. =>
        let noMatchAtom ← intern "nomatch"
        return s!"V {render (← get) (.atom noMatchAtom)}"
      | .malformed => return "S"
  go p cmds sizes []

/-! ## Inline BIFs

`inlineBif <name>` evaluates `inlineBifOutcome`, the reference outcome of an inline BIF
(`Opt/FullPassSound/Fold/InlineBifOutcome.lean`), instead of a primitive; `+`, `-` and `*` evaluate
`arithBifOutcome`, `map_size`, `is_map_key`, `round`, `ceil` and `floor` `typedBifOutcome` (`Spec/PureBif.lean`). -/

def inlineBif : String → M BeamcCore.Opt.ssa.InlineBif
  | "element" => return .Element | "tuple_size" => return .TupleSize
  | "hd" => return .Hd | "tl" => return .Tl
  | "byte_size" => return .ByteSize | "bit_size" => return .BitSize
  | "sqrt" => return .MathSqrt | "trunc" => return .Trunc
  | "rem" => return .Rem | "div" => return .Div
  | "band" => return .Band | "bor" => return .Bor | "bxor" => return .Bxor
  | "bsl" => return .Bsl | "bsr" => return .Bsr | "bnot" => return .Bnot
  | n => throw s!"unknown inline BIF {n}"

/-- The outcome of a call that is a value: an inline BIF, `erlang:'+'/2`, `'-'/2`, `'*'/2`, or a call of
`pureTyped`. -/
def pureCall (args : List FullVal) : String → M BifOutcome
  | "+" => return arithBifOutcome .add args
  | "-" => return arithBifOutcome .sub args
  | "*" => return arithBifOutcome .mul args
  | "map_size" => return typedBifOutcome .mapSize args
  | "is_map_key" => return typedBifOutcome .isMapKey args
  | "round" => return typedBifOutcome .round args
  | "ceil" => return typedBifOutcome .ceil args
  | "floor" => return typedBifOutcome .floor args
  | n => return BeamcProofs.Opt.FullPassSound.Fold.inlineBifOutcome (← inlineBif n) args

/-- The bit length of `a > 0`, by binary search on `>>>` (GMP shifts: `Nat.log2` and decimal
rendering are quadratic on the ~4 Mbit results of `bsl`). -/
partial def bitLen (a : Nat) : Nat :=
  let rec up (hi : Nat) : Nat := if a >>> hi == 0 then hi else up (2 * hi)
  let rec bs (lo hi : Nat) : Nat :=
    if lo + 1 ≥ hi then hi else
      let m := (lo + hi) / 2
      if a >>> m == 0 then bs lo m else bs m hi
  let hi := up 1
  bs (hi / 2) hi

/-- A returned integer of more than 100000 bits renders as `I~[-]<bits>:<low 64 bits>:<top 64
bits>` (ibev.erl prints the same), not in decimal. -/
def renderBifValue (names : Array String) : FullVal → String
  | .int n =>
    let a := n.natAbs
    if a >>> 100000 == 0 then s!"I{n}" else
      let len := bitLen a
      let sign := if n < 0 then "-" else ""
      s!"I~{sign}{len}:{hex16 (UInt64.ofNat (a % 2 ^ 64))}:{hex16 (UInt64.ofNat (a >>> (len - 64)))}"
  | v => render names v

def showBifOutcome (names : Array String) : BifOutcome → String
  | .returned v => s!"V {renderBifValue names v}"
  | .raised e => s!"X {showClass e.cls} {render names e.reason}"

/-! ## Driver -/

def runCase (line : String) : Except String String := do
  let [cid, primText, argText] := line.splitOn "\t" | .error s!"bad line {line}"
  let tokens := (primText.splitOn " ").filter (· ≠ "")
  let act : M String := do
    let args ← terms argText.toList
    match tokens with
    | "bsMatch" :: cmds => runMatch (← get) cmds args
    | ["inlineBif", n] =>
      let out ← pureCall args n
      return showBifOutcome (← get) out
    | _ =>
      let op ← prim (← get) tokens
      -- The generated module is the caller (record visibility).
      let out := Prim.eval runtime (idOf "sfcases") process0 op args
      -- `show` needs the table after any atom the result interned.
      return showOutcome (← get) out
  let (out, _) ← act.run initialAtoms
  return s!"{cid}\t{out}"

def main (argv : List String) : IO UInt32 := do
  let [path] := argv | IO.eprintln "usage: spec_fuzz CASES"; return 2
  let out ← IO.getStdout
  for line in ← IO.FS.lines path do
    if line.isEmpty then continue
    match runCase line with
    | .ok s => out.putStrLn s
    | .error e => out.putStrLn s!"{(line.splitOn "\t").head!}\tE {e}"
  return 0

end SpecFuzz

def main (argv : List String) : IO UInt32 := SpecFuzz.main argv
