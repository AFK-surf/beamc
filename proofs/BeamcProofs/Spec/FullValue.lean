import BeamcProofs.Spec.Value

namespace BeamcProofs.Spec

/-! Additional preassigned atom ids from the compiler/runtime ABI. -/
def atomUndefined : Nat := 4
def atomUndef : Nat := 11
def atomBadarity : Nat := 12
def atomBadfun : Nat := 13
def atomBadmap : Nat := 14
def atomBadkey : Nat := 15
def atomBadrecord : Nat := 16

/-- The immutable contents of a bitstring, in network bit order. A binary is a
byte-aligned bitstring. -/
structure BitSlice where
  bits : List Bool
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

namespace BitSlice

def ofBytes (bytes : List UInt8) : BitSlice :=
  ⟨bytes.flatMap fun byte => (List.range 8).map fun i => byte.toNat.testBit (7 - i)⟩

def isBinary (slice : BitSlice) : Bool := slice.bits.length % 8 == 0

def extract (slice : BitSlice) (offset length : Nat) : Option BitSlice :=
  if offset + length ≤ slice.bits.length then some ⟨(slice.bits.drop offset).take length⟩
  else none

theorem extract_length {slice : BitSlice} {offset length : Nat} {part : BitSlice}
    (h : slice.extract offset length = some part) : part.bits.length = length := by
  unfold extract at h
  split at h
  · next bound =>
    cases h
    simp
    omega
  · contradiction

@[simp] theorem length_ofBytes (bytes : List UInt8) :
    (ofBytes bytes).bits.length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons x xs ih =>
    simp [ofBytes] at ih ⊢
    omega

end BitSlice

/-- Node creation distinguishes incarnations of the same node. -/
structure EntityId where
  node : Nat
  creation : Nat
  id : Nat
  serial : Nat
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

inductive FunRef where
  /-- The module-local lambda index stays stable when code locations change. -/
  | local (modAtom index arity : Nat)
  | exported (modAtom funAtom arity : Nat)
  | legacy (entry : Nat)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

structure FunSignature where
  arity : Nat
  captures : Nat
  deriving DecidableEq, Repr

abbrev FunSignatures := Nat → Nat → Option FunSignature

inductive RecordVisibility where
  | privateFields
  | exportedFields
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- Mathematical BEAM values. `IsFixnum` distinguishes immediate integers and bignums.
Map entries model flatmaps and HAMTs through their finite bindings.
`matchCtx` is a process-local reference to a mutable heap slot. -/
inductive FullVal where
  | int (n : Int)
  | floatBits (bits : UInt64)
  | atom (id : Nat)
  | nil
  | cons (head tail : FullVal)
  | tuple (elems : List FullVal)
  | bitstring (slice : BitSlice)
  | map (entries : List (FullVal × FullVal))
  | fn (target : FunRef) (env : List FullVal)
  | record (modAtom nameAtom : Nat) (visibility : RecordVisibility)
      (fields : List (Nat × FullVal))
  | pid (identity : EntityId)
  | port (identity : EntityId)
  | ref (identity : EntityId)
  | matchCtx (address : Nat)
  /-- The opaque payload passed by a try landing pad, with its original class. -/
  | rawStacktrace (cls : ExcClass) (stacktrace : FullVal)
  /-- Raw CoreSSA registers. These constructors do not denote boxed BEAM terms. -/
  | i64 (value : Int64)
  | f64 (bits : UInt64)
  | bool (value : Bool)
  deriving Repr, Inhabited

/-- External terms contain no machine registers or internal heap handles. A
local closure carries a linked lambda identity and the matching environment. -/
inductive ValidEntryValue (funs : FunSignatures) : FullVal → Prop where
  | int (n : Int) : ValidEntryValue funs (.int n)
  | floatBits (bits : UInt64) : ValidEntryValue funs (.floatBits bits)
  | atom (id : Nat) : ValidEntryValue funs (.atom id)
  | nil : ValidEntryValue funs .nil
  | cons {head tail : FullVal} :
      ValidEntryValue funs head → ValidEntryValue funs tail → ValidEntryValue funs (.cons head tail)
  | tuple {elems : List FullVal} : (∀ value ∈ elems, ValidEntryValue funs value) →
      ValidEntryValue funs (.tuple elems)
  | bitstring (slice : BitSlice) : ValidEntryValue funs (.bitstring slice)
  | map {entries : List (FullVal × FullVal)} :
      (∀ entry ∈ entries, ValidEntryValue funs entry.1) →
      (∀ entry ∈ entries, ValidEntryValue funs entry.2) →
      ValidEntryValue funs (.map entries)
  | localFun {modAtom index arity : Nat} {captures : List FullVal} :
      funs modAtom index = some ⟨arity, captures.length⟩ →
      (∀ value ∈ captures, ValidEntryValue funs value) →
      ValidEntryValue funs (.fn (.local modAtom index arity) captures)
  | exportedFun (modAtom funAtom arity : Nat) :
      ValidEntryValue funs (.fn (.exported modAtom funAtom arity) [])
  | record {modAtom nameAtom : Nat} {visibility : RecordVisibility}
      {fields : List (Nat × FullVal)} : (∀ field ∈ fields, ValidEntryValue funs field.2) →
      ValidEntryValue funs (.record modAtom nameAtom visibility fields)
  | pid (identity : EntityId) : ValidEntryValue funs (.pid identity)
  | port (identity : EntityId) : ValidEntryValue funs (.port identity)
  | ref (identity : EntityId) : ValidEntryValue funs (.ref identity)

/-- The boxed-term shape: no raw CoreSSA register value (`.i64` / `.f64` / `.bool`) at any depth.
A `Term`-typed register holds a value of this shape (`ReprOf .Term`): an Erlang boolean in a
term position is the atom `true` / `false` (`FullVal.ofBool true`), never a raw `.bool`, as
production writes it (`mach.rs` `finish_bool` boxes a Term-typed boolean result).
It says nothing about the runtime's internal objects: a match context (`.matchCtx`) and a raw
stacktrace (`.rawStacktrace`) are boxed words in production and have this shape, at any depth. -/
inductive FullVal.TermShape : FullVal → Prop where
  | int (n : Int) : FullVal.TermShape (.int n)
  | floatBits (bits : UInt64) : FullVal.TermShape (.floatBits bits)
  | atom (id : Nat) : FullVal.TermShape (.atom id)
  | nil : FullVal.TermShape .nil
  | cons {head tail : FullVal} : FullVal.TermShape head → FullVal.TermShape tail →
      FullVal.TermShape (.cons head tail)
  | tuple {elems : List FullVal} : (∀ value ∈ elems, FullVal.TermShape value) →
      FullVal.TermShape (.tuple elems)
  | bitstring (slice : BitSlice) : FullVal.TermShape (.bitstring slice)
  | map {entries : List (FullVal × FullVal)} :
      (∀ entry ∈ entries, FullVal.TermShape entry.1) →
      (∀ entry ∈ entries, FullVal.TermShape entry.2) →
      FullVal.TermShape (.map entries)
  | fn {target : FunRef} {env : List FullVal} : (∀ value ∈ env, FullVal.TermShape value) →
      FullVal.TermShape (.fn target env)
  | record {modAtom nameAtom : Nat} {visibility : RecordVisibility}
      {fields : List (Nat × FullVal)} : (∀ field ∈ fields, FullVal.TermShape field.2) →
      FullVal.TermShape (.record modAtom nameAtom visibility fields)
  | pid (identity : EntityId) : FullVal.TermShape (.pid identity)
  | port (identity : EntityId) : FullVal.TermShape (.port identity)
  | ref (identity : EntityId) : FullVal.TermShape (.ref identity)
  | matchCtx (address : Nat) : FullVal.TermShape (.matchCtx address)
  | rawStacktrace {cls : ExcClass} {stacktrace : FullVal} : FullVal.TermShape stacktrace →
      FullVal.TermShape (.rawStacktrace cls stacktrace)

namespace FullVal.TermShape

theorem cons_iff {head tail : FullVal} :
    TermShape (.cons head tail) ↔ TermShape head ∧ TermShape tail :=
  ⟨fun h => by cases h; exact ⟨by assumption, by assumption⟩, fun ⟨h, t⟩ => .cons h t⟩

theorem tuple_iff {elems : List FullVal} :
    TermShape (.tuple elems) ↔ ∀ value ∈ elems, TermShape value :=
  ⟨fun h => by cases h; assumption, .tuple⟩

theorem map_iff {entries : List (FullVal × FullVal)} :
    TermShape (.map entries) ↔
      (∀ entry ∈ entries, TermShape entry.1) ∧ (∀ entry ∈ entries, TermShape entry.2) :=
  ⟨fun h => by cases h; exact ⟨by assumption, by assumption⟩, fun ⟨k, v⟩ => .map k v⟩

theorem fn_iff {target : FunRef} {env : List FullVal} :
    TermShape (.fn target env) ↔ ∀ value ∈ env, TermShape value :=
  ⟨fun h => by cases h; assumption, .fn⟩

theorem record_iff {modAtom nameAtom : Nat} {visibility : RecordVisibility}
    {fields : List (Nat × FullVal)} :
    TermShape (.record modAtom nameAtom visibility fields) ↔ ∀ field ∈ fields, TermShape field.2 :=
  ⟨fun h => by cases h; assumption, .record⟩

theorem rawStacktrace_iff {cls : ExcClass} {stacktrace : FullVal} :
    TermShape (.rawStacktrace cls stacktrace) ↔ TermShape stacktrace :=
  ⟨fun h => by cases h; assumption, .rawStacktrace⟩

theorem not_i64 (value : Int64) : ¬ TermShape (.i64 value) := fun h => by cases h
theorem not_f64 (bits : UInt64) : ¬ TermShape (.f64 bits) := fun h => by cases h
theorem not_bool (value : Bool) : ¬ TermShape (.bool value) := fun h => by cases h

end FullVal.TermShape

/-! ## The canonical key order of maps

A map value stores its bindings strictly ascending in `keyCmp` (`FullVal.MapSorted`), so a map
has exactly one representation and `=` on canonical values coincides with `=:=`.
`keyCmp` compares the prefix-free encodings `enc` lexicographically. It reads the value only:
atoms compare by id, a local fun by its module-local index. It is a normal form, not the BEAM
term order (`compareTerm`, which compares atoms by name) and not the order beamrt keeps a flatmap
in (`beamrt::map::cmp_flat_key`, atoms by name), nor OTP's (atoms by atom-table index,
`erts_cmp_flatmap_keys`); the representation relation sorts what memory holds into it. -/

namespace FullVal

def boolCode (b : Bool) : Int := if b then 1 else 0

def RecordVisibility.code : RecordVisibility → Int
  | .privateFields => 0
  | .exportedFields => 1

def encEntity (e : EntityId) : List Int := [e.node, e.creation, e.id, e.serial]

def encFunRef : FunRef → List Int
  | .local m i a => [0, m, i, a]
  | .exported m f a => [1, m, f, a]
  | .legacy e => [2, e]

mutual
/-- A prefix-free encoding: a constructor tag, then the fields; every list is prefixed by its
length. -/
def enc : FullVal → List Int
  | .int n => [0, n]
  | .floatBits bits => [1, bits.toNat]
  | .atom id => [2, id]
  | .nil => [3]
  | .cons h t => 4 :: (enc h ++ enc t)
  | .tuple es => 5 :: (es.length : Int) :: encList es
  | .bitstring s => 6 :: (s.bits.length : Int) :: s.bits.map boolCode
  | .map es => 7 :: (es.length : Int) :: encPairs es
  | .fn f env => 8 :: (encFunRef f ++ ((env.length : Int) :: encList env))
  | .record m n vis fs => 9 :: (m : Int) :: (n : Int) :: RecordVisibility.code vis :: (fs.length : Int) :: encFields fs
  | .pid e => 10 :: encEntity e
  | .port e => 11 :: encEntity e
  | .ref e => 12 :: encEntity e
  | .matchCtx a => [13, a]
  | .rawStacktrace c t => 14 :: (c.code : Int) :: enc t
  | .i64 v => [15, v.toInt]
  | .f64 bits => [16, bits.toNat]
  | .bool b => [17, boolCode b]

def encList : List FullVal → List Int
  | [] => []
  | v :: vs => enc v ++ encList vs

def encPairs : List (FullVal × FullVal) → List Int
  | [] => []
  | (k, v) :: rest => enc k ++ (enc v ++ encPairs rest)

def encFields : List (Nat × FullVal) → List Int
  | [] => []
  | (n, v) :: rest => (n : Int) :: (enc v ++ encFields rest)
end

/-- Lexicographic comparison of integer lists. -/
def lexCmp : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if a = b then lexCmp as bs else .gt

/-- The canonical key order of maps: a strict total order whose equality is `=`
(`FullValueOrder.lean`). -/
def keyCmp (a b : FullVal) : Ordering := lexCmp (enc a) (enc b)

/-- Insert a binding into bindings ascending in `keyCmp`; a binding of the same key is
replaced. -/
def insertKey (key value : FullVal) : List (FullVal × FullVal) → List (FullVal × FullVal)
  | [] => [(key, value)]
  | (k, v) :: rest =>
    match keyCmp key k with
    | .lt => (key, value) :: (k, v) :: rest
    | .eq => (key, value) :: rest
    | .gt => (k, v) :: insertKey key value rest

/-- Sort bindings into `keyCmp` order; of two bindings of one key the later wins. -/
def canonPairs (entries : List (FullVal × FullVal)) : List (FullVal × FullVal) :=
  entries.foldl (fun acc (k, v) => insertKey k v acc) []

end FullVal

namespace FullVal

mutual

/-- The existing term universe mapped into the extended one. -/
def ofVal : Val → FullVal
  | .int n => .int n
  | .floatBits bits => .floatBits bits
  | .atom id => .atom id
  | .nil => .nil
  | .cons h t => .cons (ofVal h) (ofVal t)
  | .tuple es => .tuple (ofVals es)
  | .binary bytes => .bitstring (BitSlice.ofBytes bytes)
  | .map entries => .map (canonPairs (ofPairs entries))
  | .pid id => .pid ⟨0, 0, id, 0⟩
  | .fn entry env => .fn (.legacy entry) (ofVals env)

def ofVals : List Val → List FullVal
  | [] => []
  | v :: vs => ofVal v :: ofVals vs

def ofPairs : List (Val × Val) → List (FullVal × FullVal)
  | [] => []
  | (k, v) :: rest => (ofVal k, ofVal v) :: ofPairs rest

end

mutual

/-- Exact term equality for well-formed values. In particular, maps compare
extensionally regardless of their storage order. Valid maps have unique keys. -/
def exactEq : FullVal → FullVal → Bool
  | .int a, .int b => a == b
  | .floatBits a, .floatBits b => a == b
  | .atom a, .atom b => a == b
  | .nil, .nil => true
  | .cons h t, .cons h' t' => exactEq h h' && exactEq t t'
  | .tuple vs, .tuple ws => exactEqList vs ws
  | .bitstring a, .bitstring b => a == b
  | .map vs, .map ws => vs.length == ws.length && equalBindings vs ws
  | .fn f vs, .fn g ws => f == g && exactEqList vs ws
  -- OTP 29.1.2 compares the whole record definition (`utils.c:1181`), so the
  -- exported flag takes part in `=:=`.
  | .record m n v vs, .record m' n' v' ws =>
    m == m' && n == n' && v == v' && equalFields vs ws
  | .pid a, .pid b | .port a, .port b | .ref a, .ref b => a == b
  | .matchCtx a, .matchCtx b => a == b
  | .rawStacktrace c t, .rawStacktrace d u => decide (c = d) && exactEq t u
  | .i64 a, .i64 b => a == b
  | .f64 a, .f64 b => a == b
  | .bool a, .bool b => a == b
  | _, _ => false
termination_by v w => sizeOf v + sizeOf w
decreasing_by all_goals simp_wf; omega

def exactEqList : List FullVal → List FullVal → Bool
  | [], [] => true
  | v :: vs, w :: ws => exactEq v w && exactEqList vs ws
  | _, _ => false
termination_by vs ws => sizeOf vs + sizeOf ws
decreasing_by all_goals simp_wf; omega

def equalBinding (key value : FullVal) : List (FullVal × FullVal) → Bool
  | [] => false
  | (k, v) :: rest =>
    if exactEq key k then exactEq value v else equalBinding key value rest
termination_by entries => sizeOf key + sizeOf value + sizeOf entries + 1
decreasing_by all_goals simp_wf; omega

def equalBindings : List (FullVal × FullVal) → List (FullVal × FullVal) → Bool
  | [], _ => true
  | (k, v) :: rest, other => equalBinding k v other && equalBindings rest other
termination_by xs ys => sizeOf xs + sizeOf ys
decreasing_by all_goals simp_wf; omega

def equalFields : List (Nat × FullVal) → List (Nat × FullVal) → Bool
  | [], [] => true
  | (k, v) :: vs, (l, w) :: ws => k == l && exactEq v w && equalFields vs ws
  | _, _ => false
termination_by xs ys => sizeOf xs + sizeOf ys
decreasing_by all_goals simp_wf; omega

end

/-- A boolean result in the representation its destination selects: the atom `true` / `false`
for a `Term` destination (`boxed`), the raw register `.bool` for a `Bool` destination. -/
def ofBool (boxed value : Bool) : FullVal :=
  if boxed then .atom (if value then atomTrue else atomFalse) else .bool value

@[simp] theorem ofBool_raw (value : Bool) : ofBool false value = .bool value := rfl

@[simp] theorem ofBool_boxed (value : Bool) :
    ofBool true value = .atom (if value then atomTrue else atomFalse) := rfl

theorem ofBool_termShape (value : Bool) : TermShape (ofBool true value) := .atom _

end FullVal

/-- A mutable match cursor over an immutable bitstring. Aliases share a heap slot. -/
structure MatchCtx where
  slice : BitSlice
  position : Nat
  deriving Repr, DecidableEq, Inhabited

namespace MatchCtx

def remaining (ctx : MatchCtx) : Nat := ctx.slice.bits.length - ctx.position

def seek (ctx : MatchCtx) (position : Nat) : Option MatchCtx :=
  if position ≤ ctx.slice.bits.length then some { ctx with position } else none

def take (ctx : MatchCtx) (width : Nat) : Option (BitSlice × MatchCtx) := do
  let part ← ctx.slice.extract ctx.position width
  return (part, { ctx with position := ctx.position + width })

theorem take_position {ctx ctx' : MatchCtx} {width : Nat} {part : BitSlice}
    (h : ctx.take width = some (part, ctx')) :
    ctx'.position = ctx.position + width ∧ ctx'.slice = ctx.slice := by
  unfold take at h
  cases hpart : ctx.slice.extract ctx.position width <;> simp [hpart] at h
  rcases h with ⟨_, rfl⟩
  exact ⟨rfl, rfl⟩

end MatchCtx

/-- Logical process heap. Immutable objects are represented by their content in `FullVal`.
Mutable match contexts have stable, process-local addresses. -/
abbrev FullHeap := Array MatchCtx

/-- The extended interpretation of tagged words covered by Phase 2. -/
def RefinesLegacyWord (mem : Mem) (word : UInt64) (v : FullVal) : Prop :=
  ∃ old, RefinesVal mem word old ∧ FullVal.ofVal old = v

theorem refinesLegacyWord_of_refinesVal {mem : Mem} {word : UInt64} {val : Val}
    (h : RefinesVal mem word val) : RefinesLegacyWord mem word (FullVal.ofVal val) :=
  ⟨val, h, rfl⟩

end BeamcProofs.Spec
