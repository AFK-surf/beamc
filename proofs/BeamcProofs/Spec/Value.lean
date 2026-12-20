/-
  BEAM semantic values — the term universe shared by every specification interpreter
  (`BeamSpec`, `SsaSpec`, `MachSpec`).

  * `Val`: mathematical BEAM terms (unbounded integers, IEEE-754 floats as bit patterns,
    atoms as global atom ids, lists, tuples, binaries, maps, pids, funs).
  * `ExcClass` / `Outcome`: how an evaluation ends (value, exception, yield to the scheduler,
    halt).
  * `valEqExact`: `=:=` (exact equality; floats compare by bit pattern, as in OTP 27+ where
    `0.0 =/= -0.0`).
  * `typeRank` / `TermLt`: the Erlang standard term order (number < atom < reference < fun <
    port < pid < tuple < map < nil < list < bitstring).
  * `RefinesVal w mem v`: the 64-bit tagged `Eterm` word `w`, read in heap `mem`, represents
    `v` — bit-exact with `beamc_core::abi` (primary tags, immediate sub-tags, header words).

  Pure Lean 4 (no Mathlib): this file and the other spec files check in seconds.
-/
namespace BeamcProofs.Spec

/-- A BEAM term. Maps are kept as association lists in key order (the canonical form the
runtime keeps for flatmaps); funs are a code reference plus captured environment. -/
inductive Val where
  | int : Int → Val
  | floatBits : UInt64 → Val
  | atom : Nat → Val
  | nil : Val
  | cons : Val → Val → Val
  | tuple : List Val → Val
  | binary : List UInt8 → Val
  | map : List (Val × Val) → Val
  | pid : Nat → Val
  | fn : Nat → List Val → Val
  deriving Repr, Inhabited

mutual
/-- Structural equality test on terms. -/
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .floatBits a, .floatBits b => a == b
  | .atom a, .atom b => a == b
  | .nil, .nil => true
  | .cons h1 t1, .cons h2 t2 => Val.beq h1 h2 && Val.beq t1 t2
  | .tuple xs, .tuple ys => Val.beqList xs ys
  | .binary a, .binary b => a == b
  | .map xs, .map ys => Val.beqPairs xs ys
  | .pid a, .pid b => a == b
  | .fn a xs, .fn b ys => a == b && Val.beqList xs ys
  | _, _ => false

def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && Val.beqList as bs
  | _, _ => false

def Val.beqPairs : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (k1, v1) :: as, (k2, v2) :: bs => Val.beq k1 k2 && Val.beq v1 v2 && Val.beqPairs as bs
  | _, _ => false
end

mutual
theorem Val.beq_iff : ∀ (a b : Val), Val.beq a b = true ↔ a = b
  | .int x, b => by cases b <;> simp [Val.beq]
  | .floatBits x, b => by cases b <;> simp [Val.beq]
  | .atom x, b => by cases b <;> simp [Val.beq]
  | .nil, b => by cases b <;> simp [Val.beq]
  | .cons h t, b => by
      cases b <;> simp [Val.beq, Val.beq_iff h, Val.beq_iff t]
  | .tuple xs, b => by cases b <;> simp [Val.beq, Val.beqList_iff xs]
  | .binary x, b => by cases b <;> simp [Val.beq]
  | .map xs, b => by cases b <;> simp [Val.beq, Val.beqPairs_iff xs]
  | .pid x, b => by cases b <;> simp [Val.beq]
  | .fn x xs, b => by cases b <;> simp [Val.beq, Val.beqList_iff xs]

theorem Val.beqList_iff : ∀ (as bs : List Val), Val.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Val.beqList]
  | a :: as, bs => by
      cases bs <;> simp [Val.beqList, Val.beq_iff a, Val.beqList_iff as]

theorem Val.beqPairs_iff : ∀ (as bs : List (Val × Val)), Val.beqPairs as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Val.beqPairs]
  | (k, v) :: as, bs => by
      cases bs with
      | nil => simp [Val.beqPairs]
      | cons p bs =>
        obtain ⟨k2, v2⟩ := p
        simp [Val.beqPairs, Val.beq_iff k, Val.beq_iff v, Val.beqPairs_iff as, and_assoc]
end

instance : DecidableEq Val := fun a b => decidable_of_iff _ (Val.beq_iff a b)

/-- Exception classes (`abi::EXC_THROW` = 1, `EXC_ERROR` = 2, `EXC_EXIT` = 3). -/
inductive ExcClass where
  | throw
  | error
  | exit
  deriving Repr, DecidableEq, Inhabited

/-- The `ProcessCtx.exc_class` code of a class (bit-exact with `beamc_core::abi`). -/
def ExcClass.code : ExcClass → Nat
  | .throw => 1
  | .error => 2
  | .exit => 3

theorem ExcClass.code_injective (a b : ExcClass) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [ExcClass.code]

/-- How an evaluation ends. `yield` = the reduction budget ran out (the scheduler resumes the
process later); `halt` = the process terminated normally with no value to return. -/
inductive Outcome where
  | val : Val → Outcome
  | exc : ExcClass → Val → Outcome
  | yield : Outcome
  | halt : Outcome
  deriving Repr, DecidableEq, Inhabited

/-! ## Well-known atoms (bit-exact with `beamc_core::abi::ATOM_*`) -/

def atomFalse : Nat := 0
def atomTrue : Nat := 1
def atomBadarg : Nat := 5
def atomBadarith : Nat := 6
def atomBadmatch : Nat := 7
def atomFunctionClause : Nat := 8
def atomCaseClause : Nat := 9

def Val.ofBool (b : Bool) : Val := .atom (if b then atomTrue else atomFalse)

/-! ## Exact equality (`=:=`) -/

/-- `=:=`. Structural equality of terms; floats compare by IEEE-754 bit pattern. -/
def valEqExact (a b : Val) : Bool := decide (a = b)

theorem valEqExact_iff (a b : Val) : valEqExact a b = true ↔ a = b := by
  simp [valEqExact]

theorem valEqExact_refl (a : Val) : valEqExact a a = true := by
  simp [valEqExact]

theorem valEqExact_symm (a b : Val) : valEqExact a b = valEqExact b a := by
  unfold valEqExact
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun e => h e.symm
    rw [decide_eq_false h, decide_eq_false h']

theorem valEqExact_trans (a b c : Val) (h1 : valEqExact a b = true)
    (h2 : valEqExact b c = true) : valEqExact a c = true := by
  rw [valEqExact_iff] at *
  exact h1.trans h2

/-! ## Standard term order -/

/-- Rank of a term's type in the Erlang standard order
`number < atom < reference < fun < port < pid < tuple < map < nil < list < bitstring`
(references and ports are not first-class in compiled literals and get no `Val` form). -/
def typeRank : Val → Nat
  | .int _ => 0
  | .floatBits _ => 0
  | .atom _ => 1
  | .fn _ _ => 3
  | .pid _ => 5
  | .tuple _ => 6
  | .map _ => 7
  | .nil => 8
  | .cons _ _ => 9
  | .binary _ => 10

mutual
/-- Strict standard term order (the part `beamc-core` relies on: different types by rank,
integers numerically, atoms by id, pids by number, tuples by size then elements, lists
lexicographically, binaries lexicographically by bytes). Floats only compare with other
values through their rank (mixed int/float comparison is a runtime BIF, not compiled). -/
inductive TermLt : Val → Val → Prop where
  | rank {a b : Val} : typeRank a < typeRank b → TermLt a b
  | int {m n : Int} : m < n → TermLt (.int m) (.int n)
  | atom {x y : Nat} : x < y → TermLt (.atom x) (.atom y)
  | pid {x y : Nat} : x < y → TermLt (.pid x) (.pid y)
  | tupleSize {xs ys : List Val} : xs.length < ys.length → TermLt (.tuple xs) (.tuple ys)
  | tupleElems {xs ys : List Val} : xs.length = ys.length → ListLt xs ys →
      TermLt (.tuple xs) (.tuple ys)
  | consHead {h1 h2 t1 t2 : Val} : TermLt h1 h2 → TermLt (.cons h1 t1) (.cons h2 t2)
  | consTail {h t1 t2 : Val} : TermLt t1 t2 → TermLt (.cons h t1) (.cons h t2)

/-- Lexicographic order on equal-length element lists. -/
inductive ListLt : List Val → List Val → Prop where
  | head {a b : Val} {as bs : List Val} : TermLt a b → ListLt (a :: as) (b :: bs)
  | tail {a : Val} {as bs : List Val} : ListLt as bs → ListLt (a :: as) (a :: bs)
end

mutual
theorem TermLt.irrefl : ∀ {a b : Val}, TermLt a b → a ≠ b
  | _, _, .rank h, e => by subst e; exact Nat.lt_irrefl _ h
  | _, _, .int h, e => by cases e; exact Int.lt_irrefl _ h
  | _, _, .atom h, e => by cases e; exact Nat.lt_irrefl _ h
  | _, _, .pid h, e => by cases e; exact Nat.lt_irrefl _ h
  | _, _, .tupleSize h, e => by cases e; exact Nat.lt_irrefl _ h
  | _, _, .tupleElems _ h, e => by cases e; exact ListLt.irrefl h rfl
  | _, _, .consHead h, e => by cases e; exact TermLt.irrefl h rfl
  | _, _, .consTail h, e => by cases e; exact TermLt.irrefl h rfl

theorem ListLt.irrefl : ∀ {as bs : List Val}, ListLt as bs → as ≠ bs
  | _, _, .head h, e => by cases e; exact TermLt.irrefl h rfl
  | _, _, .tail h, e => by cases e; exact ListLt.irrefl h rfl
end

/-- Values of a strictly smaller type rank are smaller (the rank part of the order). -/
theorem TermLt.of_rank {a b : Val} (h : typeRank a < typeRank b) : TermLt a b := .rank h

/-- The order never inverts ranks: `a < b` implies `rank a ≤ rank b`. -/
theorem TermLt.rank_le : ∀ {a b : Val}, TermLt a b → typeRank a ≤ typeRank b
  | _, _, .rank h => Nat.le_of_lt h
  | _, _, .int _ => Nat.le_refl _
  | _, _, .atom _ => Nat.le_refl _
  | _, _, .pid _ => Nat.le_refl _
  | _, _, .tupleSize _ => Nat.le_refl _
  | _, _, .tupleElems _ _ => Nat.le_refl _
  | _, _, .consHead _ => Nat.le_refl _
  | _, _, .consTail _ => Nat.le_refl _

/-! ## Eterm refinement (bit-exact with `beamc_core::abi`) -/

/-- Fixnum range of `abi::encode_small` (60-bit signed). -/
def fixMin : Int := -(2 ^ 59)
def fixMax : Int := 2 ^ 59 - 1

def IsFixnum (n : Int) : Prop := fixMin ≤ n ∧ n ≤ fixMax

/-- `abi::encode_small`: `(n << 4) | 0xF` in 64-bit two's complement. -/
def encodeSmall (n : Int) : UInt64 := UInt64.ofInt (n * 16 + 15)

/-- `abi::encode_atom`: `(id << 6) | 0x0B`. -/
def encodeAtom (id : Nat) : UInt64 := UInt64.ofNat (id * 64 + 0x0B)

/-- `abi::TERM_NIL`. -/
def termNil : UInt64 := 0x1B

/-- Local pid immediate: `(n << IMMED2_SHIFT) | TAG_PID` = `(n << 6) | 0x3`
(`beamrt::term::Eterm::from_pid`). -/
def encodePid (n : Nat) : UInt64 := UInt64.ofNat (n * 64 + 0x3)

/-- Local port immediate: `(n << IMMED2_SHIFT) | TAG_PORT` = `(n << 6) | 0x7`
(`beamrt::term::Eterm::from_port`). -/
def encodePort (n : Nat) : UInt64 := UInt64.ofNat (n * 64 + 0x7)

/-- `abi::make_header(subtag, arity)`. The arity field is the 58 bits above
`HDR_ARITY_SHIFT = 6`; the refinement only uses arities below `2 ^ 58`, where the encoding is
injective (`makeHeader` itself wraps modulo `2 ^ 64`, like the Rust shift). -/
def makeHeader (subtag arity : Nat) : UInt64 := UInt64.ofNat (arity * 64 + subtag)

def hdrTuple : Nat := 0x00
/-- `abi::HDR_REF` (`0x04 << 2`): a local reference (`term.rs` `HDR_REF`). -/
def hdrRef : Nat := 0x10
def hdrBignumPos : Nat := 0x08
def hdrBignumNeg : Nat := 0x0C
def hdrFun : Nat := 0x14
/-- `abi::HDR_EXPORT` (`0x07 << 2`): an export fun `fun M:F/A` (`term.rs` `HDR_EXPORT`). -/
def hdrExport : Nat := 0x1C
def hdrFloat : Nat := 0x18
def hdrRefcBin : Nat := 0x20
def hdrHeapBin : Nat := 0x24
def hdrSubBin : Nat := 0x28
def hdrMap : Nat := 0x2C
/-- `abi::HDR_RESOURCE_BIN` (`0x01 << 2`): a NIF resource, a reference (`term.rs` `HDR_RESOURCE_BIN`). -/
def hdrResourceBin : Nat := 0x04
/-- `abi::HDR_EXT_PID` (`0x0D << 2`): a pid of another node (`term.rs` `make_ext_pid`). -/
def hdrExtPid : Nat := 0x34
/-- `abi::HDR_EXT_PORT` (`0x0E << 2`): a port of another node (`term.rs` `make_ext_port`). -/
def hdrExtPort : Nat := 0x38
/-- `abi::HDR_EXT_REF` (`0x0F << 2`): a reference of another node (`term.rs` `make_ext_ref`). -/
def hdrExtRef : Nat := 0x3C

/-- A process heap: 64-bit words by byte address (`none` = not mapped). -/
abbrev Mem := Nat → Option UInt64

/-- Value of little-endian 64-bit limbs. -/
def limbsVal : List UInt64 → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * limbsVal ws

mutual
/-- `RefinesVal w mem v`: word `w` represents term `v` in heap `mem`. Boxed pointers are
8-byte aligned addresses tagged in their low 2 bits (`abi::TAG_PRIMARY_LIST` = 1,
`TAG_PRIMARY_BOXED` = 2). -/
inductive RefinesVal (mem : Mem) : UInt64 → Val → Prop where
  | small {n : Int} : IsFixnum n → RefinesVal mem (encodeSmall n) (.int n)
  | atom {id : Nat} : id < 2 ^ 32 → RefinesVal mem (encodeAtom id) (.atom id)
  | nil : RefinesVal mem termNil .nil
  | pid {n : Nat} : n < 2 ^ 58 → RefinesVal mem (encodePid n) (.pid n)
  | cons {p : Nat} {hw tw : UInt64} {h t : Val} :
      p % 8 = 0 → p < 2 ^ 64 →
      mem p = some hw → mem (p + 8) = some tw →
      RefinesVal mem hw h → RefinesVal mem tw t →
      RefinesVal mem (UInt64.ofNat (p + 1)) (.cons h t)
  | tuple {p : Nat} {es : List Val} :
      p % 8 = 0 → p < 2 ^ 64 → es.length < 2 ^ 58 →
      mem p = some (makeHeader hdrTuple es.length) →
      RefinesElems mem (p + 8) es →
      RefinesVal mem (UInt64.ofNat (p + 2)) (.tuple es)
  | float {p : Nat} {bits : UInt64} :
      p % 8 = 0 → p < 2 ^ 64 →
      mem p = some (makeHeader hdrFloat 1) → mem (p + 8) = some bits →
      RefinesVal mem (UInt64.ofNat (p + 2)) (.floatBits bits)
  | bignum {p : Nat} {n : Int} {limbs : List UInt64} :
      p % 8 = 0 → p < 2 ^ 64 → ¬ IsFixnum n → limbs.length < 2 ^ 58 →
      mem p = some (makeHeader (if n < 0 then hdrBignumNeg else hdrBignumPos) limbs.length) →
      RefinesLimbs mem (p + 8) limbs → limbsVal limbs = n.natAbs →
      RefinesVal mem (UInt64.ofNat (p + 2)) (.int n)

/-- `es` stored in consecutive words from address `a`. -/
inductive RefinesElems (mem : Mem) : Nat → List Val → Prop where
  | nil {a : Nat} : RefinesElems mem a []
  | cons {a : Nat} {w : UInt64} {e : Val} {es : List Val} :
      mem a = some w → RefinesVal mem w e → RefinesElems mem (a + 8) es →
      RefinesElems mem a (e :: es)

/-- Bignum limbs stored in consecutive words from address `a`. -/
inductive RefinesLimbs (mem : Mem) : Nat → List UInt64 → Prop where
  | nil {a : Nat} : RefinesLimbs mem a []
  | cons {a : Nat} {w : UInt64} {ws : List UInt64} :
      mem a = some w → RefinesLimbs mem (a + 8) ws → RefinesLimbs mem a (w :: ws)
end

/-- Primary tag (low 2 bits) of a word. -/
def primaryTag (w : UInt64) : Nat := w.toNat % 4

theorem encodeAtom_toNat (id : Nat) (h : id < 2 ^ 32) :
    (encodeAtom id).toNat = id * 64 + 0x0B := by
  unfold encodeAtom
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

theorem encodePid_toNat (n : Nat) (h : n < 2 ^ 58) :
    (encodePid n).toNat = n * 64 + 3 := by
  unfold encodePid
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

/-- Atoms are immediates (primary tag 3) with immediate-2 sub-tag `0x0B`. -/
theorem encodeAtom_tags (id : Nat) (h : id < 2 ^ 32) :
    primaryTag (encodeAtom id) = 3 ∧ (encodeAtom id).toNat % 64 = 0x0B := by
  unfold primaryTag
  rw [encodeAtom_toNat id h]
  omega

/-- Local pids are immediates with immediate-2 sub-tag `0x3` (`abi::TAG_PID`). -/
theorem encodePid_tags (n : Nat) (h : n < 2 ^ 58) :
    primaryTag (encodePid n) = 3 ∧ (encodePid n).toNat % 64 = 3 := by
  unfold primaryTag
  rw [encodePid_toNat n h]
  omega

/-- Atom words never collide with `[]`, local pids or each other. -/
theorem encodeAtom_injective (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : encodeAtom a = encodeAtom b) : a = b := by
  have := congrArg UInt64.toNat h
  rw [encodeAtom_toNat a ha, encodeAtom_toNat b hb] at this
  omega

theorem encodeAtom_ne_nil (a : Nat) (ha : a < 2 ^ 32) : encodeAtom a ≠ termNil := by
  intro h
  have := congrArg UInt64.toNat h
  rw [encodeAtom_toNat a ha] at this
  simp [termNil] at this
  omega

theorem encodeAtom_ne_pid (a n : Nat) (ha : a < 2 ^ 32) (hn : n < 2 ^ 58) :
    encodeAtom a ≠ encodePid n := by
  intro h
  have := congrArg UInt64.toNat h
  rw [encodeAtom_toNat a ha, encodePid_toNat n hn] at this
  omega

/-- Pid words are injective, and neither pids nor atoms are `THE_NON_VALUE` (`0x13`). -/
theorem encodePid_injective (a b : Nat) (ha : a < 2 ^ 58) (hb : b < 2 ^ 58)
    (h : encodePid a = encodePid b) : a = b := by
  have := congrArg UInt64.toNat h
  rw [encodePid_toNat a ha, encodePid_toNat b hb] at this
  omega

/-- `abi::TERM_THE_NON_VALUE`: the "no value" marker of a raised exception. -/
def termTheNonValue : UInt64 := 0x13

theorem encodePid_ne_theNonValue (n : Nat) (hn : n < 2 ^ 58) :
    encodePid n ≠ termTheNonValue := by
  intro h
  have := congrArg UInt64.toNat h
  rw [encodePid_toNat n hn] at this
  simp [termTheNonValue] at this
  omega

theorem encodeAtom_ne_theNonValue (a : Nat) (ha : a < 2 ^ 32) :
    encodeAtom a ≠ termTheNonValue := by
  intro h
  have := congrArg UInt64.toNat h
  rw [encodeAtom_toNat a ha] at this
  simp [termTheNonValue] at this
  omega

/-- Small integers carry the small tag `0xF` in their low 4 bits. -/
theorem encodeSmall_toNat_mod (n : Int) : (encodeSmall n).toNat % 16 = 15 := by
  unfold encodeSmall UInt64.ofInt
  rw [UInt64.toNat_ofNat']
  have h0 : 0 ≤ (n * 16 + 15) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h1 : (n * 16 + 15) % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have e : (((n * 16 + 15) % 2 ^ 64).toNat : Int) = (n * 16 + 15) % 2 ^ 64 :=
    Int.toNat_of_nonneg h0
  generalize hm : ((n * 16 + 15) % 2 ^ 64).toNat = m at e ⊢
  have lt : m < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt lt]
  omega

theorem encodeSmall_ne_theNonValue (n : Int) : encodeSmall n ≠ termTheNonValue := by
  intro h
  have := encodeSmall_toNat_mod n
  rw [h] at this
  simp [termTheNonValue] at this

theorem termNil_ne_theNonValue : termNil ≠ termTheNonValue := by
  decide

/-- Below `2 ^ 58` the header word determines subtag and arity. -/
theorem makeHeader_toNat (subtag arity : Nat) (hs : subtag < 64) (ha : arity < 2 ^ 58) :
    (makeHeader subtag arity).toNat = arity * 64 + subtag := by
  unfold makeHeader
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

theorem makeHeader_injective {s1 a1 s2 a2 : Nat} (hs1 : s1 < 64) (hs2 : s2 < 64)
    (ha1 : a1 < 2 ^ 58) (ha2 : a2 < 2 ^ 58) (h : makeHeader s1 a1 = makeHeader s2 a2) :
    s1 = s2 ∧ a1 = a2 := by
  have := congrArg UInt64.toNat h
  rw [makeHeader_toNat s1 a1 hs1 ha1, makeHeader_toNat s2 a2 hs2 ha2] at this
  omega

/-! ## Functionality: a word represents at most one term

A word's class (`wordClass`) tells small integers, list pointers, boxed pointers and the
immediate-2 kinds apart; boxed objects are then told apart by their header subtag, which
`makeHeader_injective` recovers because every refined arity is below `2 ^ 58`. -/

/-- The tag class of a word: `0` small, `1` list pointer, `2` boxed pointer, otherwise the
immediate-2 sub-tag (`0x03` pid, `0x0B` atom, `0x1B` = `[]`, `0x13` = `THE_NON_VALUE`). -/
def wordClass (w : UInt64) : Nat :=
  if w.toNat % 16 = 15 then 0
  else if w.toNat % 4 = 1 then 1
  else if w.toNat % 4 = 2 then 2
  else w.toNat % 64

theorem wordClass_small (n : Int) : wordClass (encodeSmall n) = 0 := by
  unfold wordClass
  simp [encodeSmall_toNat_mod n]

theorem wordClass_atom {id : Nat} (h : id < 2 ^ 32) : wordClass (encodeAtom id) = 0x0B := by
  unfold wordClass
  rw [encodeAtom_toNat id h]
  split <;> (try split) <;> (try split) <;> omega

theorem wordClass_pid {n : Nat} (h : n < 2 ^ 58) : wordClass (encodePid n) = 0x03 := by
  unfold wordClass
  rw [encodePid_toNat n h]
  split <;> (try split) <;> (try split) <;> omega

theorem encodePort_toNat (n : Nat) (h : n < 2 ^ 58) :
    (encodePort n).toNat = n * 64 + 7 := by
  unfold encodePort
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

theorem wordClass_port {n : Nat} (h : n < 2 ^ 58) : wordClass (encodePort n) = 0x07 := by
  unfold wordClass
  rw [encodePort_toNat n h]
  split <;> (try split) <;> (try split) <;> omega

theorem wordClass_nil : wordClass termNil = 0x1B := by decide

theorem wordClass_theNonValue : wordClass termTheNonValue = 0x13 := by decide

theorem ptr_toNat {p k : Nat} (hp : p % 8 = 0) (hlt : p < 2 ^ 64) (hk : k < 8) :
    (UInt64.ofNat (p + k)).toNat = p + k := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem wordClass_list {p : Nat} (hp : p % 8 = 0) (hlt : p < 2 ^ 64) :
    wordClass (UInt64.ofNat (p + 1)) = 1 := by
  unfold wordClass
  rw [ptr_toNat hp hlt (by decide)]
  split <;> (try split) <;> omega

theorem wordClass_boxed {p : Nat} (hp : p % 8 = 0) (hlt : p < 2 ^ 64) :
    wordClass (UInt64.ofNat (p + 2)) = 2 := by
  unfold wordClass
  rw [ptr_toNat hp hlt (by decide)]
  split <;> (try split) <;> (try split) <;> omega

/-- Two pointers with the same tag and the same word are the same address. -/
theorem ptr_inj {p q k : Nat} (hp : p % 8 = 0) (hpl : p < 2 ^ 64) (hq : q % 8 = 0)
    (hql : q < 2 ^ 64) (hk : k < 8) (e : UInt64.ofNat (p + k) = UInt64.ofNat (q + k)) :
    p = q := by
  have := congrArg UInt64.toNat e
  rw [ptr_toNat hp hpl hk, ptr_toNat hq hql hk] at this
  omega

theorem encodeSmall_inj {m n : Int} (hm : IsFixnum m) (hn : IsFixnum n)
    (e : encodeSmall m = encodeSmall n) : m = n := by
  have := congrArg UInt64.toNat e
  unfold encodeSmall UInt64.ofInt at this
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this
  unfold IsFixnum fixMin fixMax at hm hn
  have hm0 : 0 ≤ (m * 16 + 15) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have hn0 : 0 ≤ (n * 16 + 15) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have hm1 : (m * 16 + 15) % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have hn1 : (n * 16 + 15) % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have em : (((m * 16 + 15) % 2 ^ 64).toNat : Int) = (m * 16 + 15) % 2 ^ 64 :=
    Int.toNat_of_nonneg hm0
  have en : (((n * 16 + 15) % 2 ^ 64).toNat : Int) = (n * 16 + 15) % 2 ^ 64 :=
    Int.toNat_of_nonneg hn0
  generalize ((m * 16 + 15) % 2 ^ 64).toNat = a at em this
  generalize ((n * 16 + 15) % 2 ^ 64).toNat = b at en this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- No refined word is `THE_NON_VALUE`. -/
theorem RefinesVal.ne_theNonValue {mem : Mem} {w : UInt64} {v : Val} (h : RefinesVal mem w v) :
    w ≠ termTheNonValue := by
  intro e
  have c := congrArg wordClass e
  rw [wordClass_theNonValue] at c
  cases h with
  | small => rw [wordClass_small] at c; omega
  | atom ha => rw [wordClass_atom ha] at c; omega
  | nil => rw [wordClass_nil] at c; omega
  | pid hn => rw [wordClass_pid hn] at c; omega
  | cons al lt => rw [wordClass_list al lt] at c; omega
  | tuple al lt => rw [wordClass_boxed al lt] at c; omega
  | float al lt => rw [wordClass_boxed al lt] at c; omega
  | bignum al lt => rw [wordClass_boxed al lt] at c; omega

private theorem hdr_ne {s1 a1 s2 a2 : Nat} (hs1 : s1 < 64) (hs2 : s2 < 64) (ha1 : a1 < 2 ^ 58)
    (ha2 : a2 < 2 ^ 58) (hne : s1 ≠ s2) : makeHeader s1 a1 ≠ makeHeader s2 a2 :=
  fun e => hne (makeHeader_injective hs1 hs2 ha1 ha2 e).1

private theorem some_inj {a b : UInt64} {x : Option UInt64} (ha : x = some a) (hb : x = some b) :
    a = b := by
  rw [ha] at hb; exact Option.some.inj hb

mutual
/-- **Functionality.** In a fixed heap, a word represents at most one term. -/
theorem RefinesVal.functional {mem : Mem} :
    ∀ {w w' : UInt64} {v v' : Val}, RefinesVal mem w v → RefinesVal mem w' v' → w = w' → v = v'
  | _, _, _, _, .small hn, h2, e => by
    cases h2 with
    | small hn' => rw [encodeSmall_inj hn hn' e]
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_small, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_small, wordClass_nil] at c; omega)
      | (rw [wordClass_small, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_small, wordClass_list ‹_› ‹_›] at c; omega)
      | (rw [wordClass_small, wordClass_boxed ‹_› ‹_›] at c; omega)
  | _, _, _, _, .atom ha, h2, e => by
    cases h2 with
    | atom ha' =>
      have := congrArg UInt64.toNat e
      rw [encodeAtom_toNat _ ha, encodeAtom_toNat _ ha'] at this
      congr 1; omega
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_atom ha, wordClass_small] at c; omega)
      | (rw [wordClass_atom ha, wordClass_nil] at c; omega)
      | (rw [wordClass_atom ha, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_atom ha, wordClass_list ‹_› ‹_›] at c; omega)
      | (rw [wordClass_atom ha, wordClass_boxed ‹_› ‹_›] at c; omega)
  | _, _, _, _, .nil, h2, e => by
    cases h2 with
    | nil => rfl
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_nil, wordClass_small] at c; omega)
      | (rw [wordClass_nil, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_nil, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_nil, wordClass_list ‹_› ‹_›] at c; omega)
      | (rw [wordClass_nil, wordClass_boxed ‹_› ‹_›] at c; omega)
  | _, _, _, _, .pid hn, h2, e => by
    cases h2 with
    | pid hn' =>
      have := congrArg UInt64.toNat e
      rw [encodePid_toNat _ hn, encodePid_toNat _ hn'] at this
      congr 1; omega
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_pid hn, wordClass_small] at c; omega)
      | (rw [wordClass_pid hn, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_pid hn, wordClass_nil] at c; omega)
      | (rw [wordClass_pid hn, wordClass_list ‹_› ‹_›] at c; omega)
      | (rw [wordClass_pid hn, wordClass_boxed ‹_› ‹_›] at c; omega)
  | _, _, _, _, .cons al lt hh ht rh rt, h2, e => by
    cases h2 with
    | cons al' lt' hh' ht' rh' rt' =>
      cases ptr_inj al lt al' lt' (by decide) e
      have eh := some_inj hh hh'
      have et := some_inj ht ht'
      rw [RefinesVal.functional rh rh' eh, RefinesVal.functional rt rt' et]
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_list al lt, wordClass_small] at c; omega)
      | (rw [wordClass_list al lt, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_list al lt, wordClass_nil] at c; omega)
      | (rw [wordClass_list al lt, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_list al lt, wordClass_boxed ‹_› ‹_›] at c; omega)
  | _, _, _, _, .tuple al lt ln hd re, h2, e => by
    cases h2 with
    | tuple al' lt' ln' hd' re' =>
      cases ptr_inj al lt al' lt' (by decide) e
      have := (makeHeader_injective (by decide) (by decide) ln ln' (some_inj hd hd')).2
      rw [RefinesElems.functional re re' this]
    | float al' lt' hd' =>
      cases ptr_inj al lt al' lt' (by decide) e
      exact absurd (some_inj hd hd') (hdr_ne (by decide) (by decide) ln (by decide) (by decide))
    | bignum al' lt' _ ln' hd' =>
      cases ptr_inj al lt al' lt' (by decide) e
      exact absurd (some_inj hd hd')
        (hdr_ne (by decide) (by split <;> decide) ln ln' (by split <;> decide))
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_boxed al lt, wordClass_small] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_nil] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_list ‹_› ‹_›] at c; omega)
  | _, _, _, _, .float al lt hd hb, h2, e => by
    cases h2 with
    | float al' lt' hd' hb' =>
      cases ptr_inj al lt al' lt' (by decide) e
      rw [some_inj hb hb']
    | tuple al' lt' ln' hd' =>
      cases ptr_inj al lt al' lt' (by decide) e
      exact absurd (some_inj hd hd') (hdr_ne (by decide) (by decide) (by decide) ln' (by decide))
    | bignum al' lt' _ ln' hd' =>
      cases ptr_inj al lt al' lt' (by decide) e
      exact absurd (some_inj hd hd')
        (hdr_ne (by decide) (by split <;> decide) (by decide) ln' (by split <;> decide))
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_boxed al lt, wordClass_small] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_nil] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_list ‹_› ‹_›] at c; omega)
  | _, _, _, _, @RefinesVal.bignum _ p n ls al lt nf ln hd rl lv, h2, e => by
    cases h2 with
    | @bignum p' n' ls' al' lt' nf' ln' hd' rl' lv' =>
      cases ptr_inj al lt al' lt' (by decide) e
      have hh := makeHeader_injective (by split <;> decide) (by split <;> decide) ln ln'
        (some_inj hd hd')
      have ll := RefinesLimbs.functional rl rl' hh.2
      subst ll
      have sign : (n < 0) = (n' < 0) := by
        by_cases a : n < 0 <;> by_cases b : n' < 0 <;> simp [a, b, hdrBignumNeg, hdrBignumPos] at hh ⊢
      have abs : n.natAbs = n'.natAbs := lv.symm.trans lv'
      congr 1
      by_cases a : n < 0
      · have b : n' < 0 := sign ▸ a
        omega
      · have b : ¬ n' < 0 := sign ▸ a
        omega
    | tuple al' lt' ln' hd' =>
      cases ptr_inj al lt al' lt' (by decide) e
      exact absurd (some_inj hd hd')
        (hdr_ne (by split <;> decide) (by decide) ln ln' (by split <;> decide))
    | float al' lt' hd' =>
      cases ptr_inj al lt al' lt' (by decide) e
      exact absurd (some_inj hd hd')
        (hdr_ne (by split <;> decide) (by decide) ln (by decide) (by split <;> decide))
    | small hn' =>
      have c := congrArg wordClass e
      rw [wordClass_boxed al lt, wordClass_small] at c; omega
    | _ =>
      have c := congrArg wordClass e
      first
      | (rw [wordClass_boxed al lt, wordClass_atom ‹_›] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_nil] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_pid ‹_›] at c; omega)
      | (rw [wordClass_boxed al lt, wordClass_list ‹_› ‹_›] at c; omega)

/-- Elements read from the same address with the same count are the same. -/
theorem RefinesElems.functional {mem : Mem} :
    ∀ {a : Nat} {es es' : List Val}, RefinesElems mem a es → RefinesElems mem a es' →
      es.length = es'.length → es = es'
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .nil, .cons .., h => by simp at h
  | _, _, _, .cons .., .nil, h => by simp at h
  | _, _, _, .cons hw re rs, .cons hw' re' rs', h => by
    rw [RefinesVal.functional re re' (some_inj hw hw'),
      RefinesElems.functional rs rs' (by simpa using h)]

/-- Limbs read from the same address with the same count are the same. -/
theorem RefinesLimbs.functional {mem : Mem} :
    ∀ {a : Nat} {ls ls' : List UInt64}, RefinesLimbs mem a ls → RefinesLimbs mem a ls' →
      ls.length = ls'.length → ls = ls'
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .nil, .cons .., h => by simp at h
  | _, _, _, .cons .., .nil, h => by simp at h
  | _, _, _, .cons hw rs, .cons hw' rs', h => by
    rw [some_inj hw hw', RefinesLimbs.functional rs rs' (by simpa using h)]
end

/-- Boxed pointers carry primary tag 2, list pointers tag 1. -/
theorem boxed_tag (p : Nat) (hp : p % 8 = 0) (hlt : p < 2 ^ 64 - 8) :
    primaryTag (UInt64.ofNat (p + 2)) = 2 := by
  unfold primaryTag
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show p + 2 < 2 ^ 64 by omega)]
  omega

theorem list_tag (p : Nat) (hp : p % 8 = 0) (hlt : p < 2 ^ 64 - 8) :
    primaryTag (UInt64.ofNat (p + 1)) = 1 := by
  unfold primaryTag
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show p + 1 < 2 ^ 64 by omega)]
  omega

end BeamcProofs.Spec
