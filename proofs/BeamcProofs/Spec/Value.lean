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

/-- Local pid immediate: `(n << 4) | 0x3` (`abi::TAG_PID`). -/
def encodePid (n : Nat) : UInt64 := UInt64.ofNat (n * 16 + 0x3)

/-- `abi::make_header(subtag, arity)`. -/
def makeHeader (subtag arity : Nat) : UInt64 := UInt64.ofNat (arity * 64 + subtag)

def hdrTuple : Nat := 0x00
def hdrBignumPos : Nat := 0x08
def hdrBignumNeg : Nat := 0x0C
def hdrFun : Nat := 0x14
def hdrFloat : Nat := 0x18
def hdrHeapBin : Nat := 0x24
def hdrMap : Nat := 0x2C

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
  | pid {n : Nat} : n < 2 ^ 60 → RefinesVal mem (encodePid n) (.pid n)
  | cons {p : Nat} {hw tw : UInt64} {h t : Val} :
      p % 8 = 0 → p < 2 ^ 64 →
      mem p = some hw → mem (p + 8) = some tw →
      RefinesVal mem hw h → RefinesVal mem tw t →
      RefinesVal mem (UInt64.ofNat (p + 1)) (.cons h t)
  | tuple {p : Nat} {es : List Val} :
      p % 8 = 0 → p < 2 ^ 64 →
      mem p = some (makeHeader hdrTuple es.length) →
      RefinesElems mem (p + 8) es →
      RefinesVal mem (UInt64.ofNat (p + 2)) (.tuple es)
  | float {p : Nat} {bits : UInt64} :
      p % 8 = 0 → p < 2 ^ 64 →
      mem p = some (makeHeader hdrFloat 1) → mem (p + 8) = some bits →
      RefinesVal mem (UInt64.ofNat (p + 2)) (.floatBits bits)
  | bignum {p : Nat} {n : Int} {limbs : List UInt64} :
      p % 8 = 0 → p < 2 ^ 64 → ¬ IsFixnum n →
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

theorem encodePid_toNat (n : Nat) (h : n < 2 ^ 60) :
    (encodePid n).toNat = n * 16 + 3 := by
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

/-- Local pids are immediates with sub-tag `0x3` (`abi::TAG_PID`). -/
theorem encodePid_tags (n : Nat) (h : n < 2 ^ 60) :
    primaryTag (encodePid n) = 3 ∧ (encodePid n).toNat % 16 = 3 := by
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

theorem encodeAtom_ne_pid (a n : Nat) (ha : a < 2 ^ 32) (hn : n < 2 ^ 60) :
    encodeAtom a ≠ encodePid n := by
  intro h
  have := congrArg UInt64.toNat h
  rw [encodeAtom_toNat a ha, encodePid_toNat n hn] at this
  omega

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
