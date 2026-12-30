import BeamcProofs.Sim.FullRepr

/-!
# A heap encoder for boot arguments (C item, LV 12-14)

`ExportBoot.nonempty` promises an entry state for every call `BootArgs` covers, and the entry
state (G1) holds each argument as a `FullRepr` word. So `BootArgs` may cover only values some heap
lays out: here, the legacy terms `RefinesVal` represents (`LegacyArg`: integers, floats, atoms
below `2^32`, `[]`, local pids, cons, tuples, nested) and, at the top level, a bitstring (a heap
binary). A bitstring nested in a cons or tuple is not laid out by this encoder yet (`LegacyArg` has
no bitstring case): `FullRepr` represents it since #1583 (its `cons` / `tuple` cells hold any
representation), so the next widening is the encoder's (SCOPE `BOOT-ARGS`).

`enc v a` lays `v` out in consecutive words from the address `a` (children first, the object
last) and returns its root word; `enc_repr`: in any memory holding those words, the root
represents `v`.
-/

namespace BeamcProofs.Top.BootArgsHeap

open BeamcProofs.Spec BeamcProofs.Sim

/-! ## Words -/

theorem wordsAt_append (m : Mem) :
    ∀ (a : Nat) (xs ys : List UInt64),
      WordsAt m a (xs ++ ys) ↔ WordsAt m a xs ∧ WordsAt m (a + 8 * xs.length) ys
  | a, [], ys => by simp [WordsAt]
  | a, x :: xs, ys => by
    have ih := wordsAt_append m (a + 8) xs ys
    simp only [List.cons_append, WordsAt, List.length_cons, ih]
    rw [show a + 8 + 8 * xs.length = a + 8 * (xs.length + 1) by ring]
    tauto

/-! ## Bignum limbs -/

/-- The little-endian 64-bit limbs of `n` (none for `0`). -/
def limbsOf (n : Nat) : List UInt64 :=
  if h : n = 0 then [] else UInt64.ofNat n :: limbsOf (n / 2 ^ 64)
termination_by n
decreasing_by
  apply Nat.div_lt_self (Nat.pos_of_ne_zero h)
  norm_num

theorem limbsVal_limbsOf (n : Nat) : limbsVal (limbsOf n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold limbsOf
    split
    · next h => subst h; rfl
    · next h =>
      have lt : n / 2 ^ 64 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)
      simp only [limbsVal, ih _ lt, UInt64.toNat_ofNat']
      have := Nat.mod_add_div n (2 ^ 64)
      omega

theorem limbsOf_length_le (n : Nat) : (limbsOf n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold limbsOf
    split
    · simp
    · next h =>
      have lt : n / 2 ^ 64 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)
      simp only [List.length_cons]
      have := ih _ lt
      omega

/-! ## The legacy terms a boot argument may be -/

/-- The terms `RefinesVal` represents: integers, floats, atoms below `2^32`, `[]`, local pids
below `2^58`, cons and tuples of them. -/
inductive LegacyArg : Val → Prop
  | int (n : Int) : LegacyArg (.int n)
  | floatBits (bits : UInt64) : LegacyArg (.floatBits bits)
  | atom {id : Nat} : id < 2 ^ 32 → LegacyArg (.atom id)
  | nil : LegacyArg .nil
  | pid {n : Nat} : n < 2 ^ 58 → LegacyArg (.pid n)
  | cons {h t : Val} : LegacyArg h → LegacyArg t → LegacyArg (.cons h t)
  | tuple {es : List Val} : (∀ e ∈ es, LegacyArg e) → LegacyArg (.tuple es)

/-- The bignum header subtag of `n`. -/
def bigTag (n : Int) : Nat := if n < 0 then hdrBignumNeg else hdrBignumPos

open Classical in
mutual
/-- The heap words `enc` uses for `v`. -/
noncomputable def words : Val → Nat
  | .int n => if IsFixnum n then 0 else 1 + (limbsOf n.natAbs).length
  | .floatBits _ => 2
  | .cons h t => words h + words t + 2
  | .tuple es => wordsList es + 1 + es.length
  | .atom _ => 0
  | .nil => 0
  | .pid _ => 0
  | .binary _ => 0
  | .map _ => 0
  | .fn _ _ => 0

noncomputable def wordsList : List Val → Nat
  | [] => 0
  | e :: es => words e + wordsList es
end

open Classical in
mutual
/-- Lay `v` out from address `a`: its root word and the words from `a` on. -/
noncomputable def enc : Val → Nat → UInt64 × List UInt64
  | .int n, a =>
    if IsFixnum n then (encodeSmall n, [])
    else (UInt64.ofNat (a + 2),
      makeHeader (bigTag n) (limbsOf n.natAbs).length :: limbsOf n.natAbs)
  | .floatBits bits, a => (UInt64.ofNat (a + 2), [makeHeader hdrFloat 1, bits])
  | .atom id, _ => (encodeAtom id, [])
  | .nil, _ => (termNil, [])
  | .pid n, _ => (encodePid n, [])
  | .cons h t, a =>
    let eh := enc h a
    let et := enc t (a + 8 * eh.2.length)
    let p := a + 8 * (eh.2.length + et.2.length)
    (UInt64.ofNat (p + 1), eh.2 ++ et.2 ++ [eh.1, et.1])
  | .tuple es, a =>
    let ee := encList es a
    let p := a + 8 * ee.2.length
    (UInt64.ofNat (p + 2), ee.2 ++ makeHeader hdrTuple es.length :: ee.1)
  | .binary _, _ => (0, [])
  | .map _, _ => (0, [])
  | .fn _ _, _ => (0, [])

/-- Lay `es` out one after another from `a`: their root words and the words used. -/
noncomputable def encList : List Val → Nat → List UInt64 × List UInt64
  | [], _ => ([], [])
  | e :: es, a =>
    let ee := enc e a
    let rest := encList es (a + 8 * ee.2.length)
    (ee.1 :: rest.1, ee.2 ++ rest.2)
end

theorem encList_roots : ∀ (es : List Val) (a : Nat), (encList es a).1.length = es.length
  | [], _ => by simp [encList]
  | e :: es, a => by simp only [encList, List.length_cons, encList_roots es]

mutual
theorem enc_length : ∀ (v : Val) (a : Nat), (enc v a).2.length = words v
  | .int n, a => by unfold enc words; split <;> simp [Nat.add_comm]
  | .floatBits _, a => by simp [enc, words]
  | .atom _, _ => by simp [enc, words]
  | .nil, _ => by simp [enc, words]
  | .pid _, _ => by simp [enc, words]
  | .cons h t, a => by
    simp only [enc, words, List.length_append, List.length_cons, List.length_nil,
      enc_length h, enc_length t]
    all_goals omega
  | .tuple es, a => by
    simp only [enc, words, List.length_append, List.length_cons, encList_length es a,
      encList_roots es a]
    omega
  | .binary _, _ => by simp [enc, words]
  | .map _, _ => by simp [enc, words]
  | .fn _ _, _ => by simp [enc, words]

theorem encList_length : ∀ (es : List Val) (a : Nat), (encList es a).2.length = wordsList es
  | [], _ => by simp [encList, wordsList]
  | e :: es, a => by
    simp only [encList, wordsList, List.length_append, enc_length e, encList_length es]
end

/-! ## The encoding represents the value -/

theorem wordsList_le_of_mem {e : Val} {es : List Val} (m : e ∈ es) : words e ≤ wordsList es := by
  induction es with
  | nil => cases m
  | cons x xs ih =>
    simp only [wordsList]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih m; omega

/-- **The root of `enc v a` represents `v`** in every memory holding its words. -/
theorem enc_repr (mem : Mem) {v : Val} (hv : LegacyArg v) :
    ∀ a, a % 8 = 0 → a + 8 * words v ≤ 2 ^ 64 → words v < 2 ^ 57 → WordsAt mem a (enc v a).2 →
      RefinesVal mem (enc v a).1 v := by
  induction hv with
  | int n =>
    intro a al fit small ws
    by_cases fx : IsFixnum n
    · rw [enc, if_pos fx]; exact .small fx
    · rw [enc, if_neg fx] at ws ⊢
      rw [words, if_neg fx] at fit small
      obtain ⟨hd, ls⟩ := ws
      refine .bignum al (by omega) fx (by omega) ?_ ?_ (limbsVal_limbsOf _)
      · unfold bigTag at hd; exact hd
      · clear hd fit small
        generalize a + 8 = b at ls ⊢
        generalize limbsOf n.natAbs = L at ls ⊢
        induction L generalizing b with
        | nil => exact .nil
        | cons w ws ih => exact .cons ls.1 (ih _ ls.2)
  | floatBits bits =>
    intro a al fit small ws
    rw [enc] at ws ⊢
    rw [words] at fit
    exact .float al (by omega) ws.1 ws.2.1
  | atom h => intro _ _ _ _ _; rw [enc]; exact .atom h
  | nil => intro _ _ _ _ _; rw [enc]; exact .nil
  | pid h => intro _ _ _ _ _; rw [enc]; exact .pid h
  | @cons h t _ _ ih_h ih_t =>
    intro a al fit small ws
    have lh := enc_length h a
    have lt := enc_length t (a + 8 * (enc h a).2.length)
    rw [enc] at ws ⊢
    dsimp only at ws ⊢
    rw [wordsAt_append, wordsAt_append] at ws
    obtain ⟨⟨wh, wt⟩, node⟩ := ws
    simp only [List.length_append, WordsAt] at node
    rw [words] at fit small
    exact .cons (by omega) (by omega) node.1 node.2.1 (ih_h a al (by omega) (by omega) wh)
      (ih_t _ (by omega) (by omega) (by omega) wt)
  | @tuple es _ ih =>
    intro a al fit small ws
    have ll := encList_length es a
    rw [enc] at ws ⊢
    dsimp only at ws ⊢
    rw [wordsAt_append] at ws
    obtain ⟨wl, hd, roots⟩ := ws
    rw [words] at fit small
    simp only [ll] at hd roots ⊢
    refine .tuple (by omega) (by omega) (by omega) hd ?_
    have key : ∀ (es' : List Val) (b c : Nat), (∀ e ∈ es', ∀ a, a % 8 = 0 →
          a + 8 * words e ≤ 2 ^ 64 → words e < 2 ^ 57 → WordsAt mem a (enc e a).2 →
          RefinesVal mem (enc e a).1 e) →
        b % 8 = 0 → b + 8 * wordsList es' ≤ 2 ^ 64 → wordsList es' < 2 ^ 57 →
        WordsAt mem b (encList es' b).2 → WordsAt mem c (encList es' b).1 →
        RefinesElems mem c es' := by
      intro es'
      induction es' with
      | nil => intros; exact .nil
      | cons e es'' ih' =>
        intro b c all bl bfit bsmall wsb wsc
        have le := enc_length e b
        rw [encList] at wsb wsc
        dsimp only at wsb wsc
        rw [wordsAt_append] at wsb
        rw [wordsList] at bfit bsmall
        rw [le] at wsb wsc
        exact .cons wsc.1 (all e (List.mem_cons_self ..) b bl (by omega) (by omega) wsb.1)
          (ih' (b + 8 * words e) (c + 8) (fun x m => all x (List.mem_cons_of_mem _ m))
            (by omega) (by omega) (by omega) wsb.2 wsc.2)
    exact key es a _ ih al (by omega) (by omega) wl roots

/-! ## A top-level bitstring: a heap binary -/

/-- The byte whose bits, most significant first, are the first eight of `c` (missing ones `0`). -/
def byteOf (c : List Bool) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc i => acc * 2 + if c.getD i false then 1 else 0) 0)

theorem byteOf_bits (c : List Bool) :
    ((List.range 8).map fun i => (byteOf c).toNat.testBit (7 - i)) =
      (List.range 8).map fun i => c.getD i false := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      ((List.range 8).map fun i => (UInt8.ofNat ((List.range 8).foldl (fun acc i =>
        acc * 2 + if [b0, b1, b2, b3, b4, b5, b6, b7].getD i false then 1 else 0) 0)).toNat.testBit
          (7 - i)) = [b0, b1, b2, b3, b4, b5, b6, b7] := by decide
  have e : (List.range 8).map (fun i => c.getD i false) =
      [c.getD 0 false, c.getD 1 false, c.getD 2 false, c.getD 3 false, c.getD 4 false,
        c.getD 5 false, c.getD 6 false, c.getD 7 false] := by simp [List.range, List.range.loop]
  have f : byteOf c = UInt8.ofNat ((List.range 8).foldl (fun acc i => acc * 2 +
      if [c.getD 0 false, c.getD 1 false, c.getD 2 false, c.getD 3 false, c.getD 4 false,
        c.getD 5 false, c.getD 6 false, c.getD 7 false].getD i false then 1 else 0) 0) := by
    simp [byteOf, List.range, List.range.loop]
  rw [e, f, key]

/-- Pack bits into bytes, eight at a time, the last byte padded with `0` bits. -/
def packBytes (bs : List Bool) : List UInt8 :=
  if h : bs = [] then [] else byteOf (bs.take 8) :: packBytes (bs.drop 8)
termination_by bs.length
decreasing_by
  simp only [List.length_drop]
  have : bs.length ≠ 0 := by simpa using h
  omega

theorem packBytes_length (bs : List Bool) : (packBytes bs).length = (bs.length + 7) / 8 := by
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | _ n ih =>
    unfold packBytes
    split
    · next e => subst e; simp at h ⊢; omega
    · next e =>
      have : bs.length ≠ 0 := by simpa using e
      simp only [List.length_cons]
      rw [ih (bs.drop 8).length (by simp; omega) _ rfl]
      simp only [List.length_drop]
      omega

theorem ofBytes_cons (b : UInt8) (rest : List UInt8) :
    (BitSlice.ofBytes (b :: rest)).bits =
      ((List.range 8).map fun i => b.toNat.testBit (7 - i)) ++ (BitSlice.ofBytes rest).bits := by
  simp [BitSlice.ofBytes]

theorem ofBytes_length (bytes : List UInt8) : (BitSlice.ofBytes bytes).bits.length = 8 * bytes.length := by
  induction bytes with
  | nil => simp [BitSlice.ofBytes]
  | cons b rest ih => rw [ofBytes_cons]; simp [ih]; omega

theorem getD_map_range (c : List Bool) :
    ((List.range 8).map fun i => c.getD i false).take c.length = c.take 8 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp at h1 h2
    rw [List.getD_eq_getElem _ _ (by omega)]

/-- **The bits of the packed bytes start with `bs`.** -/
theorem take_len_add_append {α : Type} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂).take (l₁.length + i) = l₁ ++ l₂.take i := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, show xs.length + 1 + i = (xs.length + i) + 1 by omega, List.cons_append,
      List.take_succ_cons, ih, List.cons_append]

theorem packBytes_bits (bs : List Bool) :
    (BitSlice.ofBytes (packBytes bs)).bits.take bs.length = bs := by
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | _ n ih =>
    unfold packBytes
    split
    · next e => subst e; simp [BitSlice.ofBytes]
    · next e =>
      rw [ofBytes_cons, byteOf_bits, ← h]
      by_cases short : bs.length ≤ 8
      · have e8 : bs.take 8 = bs := List.take_of_length_le short
        rw [e8, List.take_append_of_le_length (by simp; omega)]
        have := getD_map_range bs
        rwa [e8] at this
      · have h8 : (bs.take 8).length = 8 := by simp; omega
        have ehead : ((List.range 8).map fun i => (bs.take 8).getD i false) = bs.take 8 := by
          have := getD_map_range (bs.take 8)
          rw [h8, List.take_of_length_le (by simp), List.take_take, Nat.min_self] at this
          exact this
        rw [ehead]
        have hl : bs.length = (bs.take 8).length + (bs.drop 8).length := by simp; omega
        rw [hl, take_len_add_append, ih (bs.drop 8).length (by simp; omega) _ rfl,
          List.take_append_drop]

/-- The little-endian word of the first eight bytes of `c` (missing ones `0`). -/
def wordOf (c : List UInt8) : UInt64 :=
  UInt64.ofNat ((c.getD 0 0).toNat + 2 ^ 8 * (c.getD 1 0).toNat + 2 ^ 16 * (c.getD 2 0).toNat +
    2 ^ 24 * (c.getD 3 0).toNat + 2 ^ 32 * (c.getD 4 0).toNat + 2 ^ 40 * (c.getD 5 0).toNat +
    2 ^ 48 * (c.getD 6 0).toNat + 2 ^ 56 * (c.getD 7 0).toNat)

theorem wordBytes_wordOf (c : List UInt8) :
    wordBytes (wordOf c) = (List.range 8).map fun i => c.getD i 0 := by
  have b : ∀ i, (c.getD i 0).toNat < 256 := fun i => (c.getD i 0).toNat_lt
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  simp only [wordBytes, wordOf, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', UInt64.toNat_ofNat']
    omega

/-- Pack bytes into little-endian words, the last word padded with `0` bytes. -/
def packWords (bytes : List UInt8) : List UInt64 :=
  if h : bytes = [] then [] else wordOf (bytes.take 8) :: packWords (bytes.drop 8)
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  have : bytes.length ≠ 0 := by simpa using h
  omega

theorem packWords_length (bytes : List UInt8) :
    (packWords bytes).length = (bytes.length + 7) / 8 := by
  induction h : bytes.length using Nat.strong_induction_on generalizing bytes with
  | _ n ih =>
    unfold packWords
    split
    · next e => subst e; simp at h ⊢; omega
    · next e =>
      have : bytes.length ≠ 0 := by simpa using e
      simp only [List.length_cons]
      rw [ih (bytes.drop 8).length (by simp; omega) _ rfl]
      simp only [List.length_drop]
      omega

/-- The bytes of the packed words start with `bytes`. -/
theorem packWords_bytes (bytes : List UInt8) :
    ∃ pad, wordsBytes (packWords bytes) = bytes ++ pad := by
  induction h : bytes.length using Nat.strong_induction_on generalizing bytes with
  | _ n ih =>
    unfold packWords
    split
    · next e => subst e; exact ⟨[], by simp [wordsBytes]⟩
    · next e =>
      have ne : bytes.length ≠ 0 := by simpa using e
      obtain ⟨pad, hp⟩ := ih (bytes.drop 8).length (by simp; omega) _ rfl
      have head : wordBytes (wordOf (bytes.take 8)) = bytes.take 8 ++
          List.replicate (8 - (bytes.take 8).length) 0 := by
        rw [wordBytes_wordOf]
        apply List.ext_getElem
        · simp; try omega
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          by_cases hi : i < (bytes.take 8).length
          · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
          · rw [List.getElem_append_right (by omega), List.getElem_replicate,
              List.getD_eq_default _ _ (by omega)]
      by_cases short : bytes.length ≤ 8
      · have dn : bytes.drop 8 = [] := List.drop_eq_nil_of_le short
        refine ⟨List.replicate (8 - (bytes.take 8).length) 0 ++ wordsBytes (packWords []), ?_⟩
        rw [dn] at hp ⊢
        simp only [wordsBytes, List.flatMap_cons] at hp ⊢
        rw [head, List.take_of_length_le short, List.append_assoc]
      · refine ⟨pad, ?_⟩
        simp only [wordsBytes, List.flatMap_cons] at hp ⊢
        rw [head, hp, show 8 - (bytes.take 8).length = 0 by simp; omega, List.replicate_zero,
          List.append_nil, ← List.append_assoc, List.take_append_drop]

/-- **A bitstring as a heap binary**: the data words `binWords s` hold `s` in their first
`s.bits.length` bits. -/
def binWords (s : BitSlice) : List UInt64 := packWords (packBytes s.bits)

theorem binWords_length (s : BitSlice) : (binWords s).length = (s.bits.length + 63) / 64 := by
  rw [binWords, packWords_length, packBytes_length]; omega

theorem binWords_bits (s : BitSlice) :
    (⟨(BitSlice.ofBytes (wordsBytes (binWords s))).bits.take s.bits.length⟩ : BitSlice) = s := by
  obtain ⟨pad, hp⟩ := packWords_bytes (packBytes s.bits)
  rw [binWords, hp]
  have app : (BitSlice.ofBytes (packBytes s.bits ++ pad)).bits =
      (BitSlice.ofBytes (packBytes s.bits)).bits ++ (BitSlice.ofBytes pad).bits := by
    simp [BitSlice.ofBytes]
  have len : s.bits.length ≤ (BitSlice.ofBytes (packBytes s.bits)).bits.length := by
    rw [ofBytes_length, packBytes_length]; omega
  rw [app, List.take_append_of_le_length len, packBytes_bits]

/-! ## Boot arguments -/

/-- **A boot argument the encoder lays out, and the heap words it takes**: a legacy term
(`LegacyArg`) or, at the top level, a bitstring (a heap binary: header, bit size, data words). -/
inductive ArgFits : FullVal → Nat → Prop
  | legacy {old : Val} : LegacyArg old → ArgFits (FullVal.ofVal old) (words old)
  | bitstring (s : BitSlice) : ArgFits (.bitstring s) (2 + (s.bits.length + 63) / 64)

/-- How one argument is laid out. -/
inductive ArgSpec
  | legacy (v : Val)
  | bin (s : BitSlice)

/-- The value an `ArgSpec` lays out. -/
inductive ArgSpec.Lays : ArgSpec → FullVal → Prop
  | legacy {v : Val} : LegacyArg v → ArgSpec.Lays (.legacy v) (FullVal.ofVal v)
  | bin (s : BitSlice) : ArgSpec.Lays (.bin s) (.bitstring s)

noncomputable def ArgSpec.enc : ArgSpec → Nat → UInt64 × List UInt64
  | .legacy v, a => BootArgsHeap.enc v a
  | .bin s, a => (UInt64.ofNat (a + 2),
      makeHeader hdrHeapBin ((binWords s).length + 1) :: UInt64.ofNat s.bits.length :: binWords s)

noncomputable def ArgSpec.size : ArgSpec → Nat
  | .legacy v => words v
  | .bin s => 2 + (s.bits.length + 63) / 64

theorem ArgSpec.enc_length (sp : ArgSpec) (a : Nat) : (sp.enc a).2.length = sp.size := by
  cases sp with
  | legacy v => exact BootArgsHeap.enc_length v a
  | bin s => simp [ArgSpec.enc, ArgSpec.size, binWords_length]; omega

theorem specs_of_fits : ∀ {args : List FullVal} {sizes : List Nat}, List.Forall₂ ArgFits args sizes →
    ∃ specs : List ArgSpec, List.Forall₂ ArgSpec.Lays specs args ∧ specs.map ArgSpec.size = sizes
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons f rest => by
    obtain ⟨specs, lays, sz⟩ := specs_of_fits rest
    cases f with
    | legacy h => exact ⟨.legacy _ :: specs, .cons (.legacy h) lays, by simp [sz, ArgSpec.size]⟩
    | bitstring s => exact ⟨.bin s :: specs, .cons (.bin s) lays, by simp [sz, ArgSpec.size]⟩

/-- Lay the arguments out one after another from `a`: their root words and all the words. -/
noncomputable def encArgs : List ArgSpec → Nat → List UInt64 × List UInt64
  | [], _ => ([], [])
  | sp :: rest, a =>
    let e := sp.enc a
    let r := encArgs rest (a + 8 * e.2.length)
    (e.1 :: r.1, e.2 ++ r.2)

theorem encArgs_length : ∀ (specs : List ArgSpec) (a : Nat),
    (encArgs specs a).2.length = (specs.map ArgSpec.size).sum ∧
      (encArgs specs a).1.length = specs.length
  | [], _ => by simp [encArgs]
  | sp :: rest, a => by
    have := encArgs_length rest (a + 8 * (sp.enc a).2.length)
    simp only [encArgs, List.length_append, List.length_cons, List.map_cons, List.sum_cons,
      ArgSpec.enc_length sp a] at this ⊢
    omega

/-- One argument's root represents it. -/
theorem ArgSpec.repr (hv : HeapView) {sp : ArgSpec} {v : FullVal} (lays : sp.Lays v) (a : Nat)
    (al : a % 8 = 0) (fit : a + 8 * sp.size ≤ 2 ^ 64) (small : sp.size < 2 ^ 57)
    (ws : WordsAt hv.stable a (sp.enc a).2) :
    FullRepr hv (BitVec.ofNat 64 (sp.enc a).1.toNat) v := by
  cases lays with
  | legacy h =>
    rename_i old
    refine .of_legacy ⟨old, ?_, rfl⟩
    have e : wordU (BitVec.ofNat 64 (BootArgsHeap.enc old a).1.toNat) = (BootArgsHeap.enc old a).1 := by
      simp [wordU]
    rw [ArgSpec.enc, e]
    exact enc_repr hv.stable h a al fit small ws
  | bin s =>
    simp only [ArgSpec.enc, ArgSpec.size] at ws fit small ⊢
    obtain ⟨hd, hb, hw⟩ := ws
    have e : (UInt64.ofNat (a + 2)).toNat = a + 2 := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    have br := BinRoot.heap (h := hv) (p := a) (ws := binWords s) (bits := s.bits.length)
      (by rw [binWords_length]; omega) (by rw [binWords_length]; omega) hd hb hw
    rw [binWords_bits] at br
    exact .binary al (by omega) br

/-- **The roots of `encArgs specs a` represent the arguments**, in every view whose stable words
hold the encoding. -/
theorem encArgs_repr (hv : HeapView) :
    ∀ {specs : List ArgSpec} {args : List FullVal}, List.Forall₂ ArgSpec.Lays specs args →
      ∀ a, a % 8 = 0 → a + 8 * (specs.map ArgSpec.size).sum ≤ 2 ^ 64 →
        (specs.map ArgSpec.size).sum < 2 ^ 57 →
        WordsAt hv.stable a (encArgs specs a).2 →
        List.Forall₂ (fun r v => FullRepr hv (BitVec.ofNat 64 r.toNat) v) (encArgs specs a).1 args
  | [], [], .nil, _, _, _, _, _ => by simp [encArgs]
  | sp :: rest, _ :: _, .cons lays more, a, al, fit, small, ws => by
    simp only [encArgs] at ws ⊢
    rw [wordsAt_append] at ws
    simp only [List.map_cons, List.sum_cons] at fit small
    refine .cons (ArgSpec.repr hv lays a al (by omega) (by omega) ws.1) ?_
    rw [ArgSpec.enc_length] at ws ⊢
    exact encArgs_repr hv more _ (by omega) (by omega) (by omega) ws.2

end BeamcProofs.Top.BootArgsHeap
