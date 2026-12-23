import BeamcProofs.Sim.MachToIsa.X86Isa
import BeamcProofs.Sim.MachToIsa.ByteLayout

namespace BeamcProofs.X86

open Aeneas.Std

private theorem modrm_append {rex : BitVec 4} {bytes tail rest : List (BitVec 8)}
    {reg : BitVec 4} {operand : RM} (parsed : modrm rex bytes = some (reg, operand, rest)) :
    modrm rex (bytes ++ tail) = some (reg, operand, rest ++ tail) := by
  have extend {result : BitVec 4 × RM} {left : List (BitVec 8)}
      (h : some (result.1, result.2, left) = some (reg, operand, rest)) :
      some (result.1, result.2, left ++ tail) = some (reg, operand, rest ++ tail) := by
    cases h
    rfl
  cases bytes with
  | nil => cases parsed
  | cons m bytes =>
    simp only [modrm, List.cons_append] at parsed ⊢
    by_cases regMode : m &&& 0xC0#8 = 0xC0#8
    · simp only [regMode, ite_true] at parsed ⊢
      exact extend (result := (_, _)) parsed
    by_cases ripMode : m &&& 0xC7#8 = 0x05#8
    · simp only [regMode, ripMode, ite_false, ite_true] at parsed ⊢
      rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, bytes⟩⟩⟩⟩ <;> cases parsed
      rfl
    simp only [regMode, ripMode, ite_false] at parsed ⊢
    let disp (b : BitVec 3) (idx : Option (Bool × BitVec 4)) (r : List (BitVec 8)) :=
      let reg := rex.extractLsb' 2 1 ++ m.extractLsb' 3 3
      let base := rex.extractLsb' 0 1 ++ b
      let operand (dv : BitVec 32) : RM :=
        match idx with
        | none => .mem base dv
        | some (false, i) => .memIdx base i dv
        | some (true, i) => .memIdx4 base i dv
      if m &&& 0xC0#8 = 0x40#8 then
        match r with
        | d :: rest => some (reg, operand (d.signExtend 32), rest)
        | [] => none
      else if m &&& 0xC0#8 = 0x80#8 then
        match r with
        | a :: b :: c :: d :: rest => some (reg, operand (le32val a b c d), rest)
        | _ => none
      else if b = 5#3 then none
      else some (reg, operand 0, r)
    have mode {base idx input} (h : disp base idx input = some (reg, operand, rest)) :
        disp base idx (input ++ tail) = some (reg, operand, rest ++ tail) := by
      dsimp only [disp] at h ⊢
      by_cases short : m &&& 0xC0#8 = 0x40#8
      · simp only [short, ite_true] at h ⊢
        cases input with
        | nil => cases h
        | cons d input => exact extend (result := (_, _)) h
      by_cases long : m &&& 0xC0#8 = 0x80#8
      · simp only [long, ite_true] at h ⊢
        rcases input with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, input⟩⟩⟩⟩ <;> cases h
        rfl
      by_cases special : base = 5#3
      · simp only [short, long, special, ite_false, ite_true] at h
        cases h
      · simp only [short, long, special, ite_false] at h ⊢
        exact extend (result := (_, _)) h
    by_cases sib : m &&& 0x07#8 = 0x04#8
    · simp only [sib, ite_true] at parsed ⊢
      cases bytes with
      | nil => cases parsed
      | cons index bytes =>
        simp only [List.cons_append]
        by_cases valid : (!rex.getLsbD 1) = true ∧ index &&& 0x38#8 = 0x20#8
        · simp only [valid, and_self, ite_true] at parsed ⊢
          exact mode (base := index.extractLsb' 0 3) (idx := none) (input := bytes) parsed
        · by_cases scale : index &&& 0xC0#8 = 0x00#8
          · simp only [valid, scale, ite_false, ite_true] at parsed ⊢
            exact mode (base := index.extractLsb' 0 3)
              (idx := some (false, rex.extractLsb' 1 1 ++ index.extractLsb' 3 3)) (input := bytes) parsed
          by_cases scale4 : index &&& 0xC0#8 = 0x80#8
          · simp only [valid, scale, scale4, ite_false, ite_true] at parsed ⊢
            exact mode (base := index.extractLsb' 0 3)
              (idx := some (true, rex.extractLsb' 1 1 ++ index.extractLsb' 3 3)) (input := bytes) parsed
          · simp only [valid, scale, scale4, ite_false] at parsed
            cases parsed
    · simp only [sib, ite_false] at parsed ⊢
      exact mode (base := m.extractLsb' 0 3) (idx := none) (input := bytes) parsed


/-- The tail of `decodeX86`, after it consumes prefixes and the opcode. -/
private def decodeOperands (pfx : BitVec 8) (rex : BitVec 4) (op bytes : List (BitVec 8)) : Option Inst :=
  let w := rex.getLsbD 3
  match kind w op with
  | none => none
  | some (.plain n) => if bytes.length = n then some ⟨pfx, w, op, 0, none, bytes⟩ else none
  | some (.plusR n) =>
    let last := op.getLast?.getD 0
    let op' := op.dropLast ++ [last &&& 0xF8#8]
    if bytes.length = n then
      some ⟨pfx, w, op', rex.extractLsb' 0 1 ++ last.extractLsb' 0 3, none, bytes⟩ else none
  | some (.modrm n) =>
    match modrm rex bytes with
    | none => none
    | some (reg, rm, rest) => if rest.length = n then some ⟨pfx, w, op, reg, some rm, rest⟩ else none

private theorem operands_exact {pfx rex op bytes tail a b}
    (first : decodeOperands pfx rex op bytes = some a)
    (second : decodeOperands pfx rex op (bytes ++ tail) = some b) : tail = [] := by
  have fits {xs : List (BitVec 8)} {n : Nat} {i j : Inst}
      (h₁ : (if xs.length = n then some i else none) = some a)
      (h₂ : (if (xs ++ tail).length = n then some j else none) = some b) : tail = [] := by
    have one : xs.length = n := by
      by_contra h
      simp only [h, ite_false, reduceCtorEq] at h₁
    have two : (xs ++ tail).length = n := by
      by_contra h
      simp only [h, ite_false, reduceCtorEq] at h₂
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_append] at two
    omega
  simp only [decodeOperands] at first second
  cases form : kind (rex.getLsbD 3) op with
  | none => simp only [form, reduceCtorEq] at first
  | some formValue =>
    cases formValue with
    | plain n =>
      simp only [form] at first second
      exact fits first second
    | plusR n =>
      simp only [form] at first second
      exact fits first second
    | modrm n =>
      simp only [form] at first second
      cases loaded : modrm rex bytes with
      | none => simp only [loaded, reduceCtorEq] at first
      | some value =>
        obtain ⟨reg, rm, rest⟩ := value
        rw [loaded] at first
        rw [modrm_append loaded] at second
        exact fits first second

private def decodeOpcode (pfx : BitVec 8) (rex : BitVec 4) : List (BitVec 8) → Option Inst
  | b :: c :: rest =>
    if b &&& 0xFF#8 = 0x0F#8 then decodeOperands pfx rex [b, c] rest
    else decodeOperands pfx rex [b] (c :: rest)
  | [b] => decodeOperands pfx rex [b] []
  | [] => none

private theorem opcode_exact {pfx rex bytes tail a b}
    (first : decodeOpcode pfx rex bytes = some a)
    (second : decodeOpcode pfx rex (bytes ++ tail) = some b) : tail = [] := by
  cases bytes with
  | nil => cases first
  | cons opcode bytes =>
    cases bytes with
    | nil =>
      cases tail with
      | nil => rfl
      | cons next tail =>
        have noEscape : opcode &&& 0xFF#8 ≠ 0x0F#8 := by
          intro escapes
          have opcodeEq : opcode = 0x0F#8 := by
            rwa [show (255#8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes] at escapes
          subst opcode
          change decodeOperands pfx rex [0x0F#8] [] = some a at first
          have invalid : kind (rex.getLsbD 3) [0x0F#8] = none := rfl
          simp only [decodeOperands, invalid, reduceCtorEq] at first
        simp only [List.cons_append, List.nil_append, decodeOpcode, noEscape, ite_false] at second
        exact operands_exact (bytes := []) first second
    | cons next bytes =>
      simp only [List.cons_append, decodeOpcode] at first second
      by_cases escapes : opcode &&& 0xFF#8 = 0x0F#8
      · simp only [escapes, ite_true] at first second
        exact operands_exact first second
      · simp only [escapes, ite_false] at first second
        exact operands_exact (bytes := next :: bytes) first second

private def decodeRex (pfx : BitVec 8) : List (BitVec 8) → Option Inst
  | b :: rest =>
    if b &&& 0xF0#8 = 0x40#8 then decodeOpcode pfx (b.setWidth 4) rest
    else decodeOpcode pfx 0 (b :: rest)
  | [] => none

private theorem rex_exact {pfx bytes tail a b}
    (first : decodeRex pfx bytes = some a)
    (second : decodeRex pfx (bytes ++ tail) = some b) : tail = [] := by
  cases bytes with
  | nil => cases first
  | cons byte rest =>
    simp only [List.cons_append, decodeRex] at first second
    by_cases rex : byte &&& 0xF0#8 = 0x40#8
    · simp only [rex, ite_true] at first second
      exact opcode_exact first second
    · simp only [rex, ite_false] at first second
      exact opcode_exact (bytes := byte :: rest) first second

private theorem split_decode (bytes : List (BitVec 8)) :
    decodeX86 bytes = match bytes with
      | [] => none
      | byte :: rest =>
        if byte &&& 0xFF#8 = 0x66#8 ∨ byte &&& 0xFF#8 = 0xF2#8 ∨ byte &&& 0xFF#8 = 0xF3#8
        then decodeRex byte rest else decodeRex 0 bytes := by
  have rex (pfx : BitVec 8) (bs : List (BitVec 8)) :
      (let (rex, bs) := match bs with
        | b :: r => if b &&& 0xF0#8 = 0x40#8 then (b.setWidth 4, r) else (0#4, b :: r)
        | [] => (0#4, [])
       let opc := match bs with
         | b :: c :: r => if b &&& 0xFF#8 = 0x0F#8 then some ([b, c], r) else some ([b], c :: r)
         | [b] => some ([b], [])
         | [] => none
       match opc with
       | none => none
       | some (op, rest) => decodeOperands pfx rex op rest) = decodeRex pfx bs := by
    have opcode (rex : BitVec 4) (bs : List (BitVec 8)) :
        (let opc := match bs with
          | b :: c :: r => if b &&& 0xFF#8 = 0x0F#8 then some ([b, c], r) else some ([b], c :: r)
          | [b] => some ([b], [])
          | [] => none
         match opc with
         | none => none
         | some (op, rest) => decodeOperands pfx rex op rest) = decodeOpcode pfx rex bs := by
      rcases bs with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · rfl
      · rfl
      · simp only [decodeOpcode]
        by_cases escaped : b &&& 0xFF#8 = 0x0F#8
        · simp only [escaped, ite_true]
        · simp only [escaped, ite_false]
    cases bs with
    | nil => rfl
    | cons byte rest =>
      simp only [decodeRex]
      by_cases hasRex : byte &&& 0xF0#8 = 0x40#8
      · simp only [hasRex, ite_true]
        exact opcode _ _
      · simp only [hasRex, ite_false]
        exact opcode _ _
  cases bytes with
  | nil => rfl
  | cons byte rest =>
    unfold decodeX86
    by_cases legacy : byte &&& 0xFF#8 = 0x66#8 ∨ byte &&& 0xFF#8 = 0xF2#8 ∨ byte &&& 0xFF#8 = 0xF3#8
    · simp only [legacy, ite_true]
      exact rex byte rest
    · simp only [legacy, ite_false]
      exact rex 0 (byte :: rest)

/-- At an instruction boundary, extending a successfully decoded instruction
with any extra byte cannot produce another successful whole-instruction decode. -/
theorem decodeX86_exact {bytes tail a b}
    (first : decodeX86 bytes = some a) (second : decodeX86 (bytes ++ tail) = some b) :
    tail = [] := by
  rw [split_decode] at first second
  cases bytes with
  | nil => cases first
  | cons byte rest =>
    simp only [List.cons_append] at second
    by_cases legacy : byte &&& 0xFF#8 = 0x66#8 ∨ byte &&& 0xFF#8 = 0xF2#8 ∨ byte &&& 0xFF#8 = 0xF3#8
    · simp only [legacy, ite_true] at first second
      exact rex_exact first second
    · simp only [legacy, ite_false] at first second
      exact rex_exact (bytes := byte :: rest) first second

end BeamcProofs.X86

namespace BeamcProofs.Sim

open Aeneas.Std

/-- Two successful x86 decodes from the same byte address consume exactly
the same bytes. Bytes inside immediate operands cannot start another step. -/
theorem x86_decode_boundary {code pc bytes other : _} {a b : X86.Inst}
    (atBytes : X86BytesAt code pc bytes) (decoded : X86.decodeX86 (bytes.map (·.bv)) = some a)
    (atOther : X86BytesAt code pc other) (otherDecoded : X86.decodeX86 (other.map (·.bv)) = some b) :
    bytes = other ∧ a = b := by
  obtain ⟨before, after, span, pos⟩ := atBytes
  obtain ⟨pre, post, otherSpan, otherPos⟩ := atOther
  have suffix : bytes ++ after = other ++ post := by
    have one : code.drop pc = bytes ++ after := by rw [← pos, span]; simp [List.append_assoc]
    have two : code.drop pc = other ++ post := by rw [← otherPos, otherSpan]; simp [List.append_assoc]
    exact one.symm.trans two
  have shorter {x y l r : List U8} {i j : X86.Inst}
      (whole : x ++ l = y ++ r) (size : x.length ≤ y.length)
      (dx : X86.decodeX86 (x.map (·.bv)) = some i)
      (dy : X86.decodeX86 (y.map (·.bv)) = some j) : x = y := by
    have front : x = y.take x.length := by
      have taken := congrArg (List.take x.length) whole
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
        List.take_append_of_le_length size] at taken
      exact taken
    have splitY : y = x ++ y.drop x.length := by
      exact (List.take_append_drop x.length y).symm.trans (congrArg (· ++ y.drop x.length) front.symm)
    rw [splitY, List.map_append] at dy
    have empty := X86.decodeX86_exact dx dy
    have emptySuffix := List.map_eq_nil_iff.mp empty
    simpa [emptySuffix] using splitY.symm
  have same : bytes = other := by
    by_cases size : bytes.length ≤ other.length
    · exact shorter suffix size decoded otherDecoded
    · exact (shorter suffix.symm (by omega) otherDecoded decoded).symm
  exact ⟨same, Option.some.inj (decoded.symm.trans (same ▸ otherDecoded))⟩

end BeamcProofs.Sim
