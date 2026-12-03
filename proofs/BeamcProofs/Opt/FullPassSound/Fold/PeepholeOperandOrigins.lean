import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOperand
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOriginTable

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- A synthesized operand constant copies an existing boxed literal. -/
def LiteralOrigins (origins : alloc.vec.Vec opt.fold.Origin)
    (constants : List (ssa.ValId × I64)) : Prop :=
  ∀ item ∈ constants, ∃ id, opt.fold.origin origins.deref id = ok (.SmallTerm item.2)

/-- A raw arithmetic operand is read from a recorded box or loaded from one
of the integer constants emitted before the arithmetic. -/
inductive PeepholeOperandOrigin (origins : alloc.vec.Vec opt.fold.Origin)
    (src raw : ssa.ValId) (constants : List (ssa.ValId × I64)) : Prop where
  | boxed : opt.fold.origin origins.deref src = ok (.Boxed raw) →
      PeepholeOperandOrigin origins src raw constants
  | literal {number : I64} : opt.fold.origin origins.deref src = ok (.SmallTerm number) →
      (raw, number) ∈ constants → PeepholeOperandOrigin origins src raw constants

theorem PeepholeOperandOrigin.extend {origins : alloc.vec.Vec opt.fold.Origin}
    {src raw : ssa.ValId} {constants extended : List (ssa.ValId × I64)}
    (operand : PeepholeOperandOrigin origins src raw constants)
    (included : ∀ item ∈ constants, item ∈ extended) :
    PeepholeOperandOrigin origins src raw extended := by
  cases operand with
  | boxed read => exact .boxed read
  | literal read loaded => exact .literal read (included _ loaded)

theorem PeepholeIntegerOperand.origin_before {f updated : ssa.SsaFunction}
    {facts learned : opt.facts.Facts} {fi : Usize}
    {origins recorded : alloc.vec.Vec opt.fold.Origin} {out emitted : alloc.vec.Vec ssa.SsaInstr}
    {src raw used : ssa.ValId} {entry : opt.fold.Origin}
    (conversion : PeepholeIntegerOperand f facts fi origins out src (some raw)
      updated learned recorded emitted)
    (read : opt.fold.origin recorded.deref used = ok entry)
    (known : entry ≠ .Unknown) :
    opt.fold.origin origins.deref used = ok entry := by
  cases conversion with
  | boxed => exact read
  | constant _ _ _ set =>
    have stored := peephole_origin_lookup read
    rw [BeamcProofs.Ssa.deref_val] at stored
    rw [peephole_origin_set set] at stored
    split at stored
    · exact (known stored).elim
    · rw [stored]
      simpa only [BeamcProofs.Ssa.deref_val] using peephole_origin_value origins.deref used

theorem PeepholeIntegerOperand.emitted_origin {f updated : ssa.SsaFunction}
    {facts learned : opt.facts.Facts} {fi : Usize}
    {origins recorded : alloc.vec.Vec opt.fold.Origin} {out emitted : alloc.vec.Vec ssa.SsaInstr}
    {src raw : ssa.ValId}
    (conversion : PeepholeIntegerOperand f facts fi origins out src (some raw)
      updated learned recorded emitted)
    (fits : f.val_types.val.length < 2 ^ 32) :
    ∃ constants : List (ssa.ValId × I64),
      constants.length ≤ 1 ∧ (constants.map Prod.fst).Nodup ∧
      (∀ item ∈ constants, f.val_types.val.length ≤ item.1.val ∧
        updated.val_types.val[item.1.val]? = some .I64) ∧
      emitted.val = out.val ++ constants.map (fun (dst, value) => ssa.SsaInstr.ConstSmall dst value) ∧
      PeepholeOperandOrigin origins src raw constants ∧ LiteralOrigins origins constants := by
  cases conversion with
  | boxed read => exact ⟨[], by simp, List.nodup_nil, by simp, by simp, .boxed read, by simp [LiteralOrigins]⟩
  | constant read allocated written _ =>
    refine ⟨[(_, _)], Nat.le_refl _, List.nodup_singleton _, ?_, written,
      .literal read List.mem_cons_self, ?_⟩
    · intro item member
      obtain ⟨atSlot, appended, _, _⟩ := new_value_shape allocated
      rw [List.mem_singleton.mp member, atSlot, appended]
      have index := InterfProofs.cast_u32 f.val_types.len (by
        change f.val_types.val.length ≤ U32.max
        scalar_tac)
      change f.val_types.val.length ≤ (UScalar.cast .U32 f.val_types.len).val ∧
        (f.val_types.val ++ [.I64])[(UScalar.cast .U32 f.val_types.len).val]? = some .I64
      rw [index]
      refine ⟨Nat.le_refl _, ?_⟩
      change (f.val_types.val ++ [.I64])[f.val_types.val.length]? = some .I64
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · intro item member
      rw [List.mem_singleton.mp member]
      exact ⟨src, read⟩

theorem PeepholeOperandOrigin.before_conversion {f updated : ssa.SsaFunction}
    {facts learned : opt.facts.Facts} {fi : Usize}
    {origins recorded : alloc.vec.Vec opt.fold.Origin} {out emitted : alloc.vec.Vec ssa.SsaInstr}
    {firstSrc firstRaw src raw : ssa.ValId} {constants : List (ssa.ValId × I64)}
    (operand : PeepholeOperandOrigin recorded src raw constants)
    (conversion : PeepholeIntegerOperand f facts fi origins out firstSrc (some firstRaw)
      updated learned recorded emitted) :
    PeepholeOperandOrigin origins src raw constants := by
  cases operand with
  | boxed read => exact .boxed (conversion.origin_before read (by intro eq; cases eq))
  | literal read loaded => exact .literal (conversion.origin_before read (by intro eq; cases eq)) loaded

/-- Both successful conversions use origins present before either begins.
Their emitted constant destinations occupy disjoint allocation ranges. -/
theorem peephole_operand_prefix_origins {f middle updated : ssa.SsaFunction}
    {facts intermediate learned : opt.facts.Facts} {fi : Usize}
    {origins firstOrigins finalOrigins : alloc.vec.Vec opt.fold.Origin}
    {before firstCode after : alloc.vec.Vec ssa.SsaInstr}
    {lhs rhs rawLeft rawRight : ssa.ValId}
    (left : PeepholeIntegerOperand f facts fi origins before lhs (some rawLeft)
      middle intermediate firstOrigins firstCode)
    (right : PeepholeIntegerOperand middle intermediate fi firstOrigins firstCode rhs (some rawRight)
      updated learned finalOrigins after)
    (fits : middle.val_types.val.length < 2 ^ 32) (grows : f.val_types.val.length ≤ middle.val_types.val.length)
    (addedTypes : middle.val_types.val <+: updated.val_types.val) :
    ∃ constants : List (ssa.ValId × I64),
      constants.length ≤ 2 ∧ (constants.map Prod.fst).Nodup ∧
      (∀ item ∈ constants, f.val_types.val.length ≤ item.1.val ∧
        updated.val_types.val[item.1.val]? = some .I64) ∧
      after.val = before.val ++ constants.map (fun (dst, value) => ssa.SsaInstr.ConstSmall dst value) ∧
      PeepholeOperandOrigin origins lhs rawLeft constants ∧
      PeepholeOperandOrigin origins rhs rawRight constants ∧ LiteralOrigins origins constants := by
  obtain ⟨first, firstLength, firstDistinct, firstRange, firstOutput, leftOrigin, firstLiterals⟩ :=
    left.emitted_origin (grows.trans_lt fits)
  obtain ⟨second, secondLength, secondDistinct, secondRange, secondOutput, rightOrigin, secondLiterals⟩ :=
    right.emitted_origin fits
  have separated : ((first ++ second).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨firstDistinct, secondDistinct, ?_⟩
    intro a aIn b bIn same
    obtain ⟨firstItem, firstMem, sameA⟩ := List.mem_map.mp aIn
    obtain ⟨secondItem, secondMem, sameB⟩ := List.mem_map.mp bIn
    have firstUpper := (List.getElem?_eq_some_iff.mp (firstRange firstItem firstMem).2).1
    have secondLower := (secondRange secondItem secondMem).1
    have valueEq := congrArg UScalar.val (sameA.trans (same.trans sameB.symm))
    omega
  refine ⟨first ++ second, by simp only [List.length_append]; omega, separated, ?_, ?_, ?_, ?_, ?_⟩
  · intro item present
    rcases List.mem_append.mp present with firstItem | secondItem
    · obtain ⟨low, typed⟩ := firstRange item firstItem
      have inside := (List.getElem?_eq_some_iff.mp typed).1
      have later := List.prefix_iff_getElem?.mp addedTypes _ inside
      rw [List.getElem?_eq_getElem inside] at typed
      exact ⟨low, later.trans typed⟩
    · obtain ⟨low, typed⟩ := secondRange item secondItem
      exact ⟨grows.trans low, typed⟩
  · rw [secondOutput, firstOutput, List.map_append, List.append_assoc]
  · exact leftOrigin.extend fun _ => List.mem_append_left second
  · exact (rightOrigin.before_conversion left).extend fun _ => List.mem_append_right first
  · intro item member
    rcases List.mem_append.mp member with earlier | later
    · exact firstLiterals item earlier
    · obtain ⟨id, read⟩ := secondLiterals item later
      exact ⟨id, left.origin_before read (by intro invalid; cases invalid)⟩

end BeamcProofs.Opt.FullPassSound.Fold
