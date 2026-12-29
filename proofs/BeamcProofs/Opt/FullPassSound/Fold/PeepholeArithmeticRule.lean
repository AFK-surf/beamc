import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmetic
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFactsAtCursor
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOperandOrigins
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScan
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeChunkSites
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec (I64Op)
open Gvn (production_operand_replacement replacementId)

/-- When the actual production range and operand conversions succeed, the
emitted suffix in the real Peephole body is the raw operation and its box.
The preceding conversions account for any inserted operand constants. -/
theorem peephole_arithmetic_emission {op : I64Op} {f middle converted updated : ssa.SsaFunction}
    {facts middleFacts convertedFacts updatedFacts : opt.facts.Facts} {fi : Usize}
    {initial final : opt.fold.PeepholeState} {lits : Slice ssa.LitNode}
    {dst lhs rhs left right x y : ssa.ValId} {a b c d low high : I64}
    {firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin}
    {out firstCode secondCode result : alloc.vec.Vec ssa.SsaInstr}
    (remapped : opt.ir.instr_subst_uses (arithmeticInstruction op dst lhs rhs) initial.subst.deref =
      ok (arithmeticInstruction op dst left right))
    (typed : opt.fold.ty f dst = ok .Term)
    (leftFact : opt.facts.Facts.val facts fi left = ok (.SmallInt a b))
    (rightFact : opt.facts.Facts.val facts fi right = ok (.SmallInt c d))
    (interval : opt.facts.arith_interval (i64ArithmeticCode op) (a, b) (c, d) = ok (some (low, high)))
    (operands : ∃ ox oy,
      opt.fold.origin initial.origins.deref left = ok ox ∧
      opt.fold.origin initial.origins.deref right = ok oy ∧
      opt.fold.arith_origin_available ox = ok true ∧ opt.fold.arith_origin_available oy = ok true)
    (leftOperand : opt.fold.int_operand f facts fi initial.origins out left =
      ok (some x, middle, middleFacts, firstOrigins, firstCode))
    (rightOperand : opt.fold.int_operand middle middleFacts fi firstOrigins firstCode right =
      ok (some y, converted, convertedFacts, secondOrigins, secondCode))
    (run : opt.fold.peephole_instr f facts fi lits (arithmeticInstruction op dst lhs rhs) initial out =
      ok (updated, updatedFacts, final, result)) :
    ∃ rb temp stored,
      opt.facts.arith_proven_small (i64ArithmeticCode op) (.SmallInt a b) (.SmallInt c d) = ok rb ∧
      opt.rewrite.new_val converted convertedFacts fi .I64 (rb.getD .Any) = ok (temp, updated, updatedFacts) ∧
      opt.fold.set_origin secondOrigins temp .Unknown = ok stored ∧
      opt.fold.set_origin stored dst (.Boxed temp) = ok final.origins ∧ final.subst = initial.subst ∧
      result.val = secondCode.val ++ [arithmeticInstruction op temp x y, .BoxI64 dst temp] := by
  obtain ⟨ox, oy, leftOrigin, rightOrigin, oxKnown, oyKnown⟩ := operands
  simp only [opt.fold.peephole_instr, remapped, bind_ok] at run
  have intLeft : opt.fold.is_int facts fi left = ok true := by
    simp [opt.fold.is_int, leftFact, FactsProofs.int_range_eq, bind_ok, core.option.Option.is_some]
  have intRight : opt.fold.is_int facts fi right = ok true := by
    simp [opt.fold.is_int, rightFact, FactsProofs.int_range_eq, bind_ok, core.option.Option.is_some]
  have tx : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Term .Term = ok true := by
    simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq]
  cases op <;> simp only [i64ArithmeticCode] at interval
  all_goals simp [arithmeticInstruction, i64ArithmeticCode, opt.fold.arith_op, typed,
    tx, intLeft, intRight, leftFact, rightFact, FactsProofs.int_range_eq, bind_ok,
    interval, core.option.Option.is_some, leftOrigin, rightOrigin, oxKnown, oyKnown,
    leftOperand, rightOperand] at run ⊢
  all_goals
    rw [bind_eq_ok] at run
    obtain ⟨rb, found, run⟩ := run
    cases rb
    all_goals
      simp only [bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨temp, fn, newFacts⟩, allocated, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨nextFn, nextFacts, nextIns, nextCode, nextOrigins⟩, path, run⟩ := run
      change Std.bind (alloc.vec.Vec.push secondCode _) _ = _ at path
      rw [bind_eq_ok] at path
      obtain ⟨written, appendRaw, path⟩ := path
      rw [bind_eq_ok] at path
      obtain ⟨stored, storedTemp, path⟩ := path
      rw [bind_eq_ok] at path
      obtain ⟨origins, storedBox, path⟩ := path
      cases Result.ok_injective path
      change Std.bind (ok (fn, newFacts, ssa.SsaInstr.BoxI64 dst temp, nextCode,
        initial.subst, nextOrigins, true)) _ = _ at run
      rw [bind_ok] at run
      change Std.bind (alloc.vec.Vec.push nextCode (.BoxI64 dst temp)) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨out, appendBox, run⟩ := run
      cases Result.ok_injective run
      refine ⟨_, found, temp, allocated, stored, storedTemp, storedBox, rfl, ?_⟩
      rw [push_ok _ _ _ appendBox, push_ok _ _ _ appendRaw, List.append_assoc]
      rfl

private theorem PeepholeIntegerOperand.type_prefix {f updated : ssa.SsaFunction}
    {facts learned : opt.facts.Facts} {fi : Usize}
    {origins recorded : alloc.vec.Vec opt.fold.Origin}
    {before after : alloc.vec.Vec ssa.SsaInstr} {source : ssa.ValId} {raw : ssa.ValId}
    (conversion : PeepholeIntegerOperand f facts fi origins before source (some raw) updated learned recorded after) :
    f.val_types.val <+: updated.val_types.val := by
  cases conversion with
  | boxed => exact List.prefix_refl _
  | constant _ allocated _ _ => exact ⟨[.I64], (new_value_shape allocated).2.1.symm⟩

private theorem PeepholeIntegerOperand.constant_code {f updated : ssa.SsaFunction}
    {facts learned : opt.facts.Facts} {fi : Usize}
    {origins recorded : alloc.vec.Vec opt.fold.Origin}
    {before after : alloc.vec.Vec ssa.SsaInstr} {source : ssa.ValId} {raw : ssa.ValId}
    (conversion : PeepholeIntegerOperand f facts fi origins before source (some raw) updated learned recorded after) :
    ∃ constants : List (ssa.ValId × I64), constants.length ≤ 1 ∧
      after.val = before.val ++ constants.map (fun (dst, value) => ssa.SsaInstr.ConstSmall dst value) := by
  cases conversion with
  | boxed => exact ⟨[], by simp⟩
  | constant _ _ emitted _ => exact ⟨[(_, _)], Nat.le_refl _, emitted⟩

/-- The actual successful operand conversions contribute only inline integer
constants before the production arithmetic and its result box. -/
theorem peephole_arithmetic_chunk_constants {op : I64Op} {dst left right temp : ssa.ValId}
    {f middle converted : ssa.SsaFunction} {facts middleFacts convertedFacts : opt.facts.Facts}
    {fi : Usize} {initial firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin}
    {original intermediateCode convertedCode result : alloc.vec.Vec ssa.SsaInstr}
    {lhs rhs : ssa.ValId}
    (leftConversion : PeepholeIntegerOperand f facts fi initial original lhs (some left)
      middle middleFacts firstOrigins intermediateCode)
    (rightConversion : PeepholeIntegerOperand middle middleFacts fi firstOrigins intermediateCode rhs
      (some right) converted convertedFacts secondOrigins convertedCode)
    (emitted : result.val = convertedCode.val ++ [arithmeticInstruction op temp left right, .BoxI64 dst temp]) :
    ∃ constants : List (ssa.ValId × I64), constants.length ≤ 2 ∧
      result.val = original.val ++ (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++
        [arithmeticInstruction op temp left right, .BoxI64 dst temp]) := by
  obtain ⟨a, aLen, aEq⟩ := leftConversion.constant_code
  obtain ⟨b, bLen, bEq⟩ := rightConversion.constant_code
  refine ⟨a ++ b, by simp only [List.length_append]; omega, ?_⟩
  rw [emitted, bEq, aEq, List.map_append]
  simp only [List.append_assoc]

private theorem smallInt_of_range {fact : witness.ValFact} {bounds : I64 × I64}
    (accepted : opt.facts.int_range fact = ok (some bounds)) :
    fact = .SmallInt bounds.1 bounds.2 := by
  rw [FactsProofs.int_range_eq] at accepted
  cases fact <;> simp_all
  exact ⟨congrArg Prod.fst accepted, congrArg Prod.snd accepted⟩

private theorem specialization_interval {code : U8} {leftFact rightFact : witness.ValFact}
    {leftRange rightRange : Option (I64 × I64)}
    (fits : (match leftRange with
      | none => ok false
      | some a => match rightRange with
        | none => ok false
        | some b => do
          let result ← opt.facts.arith_interval code a b
          ok (core.option.Option.is_some result)) = ok true)
    (left : opt.facts.int_range leftFact = ok leftRange)
    (right : opt.facts.int_range rightFact = ok rightRange) :
    ∃ a b c d low high, leftFact = .SmallInt a b ∧ rightFact = .SmallInt c d ∧
      opt.facts.arith_interval code (a, b) (c, d) = ok (some (low, high)) := by
  cases leftRange with
  | none => exact False.elim (by simpa using Result.ok_injective fits)
  | some a =>
    cases rightRange with
    | none => exact False.elim (by simpa using Result.ok_injective fits)
    | some b =>
      rw [bind_eq_ok] at fits
      obtain ⟨result, interval, resultAt⟩ := fits
      cases result with
      | none => simp [core.option.Option.is_some] at resultAt
      | some bounds =>
        exact ⟨a.1, a.2, b.1, b.2, bounds.1, bounds.2, smallInt_of_range left,
          smallInt_of_range right, interval⟩

private theorem peephole_term_guard {ty : ssa.ValType}
    (accepted : ssa.ValType.Insts.CoreCmpPartialEqValType.eq ty .Term = ok true) : ty = .Term := by
  cases ty <;> simp_all [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]

/-- Inspect the actual specialization branch when arithmetic emits a box.
The interval and both operand conversions come from the production call. -/
theorem peephole_arithmetic_box_origin {op : I64Op} {dst lhs rhs usedLeft usedRight temporary : ssa.ValId}
    {f after : ssa.SsaFunction} {facts learned : opt.facts.Facts} {fi : Usize}
    {initial final : opt.fold.PeepholeState} {lits : Slice ssa.LitNode}
    {before emitted : alloc.vec.Vec ssa.SsaInstr}
    (remapped : opt.ir.instr_subst_uses (arithmeticInstruction op dst lhs rhs) initial.subst.deref =
      ok (arithmeticInstruction op dst usedLeft usedRight))
    (executed : opt.fold.peephole_instr f facts fi lits (arithmeticInstruction op dst lhs rhs) initial before =
      ok (after, learned, final, emitted))
    (box : emitted.val.getLast? = some (.BoxI64 dst temporary)) :
    ∃ (a b c d low high : I64) (rawLeft rawRight : ssa.ValId) (fact : witness.ValFact)
      (middle converted : ssa.SsaFunction) (middleFacts convertedFacts : opt.facts.Facts)
      (firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin)
      (firstCode secondCode : alloc.vec.Vec ssa.SsaInstr),
      opt.fold.ty f dst = ok .Term ∧
      opt.facts.Facts.val facts fi usedLeft = ok (.SmallInt a b) ∧
      opt.facts.Facts.val facts fi usedRight = ok (.SmallInt c d) ∧
      opt.facts.arith_interval (i64ArithmeticCode op) (a, b) (c, d) = ok (some (low, high)) ∧
      PeepholeIntegerOperand f facts fi initial.origins before usedLeft
        (some rawLeft) middle middleFacts firstOrigins firstCode ∧
      PeepholeIntegerOperand middle middleFacts fi firstOrigins firstCode usedRight
        (some rawRight) converted convertedFacts secondOrigins secondCode ∧
      opt.rewrite.new_val converted convertedFacts fi .I64 fact = ok (temporary, after, learned) ∧
      (∃ result, opt.facts.arith_proven_small (i64ArithmeticCode op) (.SmallInt a b) (.SmallInt c d) =
        ok result ∧ result.getD .Any = fact) ∧
      emitted.val = secondCode.val ++
        [arithmeticInstruction op temporary rawLeft rawRight, .BoxI64 dst temporary] := by
  simp only [opt.fold.peephole_instr, remapped, bind_ok, bind_eq_ok] at executed
  cases op <;> simp only [arithmeticInstruction, i64ArithmeticCode] at executed ⊢
  all_goals
    obtain ⟨⟨candidateFn, candidateFacts, candidate, candidateCode, candidateSubst, candidateOrigins, keep⟩,
      chosen, finish⟩ := executed
    rw [bind_eq_ok] at chosen
    obtain ⟨⟨nextFn, nextFacts, opcode, instructions, origins⟩, chosen, shaped⟩ := chosen
    cases Result.ok_injective shaped
    change Std.bind (alloc.vec.Vec.push candidateCode candidate) _ = _ at finish
    rw [bind_eq_ok] at finish
    obtain ⟨code, appended, finished⟩ := finish
    cases Result.ok_injective finished
    have latest := push_ok _ _ _ appended
    rw [latest, List.getLast?_append] at box
    simp only [List.getLast?_singleton, Option.some_or] at box
    cases Option.some.inj box
    clear box
    rw [bind_eq_ok] at chosen
    obtain ⟨arithmeticCode, codeAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨destinationType, typedAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨isTerm, termAt, chosen⟩ := chosen
    split at chosen
    swap
    · cases Result.ok_injective chosen
    have termGuard : isTerm = true := by assumption
    rw [termGuard] at termAt
    have termType := peephole_term_guard termAt
    subst destinationType
    rw [bind_eq_ok] at chosen
    obtain ⟨isLeftInt, intLeftAt, chosen⟩ := chosen
    split at chosen
    swap
    · cases Result.ok_injective chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨isRightInt, intRightAt, chosen⟩ := chosen
    split at chosen
    swap
    · cases Result.ok_injective chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨leftFact, leftAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨rightFact, rightAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨leftInterval, intervalLeft, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨rightInterval, intervalRight, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨fits, interval, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨leftOrigin, leftOriginAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨rightOrigin, rightOriginAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨leftKnown, leftKnownAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨known, knownAt, chosen⟩ := chosen
    split at chosen
    swap
    · cases Result.ok_injective chosen
    split at chosen
    swap
    · cases Result.ok_injective chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨⟨rawLeft, middle, middleFacts, firstOrigins, firstCode⟩, leftConversion, chosen⟩ := chosen
    change Std.bind (opt.fold.int_operand middle middleFacts fi firstOrigins firstCode usedRight) _ = _ at chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨⟨rawRight, converted, convertedFacts, secondOrigins, secondCode⟩, rightConversion, chosen⟩ := chosen
    cases rawLeft
    · cases Result.ok_injective chosen
    cases rawRight
    · cases Result.ok_injective chosen
    change Std.bind (opt.facts.arith_proven_small arithmeticCode leftFact rightFact) _ = _ at chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨rangeFact, rangeFactAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨fact, factAt, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨⟨fresh, updated, updatedFacts⟩, allocated, chosen⟩ := chosen
    change Std.bind (if arithmeticCode = 0#u8 then _ else _) _ = _ at chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨⟨arithFn, arithFacts, inst⟩, selected, chosen⟩ := chosen
    change Std.bind (alloc.vec.Vec.push secondCode inst) _ = _ at chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨written, pushed, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨originsRaw, _, chosen⟩ := chosen
    rw [bind_eq_ok] at chosen
    obtain ⟨originsBox, _, chosen⟩ := chosen
    cases Result.ok_injective chosen
    have accepted : fits = true := by assumption
    rw [accepted] at interval
    have factsInterval := specialization_interval interval intervalLeft intervalRight
    obtain ⟨a, b, c, d, low, high, rfl, rfl, range⟩ := factsInterval
    simp [opt.fold.arith_op] at codeAt
    subst arithmeticCode
    simp [bind_ok] at selected
    obtain ⟨rfl, rfl, rfl⟩ := selected
    refine ⟨a, b, c, d, low, high, _, _, fact, middle, converted, middleFacts,
      convertedFacts, firstOrigins, secondOrigins, firstCode, secondCode, typedAt, leftAt, rightAt,
      range, peephole_integer_operand leftConversion, peephole_integer_operand rightConversion, allocated,
      ⟨rangeFact, rangeFactAt, ?_⟩, ?_⟩
    · cases rangeFact <;> exact Result.ok_injective factAt
    rw [latest, push_ok _ _ _ pushed, List.append_assoc]
    rfl

/-- In the actual production scan, a successful expansion has a fresh raw
result slot that keeps its I64 type in the fully substituted function. -/
theorem PeepholeRowEntry.expanded_arithmetic_chunk {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Nat}
    {start before after : PeepholeRowState} {sourceBlock : ssa.SsaBlock}
    {op : I64Op} {dst lhs rhs usedLeft usedRight rawLeft rawRight temporary : ssa.ValId}
    {middle converted : ssa.SsaFunction} {middleFacts convertedFacts : opt.facts.Facts}
    {firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin}
    {firstCode secondCode : alloc.vec.Vec ssa.SsaInstr} {fact : witness.ValFact}
    (entry : PeepholeRowEntry run row start)
    (atRow : run.original.blocks.val[row.val]? = some sourceBlock)
    (atInstruction : sourceBlock.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs))
    (reached : PeepholeRow input.literals.deref fi sourceBlock.instrs 0#usize start column before)
    (executed : opt.fold.peephole_instr before.fn before.facts fi input.literals.deref
      (arithmeticInstruction op dst lhs rhs) before.origins before.output =
        ok (after.fn, after.facts, after.origins, after.output))
    (left : PeepholeIntegerOperand before.fn before.facts fi before.origins.origins before.output usedLeft
      (some rawLeft) middle middleFacts firstOrigins firstCode)
    (right : PeepholeIntegerOperand middle middleFacts fi firstOrigins firstCode usedRight
      (some rawRight) converted convertedFacts secondOrigins secondCode)
    (allocated : opt.rewrite.new_val converted convertedFacts fi .I64 fact = ok (temporary, after.fn, after.facts))
    (emitted : after.output.val =
      secondCode.val ++ [arithmeticInstruction op temporary rawLeft rawRight, .BoxI64 dst temporary])
    (width : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ constants : List (ssa.ValId × I64), constants.length ≤ 2 ∧
      run.updated.val_types.val[temporary.val]? = some .I64 ∧
      before.fn.val_types.val.length ≤ temporary.val ∧
      temporary.val < after.fn.val_types.val.length ∧
      (∀ item ∈ constants, before.fn.val_types.val.length ≤ item.1.val) ∧
      (constants.map Prod.fst).Nodup ∧
      (∀ item ∈ constants, run.updated.val_types.val[item.1.val]? = some .I64) ∧
      PeepholeOperandOrigin before.origins.origins usedLeft rawLeft constants ∧
      PeepholeOperandOrigin before.origins.origins usedRight rawRight constants ∧
      LiteralOrigins before.origins.origins constants ∧
      after.output.val = before.output.val ++
        (constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++
          [arithmeticInstruction op temporary rawLeft rawRight, .BoxI64 dst temporary]) := by
  have columnAt := (List.getElem?_eq_some_iff.mp atInstruction).1
  have capacity := sourceBlock.instrs.slice.property
  let index : Usize := UScalar.ofNatCore column (by scalar_tac)
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have earlier := reached
  rw [← indexAt] at earlier atInstruction
  have later := PeepholeRow.next earlier atInstruction executed
  have localTypes := left.type_prefix.trans right.type_prefix
  have laterWithin : index.val + 1 ≤ sourceBlock.instrs.val.length := by rw [indexAt]; exact columnAt
  have sourceTypes := (entry.type_prefixes atRow reached columnAt.le).1.trans localTypes
  obtain ⟨typed, _⟩ := entry.allocated_type atRow later laterWithin sourceTypes allocated width
  obtain ⟨chosen, appended, _, _⟩ := new_value_shape allocated
  have count := ((entry.type_prefixes atRow later laterWithin).2.length_le).trans width
  rw [appended, List.length_append, List.length_singleton] at count
  have fresh : temporary.val = converted.val_types.val.length := by
    rw [chosen]
    exact InterfProofs.cast_u32 converted.val_types.len (by
      change converted.val_types.val.length ≤ U32.max
      scalar_tac)
  have leftFits := left.type_prefix.length_le
  have rightFits := right.type_prefix.length_le
  obtain ⟨constants, bounded, distinct, constantTypes, prefixCode, leftOrigin, rightOrigin, literals⟩ :=
    peephole_operand_prefix_origins left right (by omega) leftFits right.type_prefix
  have types := (entry.type_prefixes atRow later laterWithin).2
  refine ⟨constants, bounded, typed, fresh.symm ▸ localTypes.length_le, ?_,
    (fun item member => (constantTypes item member).1), distinct, ?_, leftOrigin, rightOrigin, literals, ?_⟩
  · rw [fresh, appended, List.length_append, List.length_singleton]
    exact Nat.lt_succ_self _
  · intro item member
    have localType := new_value_preserves_type allocated (constantTypes item member).2
    have inLocal := (List.getElem?_eq_some_iff.mp localType).1
    have finalType := List.prefix_iff_getElem?.mp types item.1.val inLocal
    rw [List.getElem?_eq_getElem inLocal] at localType
    exact finalType.trans localType
  · rw [emitted, prefixCode, List.append_assoc]

private theorem arithmetic_operands_substituted {aliases : Slice ssa.ValId} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {instruction : ssa.SsaInstr}
    (rewritten : opt.ir.instr_subst_uses (arithmeticInstruction op dst lhs rhs) aliases = ok instruction) :
    instruction = arithmeticInstruction op dst (replacementId aliases lhs) (replacementId aliases rhs) := by
  cases op <;> simp only [arithmeticInstruction, opt.ir.instr_subst_uses, bind_eq_ok] at rewritten ⊢
  all_goals
    obtain ⟨left, atLeft, right, atRight, encoded⟩ := rewritten
    cases Result.ok_injective encoded
    rw [production_operand_replacement atLeft, production_operand_replacement atRight]

/-- Recover the interval, actual operand conversions and final raw slot for
a boxed arithmetic expansion at the corresponding production row cursor. -/
private theorem PeepholeIntegerOperand.matched_fact_width
    {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts} {fi : Usize}
    {origins recorded : alloc.vec.Vec opt.fold.Origin} {before after : alloc.vec.Vec ssa.SsaInstr}
    {id : ssa.ValId} {raw : Option ssa.ValId}
    (ran : PeepholeIntegerOperand f facts fi origins before id raw g learned recorded after)
    (matched : PeepholeFactRowMatches f facts fi) : PeepholeFactRowMatches g learned fi := by
  cases ran
  case boxed => exact matched
  case unavailable => exact matched
  case constant _ allocated _ _ => exact new_value_keeps_fact_row allocated matched

theorem PeepholeChunkAt.expanded_arithmetic_details {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {op : I64Op} {dst lhs rhs temporary : ssa.ValId}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs))
    (last : chunk.getLast? = some (.BoxI64 dst temporary))
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ (cursor : PeepholeRowState) (constants : List (ssa.ValId × I64)) (rawLeft rawRight : ssa.ValId)
        (a b c d low high : I64),
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor ∧
      opt.facts.Facts.val cursor.facts fi (replacementId cursor.origins.subst.deref lhs) = ok (.SmallInt a b) ∧
      opt.facts.Facts.val cursor.facts fi (replacementId cursor.origins.subst.deref rhs) = ok (.SmallInt c d) ∧
      opt.facts.arith_interval (i64ArithmeticCode op) (a, b) (c, d) = ok (some (low, high)) ∧
      run.updated.val_types.val[temporary.val]? = some .I64 ∧
      cursor.fn.val_types.val.length ≤ temporary.val ∧
      (∀ item ∈ constants, cursor.fn.val_types.val.length ≤ item.1.val) ∧
      constants.length ≤ 2 ∧
      cursor.fn.val_types.val[dst.val]? = some .Term ∧
      (∃ after, PeepholeRow input.literals.deref fi block.instrs 0#usize start (column + 1) after ∧
        temporary.val < after.fn.val_types.val.length) ∧
      (constants.map Prod.fst).Nodup ∧
      (∀ item ∈ constants, run.updated.val_types.val[item.1.val]? = some .I64) ∧
      PeepholeOperandOrigin cursor.origins.origins (replacementId cursor.origins.subst.deref lhs) rawLeft constants ∧
      PeepholeOperandOrigin cursor.origins.origins (replacementId cursor.origins.subst.deref rhs) rawRight constants ∧
      LiteralOrigins cursor.origins.origins constants ∧
      (PeepholeFactRowMatches run.original initial fi →
        ∀ {lo hi}, opt.facts.Facts.val final fi temporary = ok (.SmallInt lo hi) →
          opt.facts.arith_proven_small (i64ArithmeticCode op) (.SmallInt a b) (.SmallInt c d) =
            ok (some (.SmallInt lo hi))) ∧
      chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++
        [arithmeticInstruction op temporary rawLeft rawRight, .BoxI64 dst temporary] := by
  obtain ⟨instruction, cursor, after, found, visited, ran, previous, output⟩ := site.origin
  have sourceOpcode : instruction = arithmeticInstruction op dst lhs rhs := Option.some.inj (found.symm.trans atInstruction)
  subst instruction
  have prep := ran
  unfold opt.fold.peephole_instr at prep
  rw [bind_eq_ok] at prep
  obtain ⟨remapped, substituted, _⟩ := prep
  rw [arithmetic_operands_substituted substituted] at substituted
  have emitted : after.output.val.getLast? = some (.BoxI64 dst temporary) := by
    rw [output, List.getLast?_append, last]
    rfl
  obtain ⟨a, b, c, d, low, high, rawLeft, rawRight, _, _, converted, _, _, _, _, _, _,
    typedAt, lf, rf, range, left, right, allocated, inferred, written⟩ := peephole_arithmetic_box_origin substituted ran emitted
  obtain ⟨constants, bounded, typed, fresh, allocatedBound, constantsFresh, distinct, constantTypes, leftOrigin, rightOrigin, literals, emitted⟩ :=
    entry.expanded_arithmetic_chunk rowAt atInstruction visited ran left right allocated written fits
  have boxed : cursor.fn.val_types.val[dst.val]? = some .Term := by
    simp only [opt.fold.ty, lift, bind_ok] at typedAt
    simpa only [BeamcProofs.Ssa.cast_usize] using vector_index.mp typedAt
  have visitedNext : PeepholeRow input.literals.deref fi block.instrs 0#usize start (column + 1) after := by
    have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
    have capacity := block.instrs.slice.property
    let index : Usize := UScalar.ofNatCore column (by scalar_tac)
    have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
    have next := PeepholeRow.next (indexAt.symm ▸ visited) (indexAt.symm ▸ atInstruction) ran
    simpa only [indexAt] using next
  refine ⟨cursor, constants, rawLeft, rawRight, a, b, c, d, low, high, visited, lf, rf, range,
    typed, fresh, constantsFresh, bounded, boxed, ⟨after, visitedNext, allocatedBound⟩,
    distinct, constantTypes, leftOrigin, rightOrigin, literals, ?_,
    List.append_cancel_left (output.symm.trans (previous ▸ emitted))⟩
  intro initialWidth lo hi read
  have allocatedWidth := right.matched_fact_width
    (left.matched_fact_width (entry.matched_fact_width visited initialWidth))
  have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
  have typeBound := (entry.type_prefixes rowAt visitedNext inside).2.length_le
  have added := (new_value_shape allocated).2.1
  have space : converted.val_types.val.length < 2 ^ 32 := by
    rw [added, List.length_append, List.length_singleton] at typeBound
    omega
  obtain ⟨actualTable, tableAt, inserted⟩ := allocated_value_fact allocated allocatedWidth space
  have extension : PeepholeFactRowsExtend after.facts final :=
    entry.value_facts_to_final rowAt visitedNext inside
  have holds := PeepholeFactRowsExtend.keeps_read extension tableAt inserted
  have exactFact := Result.ok_injective (holds.symm.trans read)
  obtain ⟨result, checked, same⟩ := inferred
  cases result with
  | none => cases same.trans exactFact
  | some result =>
    change result = _ at same
    rw [same, exactFact] at checked
    exact checked

theorem PeepholeChunkAt.expanded_arithmetic {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {op : I64Op} {dst lhs rhs temporary : ssa.ValId}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs))
    (last : chunk.getLast? = some (.BoxI64 dst temporary))
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ (cursor : PeepholeRowState) (constants : List (ssa.ValId × I64)) (rawLeft rawRight : ssa.ValId)
        (a b c d low high : I64),
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor ∧
      opt.facts.Facts.val cursor.facts fi (replacementId cursor.origins.subst.deref lhs) = ok (.SmallInt a b) ∧
      opt.facts.Facts.val cursor.facts fi (replacementId cursor.origins.subst.deref rhs) = ok (.SmallInt c d) ∧
      opt.facts.arith_interval (i64ArithmeticCode op) (a, b) (c, d) = ok (some (low, high)) ∧
      run.updated.val_types.val[temporary.val]? = some .I64 ∧
      run.original.val_types.val.length ≤ temporary.val ∧
      constants.length ≤ 2 ∧
      chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++
        [arithmeticInstruction op temporary rawLeft rawRight, .BoxI64 dst temporary] := by
  obtain ⟨cursor, constants, rawLeft, rawRight, a, b, c, d, low, high, visited, left, right, interval,
    typed, fresh, _, width, _, _, _, _, _, _, _, _, shape⟩ := site.expanded_arithmetic_details entry rowAt atInstruction last fits
  have prior := (entry.type_prefixes rowAt visited (List.getElem?_eq_some_iff.mp atInstruction).1.le).1
  exact ⟨cursor, constants, rawLeft, rawRight, a, b, c, d, low, high, visited, left, right, interval,
    typed, prior.length_le.trans fresh, width, shape⟩

private def ConstantOperandPrefix (original final : ssa.SsaFunction)
    (starting remaining : alloc.vec.Vec opt.fold.Origin)
    (before after : List ssa.SsaInstr) (constants : List (ssa.ValId × I64)) : Prop :=
  original.val_types.val <+: final.val_types.val ∧
    after = before ++ constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ∧
    (final.val_types.val.length ≤ 2 ^ 32 →
      ∀ item ∈ constants, original.val_types.val.length ≤ item.1.val ∧
        final.val_types.val[item.1.val]? = some .I64) ∧
    LiteralOrigins starting constants ∧
    (∀ {id number}, opt.fold.origin remaining.deref id = ok (.SmallTerm number) →
      opt.fold.origin starting.deref id = ok (.SmallTerm number))

private theorem integer_operand_constants {f after : ssa.SsaFunction}
    {facts learned : opt.facts.Facts} {fi : Usize} {origins later : alloc.vec.Vec opt.fold.Origin}
    {start middle : alloc.vec.Vec ssa.SsaInstr} {src : ssa.ValId} {raw : Option ssa.ValId}
    (ran : opt.fold.int_operand f facts fi origins start src = ok (raw, after, learned, later, middle)) :
    ∃ constants, ConstantOperandPrefix f after origins later start.val middle.val constants := by
  have converted := peephole_integer_operand ran
  cases converted with
  | boxed | unavailable => exact ⟨[], by simp [ConstantOperandPrefix, LiteralOrigins]⟩
  | constant read allocated emitted stored =>
    obtain ⟨index, grew, _, _⟩ := new_value_shape allocated
    refine ⟨[(_, _)], ?_, emitted, ?_, ?_, ?_⟩
    · exact ⟨[.I64], grew.symm⟩
    · intro limit item member
      rw [grew, List.length_append, List.length_singleton] at limit
      have fits : f.val_types.val.length ≤ U32.max := by scalar_tac
      rw [List.mem_singleton.mp member, index]
      change _ ≤ (UScalar.cast .U32 f.val_types.len).val ∧
        _[(UScalar.cast .U32 f.val_types.len).val]? = some ssa.ValType.I64
      rw [InterfProofs.cast_u32 f.val_types.len fits, grew]
      refine ⟨Nat.le_refl _, ?_⟩
      change (f.val_types.val ++ [ssa.ValType.I64])[f.val_types.val.length]? = some .I64
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · intro item member
      rw [List.mem_singleton.mp member]
      exact ⟨src, read⟩
    · intro id number found
      exact (PeepholeIntegerOperand.constant read allocated emitted stored).origin_before found
        (by intro invalid; cases invalid)

private theorem join_operand_constants {f g h : ssa.SsaFunction} {start middle final : List ssa.SsaInstr}
    {a b c : alloc.vec.Vec opt.fold.Origin}
    (first : ∃ constants, ConstantOperandPrefix f g a b start middle constants)
    (second : ∃ constants, ConstantOperandPrefix g h b c middle final constants) :
    ∃ constants, ConstantOperandPrefix f h a c start final constants := by
  obtain ⟨left, leftBound, leftCode, leftFresh, leftOrigins, leftRead⟩ := first
  obtain ⟨right, rightBound, rightCode, rightFresh, rightOrigins, rightRead⟩ := second
  refine ⟨left ++ right, leftBound.trans rightBound, ?_, ?_, ?_, ?_⟩
  · rw [rightCode, leftCode, List.map_append, List.append_assoc]
  · intro fits item member
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨bound, typed⟩ := leftFresh (rightBound.length_le.trans fits) item earlier
      have inside := (List.getElem?_eq_some_iff.mp typed).1
      have carried := List.prefix_iff_getElem?.mp rightBound _ inside
      exact ⟨bound, carried.trans ((List.getElem?_eq_getElem inside).symm.trans typed)⟩
    · obtain ⟨bound, typed⟩ := rightFresh fits item later
      exact ⟨leftBound.length_le.trans bound, typed⟩
  · intro item member
    rcases List.mem_append.mp member with earlier | later
    · exact leftOrigins item earlier
    · obtain ⟨id, known⟩ := rightOrigins item later
      exact ⟨id, leftRead known⟩
  · intro id number known
    exact leftRead (rightRead known)

/-- These are the opcodes produced by a literal conversion or integer
comparison rewrite. Arithmetic-to-box expansion is described separately. -/
def PeepholeLiteralOrComparison : ssa.SsaInstr → Prop
  | .ConstSmall .. | .ConstFloatBits .. | .CmpEq .. | .CmpLt .. => True
  | _ => False

/-- A non-arithmetic opcode change comes from a literal conversion or a
comparison that selects raw operands. Literal conversions emit no leading
constants. -/
def PeepholeOpcodeChange (constants : List (ssa.ValId × I64)) (before after : ssa.SsaInstr) : Prop :=
  match before, after with
  | .UnboxI64 .., .ConstSmall .. => PeepholeLiteralOrComparison after ∧ constants = []
  | .Prim _ .FloatUnbox _ _, .ConstFloatBits ..
  | .Prim _ .FloatFromTerm _ _, .ConstFloatBits .. => PeepholeLiteralOrComparison after ∧ constants = []
  | .Prim d1 .FloatUnbox a1 (some _), .Prim d2 .FloatUnbox a2 none
  | .Prim d1 .FloatFromTerm a1 (some _), .Prim d2 .FloatFromTerm a2 none =>
      constants = [] ∧ d2 = d1 ∧ a2 = a1
  | .CmpEq .., .CmpEq .. | .CmpLt .., .CmpLt ..
  | .Prim _ (.Cmp _) _ none, .CmpEq ..
  | .Prim _ (.Cmp _) _ none, .CmpLt .. => PeepholeLiteralOrComparison after
  | _, _ => False

/-- Only the operations that request raw operands can emit a constant prefix. -/
def PeepholeOperandPrefix : ssa.SsaInstr → Prop
  | .Add _ _ _ none | .Sub _ _ _ none | .Mul _ _ _ none
  | .CmpEq .. | .CmpLt .. | .Prim _ (.Cmp _) _ none => True
  | _ => False

private theorem floatFromTerm_strip_eq {facts : opt.facts.Facts} {fi : Usize}
    {dsts args : alloc.vec.Vec ssa.ValId} {src : ssa.ValId} {exit : Option ssa.BlockId}
    {out : alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.ValId × Option ssa.BlockId}
    (h : (if core.option.Option.is_some exit = true then do
        let tf ← facts.val fi src
        let o3 ← opt.facts.int_range tf
        let safe ←
          if core.option.Option.is_some o3 = true then ok true
          else witness.ValFact.Insts.CoreCmpPartialEqValFact.eq tf witness.ValFact.Float
        if safe = true then do
          let v4 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
          let v5 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone args
          ok (v4, v5, none)
        else ok (dsts, args, exit)
      else ok (dsts, args, exit)) = ok out) :
    out.1 = dsts ∧ out.2.1 = args ∧ (out.2.2 = exit ∨ (core.option.Option.is_some exit = true ∧ out.2.2 = none)) := by
  simp only [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl), bind_ok] at h
  split at h
  · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨safe, _, h⟩ := h
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, rfl, .inr ⟨by assumption, rfl⟩⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl, .inl rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl, .inl rfl⟩

private theorem floatUnbox_strip_eq {facts : opt.facts.Facts} {fi : Usize}
    {dsts args : alloc.vec.Vec ssa.ValId} {src : ssa.ValId} {exit : Option ssa.BlockId}
    {out : alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.ValId × Option ssa.BlockId}
    (h : (if core.option.Option.is_some exit = true then do
        let tf ← facts.val fi src
        let safe ← witness.ValFact.Insts.CoreCmpPartialEqValFact.eq tf witness.ValFact.Float
        if safe = true then do
          let v4 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
          let v5 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone args
          ok (v4, v5, none)
        else ok (dsts, args, exit)
      else ok (dsts, args, exit)) = ok out) :
    out.1 = dsts ∧ out.2.1 = args ∧ (out.2.2 = exit ∨ (core.option.Option.is_some exit = true ∧ out.2.2 = none)) := by
  simp only [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl), bind_ok] at h
  split at h
  · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨safe, _, h⟩ := h
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, rfl, .inr ⟨by assumption, rfl⟩⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl, .inl rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl, .inl rfl⟩

/-- Bit-level witness that `recip` is the exact IEEE 754 reciprocal of a
normal power-of-2 float `bits` (`mant = 0`, `1 ≤ exp ≤ 2045`). -/
def FloatReciprocalBits (bits recip : U64) : Prop :=
  ∃ i2 exp i3 i4 i5 i6 i7 i8 : U64,
    (bits >>> 52#i32) = ok i2 ∧
    exp = (i2 &&& 2047#u64) ∧
    (1#u64 <<< 52#i32) = ok i3 ∧
    (i3 - 1#u64) = ok i4 ∧
    (bits &&& i4) = 0#u64 ∧
    exp ≥ 1#u64 ∧ exp ≤ 2045#u64 ∧
    (1#u64 <<< 63#i32) = ok i5 ∧
    i6 = (bits &&& i5) ∧
    (2046#u64 - exp) = ok i7 ∧
    (i7 <<< 52#i32) = ok i8 ∧
    recip = (i6 ||| i8)

/-- Power-of-2 float division rewritten to `[ConstFloatBits rc recip, FloatArith Mul]`. -/
def FloatDivRecipChunk (f after : ssa.SsaFunction) (origins : alloc.vec.Vec opt.fold.Origin)
    (rewritten : ssa.SsaInstr) (chunk : List ssa.SsaInstr) : Prop :=
  ∃ (dsts args nargs : alloc.vec.Vec ssa.ValId) (vi1 vi2 rc : ssa.ValId)
    (exit : Option ssa.BlockId) (bits recip : U64),
    rewritten = .Prim dsts (.FloatArith .Div) args exit ∧
    dsts.val.length = 1 ∧ args.val = [vi1, vi2] ∧
    opt.fold.origin origins.deref vi2 = ok (.FloatConst bits) ∧
    FloatReciprocalBits bits recip ∧
    nargs.val = [vi1, rc] ∧
    chunk = [.ConstFloatBits rc recip, .Prim dsts (.FloatArith .Mul) nargs exit] ∧
    (after.val_types.val.length ≤ 2 ^ 32 →
      f.val_types.val.length ≤ rc.val ∧ after.val_types.val[rc.val]? = some .F64)

private theorem floatArith_div_shape {f : ssa.SsaFunction} {facts : opt.facts.Facts} {fi : Usize}
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.FloatOp}
    {exit : Option ssa.BlockId} {origins : alloc.vec.Vec opt.fold.Origin}
    {previous : alloc.vec.Vec ssa.SsaInstr}
    {res : ssa.SsaFunction × opt.facts.Facts × alloc.vec.Vec ssa.ValId × ssa.FloatOp ×
      alloc.vec.Vec ssa.ValId × Option ssa.BlockId × alloc.vec.Vec ssa.SsaInstr ×
      alloc.vec.Vec opt.fold.Origin}
    (h : (match op with
      | ssa.FloatOp.Add => ok (f, facts, dsts, ssa.FloatOp.Add, args, exit, previous, origins)
      | ssa.FloatOp.Sub => ok (f, facts, dsts, ssa.FloatOp.Sub, args, exit, previous, origins)
      | ssa.FloatOp.Mul => ok (f, facts, dsts, ssa.FloatOp.Mul, args, exit, previous, origins)
      | ssa.FloatOp.Div =>
        if dsts.len = 1#usize then
          if args.len = 2#usize then do
            let vi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 1#usize
            let o2 ← opt.fold.origin origins.deref vi
            match o2 with
            | opt.fold.Origin.Unknown => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.Boxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.SmallTerm _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.Unboxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.Tuple _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.Cons _ _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.FloatBoxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.FloatUnboxed _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.FloatLit _ => ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
            | opt.fold.Origin.FloatConst bits => do
              let i2 ← bits >>> 52#i32
              let exp ← lift (i2 &&& 2047#u64)
              let i3 ← 1#u64 <<< 52#i32
              let i4 ← i3 - 1#u64
              let mant ← lift (bits &&& i4)
              if mant = 0#u64 then
                if exp ≥ 1#u64 then do
                  let (sf1, f3, v4, fo2, v5, v6, v7) ←
                    if exp ≤ 2045#u64 then do
                      let i5 ← 1#u64 <<< 63#i32
                      let i6 ← lift (bits &&& i5)
                      let i7 ← 2046#u64 - exp
                      let i8 ← i7 <<< 52#i32
                      let recip ← lift (i6 ||| i8)
                      let (rc, f4, fx2) ← opt.rewrite.new_val f facts fi ssa.ValType.F64 witness.ValFact.Float
                      let out2 ← previous.push (ssa.SsaInstr.ConstFloatBits rc recip)
                      let o3 ← opt.fold.set_origin origins rc (opt.fold.Origin.FloatConst recip)
                      let vi1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) args 0#usize
                      let nargs1 ← (alloc.vec.Vec.with_capacity ssa.ValId 2#usize).push vi1
                      let nargs2 ← nargs1.push rc
                      let v8 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone dsts
                      ok (f4, fx2, v8, ssa.FloatOp.Mul, nargs2, out2, o3)
                    else ok (f, facts, dsts, ssa.FloatOp.Div, args, previous, origins)
                  ok (sf1, f3, v4, fo2, v5, exit, v6, v7)
                else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
              else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
          else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
        else ok (f, facts, dsts, ssa.FloatOp.Div, args, exit, previous, origins)
      | ssa.FloatOp.Neg => ok (f, facts, dsts, ssa.FloatOp.Neg, args, exit, previous, origins)
      | ssa.FloatOp.Sqrt => ok (f, facts, dsts, ssa.FloatOp.Sqrt, args, exit, previous, origins)) = ok res) :
    (res.1 = f ∧ res.2.2.1 = dsts ∧ res.2.2.2.1 = op ∧ res.2.2.2.2.1 = args ∧
      res.2.2.2.2.2.1 = exit ∧ res.2.2.2.2.2.2.1 = previous) ∨
    (∃ (vi1 vi2 rc : ssa.ValId) (bits recip : U64),
      op = .Div ∧ dsts.val.length = 1 ∧ args.val = [vi1, vi2] ∧
      opt.fold.origin origins.deref vi2 = ok (.FloatConst bits) ∧
      FloatReciprocalBits bits recip ∧
      res.2.2.1 = dsts ∧ res.2.2.2.1 = .Mul ∧
      res.2.2.2.2.1.val = [vi1, rc] ∧ res.2.2.2.2.2.1 = exit ∧
      res.2.2.2.2.2.2.1.val = previous.val ++ [.ConstFloatBits rc recip] ∧
      (res.1.val_types.val.length ≤ 2 ^ 32 →
        f.val_types.val.length ≤ rc.val ∧ res.1.val_types.val[rc.val]? = some .F64)) := by
  cases op <;> try (cases Result.ok_injective h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  dsimp only at h
  split at h
  · rename_i hdstLen
    split at h
    · rename_i hargLen
      rw [bind_eq_ok] at h; obtain ⟨vi2, hvi2, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o2, ho2, h⟩ := h
      cases o2 <;> try (cases Result.ok_injective h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rename_i bits
      dsimp only at h
      rw [bind_eq_ok] at h; obtain ⟨i2, hi2, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨exp, hexp, h⟩ := h
      cases Result.ok_injective hexp
      rw [bind_eq_ok] at h; obtain ⟨i3, hi3, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨i4, hi4, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨mant, hmantEq, h⟩ := h
      cases Result.ok_injective hmantEq
      split at h
      · rename_i hmant
        split at h
        · rename_i hexpLo
          rw [bind_eq_ok] at h; obtain ⟨⟨sf1, f3, v4, fo2, v5, v6, v7⟩, hinner, h⟩ := h
          cases Result.ok_injective h
          split at hinner
          · rename_i hexpHi
            rw [bind_eq_ok] at hinner; obtain ⟨i5, hi5, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨i6, hi6Eq, hinner⟩ := hinner
            cases Result.ok_injective hi6Eq
            rw [bind_eq_ok] at hinner; obtain ⟨i7, hi7, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨i8, hi8, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨recip, hrecipEq, hinner⟩ := hinner
            cases Result.ok_injective hrecipEq
            rw [bind_eq_ok] at hinner; obtain ⟨⟨rc, f4, fx2⟩, hnew, hinner⟩ := hinner
            change Std.bind (previous.push _) _ = _ at hinner
            rw [bind_eq_ok] at hinner; obtain ⟨out2, hout2, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨o3, _, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨vi1, hvi1, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨nargs1, hn1, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨nargs2, hn2, hinner⟩ := hinner
            rw [bind_eq_ok] at hinner; obtain ⟨v8, hv8, hinner⟩ := hinner
            rw [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)] at hv8
            cases Result.ok_injective hv8
            cases Result.ok_injective hinner
            right
            have hargVal : args.val = [vi1, vi2] := by
              have hlen : args.val.length = 2 := congrArg UScalar.val hargLen
              have h0 := vector_index.mp hvi1
              have h1 := vector_index.mp hvi2
              match hlist : args.val with
              | [a, b] =>
                simp only [hlist, List.getElem?_cons_succ] at h0 h1
                cases Option.some.inj h0; cases Option.some.inj h1; rfl
              | [] | [_] | _ :: _ :: _ :: _ => simp [hlist] at hlen
            have hnargsVal : v5.val = [vi1, rc] := by
              rw [push_ok _ _ _ hn2, push_ok _ _ _ hn1]
              rfl
            have hnewSpec : sf1.val_types.val.length ≤ 2 ^ 32 →
                f.val_types.val.length ≤ rc.val ∧ sf1.val_types.val[rc.val]? = some ssa.ValType.F64 := by
              intro hfit
              obtain ⟨index, grew, _, _⟩ := new_value_shape hnew
              rw [grew, List.length_append, List.length_singleton] at hfit
              have fits : f.val_types.val.length ≤ U32.max := by scalar_tac
              rw [index]
              change _ ≤ (UScalar.cast .U32 f.val_types.len).val ∧
                _[(UScalar.cast .U32 f.val_types.len).val]? = some ssa.ValType.F64
              rw [InterfProofs.cast_u32 f.val_types.len fits, grew]
              refine ⟨Nat.le_refl _, ?_⟩
              change (f.val_types.val ++ [ssa.ValType.F64])[f.val_types.val.length]? = some .F64
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            exact ⟨vi1, vi2, rc, bits, (bits &&& i5) ||| i8, rfl,
              congrArg UScalar.val hdstLen, hargVal, ho2,
              ⟨i2, i2 &&& 2047#u64, i3, i4, i5, bits &&& i5, i7, i8,
                hi2, rfl, hi3, hi4, hmant, hexpLo, hexpHi, hi5, rfl, hi7, hi8, rfl⟩,
              rfl, rfl, hnargsVal, rfl, push_ok _ _ _ hout2, hnewSpec⟩
          · cases Result.ok_injective hinner; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases Result.ok_injective h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases Result.ok_injective h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases Result.ok_injective h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases Result.ok_injective h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- Read the final opcode and identify how it was produced from the
actual scan-time substitution. -/
theorem peephole_chunk_change {f after : ssa.SsaFunction} {facts learned : opt.facts.Facts} {fi : Usize}
    {lits : Slice ssa.LitNode} {before final : opt.fold.PeepholeState}
    {instruction : ssa.SsaInstr} {previous output : alloc.vec.Vec ssa.SsaInstr}
    {chunk : List ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lits instruction before previous =
      ok (after, learned, final, output))
    (prepared : output.val = previous.val ++ chunk)
    (nonempty : chunk ≠ []) :
    (∃ (constants : List (ssa.ValId × I64)) (last : ssa.SsaInstr),
      chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [last] ∧
      (after.val_types.val.length ≤ 2 ^ 32 → ∀ item ∈ constants, f.val_types.val.length ≤ item.1.val ∧
        after.val_types.val[item.1.val]? = some .I64) ∧
      LiteralOrigins before.origins constants ∧
      ∃ first, opt.ir.instr_subst_uses instruction before.subst.deref = ok first ∧
        (constants = [] ∨ PeepholeOperandPrefix first) ∧
        (last = first ∨ PeepholeOpcodeChange constants first last)) ∨
    (∃ op dst lhs rhs temporary,
      opt.ir.instr_subst_uses instruction before.subst.deref =
        ok (arithmeticInstruction op dst lhs rhs) ∧ chunk.getLast? = some (.BoxI64 dst temporary)) ∨
    (∃ first, opt.ir.instr_subst_uses instruction before.subst.deref = ok first ∧
      FloatDivRecipChunk f after before.origins first chunk) := by
  unfold opt.fold.peephole_instr at ran
  rw [bind_eq_ok] at ran
  obtain ⟨rewritten, substituted, ran⟩ := ran
  rw [bind_eq_ok] at ran
  obtain ⟨⟨middle, middleFacts, opcode, code, aliases, origins, keep⟩, selected, ran⟩ := ran
  have shape : (∃ constants : List (ssa.ValId × I64),
        code.val = previous.val ++ constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ∧
        (keep = false → code.val = previous.val) ∧
        (middle.val_types.val.length ≤ 2 ^ 32 → ∀ item ∈ constants, f.val_types.val.length ≤ item.1.val ∧
          middle.val_types.val[item.1.val]? = some .I64) ∧
        (constants = [] ∨ PeepholeOperandPrefix rewritten) ∧
        (opcode = rewritten ∨ PeepholeOpcodeChange constants rewritten opcode) ∧
        LiteralOrigins before.origins constants) ∨
      (∃ op dst lhs rhs temporary, rewritten = arithmeticInstruction op dst lhs rhs ∧
        opcode = .BoxI64 dst temporary ∧ keep = true) ∨
      (keep = true ∧ FloatDivRecipChunk f middle before.origins rewritten (code.val.drop previous.val.length ++ [opcode]) ∧
        ∃ prefixInst, code.val = previous.val ++ [prefixInst]) := by
    clear ran substituted
    cases rewritten
    case' Prim _ op _ exit =>
      cases op
      case' Cmp comparison => cases comparison <;> cases exit
      case' FloatBox => cases exit
    all_goals
      repeat' first
        | dsimp only at selected
        | (cases Result.ok_injective selected
           refine .inl ⟨[], ?_, ?_, by simp, .inl rfl, ?_, by simp [LiteralOrigins]⟩
           · exact (List.append_nil _).symm
           · intro _
             rfl
           · first | exact .inl rfl | exact .inr ⟨True.intro, rfl⟩ | exact .inr True.intro)
        | (cases Result.ok_injective selected
           obtain ⟨constants, _, emitted, fresh, provenance, _⟩ := combined
           refine .inl ⟨constants, emitted, fun impossible => Bool.noConfusion impossible, fresh,
             .inr True.intro, ?_, provenance⟩
           first | exact .inl rfl | exact .inr True.intro)
        | (change Std.bind _ _ = _ at selected
           rw [bind_eq_ok] at selected
           obtain ⟨value, step, selected⟩ := selected
           first
           | (cases Result.ok_injective step; clear step)
           | rcases value with ⟨raw, nextFn, nextFacts, nextOrigins, nextCode⟩
             first
             | have combined := join_operand_constants extension (integer_operand_constants step)
             | have extension := integer_operand_constants step
             clear step
             cases raw
           | (have fields : ssa.SsaFunction × opt.facts.Facts × ssa.ValId × ssa.ValId × ssa.ValId ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, dst, lhs, rhs, code, origins'⟩
              have mapped := Result.ok_injective selected
              clear selected
              cases mapped
              have selected := step
              clear step)
           | (have fields : ssa.SsaFunction × opt.facts.Facts × ssa.SsaInstr ×
                alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec opt.fold.Origin := value
              clear fields
              rcases value with ⟨fn, fx, instruction, code, origins'⟩
              have mapped := Result.ok_injective selected
              clear selected
              cases mapped
              have selected := step
              clear step)
           | (have fields : ssa.SsaInstr × alloc.vec.Vec ssa.ValId × alloc.vec.Vec opt.fold.Origin × Bool := value
              clear fields
              rcases value with ⟨opcode', aliases', origins', keep'⟩
              cases Result.ok_injective selected
              clear selected
              have selected := step
              clear step)
           | (have fields : ssa.SsaInstr × alloc.vec.Vec ssa.ValId × Bool := value
              clear fields
              rcases value with ⟨opcode', aliases', keep'⟩
              cases Result.ok_injective selected
              clear selected
              have selected := step
              clear step)
           | (have fields : alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.ValId × Option ssa.BlockId := value
              clear fields
              first
              | (have hstrip := floatFromTerm_strip_eq step; clear step)
              | (have hstrip := floatUnbox_strip_eq step; clear step))
           | (have fields : ssa.SsaFunction × opt.facts.Facts × alloc.vec.Vec ssa.ValId × ssa.FloatOp ×
                alloc.vec.Vec ssa.ValId × Option ssa.BlockId × alloc.vec.Vec ssa.SsaInstr ×
                alloc.vec.Vec opt.fold.Origin := value
              clear fields
              have hdiv := floatArith_div_shape step; clear step)
           | (have fields : ssa.SsaInstr := value
              clear fields
              have bound := step
              split at bound <;> cases Result.ok_injective bound <;> clear step)
           | clear step)
        | split at selected
    all_goals
      cases Result.ok_injective selected
      first
      | (obtain ⟨hd, ha, ho | ⟨hsm, hnone⟩⟩ := hstrip
         · rw [hd, ha, ho]
           exact .inl ⟨[], (List.append_nil _).symm, fun _ => rfl, by simp, .inl rfl, .inl rfl, by simp [LiteralOrigins]⟩
         · rw [hd, ha, hnone]
           cases exit with
           | none => cases hsm
           | some _ =>
             exact .inl ⟨[], (List.append_nil _).symm, fun _ => rfl, by simp, .inl rfl, .inr ⟨rfl, rfl, rfl⟩, by simp [LiteralOrigins]⟩)
      | (rcases hdiv with ⟨hfn, hd, hop, ha, hex, hprev⟩ |
            ⟨vi1, vi2, rc, bits, recip, rfl, hdLen, haVal, horig, hrecip, hd, hop, hnargs, hex, hcode, hfresh⟩
         · rw [hd, hop, ha, hex, hprev]
           exact .inl ⟨[], (List.append_nil _).symm, fun _ => rfl, by simp, .inl rfl, .inl rfl, by simp [LiteralOrigins]⟩
         · refine .inr (.inr ⟨rfl, ?_, .ConstFloatBits rc recip, hcode⟩)
           rw [hcode, List.drop_left, hd, hop, hex]
           exact ⟨_, _, _, vi1, vi2, rc, _, bits, recip, rfl, hdLen, haVal, horig, hrecip, hnargs, rfl, hfresh⟩)
      | (right; left
         first
         | exact ⟨.add, _, _, _, _, rfl, rfl, rfl⟩
         | exact ⟨.sub, _, _, _, _, rfl, rfl, rfl⟩
         | exact ⟨.mul, _, _, _, _, rfl, rfl, rfl⟩)
  cases keep
  · cases Result.ok_injective ran
    rcases shape with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, _, impossible⟩ | ⟨impossible, _⟩
    · have empty : chunk = [] := List.append_cancel_left (prepared.symm.trans ((same rfl).trans (List.append_nil _).symm))
      exact (nonempty empty).elim
    · cases impossible
    · cases impossible
  · change Std.bind (alloc.vec.Vec.push code opcode) _ = _ at ran
    rw [bind_eq_ok] at ran
    obtain ⟨emitted, pushed, done⟩ := ran
    cases Result.ok_injective done
    have contents := push_ok _ _ _ pushed
    rcases shape with ⟨constants, codeEq, _, fresh, leading, terminal, provenance⟩ |
        ⟨op, dst, lhs, rhs, temporary, sourceAt, rfl, _⟩ |
        ⟨_, hdivChunk, prefixInst, hcodeEq⟩
    · rw [codeEq, List.append_assoc, prepared] at contents
      exact .inl ⟨constants, opcode, List.append_cancel_left contents, fresh, provenance, rewritten, substituted, leading, terminal⟩
    · have appended : (previous.val ++ chunk).getLast? = some (.BoxI64 dst temporary) := by
        rw [← prepared, push_ok _ _ _ pushed, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      have expected : (previous.val ++ chunk).getLast? = chunk.getLast? := by
        rw [List.getLast?_append]
        cases found : chunk.getLast? with
        | none => exact (nonempty (List.getLast?_eq_none_iff.mp found)).elim
        | some _ => rfl
      exact .inr (.inl ⟨op, dst, lhs, rhs, temporary, substituted.trans (congrArg ok sourceAt), expected.symm.trans appended⟩)
    · have hchunkEq : chunk = [prefixInst, opcode] := by
        rw [hcodeEq, List.append_assoc, prepared] at contents
        exact List.append_cancel_left contents
      rw [hcodeEq, List.drop_left] at hdivChunk
      exact .inr (.inr ⟨rewritten, substituted, hchunkEq ▸ hdivChunk⟩)

theorem peephole_chunk_shape {f after : ssa.SsaFunction} {facts learned : opt.facts.Facts} {fi : Usize}
    {lits : Slice ssa.LitNode} {before final : opt.fold.PeepholeState}
    {instruction : ssa.SsaInstr} {previous output : alloc.vec.Vec ssa.SsaInstr}
    {chunk : List ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lits instruction before previous =
      ok (after, learned, final, output))
    (prepared : output.val = previous.val ++ chunk)
    (nonempty : chunk ≠ []) :
    (∃ (constants : List (ssa.ValId × I64)) (last : ssa.SsaInstr),
      chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [last] ∧
      (opt.ir.instr_subst_uses instruction before.subst.deref = ok last ∨
        PeepholeLiteralOrComparison last ∨
        (∃ d a ex, opt.ir.instr_subst_uses instruction before.subst.deref = ok (.Prim d .FloatUnbox a (some ex)) ∧
          last = .Prim d .FloatUnbox a none) ∨
        (∃ d a ex, opt.ir.instr_subst_uses instruction before.subst.deref = ok (.Prim d .FloatFromTerm a (some ex)) ∧
          last = .Prim d .FloatFromTerm a none))) ∨
    (∃ op dst lhs rhs temporary,
      opt.ir.instr_subst_uses instruction before.subst.deref =
        ok (arithmeticInstruction op dst lhs rhs) ∧ chunk.getLast? = some (.BoxI64 dst temporary)) ∨
    (∃ first, opt.ir.instr_subst_uses instruction before.subst.deref = ok first ∧
      FloatDivRecipChunk f after before.origins first chunk) := by
  rcases peephole_chunk_change ran prepared nonempty with
    ⟨constants, last, shape, _, _, first, atRemap, _, selected⟩ | arith | fdiv
  · refine .inl ⟨constants, last, shape, ?_⟩
    rcases selected with rfl | ch
    · exact .inl atRemap
    · unfold PeepholeOpcodeChange at ch
      split at ch
      · exact .inr (.inl ch.1)
      · exact .inr (.inl ch.1)
      · exact .inr (.inl ch.1)
      · obtain ⟨_, rfl, rfl⟩ := ch
        exact .inr (.inr (.inl ⟨_, _, _, atRemap, rfl⟩))
      · obtain ⟨_, rfl, rfl⟩ := ch
        exact .inr (.inr (.inr ⟨_, _, _, atRemap, rfl⟩))
      · exact .inr (.inl ch)
      · exact .inr (.inl ch)
      · exact .inr (.inl ch)
      · exact .inr (.inl ch)
      · exact ch.elim
  · exact .inr (.inl arith)
  · exact .inr (.inr fdiv)

/-- The only nonconstant prefix of a nonempty production chunk is the
raw arithmetic that precedes its result box. -/
theorem peephole_prefix_kind {f after : ssa.SsaFunction} {facts learned : opt.facts.Facts} {fi : Usize}
    {lits : Slice ssa.LitNode} {before final : opt.fold.PeepholeState}
    {instruction : ssa.SsaInstr} {previous output : alloc.vec.Vec ssa.SsaInstr}
    {chunk : List ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lits instruction before previous =
      ok (after, learned, final, output))
    (prepared : output.val = previous.val ++ chunk)
    (nonempty : chunk ≠ []) :
    (∃ (constants : List (ssa.ValId × I64)) (last : ssa.SsaInstr),
      chunk = constants.map (fun (id, n) => ssa.SsaInstr.ConstSmall id n) ++ [last]) ∨
    (∃ op dst lhs rhs temporary,
      opt.ir.instr_subst_uses instruction before.subst.deref =
        ok (arithmeticInstruction op dst lhs rhs) ∧ chunk.getLast? = some (.BoxI64 dst temporary)) ∨
    (∃ first, opt.ir.instr_subst_uses instruction before.subst.deref = ok first ∧
      FloatDivRecipChunk f after before.origins first chunk) :=
  (peephole_chunk_shape ran prepared nonempty).imp_left
    (fun ⟨constants, last, code, _⟩ => ⟨constants, last, code⟩)

/-- Operand substitution cannot introduce a new source arithmetic opcode. -/
theorem arithmetic_source_of_substitution {aliases : Slice ssa.ValId} {op : I64Op}
    {dst left right : ssa.ValId} {instruction : ssa.SsaInstr}
    (substituted : opt.ir.instr_subst_uses instruction aliases = ok (arithmeticInstruction op dst left right)) :
    ∃ lhs rhs, instruction = arithmeticInstruction op dst lhs rhs := by
  cases instruction <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at substituted
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at substituted
  all_goals
    repeat' first
      | obtain ⟨_, _, substituted⟩ := substituted
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at substituted
        rw [bind_eq_ok] at substituted
    cases op <;> simp only [arithmeticInstruction] at substituted ⊢
  all_goals cases Result.ok_injective substituted
  all_goals exact ⟨_, _, rfl⟩

/-- The production arithmetic expansion has at most four instructions:
up to two operand constants, the arithmetic instruction, and the box. -/
theorem peephole_arithmetic_chunk {op : I64Op} {dst left right temp : ssa.ValId}
    {f middle converted : ssa.SsaFunction} {facts middleFacts convertedFacts : opt.facts.Facts}
    {fi : Usize} {initial firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin}
    {original intermediateCode convertedCode result : alloc.vec.Vec ssa.SsaInstr}
    {lhs rhs : ssa.ValId}
    (leftConversion : PeepholeIntegerOperand f facts fi initial original lhs (some left)
      middle middleFacts firstOrigins intermediateCode)
    (rightConversion : PeepholeIntegerOperand middle middleFacts fi firstOrigins intermediateCode rhs
      (some right) converted convertedFacts secondOrigins convertedCode)
    (emitted : result.val = convertedCode.val ++ [arithmeticInstruction op temp left right, .BoxI64 dst temp]) :
    ∃ code, result.val = original.val ++ code ∧ code.length ≤ 4 := by
  obtain ⟨constants, bounded, code⟩ := peephole_arithmetic_chunk_constants leftConversion rightConversion emitted
  refine ⟨_, code, ?_⟩
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

end BeamcProofs.Opt.FullPassSound.Fold
