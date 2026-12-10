import BeamcProofs.Opt.Extracted.UnrollSimulation

namespace BeamcProofs.Opt.Extracted.UnrollBitGuard

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Spec FullSsa FullMachine
open UnrollCounted UnrollEmission

private theorem readRow {α : Type} {v : alloc.vec.Vec α} {k : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok x) :
    v.val[k.val]? = some x := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

private theorem singleton_values {v : ssa.ValId} {out : Values}
    (run : opt.spec.singleton v = ok out) : out.val = [v] := by
  unfold opt.spec.singleton at run
  have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone
    (alloc.vec.Vec.with_capacity ssa.ValId 1#usize) 1#usize v rfl
  rw [run] at spec
  have empty : (alloc.vec.Vec.with_capacity ssa.ValId 1#usize).val = [] := rfl
  simpa [List.resize, empty] using (WP.spec_ok out).mp spec

private theorem guard_type_blocks {f g : ssa.SsaFunction} {si : ssa.SsaInstr}
    {ty : ssa.ValType}
    (read : (match si with
    | ssa.SsaInstr.ConstSmall _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.ConstAtom _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.ConstNil _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.ConstFloatBits _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.BoxI64 _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.UnboxI64 _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.Add _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.Sub _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.Mul _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.IntDiv _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.IntRem _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.CmpEq _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.CmpLt _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.MakeTuple _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.TupleGet _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.MakeCons _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.ConsHead _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.ConsTail _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.CallDirect _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.CallBif _ _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.CallApply _ _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.Send _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.RecvPeek _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.RecvWait _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.RecvRemove => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.RedsCheck _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.HeapCheck _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.Line _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.ConstLiteral _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.MakeFun _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.CallFun _ _ _ _ => ok (f, ssa.ValType.Bool)
    | ssa.SsaInstr.Prim dsts _ _ _ =>
      do
      let vi ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ssa.ValId) dsts 0#usize
      let i6 ← lift (UScalar.cast .Usize vi)
      let bty1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ssa.ValType) f.val_types i6
      ok (f, bty1)) = ok (g, ty)) : g.blocks = f.blocks := by
  cases si <;> first
  | exact congrArg (fun row : ssa.SsaFunction × ssa.ValType => row.1.blocks)
      (Result.ok_injective read).symm
  | obtain ⟨_, _, read⟩ := (bind_eq_ok _ _ _).mp read
    obtain ⟨_, _, read⟩ := (bind_eq_ok _ _ _).mp read
    obtain ⟨_, _, read⟩ := (bind_eq_ok _ _ _).mp read
    cases Result.ok_injective read
    rfl

/-- The installed bitstring guard enters the group on true and passes the
unchanged parameters to the original loop on false. -/
structure BitstringGroup (before after : ssa.SsaFunction) (c : opt.spec.Counted) where
  base : Usize
  bodyIndex : Usize
  headerId : U32
  bodyId : U32
  originalId : U32
  params : alloc.vec.Vec ssa.ValId
  entryCondition : ssa.ValId
  context : ssa.ValId
  width : U64
  contextRead : params.val[c.bs_ctx.val]? = some context
  widthValue : width.val = 3 * c.bs_step.val + c.bs_bits.val
  guardDsts : Values
  guardArgs : Values
  guardDest : guardDsts.val = [entryCondition]
  guardArg : guardArgs.val = [context]
  headerPrefix : List ssa.SsaInstr
  groupCost : U32
  multipliedCost : c.cost * 4#u32 = ok groupCost
  bodyCode : alloc.vec.Vec ssa.SsaInstr
  backArgs : alloc.vec.Vec ssa.ValId
  installedHeader : ssa.SsaBlock
  installedBody : ssa.SsaBlock
  headerShape : installedHeader =
    { id := headerId, params := params, instrs := installedHeader.instrs,
      term := .Branch entryCondition bodyId (alloc.vec.Vec.new _) originalId params }
  headerCode : installedHeader.instrs.val = headerPrefix ++
    [.Prim guardDsts (.BsEnsureAtLeast width c.bs_unit) guardArgs none]
  headerAt : after.blocks.val[base.val]? = some installedHeader
  bodyAt : after.blocks.val[bodyIndex.val]? = some installedBody
  firstCharge : bodyCode.val.head? = some (.RedsCheck groupCost)
  reductions : ∃ (startFn endFn : ssa.SsaFunction) (hp beforeArgs : Values)
      (red : alloc.vec.Vec Usize) (inputs : alloc.vec.Vec Values)
      (exits : alloc.vec.Vec (Option ssa.BlockId)) (initial packed : Code),
    opt.spec.unroll_one_loop6 startFn hp red params 0#usize beforeArgs inputs exits initial =
      ok (endFn, backArgs, packed) ∧
    ∃ suffix, bodyCode.val = packed.val ++ suffix
  deopt : ∀ (index : Usize), (if c.d = core.num.Usize.MAX then ok core.num.Usize.MAX
      else base + 2#usize) = ok index → index ≠ core.num.Usize.MAX →
    ∃ (groupFn : ssa.SsaFunction) (startMap : alloc.vec.Vec ssa.ValId)
      (copy : DeoptCopy groupFn c startMap index),
      after.blocks.val[index.val]? = some copy.copied
  bodyShape : installedBody =
    { id := bodyId, params := alloc.vec.Vec.new _, instrs := bodyCode, term := .Jump headerId backArgs }
  baseEq : base = before.blocks.len
  nextIndex : base + 1#usize = ok bodyIndex
  headerCast : UScalar.cast .U32 base = headerId
  bodyCast : UScalar.cast .U32 bodyIndex = bodyId
  originalCast : UScalar.cast .U32 c.h = originalId

set_option maxHeartbeats 2000000 in
theorem bitstring_group {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (bitstring : c.bs_ctx ≠ core.num.Usize.MAX)
    (run : opt.spec.unroll_one before c = ok after) :
    Nonempty (BitstringGroup before after c) := by
  have selected : (c.bs_ctx != core.num.Usize.MAX) = true := by simp [bitstring]
  simp only [opt.spec.unroll_one, selected, ite_true] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hp, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨red, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyIndex, nextIndex, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨deoptIndex, deoptIndexRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, params⟩, paramRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, headerMap, _, _⟩, headerRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, offsetsCode, _⟩, offsetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, headerCode, condition⟩, guard, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨_, _, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨⟨_, _⟩, typeRead, guard⟩ := (bind_eq_ok _ _ _).mp guard
  have blocksAtType := guard_type_blocks typeRead
  obtain ⟨⟨test, _⟩, testAlloc, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨destinations, singleDst, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨factor64, factor64Eq, guard⟩ := (bind_eq_ok _ _ _).mp guard
  have factor64Value : factor64 = 4#u64 := by
    have same : (lift (IScalar.hcast .U64 opt.spec.UNROLL_K) : Result U64) = ok 4#u64 := by
      rw [opt.spec.UNROLL_K]
      rfl
    exact Result.ok_injective (factor64Eq.symm.trans same)
  subst factor64
  obtain ⟨three, threeEq, guard⟩ := (bind_eq_ok _ _ _).mp guard
  have threeValue : three = 3#u64 := Result.ok_injective (threeEq.symm.trans (by rfl))
  subst three
  obtain ⟨offset, multiplied, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨width, added, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨context, contextRead, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨arguments, singleArg, guard⟩ := (bind_eq_ok _ _ _).mp guard
  obtain ⟨_, guardPushed, guard⟩ := (bind_eq_ok _ _ _).mp guard
  have widthValue : width.val = 3 * c.bs_step.val + c.bs_bits.val := by
    have product := UScalar.mul_equiv (3#u64) c.bs_step
    have total := UScalar.add_equiv offset c.bs_bits
    have computed : UScalar.mul (3#u64) c.bs_step = ok offset := multiplied
    rw [computed] at product
    rw [added] at total
    rw [total.2.1, product.2.1]
    rfl
  cases Result.ok_injective guard
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨factor, factorEq, run⟩ := (bind_eq_ok _ _ _).mp run
  have factorFour : factor = 4#u32 := by
    have same : (lift (IScalar.hcast .U32 opt.spec.UNROLL_K) : Result U32) = ok 4#u32 := by
      rw [opt.spec.UNROLL_K]
      rfl
    exact Result.ok_injective (factorEq.symm.trans same)
  obtain ⟨cost, costEq, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨charged, chargeEmit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨startFn, beforeArgs, inputs, exits, initial, deferred⟩, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bodyFn, backArgs, packed⟩, reduced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyCode, deferredRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headerId, headerCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨installedParams, paramCopy, run⟩ := (bind_eq_ok _ _ _).mp run
  have paramsEq := Result.ok_injective ((MergeBlocks.clone_vals params).symm.trans paramCopy)
  subst installedParams
  obtain ⟨bodyId, bodyCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨originalId, originalCast, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headerRows, pushedHeader, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bodyId', bodyCast', run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨headerId', headerCast', run⟩ := (bind_eq_ok _ _ _).mp run
  have sameBody := Result.ok_injective (bodyCast.symm.trans bodyCast')
  have sameHeader := Result.ok_injective (headerCast.symm.trans headerCast')
  subst bodyId'
  subst headerId'
  obtain ⟨groupRows, pushedBody, run⟩ := (bind_eq_ok _ _ _).mp run
  let hdr : ssa.SsaBlock := ⟨headerId, params, headerCode,
    .Branch condition bodyId (alloc.vec.Vec.new _) originalId params⟩
  let body : ssa.SsaBlock := ⟨bodyId, alloc.vec.Vec.new _, bodyCode, .Jump headerId backArgs⟩
  have bodyExtends := (copies_extend copied).trans (reduction_extends reduced)
  have blocks : bodyFn.blocks = before.blocks := calc
    _ = _ := bodyExtends.blocks
    _ = _ := push_blocks testAlloc
    _ = _ := blocksAtType
    _ = _ := offset_blocks offsetRun
    _ = _ := header_blocks headerRun
    _ = _ := param_blocks paramRun
  have prefixEq : ∃ tail, bodyCode.val = packed.val ++ tail := by
    cases deferred with
    | none =>
      cases Result.ok_injective deferredRun
      exact ⟨[], by simp⟩
    | some final =>
      exact ⟨[final], push_ok _ _ _ deferredRun⟩
  have codeHead : bodyCode.val.head? = some (.RedsCheck cost) := by
    obtain ⟨rest, together⟩ := bodyExtends.prefixCode
    have chargedCode : charged.val = [.RedsCheck cost] := by
      rw [push_ok _ _ _ chargeEmit]
      rfl
    obtain ⟨_, suffix⟩ := prefixEq
    simp [suffix, together, chargedCode]
  have groups : groupRows.val = before.blocks.val ++ [hdr, body] := by
    change alloc.vec.Vec.push bodyFn.blocks hdr = ok headerRows at pushedHeader
    change alloc.vec.Vec.push headerRows body = ok groupRows at pushedBody
    simp [push_ok _ _ _ pushedBody, push_ok _ _ _ pushedHeader, blocks, List.append_assoc]
  have baseVal : before.blocks.len.val = before.blocks.val.length := rfl
  have bodyPos : bodyIndex.val = before.blocks.val.length + 1 := add1_ok _ _ nextIndex
  have final : after.blocks.val[before.blocks.len.val]? = some hdr ∧
      after.blocks.val[bodyIndex.val]? = some body ∧
      (∀ (index : Usize), (if c.d = core.num.Usize.MAX then ok core.num.Usize.MAX
        else before.blocks.len + 2#usize) = ok index → index ≠ core.num.Usize.MAX →
        ∃ (groupFn : ssa.SsaFunction) (startMap : alloc.vec.Vec ssa.ValId)
      (copy : DeoptCopy groupFn c startMap index),
          after.blocks.val[index.val]? = some copy.copied) := by
    have rows (v : alloc.vec.Vec ssa.SsaBlock) (extra : List ssa.SsaBlock)
        (layout : v.val = before.blocks.val ++ [hdr, body] ++ extra)
        (preserved : ∀ j, before.blocks.len.val ≤ j → after.blocks.val[j]? = v.val[j]?) :
        after.blocks.val[before.blocks.len.val]? = some hdr ∧
        after.blocks.val[bodyIndex.val]? = some body := by
      constructor
      · rw [preserved _ (Nat.le_refl _), layout, List.append_assoc, List.getElem?_append_right]
        · simp
        · rfl
      · rw [preserved _ (by rw [bodyPos, baseVal]; omega), bodyPos, layout, List.append_assoc,
          List.getElem?_append_right (by omega)]
        simp
    split at run
    · rename_i hasDeopt
      obtain ⟨dm, copiedMap, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨original, originalRow, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨originalCopy, originalCloned, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨deoptFn, mapping, code⟩, deoptCode, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨termCopy, clonedTerm, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨term, termCode, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨id, deoptCast, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨deoptRows, pushedDeopt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, retarget, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have originalBlocks := deopt_blocks (by exact deoptCode)
      have keep := retarget_restricted (by exact retarget)
      let deoptRow : ssa.SsaBlock := ⟨id, alloc.vec.Vec.new _, code, term⟩
      have installed : deoptRows.val = before.blocks.val ++ [hdr, body] ++ [deoptRow] := by
        rw [push_ok _ _ _ pushedDeopt, originalBlocks]
        exact congrArg (· ++ [deoptRow]) groups
      obtain ⟨hrow, brow⟩ := rows _ _ installed (fun j lower => keep j (.inl lower))
      refine ⟨hrow, brow, ?_⟩
      intro index indexRun present
      have same := Result.ok_injective (deoptIndexRun.symm.trans indexRun)
      subst index
      have deoptPos : deoptIndex.val = before.blocks.val.length + 2 := by
        split at deoptIndexRun
        · exact (present (Result.ok_injective deoptIndexRun).symm).elim
        · have value := UScalar.add_equiv before.blocks.len 2#usize
          rw [deoptIndexRun] at value
          exact value.2.1
      have originalSame := Result.ok_injective ((MergeBlocks.clone_block original).symm.trans originalCloned)
      subst originalCopy
      have termEq := Result.ok_injective ((MergeBlocks.clone_term original.term).symm.trans clonedTerm)
      subst termCopy
      have mapSame := Result.ok_injective ((MergeBlocks.clone_vals headerMap).symm.trans copiedMap)
      subst dm
      refine ⟨_, headerMap, ⟨original, mapping, deoptFn, deoptRow, readRow originalRow,
        deoptCode, termCode, (Result.ok_injective (by simpa only [lift] using deoptCast)).symm,
        rfl⟩, ?_⟩
      rw [keep _ (.inl (by rw [deoptPos, baseVal]; omega)), deoptPos, installed, List.append_assoc,
        List.getElem?_append_right (by omega)]
      simp
    · rename_i noDeopt
      obtain ⟨_, retarget, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have keep := retarget_restricted (by exact retarget)
      have h := rows groupRows [] (by simpa using groups) (fun j lower => keep j (.inl lower))
      refine ⟨h.1, h.2, ?_⟩
      intro index indexRun present
      have same := Result.ok_injective (deoptIndexRun.symm.trans indexRun)
      subst index
      exact (present (UScalar.eq_of_val_eq (by simpa using noDeopt))).elim
  refine ⟨{
    base := before.blocks.len
    bodyIndex := bodyIndex
    headerId := headerId
    bodyId := bodyId
    originalId := originalId
    params := params
    entryCondition := condition
    context := context
    width := width
    contextRead := readRow contextRead
    widthValue := widthValue
    guardDsts := destinations
    guardArgs := arguments
    guardDest := singleton_values singleDst
    guardArg := singleton_values singleArg
    headerPrefix := offsetsCode.val
    groupCost := cost
    multipliedCost := factorFour ▸ costEq
    bodyCode := bodyCode
    backArgs := backArgs
    installedHeader := hdr
    installedBody := body
    headerAt := final.1
    bodyAt := final.2.1
    firstCharge := codeHead
    reductions := ⟨startFn, bodyFn, hp, beforeArgs, red, inputs, exits, initial, packed, reduced, prefixEq⟩
    deopt := final.2.2
    headerShape := rfl
    bodyShape := rfl
    baseEq := rfl
    nextIndex := nextIndex
    headerCast := Result.ok_injective (by simpa only [lift] using headerCast)
    bodyCast := Result.ok_injective (by simpa only [lift] using bodyCast)
    originalCast := Result.ok_injective (by simpa only [lift] using originalCast)
    headerCode := ?_ }⟩
  change headerCode.val = _
  exact push_ok _ _ _ guardPushed

/-- Each of the four original tests sees the same unit alignment as the
group test. The amount still needed by each test is strictly local to it. -/
theorem scalar_guard {remaining width stride unit : Nat}
    (divides : unit ∣ stride) (enough : 3 * stride + width ≤ remaining)
    (aligned : (remaining - (3 * stride + width)) % unit = 0)
    (i : Nat) (within : i < 4) :
    width ≤ remaining - i * stride ∧ ((remaining - i * stride) - width) % unit = 0 := by
  have partition : i * stride + (3 - i) * stride = 3 * stride := by
    rw [← Nat.add_mul, show i + (3 - i) = 3 by omega]
  have left : (remaining - i * stride) - width =
      remaining - (3 * stride + width) + (3 - i) * stride := by omega
  have extra : unit ∣ (3 - i) * stride := dvd_mul_of_dvd_right divides _
  refine ⟨by omega, ?_⟩
  rw [left, Nat.add_mod, aligned, Nat.mod_eq_zero_of_dvd extra]
  simp

/-- The final instruction of the actual appended header supplies this
condition and leaves both process and cursor unchanged. -/
theorem runtime_guard {World : Type} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address : Nat} {ctx : MatchCtx}
    (boxed : Bool) (live : process.heap[address]? = some ctx) :
    Prim.eval runtime caller process (.bsEnsureAtLeast group.width.val c.bs_unit.val boxed)
      [.matchCtx address] =
    .values [FullVal.ofBool boxed (decide (3 * c.bs_step.val + c.bs_bits.val ≤ ctx.remaining) &&
      ((ctx.remaining - (3 * c.bs_step.val + c.bs_bits.val)) % max 1 c.bs_unit.val == 0))] process := by
  rw [Prim.eval_bsEnsureAtLeast runtime caller boxed live, group.widthValue]
  cases boxed <;> rfl

/-- The actual last guard instruction writes the branch value in FullSsa. -/
theorem runtime_guard_step {World : Type} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (runtime : Runtime World) (program : Program)
    (s : State World) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {address : Nat} {ctx : MatchCtx}
    (code : CoreToFullSsa.codeAt program s =
      (after.blocks.val[group.base.val]?).bind fun block =>
        block.instrs.val.getLast?.bind fun i => CoreToFullSsa.instr after base entry i link)
    (read : (CoreToFullSsa.operand entry group.context).read s.frame.regs = some (.matchCtx address))
    (live : s.process.heap[address]? = some ctx) :
    let passed := decide (3 * c.bs_step.val + c.bs_bits.val ≤ ctx.remaining) &&
      ((ctx.remaining - (3 * c.bs_step.val + c.bs_bits.val)) % max 1 c.bs_unit.val == 0)
    step runtime program s =
      .next [] (s.advance.withRegs
        (s.frame.regs.write (CoreToFullSsa.slot entry group.entryCondition)
          (FullVal.ofBool (CoreToFullSsa.boxedFor after [group.entryCondition]) passed))) := by
  apply UnrollSimulation.primitive_step runtime program (args := [.matchCtx address])
  · rw [code, group.headerAt, Option.bind_some, group.headerCode, List.getLast?_append]
    simpa using CoreToFullSsa.instr_bsEnsureAtLeast_bool (base := base) (entry := entry)
      (link := link) (bits := group.width) (unit := c.bs_unit) group.guardDest group.guardArg
  · simp [read]
  · exact runtime_guard group runtime s.currentModule _ live

/-- When the grouped check succeeds, any actual scalar cursor at its
corresponding position and on the same bitstring passes the scalar test. -/
theorem runtime_scalar_guard {World : Type} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (runtime : Runtime World) (caller : Nat)
    {start current : Process World} {address : Nat} {initial ctx : MatchCtx}
    (stride : max 1 c.bs_unit.val ∣ c.bs_step.val)
    (initialLive : start.heap[address]? = some initial)
    (currentLive : current.heap[address]? = some ctx) (i : Nat) (iteration : i < 4)
    (slice : ctx.slice = initial.slice) (position : ctx.position = initial.position + i * c.bs_step.val)
    (fast : Prim.eval runtime caller start (.bsEnsureAtLeast group.width.val c.bs_unit.val false)
      [.matchCtx address] = .values [.bool true] start) :
    Prim.eval runtime caller current (.bsEnsureAtLeast c.bs_bits.val c.bs_unit.val false)
      [.matchCtx address] = .values [.bool true] current := by
  have valid := (runtime_guard group runtime caller false initialLive).symm.trans fast
  have condition : (decide (3 * c.bs_step.val + c.bs_bits.val ≤ initial.remaining) &&
      ((initial.remaining - (3 * c.bs_step.val + c.bs_bits.val)) % max 1 c.bs_unit.val == 0)) =
      true := by simpa only [FullVal.ofBool_raw, PrimOutcome.values.injEq, List.cons.injEq, FullVal.bool.injEq,
        and_true] using valid
  have ⟨enough, aligned⟩ := Bool.and_eq_true_iff.mp condition
  have ⟨room, congruent⟩ := scalar_guard stride (of_decide_eq_true enough)
    (beq_iff_eq.mp aligned) i iteration
  have remaining : ctx.remaining = initial.remaining - i * c.bs_step.val := by
    simp [MatchCtx.remaining, slice, position, Nat.sub_sub]
  rw [Prim.eval_bsEnsureAtLeast runtime caller false currentLive, remaining]
  simp [room, congruent]

/-- The appended branch sends a false guard directly to the scalar header.
The edge translator implements the parallel parameter transfer on that arm. -/
theorem runtime_branch {World : Type} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (runtime : Runtime World) (program : Program)
    (s : State World) (base : Nat) (entry : List ssa.ValId) (resolve : ssa.FuncId → Option Nat)
    (link : CoreToFullSsa.Link) {fast scalar : Edge} {passed : Bool}
    (fastEdge : CoreToFullSsa.edge after base entry group.bodyId [] = some fast)
    (scalarEdge : CoreToFullSsa.edge after base entry group.originalId group.params.val = some scalar)
    (condition : (CoreToFullSsa.operand entry group.entryCondition).read s.frame.regs =
      some (.bool passed)) :
    ∃ control, CoreToFullSsa.term after base entry resolve group.installedHeader.term link = some control ∧
      execTerm runtime program s control = execEdge runtime s (if passed then fast else scalar) := by
  refine ⟨.condBr (CoreToFullSsa.operand entry group.entryCondition) fast scalar, ?_, ?_⟩
  · rw [group.headerShape]
    simp [CoreToFullSsa.term, fastEdge, scalarEdge]
  · simp [execTerm, condition]

/-- Cloning the rewind using the saved group-start position restores the
whole match context, regardless of the number of successful body reads. -/
theorem rewind_group_context {initial current : MatchCtx}
    (slice : current.slice = initial.slice) (valid : initial.position ≤ initial.slice.bits.length) :
    current.seek initial.position = some initial := by
  cases initial
  cases current
  change _ = _ at slice
  subst_vars
  simp [MatchCtx.seek, valid]

/-- A successful copied integer read uses the original bit slice and
advances the cursor by precisely its segment width. -/
theorem integer_read {World : Type} (runtime : Runtime World) (caller : Nat)
    {process : Process World} {address unit width : Nat} {initial next : MatchCtx}
    {size : FullVal} {endian : Endian} {signed : Bool} {part : BitSlice}
    (live : process.heap[address]? = some initial)
    (sizeWidth : segmentWidth size unit = some width)
    (take : initial.take width = some (part, next)) :
    Prim.eval runtime caller process (.bsGetInteger unit endian signed) [.matchCtx address, size] =
      .values [.int (part.integer endian signed)] {process with heap := process.heap.set! address next} ∧
      next.remaining = initial.remaining - width ∧ next.slice = initial.slice := by
  obtain ⟨advance, slice⟩ := MatchCtx.take_position take
  refine ⟨?_, ?_, slice⟩
  · change (match process.heap[address]?.map (address, ·) with
      | some (a, ctx) => match (segmentWidth size unit).bind ctx.take with
        | some (part, rest) => PrimOutcome.values [.int (part.integer endian signed)]
            {process with heap := process.heap.set! a rest}
        | none => PrimOutcome.failed _ process
      | none => PrimOutcome.failed _ process) = _
    simp only [live, Option.map_some, sizeWidth, Option.bind_some, take]
  · simp [MatchCtx.remaining, advance, slice, Nat.sub_sub]

/-- A witnessed read from an actual unrolled SSA row runs the existing
integer primitive at its linked PC, writes the decoded value, and preserves
the backing bit slice. -/
theorem integer_read_step {World : Type} {runtime : Runtime World} {program : Program}
    {f : ssa.SsaFunction} {base row column : Nat} {block : ssa.SsaBlock}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} (s : State World)
    {dsts args : Values} {flags : U32} {dst context size : ssa.ValId}
    {address width : Nat} {initial next : MatchCtx} {sizeValue : FullVal} {part : BitSlice}
    (blockAt : f.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.Prim dsts (.BsGet .Integer 1#u32 flags) args none))
    (placed : CoreToFullSsa.codeAt program s = (f.blocks.val[row]?).bind fun b =>
      b.instrs.val[column]?.bind fun instruction => CoreToFullSsa.unrollInstr f base entry instruction link)
    (one : dsts.val = [dst]) (two : args.val = [context, size])
    (ctxRead : (CoreToFullSsa.operand entry context).read s.frame.regs = some (.matchCtx address))
    (sizeRead : (CoreToFullSsa.operand entry size).read s.frame.regs = some sizeValue)
    (live : s.process.heap[address]? = some initial)
    (sizeWidth : segmentWidth sizeValue 1 = some width)
    (take : initial.take width = some (part, next)) :
    let endian := if flags.val.testBit 1 || flags.val.testBit 4 then Endian.little else Endian.big
    let value := FullVal.int (part.integer endian (flags.val.testBit 2))
    let advanced := s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot entry dst) value)
    step runtime program s =
      .next [] { advanced with process := { s.process with heap := s.process.heap.set! address next } } ∧
      next.remaining = initial.remaining - width ∧ next.slice = initial.slice := by
  rw [blockAt, Option.bind_some, instructionAt, Option.bind_some,
    CoreToFullSsa.unrollInstr_integer_read one two] at placed
  obtain ⟨evaluated, remaining, slice⟩ :=
    integer_read runtime s.currentModule (endian := if flags.val.testBit 1 || flags.val.testBit 4
      then .little else .big) (signed := flags.val.testBit 2) live sizeWidth take
  change Prim.eval runtime s.currentModule s.process (CoreToFullSsa.unrollIntegerRead flags)
    [.matchCtx address, sizeValue] = _ at evaluated
  refine ⟨?_, remaining, slice⟩
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some b => exec runtime program s b) = _
  simp [placed, exec, execPrim, ctxRead, sizeRead, evaluated,
    bindResults, State.withRegs, State.advance, State.atPc]

/-- Restore the saved position using the existing FullSsa primitive. It
writes only the original context address. -/
theorem rewind_step {World : Type} {runtime : Runtime World} {program : Program}
    (s : State World) {ctxOperand saved : Operand} {failure : Option Nat}
    {address : Nat} {initial current : MatchCtx}
    (code : CoreToFullSsa.codeAt program s = some (.prim ⟨.bsSetPosition, [ctxOperand, saved], [], failure⟩))
    (ctxRead : ctxOperand.read s.frame.regs = some (.matchCtx address))
    (savedRead : saved.read s.frame.regs = some (.int initial.position))
    (live : s.process.heap[address]? = some current)
    (slice : current.slice = initial.slice)
    (valid : initial.position ≤ initial.slice.bits.length) :
    step runtime program s =
      .next [] { s.advance with process := { s.process with heap := s.process.heap.set! address initial } } := by
  have seek := rewind_group_context slice valid
  have evaluated : Prim.eval runtime s.currentModule s.process .bsSetPosition
      [.matchCtx address, .int initial.position] =
      .values [] { s.process with heap := s.process.heap.set! address initial } := by
    change (match s.process.heap[address]?.map (address, ·) with
      | some (a, ctx) =>
        if (initial.position : Int) < 0 then
          PrimOutcome.failed _ s.process
        else
          match ctx.seek (initial.position : Int).toNat with
          | some rest => PrimOutcome.values [] {s.process with heap := s.process.heap.set! a rest}
          | none => PrimOutcome.failed _ s.process
      | none => PrimOutcome.failed _ s.process) = _
    simp [live, seek]
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some b => exec runtime program s b) = _
  simp [code, exec, execPrim, ctxRead, savedRead, evaluated, bindResults, State.withRegs, State.advance, State.atPc]

end BeamcProofs.Opt.Extracted.UnrollBitGuard
