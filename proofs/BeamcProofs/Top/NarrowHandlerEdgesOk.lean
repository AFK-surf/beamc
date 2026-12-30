import BeamcProofs.Top.NarrowHandlerOk
import BeamcProofs.Top.NarrowHandlerEdge

/-!
# Handler-edge preservation across compaction (`NarrowHandlerEdgesOk`)

Defines `RawTryEdgeOk` (the syntactic pre-compaction invariant on `emitted.blocks`: every
exception edge points to an empty `try` trampoline jumping to a `GetException`-headed landing
block) and proves `compact_handler_edges`: if `compact_and_mark_loops_core source = ok (.Ok out)`
and `source` satisfies `RawTryEdgeOk`, then every exception edge surviving in `out` satisfies
`NarrowHandlerEdge.HandlerEdgesOk`.
-/

namespace BeamcProofs.Top.NarrowHandlerEdgesOk

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank compactId rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftLayout (compact_and_mark_loop_layout)
open BeamcProofs.Opt.Extracted.LiftReachability (Reachable Successor)
open BeamcProofs.Ssa (marked slot slot_of_lt none_val)
open BeamcProofs.Top.NarrowHandlerOk (remap_instrs_nil remap_instrs_get_exception_head
  handlerAt_compacted_try_trampoline)

open BeamcProofs.Top.NarrowHandlerEdge (IsTryEdgeInstr)

/-- Pre-compaction invariant on `source.blocks`: every exception edge `raw` carried by a
`try`-edge instruction in a block points to an empty `try` trampoline whose target block `dst`
starts directly with `.Prim d .GetException (Vec.new ValId) none`, and is a verifier successor
of `k`. -/
def RawTryEdgeOk (source : alloc.vec.Vec ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), source.val[k]? = some blk →
    Reachable source k →
    ∀ ins ∈ blk.instrs.val, ∀ raw : ssa.BlockId,
      IsTryEdgeInstr ins →
      ssa.verify.instr_edge ins = ok (some raw) →
      ∃ (tramp land : ssa.SsaBlock) (dst : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId)
        (d : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr),
        Successor source k raw.val ∧
        source.val[raw.val]? = some tramp ∧
        tramp.params.val = [] ∧
        tramp.instrs.val = [] ∧
        tramp.term = .Jump dst args ∧
        source.val[dst.val]? = some land ∧
        land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest

/-- An empty block whose terminator is `.Jump dst args` has `dst` as a verifier successor. -/
private theorem jump_successor {blocks : alloc.vec.Vec ssa.SsaBlock} {k : Nat}
    {blk : ssa.SsaBlock} {dst : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atK : blocks.val[k]? = some blk)
    (empty : blk.instrs.val = [])
    (term : blk.term = .Jump dst args) :
    Successor blocks k dst.val := by
  have push1 : ∀ {α : Type} (x : α), ∃ v : alloc.vec.Vec α,
      alloc.vec.Vec.push (alloc.vec.Vec.new α) x = ok v ∧ v.val = [x] := by
    intro α x
    obtain ⟨v, hv, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec (alloc.vec.Vec.new α) x (by simp [alloc.vec.Vec.new]; scalar_tac))
    exact ⟨v, hv, by simpa [alloc.vec.Vec.new] using hval⟩
  obtain ⟨ts, tsPush, tsVal⟩ := push1 (dst, alloc.vec.Vec.len args)
  obtain ⟨out, outPush, outVal⟩ := push1 dst
  have loop0 : ssa.verify.block_succs_loop0 blk (alloc.vec.Vec.new U32) 0#usize =
      ok (blk.term, alloc.vec.Vec.new U32) := by
    unfold ssa.verify.block_succs_loop0
    rw [loop]
    simp [ssa.verify.block_succs_loop0.body, empty]
  have loop1 : ssa.verify.block_succs_loop1 (alloc.vec.Vec.new U32) 0#usize ts = ok out := by
    have hlt0 : (0#usize : Usize) < alloc.vec.Vec.len ts := by
      change (0#usize : Usize).val < ts.val.length; rw [tsVal]; simp
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (ssa.BlockId × Usize)) ts 0#usize =
        ok (dst, alloc.vec.Vec.len args) := by
      obtain ⟨x, hx, hxEq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
        (alloc.vec.Vec.index_usize_spec ts 0#usize (by simp [tsVal]))
      have : x = (dst, alloc.vec.Vec.len args) := by simpa [tsVal] using hxEq
      exact this ▸ hx
    have hadd0 : (0#usize : Usize) + 1#usize = ok 1#usize := by
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
        (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      have hzv1 : z.val = (1#usize : Usize).val := by simpa using hzv
      exact (UScalar.eq_of_val_eq hzv1) ▸ hz
    have hge1 : ¬ ((1#usize : Usize) < alloc.vec.Vec.len ts) := by
      change ¬ ((1#usize : Usize).val < ts.val.length); rw [tsVal]; simp
    have hstep : ssa.verify.block_succs_loop1.body ts (alloc.vec.Vec.new U32) 0#usize =
        ok (ControlFlow.cont (out, 1#usize)) := by
      simp only [ssa.verify.block_succs_loop1.body, ite_eq_left hlt0, hidx, bind_ok]
      change (do
        let out1 ← (alloc.vec.Vec.new U32).push dst
        let k1 ← (0#usize : Usize) + 1#usize
        ok (ControlFlow.cont (out1, k1))) = ok (ControlFlow.cont (out, 1#usize))
      rw [outPush, bind_ok, hadd0, bind_ok]
    unfold ssa.verify.block_succs_loop1
    rw [loop]
    simp only [hstep, bind_ok]
    rw [loop]
    simp [ssa.verify.block_succs_loop1.body, tsVal]
  refine ⟨blk, out, dst, atK, ?_, by simp [outVal], rfl⟩
  unfold ssa.verify.block_succs
  rw [loop0, bind_ok]
  change (do
      let ts ← ssa.verify.term_succs blk.term (alloc.vec.Vec.new (ssa.BlockId × Usize))
      ssa.verify.block_succs_loop1 (alloc.vec.Vec.new U32) 0#usize ts) = ok out
  rw [term]
  simp only [ssa.verify.term_succs, tsPush, bind_ok]
  exact loop1

private theorem isTryEdgeInstr_prim_edge {d : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {args : alloc.vec.Vec ssa.ValId} {e1 e2 : Option ssa.BlockId}
    (h : IsTryEdgeInstr (.Prim d op args e1)) : IsTryEdgeInstr (.Prim d op args e2) := by
  cases op <;> simpa [IsTryEdgeInstr] using h

/-- Every exception edge produced by `set_instr_edge ins ids = ok ins'` comes from an original
exception edge `raw` of `ins` with `ids[raw] = some new`. -/
theorem set_instr_edge_origin {ins ins' : ssa.SsaInstr} {ids : Slice U32} {new : ssa.BlockId}
    (run : ssa.verify.set_instr_edge ins ids = ok ins')
    (edge : ssa.verify.instr_edge ins' = ok (some new)) :
    ∃ raw : ssa.BlockId,
      ssa.verify.instr_edge ins = ok (some raw) ∧
      ids.val[raw.val]? = some new ∧
      (IsTryEdgeInstr ins' → IsTryEdgeInstr ins) := by
  cases ins <;>
    try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run
         simp [ssa.verify.instr_edge] at edge)
  case UnboxI64 _ _ raw | IntDiv _ _ _ raw | IntRem _ _ _ raw =>
    simp only [ssa.verify.set_instr_edge] at run
    obtain ⟨m, hm, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i1, hi1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hi, hmv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hi1
    obtain rfl := Result.ok_injective run
    simp only [ssa.verify.instr_edge, Result.ok.injEq, Option.some.injEq] at edge
    have hcast : m.val = raw.val := by
      have := Result.ok_injective hm
      rw [← this, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    subst edge
    refine ⟨raw, rfl, ?_, id⟩
    rw [← hcast, List.getElem?_eq_getElem hi, ← hmv]
  case Prim _ _ _ exc | CallDirect _ _ _ exc | CallBif _ _ _ _ exc
    | CallApply _ _ _ _ exc | CallFun _ _ _ exc | Add _ _ _ exc
    | Sub _ _ _ exc | Mul _ _ _ exc | RecvWait _ exc =>
    cases exc with
    | none =>
      simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run
      simp [ssa.verify.instr_edge] at edge
    | some raw =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain ⟨m, hm, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨i1, hi1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨hi, hmv⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hi1
      obtain rfl := Result.ok_injective run
      simp only [ssa.verify.instr_edge, Result.ok.injEq, Option.some.injEq] at edge
      have hcast : m.val = raw.val := by
        have := Result.ok_injective hm
        rw [← this, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      subst edge
      refine ⟨raw, rfl, ?_, by first | exact id | exact isTryEdgeInstr_prim_edge⟩
      rw [← hcast, List.getElem?_eq_getElem hi, ← hmv]

/-- Every instruction in `compact_and_mark_loops_core_loop1_loop0` output with an exception edge
came from an instruction in the input list with an original exception edge mapped by `ids`. -/
theorem remap_instrs_edge_origin {ids : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 ids instrs 0#usize = ok result) :
    ∀ ins' ∈ result.val, ∀ new : ssa.BlockId,
      ssa.verify.instr_edge ins' = ok (some new) →
      ∃ ins ∈ instrs.val, ∃ raw : ssa.BlockId,
        ssa.verify.instr_edge ins = ok (some raw) ∧
        ids.val[raw.val]? = some new ∧
        (IsTryEdgeInstr ins' → IsTryEdgeInstr ins) := by
  let P (x : alloc.vec.Vec ssa.SsaInstr × Usize) : Prop :=
    x.1.val.length = instrs.val.length ∧
    (∀ i, x.2.val ≤ i → x.1.val[i]? = instrs.val[i]?) ∧
    (∀ i, i < x.2.val → ∀ ins', x.1.val[i]? = some ins' → ∀ new : ssa.BlockId,
      ssa.verify.instr_edge ins' = ok (some new) →
      ∃ ins, instrs.val[i]? = some ins ∧ ∃ raw : ssa.BlockId,
        ssa.verify.instr_edge ins = ok (some raw) ∧ ids.val[raw.val]? = some new ∧
        (IsTryEdgeInstr ins' → IsTryEdgeInstr ins))
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine loop_success _ P
    (fun out => ∀ ins' ∈ out.val, ∀ new : ssa.BlockId,
      ssa.verify.instr_edge ins' = ok (some new) →
      ∃ ins ∈ instrs.val, ∃ raw : ssa.BlockId,
        ssa.verify.instr_edge ins = ok (some raw) ∧ ids.val[raw.val]? = some new ∧
        (IsTryEdgeInstr ins' → IsTryEdgeInstr ins))
    ?_ ?_ _ _ ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ run
  · rintro ⟨cur, j⟩ next ⟨hlen, htail, hhead⟩ step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, siEq, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, hj1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have hj1v : j1.val = j.val + 1 := add1_ok j j1 hj1
      have hsiOrig : instrs.val[j.val]? = some si := by
        rw [← htail j.val (le_refl _), List.getElem?_eq_getElem inside, ← siEq]
      refine ⟨?_, ?_, ?_⟩
      · change (cur.set j si').val.length = instrs.val.length
        rw [alloc.vec.Vec.set_val_eq, List.length_set, hlen]
      · intro i hi
        change (cur.set j si').val[i]? = instrs.val[i]?
        have hltji : j.val < i := by rw [hj1v] at hi; omega
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Nat.ne_of_lt hltji)]
        exact htail i (Nat.le_of_lt hltji)
      · intro i hi ins' atI new hedge
        change (cur.set j si').val[i]? = some ins' at atI
        rw [alloc.vec.Vec.set_val_eq] at atI
        by_cases heq : i = j.val
        · subst heq
          rw [List.getElem?_set_self inside] at atI
          obtain rfl := Option.some.inj atI
          obtain ⟨raw, hraw, hid, htry⟩ := set_instr_edge_origin edgeRun hedge
          exact ⟨si, hsiOrig, raw, hraw, by simpa [deref_val] using hid, htry⟩
        · have hne : j.val ≠ i := Ne.symm heq
          rw [List.getElem?_set_ne hne] at atI
          have hlt : i < j.val := by rw [hj1v] at hi; omega
          exact hhead i hlt ins' atI new hedge
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final ⟨_, _, hhead⟩ step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro ins' hmem new hedge
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
      have ilt : i < final.val.length := (List.getElem?_eq_some_iff.mp hi).1
      have hjge : final.val.length ≤ j.val := by
        have hnot : ¬ (j.val < final.val.length) := by
          intro hlt
          exact hge (by change j.val < (alloc.vec.Vec.len final).val; rw [alloc.vec.Vec.len_val]; exact hlt)
        omega
      obtain ⟨ins, hAt, raw, hraw, hid, htry⟩ := hhead i (Nat.lt_of_lt_of_le ilt hjge) ins' hi new hedge
      exact ⟨ins, List.mem_of_getElem? hAt, raw, hraw, hid, htry⟩

/-- `headerInstructions` inserts only `RedsCheck`, which carries no exception edge. -/
theorem edge_of_headerInstructions {flag : Bool} {instrs : List ssa.SsaInstr}
    {ins : ssa.SsaInstr} {e : ssa.BlockId}
    (hmem : ins ∈ headerInstructions flag instrs)
    (hedge : ssa.verify.instr_edge ins = ok (some e)) :
    ins ∈ instrs := by
  unfold headerInstructions at hmem
  split at hmem
  · split at hmem
    · exact hmem
    · rcases List.mem_cons.mp hmem with rfl | rest
      · simp [ssa.verify.instr_edge] at hedge
      · exact rest
  · exact hmem

/-- `compact_and_mark_loops_core` turns `RawTryEdgeOk` into `NarrowHandlerEdge.HandlerEdgesOk`. -/
theorem compact_handler_edges {f : ssa.SsaFunction} {source : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok f.blocks))
    (rawOk : RawTryEdgeOk source) :
    NarrowHandlerEdge.HandlerEdgesOk f := by
  obtain ⟨visited, ids, count, beforeHeaders, headers, size, _, markedIff, number, layout, _, marks⟩ :=
    compact_and_mark_loop_layout fits run
  obtain ⟨idsLength, _, idsCompact⟩ := compact_ids_rank number
  rw [deref_val] at idsLength idsCompact
  have idsIff : ∀ i, i < source.val.length →
      ((∃ id, ids.val[i]? = some id ∧ id ≠ ssa.verify.NONE) ↔ Reachable source i) := by
    intro i hi
    have hvi : i < visited.val.length := by rw [size]; exact hi
    have hc := idsCompact i hvi
    rw [← markedIff i]
    unfold marked slot
    rw [List.getElem?_eq_getElem hvi]
    by_cases hne : visited.val[i]'hvi = ssa.verify.NONE
    · simp only [compactId, List.getElem?_eq_getElem hvi, hne, ↓reduceIte] at hc
      obtain ⟨id, hid, hval⟩ : ∃ id, ids.val[i]? = some id ∧ id.val = ssa.verify.NONE.val := by
        cases h : ids.val[i]? with
        | none => simp [h] at hc
        | some id => simp [h] at hc; exact ⟨id, rfl, hc⟩
      constructor
      · rintro ⟨id', h', hne'⟩
        rw [hid] at h'; obtain rfl := Option.some.inj h'
        exact absurd (UScalar.eq_of_val_eq hval) hne'
      · intro h; simp [Option.getD, hne] at h
    · simp only [compactId, List.getElem?_eq_getElem hvi, hne, ↓reduceIte] at hc
      obtain ⟨id, hid, hval⟩ : ∃ id, ids.val[i]? = some id ∧ id.val = reachableRank visited.val i := by
        cases h : ids.val[i]? with
        | none => simp [h] at hc
        | some id =>
          simp only [h, Option.map_some, Option.some.injEq] at hc
          rw [ite_eq_right hne] at hc
          exact ⟨id, rfl, hc⟩
      have idNe : id ≠ ssa.verify.NONE := by
        intro heq
        have hlt : reachableRank visited.val i < visited.val.length := by
          have : (visited.val.take i).length = i := List.length_take_of_le (Nat.le_of_lt hvi)
          have hle := List.length_filter_le (p := fun x => x != ssa.verify.NONE) (l := visited.val.take i)
          unfold reachableRank; omega
        have := congrArg UScalar.val heq
        rw [hval] at this; omega
      exact ⟨fun _ => by simp [Option.getD, hne], fun _ => ⟨id, hid, idNe⟩⟩
  have idsRank : ∀ i, i < source.val.length → ∀ id, ids.val[i]? = some id → id ≠ ssa.verify.NONE →
      id.val = reachableRank visited.val i := by
    intro i hi id hid hne
    have hvi : i < visited.val.length := by rw [size]; exact hi
    have hc := idsCompact i hvi
    rw [hid] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    unfold compactId at hc
    rw [List.getElem?_eq_getElem hvi] at hc
    simp only [Option.some.injEq] at hc
    by_cases hv : visited.val[i]'hvi = ssa.verify.NONE
    · rw [ite_eq_left hv] at hc
      exact absurd (UScalar.eq_of_val_eq hc) hne
    · rw [ite_eq_right hv] at hc; exact hc
  intro blk hblk ins hins e htry hedge
  obtain ⟨r, atR⟩ := List.getElem?_of_mem hblk
  have rInside := (List.getElem?_eq_some_iff.mp atR).1
  have beforeInside : r < beforeHeaders.val.length := by rw [← marks.1]; exact rInside
  have rankEq : ∀ n, n ≤ source.val.length →
      reachableRank ids.val n = reachableRank visited.val n := by
    intro n hn
    induction n with
    | zero => simp [reachableRank]
    | succ m ih =>
      have hm : m < source.val.length := by omega
      have hmi : m < ids.val.length := by rw [idsLength, size]; exact hm
      have hmv : m < visited.val.length := by rw [size]; exact hm
      rw [BeamcProofs.Opt.Extracted.LiftNumbering.rank_step ids.val m hmi,
          BeamcProofs.Opt.Extracted.LiftNumbering.rank_step visited.val m hmv,
          ih (Nat.le_of_lt hm)]
      have hc := idsCompact m hmv
      rw [List.getElem?_eq_getElem hmi] at hc
      simp only [Option.map_some, Option.some.injEq] at hc
      unfold compactId at hc
      rw [List.getElem?_eq_getElem hmv] at hc
      simp only [Option.some.injEq] at hc
      by_cases hv : visited.val[m]'hmv = ssa.verify.NONE
      · rw [ite_eq_left hv] at hc
        simp [hv, UScalar.eq_of_val_eq hc]
      · rw [ite_eq_right hv] at hc
        have idNe : ids.val[m]'hmi ≠ ssa.verify.NONE := by
          intro heq
          have hlt : reachableRank visited.val m < visited.val.length := by
            have : (visited.val.take m).length = m := List.length_take_of_le (Nat.le_of_lt hmv)
            have hle := List.length_filter_le (p := fun x => x != ssa.verify.NONE) (l := visited.val.take m)
            unfold reachableRank; omega
          have := congrArg UScalar.val heq
          rw [hc] at this; omega
        simp [hv, idNe]
  have rankBound : r < reachableRank visited.val visited.val.length := by
    rw [size, ← rankEq source.val.length (le_refl _), ← layout.1]; exact beforeInside
  obtain ⟨k, _, kInside, present, rank⟩ := rank_origin visited.val visited.val.length (le_refl _) r rankBound
  cases idAt : ids.val[k]? with
  | none =>
    have : k < ids.val.length := by rw [idsLength]; exact kInside
    exact absurd (List.getElem?_eq_none_iff.mp idAt) (Nat.not_le_of_lt this)
  | some id =>
    have kSource : k < source.val.length := by rw [← size]; exact kInside
    have idPresent : id ≠ ssa.verify.NONE := by
      have hne : visited.val[k]? ≠ some ssa.verify.NONE := by
        intro heq; simp [heq] at present
      have hkv : k < visited.val.length := kInside
      have hne' : visited.val[k]'hkv ≠ ssa.verify.NONE := by
        intro heq; exact hne (by rw [List.getElem?_eq_getElem hkv, heq])
      have hreach : Reachable source k := by
        rw [← markedIff k]; unfold marked slot; rw [List.getElem?_eq_getElem hkv]; exact hne'
      obtain ⟨id', hid', hne''⟩ := (idsIff k kSource).mpr hreach
      rw [idAt] at hid'; obtain rfl := Option.some.inj hid'; exact hne''
    obtain ⟨moved, atMoved, remapped⟩ :=
      layout.2 k kSource id source.val[k] idAt idPresent (List.getElem?_eq_getElem kSource)
    rw [rankEq k (Nat.le_of_lt kSource), rank] at atMoved
    obtain ⟨result, flag, atResult, _, _, instructions⟩ := marks.2 _ _ atMoved
    obtain rfl : result = blk := Option.some.inj (atResult.symm.trans atR)
    obtain ⟨_, _, instrsRun, _⟩ := remapped
    have hinsMoved : ins ∈ moved.instrs.val :=
      edge_of_headerInstructions (instructions ▸ hins) hedge
    obtain ⟨origIns, origMem, raw, hraw, hidRaw, htryOrig⟩ :=
      remap_instrs_edge_origin instrsRun ins hinsMoved e hedge
    have kReach : Reachable source k := (idsIff k kSource).mp ⟨id, idAt, idPresent⟩
    obtain ⟨tramp, land, dst, args, d, rest, rawSucc, trampAt, trampParams, trampInstrs, trampTerm, landAt, landInstrs⟩ :=
      rawOk k source.val[k] (List.getElem?_eq_getElem kSource) kReach origIns origMem raw (htryOrig htry) hraw
    have rawLt : raw.val < source.val.length := (List.getElem?_eq_some_iff.mp trampAt).1
    have dstLt : dst.val < source.val.length := (List.getElem?_eq_some_iff.mp landAt).1
    have rawReach : Reachable source raw.val := Reachable.edge kReach rawSucc
    have dstReach : Reachable source dst.val :=
      Reachable.edge rawReach (jump_successor trampAt trampInstrs trampTerm)
    have eNeNone : e ≠ ssa.verify.NONE := by
      obtain ⟨id', h', hne'⟩ := (idsIff raw.val rawLt).mpr rawReach
      rw [hidRaw] at h'; obtain rfl := Option.some.inj h'; exact hne'
    have eRank : e.val = reachableRank visited.val raw.val :=
      idsRank raw.val rawLt e hidRaw eNeNone
    obtain ⟨trampMoved, trampMovedAt, trampRemap⟩ :=
      layout.2 raw.val rawLt e tramp hidRaw eNeNone trampAt
    rw [rankEq raw.val (Nat.le_of_lt rawLt), ← eRank] at trampMovedAt
    obtain ⟨trampOut, flagE, trampOutAt, _, trampOutEq, trampOutInstrs⟩ :=
      marks.2 _ _ trampMovedAt
    obtain ⟨_, trampMovedParams, trampMovedInstrsRun, trampMovedTermRun⟩ := trampRemap
    have trampEmpty : trampMoved.instrs.val = [] :=
      remap_instrs_nil trampInstrs trampMovedInstrsRun
    simp only [trampTerm, ssa.verify.remap_term] at trampMovedTermRun
    obtain ⟨dstU, hdstU, trampMovedTermRun⟩ := (bind_eq_ok _ _ _).mp trampMovedTermRun
    obtain ⟨dst', hdst', trampMovedTermRun⟩ := (bind_eq_ok _ _ _).mp trampMovedTermRun
    obtain ⟨dstLt', hdst'v⟩ := BeamcProofs.Lift.AtomTable.slice_index_ok hdst'
    have trampMovedTerm : trampMoved.term = .Jump dst' args :=
      (Result.ok_injective trampMovedTermRun).symm
    have hdstUval : dstU.val = dst.val := by
      have h := Result.ok_injective hdstU
      rw [← h]
      exact BeamcProofs.Ssa.cast_usize dst
    have hdst'Eq : ids.val[dst.val]? = some dst' := by
      have h : (alloc.vec.Vec.deref ids).val[dstU.val]? = some dst' := by
        rw [List.getElem?_eq_getElem dstLt', ← hdst'v]
      rw [deref_val, hdstUval] at h
      exact h
    have dstNeNone : dst' ≠ ssa.verify.NONE := by
      obtain ⟨id'', h'', hne''⟩ := (idsIff dst.val dstLt).mpr dstReach
      rw [hdst'Eq] at h''; obtain rfl := Option.some.inj h''; exact hne''
    have dstRank : dst'.val = reachableRank visited.val dst.val :=
      idsRank dst.val dstLt dst' hdst'Eq dstNeNone
    obtain ⟨landMoved, landMovedAt, landRemap⟩ :=
      layout.2 dst.val dstLt dst' land hdst'Eq dstNeNone landAt
    rw [rankEq dst.val (Nat.le_of_lt dstLt), ← dstRank] at landMovedAt
    obtain ⟨landOut, flagL, landOutAt, _, _, landOutInstrs⟩ :=
      marks.2 _ _ landMovedAt
    obtain ⟨_, _, landMovedInstrsRun, _⟩ := landRemap
    obtain ⟨restL, landMovedHead⟩ := remap_instrs_get_exception_head landInstrs landMovedInstrsRun
    exact handlerAt_compacted_try_trampoline (f := f)
      trampOutAt (by rw [trampOutEq]; dsimp only; rw [trampMovedParams, trampParams])
      (by rw [trampOutInstrs, trampEmpty])
      (by rw [trampOutEq]; dsimp only; rw [trampMovedTerm]) landOutAt (by rw [landOutInstrs, landMovedHead])

end BeamcProofs.Top.NarrowHandlerEdgesOk
