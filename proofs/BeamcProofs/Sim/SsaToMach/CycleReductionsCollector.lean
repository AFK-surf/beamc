import BeamcProofs.Sim.SsaToMach.CycleReductionsCounting

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.LowerRt
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok edgeOf termTargets)
open BeamcProofs.Opt.Extracted (loop_partial)

private theorem lookup {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ run
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem extend_prefix {α β : Type} (emit : α → Nat → List β)
    {xs : List α} {i : Nat} {x : α} (found : xs[i]? = some x) :
    ((xs.take (i + 1)).zipIdx.flatMap fun (x, k) => emit x k) =
      (xs.take i).zipIdx.flatMap (fun (x, k) => emit x k) ++ emit x i := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.take_succ_eq_append_getElem inside, same, List.zipIdx_append, List.flatMap_append]
  simp [List.length_take, Nat.min_eq_left inside.le]

private theorem switch_targets {arms : alloc.vec.Vec ssa.SwitchCase}
    {out result : alloc.vec.Vec U32}
    (run : BeamcCore.Opt.lower_rt.term_succs_loop arms out 0#usize = ok result) :
    result.val = out.val ++ arms.val.map ssa.SwitchCase.target := by
  unfold BeamcCore.Opt.lower_rt.term_succs_loop at run
  refine loop_partial _ (fun (v, i) => i.val ≤ arms.val.length ∧
      v.val = out.val ++ (arms.val.take i.val).map ssa.SwitchCase.target)
    (fun v => v.val = out.val ++ arms.val.map ssa.SwitchCase.target)
    ?_ _ ⟨by simp, by simp⟩ _ run
  rintro ⟨v, i⟩ ⟨inRange, scannedRows⟩
  constructor
  · intro final stopped
    simp only [BeamcCore.Opt.lower_rt.term_succs_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i atEnd
      change ¬i.val < arms.val.length at atEnd
      have endIndex : i.val = arms.val.length := by omega
      cases Result.ok_injective stopped
      simpa only [endIndex, List.take_length] using scannedRows
  · rintro ⟨next, j⟩ stepped
    simp only [BeamcCore.Opt.lower_rt.term_succs_loop.body] at stepped
    split at stepped
    · rename_i inside
      change i.val < arms.val.length at inside
      obtain ⟨arm, read, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨pushed, push, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨cursor, inc, done⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective done))
      have advanced := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ push, scannedRows, advanced, List.take_add_one, lookup read]
      simp [List.map_append, List.append_assoc]
    · cases Result.ok_injective stepped

private theorem terminator_targets {t : ssa.SsaTerm} {out result : alloc.vec.Vec U32}
    (run : BeamcCore.Opt.lower_rt.term_succs t out = ok result) :
    result.val = out.val ++ termTargets t := by
  cases t <;> simp only [BeamcCore.Opt.lower_rt.term_succs, termTargets] at run ⊢
  all_goals try solve | cases Result.ok_injective run; simp
  case Jump target _ => exact push_ok _ _ _ run
  case Branch _ yes _ no _ =>
    obtain ⟨next, pushed, rest⟩ := (bind_eq_ok _ _ _).mp run
    rw [push_ok _ _ _ rest, push_ok _ _ _ pushed, List.append_assoc]
    rfl
  case Switch _ _ arms fallback _ =>
    obtain ⟨next, scanned, rest⟩ := (bind_eq_ok _ _ _).mp run
    rw [push_ok _ _ _ rest, switch_targets scanned, List.append_assoc]

private def slot (n : Nat) : U32 :=
  UScalar.ofNatCore (n % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem cast_slot (i : Usize) : UScalar.cast .U32 i = slot i.val :=
  UScalar.eq_of_val_eq ((UScalar.cast_val_eq .U32 i).trans (UScalar.ofNatCore_val_eq _).symm)

private theorem slot_val {n : Nat} (fits : n ≤ U32.max) : (slot n).val = n := by
  rw [slot, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt]
  rw [U32.max_eq] at fits
  rw [UScalarTy.U32_numBits_eq]
  omega

private def instrRows (src : U32) (ins : ssa.SsaInstr) (index : Nat) : List EdgeRow :=
  match edgeOf ins with
  | none => []
  | some target => [⟨src, target, slot index⟩]

private def mappedRows {α : Type} (emit : α → Nat → List EdgeRow) (xs : List α) : List EdgeRow :=
  xs.zipIdx.flatMap (fun (x, i) => emit x i)

private def blockRows (block : ssa.SsaBlock) (index : Nat) : List EdgeRow :=
  mappedRows (instrRows (slot index)) block.instrs.val ++
    (termTargets block.term).map (fun target => ⟨slot index, target, slot block.instrs.val.length⟩)

private theorem append_row {e : lower_rt.EdgeList} {rows : List EdgeRow}
    {src dst exit : U32} {sources targets exits : alloc.vec.Vec U32}
    (columns : EdgeRows e rows) (source : alloc.vec.Vec.push e.from src = ok sources)
    (target : alloc.vec.Vec.push e.to dst = ok targets)
    (position : alloc.vec.Vec.push e.exit exit = ok exits) :
    EdgeRows ⟨sources, targets, exits⟩ (rows ++ [⟨src, dst, exit⟩]) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.map_append, List.map_cons, List.map_nil, columns.1]
      using push_ok _ _ _ source
  · simpa only [List.map_append, List.map_cons, List.map_nil, columns.2.1]
      using push_ok _ _ _ target
  · simpa only [List.map_append, List.map_cons, List.map_nil, columns.2.2]
      using push_ok _ _ _ position

private theorem side_exit (ins : ssa.SsaInstr) :
    BeamcCore.Opt.lower_rt.instr_side_exit ins = ok (edgeOf ins) := by
  cases ins <;> rfl

private theorem instructions {block : ssa.SsaBlock} {b : Usize}
    {e final : lower_rt.EdgeList} {rows : List EdgeRow} {v : alloc.vec.Vec ssa.SsaInstr}
    {term : ssa.SsaTerm} (initial : EdgeRows e rows)
    (run : lower_rt.collect_block_edges_loop0 block b e 0#usize = ok (v, term, final)) :
    v = block.instrs ∧ term = block.term ∧
      EdgeRows final (rows ++ mappedRows (instrRows (slot b.val)) block.instrs.val) := by
  unfold lower_rt.collect_block_edges_loop0 at run
  refine loop_partial _ (fun (edges, i) => i.val ≤ block.instrs.val.length ∧
      EdgeRows edges (rows ++ mappedRows (instrRows (slot b.val)) (block.instrs.val.take i.val)))
    (fun (v, term, final) => v = block.instrs ∧ term = block.term ∧
      EdgeRows final (rows ++ mappedRows (instrRows (slot b.val)) block.instrs.val))
    ?_ _ ⟨by simp, by simpa [mappedRows] using initial⟩ _ run
  rintro ⟨edges, i⟩ ⟨inRange, scannedRows⟩
  constructor
  · rintro ⟨seen, exit, final⟩ stopped
    simp only [lower_rt.collect_block_edges_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i atEnd
      change ¬i.val < block.instrs.val.length at atEnd
      have endIndex : i.val = block.instrs.val.length := by omega
      cases Result.ok_injective stopped
      exact ⟨rfl, rfl, by simpa only [endIndex, List.take_length] using scannedRows⟩
  · rintro ⟨next, j⟩ stepped
    simp only [lower_rt.collect_block_edges_loop0.body] at stepped
    split at stepped
    · rename_i inside
      change i.val < block.instrs.val.length at inside
      obtain ⟨ins, read, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      simp only [side_exit, bind_ok] at rest
      obtain ⟨pushed, push, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨cursor, inc, done⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective done))
      have advanced := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [advanced, mappedRows, extend_prefix _ (lookup read), ← mappedRows, ← List.append_assoc]
      cases exit : edgeOf ins with
      | none =>
        simp only [exit] at push
        cases Result.ok_injective push
        simpa [instrRows, exit] using scannedRows
      | some target =>
        simp only [exit, lift, bind_ok, cast_slot] at push
        obtain ⟨sources, fromPush, rest⟩ := (bind_eq_ok _ _ _).mp push
        obtain ⟨targets, toPush, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨positions, exitPush, done⟩ := (bind_eq_ok _ _ _).mp rest
        cases Result.ok_injective done
        simpa only [instrRows, exit] using append_row scannedRows fromPush toPush exitPush
    · cases Result.ok_injective stepped

private theorem successors {v : alloc.vec.Vec ssa.SsaInstr} {b : Usize}
    {targets : alloc.vec.Vec U32} {e final : lower_rt.EdgeList} {rows : List EdgeRow}
    (initial : EdgeRows e rows)
    (run : lower_rt.collect_block_edges_loop1 v b e targets 0#usize = ok final) :
    EdgeRows final (rows ++ targets.val.map (fun target => ⟨slot b.val, target, slot v.val.length⟩)) := by
  let mkRow : U32 → EdgeRow := fun target => ⟨slot b.val, target, slot v.val.length⟩
  unfold lower_rt.collect_block_edges_loop1 at run
  refine loop_partial _ (fun (edges, i) => i.val ≤ targets.val.length ∧
      EdgeRows edges (rows ++ (targets.val.take i.val).map mkRow))
    (fun result => EdgeRows result (rows ++ targets.val.map mkRow))
    ?_ _ ⟨by simp, by simpa using initial⟩ _ run
  rintro ⟨edges, i⟩ ⟨inRange, scannedRows⟩
  constructor
  · intro result stopped
    simp only [lower_rt.collect_block_edges_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i atEnd
      change ¬i.val < targets.val.length at atEnd
      have endIndex : i.val = targets.val.length := by omega
      cases Result.ok_injective stopped
      simpa only [endIndex, List.take_length] using scannedRows
  · rintro ⟨next, j⟩ stepped
    simp only [lower_rt.collect_block_edges_loop1.body] at stepped
    split at stepped
    · rename_i inside
      change i.val < targets.val.length at inside
      simp only [lift, bind_ok, cast_slot] at stepped
      obtain ⟨sources, fromPush, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨target, read, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨destinations, toPush, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨positions, exitPush, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨cursor, inc, done⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective done))
      have advanced := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [advanced, List.take_add_one, lookup read, Option.toList_some, List.map_append, ← List.append_assoc]
      exact append_row scannedRows fromPush toPush exitPush
    · cases Result.ok_injective stepped

private theorem block_rows {block : ssa.SsaBlock} {b : Usize}
    {e final : lower_rt.EdgeList} {rows : List EdgeRow} (initial : EdgeRows e rows)
    (run : lower_rt.collect_block_edges block b e = ok final) :
    EdgeRows final (rows ++ blockRows block b.val) := by
  unfold lower_rt.collect_block_edges at run
  obtain ⟨⟨v, term, mid⟩, scan, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl, scanned⟩ := instructions initial scan
  obtain ⟨targets, computed, last⟩ := (bind_eq_ok _ _ _).mp rest
  have terms := terminator_targets computed
  have columns := successors scanned last
  rw [terms] at columns
  simpa [alloc.vec.Vec.new, blockRows, List.append_assoc] using columns

private theorem collect_edges_rows {f : ssa.SsaFunction} {e : lower_rt.EdgeList}
    (run : lower_rt.collect_edges f = ok e) : EdgeRows e (mappedRows blockRows f.blocks.val) := by
  unfold lower_rt.collect_edges lower_rt.collect_edges_loop at run
  refine loop_partial _ (fun (edges, i) => i.val ≤ f.blocks.val.length ∧
      EdgeRows edges (mappedRows blockRows (f.blocks.val.take i.val)))
    (fun result => EdgeRows result (mappedRows blockRows f.blocks.val))
    ?_ _ ⟨by simp, by simp [EdgeRows, mappedRows, alloc.vec.Vec.new]⟩ _ run
  rintro ⟨edges, i⟩ ⟨inRange, scannedRows⟩
  constructor
  · intro result stopped
    simp only [lower_rt.collect_edges_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i atEnd
      change ¬i.val < f.blocks.val.length at atEnd
      have endIndex : i.val = f.blocks.val.length := by omega
      cases Result.ok_injective stopped
      simpa only [endIndex, List.take_length] using scannedRows
  · rintro ⟨next, j⟩ stepped
    simp only [lower_rt.collect_edges_loop.body] at stepped
    split at stepped
    · rename_i inside
      change i.val < f.blocks.val.length at inside
      obtain ⟨block, read, rest⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨pushed, collected, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨cursor, inc, done⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective done))
      have advanced := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [advanced, mappedRows, extend_prefix _ (lookup read), ← mappedRows]
      exact block_rows scannedRows collected

    · cases Result.ok_injective stepped

/-- CFG edges carry an exit position. For a terminator it is the length of
the instruction row. For an instruction it is the position of its side exit. -/
def SourceExit (block : ssa.SsaBlock) (exit target : Nat) : Prop :=
  (∃ row, block.instrs.val[exit]? = some row ∧ ∃ id, edgeOf row = some id ∧ id.val = target) ∨
  (exit = block.instrs.val.length ∧ ∃ id ∈ termTargets block.term, id.val = target)

structure Collects (f : ssa.SsaFunction) (edges : lower_rt.EdgeList) (rows : List EdgeRow) : Prop where
  columns : EdgeRows edges rows
  endpoints : ∀ row ∈ rows, row.source.val < f.blocks.val.length
  contains : ∀ {src exit target block}, f.blocks.val[src]? = some block → SourceExit block exit target →
    ∃ row ∈ rows, row.source.val = src ∧ row.exit.val = exit ∧ row.target.val = target

/-- A successful production collector preserves each source exit and its exact
position when the source indices fit the Rust edge columns. -/
theorem collect_edges_collects {f : ssa.SsaFunction} {edges : lower_rt.EdgeList}
    (vertices : f.blocks.val.length ≤ UScalar.max .U32 + 1)
    (instrs : ∀ block ∈ f.blocks.val, block.instrs.val.length ≤ U32.max)
    (collected : lower_rt.collect_edges f = ok edges) : ∃ rows, Collects f edges rows := by
  rw [show UScalar.max .U32 = U32.max by simp [U32.max, U32.numBits]] at vertices
  refine ⟨mappedRows blockRows f.blocks.val, collect_edges_rows collected, ?_, ?_⟩
  · intro row member
    obtain ⟨⟨block, index⟩, atBlock, inBlock⟩ := List.mem_flatMap.mp member
    have within := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp atBlock)).1
    have fits : index ≤ U32.max := by omega
    have source : row.source = slot index := by
      rcases List.mem_append.mp inBlock with side | term
      · obtain ⟨⟨ins, i⟩, _, found⟩ := List.mem_flatMap.mp side
        cases exit : edgeOf ins <;> simp [instrRows, exit] at found
        subst row
        rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp term
        rfl
    rw [source, slot_val fits]
    exact within
  · intro src exit target block atBlock source
    have within := (List.getElem?_eq_some_iff.mp atBlock).1
    have fits : src ≤ U32.max := by omega
    have blockFits := instrs block (List.mem_iff_getElem?.mpr ⟨src, atBlock⟩)
    have member := List.mk_mem_zipIdx_iff_getElem?.mpr atBlock
    rcases source with ⟨row, atRow, id, isExit, rfl⟩ | ⟨rfl, id, isTarget, rfl⟩
    · have iFits : exit ≤ U32.max := by
        have inside := (List.getElem?_eq_some_iff.mp atRow).1
        omega
      refine ⟨⟨slot src, id, slot exit⟩, ?_, slot_val fits, slot_val iFits, rfl⟩
      apply List.mem_flatMap.mpr
      refine ⟨(block, src), member, List.mem_append_left _ ?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨(row, exit), List.mk_mem_zipIdx_iff_getElem?.mpr atRow, by simp [instrRows, isExit]⟩
    · refine ⟨⟨slot src, id, slot block.instrs.val.length⟩, ?_, slot_val fits, slot_val blockFits, rfl⟩
      apply List.mem_flatMap.mpr
      exact ⟨(block, src), member, List.mem_append_right _ (List.mem_map.mpr ⟨id, isTarget, rfl⟩)⟩

end BeamcProofs.Sim.SsaToMach.CycleReductions
