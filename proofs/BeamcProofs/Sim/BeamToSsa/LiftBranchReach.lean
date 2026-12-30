import BeamcProofs.Opt.Extracted.RewriteSubstTotal
import BeamcProofs.Opt.Extracted.LiftReachability
import BeamcProofs.EmitCommon

/-! # A `Branch` row's successors (the Placed cross-block site, #1930)

A row whose instructions add no edge and whose terminator is `Branch c yes ys no ns` has the
verifier's successor list `[yes, no]` (`ssa.verify.block_succs`, computed, not assumed). So if
the row is reachable in the emitted rows, both targets are: the fresh row a cross-block step
opens is reachable through the retained edge that created it, which gives its dense number after
compaction (`FramePlacement.advanceFresh`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftBranchReach

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Extracted

private theorem index_total {α} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split
  · rename_i h
    simp [List.getElem?_eq_getElem hi] at h
  · rename_i y hy
    simp [List.getElem?_eq_getElem hi] at hy
    simp [hy]

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

/-- The instruction scan of a row none of whose instructions has an edge returns the row's
terminator and no edge. -/
theorem block_succs_loop0_none {row : ssa.SsaBlock}
    (noEdge : ∀ ins ∈ row.instrs.val, ssa.verify.instr_edge ins = ok none) :
    ∃ out : alloc.vec.Vec U32, ssa.verify.block_succs_loop0 row (alloc.vec.Vec.new U32) 0#usize =
      ok (row.term, out) ∧ out.val = [] := by
  unfold ssa.verify.block_succs_loop0
  obtain ⟨⟨st, out⟩, run, same, empty⟩ := RewriteSubst.loop_total_with
    (fun ((out1, k1) : alloc.vec.Vec U32 × Usize) => ssa.verify.block_succs_loop0.body row out1 k1)
    (fun (z : alloc.vec.Vec U32 × Usize) => row.instrs.val.length - z.2.val)
    (fun z => z.1.val = [] ∧ z.2.val ≤ row.instrs.val.length)
    (fun (r : ssa.SsaTerm × alloc.vec.Vec U32) => r.1 = row.term ∧ r.2.val = [])
    (by
      rintro ⟨out, k⟩ ⟨empty, le⟩
      dsimp only at empty le ⊢
      by_cases lt : k < alloc.vec.Vec.len row.instrs
      · right
        have inside : k.val < row.instrs.val.length := by scalar_tac
        have edge := noEdge _ (List.getElem_mem inside)
        obtain ⟨k1, run1, val1⟩ := next_usize k (by have := row.instrs.property; scalar_tac)
        refine ⟨(out, k1), ?_, ⟨empty, by dsimp only; omega⟩, by dsimp only; omega⟩
        simp [ssa.verify.block_succs_loop0.body, lt, index_total _ _ inside, edge, run1]
      · left
        exact ⟨(row.term, out), by simp [ssa.verify.block_succs_loop0.body, lt], rfl, empty⟩)
    (alloc.vec.Vec.new U32, 0#usize) ⟨rfl, by simp⟩
  simp only at same empty
  subst same
  exact ⟨out, run, empty⟩

/-- The verifier's successor list of a row with edge-free instructions and a `Branch` is
`[yes, no]`. -/
theorem block_succs_branch {row : ssa.SsaBlock} {c : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId}
    (noEdge : ∀ ins ∈ row.instrs.val, ssa.verify.instr_edge ins = ok none)
    (term : row.term = .Branch c yes ys no ns) :
    ∃ edges : alloc.vec.Vec U32, ssa.verify.block_succs row (alloc.vec.Vec.new U32) = ok edges ∧
      edges.val = [yes, no] := by
  obtain ⟨out1, run0, empty⟩ := block_succs_loop0_none noEdge
  have push1 := push_ok (alloc.vec.Vec.new (ssa.BlockId × Usize)) (yes, alloc.vec.Vec.len ys) (by simp [u32_max_eq])
  have push2 := push_ok (alloc.vec.Vec.from ([] ++ [(yes, alloc.vec.Vec.len ys)]) (vec_len_ok _ (by simp [u32_max_eq])))
    (no, alloc.vec.Vec.len ns) (by simp [u32_max_eq])
  let ts : alloc.vec.Vec (ssa.BlockId × Usize) :=
    alloc.vec.Vec.from ([] ++ [(yes, alloc.vec.Vec.len ys)] ++ [(no, alloc.vec.Vec.len ns)])
      (vec_len_ok _ (by simp [u32_max_eq]))
  have succs : ssa.verify.term_succs row.term (alloc.vec.Vec.new _) = ok ts := by
    rw [term]
    simp only [ssa.verify.term_succs]
    simp only [alloc.vec.Vec.new] at push1 ⊢
    rw [push1, bind_ok]
    exact push2
  -- loop 1 copies the targets in order
  have tsVal : ts.val = [(yes, alloc.vec.Vec.len ys), (no, alloc.vec.Vec.len ns)] := by simp [ts]
  obtain ⟨edges, run1, copied⟩ := RewriteSubst.loop_total_with
    (fun ((out2, k2) : alloc.vec.Vec U32 × Usize) => ssa.verify.block_succs_loop1.body ts out2 k2)
    (fun (z : alloc.vec.Vec U32 × Usize) => ts.val.length - z.2.val)
    (fun z => z.1.val = (ts.val.take z.2.val).map Prod.fst ∧ z.2.val ≤ ts.val.length)
    (fun (r : alloc.vec.Vec U32) => r.val = ts.val.map Prod.fst)
    (by
      rintro ⟨out, k⟩ ⟨outVal, le⟩
      dsimp only at outVal le ⊢
      by_cases lt : k < alloc.vec.Vec.len ts
      · right
        have inside : k.val < ts.val.length := by scalar_tac
        obtain ⟨k1, runK, valK⟩ := next_usize k (by scalar_tac)
        have small : out.val.length + 1 ≤ U32.max := by
          rw [outVal, tsVal] at *
          simp only [List.length_map, List.length_take, List.length_cons, List.length_nil] at *
          have : (2 : Nat) ≤ U32.max := by rw [u32_max_eq]; omega
          omega
        refine ⟨(alloc.vec.Vec.from (out.val ++ [ts.val[k.val].1]) (vec_len_ok _ (by simpa using small)), k1),
          ?_, ⟨?_, by dsimp only; omega⟩, by dsimp only; omega⟩
        · simp only [ssa.verify.block_succs_loop1.body, lt, if_true, index_total _ _ inside, bind_ok]
          generalize ts.val[k.val] = p
          rcases p with ⟨bi, n⟩
          simp [push_ok _ _ small, runK]
        · dsimp only
          rw [valK, List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.map_append,
            ← outVal]
          simp
      · left
        have done : k.val = ts.val.length := by
          have : ¬ k.val < ts.val.length := by scalar_tac
          omega
        refine ⟨out, by simp [ssa.verify.block_succs_loop1.body, lt], ?_⟩
        rw [outVal, done, List.take_length])
    (out1, 0#usize) ⟨by simp [empty], by simp⟩
  refine ⟨edges, ?_, by rw [copied, tsVal]; rfl⟩
  unfold ssa.verify.block_succs
  rw [run0, bind_ok]
  show (do
    let ts ← ssa.verify.term_succs row.term (alloc.vec.Vec.new (ssa.BlockId × Usize))
    ssa.verify.block_succs_loop1 out1 0#usize ts) = ok edges
  rw [succs, bind_ok]
  unfold ssa.verify.block_succs_loop1
  exact run1

/-- Both targets of a reachable row's `Branch` are reachable. -/
theorem reachable_branch_targets {blocks : alloc.vec.Vec ssa.SsaBlock} {origin : Nat} {row : ssa.SsaBlock}
    {c : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (reached : LiftReachability.Reachable blocks origin) (atOrigin : blocks.val[origin]? = some row)
    (noEdge : ∀ ins ∈ row.instrs.val, ssa.verify.instr_edge ins = ok none)
    (term : row.term = .Branch c yes ys no ns) :
    LiftReachability.Reachable blocks yes.val ∧ LiftReachability.Reachable blocks no.val := by
  obtain ⟨edges, run, val⟩ := block_succs_branch noEdge term
  exact ⟨.edge reached ⟨row, edges, yes, atOrigin, run, by simp [val], rfl⟩,
    .edge reached ⟨row, edges, no, atOrigin, run, by simp [val], rfl⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftBranchReach
