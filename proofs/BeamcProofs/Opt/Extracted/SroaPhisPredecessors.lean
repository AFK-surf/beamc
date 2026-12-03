import BeamcProofs.Opt.Extracted.SroaPhisProduction

namespace BeamcProofs.Opt.Extracted.SroaPhis

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok spec_iff_ok)
open Specret (Blocks read_row)

private theorem index_blocks (v : Blocks) (b : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) v b =
      (match v.val[b.val]? with
      | none => fail Error.arrayOutOfBounds
      | some row => ok row) := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
    Slice.getElem?_Usize_eq, alloc.vec.Vec.val]
  cases v.slice.val[b.val]? <;> rfl

/-- The predecessor scanner uses only the terminators. Changing a
block's parameter vector does not change the table it builds. -/
theorem in_edges_congr {before after : ssa.SsaFunction}
    (same : before.blocks.val.map ssa.SsaBlock.term = after.blocks.val.map ssa.SsaBlock.term) :
    opt.rewrite.in_edges before = opt.rewrite.in_edges after := by
  have length := congrArg List.length same
  simp only [List.length_map] at length
  have len : before.blocks.len = after.blocks.len := UScalar.eq_of_val_eq length
  have init : ∀ e b, opt.rewrite.in_edges_loop0 before.blocks e b = opt.rewrite.in_edges_loop0 after.blocks e b := by
    intro e b
    have body : (fun (e', b') => opt.rewrite.in_edges_loop0.body before.blocks e' b') =
        fun (e', b') => opt.rewrite.in_edges_loop0.body after.blocks e' b' := by
      funext state
      rcases state with ⟨e', b'⟩
      simp only [opt.rewrite.in_edges_loop0.body, len]
    unfold opt.rewrite.in_edges_loop0
    rw [body]
  have visit : ∀ e b arms, opt.rewrite.in_edges_loop1 before.blocks e b arms =
      opt.rewrite.in_edges_loop1 after.blocks e b arms := by
    intro e b arms
    have body : (fun (e', b', arms') => opt.rewrite.in_edges_loop1.body before.blocks e' b' arms') =
        fun (e', b', arms') => opt.rewrite.in_edges_loop1.body after.blocks e' b' arms' := by
      funext state
      rcases state with ⟨es, index, scratch⟩
      simp only [opt.rewrite.in_edges_loop1.body, len]
      split
      · have atIndex := congrArg (fun l : List ssa.SsaTerm => l[index.val]?) same
        simp only [List.getElem?_map] at atIndex
        rw [index_blocks, index_blocks]
        cases left : before.blocks.val[index.val]? <;> cases right : after.blocks.val[index.val]? <;>
          simp only [left, right, Option.map_none, Option.map_some] at atIndex
        · rfl
        · cases atIndex
        · cases atIndex
        · rename_i src dst
          have termEq : src.term = dst.term := Option.some.inj atIndex
          simp only [bind_ok, termEq]
      · rfl
    unfold opt.rewrite.in_edges_loop1
    rw [body]
  simp only [opt.rewrite.in_edges, len, init, visit]

private theorem clone_edges (es : Incoming) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32)) es = ok es := by
  have cloned := Slice.clone_spec (s := es.slice) (clone := (BuiltinClone (U32 × U32)).clone) (fun _ _ => rfl)
  obtain ⟨slice, run, rfl⟩ := (spec_iff_ok _ _).mp cloned
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32)).clone es.slice) _ = _
  rw [run, bind_ok]

theorem edges_into {f : ssa.SsaFunction} {table : IncomingTable} {b : Usize} {es : Incoming}
    (tableRead : opt.rewrite.in_edges f = ok table) (run : opt.sroa.edges_into f b = ok es) :
    table.val[b.val]? = some es := by
  simp only [opt.sroa.edges_into, tableRead, bind_ok] at run
  obtain ⟨row, read, checked⟩ := (bind_eq_ok _ _ _).mp run
  rw [clone_edges] at checked
  cases Result.ok_injective checked
  exact read_row read

end BeamcProofs.Opt.Extracted.SroaPhis
