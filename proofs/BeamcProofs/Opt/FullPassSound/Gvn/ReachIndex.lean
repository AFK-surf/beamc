import BeamcProofs.Opt.FullPassSound.Gvn.ScanOrder

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Extracted (loop_partial)

private abbrev Nodes := alloc.vec.Vec U32

private def hasOrderIndex (indices : Nodes) (node : U32) : Prop :=
  ∃ index, indices.val[node.val]? = some index ∧ index ≠ opt.cfg.NONE

private theorem reachable_eq_index {graph : opt.cfg.Cfg} {node : U32} :
    opt.cfg.Cfg.reachable graph (UScalar.cast .Usize node) = ok true ↔
      hasOrderIndex graph.rpo_index node := by
  unfold opt.cfg.Cfg.reachable
  by_cases within : node.val < graph.rpo_index.val.length
  · have adjusted : (UScalar.cast .Usize node) < graph.rpo_index.len := by
      simpa only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val] using within
    rw [ite_eq_left adjusted]
    let index := graph.rpo_index.val[node.val]
    have lookup : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
        graph.rpo_index (UScalar.cast .Usize node) = ok index := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, index, within]
    rw [lookup, bind_ok]
    simp [hasOrderIndex, List.getElem?_eq_getElem within, index]
  · have adjusted : ¬ (UScalar.cast .Usize node) < graph.rpo_index.len := by
      simpa only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val] using within
    rw [ite_eq_right adjusted]
    have absent : graph.rpo_index.val[node.val]? = none := List.getElem?_eq_none (by omega)
    simp [hasOrderIndex, absent]

private theorem record_reachable {indices : Nodes} {chosen : U32} {rank : Usize}
    (inside : chosen.val < indices.val.length) (rankFit : rank.val + 1 < 2 ^ 32)
    (node : U32) :
    hasOrderIndex (indices.set (UScalar.cast .Usize chosen) (UScalar.cast .U32 rank)) node ↔
      hasOrderIndex indices node ∨ node = chosen := by
  unfold hasOrderIndex
  rw [alloc.vec.Vec.set_val_eq, cast_usize]
  by_cases same : node = chosen
  · subst node
    have notSentinel : UScalar.cast .U32 rank ≠ opt.cfg.NONE := by
      intro equal
      have val := congrArg UScalar.val equal
      have sentinel : opt.cfg.NONE.val = 2 ^ 32 - 1 := by
        unfold opt.cfg.NONE core.num.U32.MAX
        rfl
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (by omega), sentinel] at val
      omega
    rw [List.getElem?_set_self inside]
    exact ⟨fun _ => .inr rfl, fun _ => ⟨_, rfl, notSentinel⟩⟩
  · have other : chosen.val ≠ node.val := fun h => same (UScalar.eq_of_val_eq h.symm)
    rw [List.getElem?_set_ne other]
    simp only [same, or_false]

/-- The production reachability predicate tests membership in the actual
reverse postorder. The bound excludes the sentinel from its real indices. -/
theorem production_rpo_reachable {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) (fit : graph.rpo.val.length < 2 ^ 32)
    (node : U32) :
    opt.cfg.Cfg.reachable graph (UScalar.cast .Usize node) = ok true ↔ node ∈ graph.rpo.val := by
  obtain ⟨_, _, _, initial, _, _, resized, run⟩ := production_cfg_arrays built
  rw [reachable_eq_index]
  have zeros := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    graph.succs.len opt.cfg.NONE rfl
  rw [resized] at zeros
  have initialized : initial.val = List.replicate graph.succs.val.length opt.cfg.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok initial).mp zeros
  unfold opt.cfg.build_graph_loop3 at run
  refine loop_partial _
    (fun (indices, i) => hasOrderIndex indices node ↔ node ∈ graph.rpo.val.take i.val)
    (fun indices => hasOrderIndex indices node ↔ node ∈ graph.rpo.val) ?_ _ ?_ _ run
  · rintro ⟨indices, i⟩ inv
    constructor
    · intro output done
      simp only [opt.cfg.build_graph_loop3.body] at done
      split at done
      · simp [bind_eq_ok] at done
      · rename_i past
        have visited : graph.rpo.val.length ≤ i.val := by simpa using past
        cases Result.ok_injective done
        simpa only [List.take_of_length_le visited] using inv
    · rintro ⟨output, next⟩ step
      simp only [opt.cfg.build_graph_loop3.body] at step
      split at step
      swap
      · cases Result.ok_injective step
      simp only [lift, bind_ok, bind_eq_ok] at step
      obtain ⟨chosen, found, ⟨previous, put⟩, edit, step⟩ := step
      change Std.bind (i + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨following, increment, step⟩ := step
      obtain ⟨within, _, rfl⟩ := vidx_mut_ok _ _ _ _ edit
      cases Result.ok_injective step
      obtain ⟨inside, located⟩ := vidx_ok _ _ _ found
      have limit : i.val + 1 < 2 ^ 32 := by omega
      change hasOrderIndex (indices.set (UScalar.cast .Usize chosen) (UScalar.cast .U32 i)) node ↔
        node ∈ graph.rpo.val.take next.val
      change hasOrderIndex indices node ↔ node ∈ graph.rpo.val.take i.val at inv
      rw [record_reachable (by simpa only [cast_usize] using within) limit, inv,
        add1_ok _ _ increment, List.take_succ_eq_append_getElem inside, ← located,
        List.mem_append, List.mem_singleton]
  ·
    change hasOrderIndex initial node ↔ node ∈ graph.rpo.val.take (0#usize : Usize).val
    simp [hasOrderIndex, initialized, List.getElem?_replicate]

end BeamcProofs.Opt.FullPassSound.Gvn
