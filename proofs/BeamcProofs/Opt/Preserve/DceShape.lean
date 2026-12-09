import BeamcProofs.Opt.Extracted.InstDce
import BeamcProofs.Ssa.VerifyBuildSegments
import BeamcProofs.Opt.FullPassSound.Dce.ParameterSweep
import BeamcProofs.Opt.Preserve.Skeleton
import BeamcProofs.Opt.Preserve.Filter
/-
  DCE deletes only edge-free instructions.

  Every instruction `opt.rewrite.dce` may delete is `removable_with_types`, and none of those
  carries a mid-block edge (`edgeOf = none`). So the edge skeleton of each block, and with it
  the verifier's segment layout (`segOffset` at the block end, `blockSegCount`), is the same
  before and after the instruction sweep.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.InstDce (Required requiredInstructions)

/-- An instruction with a mid-block edge is never removable. -/
theorem edge_not_removable (types : Slice ssa.ValType) {ins : ssa.SsaInstr}
    (h : (edgeOf ins).isSome) : opt.rewrite.removable_with_types types ins = ok false := by
  cases ins with
  | Add _ _ _ o | Sub _ _ _ o | Mul _ _ _ o | Prim _ _ _ o =>
    cases o <;> simp_all [edgeOf, opt.rewrite.removable_with_types, opt.ir.is_pure]
  | _ => simp_all [edgeOf, opt.rewrite.removable_with_types, opt.ir.is_pure]

/-- Hence DCE keeps it. -/
theorem edge_required (types : Slice ssa.ValType) (live : opt.util.BitSet) {ins : ssa.SsaInstr}
    (h : (edgeOf ins).isSome) : Required types live ins :=
  .inl (edge_not_removable types h)

/-- The edge-carrying instructions survive the sweep, in order. -/
theorem required_edges (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instrs : List ssa.SsaInstr) :
    (requiredInstructions types live instrs).filter (fun ins => (edgeOf ins).isSome) =
      instrs.filter (fun ins => (edgeOf ins).isSome) := by
  classical
  unfold requiredInstructions
  rw [List.filter_filter]
  apply List.filter_congr
  intro ins _
  by_cases e : (edgeOf ins).isSome
  · simp [e, edge_required types live e]
  · simp [e]

theorem segOffset_length (instrs : List ssa.SsaInstr) :
    segOffset instrs instrs.length = (instrs.filter (fun ins => (edgeOf ins).isSome)).length := by
  unfold segOffset
  rw [List.take_length]
  induction instrs with
  | nil => rfl
  | cons ins rest ih =>
    by_cases e : (edgeOf ins).isSome <;> simp [segEdgeCount, e, ih, List.filter_cons] <;> omega

/-- The sweep keeps the segment count of every block. -/
theorem required_segments (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instrs : List ssa.SsaInstr) :
    segOffset (requiredInstructions types live instrs) (requiredInstructions types live instrs).length =
      segOffset instrs instrs.length := by
  rw [segOffset_length, segOffset_length, required_edges]

theorem required_filterMap (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (instrs : List ssa.SsaInstr) :
    (requiredInstructions types live instrs).filterMap edgeOf = instrs.filterMap edgeOf := by
  classical
  unfold requiredInstructions
  induction instrs with
  | nil => rfl
  | cons ins rest ih =>
    by_cases r : Required types live ins
    · simp [List.filter_cons, r, List.filterMap_cons, ih]
    · have e : edgeOf ins = none := by
        cases h : edgeOf ins with
        | none => rfl
        | some t => exact (r (edge_required types live (by simp [h]))).elim
      simp [List.filter_cons, r, List.filterMap_cons, e, ih]

theorem termTargets_shape (t : ssa.SsaTerm) :
    termTargets (FullPassSound.Dce.termShape t) = termTargets t := by
  cases t <;> rfl

/-- DCE keeps the block count and every block's skeleton. -/
theorem dce_skeleton {f g : ssa.SsaFunction} (sel : FullPassSound.Dce.Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, FullPassSound.Dce.noSwitch block.term) :
    g.blocks.val.length = f.blocks.val.length ∧
      ∀ i (hv : i < f.blocks.val.length) (hw : i < g.blocks.val.length),
        blockSkeleton g.blocks.val[i] = blockSkeleton f.blocks.val[i] := by
  have shapes := (FullPassSound.Dce.parameter_sweep sel fit supported).1
  have hlen : g.blocks.val.length = f.blocks.val.length := by
    simpa [FullPassSound.Dce.shapes] using congrArg List.length shapes
  refine ⟨hlen, fun i hv hw => ?_⟩
  obtain ⟨next, nextAt, instrs, _⟩ := sel.row (List.getElem?_eq_getElem hv)
  have hnext : g.blocks.val[i] = next := by
    rw [List.getElem?_eq_getElem hw] at nextAt; exact Option.some.inj nextAt
  have hshape := congrArg (fun l => l[i]?) shapes
  simp only [FullPassSound.Dce.shapes, List.getElem?_map, List.getElem?_eq_getElem hv,
    List.getElem?_eq_getElem hw, Option.map_some, Option.some.injEq, Function.comp] at hshape
  simp only [blockSkeleton, hnext, instrs, required_filterMap, Prod.mk.injEq, true_and]
  rw [← termTargets_shape, ← hnext, hshape, termTargets_shape]

theorem charge_required (types : Slice ssa.ValType) (live : opt.util.BitSet) {ins : ssa.SsaInstr}
    (h : IsCharge ins) : Required types live ins := by
  obtain ⟨c, rfl, _⟩ := h
  exact .inl (by simp [opt.rewrite.removable_with_types, opt.ir.is_pure])

/-- DCE keeps the reduction certificate: the same block positions rank the output. -/
theorem dce_reds {f g : ssa.SsaFunction} (sel : FullPassSound.Dce.Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, FullPassSound.Dce.noSwitch block.term)
    {pos : List Std.U32} (h : PosCert f pos) : PosCert g pos := by
  obtain ⟨hlen, hsk⟩ := dce_skeleton sel fit supported
  intro b hb
  have hbf : b < f.blocks.val.length := hlen ▸ hb
  obtain ⟨hp, hne, s, hs, hlt⟩ := h b hbf
  refine ⟨hp, hne, s, ?_, fun t ht tin => hlt t ht (hlen ▸ tin)⟩
  obtain ⟨next, nextAt, instrs, _⟩ := sel.row (List.getElem?_eq_getElem hbf)
  have hnext : g.blocks.val[b] = next := by
    rw [List.getElem?_eq_getElem hb] at nextAt; exact Option.some.inj nextAt
  have hskb := hsk b hbf hb
  simp only [blockSkeleton, Prod.mk.injEq] at hskb
  rw [hnext] at hskb ⊢
  unfold requiredInstructions at instrs
  refine uncharged_filter _ instrs hskb.2 ?_ hs
  intro ins _ hk
  simp only [decide_eq_true_eq]
  rcases hk with e | c
  · exact edge_required _ _ e
  · exact charge_required _ _ c

end BeamcProofs.Opt.Preserve
