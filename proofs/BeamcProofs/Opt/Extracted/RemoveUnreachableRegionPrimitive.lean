import BeamcProofs.Opt.Extracted.RemoveUnreachableRegion
import BeamcProofs.Opt.Extracted.RemoveUnreachableStep
import BeamcProofs.Opt.Extracted.CoreToFullSsaBodyRemap

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.RemoveUnreachable

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open RemoveUnreachableConcrete

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f g} {wf : RuProgramWf p fi external}
  {atFn : p.functions.val[fi.val]? = some f}
  {replace : q = {p with functions := p.functions.set fi g}}
  {before : CoreToFullSsa.program (funIndex := none) p external = some source}
  {after : CoreToFullSsa.program (funIndex := none) q external = some target}

private theorem fail_is_edge {ins : ssa.SsaInstr} {destination : U32}
    (failure : CoreToFullSsa.instrFailBlock ins = some destination) :
    BeamcProofs.Ssa.edgeOf ins = some destination := by
  cases ins <;> first | exact failure | cases failure

private theorem relocated_failure (env : RuEnv layout wf atFn replace before after)
    {index offset : Nat} {dense : U32} {oldBlock newBlock : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (atBlock : f.blocks.val[index]? = some oldBlock) (reach : Reaches layout.graph index)
    (atMap : layout.ids.val[index]? = some dense) (placed : g.blocks.val[dense.val]? = some newBlock)
    (width : newBlock.instrs.val.length = oldBlock.instrs.val.length)
    (atIns : oldBlock.instrs.val[offset]? = some ins)
    {old new : U32} (isFailure : CoreToFullSsa.instrFailBlock ins = some old)
    (failureMapped : layout.ids.deref.val[old.val]? = some new)
    (valid : f.blocks.val[old.val]?.isSome = true) :
    layout.regionPc env.base env.shiftPc f.mod_atom.val (CoreToFullSsa.blockPc f env.base old.val) =
      CoreToFullSsa.blockPc g env.base new.val ∧
    (CoreToFullSsa.blockPc g env.base new.val ≤ CoreToFullSsa.blockPc g env.base dense.val + offset ↔
      CoreToFullSsa.blockPc f env.base old.val ≤ CoreToFullSsa.blockPc f env.base index + offset) := by
  cases atDestination : f.blocks.val[old.val]? with
  | none => simp [atDestination] at valid
  | some destination =>
    have bound := (List.getElem?_eq_some_iff.mp atDestination).1
    have widthBound := wf.blocksBound f atFn
    have range : old < UScalar.cast .U32 f.blocks.len := by scalar_tac
    have reaches := layout.edge_reachable atBlock reach range
      (.inl ⟨ins, List.mem_of_getElem? atIns, fail_is_edge isFailure⟩)
    obtain ⟨mappedDest, _, destIndex, destMap, destPlaced, _, _, _, _⟩ :=
      layout.retained atDestination reaches
    simp only [alloc.vec.Vec.deref, Slice.from_val] at failureMapped
    have equalDest := Option.some.inj (destMap.symm.trans failureMapped)
    rw [equalDest] at destIndex destPlaced
    obtain ⟨mappedIndex, _, currentIndex, indexMap, _, _, _, _, _⟩ := layout.retained atBlock reach
    have equalIndex := Option.some.inj (indexMap.symm.trans atMap)
    rw [equalIndex] at currentIndex
    refine ⟨layout.regionPc_entry env.base env.shiftPc atDestination reaches failureMapped, ?_⟩
    have offsetFits := Nat.le_of_lt (List.getElem?_eq_some_iff.mp atIns).1
    rw [block_before_offset placed (List.getElem?_eq_some_iff.mp destPlaced).1 (width ▸ offsetFits),
      block_before_offset atBlock bound offsetFits]
    exact retained_order _ _ currentIndex destIndex

/-- A retained primitive keeps its slot reads and writes. The block map
moves its failure edge and preserves the physical next instruction. -/
theorem relocated_primitive (env : RuEnv layout wf atFn replace before after)
    {index offset : Nat} {dense : U32} {oldBlock newBlock : ssa.SsaBlock} {ins changed : ssa.SsaInstr}
    (atBlock : f.blocks.val[index]? = some oldBlock) (reach : Reaches layout.graph index)
    (atMap : layout.ids.val[index]? = some dense) (placed : g.blocks.val[dense.val]? = some newBlock)
    (width : newBlock.instrs.val.length = oldBlock.instrs.val.length)
    (atIns : oldBlock.instrs.val[offset]? = some ins)
    (rename : opt.ir.instr_remap_blocks ins layout.ids.deref = ok changed)
    {left : PrimBlock} {right : Block}
    (lowerS : CoreToFullSsa.instr f env.base env.entry ins env.linkS = some (.prim left))
    (lowerT : CoreToFullSsa.instr g env.base env.entry changed env.linkT = some right) :
    right = rewriteBlock (layout.regionPc env.base env.shiftPc f.mod_atom.val) id (.prim left) ∧
      RelocatedCodeRegion.RowLayout (layout.regionPc env.base env.shiftPc)
        ⟨f.mod_atom.val, CoreToFullSsa.blockPc f env.base index + offset⟩ (.prim left) := by
  have modEq : g.mod_atom = f.mod_atom := by rw [layout.shape]
  have typesEq : g.val_types = f.val_types := by rw [layout.shape]
  obtain ⟨defs, uses⟩ := wf.instrBounds f oldBlock ins atFn
    (List.mem_of_getElem? atBlock) (List.mem_of_getElem? atIns)
  rcases CoreToFullSsa.instr_remap_body_info
      (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
        (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
      rename lowerS lowerT modEq (fun _ _ => by rw [typesEq]) defs uses
      env.info.literalEq (env.relCallee env.modAtom) env.info.exportIdEq
      (fun m idx existing lookup => by
        obtain ⟨renamed, found, signature, _⟩ :=
          env.info.funsRelS m idx existing (env.info.funsTables.1.symm ▸ lookup)
        exact ⟨renamed, env.info.funsTables.2 ▸ found, signature⟩) with
    ⟨oldBody, newBody, oldEq, rfl, op, dstS, dstT, args, failure⟩ |
    ⟨_, impossible, _, _⟩ |
    ⟨_, _, _, _, _, impossible, _, _⟩ |
    ⟨_, _, _, _, calls⟩ |
    ⟨_, _, _, _, _, _, impossible, _⟩ |
    ⟨_, _, _, _, _, _, _, _, impossible, _⟩
  · cases oldEq
    have dsts := dstS.trans dstT.symm
    have reads : left.args = newBody.args := by
      rcases args with ⟨eq, _⟩ | ⟨_, _, lhs, rhs⟩
      · exact eq
      · rw [lhs, rhs]
    have within := (List.getElem?_eq_some_iff.mp atIns).1
    let address := layout.regionPc env.base env.shiftPc f.mod_atom.val
    let pc := CoreToFullSsa.blockPc f env.base index + offset
    have fallthrough : address (pc + 1) = address pc + 1 := by
      dsimp only [address, pc]
      rw [Nat.add_assoc,
        layout.regionPc_offset env.base env.shiftPc atBlock reach atMap (show offset + 1 ≤ _ by omega),
        layout.regionPc_offset env.base env.shiftPc atBlock reach atMap (Nat.le_of_lt within),
        Nat.add_assoc]
    have side :
        newBody.failBlock = left.failBlock.map address ∧
        ∀ destination ∈ left.failBlock, address destination ≤ address pc ↔ destination ≤ pc := by
      cases lhs : left.failBlock <;> cases rhs : newBody.failBlock
      · exact ⟨rfl, by simp⟩
      · simp [lhs, rhs] at failure
      · simp [lhs, rhs] at failure
      · rename_i oldPc newPc
        simp only [lhs, rhs] at failure
        obtain ⟨old, new, isFailure, failureMapped, valid, rfl, rfl⟩ := failure
        obtain ⟨mappedPc, direction⟩ := relocated_failure env atBlock reach atMap placed width atIns
          isFailure failureMapped valid
        refine ⟨congrArg some mappedPc.symm, ?_⟩
        intro destination member
        have same : CoreToFullSsa.blockPc f env.base old.val = destination := by simpa using member
        subst destination
        have here := layout.regionPc_offset env.base env.shiftPc atBlock reach atMap (Nat.le_of_lt within)
        dsimp only [address, pc]
        rw [mappedPc, here]
        exact direction
    refine ⟨?_, fun _ => fallthrough, side.2, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
    have newBodyEq : newBody = {left with failBlock := left.failBlock.map address} := by
      cases left
      cases newBody
      simp only at op dsts reads side ⊢
      rw [← op, ← dsts, ← reads, side.1]
    rw [newBodyEq]
    simp [rewriteBlock, address]
  · cases impossible
  · cases impossible
  · rcases calls with ⟨impossible, _⟩ | ⟨_, _, impossible, _⟩ <;> cases impossible
  · cases impossible
  · cases impossible

end BeamcProofs.Opt.Extracted.RemoveUnreachable
