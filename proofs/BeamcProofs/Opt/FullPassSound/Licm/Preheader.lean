import BeamcProofs.Opt.FullPassSound.Licm.Production

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok spec_iff_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev Functions := alloc.vec.Vec ssa.SsaFunction
private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock
private abbrev Values := alloc.vec.Vec ssa.ValId
private abbrev BlockIds := alloc.vec.Vec U32

private theorem allocate_duplicate (functions : Functions) (fi : Usize) (fx : opt.facts.Facts)
    (cursor : Usize) (params fresh : Values) :
    opt.licm.preheader_loop3 functions fi fx cursor params fresh =
      opt.licm.preheader_loop1 functions fi fx cursor params fresh := rfl

private theorem retarget_duplicate (header : Usize) (outside : BlockIds) (cursor : Usize)
    (blocks : Blocks) (ph : Usize) :
    opt.licm.preheader_loop4 header outside cursor blocks ph =
      opt.licm.preheader_loop2 header outside cursor blocks ph := rfl

private theorem clone_params (params : Values) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params = ok params := by
  have clone := Slice.clone_spec (s := params.slice)
    (clone := ssa.ValId.Insts.CoreCloneClone.clone) (fun _ _ => rfl)
  obtain ⟨slice, run, rfl⟩ := (spec_iff_ok _ _).mp clone
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone params.slice) _ = _
  rw [run, bind_ok]

def emptyPreheader (ph header : Usize) (params : Values) : ssa.SsaBlock :=
  ⟨UScalar.cast .U32 ph, params, alloc.vec.Vec.new ssa.SsaInstr,
    .Jump (UScalar.cast .U32 header) params⟩

/-- An appended preheader is allocated after the old rows, with fresh
parameters forwarding to the old header. The actual retargeting scans
only the recorded list of outside predecessors. -/
structure AppendedPreheader (before after : ssa.SsaProgram) (fi header ph : Usize)
    (fx fx' : opt.facts.Facts) (outside : BlockIds) where
  source : ssa.SsaFunction
  originalHeader : ssa.SsaBlock
  grown : Functions
  fresh : Values
  updated : ssa.SsaFunction
  withPreheader : Blocks
  retargeted : Blocks
  notEntry : header ≠ 0#usize
  sourceRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.functions fi = ok source
  headerRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
    source.blocks header = ok originalHeader
  allocated : opt.licm.preheader_loop1 before.functions fi fx 0#usize originalHeader.params
    (alloc.vec.Vec.with_capacity _ originalHeader.params.len) = ok (grown, fx', fresh)
  updatedAt : grown.val[fi.val]? = some updated
  preheaderIndex : ph = updated.blocks.len
  appended : withPreheader.val = updated.blocks.val ++ [emptyPreheader ph header fresh]
  retarget : opt.licm.preheader_loop2 header outside 0#usize withPreheader ph = ok retargeted
  result : after = { before with functions := grown.set fi { updated with blocks := retargeted } }

private theorem appended_preheader_of_run {p p' : ssa.SsaProgram} {fi header ph : Usize}
    {fx fx' : opt.facts.Facts} {outside : BlockIds} {f : ssa.SsaFunction}
    (notEntry : header ≠ 0#usize)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f)
    (executed : (do
      let h ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) f.blocks header
      let allocation ← opt.licm.preheader_loop1 p.functions fi fx 0#usize h.params
        (alloc.vec.Vec.with_capacity _ h.params.len)
      let row ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) allocation.1 fi
      let base := row.1.blocks.len
      let blocks ← alloc.vec.Vec.push row.1.blocks (emptyPreheader base header allocation.2.2)
      let blocks' ← opt.licm.preheader_loop2 header outside 0#usize blocks base
      ok (some base, { p with functions := row.2 { row.1 with blocks := blocks' } }, allocation.2.1)) =
        ok (some ph, p', fx')) :
    Nonempty (AppendedPreheader p p' fi header ph fx fx' outside) := by
  rw [bind_eq_ok] at executed
  obtain ⟨originalHeader, headerRead, executed⟩ := executed
  rw [bind_eq_ok] at executed
  obtain ⟨⟨grown, changedFacts, params⟩, allocated, executed⟩ := executed
  rw [bind_eq_ok] at executed
  obtain ⟨⟨updated, put⟩, readUpdated, executed⟩ := executed
  change Std.bind (alloc.vec.Vec.push updated.blocks (emptyPreheader updated.blocks.len header params))
    _ = _ at executed
  rw [bind_eq_ok] at executed
  obtain ⟨blocks, pushed, executed⟩ := executed
  rw [bind_eq_ok] at executed
  obtain ⟨retargeted, retarget, executed⟩ := executed
  obtain ⟨bounded, found, rfl⟩ := vidx_mut_ok _ _ _ _ readUpdated
  cases Result.ok_injective executed
  exact ⟨⟨f, originalHeader, grown, params, updated, blocks, retargeted, notEntry, read,
    headerRead, allocated, List.getElem?_eq_some_iff.mpr ⟨bounded, found.symm⟩,
    rfl, push_ok _ _ _ pushed, retarget, rfl⟩⟩

/-- The pass's actual preheader decision is either exact reuse of a sole
jump predecessor or an appended block with the production allocation
and retarget operations. -/
inductive PreparedPreheader (p prepared : ssa.SsaProgram) (fi header ph : Usize)
    (fx fx' : opt.facts.Facts) (outside : BlockIds) : Prop where
  | reuse (predecessor : U32) (block : ssa.SsaBlock) (f : ssa.SsaFunction)
      (singleton : outside.len = 1#usize)
      (listed : outside.val[0]? = some predecessor)
      (phValue : ph = UScalar.cast .Usize predecessor)
      (function : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f)
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) f.blocks ph = ok block)
      (direct : opt.licm.only_jump_to block header = ok true)
      (unchanged : prepared = p) (sameFacts : fx' = fx)
  | append (built : Nonempty (AppendedPreheader p prepared fi header ph fx fx' outside))

theorem production_preheader {p prepared : ssa.SsaProgram} {fi header ph : Usize}
    {fx fx' : opt.facts.Facts} {members : opt.util.BitSet}
    (run : opt.licm.preheader p fi fx header members = ok (some ph, prepared, fx')) :
    ∃ f graph outside,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f ∧
      opt.cfg.build f = ok graph ∧
      opt.licm.preheader_loop0 header members graph (alloc.vec.Vec.new U32) 0#usize = ok outside ∧
      PreparedPreheader p prepared fi header ph fx fx' outside := by
  unfold opt.licm.preheader at run
  rw [bind_eq_ok] at run
  obtain ⟨f, read, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨graph, built, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨outside, filtered, run⟩ := run
  refine ⟨f, graph, outside, read, built, filtered, ?_⟩
  rw [bind_eq_ok] at run
  obtain ⟨empty, _, run⟩ := run
  cases empty
  swap
  · cases Result.ok_injective run
  simp only [Bool.false_eq_true, ite_false] at run
  split at run
  · rename_i single
    rw [bind_eq_ok] at run
    obtain ⟨pred, listed, run⟩ := run
    simp only [lift, bind_ok, read] at run
    rw [bind_eq_ok] at run
    obtain ⟨block, observed, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨direct, directRead, run⟩ := run
    cases direct
    · simp only [Bool.false_eq_true, ite_false] at run
      split at run
      · cases Result.ok_injective run
      · rename_i notEntry
        apply PreparedPreheader.append
        apply appended_preheader_of_run notEntry read
        simp only [clone_params, bind_ok] at run
        exact run
    · cases Result.ok_injective run
      obtain ⟨bound, actual⟩ := vidx_ok _ _ _ listed
      exact .reuse pred block f single (List.getElem?_eq_some_iff.mpr ⟨bound, actual.symm⟩)
        rfl read observed directRead rfl rfl
  · split at run
    · cases Result.ok_injective run
    · rename_i notEntry
      apply PreparedPreheader.append
      apply appended_preheader_of_run notEntry read
      simp only [read, bind_ok, clone_params, allocate_duplicate, retarget_duplicate, lift] at run
      exact run


private theorem preheader_predecessor_row {graph : opt.cfg.Cfg} {header : Usize}
    {members : opt.util.BitSet} {outside : BlockIds}
    (run : opt.licm.preheader_loop0 header members graph (alloc.vec.Vec.new _) 0#usize = ok outside) :
    ∃ preds, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) graph.preds header =
      ok preds := by
  unfold opt.licm.preheader_loop0 at run
  refine Extracted.loop_partial _ (fun _ => True)
    (fun _ => ∃ preds, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) graph.preds header =
      ok preds) ?_ _ True.intro _ run
  rintro ⟨acc, cursor⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro result done
  simp only [opt.licm.preheader_loop0.body, bind_eq_ok] at done
  obtain ⟨preds, read, _⟩ := done
  exact ⟨preds, read⟩

/-- Every recorded row is an actual predecessor, is reachable, and is
outside the loop. Conversely every such predecessor is recorded. -/
theorem production_preheader_predecessors {graph : opt.cfg.Cfg} {header : Usize}
    {members : opt.util.BitSet} {outside : BlockIds}
    (run : opt.licm.preheader_loop0 header members graph (alloc.vec.Vec.new _) 0#usize = ok outside)
    (pred : U32) :
    pred ∈ outside.val ↔
      (∃ preds, graph.preds.val[header.val]? = some preds ∧ pred ∈ preds.val) ∧
      opt.util.BitSet.contains members (UScalar.cast .Usize pred) = ok false ∧
      opt.cfg.Cfg.reachable graph (UScalar.cast .Usize pred) = ok true := by
  obtain ⟨preds, row⟩ := preheader_predecessor_row run
  obtain ⟨valid, found⟩ := vidx_ok _ _ _ row
  have lookup : graph.preds.val[header.val]? = some preds :=
    List.getElem?_eq_some_iff.mpr ⟨valid, found.symm⟩
  rw [production_preheader_filter row run, List.mem_filter, lookup]
  simp [reachableOutside]

/-- The loop scan and preheader selection use the same actual source
function and the same rebuilt block graph. -/
theorem HoistRound.preheader_origin {fi : Usize} {input output : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi input output fx fx') :
    ∃ outside,
      opt.licm.preheader_loop0 round.header round.body round.graph
        (alloc.vec.Vec.new U32) 0#usize = ok outside ∧
      PreparedPreheader input round.prepared fi round.header round.preheader fx fx' outside := by
  obtain ⟨f, graph, outside, read, built, scanned, prepared⟩ := production_preheader round.prepare
  have input : f = round.source := Result.ok_injective (read.symm.trans round.sourceRead)
  subst f
  have same : graph = round.graph := Result.ok_injective (built.symm.trans round.built)
  exact ⟨outside, same ▸ scanned, prepared⟩

end BeamcProofs.Opt.FullPassSound.Licm
