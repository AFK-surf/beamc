import BeamcProofs.Opt.FullPassSound.Dce.EdgeSweep

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Extracted.InstDce (parameter_keep_mask selectArguments)

local elab "instDceProof%" helper:ident : term => do
  let mod := `BeamcProofs.Opt.Extracted.InstDce
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore mod (mod.append helper.getId))

private abbrev edge_rewrite_projection := instDceProof% edge_rewrite_projection
private abbrev any_dead_parameter := instDceProof% any_dead_parameter

private def parametersAt (blocks : Blocks) (index : Nat) : Option (List ssa.ValId) :=
  blocks.val[index]?.map (·.params.val)

def filteredAt (live : opt.util.BitSet) (params : List ssa.ValId)
    (args : Option (List ssa.ValId)) : Option (List ssa.ValId) :=
  args.map (fun values => selectArguments values (params.map (fun id => bmem live id.val))
    values.length)

private theorem param_update_frame {blocks : Blocks} {cursor : Usize}
    {old : ssa.SsaBlock} (inside : cursor.val < blocks.val.length)
    (read : old = blocks.val[cursor.val]) (params : alloc.vec.Vec ssa.ValId) :
    let updated := blocks.set cursor { old with params }
    shapes updated = shapes blocks ∧
      (∀ pred arm, argumentsAt updated pred arm = argumentsAt blocks pred arm) ∧
      (∀ i, cursor.val ≠ i → parametersAt updated i = parametersAt blocks i) := by
  constructor
  · simp only [shapes, alloc.vec.Vec.set_val_eq, List.map_set, Function.comp_apply]
    have bound : cursor.val < (shapes blocks).length := by simpa [shapes] using inside
    have previous : (shapes blocks)[cursor.val]'bound = termShape old.term := by
      simp only [shapes, List.getElem_map, ← read, Function.comp_apply]
    change (shapes blocks).set cursor.val (termShape old.term) = shapes blocks
    rw [← previous, List.set_getElem_self]
  · refine ⟨?_, ?_⟩
    · intro pred arm
      by_cases same : cursor.val = pred
      · subst pred
        simp only [argumentsAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside,
          List.getElem?_eq_getElem inside, ← read, Option.bind_some]
      · simp only [argumentsAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne same]
    · intro i other
      simp only [parametersAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other]

private theorem sweptArm_iff {f : ssa.SsaFunction} {edges : IncomingEdges}
    (origin : ∀ dest edge, edge ∈ incomingAt edges dest ↔
      IncomingOrigin f.blocks.val f.blocks.val.length dest edge)
    {pred : Nat} {block : ssa.SsaBlock} (read : f.blocks.val[pred]? = some block)
    (supported : noSwitch block.term) {arm : U32} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId}
    (numbered : (arm, target, args) ∈ referenceArms block.term)
    (fit : f.blocks.val.length ≤ 2 ^ 32) (dest : Nat) (destInside : dest < f.blocks.val.length) :
    sweptArm (incomingAt edges dest) pred arm = true ↔ dest = target.val := by
  constructor
  · intro used
    obtain ⟨⟨i, a⟩, member, same⟩ := List.any_eq_true.mp used
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨index, tag⟩ := same
    subst a
    obtain ⟨_, _, found, destination, atFound, atDest, listed⟩ := (origin dest (i, arm)).mp member
    change f.blocks.val[i.val]? = some found at atFound
    rw [index, read] at atFound
    cases Option.some.inj atFound
    obtain ⟨values, atArm⟩ := (lists_reference_arm supported).mp listed
    rw [reference_arm_destination atArm numbered] at atDest
    exact atDest.symm
  · intro same
    have within := (List.getElem?_eq_some_iff.mp read).1
    have bound : pred < 2 ^ UScalarTy.U32.numBits := by
      change pred < 2 ^ 32
      omega
    let i : U32 := UScalar.ofNatCore pred bound
    have index : i.val = pred := UScalar.ofNatCore_val_eq bound
    refine List.any_eq_true.mpr ⟨(i, arm), (origin _ _).mpr ?_, ?_⟩
    · refine ⟨destInside, by simpa only [index] using within, block, target, ?_, same.symm, ?_⟩
      · change f.blocks.val[i.val]? = some block
        rwa [index]
      · exact (lists_reference_arm supported).mpr ⟨args, numbered⟩
    · simp [index]

/-- A numbered normal edge with its original parameter row. -/
structure NormalArm (f : ssa.SsaFunction) where
  pred : Nat
  predecessor : ssa.SsaBlock
  predAt : f.blocks.val[pred]? = some predecessor
  arm : U32
  dest : ssa.BlockId
  args : alloc.vec.Vec ssa.ValId
  listed : (arm, dest, args) ∈ referenceArms predecessor.term
  destination : ssa.SsaBlock
  destAt : f.blocks.val[dest.val]? = some destination

abbrev usesMask {f : ssa.SsaFunction} (live : opt.util.BitSet) (query : NormalArm f) : Prop :=
  query.destination.params.val.any (fun id => !bmem live id.val) = true

/-- The parameter pass preserves each control instruction except for its normal
edge arguments. A destination's original parameter row determines the argument mask. -/
theorem parameter_sweep {source target : ssa.SsaFunction} (selection : Selection source target)
    (fit : source.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ source.blocks.val, noSwitch block.term) :
    shapes target.blocks = shapes source.blocks ∧
      ∀ query : NormalArm source, argumentsAt target.blocks query.pred query.arm =
        if query.dest.val ≠ 0 ∧ usesMask selection.live query
        then filteredAt selection.live query.destination.params.val
          (argumentsAt source.blocks query.pred query.arm)
        else argumentsAt source.blocks query.pred query.arm := by
  classical
  obtain ⟨_, unique, origins⟩ := production_incoming_edges fit supported selection.incoming
  have stage := Extracted.InstDce.sweep_blocks selection.instructions
  have sweptShape : shapes selection.swept = shapes source.blocks := by
    apply List.ext_getElem?
    intro i
    simp only [shapes, List.getElem?_map]
    cases read : source.blocks.val[i]? with
    | none =>
      have absent : selection.swept.val[i]? = none :=
        List.getElem?_eq_none (stage.1 ▸ List.getElem?_eq_none_iff.mp read)
      simp [absent]
    | some block =>
      obtain ⟨next, atNext, same, _⟩ := stage.2 i block read
      rw [atNext, Option.map_some, Option.map_some, same]
      rfl
  have sweptParams (i : Nat) :
      parametersAt selection.swept i = parametersAt source.blocks i := by
    unfold parametersAt
    cases read : source.blocks.val[i]? with
    | none =>
      have absent : selection.swept.val[i]? = none :=
        List.getElem?_eq_none (stage.1 ▸ List.getElem?_eq_none_iff.mp read)
      simp [absent]
    | some block =>
      obtain ⟨next, atNext, same, _⟩ := stage.2 i block read
      rw [atNext, Option.map_some, Option.map_some, same]
  have sweptArgs (query : NormalArm source) :
      argumentsAt selection.swept query.pred query.arm =
        argumentsAt source.blocks query.pred query.arm := by
    obtain ⟨next, atNext, same, _⟩ := stage.2 query.pred query.predecessor query.predAt
    simp only [argumentsAt, query.predAt, atNext, Option.bind_some]
    rw [same]
  let live := selection.live
  let expected (query : NormalArm source) (cursor : Nat) :=
    if query.dest.val ≠ 0 ∧ query.dest.val < cursor ∧ usesMask live query
    then filteredAt live query.destination.params.val
      (argumentsAt source.blocks query.pred query.arm)
    else argumentsAt source.blocks query.pred query.arm
  let invariant (current : Blocks) (cursor : Nat) : Prop :=
    shapes current = shapes source.blocks ∧ 0 < cursor ∧
      (∀ i, cursor ≤ i → parametersAt current i = parametersAt source.blocks i) ∧
      ∀ query : NormalArm source, argumentsAt current query.pred query.arm = expected query cursor
  have noUpdate (query : NormalArm source) (cursor : Nat) (other : cursor ≠ query.dest.val) :
      expected query (cursor + 1) = expected query cursor := by
    have equiv : query.dest.val < cursor + 1 ↔ query.dest.val < cursor := by omega
    simp only [expected, equiv]
  have full := selection.parameters
  unfold opt.rewrite.dce_loop4 at full
  refine Extracted.loop_partial _
    (fun (current, cursor, _) => invariant current cursor.val)
    (fun output => shapes output = shapes source.blocks ∧
      ∀ query : NormalArm source, argumentsAt output query.pred query.arm =
        if query.dest.val ≠ 0 ∧ usesMask live query then
          filteredAt live query.destination.params.val (argumentsAt source.blocks query.pred query.arm)
        else argumentsAt source.blocks query.pred query.arm) ?_ _ ?_ _ full
  swap
  · refine ⟨sweptShape, by simp, fun i _ => sweptParams i, ?_⟩
    intro query
    rw [sweptArgs]
    have unprocessed : ¬ (query.dest.val ≠ 0 ∧ query.dest.val < 1 ∧ usesMask live query) := by omega
    change _ = expected query 1
    exact (ite_eq_right unprocessed).symm
  rintro ⟨current, cursor, flags⟩ ⟨sameShape, positive, unread, previous⟩
  have lengthEq : current.val.length = source.blocks.val.length := by
    simpa [shapes] using congrArg List.length sameShape
  constructor
  · intro output step
    simp only [opt.rewrite.dce_loop4.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨dead, _, step⟩ := step
      cases dead <;> simp [bind_eq_ok] at step
    · rename_i finished
      cases Result.ok_injective step
      have reached : current.val.length ≤ cursor.val := by simpa using finished
      refine ⟨sameShape, ?_⟩
      intro query
      have inside := (List.getElem?_eq_some_iff.mp query.destAt).1
      have processed : query.dest.val < cursor.val := by omega
      simpa only [expected, processed, true_and] using previous query
  · rintro ⟨output, next, flags'⟩ step
    simp only [opt.rewrite.dce_loop4.body] at step
    split at step
    · rename_i started
      have inside : cursor.val < current.val.length := by simpa using started
      rw [bind_eq_ok] at step
      obtain ⟨dead, scan, step⟩ := step
      have atCurrent : current.val[cursor.val]? = some current.val[cursor.val] :=
        List.getElem?_eq_getElem inside
      have readCursor : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
          current cursor = ok current.val[cursor.val] := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atCurrent]
      have priorParams := unread cursor.val (Nat.le_refl _)
      have sameDestParams (query : NormalArm source) (same : cursor.val = query.dest.val) :
          current.val[cursor.val].params.val = query.destination.params.val := by
        dsimp [parametersAt] at priorParams
        have sourceRead : source.blocks.val[cursor.val]? = some query.destination := by
          rw [same]
          exact query.destAt
        rw [atCurrent, sourceRead] at priorParams
        exact Option.some.inj priorParams
      cases dead
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨following, bumped, rest⟩ := step
        have sameNext := ControlFlow.cont.inj (Result.ok_injective rest)
        simp only [Prod.mk.injEq] at sameNext
        obtain ⟨rfl, rfl, rfl⟩ := sameNext
        have nextAt := add1_ok _ _ bumped
        change invariant current following.val
        rw [nextAt]
        refine ⟨sameShape, by omega, fun i after => unread i (by omega), ?_⟩
        intro query
        rw [previous query]
        by_cases same : cursor.val = query.dest.val
        · have allLive := any_dead_parameter readCursor scan
          rw [sameDestParams query same] at allLive
          have notUsed : ¬ usesMask live query := by
            change ¬ (query.destination.params.val.any (fun id => !bmem live id.val) = true)
            rw [← allLive]
            decide
          simp only [expected, notUsed, and_false, ite_false]
        · exact (noUpdate query _ same).symm
      · simp only [↓reduceIte] at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨block, put⟩, read, step⟩ := step
        obtain ⟨bounded, atBlock, rfl⟩ := vidx_mut_ok _ _ _ _ read
        let cleared := current.set cursor { block with params := alloc.vec.Vec.new ssa.ValId }
        change (do
          let empty ← alloc.vec.Vec.resize core.clone.CloneBool flags 0#usize false
          let (mask, params) ← opt.rewrite.dce_loop4_loop1 live empty 0#usize block.params
            (alloc.vec.Vec.new ssa.ValId)
          let (b, put) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) cleared cursor
          let incoming ← alloc.vec.Vec.index _ selection.edges cursor
          let out ← opt.rewrite.dce_loop4_loop2 (put { b with params }) mask incoming 0#usize
          let following ← cursor + 1#usize
          ok (cont (out, following, mask))) = ok (cont (output, next, flags')) at step
        rw [bind_eq_ok] at step
        obtain ⟨empty, reset, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨⟨mask, params⟩, prune, step⟩ := step
        change (do
          let (b, put) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) cleared cursor
          let incoming ← alloc.vec.Vec.index _ selection.edges cursor
          let out ← opt.rewrite.dce_loop4_loop2 (put { b with params }) mask incoming 0#usize
          let following ← cursor + 1#usize
          ok (cont (out, following, mask))) = ok (cont (output, next, flags')) at step
        rw [bind_eq_ok] at step
        obtain ⟨⟨b, put⟩, reread, step⟩ := step
        obtain ⟨bounded', atCleared, rfl⟩ := vidx_mut_ok _ _ _ _ reread
        let rebound := cleared.set cursor { b with params }
        change (do
          let incoming ← alloc.vec.Vec.index _ selection.edges cursor
          let out ← opt.rewrite.dce_loop4_loop2 rebound mask incoming 0#usize
          let following ← cursor + 1#usize
          ok (cont (out, following, mask))) = ok (cont (output, next, flags')) at step
        rw [bind_eq_ok] at step
        obtain ⟨incoming, readEdges, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨updated, rewrite, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨following, bumped, rest⟩ := step
        have sameNext := ControlFlow.cont.inj (Result.ok_injective rest)
        simp only [Prod.mk.injEq] at sameNext
        obtain ⟨rfl, rfl, rfl⟩ := sameNext
        obtain ⟨rowBound, rowAt⟩ := vidx_ok _ _ _ readEdges
        have contents : incomingAt selection.edges cursor.val = incoming.val := by
          simp only [incomingAt, List.getElem?_eq_getElem rowBound, ← rowAt, Option.map_some,
            Option.getD_some]
        obtain ⟨firstShape, firstArgs, firstParams⟩ :=
          param_update_frame bounded atBlock (alloc.vec.Vec.new ssa.ValId)
        obtain ⟨secondShape, secondArgs, secondParams⟩ :=
          param_update_frame bounded' atCleared params
        have reboundShape : shapes rebound = shapes source.blocks :=
          secondShape.trans (firstShape.trans sameShape)
        obtain ⟨finalShape, finalArgs⟩ := filter_incoming_row
          (contents ▸ unique cursor.val) (noSwitch_of_shapes supported reboundShape) rewrite
        have finalParams := edge_rewrite_projection (fun a => a.params.val) (fun _ _ => rfl) rewrite
        change invariant updated following.val
        rw [add1_ok _ _ bumped]
        refine ⟨finalShape.trans reboundShape, by omega, ?_, ?_⟩
        · intro i later
          have stable : parametersAt updated i = parametersAt rebound i := by
            simpa only [parametersAt, List.getElem?_map] using
              congrArg (fun rows : List (List ssa.ValId) => rows[i]?) finalParams
          rw [stable, secondParams i (by omega), firstParams i (by omega)]
          exact unread i (by omega)
        · intro query
          specialize finalArgs query.pred query.arm
          rw [secondArgs, firstArgs, ← contents, previous query] at finalArgs
          have test := sweptArm_iff origins query.predAt
            (supported query.predecessor (List.mem_of_getElem? query.predAt)) query.listed fit cursor.val
            (by omega)
          by_cases same : cursor.val = query.dest.val
          · have found := any_dead_parameter readCursor scan
            rw [sameDestParams query same] at found
            have used : usesMask live query := found.symm
            have emptyMask : empty.val = [] := by
              have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool flags 0#usize false rfl
              rw [reset] at spec
              simpa [List.resize] using (WP.spec_ok empty).mp spec
            have sameParams : block.params.val = query.destination.params.val :=
              (congrArg (fun b : ssa.SsaBlock => b.params.val) atBlock).trans
                (sameDestParams query same)
            have maskBits := (parameter_keep_mask live block.params emptyMask prune).1
            rw [sameParams] at maskBits
            have notEntry : query.dest.val ≠ 0 := by omega
            have hit := test.mpr same
            rw [hit, ite_eq_left rfl, maskBits] at finalArgs
            have beforeMask : ¬ (query.dest.val ≠ 0 ∧ query.dest.val < cursor.val ∧
                usesMask live query) := by omega
            have afterMask : query.dest.val ≠ 0 ∧ query.dest.val < cursor.val + 1 ∧
                usesMask live query := ⟨notEntry, by omega, used⟩
            unfold expected at finalArgs ⊢
            rw [ite_eq_right beforeMask] at finalArgs
            rw [ite_eq_left afterMask]
            exact finalArgs
          · have missed : sweptArm (incomingAt selection.edges cursor.val) query.pred query.arm ≠ true :=
              fun hit => same (test.mp hit)
            simpa [missed, noUpdate query _ same] using finalArgs
    · simp at step

end BeamcProofs.Opt.FullPassSound.Dce
