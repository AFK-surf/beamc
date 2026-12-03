import BeamcProofs.Opt.Extracted.SpecLoopRecovery
import BeamcProofs.Opt.Extracted.SpecLoopFast

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (Blocks Instructions Values open_row read_row)
open MergeBlocks (clone_block clone_vals)

theorem clone_keeps_reds {map : alloc.vec.Vec U32} {source target : Instructions}
    (run : opt.spec.build_resume_loop4_loop0 map source 0#usize = ok target) :
    ∀ (index : Nat) count, source.val[index]? = some (.RedsCheck count) →
      target.val[index]? = some (.RedsCheck count) := by
  let keeps (rows : Instructions) := ∀ (index : Nat) count, source.val[index]? = some (.RedsCheck count) →
    rows.val[index]? = some (.RedsCheck count)
  unfold opt.spec.build_resume_loop4_loop0 at run
  refine loop_partial _ (fun (cur, _) => keeps cur) keeps ?_ _ (fun _ _ read => read) _ run
  rintro ⟨cur, i⟩ prior
  constructor
  · intro out stop
    simp only [opt.spec.build_resume_loop4_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨out, j⟩ step
    simp only [opt.spec.build_resume_loop4_loop0.body] at step
    split at step
    · obtain ⟨⟨instr, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨readHere, rfl⟩ := open_row read
      obtain ⟨rewritten, remapped, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro index count original
      rw [alloc.vec.Vec.set_val_eq]
      by_cases selected : index = i.val
      · subst index
        have stays := Option.some.inj (readHere.symm.trans (prior _ _ original))
        rw [stays, remap_reds_check] at remapped
        cases Result.ok_injective remapped
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp readHere).1
      · rw [List.getElem?_set_ne (Ne.symm selected)]
        exact prior index count original
    · cases Result.ok_injective step

/-- Each selected region block is copied to its actual remapped identifier.
Its old parameters, remapped instruction and terminator rows, and reduction
checks can all be traced to the source block. -/
structure ClonedBlock (map : alloc.vec.Vec U32) (index : Usize) (source target : ssa.SsaBlock) where
  id : map.val[index.val]? = some target.id
  params : target.params = source.params
  instructions : opt.spec.build_resume_loop4_loop0 map source.instrs 0#usize = ok target.instrs
  term : opt.ir.term_remap_blocks source.term map.deref = ok target.term

theorem ClonedBlock.reds {map : alloc.vec.Vec U32} {i : Usize} {source target : ssa.SsaBlock}
    (clone : ClonedBlock map i source target) {pc : Nat} {count : U32}
    (check : source.instrs.val[pc]? = some (.RedsCheck count)) :
    target.instrs.val[pc]? = some (.RedsCheck count) :=
  clone_keeps_reds clone.instructions pc count check

inductive ClonedRegion (region : opt.util.BitSet) (source : Blocks) (map : alloc.vec.Vec U32)
    (front : List ssa.SsaBlock) : Usize → List ssa.SsaBlock → Prop where
  | initial : ClonedRegion region source map front 0#usize front
  | skip {i j rows} : ClonedRegion region source map front i rows →
      opt.util.BitSet.contains region i = ok false → i + 1#usize = ok j → ClonedRegion region source map front j rows
  | copy {i j rows original copied} : ClonedRegion region source map front i rows →
      opt.util.BitSet.contains region i = ok true → source.val[i.val]? = some original →
      ClonedBlock map i original copied → i + 1#usize = ok j →
      ClonedRegion region source map front j (rows ++ [copied])

theorem clone_region {region : opt.util.BitSet} {source front out : Blocks} {map : alloc.vec.Vec U32}
    (run : opt.spec.build_resume_loop4 region source source.len map 0#usize front = ok out) :
    ClonedRegion region source map front.val source.len out.val := by
  unfold opt.spec.build_resume_loop4 at run
  refine loop_partial _ (fun (i, cur) => i ≤ source.len ∧ ClonedRegion region source map front.val i cur.val)
    (fun cur => ClonedRegion region source map front.val source.len cur.val)
    ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨i, cur⟩ ⟨within, prior⟩
  constructor
  · intro result stop
    simp only [opt.spec.build_resume_loop4.body, clone_block, bind_ok] at stop
    split at stop
    · obtain ⟨contains, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases contains <;> simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      exact le_antisymm within (le_of_not_gt outside) ▸ prior
  · rintro ⟨next, blocks⟩ step
    simp only [opt.spec.build_resume_loop4.body, clone_block, bind_ok] at step
    split at step
    · rename_i inside
      obtain ⟨contains, member, step⟩ := (bind_eq_ok _ _ _).mp step
      cases contains <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
      · obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have moved := add1_ok _ _ inc
        exact ⟨by scalar_tac, .skip prior member inc⟩
      · obtain ⟨original, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, number, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, code, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, term, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have moved := add1_ok _ _ inc
        refine ⟨by scalar_tac, ?_⟩
        rw [push_ok _ _ _ pushed]
        exact .copy prior member (read_row read) ⟨read_row number, rfl, code, term⟩ inc
    · cases Result.ok_injective step

/-- The resume clone has a fresh function id, receives its header
parameters and captured values in order, and copies the actual reached
region behind a remapped entry. -/
structure Resume (p q : ssa.SsaProgram) (fi h worker : Usize) (region : opt.util.BitSet)
    (outer : Slice ssa.ValId) (contexts : Slice Usize) where
  source : ssa.SsaFunction
  sourceAt : p.functions.val[fi.val]? = some source
  freshWorker : worker = p.functions.len
  target : ssa.SsaFunction
  functions : q.functions.val = p.functions.val ++ [target]
  targetId : target.id = UScalar.cast .U32 worker
  convention : target.conv = .UnboxedWorker
  returns : target.ret_types = source.ret_types
  freshParams : Values
  params : Values
  parameters : params.val = freshParams.val ++ outer.val
  entryCode : Instructions
  jumpArgs : Values
  label : ssa.BlockId
  blockMap : alloc.vec.Vec U32
  headerLabel : blockMap.val[h.val]? = some label
  remapped : Blocks
  clones : ClonedRegion region source.blocks blockMap
    [⟨0#u32, params, entryCode, .Jump label jumpArgs⟩] source.blocks.len remapped.val
  exceptional : ssa.BlockId
  blockLayout : target.blocks.val = if contexts.val.isEmpty then remapped.val else
    remapped.val ++ [⟨exceptional, alloc.vec.Vec.new ssa.ValId, alloc.vec.Vec.new ssa.SsaInstr, .Unreachable⟩]

set_option maxHeartbeats 1400000 in
theorem build_resume_production {p q : ssa.SsaProgram} {fi h worker : Usize} {region : opt.util.BitSet}
    {outer : Slice ssa.ValId} {contexts : Slice Usize} {facts updated : opt.facts.Facts}
    (run : opt.spec.build_resume p fi facts h region outer contexts = ok (worker, q, updated)) :
    Nonempty (Resume p q fi h worker region outer contexts) := by
  simp only [opt.spec.build_resume, clone_vals, DualAbi.val_types_clone, lift, bind_ok] at run
  obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨blockMap, exceptional⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  iterate 3
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, freshParams⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨params, joined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, entryCode, jumpArgs⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, atHeader, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨front, entry, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨remapped, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨empty, check, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, completed, run⟩ := (bind_eq_ok _ _ _).mp run
  have entryRows := push_ok _ _ _ entry
  have clones := clone_region cloned
  change front.val = [⟨0#u32, params, entryCode, .Jump label jumpArgs⟩] at entryRows
  rw [entryRows] at clones
  have emptyFlag : empty = contexts.val.isEmpty := by
    cases h : contexts.val <;> simpa [core.slice.Slice.is_empty, h] using (Result.ok_injective check).symm
  have layout : _ := completed
  rw [emptyFlag] at layout
  have rowLayout : _ := layout
  clear layout
  iterate 2
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  iterate 5
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  refine ⟨{
    source
    sourceAt := read_row read
    freshWorker := rfl
    target := _
    functions := push_ok _ _ _ appended
    targetId := rfl
    convention := rfl
    returns := rfl
    freshParams
    params
    parameters := append_values joined
    entryCode
    jumpArgs
    label
    blockMap
    headerLabel := read_row atHeader
    remapped
    clones
    exceptional
    blockLayout := ?_ }⟩
  split at rowLayout
  · rename_i noContext
    cases Result.ok_injective rowLayout
    simp [noContext]
  · rename_i hasContext
    rw [ite_eq_right hasContext]
    exact push_ok _ _ _ rowLayout

end BeamcProofs.Opt.Extracted.SpecLoop
