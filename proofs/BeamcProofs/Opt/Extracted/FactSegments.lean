import BeamcProofs.Opt.Extracted.FactExecutable
import BeamcProofs.Opt.Extracted.FactDominatorReach
import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePaths

namespace BeamcProofs.Opt.Extracted.FactSegments

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize edgeOf push_ok termTargets vidx_ok)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableEdge ExecutableRun)
open BeamcProofs.Opt.FullPassSound.Gvn

private theorem layout_at {f : ssa.SsaFunction} {row : Nat} {block : ssa.SsaBlock}
    (found : f.blocks.val[row]? = some block) :
    ∃ later, f.blocks.val = f.blocks.val.take row ++ block :: later ∧ (f.blocks.val.take row).length = row := by
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  have joined := List.take_append_drop row f.blocks.val
  rw [List.drop_eq_getElem_cons inside, atIndex] at joined
  exact ⟨f.blocks.val.drop (row + 1), joined.symm, by simp [Nat.min_eq_left (Nat.le_of_lt inside)]⟩

private theorem switch_targets {cases : alloc.vec.Vec ssa.SwitchCase}
    {initial final : alloc.vec.Vec (U32 × U32)}
    (run : opt.ir.term_arms_loop cases initial 0#usize = ok final) :
    final.val.map Prod.snd = initial.val.map Prod.snd ++ cases.val.map (·.target) := by
  unfold opt.ir.term_arms_loop at run
  refine loop_partial _
    (fun s : alloc.vec.Vec (U32 × U32) × Usize =>
      s.1.val.map Prod.snd = initial.val.map Prod.snd ++ (cases.val.take s.2.val).map (·.target))
    (fun output => output.val.map Prod.snd = initial.val.map Prod.snd ++ cases.val.map (·.target))
    ?_ _ (by simp) _ run
  rintro ⟨out, cursor⟩ prior
  constructor
  · intro result stopped
    simp only [opt.ir.term_arms_loop.body] at stopped
    split at stopped
    · simp [lift, bind_ok, bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have finished : cases.val.length ≤ cursor.val := by simpa using outside
      simpa [List.take_of_length_le finished] using prior
  · rintro ⟨next, i⟩ advanced
    simp only [opt.ir.term_arms_loop.body] at advanced
    split at advanced
    · simp only [lift, bind_ok] at advanced
      obtain ⟨_, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
      change next.val.map Prod.snd = initial.val.map Prod.snd ++ (cases.val.take i.val).map (·.target)
      rw [push_ok _ _ _ pushed, List.map_append, prior, add1_ok _ _ moved,
        List.take_succ_eq_append_getElem inside, ← atIndex, List.map_append, List.append_assoc]
      rfl
    · cases Result.ok_injective advanced

/-- The arm enumeration only adds the corresponding source CFG targets. -/
theorem arm_targets {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × U32)}
    (ran : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) :
    arms.val.map Prod.snd = termTargets term := by
  cases term <;> simp only [opt.ir.term_arms, termTargets] at ran ⊢
  all_goals try solve
    | cases Result.ok_injective ran
      rfl
  case Jump =>
    simp [push_ok _ _ _ ran]
  case Branch =>
    obtain ⟨_, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp [push_ok _ _ _ ran, push_ok _ _ _ pushed]
  case Switch =>
    obtain ⟨_, scanned, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp [push_ok _ _ _ ran, switch_targets scanned]

private theorem segment_count_append (before after : List ssa.SsaBlock) :
    segmentCount (before ++ after) = segmentCount before + segmentCount after := by
  simp [segmentCount, List.sum_append]

private theorem segment_count_take_mono (blocks : List ssa.SsaBlock) {a b : Nat}
    (ordered : a ≤ b) : segmentCount (blocks.take a) ≤ segmentCount (blocks.take b) := by
  have prefixAt : (blocks.take b).take a = blocks.take a := by
    rw [List.take_take, Nat.min_eq_left ordered]
  have joined := congrArg segmentCount (List.take_append_drop a (blocks.take b))
  rw [prefixAt, segment_count_append] at joined
  omega

private theorem side_count_take_le (code : List ssa.SsaInstr) (index : Nat) :
    sideExitCount (code.take index) ≤ sideExitCount code := by
  have add := congrArg sideExitCount (List.take_append_drop index code)
  simp only [sideExitCount, List.filter_append, List.length_append] at add
  unfold sideExitCount
  omega

private theorem side_count_next {code : List ssa.SsaInstr} {index : Nat} {ins : ssa.SsaInstr}
    (found : code[index]? = some ins) :
    sideExitCount (code.take (index + 1)) = sideExitCount (code.take index) + (edgeOf ins).isSome.toNat := by
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.take_succ_eq_append_getElem inside, atIndex]
  cases side : edgeOf ins <;> simp [sideExitCount, side]

private theorem count_fits {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) : segmentCount f.blocks.val < 2 ^ 32 := by
  have total := (production_segments built).2.2.1
  rw [numberBlocks_total, Nat.zero_add] at total
  exact total ▸ graph.total.bv.isLt

/-- The original block owning a segment. Segments in a block range over its
entry and the continuations following its side exits. -/
def Owns (f : ssa.SsaFunction) (row : Nat) (segment : U32) : Prop :=
  segmentCount (f.blocks.val.take row) ≤ segment.val ∧
    segment.val < segmentCount (f.blocks.val.take (row + 1))

theorem Owns.unique {f : ssa.SsaFunction} {left right : Nat} {segment : U32}
    (a : Owns f left segment) (b : Owns f right segment) : left = right := by
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with earlier | later
  · exact Nat.not_lt_of_ge ((segment_count_take_mono f.blocks.val earlier).trans b.1) a.2
  · exact Nat.not_lt_of_ge ((segment_count_take_mono f.blocks.val later).trans a.1) b.2

private theorem point_owns {f : ssa.SsaFunction} {block : ssa.SsaBlock} {row column : Nat} {segment : U32}
    (found : f.blocks.val[row]? = some block)
    (numeric : segment.val = segmentCount (f.blocks.val.take row) +
      sideExitCount (block.instrs.val.take column)) : Owns f row segment := by
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  have upper := side_count_take_le block.instrs.val column
  refine ⟨by omega, ?_⟩
  rw [numeric, List.take_succ_eq_append_getElem inside, atIndex, segment_count_append]
  simp [segmentCount]
  omega

private theorem entry_owns {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {row : Nat}
    {block : ssa.SsaBlock} (built : opt.cfg.build_seg f = ok graph) (found : f.blocks.val[row]? = some block) :
    ∃ segment, graph.seg_start.val[row]? = some segment ∧
      segment.val = segmentCount (f.blocks.val.take row) ∧ Owns f row segment := by
  obtain ⟨_, shape, index⟩ := layout_at found
  obtain ⟨segment, got, value⟩ := production_block_entry_segment built shape
  exact ⟨segment, by simpa only [index] using got, value,
    point_owns (column := 0) found (by simpa [sideExitCount] using value)⟩

def Path (f : ssa.SsaFunction) (graph : opt.cfg.SegCfg) (seen : Nat → Prop) (target : U32) : Prop :=
  Relation.ReflTransGen
    (fun source next => SegmentSuccessor f graph source next ∧ ∃ row, seen row ∧ Owns f row next)
    0#u32 target

private theorem prefix_path {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {seen : Nat → Prop}
    {block : ssa.SsaBlock} {row : Nat}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (found : f.blocks.val[row]? = some block) (alive : seen row)
    {entry : U32} (startValue : entry.val = segmentCount (f.blocks.val.take row))
    (entered : Path f graph seen entry) :
    ∀ column, column ≤ block.instrs.val.length →
    ∃ point : U32, point.val =
      segmentCount (f.blocks.val.take row) + sideExitCount (block.instrs.val.take column) ∧
      Path f graph seen point := by
  intro column
  induction column with
  | zero => exact fun _ => ⟨entry, by simpa [sideExitCount] using startValue, entered⟩
  | succ i ih =>
    intro inside
    obtain ⟨old, value, prior⟩ := ih (by omega)
    have valid : i < block.instrs.val.length := by omega
    let ins := block.instrs.val[i]
    have insAt : block.instrs.val[i]? = some ins := List.getElem?_eq_getElem valid
    have advance := side_count_next insAt
    cases exit : edgeOf ins with
    | none =>
      refine ⟨old, ?_, prior⟩
      simpa [advance, exit] using value
    | some failure =>
      obtain ⟨later, shape, rowIndex⟩ := layout_at found
      have split : block.instrs.val =
          block.instrs.val.take i ++ ins :: block.instrs.val.drop (i + 1) := by
        have joined := List.take_append_drop i block.instrs.val
        rw [List.drop_eq_getElem_cons valid] at joined
        exact joined.symm
      have earlierFit : instructionCount (f.blocks.val.take row) < 2 ^ 32 := by
        rw [shape, show instructionCount (f.blocks.val.take row ++ block :: later) =
          instructionCount (f.blocks.val.take row) + instructionCount (block :: later) by
            simp [instructionCount, List.sum_append]] at fits
        omega
      obtain ⟨sstart, base, rel, sstartAt, baseAt, relAt, sstartVal, relVal⟩ :=
        production_instruction_segment_read built shape valid earlierFit
      have same : sstart.val + rel.val = old.val := by
        rw [sstartVal, relVal, value]
      have total := count_fits built
      rw [shape, segment_count_append] at total
      have localSize : segmentCount (block :: later) =
          sideExitCount block.instrs.val + 1 + segmentCount later := by simp [segmentCount]
      have prefixBound := side_count_take_le block.instrs.val (i + 1)
      let n := segmentCount (f.blocks.val.take row) + sideExitCount (block.instrs.val.take (i + 1))
      have bound : n < 2 ^ UScalarTy.U32.numBits := by
        change n < 2 ^ 32
        dsimp only [n]
        omega
      let following : U32 := UScalar.ofNatCore n bound
      have valNext : following.val = n := UScalar.ofNatCore_val_eq bound
      have byOne : following.val = old.val + 1 := by
        rw [valNext, value]
        simp [n, advance, exit, Nat.add_assoc]
      have edge := source_success_segment_edge shape split exit value
        sstartAt baseAt (by simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt valid)] using relAt)
        same.symm byOne
      exact ⟨following, valNext, prior.tail ⟨edge, row, alive, point_owns found valNext⟩⟩


private theorem valid_block {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) {id : U32} (inside : id.val < f.blocks.val.length) :
    id < UScalar.cast .U32 f.blocks.len := by
  change id.val < (UScalar.cast .U32 f.blocks.len).val
  have sizeFits : f.blocks.val.length < 2 ^ 32 := by
    have grows : ∀ blocks : List ssa.SsaBlock, blocks.length ≤ segmentCount blocks := by
      intro blocks
      induction blocks with
      | nil => decide
      | cons first rest ih =>
        change rest.length + 1 ≤ sideExitCount first.instrs.val + 1 + segmentCount rest
        omega
    exact (grows _).trans_lt (count_fits built)
  have exactCount : (UScalar.cast .U32 f.blocks.len).val = f.blocks.val.length := by
    calc
      _ = f.blocks.val.length % 2 ^ 32 := by simp [UScalar.cast_val_eq]
      _ = _ := Nat.mod_eq_of_lt sizeFits
  rwa [exactCount]

private theorem follow_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {seen : Nat → Prop}
    {defs : Slice opt.cfg.DefSite} {vals : Slice witness.ValFact} {source target : Nat}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (before : seen source) (after : seen target)
    {entry : U32} (startValue : entry.val = segmentCount (f.blocks.val.take source))
    (entered : Path f graph seen entry) (step : ExecutableEdge f defs vals source target) :
    ∃ out, graph.seg_start.val[target]? = some out ∧ out.val = segmentCount (f.blocks.val.take target) ∧
      Path f graph seen out := by
  obtain ⟨valid, atSource, found, alternative⟩ := step
  obtain ⟨out, atEntry, targetValue, owner⟩ := entry_owns built
    (List.getElem?_eq_getElem (l := f.blocks.val) valid)
  obtain ⟨_, sourceLayout, _⟩ := layout_at found
  refine ⟨out, atEntry, targetValue, ?_⟩
  rcases alternative with ⟨instr, member, dest, address, side⟩ |
    ⟨arm, dest, arms, refined, address, scanned, member, view, feasible⟩
  · obtain ⟨i, here, get⟩ := List.mem_iff_getElem.mp member
    obtain ⟨point, sourceValue, prior⟩ := prefix_path built fits found before startValue entered i (by omega)
    have instrs : atSource.instrs.val = atSource.instrs.val.take i ++ instr :: atSource.instrs.val.drop (i + 1) := by
      have joined := List.take_append_drop i atSource.instrs.val
      rw [List.drop_eq_getElem_cons here, get] at joined
      exact joined.symm
    have sideAt : edgeOf instr = some dest := by cases instr <;> exact Result.ok_injective side
    have bounded : dest.val < f.blocks.val.length := by omega
    have edge := source_failure_segment_edge sourceLayout instrs sideAt sourceValue
      (valid_block built bounded) (address.symm ▸ atEntry)
    exact prior.tail ⟨edge, target, after, owner⟩
  · obtain ⟨point, sourceValue, prior⟩ := prefix_path built fits found before startValue entered _ le_rfl
    have listed : dest ∈ termTargets atSource.term := by
      rw [← arm_targets scanned]
      exact List.mem_map_of_mem member
    have finalPoint : point.val = segmentCount (f.blocks.val.take source) + sideExitCount atSource.instrs.val :=
      by simpa only [List.take_length] using sourceValue
    have bounded : dest.val < f.blocks.val.length := by omega
    have edge := source_terminator_segment_edge sourceLayout finalPoint listed
      (valid_block built bounded) (address.symm ▸ atEntry)
    exact prior.tail ⟨edge, target, after, owner⟩

private theorem path_of_seen {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {vals : Slice witness.ValFact}
    {seen : Nat → Prop} {queue : List Nat} (walked : ExecutableRun f defs vals seen queue) :
    (∀ b, seen b → Relation.ReflTransGen (ExecutableEdge f defs vals) 0 b) ∧
    (∀ b ∈ queue, seen b) := by
  induction walked with
  | empty => simp
  | entry =>
    exact ⟨fun _ equal => equal.symm ▸ .refl, fun b found => by simpa using found⟩
  | @pop seen seenNext row rest next _ seenEq queueEq prior =>
    have source := prior.1 row (prior.2 row List.mem_cons_self)
    refine ⟨fun b alive => ?_, fun b ready => ?_⟩
    · rcases (seenEq b).mp alive with earlier | edge
      · exact prior.1 b earlier
      · exact source.tail edge
    · rcases (queueEq b).mp ready with earlier | ⟨edge, _⟩
      · exact (seenEq b).mpr (.inl (prior.2 b (List.mem_cons_of_mem _ earlier)))
      · exact (seenEq b).mpr (.inr edge)

/-- An executed block has a path to its original entry segment that only
passes through segments in executable blocks. -/
theorem executable_entry {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {defs : Slice opt.cfg.DefSite}
    {vals : Slice witness.ValFact} {seen : Nat → Prop} {row : Nat} {block : ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (walked : ExecutableRun f defs vals seen [])
    (found : f.blocks.val[row]? = some block) (alive : seen row) :
    ∃ entry, graph.seg_start.val[row]? = some entry ∧ entry.val = segmentCount (f.blocks.val.take row) ∧
      Path f graph seen entry := by
  have nonempty : 0 < f.blocks.val.length := (Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.mp found).1
  have route := (path_of_seen walked).1 row alive
  clear found alive
  induction route with
  | refl =>
    obtain ⟨entry, atRoot, value, _⟩ := entry_owns built
      (List.getElem?_eq_getElem (l := f.blocks.val) nonempty)
    have zero : entry = 0#u32 := UScalar.eq_of_val_eq (by simpa [segmentCount] using value)
    subst entry
    exact ⟨0#u32, atRoot, value, .refl⟩
  | @tail source next earlier step prior =>
    obtain ⟨start, _, startValue, entered⟩ := prior
    have sourceSeen := walked.covers nonempty earlier
    have nextSeen := walked.covers nonempty (earlier.tail step)
    exact follow_edge built fits sourceSeen nextSeen startValue entered step


private theorem owns_bounded {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {row : Nat} {s : U32}
    (built : opt.cfg.build_seg f = ok graph) (owned : Owns f row s) :
    s.val < graph.total.val := by
  have total := (production_segments built).2.2.1
  rw [numberBlocks_total, Nat.zero_add] at total
  have bound := segment_count_take_mono f.blocks.val
    (show row + 1 ≤ max (row + 1) f.blocks.val.length by omega)
  rw [List.take_of_length_le (show f.blocks.val.length ≤ max (row + 1) f.blocks.val.length by omega)] at bound
  exact total ▸ owned.2.trans_le bound

theorem executable_structurally_reachable {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {defs : Slice opt.cfg.DefSite} {vals : Slice witness.ValFact} {seen : Nat → Prop}
    {row : Usize} {block : ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : SegmentEdgesFit f graph) (walked : ExecutableRun f defs vals seen [])
    (found : f.blocks.val[row.val]? = some block) (alive : seen row.val) :
    graph.block_reachable row = ok true := by
  obtain ⟨entry, atEntry, _, path⟩ := executable_entry built fits walked found alive
  obtain ⟨chosen, chosenAt, _, owner⟩ := entry_owns built found
  have chosenEq := Option.some.inj (chosenAt.symm.trans atEntry)
  subst chosen
  have hasSegment := owns_bounded built owner
  have nonempty : 0 < f.blocks.val.length := lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨g, count, idom, rpoIdx, _, countEq, nodesOk, domOk, intOk, trans, size, layout, _⟩ :=
    production_segment_csr_bounded built edgesFit nonempty fits
  have toCsr {target : U32} (route : Path f graph seen target) :
      Relation.ReflTransGen (CsrSuccessor g.sstart.deref g.slist.deref) 0#u32 target := by
    induction route with
    | refl => exact .refl
    | tail _ edge prior => exact prior.tail ((layout _ _).mpr edge.1)
  have raw := toCsr path
  have fit : (UScalar.cast .Usize graph.total).val ≤ opt.cfg.NONE.val := by
    rw [cast_usize]
    have range : graph.total.val < 2 ^ 32 := graph.total.bv.isLt
    have maximum : opt.cfg.NONE.val = 4294967295 := by simp [opt.cfg.NONE, U32.rMax]
    omega
  obtain ⟨label, preorder⟩ := FactDominatorReach.reachable_numbered nodesOk domOk intOk trans
    (by simpa [countEq] using fit) raw
  have inStarts := (List.getElem?_eq_some_iff.mp atEntry).1
  unfold opt.cfg.SegCfg.block_reachable
  have bound : row < graph.seg_start.len := by simpa using inStarts
  rw [ite_eq_left bound]
  have read {v : alloc.vec.Vec U32} {i : Usize} {value : U32}
      (lookup : v.val[i.val]? = some value) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok value := by
    obtain ⟨within, atIndex⟩ := List.getElem?_eq_some_iff.mp lookup
    obtain ⟨got, read, matched⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).mp
      (alloc.vec.Vec.index_usize_spec v i within)
    rw [alloc.vec.Vec.index_slice_index, read, matched, atIndex]
  have atPre : graph.dom_pre.val[(UScalar.cast .Usize entry).val]? = some label := by
    simpa only [cast_usize] using preorder.1
  have preRead := read atPre
  rw [alloc.vec.Vec.index_slice_index] at preRead
  simp [read atEntry, lift, bind_ok, preRead, preorder.2]

private theorem offsets_at_block (earlier later : List ssa.SsaBlock)
    (block : ssa.SsaBlock) (start : Nat) :
    let offsets := instructionOffsets start (earlier ++ block :: later)
    offsets[earlier.length]? = some ((start + instructionCount earlier) % 2 ^ 32) ∧
    offsets[earlier.length + 1]? =
      some ((start + instructionCount earlier + block.instrs.val.length) % 2 ^ 32) := by
  induction earlier generalizing start with
  | nil => cases later <;> simp [instructionCount, instructionOffsets]
  | cons head earlier ih =>
    simpa [instructionOffsets, instructionCount, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using ih (start + head.instrs.val.length)


private theorem index_value {α : Type} {table : alloc.vec.Vec α} {i : Usize} {v : α}
    (ran : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) table i = ok v) :
    table.val[i.val]? = some v := by
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ ran
  exact List.getElem?_eq_some_iff.mpr ⟨inside, atIndex.symm⟩

private theorem instruction_count_append (before after : List ssa.SsaBlock) :
    instructionCount (before ++ after) = instructionCount before + instructionCount after := by
  simp [instructionCount, List.sum_append]

private theorem point_value {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {row pos segment : U32}
    {block : ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (found : f.blocks.val[row.val]? = some block) (inBlock : pos.val ≤ block.instrs.val.length)
    (read : graph.point_seg row pos = ok segment) :
    segment.val = segmentCount (f.blocks.val.take row.val) + sideExitCount (block.instrs.val.take pos.val) := by
  obtain ⟨later, shape, atRow⟩ := layout_at found
  rw [shape, instruction_count_append] at fits
  have restSize : instructionCount (block :: later) =
      block.instrs.val.length + instructionCount later := rfl
  have beforeFit : instructionCount (f.blocks.val.take row.val) < 2 ^ 32 := by omega
  have afterFit : instructionCount (f.blocks.val.take row.val) + block.instrs.val.length < 2 ^ 32 := by omega
  by_cases inside : pos.val < block.instrs.val.length
  · have value := production_point_segment built shape atRow.symm inside afterFit read
    rw [segmentNumbers_get inside] at value
    exact (Option.some.inj value).symm
  · have last : pos.val = block.instrs.val.length := by omega
    have offsets := (production_segments built).2.2.2 (by rw [shape]; simp)
    rw [shape] at offsets
    have ⟨lo, hi⟩ := offsets_at_block (f.blocks.val.take row.val) later block 0
    rw [Nat.zero_add, Nat.mod_eq_of_lt beforeFit] at lo
    rw [Nat.zero_add, Nat.mod_eq_of_lt afterFit] at hi
    simp only [opt.cfg.SegCfg.point_seg, lift, bind_ok, bind_eq_ok] at read
    obtain ⟨base, fromBase, next, added, stop, fromStop, width, subtraction, read⟩ := read
    have baseAt := congrArg (Option.map UScalar.val) (index_value fromBase)
    have stopAt := congrArg (Option.map UScalar.val) (index_value fromStop)
    have nextVal := add1_ok _ _ added
    rw [atRow] at lo hi
    rw [← List.getElem?_map, offsets, cast_usize, lo] at baseAt
    rw [← List.getElem?_map, offsets, nextVal, cast_usize, hi] at stopAt
    have baseVal := (Option.some.inj baseAt).symm
    have stopVal := (Option.some.inj stopAt).symm
    have numeric := UScalar.sub_equiv stop base
    rw [subtraction] at numeric
    simp at numeric
    have widthVal : width.val = block.instrs.val.length := by omega
    have outside : ¬pos < width := by change ¬pos.val < width.val; omega
    rw [ite_eq_right outside] at read
    rw [last, List.take_length]
    split at read
    · rename_i empty
      have emptyBlock : block.instrs.val.length = 0 := by
        have widthZero := congrArg UScalar.val empty
        simpa [widthVal] using widthZero
      have noInstr : block.instrs.val = [] := List.length_eq_zero_iff.mp emptyBlock
      obtain ⟨entry, foundEntry, value, _⟩ := entry_owns built found
      have actual := index_value read
      rw [cast_usize, foundEntry] at actual
      cases Option.some.inj actual
      simpa [noInstr, sideExitCount] using value
    · exact production_block_last_segment built shape atRow.symm read

private theorem seen_by_dominance {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg} {seen : Nat → Prop}
    {defRow : Nat} {definition use : U32} {root : ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : SegmentEdgesFit f graph)
    (entry : f.blocks.val[0]? = some root) (entrySeen : seen 0)
    (owner : Owns f defRow definition) (path : Path f graph seen use)
    (dominates : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    seen defRow := by
  classical
  rcases production_checked_source_dominates_bounded built fits edgesFit dominates with rfl | unavoidable
  · obtain ⟨first, _, value, owned⟩ := entry_owns built entry
    have zero : first = 0#u32 := UScalar.eq_of_val_eq (by simpa [segmentCount] using value)
    subst first
    exact (owner.unique owned).symm ▸ entrySeen
  · by_contra dead
    have avoids {target : U32} (route : Path f graph seen target) :
        Relation.ReflTransGen (fun src dst => SegmentSuccessor f graph src dst ∧ dst ≠ definition)
          0#u32 target := by
      induction route with
      | refl => exact .refl
      | tail _ edge prior =>
        obtain ⟨step, row, visible, ownership⟩ := edge
        exact prior.tail ⟨step, fun same => dead ((owner.unique (same ▸ ownership)).symm ▸ visible)⟩
    exact unavoidable (avoids path)

private theorem segment_starts_size (blocks : List ssa.SsaBlock) (start : Nat) :
    (numberBlocks start blocks).1.length = blocks.length := by
  induction blocks generalizing start with
  | nil => rfl
  | cons block rest ih => simp [numberBlocks, ih]

/-- A checked use in an executable block keeps its definition in the bitmap,
including definitions in a different block that dominates this use. -/
theorem available_definition_seen {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {defs : Slice opt.cfg.DefSite} {vals : Slice witness.ValFact} {seen : Nat → Prop}
    {row pos : U32} {block : ssa.SsaBlock} {site : opt.cfg.DefSite}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : SegmentEdgesFit f graph) (walked : ExecutableRun f defs vals seen [])
    (found : f.blocks.val[row.val]? = some block) (alive : seen row.val)
    (within : pos.val ≤ block.instrs.val.length)
    (available : graph.available f site row pos = ok true) :
    ∃ defRow atSlot, seen defRow.val ∧
      (site = .Param defRow atSlot ∨ site = .Instr defRow atSlot) := by
  have inFunction := (List.getElem?_eq_some_iff.mp found).1
  have nonempty : 0 < f.blocks.val.length := by omega
  have entry : f.blocks.val[0]? = some f.blocks.val[0] := List.getElem?_eq_getElem nonempty
  have entrySeen := walked.covers nonempty (.refl : Relation.ReflTransGen (ExecutableEdge f defs vals) 0 0)
  obtain ⟨root, _, entryValue, entered⟩ := executable_entry built fits walked found alive
  obtain ⟨actual, actualValue, actualPath⟩ :=
    prefix_path built fits found alive entryValue entered pos.val within
  have usePath : ∀ s, graph.point_seg row pos = ok s → Path f graph seen s := by
    intro s read
    have same : s = actual := UScalar.eq_of_val_eq ((point_value built fits found within read).trans actualValue.symm)
    exact same.symm ▸ actualPath
  cases site with
  | Undef => simp [opt.cfg.SegCfg.available, bind_eq_ok] at available
  | Multi => simp [opt.cfg.SegCfg.available, bind_eq_ok] at available
  | Param defRow slot =>
    simp only [opt.cfg.SegCfg.available, lift, bind_ok, bind_eq_ok] at available
    obtain ⟨use, useRead, definition, defRead, dominates⟩ := available
    have defAt : graph.seg_start.val[defRow.val]? = some definition :=
      by simpa only [cast_usize] using index_value defRead
    have startsLen : graph.seg_start.val.length = f.blocks.val.length := by
      have lengthEq := congrArg List.length (production_segments built).1
      simpa only [List.length_map, segment_starts_size] using lengthEq
    have inBounds := (List.getElem?_eq_some_iff.mp defAt).1
    rw [startsLen] at inBounds
    obtain ⟨start, atStart, _, owned⟩ := entry_owns built (List.getElem?_eq_getElem (l := f.blocks.val) inBounds)
    cases Option.some.inj (atStart.symm.trans defAt)
    exact ⟨defRow, slot, seen_by_dominance built fits edgesFit entry entrySeen owned (usePath _ useRead) dominates, .inl rfl⟩
  | Instr defRow slot =>
    obtain ⟨defBlock, instr, side, tag, definition, use, useRead, blockRead,
      instrRead, sideRead, tagRead, defAt, order⟩ :=
      production_instruction_availability available
    simp only [opt.cfg.SegCfg.instr_seg, lift, bind_ok, bind_eq_ok] at tagRead
    obtain ⟨start, startRead, base, baseRead, offset, offsetAdded, rel, relRead, addTag⟩ := tagRead
    refine ⟨defRow, slot, ?_, .inr rfl⟩
    rcases order with ⟨_, rfl, _⟩ | ⟨_, dominates⟩
    · exact alive
    · have defFound : f.blocks.val[defRow.val]? = some defBlock :=
        by simpa only [cast_usize] using index_value blockRead
      obtain ⟨later, shape, rowAt⟩ := layout_at defFound
      have instrAt : defBlock.instrs.val[slot.val]? = some instr :=
        by simpa only [cast_usize] using index_value instrRead
      have flatFit : instructionCount (f.blocks.val.take defRow.val) < 2 ^ 32 := by
        rw [shape, instruction_count_append] at fits
        omega
      obtain ⟨actualStart, actualBase, actualRel, atStart, atBase, atRel, startVal, relVal⟩ :=
        production_instruction_segment_read built shape (List.getElem?_eq_some_iff.mp instrAt).1 flatFit
      have startAt : graph.seg_start.val[defRow.val]? = some start :=
        by simpa only [cast_usize] using index_value startRead
      have baseAt : graph.ibase.val[defRow.val]? = some base :=
        by simpa only [cast_usize] using index_value baseRead
      have sameStart := Option.some.inj ((rowAt ▸ atStart).symm.trans startAt)
      have sameBase := Option.some.inj ((rowAt ▸ atBase).symm.trans baseAt)
      subst actualStart; subst actualBase
      have offsetVal : offset.val = base.val + slot.val := by
        have spec := UScalar.add_equiv base slot
        rw [offsetAdded] at spec
        simpa using spec.2.1
      have actualRelRead : graph.seg.val[base.val + slot.val]? = some rel := by
        simpa only [cast_usize, offsetVal] using index_value relRead
      cases Option.some.inj (atRel.symm.trans actualRelRead)
      have sideSame : edgeOf instr = side := by cases instr <;> exact Result.ok_injective sideRead
      have defOwner : Owns f defRow.val definition := by
        by_cases sideExit : side.isSome = true
        · rw [ite_eq_left sideExit] at defAt
          have hdef : definition.val = tag.val + 1 := by
            have h := UScalar.add_equiv tag 1#u32
            rw [defAt] at h
            simpa using h.2.1
          have hsum : tag.val = start.val + rel.val := by
            have h := UScalar.add_equiv start rel
            rw [addTag] at h
            simpa using h.2.1
          have defVal : definition.val =
              segmentCount (f.blocks.val.take defRow.val) +
                sideExitCount (defBlock.instrs.val.take (slot.val + 1)) := by
            have htake : defBlock.instrs.val.take (slot.val + 1) =
                defBlock.instrs.val.take slot.val ++ [instr] :=
              List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp instrAt).1 |>.trans
                (by simp [(List.getElem?_eq_some_iff.mp instrAt).2])
            rw [htake, sideExitCount, List.filter_append, List.length_append]
            simp only [List.filter_cons, List.filter_nil, sideSame, sideExit, ite_true,
              List.length_singleton]
            unfold sideExitCount at relVal
            omega
          exact point_owns (column := slot.val + 1) defFound defVal
        · rw [ite_eq_right sideExit] at defAt
          have hadd := UScalar.add_equiv start rel
          rw [addTag] at hadd
          rw [← Result.ok_injective defAt]
          exact point_owns (column := slot.val) defFound (by rw [hadd.2.1, startVal, relVal])
      exact seen_by_dominance built fits edgesFit entry entrySeen defOwner (usePath _ useRead) dominates

end BeamcProofs.Opt.Extracted.FactSegments
