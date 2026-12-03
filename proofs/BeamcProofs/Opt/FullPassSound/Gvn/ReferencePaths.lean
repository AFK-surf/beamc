import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCfg
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierSuccessors

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (Link blockPc)
open BeamcProofs.Ssa (bind_eq_ok edgeOf instr_edge_eq termTargets vidx_ok)

/-- The segment at each reference instruction or terminator PC. -/
def referenceSegmentsFrom (start : Nat) : List ssa.SsaBlock → List Nat
  | [] => []
  | block :: later =>
    let last := start + sideExitCount block.instrs.val
    segmentNumbers start block.instrs.val ++ last :: referenceSegmentsFrom (last + 1) later

private theorem segmentNumbers_size (start : Nat) (code : List ssa.SsaInstr) :
    (segmentNumbers start code).length = code.length := by
  induction code generalizing start with
  | nil => rfl
  | cons instruction later ih => simp [segmentNumbers, ih]

private theorem reference_segments_size (start : Nat) (blocks : List ssa.SsaBlock) :
    (referenceSegmentsFrom start blocks).length = instructionCount blocks + blocks.length := by
  induction blocks generalizing start with
  | nil => rfl
  | cons block later ih =>
    simp only [referenceSegmentsFrom, List.length_append, List.length_cons, segmentNumbers_size,
      ih, instructionCount, List.map_cons, List.sum_cons]
    omega

private theorem reference_segments_append (start : Nat) (before after : List ssa.SsaBlock) :
    referenceSegmentsFrom start (before ++ after) =
      referenceSegmentsFrom start before ++
        referenceSegmentsFrom (start + segmentCount before) after := by
  induction before generalizing start with
  | nil => simp [referenceSegmentsFrom, segmentCount]
  | cons first before ih =>
    simp only [List.cons_append, referenceSegmentsFrom, ih, List.append_assoc]
    have advance : start + sideExitCount first.instrs.val + 1 + segmentCount before =
        start + segmentCount (first :: before) := by
      simp only [segmentCount, List.map_cons, List.sum_cons]
      omega
    rw [advance]

/-- Identify the exact segment of a module-local reference PC. -/
def referenceSegment (f : ssa.SsaFunction) (base pc : Nat) (seg : Std.U32) : Prop :=
  (referenceSegmentsFrom 0 f.blocks.val)[pc - base]? = some seg.val

private theorem reference_segment_at {f : ssa.SsaFunction} {base index : Nat}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (layout : f.blocks.val = before ++ block :: after)
    (inside : index ≤ block.instrs.val.length) :
    (referenceSegmentsFrom 0 f.blocks.val)[blockPc f base before.length + index - base]? =
      some (segmentCount before + sideExitCount (block.instrs.val.take index)) := by
  rw [layout, reference_segments_append, Nat.zero_add, lowered_block_pc layout]
  have indexAt : base + instructionCount before + before.length + index - base =
      instructionCount before + before.length + index := by omega
  rw [indexAt, ← reference_segments_size 0 before,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, referenceSegmentsFrom]
  by_cases within : index < block.instrs.val.length
  · rw [List.getElem?_append_left (by simpa only [segmentNumbers_size] using within)]
    exact segmentNumbers_get within
  · have endOfBlock : index = block.instrs.val.length := by omega
    rw [List.getElem?_append_right (by rw [segmentNumbers_size, endOfBlock]), segmentNumbers_size,
      endOfBlock, Nat.sub_self, List.getElem?_cons_zero, List.take_length]

private theorem block_layout_for_lookup {f : ssa.SsaFunction} {row : Nat} {block : ssa.SsaBlock}
    (found : f.blocks.val[row]? = some block) :
    ∃ before after, f.blocks.val = before ++ block :: after ∧ before.length = row := by
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  exact ⟨f.blocks.val.take row, f.blocks.val.drop (row + 1), by
    have joined := List.take_append_drop row f.blocks.val
    rw [List.drop_eq_getElem_cons inside, atIndex] at joined
    exact joined.symm,
    by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]⟩

private theorem block_layout_at_index {f : ssa.SsaFunction} {n : Nat}
    (inside : n < f.blocks.val.length) :
    ∃ before block after, f.blocks.val = before ++ block :: after ∧ before.length = n := by
  obtain ⟨before, after, layout, indexAt⟩ :=
    block_layout_for_lookup (f := f) (List.getElem?_eq_getElem inside)
  exact ⟨before, f.blocks.val[n], after, layout, indexAt⟩

private theorem reference_at_block_entry {f : ssa.SsaFunction} {base index : Nat}
    {graph : opt.cfg.SegCfg} (built : opt.cfg.build_seg f = ok graph)
    (inside : index < f.blocks.val.length) :
    ∃ seg : Std.U32, graph.seg_start.val[index]? = some seg ∧
      referenceSegment f base (blockPc f base index) seg := by
  obtain ⟨before, block, after, layout, indexAt⟩ := block_layout_at_index inside
  obtain ⟨seg, atIndex, segAt⟩ := production_block_entry_segment built layout
  refine ⟨seg, by simpa only [indexAt] using atIndex, ?_⟩
  unfold referenceSegment
  have := reference_segment_at (base := base) (index := 0) layout
    (Nat.zero_le block.instrs.val.length)
  simp only [indexAt, Nat.add_zero, List.take_zero, sideExitCount, List.filter_nil, List.length_nil]
    at this
  rw [segAt]
  exact this

private theorem reference_trim_next {code : List ssa.SsaInstr} {index : Nat} {instr : ssa.SsaInstr}
    (atIndex : code[index]? = some instr) :
    sideExitCount (code.take (index + 1)) =
      sideExitCount (code.take index) + (edgeOf instr).isSome.toNat := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [List.take_succ_eq_append_getElem inside, found]
  cases side : edgeOf instr <;> simp [sideExitCount, side]


private theorem reference_instruction_count_append (before after : List ssa.SsaBlock) :
    instructionCount (before ++ after) = instructionCount before + instructionCount after := by
  simp [instructionCount, List.sum_append]

private theorem reference_segment_count_append (before after : List ssa.SsaBlock) :
    segmentCount (before ++ after) = segmentCount before + segmentCount after := by
  simp [segmentCount, List.sum_append]

private theorem reference_block_count_le_segments (blocks : List ssa.SsaBlock) :
    blocks.length ≤ segmentCount blocks := by
  induction blocks with
  | nil => decide
  | cons first later ih =>
    simp only [List.length_cons, segmentCount, List.map_cons, List.sum_cons]
    change later.length + 1 ≤ sideExitCount first.instrs.val + 1 + segmentCount later
    omega

private theorem production_segment_count_fits {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) : segmentCount f.blocks.val < 2 ^ 32 := by
  have total := (production_segments built).2.2.1
  rw [numberBlocks_total, Nat.zero_add] at total
  exact total ▸ graph.total.bv.isLt

private theorem reference_valid_block {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) {target : ssa.BlockId}
    (inside : target.val < f.blocks.val.length) :
    target < UScalar.cast .U32 f.blocks.len := by
  have size := reference_block_count_le_segments f.blocks.val
  have fit := production_segment_count_fits built
  have exactCount : (UScalar.cast .U32 f.blocks.len).val = f.blocks.val.length := by
    calc
      _ = f.blocks.val.length % 2 ^ 32 := by simp [UScalar.cast_val_eq]
      _ = _ := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt size fit)
  change target.val < (UScalar.cast .U32 f.blocks.len).val
  rwa [exactCount]

private theorem reference_segment_value_fits {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = before ++ block :: after) (index : Nat) :
    segmentCount before + sideExitCount (block.instrs.val.take index) < 2 ^ 32 := by
  have fit := production_segment_count_fits built
  rw [layout, reference_segment_count_append] at fit
  have step : segmentCount (block :: after) =
      sideExitCount block.instrs.val + 1 + segmentCount after := by
    simp [segmentCount]
  have bounded : sideExitCount (block.instrs.val.take index) ≤ sideExitCount block.instrs.val := by
    have add := congrArg sideExitCount (List.take_append_drop index block.instrs.val)
    simp only [sideExitCount, List.filter_append, List.length_append] at add
    unfold sideExitCount
    omega
  omega

/-- A control transfer between reference PCs either stays within a source
segment or traverses an edge of the segment graph used by production GVN. -/
theorem lowered_reference_successor {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {base pc next : Nat} {entry : ssa.SsaBlock} {resolve : ssa.FuncId → Option Nat}
    {link : Link} {compiled : Array Block} {actual : Block} {writes : List Nat}
    {source : Std.U32}
    (built : opt.cfg.build_seg f = ok graph)
    (head : f.blocks.val.head? = some entry)
    (lowered : CoreToFullSsa.function f base resolve link = some compiled)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (within : base ≤ pc)
    (atPc : compiled[pc - base]? = some actual)
    (takes : (next, writes) ∈ referenceSuccessors pc actual)
    (atSource : referenceSegment f base pc source) :
    ∃ target : Std.U32, referenceSegment f base next target ∧
      (source = target ∨ SegmentSuccessor f graph source target) := by
  obtain ⟨before, after, block, index, layout, offset, atBlock⟩ :=
    lowered_function_position head lowered atPc
  have pcAt : pc = blockPc f base before.length + index := by omega
  have inside : index ≤ block.instrs.val.length := by
    rcases atBlock with ⟨_, found, _⟩ | ⟨_, last, _, _⟩
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).1
    · omega
  have sourceAt : source.val =
      segmentCount before + sideExitCount (block.instrs.val.take index) := by
    have numbered := reference_segment_at (base := base) layout inside
    rw [← pcAt] at numbered
    exact Option.some.inj (atSource.symm.trans numbered)
  rcases atBlock with ⟨instr, found, translated⟩ | ⟨term, last, rfl, translated⟩
  · have nextInside : index + 1 ≤ block.instrs.val.length :=
      (List.getElem?_eq_some_iff.mp found).1
    rcases lowered_instruction_successor translated takes with linear | ⟨dest, side, valid, jump⟩
    · have projected := reference_segment_at (base := base) layout nextInside
      rw [reference_trim_next found] at projected
      have nextPc : next = blockPc f base before.length + (index + 1) := by omega
      rw [← nextPc] at projected
      cases exits : edgeOf instr with
      | none =>
        rw [exits] at projected
        refine ⟨source, ?_, Or.inl rfl⟩
        change (referenceSegmentsFrom 0 f.blocks.val)[next - base]? = some source.val
        simpa only [sourceAt, Option.isSome_none, Bool.toNat_false, Nat.add_zero] using projected
      | some fail =>
        rw [exits] at projected
        let n := segmentCount before + sideExitCount (block.instrs.val.take (index + 1))
        have usable := reference_segment_value_fits built layout (index + 1)
        let target : Std.U32 := ⟨BitVec.ofNat 32 n⟩
        have numeric : target.val = n := by
          change (BitVec.ofNat 32 n).toNat = n
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt usable]
        have targetAt : referenceSegment f base next target := by
          unfold referenceSegment
          rw [numeric]
          simpa only [n, reference_trim_next found, exits] using projected
        have flat : instructionCount before < 2 ^ 32 := by
          rw [layout, reference_instruction_count_append] at fits
          omega
        obtain ⟨lo, tag, offsetAt, tagAt, stored⟩ :=
          production_instruction_segment_read built layout
            (List.getElem?_eq_some_iff.mp found).1 flat
        have same : tag = source := UScalar.eq_of_val_eq (stored.trans sourceAt.symm)
        have increment : target.val = source.val + 1 := by
          rw [numeric]
          simp only [n, reference_trim_next found, exits, sourceAt, Option.isSome_some,
            Bool.toNat_true, Nat.add_assoc]
        obtain ⟨beforeInstr, afterInstr, split, lengthAt⟩ :
            ∃ beforeInstr afterInstr, block.instrs.val = beforeInstr ++ instr :: afterInstr ∧
              beforeInstr.length = index := by
          obtain ⟨validIndex, value⟩ := List.getElem?_eq_some_iff.mp found
          refine ⟨block.instrs.val.take index, block.instrs.val.drop (index + 1), ?_, ?_⟩
          · have joined := List.take_append_drop index block.instrs.val
            rw [List.drop_eq_getElem_cons validIndex, value] at joined
            exact joined.symm
          · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt validIndex)]
        have earlierInstr : block.instrs.val.take index = beforeInstr := by
          rw [split, ← lengthAt, List.take_left]
        refine ⟨target, targetAt, .inr ?_⟩
        exact source_success_segment_edge layout split exits (by rwa [earlierInstr] at sourceAt)
          offsetAt (by rwa [same, ← lengthAt] at tagAt) increment
    · obtain ⟨target, stored, targetAt⟩ := reference_at_block_entry (base := base) built valid
      refine ⟨target, jump ▸ targetAt, .inr ?_⟩
      obtain ⟨inCode, get⟩ := List.getElem?_eq_some_iff.mp found
      let earlierInstrs := block.instrs.val.take index
      have split : block.instrs.val = earlierInstrs ++ instr :: block.instrs.val.drop (index + 1) := by
        have joined := List.take_append_drop index block.instrs.val
        rw [List.drop_eq_getElem_cons inCode, get] at joined
        exact joined.symm
      exact source_failure_segment_edge layout split side sourceAt
        (reference_valid_block built valid) stored
  · change (next, writes) ∈ controlSuccessors pc [] term at takes
    obtain ⟨dest, listed, valid, jump⟩ := lowered_terminator_successor translated takes
    obtain ⟨target, stored, targetAt⟩ := reference_at_block_entry (base := base) built valid
    refine ⟨target, jump ▸ targetAt, .inr ?_⟩
    exact source_terminator_segment_edge layout (by simpa only [last, List.take_length] using sourceAt)
      listed (reference_valid_block built valid) stored


/-- The exact function code and its position in the linked module. -/
structure ReferenceFunctionCode (program : Program) (f : ssa.SsaFunction) (base : Nat) where
  compiled : Array Block
  entry : ssa.SsaBlock
  resolve : ssa.FuncId → Option Nat
  link : Link
  entryRead : f.blocks.val.head? = some entry
  lowered : CoreToFullSsa.function f base resolve link = some compiled
  codeRead : ∀ offset < compiled.size,
    (program.blocks f.mod_atom.val)[base + offset]? = compiled[offset]?

def ReferenceFunctionCode.cfg {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : FunctionCfg :=
  FunctionCfg.ofProgram program f.mod_atom.val base (base + code.compiled.size) []

private theorem reference_code_at {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    {writes : List Nat} (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    ∃ actual : Block, code.compiled[pc - base]? = some actual ∧
      (next, writes) ∈ referenceSuccessors pc actual := by
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have offset : pc - base < code.compiled.size := by omega
  have index : base + (pc - base) = pc := by omega
  have lookup := code.codeRead (pc - base) offset
  rw [index, Array.getElem?_eq_getElem offset] at lookup
  refine ⟨code.compiled[pc - base], Array.getElem?_eq_getElem offset, ?_⟩
  change (next, writes) ∈ (match (program.blocks f.mod_atom.val)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc [] body
    | some (.control term) => controlSuccessors pc [] term) at edge
  rw [lookup] at edge
  cases blockAt : code.compiled[pc - base] <;> (rw [blockAt] at edge; exact edge)

private theorem reference_pc_inside {f : ssa.SsaFunction} {base index : Nat}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (layout : f.blocks.val = before ++ block :: after)
    (inside : index ≤ block.instrs.val.length) :
    let pc := blockPc f base before.length + index
    base ≤ pc ∧ pc < base + (instructionCount f.blocks.val + f.blocks.val.length) := by
  rw [lowered_block_pc layout, layout, reference_instruction_count_append,
    List.length_append, List.length_cons]
  have current : instructionCount (block :: after) =
      block.instrs.val.length + instructionCount after := by simp [instructionCount]
  rw [current]
  omega

private theorem reference_target_inside {f : ssa.SsaFunction} {base target : Nat}
    (inside : target < f.blocks.val.length) :
    base ≤ blockPc f base target ∧
      blockPc f base target < base + (instructionCount f.blocks.val + f.blocks.val.length) := by
  obtain ⟨before, block, after, layout, targetAt⟩ := block_layout_at_index inside
  simpa only [targetAt, Nat.add_zero] using
    reference_pc_inside (base := base) (index := 0) layout (Nat.zero_le block.instrs.val.length)

/-- All graph edges issued by the reference function stay in its own PC range. -/
theorem ReferenceFunctionCode.closed {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : code.cfg.Closed := by
  have codeSize := lowered_function_size code.entryRead code.lowered
  constructor
  · change base < base + code.compiled.size
    cases blocks : f.blocks.val with
    | nil =>
      have entryRead := code.entryRead
      simp [blocks] at entryRead
    | cons block after =>
      rw [blocks, List.length_cons] at codeSize
      omega
  · intro pc next writes atPc takes
    obtain ⟨actual, found, edge⟩ := reference_code_at code atPc takes
    obtain ⟨before, after, block, index, layout, offset, atBlock⟩ :=
      lowered_function_position code.entryRead code.lowered found
    change base ≤ pc ∧ pc < base + code.compiled.size at atPc
    change base ≤ next ∧ next < base + code.compiled.size
    rw [codeSize]
    rcases atBlock with ⟨instr, atIndex, instrLowered⟩ | ⟨term, _, rfl, termLowered⟩
    · rcases lowered_instruction_successor instrLowered edge with begins | ⟨target, _, valid, jump⟩
      · have upper := (List.getElem?_eq_some_iff.mp atIndex).1
        have nextAt : next = blockPc f base before.length + (index + 1) := by omega
        rw [nextAt]
        exact reference_pc_inside layout (show index + 1 ≤ block.instrs.val.length from upper)
      · rw [jump]
        exact reference_target_inside valid
    · change (next, writes) ∈ controlSuccessors pc [] term at edge
      obtain ⟨_, _, valid, jump⟩ := lowered_terminator_successor termLowered edge
      rw [jump]
      exact reference_target_inside valid

private theorem reference_root {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) : referenceSegment f base base 0#u32 := by
  cases blocks : f.blocks.val with
  | nil =>
    have entryRead := code.entryRead
    simp [blocks] at entryRead
  | cons first later =>
    have root := reference_segment_at (base := base) (index := 0) (before := []) blocks
      (Nat.zero_le first.instrs.val.length)
    simpa [referenceSegment, blockPc, segmentCount, sideExitCount] using root

private theorem reference_segment_unique {f : ssa.SsaFunction} {base pc : Nat} {a b : Std.U32}
    (left : referenceSegment f base pc a) (right : referenceSegment f base pc b) : a = b :=
  UScalar.eq_of_val_eq (Option.some.inj (left.symm.trans right))

/-- A reference path which never visits a chosen segment projects to a
production path that also avoids it. Equal segment labels cost zero edges. -/
theorem ReferenceFunctionCode.project_avoiding {program : Program} {f : ssa.SsaFunction}
    {base pc : Nat} {graph : opt.cfg.SegCfg} {avoid : Std.U32}
    (code : ReferenceFunctionCode program f base)
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (walk : Relation.ReflTransGen
      (fun source target => (∃ writes, code.cfg.edge source target writes) ∧
        ¬referenceSegment f base target avoid) base pc) :
    ∃ dst : Std.U32, referenceSegment f base pc dst ∧
      Relation.ReflTransGen (fun source target => SegmentSuccessor f graph source target ∧ target ≠ avoid) 0#u32 dst := by
  suffices ∃ dst : Std.U32, code.cfg.contains pc ∧ referenceSegment f base pc dst ∧
      Relation.ReflTransGen (fun source target => SegmentSuccessor f graph source target ∧ target ≠ avoid)
        0#u32 dst by
    obtain ⟨dst, _, labels, path⟩ := this
    exact ⟨dst, labels, path⟩
  induction walk with
  | refl => exact ⟨0#u32, ⟨by rfl, code.closed.entry⟩, reference_root code, .refl⟩
  | tail prior edge ih =>
    obtain ⟨previous, contained, assigned, reached⟩ := ih
    obtain ⟨⟨writes, takes⟩, unvisited⟩ := edge
    obtain ⟨actual, read, transfers⟩ := reference_code_at code contained takes
    obtain ⟨next, labels, link⟩ := lowered_reference_successor built code.entryRead code.lowered
      fits contained.1 read transfers assigned
    refine ⟨next, code.closed.successor contained takes, labels, ?_⟩
    rcases link with rfl | crosses
    · exact reached
    · exact reached.tail ⟨crosses, fun equal => unvisited (equal ▸ labels)⟩

/-- A successful production dominance test rules out every reference route
that avoids the definition's segment. -/
theorem ReferenceFunctionCode.checked_dominates {program : Program} {f : ssa.SsaFunction}
    {base pc : Nat} {graph : opt.cfg.SegCfg} {definition use : Std.U32}
    (code : ReferenceFunctionCode program f base)
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) → edges.val.length < 2 ^ 32)
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true)
    (useAt : referenceSegment f base pc use) :
    definition = 0#u32 ∨ ¬Relation.ReflTransGen
      (fun source target => (∃ writes, code.cfg.edge source target writes) ∧
        ¬referenceSegment f base target definition) base pc := by
  obtain ⟨starts, edges, numbered, describes⟩ := production_checked_source_dominates built checked
  rcases describes (edgesFit starts edges numbered) with root | dominates
  · exact .inl root
  · refine .inr fun avoids => ?_
    obtain ⟨last, assigned, path⟩ := code.project_avoiding built fits avoids
    exact dominates (reference_segment_unique assigned useAt ▸ path)


/-- A function activation's concrete suffix, including resumed callers. -/
def FunctionSuffix (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (earlier later : State World) : Prop :=
  Relation.ReflTransGen
    (fun source target => ∃ writes, FunctionTransfer runtime program source target writes ∧
      cfg.edge source.frame.point.pc target.frame.point.pc writes) earlier later

private theorem run_visits_or_avoids {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base) (definition : Std.U32)
    (run : FunctionRun code.cfg runtime program process args callers state) :
    (∃ earlier, FunctionRun code.cfg runtime program process args callers earlier ∧
      referenceSegment f base earlier.frame.point.pc definition ∧
      FunctionSuffix code.cfg runtime program earlier state) ∨
    (definition ≠ 0#u32 ∧ Relation.ReflTransGen
      (fun source target => (∃ writes, code.cfg.edge source target writes) ∧
        ¬referenceSegment f base target definition) base state.frame.point.pc) := by
  classical
  induction run with
  | entry =>
    by_cases root : definition = 0#u32
    · exact .inl ⟨_, .entry, root.symm ▸ reference_root code, .refl⟩
    · exact .inr ⟨root, .refl⟩
  | @take before after writes prior transfer edge ih =>
    by_cases here : referenceSegment f base after.frame.point.pc definition
    · exact .inl ⟨after, prior.take transfer edge, here, .refl⟩
    · rcases ih with ⟨earlier, reachable, atDefinition, suffix⟩ | ⟨nonroot, avoids⟩
      · exact .inl ⟨earlier, reachable, atDefinition, suffix.tail ⟨writes, transfer, edge⟩⟩
      · exact .inr ⟨nonroot, avoids.tail ⟨⟨writes, edge⟩, here⟩⟩

/-- A successful production dominance check forces a visit to its definition
segment in the same reference activation before the observed use. -/
theorem ReferenceFunctionCode.checked_run_visits {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {graph : opt.cfg.SegCfg} {definition use : Std.U32}
    {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) → edges.val.length < 2 ^ 32)
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true)
    (useAt : referenceSegment f base state.frame.point.pc use)
    (run : FunctionRun code.cfg runtime program process args callers state) :
    ∃ earlier, FunctionRun code.cfg runtime program process args callers earlier ∧
      referenceSegment f base earlier.frame.point.pc definition ∧
      FunctionSuffix code.cfg runtime program earlier state := by
  rcases run_visits_or_avoids code definition run with found | ⟨nonroot, avoids⟩
  · exact found
  · rcases code.checked_dominates built fits edgesFit checked useAt with root | rulesOut
    · exact (nonroot root).elim
    · exact (rulesOut avoids).elim


private theorem reference_block_fits {f : ssa.SsaFunction}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (layout : f.blocks.val = before ++ block :: after)
    (fits : instructionCount f.blocks.val < 2 ^ 32) :
    instructionCount before + block.instrs.val.length < 2 ^ 32 := by
  rw [layout, reference_instruction_count_append] at fits
  have others : instructionCount (block :: after) =
      block.instrs.val.length + instructionCount after := by simp [instructionCount]
  omega

private theorem definition_continuation_label {graph : opt.cfg.SegCfg} {f : ssa.SsaFunction}
    {base : Nat} {row index label definition : Std.U32} {block : ssa.SsaBlock}
    {original : ssa.SsaInstr} {failure : Option ssa.BlockId}
    {before after : List ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph)
    (layout : f.blocks.val = before ++ block :: after)
    (rowAt : row.val = before.length)
    (found : block.instrs.val[index.val]? = some original)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (side : opt.ir.instr_side_exit original = ok failure)
    {blockBase offset : Std.U32}
    (baseAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      graph.ibase (UScalar.cast .Usize row) = ok blockBase)
    (offsetAt : blockBase + index = ok offset)
    (tagAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      graph.iseg (UScalar.cast .Usize offset) = ok label)
    (definitionAt : (if failure.isSome then label + 1#u32 else ok label) = ok definition) :
    referenceSegment f base (blockPc f base row.val + index.val + 1) definition := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have wholeBlock := reference_block_fits layout fits
  obtain ⟨lo, tag, loAt, atTag, numeric⟩ :=
    production_instruction_segment_read built layout inside (by omega)
  obtain ⟨loInside, loNumeric⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ baseAt
  have loRead : graph.ibase.val[before.length]? = some blockBase := by
    simpa only [BeamcProofs.Ssa.cast_usize, rowAt] using
      (List.getElem?_eq_getElem loInside).trans (congrArg some loNumeric.symm)
  have sameOffset := Option.some.inj (loAt.symm.trans loRead)
  subst lo
  have advanced := UScalar.add_equiv blockBase index
  rw [offsetAt] at advanced
  simp at advanced
  have offsetValue : offset.val = blockBase.val + index.val := advanced.2.1
  obtain ⟨tagInside, tagNumeric⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ tagAt
  have tagRead : graph.iseg.val[blockBase.val + index.val]? = some label := by
    simpa only [BeamcProofs.Ssa.cast_usize, offsetValue] using
      (List.getElem?_eq_getElem tagInside).trans (congrArg some tagNumeric.symm)
  have first : label.val =
      segmentCount before + sideExitCount (block.instrs.val.take index.val) := by
    rw [← Option.some.inj (atTag.symm.trans tagRead)]
    exact numeric
  have edgeCase : opt.ir.instr_side_exit original = ok (edgeOf original) := by
    cases original <;> rfl
  have branch : edgeOf original = failure := Result.ok_injective (edgeCase.symm.trans side)
  have afterDef : definition.val = label.val + (edgeOf original).isSome.toNat := by
    rw [branch]
    cases failure with
    | none =>
      change ok label = ok definition at definitionAt
      rw [← Result.ok_injective definitionAt]
      rfl
    | some fail =>
      change label + 1#u32 = ok definition at definitionAt
      have raised := UScalar.add_equiv label 1#u32
      rw [definitionAt] at raised
      simp at raised
      simpa only [Option.isSome_some, Bool.toNat_true, UScalar.ofNatCore_val_eq] using raised.2.1
  have continuation := reference_segment_at (base := base) layout
    (show index.val + 1 ≤ block.instrs.val.length from inside)
  rw [reference_trim_next found] at continuation
  unfold referenceSegment
  rw [rowAt, Nat.add_assoc, afterDef, first]
  simpa only [Nat.add_assoc] using continuation

/-- The reference PC immediately after a production GVN definition has the
segment label used by availability, including successful side-exiting definitions. -/
theorem available_reference_points {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {base : Nat} {defRow defIndex useRow useIndex : Std.U32} {useBlock : ssa.SsaBlock}
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atUse : f.blocks.val[useRow.val]? = some useBlock)
    (useInside : useIndex.val < useBlock.instrs.val.length)
    (available : graph.available f (.Instr defRow defIndex) useRow useIndex = ok true) :
    ∃ definition use : Std.U32,
      referenceSegment f base (blockPc f base defRow.val + defIndex.val + 1) definition ∧
      referenceSegment f base (blockPc f base useRow.val + useIndex.val) use ∧
      ((definition = use ∧ defRow = useRow ∧ defIndex.val < useIndex.val) ∨
        (definition ≠ use ∧
          graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true)) := by
  obtain ⟨block, instruction, failure, lo, offset, tag, definition, use, usingPoint,
    defBlockRead, defInstrRead, side, baseAt, offsetAt, tagAt, definitionAt, checks⟩ :=
    production_instruction_availability available
  obtain ⟨defIn, defBlock⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ defBlockRead
  obtain ⟨defInstrIn, defInstr⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ defInstrRead
  have atDefBlock : f.blocks.val[defRow.val]? = some block := by
    simpa only [BeamcProofs.Ssa.cast_usize] using
      (List.getElem?_eq_getElem defIn).trans (congrArg some defBlock.symm)
  have atDef : block.instrs.val[defIndex.val]? = some instruction := by
    simpa only [BeamcProofs.Ssa.cast_usize] using
      (List.getElem?_eq_getElem defInstrIn).trans (congrArg some defInstr.symm)
  obtain ⟨beforeDef, afterDef, defLayout, defRowAt⟩ := block_layout_for_lookup (f := f) atDefBlock
  obtain ⟨beforeUse, afterUse, useLayout, useRowAt⟩ := block_layout_for_lookup (f := f) atUse
  refine ⟨definition, use, ?_, ?_, ?_⟩
  · exact definition_continuation_label built defLayout defRowAt.symm atDef fits
      side baseAt offsetAt tagAt definitionAt
  · have actual := production_point_segment built useLayout useRowAt.symm useInside
      (reference_block_fits useLayout fits) usingPoint
    rw [segmentNumbers_get useInside] at actual
    unfold referenceSegment
    rw [← useRowAt, ← Option.some.inj actual]
    exact reference_segment_at useLayout (Nat.le_of_lt useInside)
  · rcases checks with ⟨same, equalRows, ordered⟩ | cross
    · refine .inl ⟨same, equalRows, ?_⟩
      subst useRow
      have sameBlock := Option.some.inj (atDefBlock.symm.trans atUse)
      subst useBlock
      rw [same] at definitionAt
      exact production_same_segment_order built defLayout defRowAt.symm
        (List.getElem?_eq_some_iff.mp atDef).1 useInside
        (reference_block_fits defLayout fits) baseAt offsetAt tagAt usingPoint definitionAt ordered
    · exact .inr cross


private theorem side_exits_take_mono (code : List ssa.SsaInstr) {a b : Nat}
    (ordered : a ≤ b) : sideExitCount (code.take a) ≤ sideExitCount (code.take b) := by
  have prefixAt : (code.take b).take a = code.take a := by
    rw [List.take_take, Nat.min_eq_left ordered]
  have joined := congrArg sideExitCount (List.take_append_drop a (code.take b))
  rw [prefixAt] at joined
  simp only [sideExitCount, List.filter_append, List.length_append] at joined
  unfold sideExitCount
  omega

private theorem segment_count_take_mono (blocks : List ssa.SsaBlock) {a b : Nat}
    (ordered : a ≤ b) : segmentCount (blocks.take a) ≤ segmentCount (blocks.take b) := by
  have prefixAt : (blocks.take b).take a = blocks.take a := by
    rw [List.take_take, Nat.min_eq_left ordered]
  have joined := congrArg segmentCount (List.take_append_drop a (blocks.take b))
  rw [prefixAt, reference_segment_count_append] at joined
  omega

private theorem segment_at_row_range {f : ssa.SsaFunction}
    {base index : Nat} {label : Std.U32} {block : ssa.SsaBlock}
    {earlier later : List ssa.SsaBlock}
    (layout : f.blocks.val = earlier ++ block :: later)
    (inside : index ≤ block.instrs.val.length)
    (atLabel : referenceSegment f base (blockPc f base earlier.length + index) label) :
    segmentCount (f.blocks.val.take earlier.length) ≤ label.val ∧
      label.val < segmentCount (f.blocks.val.take (earlier.length + 1)) := by
  have reading := reference_segment_at (base := base) layout inside
  have numeric := Option.some.inj (atLabel.symm.trans reading)
  have before : f.blocks.val.take earlier.length = earlier := by
    rw [layout, List.take_left]
  have through : f.blocks.val.take (earlier.length + 1) = earlier ++ [block] := by
    have inBlock : earlier.length < f.blocks.val.length := by simp [layout]
    have atIndex : f.blocks.val[earlier.length]? = some block := by
      rw [layout, List.getElem?_append_right (by rfl), Nat.sub_self, List.getElem?_cons_zero]
    obtain ⟨_, blockAt⟩ := List.getElem?_eq_some_iff.mp atIndex
    rw [List.take_succ_eq_append_getElem inBlock, before, blockAt]
  have cap : sideExitCount (block.instrs.val.take index) ≤ sideExitCount block.instrs.val := by
    simpa only [List.take_length] using side_exits_take_mono block.instrs.val inside
  have width : segmentCount [block] = sideExitCount block.instrs.val + 1 := by
    simp [segmentCount]
  rw [before, through, reference_segment_count_append, width, numeric]
  omega

private theorem reference_segment_same_block {f : ssa.SsaFunction} {base i j : Nat}
    {label : Std.U32} {first second : ssa.SsaBlock}
    {earlier later prior following : List ssa.SsaBlock}
    (left : f.blocks.val = earlier ++ first :: later)
    (right : f.blocks.val = prior ++ second :: following)
    (leftIndex : i ≤ first.instrs.val.length)
    (rightIndex : j ≤ second.instrs.val.length)
    (leftAt : referenceSegment f base (blockPc f base earlier.length + i) label)
    (rightAt : referenceSegment f base (blockPc f base prior.length + j) label) :
    earlier = prior ∧ first = second := by
  obtain ⟨leftStart, leftEnd⟩ := segment_at_row_range left leftIndex leftAt
  obtain ⟨rightStart, rightEnd⟩ := segment_at_row_range right rightIndex rightAt
  have row : earlier.length = prior.length := by
    by_contra different
    rcases Nat.lt_or_gt_of_ne different with lr | rl
    · have order := segment_count_take_mono f.blocks.val (show earlier.length + 1 ≤ prior.length from lr)
      omega
    · have order := segment_count_take_mono f.blocks.val (show prior.length + 1 ≤ earlier.length from rl)
      omega
  have prefixAt : f.blocks.val.take earlier.length = earlier := by rw [left, List.take_left]
  have same : earlier = prior := by
    rw [← prefixAt, row, right, List.take_left]
  subst prior
  have tail : first :: later = second :: following :=
    (List.append_right_inj earlier).mp (left.symm.trans right)
  exact ⟨rfl, (List.cons.inj tail).1⟩


private theorem instruction_count_take_mono (blocks : List ssa.SsaBlock) {a b : Nat}
    (ordered : a ≤ b) : instructionCount (blocks.take a) ≤ instructionCount (blocks.take b) := by
  have prefixAt : (blocks.take b).take a = blocks.take a := by
    rw [List.take_take, Nat.min_eq_left ordered]
  have joined := congrArg instructionCount (List.take_append_drop a (blocks.take b))
  rw [prefixAt, reference_instruction_count_append] at joined
  omega

private theorem pc_row_range {f : ssa.SsaFunction} {base offset : Nat}
    {block : ssa.SsaBlock} {earlier later : List ssa.SsaBlock}
    (layout : f.blocks.val = earlier ++ block :: later)
    (inside : offset ≤ block.instrs.val.length) :
    let pc := blockPc f base earlier.length + offset
    base + (instructionCount (f.blocks.val.take earlier.length) + earlier.length) ≤ pc ∧
    pc < base + (instructionCount (f.blocks.val.take (earlier.length + 1)) + (earlier.length + 1)) := by
  have before : f.blocks.val.take earlier.length = earlier := by
    rw [layout, List.take_left]
  have through : f.blocks.val.take (earlier.length + 1) = earlier ++ [block] := by
    have inBlock : earlier.length < f.blocks.val.length := by simp [layout]
    have atIndex : f.blocks.val[earlier.length]? = some block := by
      rw [layout, List.getElem?_append_right (by rfl), Nat.sub_self, List.getElem?_cons_zero]
    obtain ⟨_, blockAt⟩ := List.getElem?_eq_some_iff.mp atIndex
    rw [List.take_succ_eq_append_getElem inBlock, before, blockAt]
  have width : instructionCount [block] = block.instrs.val.length := by simp [instructionCount]
  rw [lowered_block_pc layout, before, through, reference_instruction_count_append, width]
  omega

private theorem reference_pc_same_block {f : ssa.SsaFunction} {base i j : Nat}
    {first second : ssa.SsaBlock} {earlier later prior following : List ssa.SsaBlock}
    (left : f.blocks.val = earlier ++ first :: later)
    (right : f.blocks.val = prior ++ second :: following)
    (leftIndex : i ≤ first.instrs.val.length)
    (rightIndex : j ≤ second.instrs.val.length)
    (equal : blockPc f base earlier.length + i = blockPc f base prior.length + j) :
    earlier = prior ∧ first = second ∧ i = j := by
  obtain ⟨leftStart, leftEnd⟩ := pc_row_range (base := base) left leftIndex
  obtain ⟨rightStart, rightEnd⟩ := pc_row_range (base := base) right rightIndex
  have row : earlier.length = prior.length := by
    by_contra different
    rcases Nat.lt_or_gt_of_ne different with lr | rl
    · have order := instruction_count_take_mono f.blocks.val (show earlier.length + 1 ≤ prior.length from lr)
      omega
    · have order := instruction_count_take_mono f.blocks.val (show prior.length + 1 ≤ earlier.length from rl)
      omega
  have prefixAt : f.blocks.val.take earlier.length = earlier := by rw [left, List.take_left]
  have same : earlier = prior := by rw [← prefixAt, row, right, List.take_left]
  subst prior
  have tail : first :: later = second :: following := (List.append_right_inj earlier).mp (left.symm.trans right)
  exact ⟨rfl, (List.cons.inj tail).1, by omega⟩

private theorem reference_edge_linear_or_entry {program : Program} {f : ssa.SsaFunction}
    {base pc next : Nat} {writes : List Nat}
    (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    next = pc + 1 ∨ ∃ (target : ssa.BlockId),
      target.val < f.blocks.val.length ∧ next = blockPc f base target.val := by
  obtain ⟨actual, found, takes⟩ := reference_code_at code inside edge
  obtain ⟨_, _, block, _, _, _, atBlock⟩ := lowered_function_position code.entryRead code.lowered found
  rcases atBlock with ⟨_, _, translated⟩ | ⟨term, _, rfl, translated⟩
  · rcases lowered_instruction_successor translated takes with linear | ⟨target, _, inRange, jump⟩
    · exact .inl linear
    · exact .inr ⟨target, inRange, jump⟩
  · change (next, writes) ∈ controlSuccessors pc [] term at takes
    obtain ⟨target, _, inRange, jump⟩ := lowered_terminator_successor translated takes
    exact .inr ⟨target, inRange, jump⟩

/-- Every edge arriving after the first PC of a source block is the preceding
reference instruction's sequential continuation. -/
theorem ReferenceFunctionCode.into_block_linear {program : Program} {f : ssa.SsaFunction}
    {base pc next index : Nat} {writes : List Nat}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (positive : 0 < index) (indexInside : index ≤ block.instrs.val.length)
    (nextAt : next = blockPc f base before.length + index)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    next = pc + 1 := by
  rcases reference_edge_linear_or_entry code inside edge with linear | ⟨target, valid, jump⟩
  · exact linear
  · obtain ⟨targetBefore, targetBlock, targetAfter, targetLayout, targetRow⟩ :=
      block_layout_at_index valid
    have coincidence : blockPc f base before.length + index =
        blockPc f base targetBefore.length + 0 := by rw [← nextAt, targetRow, Nat.add_zero, jump]
    obtain ⟨_, _, zero⟩ := reference_pc_same_block layout targetLayout indexInside
      (Nat.zero_le targetBlock.instrs.val.length) coincidence
    omega

/-- Reaching a later instruction in a source block entails reaching its
earlier slot in the same execution, along the block's sequential prefix. -/
theorem ReferenceFunctionCode.reached_earlier_index {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World} {index earlier : Nat}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (inside : index ≤ block.instrs.val.length)
    (ordered : earlier ≤ index)
    (located : state.frame.point.pc = blockPc f base before.length + index)
    (run : FunctionRun code.cfg runtime program process args callers state) :
    ∃ visit, FunctionRun code.cfg runtime program process args callers visit ∧
      visit.frame.point.pc = blockPc f base before.length + earlier ∧
      FunctionSuffix code.cfg runtime program visit state := by
  induction run generalizing index with
  | entry =>
    have first : index = 0 := by
      rw [lowered_block_pc layout] at located
      change base = base + instructionCount before + before.length + index at located
      omega
    have wanted : earlier = index := by omega
    exact ⟨_, .entry, wanted.symm ▸ located, .refl⟩
  | @take origin afterState writes prior transfer edge ih =>
    by_cases same : earlier = index
    · exact ⟨afterState, prior.take transfer edge, same.symm ▸ located, .refl⟩
    · have positive : 0 < index := by omega
      have adjacent := code.into_block_linear layout positive inside located
        (prior.inFunction code.closed) edge
      have previousAt : origin.frame.point.pc = blockPc f base before.length + (index - 1) := by
        omega
      obtain ⟨visit, reached, atVisit, suffix⟩ :=
        ih (index := index - 1) (by omega) (by omega) previousAt
      exact ⟨visit, reached, atVisit, suffix.tail ⟨writes, transfer, edge⟩⟩


private theorem reference_segment_pc_located {program : Program} {f : ssa.SsaFunction}
    {base pc : Nat} {label : Std.U32}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock} {index : Nat}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (indexInside : index ≤ block.instrs.val.length)
    (indexAt : referenceSegment f base (blockPc f base before.length + index) label)
    (pcInside : code.cfg.contains pc)
    (pcAt : referenceSegment f base pc label) :
    ∃ j ≤ block.instrs.val.length, pc = blockPc f base before.length + j := by
  change base ≤ pc ∧ pc < base + code.compiled.size at pcInside
  have offset : pc - base < code.compiled.size := by omega
  have lookup : code.compiled[pc - base]? = some code.compiled[pc - base] :=
    Array.getElem?_eq_getElem offset
  obtain ⟨earlier, later, b, j, currentLayout, currentPc, atBlock⟩ :=
    lowered_function_position code.entryRead code.lowered lookup
  have position : pc = blockPc f base earlier.length + j := by omega
  have inside : j ≤ b.instrs.val.length := by
    rcases atBlock with ⟨_, read, _⟩ | ⟨_, equal, _, _⟩
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp read).1
    · omega
  have segment : referenceSegment f base (blockPc f base earlier.length + j) label :=
    position ▸ pcAt
  obtain ⟨samePrefix, sameBlock⟩ :=
    reference_segment_same_block layout currentLayout indexInside inside indexAt segment
  subst earlier b
  exact ⟨j, inside, position⟩

private theorem reference_steps_until_definition {program : Program} {f : ssa.SsaFunction}
    {base pc next defIndex : Nat} {writes : List Nat}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock} {label : Std.U32}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (defined : defIndex < block.instrs.val.length)
    (anchor : referenceSegment f base (blockPc f base before.length + (defIndex + 1)) label)
    (current : referenceSegment f base pc label)
    (early : pc < blockPc f base before.length + (defIndex + 1))
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes) :
    next ≤ blockPc f base before.length + (defIndex + 1) ∧
      referenceSegment f base next label := by
  obtain ⟨actual, read, transferred⟩ := reference_code_at code inside edge
  obtain ⟨earlier, later, b, j, currentLayout, position, atBlock⟩ :=
    lowered_function_position code.entryRead code.lowered read
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have pcAt : pc = blockPc f base earlier.length + j := by omega
  have jInside : j ≤ b.instrs.val.length := by
    rcases atBlock with ⟨_, found, _⟩ | ⟨_, equal, _, _⟩
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).1
    · omega
  have segment : referenceSegment f base (blockPc f base earlier.length + j) label := pcAt ▸ current
  obtain ⟨samePrefix, sameBlock⟩ :=
    reference_segment_same_block layout currentLayout (show defIndex + 1 ≤ block.instrs.val.length from defined)
      jInside anchor segment
  subst earlier b
  have upper : j ≤ defIndex := by omega
  have afterDefinition := reference_segment_at (base := base) layout
    (show defIndex + 1 ≤ block.instrs.val.length from defined)
  have currentSegment := reference_segment_at (base := base) layout jInside
  have labels := Option.some.inj (afterDefinition.symm.trans (anchor.trans (segment.symm.trans currentSegment)))
  rcases atBlock with ⟨instruction, found, translated⟩ | ⟨_, terminal, _, _⟩
  · have count := reference_trim_next found
    have noExit : edgeOf instruction = none := by
      cases side : edgeOf instruction with
      | none => rfl
      | some target =>
        rw [side] at count
        have ordered := side_exits_take_mono block.instrs.val
          (show j + 1 ≤ defIndex + 1 from by omega)
        simp only [Option.isSome_some, Bool.toNat_true] at count
        omega
    have advances : next = pc + 1 := by
      rcases lowered_instruction_successor translated transferred with linear | ⟨_, side, _, _⟩
      · exact linear
      · rw [noExit] at side
        cases side
    have nextAt : next = blockPc f base before.length + (j + 1) := by omega
    have byOne := reference_segment_at (base := base) layout
      (show j + 1 ≤ block.instrs.val.length from by omega)
    rw [count, noExit] at byOne
    simp only [Option.isSome_none, Bool.toNat_false, Nat.add_zero] at byOne
    refine ⟨by omega, ?_⟩
    rw [nextAt]
    exact byOne.trans (currentSegment.symm.trans segment)
  · omega


private theorem suffix_reaches_continuation {program : Program} {f : ssa.SsaFunction}
    {base defIndex : Nat} {label : Std.U32} {block : ssa.SsaBlock}
    {before after : List ssa.SsaBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {first final : State World}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (defined : defIndex < block.instrs.val.length)
    (anchor : referenceSegment f base (blockPc f base before.length + (defIndex + 1)) label)
    (firstRun : FunctionRun code.cfg runtime program process args callers first)
    (firstAt : referenceSegment f base first.frame.point.pc label)
    (suffix : FunctionSuffix code.cfg runtime program first final)
    (different : ¬referenceSegment f base final.frame.point.pc label) :
    ∃ continuation, FunctionRun code.cfg runtime program process args callers continuation ∧
      continuation.frame.point.pc = blockPc f base before.length + (defIndex + 1) ∧
      FunctionSuffix code.cfg runtime program continuation final := by
  let pc := blockPc f base before.length + (defIndex + 1)
  let passed (target : State World) :=
    ∃ continuation, FunctionRun code.cfg runtime program process args callers continuation ∧
      continuation.frame.point.pc = pc ∧ FunctionSuffix code.cfg runtime program continuation target
  suffices outcome : passed final ∨
      (final.frame.point.pc < pc ∧ referenceSegment f base final.frame.point.pc label) by
    exact outcome.resolve_right (fun beforeDef => different beforeDef.2)
  clear different
  suffices ∀ target, FunctionSuffix code.cfg runtime program first target →
      FunctionRun code.cfg runtime program process args callers target ∧
        (passed target ∨ (target.frame.point.pc < pc ∧ referenceSegment f base target.frame.point.pc label)) by
    exact (this final suffix).2
  intro target path
  induction path with
  | refl =>
    refine ⟨firstRun, ?_⟩
    by_cases early : first.frame.point.pc < pc
    · exact .inr ⟨early, firstAt⟩
    · obtain ⟨index, inside, atIndex⟩ :=
        reference_segment_pc_located code layout
          (show defIndex + 1 ≤ block.instrs.val.length from defined) anchor
          (firstRun.inFunction code.closed) firstAt
      have reached : defIndex + 1 ≤ index := by dsimp [pc] at early; omega
      exact .inl (code.reached_earlier_index layout inside reached atIndex firstRun)
  | @tail previous next earlierPath step ih =>
    obtain ⟨writes, transfer, edge⟩ := step
    obtain ⟨previousRun, crossed | ⟨early, inSegment⟩⟩ := ih
    · obtain ⟨continuation, reached, atContinuation, path⟩ := crossed
      exact ⟨previousRun.take transfer edge, .inl
        ⟨continuation, reached, atContinuation, path.tail ⟨writes, transfer, edge⟩⟩⟩
    · have nextRun := previousRun.take transfer edge
      obtain ⟨notPast, nextAt⟩ := reference_steps_until_definition code layout defined anchor
        inSegment early (previousRun.inFunction code.closed) edge
      refine ⟨nextRun, ?_⟩
      by_cases atDefinition : next.frame.point.pc = pc
      · exact .inl ⟨next, nextRun, atDefinition, .refl⟩
      · exact .inr ⟨Nat.lt_of_le_of_ne notPast atDefinition, nextAt⟩

private theorem reference_continuation_incoming {program : Program} {f : ssa.SsaFunction}
    {base index : Nat} {block : ssa.SsaBlock} {before after : List ssa.SsaBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (defined : index < block.instrs.val.length)
    (atContinuation : state.frame.point.pc = blockPc f base before.length + (index + 1))
    (run : FunctionRun code.cfg runtime program process args callers state) :
    ∃ previous writes, FunctionRun code.cfg runtime program process args callers previous ∧
      previous.frame.point.pc = blockPc f base before.length + index ∧
      FunctionTransfer runtime program previous state writes ∧
      code.cfg.edge previous.frame.point.pc state.frame.point.pc writes := by
  cases run with
  | entry =>
    rw [lowered_block_pc layout] at atContinuation
    change base = base + instructionCount before + before.length + (index + 1) at atContinuation
    omega
  | @take previous current writes earlierRun transfer edge =>
    have advances := code.into_block_linear layout
      (show 0 < index + 1 from by omega)
      (show index + 1 ≤ block.instrs.val.length from defined)
      atContinuation (earlierRun.inFunction code.closed) edge
    exact ⟨previous, writes, earlierRun, by omega, transfer, edge⟩


/-- A successful production availability check forces the sequential
definition edge to occur in the same reference activation before the use. -/
theorem ReferenceFunctionCode.available_run_step {program : Program} {f : ssa.SsaFunction}
    {graph : opt.cfg.SegCfg} {base : Nat} {defRow defIndex useRow useIndex : Std.U32}
    {useBlock : ssa.SsaBlock} {runtime : Runtime World} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) → edges.val.length < 2 ^ 32)
    (atUse : f.blocks.val[useRow.val]? = some useBlock)
    (inside : useIndex.val < useBlock.instrs.val.length)
    (observed : state.frame.point.pc = blockPc f base useRow.val + useIndex.val)
    (available : graph.available f (.Instr defRow defIndex) useRow useIndex = ok true)
    (run : FunctionRun code.cfg runtime program process args callers state) :
    ∃ previous continuation writes,
      FunctionRun code.cfg runtime program process args callers previous ∧
      previous.frame.point.pc = blockPc f base defRow.val + defIndex.val ∧
      continuation.frame.point.pc = previous.frame.point.pc + 1 ∧
      FunctionTransfer runtime program previous continuation writes ∧
      code.cfg.edge previous.frame.point.pc continuation.frame.point.pc writes ∧
      FunctionSuffix code.cfg runtime program continuation state := by
  obtain ⟨definition, use, definitionAt, useAt, checked⟩ :=
    available_reference_points (base := base) built fits atUse inside available
  obtain ⟨defBlock, _, _, _, _, _, _, _, _, defBlockRead, defInstrRead, _⟩ :=
    production_instruction_availability available
  obtain ⟨blockIn, blockAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ defBlockRead
  obtain ⟨instrIn, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ defInstrRead
  have known : f.blocks.val[defRow.val]? = some defBlock := by
    simpa only [BeamcProofs.Ssa.cast_usize] using
      (List.getElem?_eq_getElem blockIn).trans (congrArg some blockAt.symm)
  have defInside : defIndex.val < defBlock.instrs.val.length := by
    simpa only [BeamcProofs.Ssa.cast_usize] using instrIn
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup (f := f) known
  rw [← rowAt, Nat.add_assoc] at definitionAt
  have reaches : ∃ continuation, FunctionRun code.cfg runtime program process args callers continuation ∧
      continuation.frame.point.pc = blockPc f base before.length + (defIndex.val + 1) ∧
      FunctionSuffix code.cfg runtime program continuation state := by
    rcases checked with ⟨_, sameRow, earlier⟩ | ⟨different, dominates⟩
    · subst useRow
      have same : useBlock = defBlock := Option.some.inj (atUse.symm.trans known)
      subst useBlock
      rw [← rowAt] at observed
      exact code.reached_earlier_index layout (Nat.le_of_lt inside) earlier observed run
    · rw [← observed] at useAt
      obtain ⟨entry, reached, atEntry, suffix⟩ :=
        code.checked_run_visits built fits edgesFit dominates useAt run
      have beyond : ¬ referenceSegment f base state.frame.point.pc definition :=
        fun equal => different (reference_segment_unique equal useAt)
      exact suffix_reaches_continuation code layout defInside definitionAt reached atEntry suffix beyond
  obtain ⟨continuation, reached, atContinuation, suffix⟩ := reaches
  obtain ⟨previous, writes, reachedPrevious, atPrevious, transfer, edge⟩ :=
    reference_continuation_incoming code layout defInside atContinuation reached
  refine ⟨previous, continuation, writes, reachedPrevious, by rwa [rowAt] at atPrevious,
    by omega, transfer, edge, suffix⟩


/-- Reading a source instruction's reference PC finds its actual translation
in the linked module. -/
theorem ReferenceFunctionCode.instruction_at {program : Program} {f : ssa.SsaFunction}
    {base row index : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (code : ReferenceFunctionCode program f base)
    (blockAt : f.blocks.val[row]? = some block)
    (instructionAt : block.instrs.val[index]? = some instruction) :
    ∃ actual,
      (program.blocks f.mod_atom.val)[blockPc f base row + index]? = some actual ∧
      CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some actual := by
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup blockAt
  have indexInside := (List.getElem?_eq_some_iff.mp instructionAt).1
  have region := reference_pc_inside (base := base) layout (Nat.le_of_lt indexInside)
  rw [rowAt, ← lowered_function_size code.entryRead code.lowered] at region
  let pc := blockPc f base row + index
  change base ≤ pc ∧ pc < base + code.compiled.size at region
  have offset : pc - base < code.compiled.size := by omega
  have actualRead : code.compiled[pc - base]? = some code.compiled[pc - base] :=
    Array.getElem?_eq_getElem offset
  obtain ⟨prior, following, b, j, currentLayout, currentPc, loweredAt⟩ :=
    lowered_function_position code.entryRead code.lowered actualRead
  have jInside : j ≤ b.instrs.val.length := by
    rcases loweredAt with ⟨_, found, _⟩ | ⟨_, final, _, _⟩
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).1
    · omega
  have equalPc : blockPc f base before.length + index = blockPc f base prior.length + j := by
    have atPc : pc = blockPc f base before.length + index := by simp only [pc, rowAt]
    omega
  obtain ⟨samePrefix, sameBlock, sameIndex⟩ :=
    reference_pc_same_block layout currentLayout (Nat.le_of_lt indexInside) jInside equalPc
  subst prior b j
  have translation : CoreToFullSsa.instr f base code.entry.params.val instruction code.link =
      some code.compiled[pc - base] := by
    rcases loweredAt with ⟨ins, found, decoded⟩ | ⟨_, last, _, _⟩
    · have same := Option.some.inj (found.symm.trans instructionAt)
      subst ins
      exact decoded
    · omega
  have lookup := code.codeRead (pc - base) offset
  have insideModule : base + (pc - base) = pc := by omega
  rw [insideModule, actualRead] at lookup
  exact ⟨_, lookup, translation⟩


/-- The last PC of a CoreSSA block is exactly the lowered terminator at
that location in the linked reference program. -/
theorem ReferenceFunctionCode.terminator_at {program : Program} {f : ssa.SsaFunction}
    {base row : Nat} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (blockAt : f.blocks.val[row]? = some block) :
    ∃ actual,
      (program.blocks f.mod_atom.val)[blockPc f base row + block.instrs.val.length]? =
        some (Block.control actual) ∧
      CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link = some actual := by
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup blockAt
  obtain ⟨lowered, loweredAt, width, lookup⟩ := lowered_function_block code.entryRead layout code.lowered
  have region := reference_pc_inside (base := base) layout
    (Nat.le_refl block.instrs.val.length)
  rw [rowAt, ← lowered_function_size code.entryRead code.lowered] at region
  let pc := blockPc f base row + block.instrs.val.length
  change base ≤ pc ∧ pc < base + code.compiled.size at region
  have offset : pc - base < code.compiled.size := by omega
  have lookupPc := lookup block.instrs.val.length (by rw [width]; omega)
  rw [rowAt] at lookupPc
  have site : pc - base = blockPc f base row - base + block.instrs.val.length := by
    have starts : base ≤ blockPc f base row := by
      rw [← rowAt, lowered_block_pc layout]
      omega
    unfold pc
    omega
  have codeAt := code.codeRead (pc - base) offset
  have absolute : base + (pc - base) = pc := by omega
  rw [absolute, site, lookupPc] at codeAt
  unfold CoreToFullSsa.block at loweredAt
  cases bodyCode : block.instrs.val.mapM (fun op => CoreToFullSsa.instr f base code.entry.params.val op code.link) with
  | none => rw [bodyCode] at loweredAt; cases loweredAt
  | some body =>
    cases result : CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link with
    | none => rw [bodyCode, result] at loweredAt; cases loweredAt
    | some term =>
      rw [bodyCode, result] at loweredAt
      change some (body ++ [.control term]) = some lowered at loweredAt
      have count := (List.mapM_eq_some_iff_forall₂.mp bodyCode).length_eq
      rw [← Option.some.inj loweredAt, List.getElem?_append_right count.ge, ← count, Nat.sub_self] at codeAt
      exact ⟨term, codeAt, rfl⟩

private theorem interior_pc_ne_block_entry {f : ssa.SsaFunction} {base row index target : Nat}
    {block : ssa.SsaBlock} (atRow : f.blocks.val[row]? = some block)
    (inside : index ≤ block.instrs.val.length) (positive : 0 < index)
    (targetInside : target < f.blocks.val.length) :
    blockPc f base row + index ≠ blockPc f base target := by
  intro same
  obtain ⟨before, after, source, rowAt⟩ := block_layout_for_lookup atRow
  obtain ⟨prior, b, following, destination, targetAt⟩ := block_layout_at_index targetInside
  have coincidence : blockPc f base before.length + index = blockPc f base prior.length + 0 := by
    rwa [rowAt, targetAt, Nat.add_zero]
  obtain ⟨_, _, zero⟩ := reference_pc_same_block source destination inside
    (Nat.zero_le b.instrs.val.length) coincidence
  omega

theorem reference_failure_is_entry {f : ssa.SsaFunction} {base target : Nat}
    {entry : List ssa.ValId} {link : Link} {instruction : ssa.SsaInstr} {body : PrimBlock}
    (lowered : CoreToFullSsa.instr f base entry instruction link = some (.prim body))
    (failure : body.failBlock = some target) :
    ∃ destination : ssa.BlockId, destination.val < f.blocks.val.length ∧
      target = blockPc f base destination.val := by
  have asEdge : (target, []) ∈ referenceSuccessors target (.prim body) := by
    simp [referenceSuccessors, primitiveSuccessors, failure]
  rcases lowered_instruction_successor lowered asEdge with impossible | ⟨destination, _, valid, entryAt⟩
  · omega
  · exact ⟨destination, valid, entryAt⟩

/-- The sequential edge of a reference primitive commits its actual
replacement slots. A failure exit can only reach a block entry. -/
theorem ReferenceFunctionCode.primitive_edge_commits {program : Program} {f : ssa.SsaFunction}
    {base row index : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {body : PrimBlock} {writes : List Nat}
    (code : ReferenceFunctionCode program f base)
    (blockAt : f.blocks.val[row]? = some block)
    (point : block.instrs.val[index]? = some instruction)
    (placed : (program.blocks f.mod_atom.val)[blockPc f base row + index]? = some (.prim body))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (step : code.cfg.edge (blockPc f base row + index) (blockPc f base row + index + 1) writes) :
    writes = body.replacements := by
  simp only [ReferenceFunctionCode.cfg, FunctionCfg.edge, FunctionCfg.ofProgram, placed,
    primitiveSuccessors, List.mem_cons] at step
  rcases step with success | failure
  · exact (Prod.mk.inj success).2
  · cases fail : body.failBlock with
    | none => simp [fail] at failure
    | some target =>
      simp only [fail, List.mem_singleton] at failure
      have equal := (Prod.mk.inj failure).1
      have inside := (List.getElem?_eq_some_iff.mp point).1
      obtain ⟨destination, fits, entryAt⟩ := reference_failure_is_entry lowered fail
      exact (interior_pc_ne_block_entry (base := base) blockAt
        (show index + 1 ≤ block.instrs.val.length from inside) (by omega) fits
        (by simpa only [Nat.add_assoc] using equal.trans entryAt)).elim

/-- A register initialized in the activation stays initialized along its
concrete suffix. Every later write commits a replacement value. -/
theorem FunctionSuffix.defined {program : Program} {cfg : FunctionCfg}
    {runtime : Runtime World} {before after : State World} {slot : Nat}
    (path : FunctionSuffix cfg runtime program before after)
    (initial : ∃ value, before.frame.regs slot = some value) :
    ∃ value, after.frame.regs slot = some value := by
  induction path with
  | refl => exact initial
  | tail prior step ih =>
    obtain ⟨writes, transfer, _⟩ := step
    by_cases wrote : slot ∈ writes
    · exact transfer.registers.defined slot wrote
    · obtain ⟨value, current⟩ := ih
      exact ⟨value, (transfer.registers.unchanged slot wrote).trans current⟩

/-- A successfully constructed production graph fits the original block
count in its index representation. -/
theorem production_block_count_fits {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) : f.blocks.val.length < 2 ^ 32 :=
  (reference_block_count_le_segments f.blocks.val).trans_lt (production_segment_count_fits built)


/-- An observed local primitive step to the next source slot is a successful
evaluation. A same-activation failure needs an explicit block entry or an
installed handler. -/
theorem ReferenceFunctionCode.sequential_primitive_evaluates
    {program : Program} {f : ssa.SsaFunction} {base row index slot : Nat}
    {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {body : PrimBlock}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (code : ReferenceFunctionCode program f base)
    (blockAt : f.blocks.val[row]? = some block)
    (point : block.instrs.val[index]? = some instruction)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some (.prim body))
    (located : before.frame.point.pc = blockPc f base row + index)
    (next : after.frame.point.pc = before.frame.point.pc + 1)
    (outputs : body.replacements = [slot])
    (handlers : before.frame.handlers = [])
    (stack : after.stack = before.stack)
    (takes : execPrim runtime before body = .next trace after) :
    ∃ inputs value resultProcess,
      body.args.mapM (Operand.read before.frame.regs) = some inputs ∧
      body.op.eval runtime before.currentModule before.process inputs =
        .values [value] resultProcess trace ∧
      after = { before with process := resultProcess }.advance.withRegs
        (before.frame.regs.write slot value) := by
  cases reads : body.args.mapM (Operand.read before.frame.regs) with
  | none => simp [execPrim, reads] at takes
  | some inputs =>
    cases evaluates : body.op.eval runtime before.currentModule before.process inputs with
    | malformed => simp [execPrim, reads, evaluates] at takes
    | values results process emitted =>
      cases results with
      | nil => simp [execPrim, reads, evaluates, outputs, bindResults] at takes
      | cons result remaining =>
        cases remaining with
        | nil =>
          simp only [execPrim, reads, evaluates, outputs] at takes
          change TracedStep.next emitted
              ({ before with process := process }.advance.withRegs (before.frame.regs.write slot result)) =
            .next trace after at takes
          obtain ⟨rfl, rfl⟩ := TracedStep.next.inj takes
          exact ⟨inputs, result, process, rfl, evaluates, rfl⟩
        | cons nextResult rest =>
          simp [execPrim, reads, evaluates, outputs, bindResults] at takes
    | failed exception process emitted =>
      cases failure : body.failBlock with
      | some target =>
        have exit := (execPrim_sideExit_effect runtime before body reads evaluates failure takes).1
        obtain ⟨destination, valid, atEntry⟩ := reference_failure_is_entry lowered failure
        have inside := (List.getElem?_eq_some_iff.mp point).1
        have forbidden := interior_pc_ne_block_entry (base := base) blockAt
          (show index + 1 ≤ block.instrs.val.length from inside) (by omega) valid
        exfalso
        apply forbidden
        rw [← Nat.add_assoc, ← located, ← next, exit, atEntry]
      | none =>
        let raised : State World := { before with process }
        have translated : (raised.raise exception).prepend emitted = .next trace after := by
          simpa only [execPrim, reads, evaluates, failure] using takes
        cases raisedStep : raised.raise exception with
        | stuck | done | blocked => simp [raisedStep, TracedStep.prepend] at translated
        | next details resumed =>
          simp only [raisedStep, TracedStep.prepend, TracedStep.next.injEq] at translated
          obtain ⟨_, rfl⟩ := translated
          obtain ⟨handler, inFrame, _, _⟩ := raise_local_effect raised exception raisedStep stack
          change handler ∈ before.frame.handlers at inFrame
          simp [handlers] at inFrame

private def PcPathAvoiding (cfg : FunctionCfg) (excluded last : Nat) : Prop :=
  Relation.ReflTransGen (fun source target =>
    (∃ writes, cfg.edge source target writes) ∧ target ≠ excluded) cfg.entry last

private theorem PcPathAvoiding.inside {cfg : FunctionCfg} {excluded last : Nat}
    (closed : cfg.Closed) (path : PcPathAvoiding cfg excluded last) :
    cfg.contains last := by
  induction path with
  | refl => exact ⟨Nat.le_refl _, closed.entry⟩
  | tail _ step ih =>
    obtain ⟨⟨_, edge⟩, _⟩ := step
    exact closed.successor ih edge

private theorem reference_avoiding_earlier_index {program : Program} {f : ssa.SsaFunction}
    {base pc earlier index : Nat}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (positive : 0 < earlier) (ordered : earlier ≤ index)
    (inside : index ≤ block.instrs.val.length)
    (located : pc = blockPc f base before.length + index)
    (path : PcPathAvoiding code.cfg (blockPc f base before.length + earlier) pc) : False := by
  induction path generalizing index with
  | refl =>
    rw [lowered_block_pc layout] at located
    change base = base + instructionCount before + before.length + index at located
    omega
  | @tail prior current walked step ih =>
    obtain ⟨⟨writes, edge⟩, excludes⟩ := step
    have larger : earlier < index := by omega
    have adjacent := code.into_block_linear layout (by omega) inside located (PcPathAvoiding.inside code.closed walked) edge
    exact ih (index := index - 1) (by omega) (by omega) (by omega)

private theorem reference_avoiding_before_definition {program : Program} {f : ssa.SsaFunction}
    {base pc defIndex : Nat} {definition : Std.U32}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (defInside : defIndex < block.instrs.val.length)
    (definitionAt : referenceSegment f base (blockPc f base before.length + (defIndex + 1)) definition)
    (path : PcPathAvoiding code.cfg (blockPc f base before.length + (defIndex + 1)) pc) :
    (pc < blockPc f base before.length + (defIndex + 1) ∧ referenceSegment f base pc definition) ∨
      (definition ≠ 0#u32 ∧ Relation.ReflTransGen
        (fun source next => (∃ writes, code.cfg.edge source next writes) ∧
          ¬referenceSegment f base next definition) base pc) := by
  classical
  induction path with
  | refl =>
    by_cases root : definition = 0#u32
    · refine .inl ⟨?_, root.symm ▸ reference_root code⟩
      rw [lowered_block_pc layout]
      change base < base + instructionCount before + before.length + (defIndex + 1)
      omega
    · exact .inr ⟨root, .refl⟩
  | @tail previous current prior step ih =>
    obtain ⟨⟨writes, edge⟩, excludes⟩ := step
    have contained := PcPathAvoiding.inside code.closed prior
    rcases ih with ⟨early, assigned⟩ | ⟨nonroot, skipped⟩
    · obtain ⟨bound, remains⟩ :=
        reference_steps_until_definition code layout defInside definitionAt assigned early contained edge
      exact .inl ⟨Nat.lt_of_le_of_ne bound excludes, remains⟩
    · by_cases atDefinition : referenceSegment f base current definition
      · apply Or.inl
        refine ⟨?_, atDefinition⟩
        by_contra late
        obtain ⟨index, inside, located⟩ := reference_segment_pc_located code layout
          (show defIndex + 1 ≤ block.instrs.val.length from defInside) definitionAt
          (code.closed.successor contained edge) atDefinition
        exact reference_avoiding_earlier_index code layout (by omega) (by omega)
          inside located (prior.tail ⟨⟨writes, edge⟩, excludes⟩)
      · exact .inr ⟨nonroot, skipped.tail ⟨⟨writes, edge⟩, atDefinition⟩⟩

/-- Every reference CFG path reaching an available use passes through the
representative instruction's successful continuation. -/
theorem ReferenceFunctionCode.available_dominates_pc {program : Program} {f : ssa.SsaFunction}
    {graph : opt.cfg.SegCfg} {base : Nat} {defRow defIndex useRow useIndex : Std.U32}
    {useBlock : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (built : opt.cfg.build_seg f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ starts edges : alloc.vec.Vec Std.U32,
      opt.cfg.dom_intervals (UScalar.cast .Usize graph.total) starts.deref edges.deref =
        ok (graph.dom_pre, graph.dom_last) → edges.val.length < 2 ^ 32)
    (atUse : f.blocks.val[useRow.val]? = some useBlock)
    (inside : useIndex.val < useBlock.instrs.val.length)
    (available : graph.available f (.Instr defRow defIndex) useRow useIndex = ok true) :
    ¬ Relation.ReflTransGen (fun fromPc toPc => (∃ writes, code.cfg.edge fromPc toPc writes) ∧
        toPc ≠ blockPc f base defRow.val + (defIndex.val + 1))
      base (blockPc f base useRow.val + useIndex.val) := by
  obtain ⟨definition, use, defAt, useAt, checked⟩ :=
    available_reference_points (base := base) built fits atUse inside available
  obtain ⟨defBlock, _, _, _, _, _, _, _, _, defBlockRead, defInstrRead, _⟩ :=
    production_instruction_availability available
  obtain ⟨blockIn, blockAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ defBlockRead
  obtain ⟨instrIn, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ defInstrRead
  have known : f.blocks.val[defRow.val]? = some defBlock := by
    simpa only [BeamcProofs.Ssa.cast_usize] using
      (List.getElem?_eq_getElem blockIn).trans (congrArg some blockAt.symm)
  have defInside : defIndex.val < defBlock.instrs.val.length := by
    simpa only [BeamcProofs.Ssa.cast_usize] using instrIn
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup (f := f) known
  rw [← rowAt, Nat.add_assoc] at defAt
  intro path
  rw [← rowAt] at path
  rcases checked with ⟨_, sameRow, earlier⟩ | ⟨different, checked⟩
  · subst useRow
    have same : useBlock = defBlock := Option.some.inj (atUse.symm.trans known)
    subst useBlock
    exact reference_avoiding_earlier_index code layout (by omega) (by omega)
      (Nat.le_of_lt inside) (congrArg (fun row => blockPc f base row + useIndex.val) rowAt.symm) path
  · rcases reference_avoiding_before_definition code layout defInside defAt path with early | ⟨nonroot, skipped⟩
    · exact different (reference_segment_unique early.2 useAt)
    · rcases code.checked_dominates built fits edgesFit checked useAt with root | eliminate
      · exact nonroot root
      · exact eliminate skipped

private def blockDefinitionSites (block : ssa.SsaBlock) : List (List ssa.ValId) :=
  block.params.val :: block.instrs.val.map verifierDestinations

/-- A source value becomes available at its parameter entry or at its
defining instruction's successful continuation. -/
def ReferenceWriteSite (f : ssa.SsaFunction) (base : Nat) (value : ssa.ValId) (pc : Nat) : Prop :=
  ∃ (row offset : Nat) (block : ssa.SsaBlock) (destinations : List ssa.ValId),
    f.blocks.val[row]? = some block ∧ (blockDefinitionSites block)[offset]? = some destinations ∧
    value ∈ destinations ∧ pc = blockPc f base row + offset

private theorem unique_list_owner {α β : Type} {items : List α} {values : α → List β}
    {index next : Nat} {first second : α} {value : β}
    (unique : (items.flatMap values).Nodup)
    (atFirst : items[index]? = some first) (atSecond : items[next]? = some second)
    (inFirst : value ∈ values first) (inSecond : value ∈ values second) : index = next := by
  obtain ⟨insideFirst, firstItem⟩ := List.getElem?_eq_some_iff.mp atFirst
  obtain ⟨insideSecond, secondItem⟩ := List.getElem?_eq_some_iff.mp atSecond
  have disjoint := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp unique).2
  rcases Nat.lt_trichotomy index next with earlier | same | later
  · have distinct := disjoint index next insideFirst insideSecond earlier
    exact (distinct (firstItem.symm ▸ inFirst) (secondItem.symm ▸ inSecond)).elim
  · exact same
  · have distinct := disjoint next index insideSecond insideFirst later
    exact (distinct (secondItem.symm ▸ inSecond) (firstItem.symm ▸ inFirst)).elim

private theorem blockDefinitionSites_flatten (block : ssa.SsaBlock) :
    (blockDefinitionSites block).flatMap id = verifierBlockDefinitions block := by
  simp [blockDefinitionSites, verifierBlockDefinitions, List.flatMap_map]

private theorem mem_verifierBlockDefinitions {block : ssa.SsaBlock} {offset : Nat}
    {definitions : List ssa.ValId} {value : ssa.ValId}
    (located : (blockDefinitionSites block)[offset]? = some definitions)
    (defined : value ∈ definitions) : value ∈ verifierBlockDefinitions block := by
  rw [← blockDefinitionSites_flatten]
  have inside := (List.getElem?_eq_some_iff.mp located)
  exact List.mem_flatMap.mpr ⟨definitions, inside.2 ▸ List.getElem_mem inside.1, defined⟩

theorem ReferenceWriteSite.unique {f : ssa.SsaFunction} {base : Nat} {value : ssa.ValId}
    {left right : Nat} (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (first : ReferenceWriteSite f base value left) (second : ReferenceWriteSite f base value right) :
    left = right := by
  obtain ⟨row, index, block, definitions, atBlock, atDefs, present, leftAt⟩ := first
  obtain ⟨otherRow, otherIndex, otherBlock, otherDefinitions, atOther, atOtherDefs, also, rightAt⟩ := second
  have sameRow := unique_list_owner unique atBlock atOther
    (mem_verifierBlockDefinitions atDefs present) (mem_verifierBlockDefinitions atOtherDefs also)
  subst otherRow
  have sameBlock := Option.some.inj (atBlock.symm.trans atOther)
  subst otherBlock
  have valid := List.getElem_mem (List.getElem?_eq_some_iff.mp atBlock).1
  have blockUnique := (List.nodup_flatMap.mp unique).1 block
    ((List.getElem?_eq_some_iff.mp atBlock).2 ▸ valid)
  rw [← blockDefinitionSites_flatten] at blockUnique
  have sameIndex := unique_list_owner (values := id) blockUnique atDefs atOtherDefs present also
  rw [leftAt, rightAt, sameIndex]

/-- A verifier-accepted SSA result identifies one concrete defining
instruction position. -/
theorem unique_instruction_destination {f : ssa.SsaFunction} {value : ssa.ValId}
    {firstRow secondRow firstColumn secondColumn : Nat}
    {firstBlock secondBlock : ssa.SsaBlock} {first second : ssa.SsaInstr}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (atFirst : f.blocks.val[firstRow]? = some firstBlock)
    (atSecond : f.blocks.val[secondRow]? = some secondBlock)
    (firstRead : firstBlock.instrs.val[firstColumn]? = some first)
    (secondRead : secondBlock.instrs.val[secondColumn]? = some second)
    (firstDef : value ∈ verifierDestinations first)
    (secondDef : value ∈ verifierDestinations second) :
    firstRow = secondRow ∧ firstColumn = secondColumn := by
  have firstSite : (blockDefinitionSites firstBlock)[firstColumn + 1]? = some (verifierDestinations first) := by
    simp only [blockDefinitionSites, List.getElem?_cons_succ, List.getElem?_map, firstRead, Option.map_some]
  have secondSite : (blockDefinitionSites secondBlock)[secondColumn + 1]? = some (verifierDestinations second) := by
    simp only [blockDefinitionSites, List.getElem?_cons_succ, List.getElem?_map, secondRead, Option.map_some]
  have sameRow := unique_list_owner unique atFirst atSecond
    (mem_verifierBlockDefinitions firstSite firstDef) (mem_verifierBlockDefinitions secondSite secondDef)
  subst secondRow
  have sameBlock := Option.some.inj (atFirst.symm.trans atSecond)
  subst secondBlock
  have blockUnique := (List.nodup_flatMap.mp unique).1 firstBlock (List.mem_of_getElem? atFirst)
  rw [← blockDefinitionSites_flatten] at blockUnique
  have same := unique_list_owner (values := id) blockUnique firstSite secondSite firstDef secondDef
  exact ⟨rfl, by omega⟩

/-- A slot defined by a source instruction cannot also be any row's parameter. -/
theorem instruction_destination_not_parameter {f : ssa.SsaFunction} {value : ssa.ValId}
    {row paramRow column : Nat} {block parameterBlock : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (atRow : f.blocks.val[row]? = some block)
    (atParamRow : f.blocks.val[paramRow]? = some parameterBlock)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (defined : value ∈ verifierDestinations instruction) : value ∉ parameterBlock.params.val := by
  intro parameter
  have atDefinition : (blockDefinitionSites block)[column + 1]? = some (verifierDestinations instruction) := by
    simp [blockDefinitionSites, List.getElem?_map, atInstruction]
  have atParameter : (blockDefinitionSites parameterBlock)[0]? = some parameterBlock.params.val := rfl
  have sameRow := unique_list_owner unique atRow atParamRow
    (mem_verifierBlockDefinitions atDefinition defined) (mem_verifierBlockDefinitions atParameter parameter)
  subst paramRow
  cases Option.some.inj (atRow.symm.trans atParamRow)
  have blockUnique := (List.nodup_flatMap.mp unique).1 block (List.mem_of_getElem? atRow)
  rw [← blockDefinitionSites_flatten] at blockUnique
  have same := unique_list_owner (values := id) blockUnique atDefinition atParameter defined parameter
  omega

/-- Each actual reference CFG write comes from a source definition at the
arriving PC. -/
theorem ReferenceFunctionCode.write_site {program : Program} {f : ssa.SsaFunction}
    {base pc next slot : Nat} {writes : List Nat}
    (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc)
    (edge : code.cfg.edge pc next writes)
    (written : slot ∈ writes) :
    ∃ value, slot = CoreToFullSsa.slot code.entry.params.val value ∧ ReferenceWriteSite f base value next := by
  obtain ⟨actual, read, takes⟩ := reference_code_at code inside edge
  obtain ⟨before, after, block, index, layout, located, atBlock⟩ :=
    lowered_function_position code.entryRead code.lowered read
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have fromPc : pc = blockPc f base before.length + index := by omega
  rcases atBlock with ⟨instruction, atInstr, lowered⟩ | ⟨term, _, rfl, lowered⟩
  · rcases lowered_instruction_transfer lowered takes with ⟨nextPc, commits⟩ | ⟨_, _, _, _, noneWritten, _⟩
    · rw [commits] at written
      obtain ⟨value, defined, valueSlot⟩ := List.mem_map.mp written
      have atSource : f.blocks.val[before.length]? = some block := by
        rw [layout, List.getElem?_append_right (Nat.le_refl _)]
        simp
      refine ⟨value, valueSlot.symm, before.length, index + 1, block,
        verifierDestinations instruction, atSource, ?_, defined, ?_⟩
      · simp [blockDefinitionSites, List.getElem?_map, atInstr]
      · omega
    · simp [noneWritten] at written
  · change (next, writes) ∈ controlSuccessors pc [] term at takes
    obtain ⟨target, _, actual, atTarget, nextAt, commits⟩ := lowered_terminator_transfer lowered takes
    rw [commits] at written
    obtain ⟨value, parameter, valueSlot⟩ := List.mem_map.mp written
    exact ⟨value, valueSlot.symm, target.val, 0, actual, actual.params.val,
      atTarget, rfl, parameter, nextAt.trans (Nat.add_zero _).symm⟩

/-- Successful CoreSSA verification fixes the sole PC at which a chosen
lowered SSA register can be written within this function. -/
theorem ReferenceFunctionCode.write_only_at {program : Program} {f : ssa.SsaFunction}
    {base pc next destination : Nat} {writes : List Nat} {value : ssa.ValId}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (chosen : ReferenceWriteSite f base value destination)
    (inside : code.cfg.contains pc)
    (takes : code.cfg.edge pc next writes)
    (written : CoreToFullSsa.slot code.entry.params.val value ∈ writes) :
    next = destination := by
  obtain ⟨other, same, actual⟩ := code.write_site inside takes written
  have equal := CoreToFullSsa.slot_injective code.entry.params.val same
  subst other
  exact actual.unique (verified_unique_destinations accepted fits) chosen

private theorem reference_block_entry_label {f : ssa.SsaFunction} {base : Nat}
    {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (decomposition : f.blocks.val = before ++ block :: after) :
    (referenceSegmentsFrom 0 f.blocks.val)[blockPc f base before.length - base]? =
      some (segmentCount before) := by
  simpa [sideExitCount] using
    reference_segment_at (base := base) (index := 0) decomposition (Nat.zero_le block.instrs.val.length)

private theorem reference_verifier_successor {program : Program} {f : ssa.SsaFunction}
    {graph : ssa.verify.SegGraph} {base pc next source : Nat} {writes : List Nat}
    (code : ReferenceFunctionCode program f base)
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (inside : code.cfg.contains pc) (edge : code.cfg.edge pc next writes)
    (sourceAt : (referenceSegmentsFrom 0 f.blocks.val)[pc - base]? = some source) :
    ∃ target, (referenceSegmentsFrom 0 f.blocks.val)[next - base]? = some target ∧
      (source = target ∨ BeamcProofs.Ssa.SegmentEdge graph source target) := by
  obtain ⟨_, atPc, takes⟩ := reference_code_at code inside edge
  obtain ⟨before, after, block, index, layout, offset, atBlock⟩ :=
    lowered_function_position code.entryRead code.lowered atPc
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have position : pc = blockPc f base before.length + index := by omega
  have atIndex : index ≤ block.instrs.val.length := by
    rcases atBlock with ⟨_, found, _⟩ | ⟨_, terminator, _, _⟩
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).1
    · omega
  have sourceNumber : source = segmentCount before + sideExitCount (block.instrs.val.take index) := by
    rw [position] at sourceAt
    exact Option.some.inj (sourceAt.symm.trans (reference_segment_at layout atIndex))
  rcases atBlock with ⟨instruction, found, translated⟩ | ⟨term, terminal, rfl, translated⟩
  · obtain ⟨inCode, atInstr⟩ := List.getElem?_eq_some_iff.mp found
    let earlier := block.instrs.val.take index
    have split : block.instrs.val = earlier ++ instruction :: block.instrs.val.drop (index + 1) := by
      dsimp [earlier]
      rw [← atInstr, ← List.drop_eq_getElem_cons inCode, List.take_append_drop]
    rcases lowered_instruction_successor translated takes with linear | ⟨destination, side, valid, jump⟩
    · have advances : next = blockPc f base before.length + (index + 1) := by omega
      have numbered := reference_segment_at (base := base) layout (Nat.succ_le_of_lt inCode)
      rw [← advances, reference_trim_next found] at numbered
      cases exits : edgeOf instruction with
      | none =>
        refine ⟨source, ?_, .inl rfl⟩
        simpa only [exits, Option.isSome_none, Bool.toNat_false, Nat.add_zero, sourceNumber] using numbered
      | some target =>
        exact ⟨source + 1, by simpa only [exits, Option.isSome_some, Bool.toNat_true,
          ← Nat.add_assoc, ← sourceNumber] using numbered,
          .inr (by rw [sourceNumber]; exact (verifier_instruction_edges built edgesFit layout split exits).1)⟩
    · obtain ⟨targetBefore, targetBlock, targetAfter, targetLayout, targetRow⟩ := block_layout_at_index valid
      have nextAt := reference_block_entry_label (base := base) targetLayout
      rw [targetRow, ← jump] at nextAt
      refine ⟨segmentCount targetBefore, nextAt, .inr ?_⟩
      rw [sourceNumber]
      exact (verifier_instruction_edges built edgesFit layout split side).2 targetLayout targetRow.symm
  · change (next, writes) ∈ controlSuccessors pc [] term at takes
    obtain ⟨destination, listed, valid, jump⟩ := lowered_terminator_successor translated takes
    obtain ⟨targetBefore, targetBlock, targetAfter, targetLayout, targetRow⟩ := block_layout_at_index valid
    have targetAt := reference_block_entry_label (base := base) targetLayout
    rw [targetRow, ← jump] at targetAt
    refine ⟨segmentCount targetBefore, targetAt, .inr ?_⟩
    rw [sourceNumber, terminal, List.take_length]
    exact verifier_terminator_edge built edgesFit layout targetLayout targetRow.symm listed

/-- A path in reference code which skips a given segment is also accepted by
the actual CoreSSA verifier graph as a segment walk skipping it. -/
theorem ReferenceFunctionCode.verifier_walk_avoiding {program : Program} {f : ssa.SsaFunction}
    {graph : ssa.verify.SegGraph} {base pc : Nat} {avoided : Std.U32}
    (code : ReferenceFunctionCode program f base)
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (notRoot : avoided ≠ 0#u32)
    (walk : Relation.ReflTransGen
      (fun source target => (∃ writes, code.cfg.edge source target writes) ∧
        ¬referenceSegment f base target avoided) base pc) :
    ∃ (last : Nat) (segments : List Nat),
      (referenceSegmentsFrom 0 f.blocks.val)[pc - base]? = some last ∧
      BeamcProofs.Ssa.SegmentWalk graph last segments ∧ avoided.val ∉ segments := by
  suffices step : ∃ (last : Nat) (segments : List Nat),
      code.cfg.contains pc ∧ (referenceSegmentsFrom 0 f.blocks.val)[pc - base]? = some last ∧
      BeamcProofs.Ssa.SegmentWalk graph last segments ∧ avoided.val ∉ segments by
    obtain ⟨last, segments, _, atLast, walked, absent⟩ := step
    exact ⟨last, segments, atLast, walked, absent⟩
  induction walk with
  | refl =>
    exact ⟨0, [0], ⟨by rfl, code.closed.entry⟩, reference_root code, .entry, by
      intro root
      exact notRoot (UScalar.eq_of_val_eq (List.mem_singleton.mp root))⟩
  | tail _ step ih =>
    obtain ⟨last, segments, inside, assigned, walked, absent⟩ := ih
    obtain ⟨⟨writes, edge⟩, skipped⟩ := step
    obtain ⟨target, atTarget, same | moved⟩ :=
      reference_verifier_successor code built edgesFit inside edge assigned
    · exact ⟨target, segments, code.closed.successor inside edge, atTarget, same ▸ walked, absent⟩
    · refine ⟨target, target :: segments, code.closed.successor inside edge,
        atTarget, walked.next moved, ?_⟩
      intro found
      rcases List.mem_cons.mp found with isTarget | before
      · apply skipped
        unfold referenceSegment
        rw [isTarget]
        exact atTarget
      · exact absent before

private theorem reference_avoids_block_entry {program : Program} {f : ssa.SsaFunction}
    {base pc index : Nat} {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (afterEntry : base < blockPc f base before.length)
    (inside : index ≤ block.instrs.val.length)
    (located : pc = blockPc f base before.length + index)
    (path : PcPathAvoiding code.cfg (blockPc f base before.length) pc) : False := by
  induction path generalizing index with
  | refl =>
    change base = blockPc f base before.length + index at located
    omega
  | @tail previous current prior step ih =>
    obtain ⟨⟨writes, edge⟩, skips⟩ := step
    have positive : 0 < index := by omega
    have adjacent := code.into_block_linear layout positive inside located
      (PcPathAvoiding.inside code.closed prior) edge
    exact ih (index := index - 1) (by omega) (by omega)

private theorem reference_avoids_parameter_segment {program : Program} {f : ssa.SsaFunction}
    {base pc : Nat} {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    {definition : Std.U32}
    (code : ReferenceFunctionCode program f base)
    (layout : f.blocks.val = before ++ block :: after)
    (afterEntry : base < blockPc f base before.length)
    (definitionAt : referenceSegment f base (blockPc f base before.length) definition)
    (path : PcPathAvoiding code.cfg (blockPc f base before.length) pc) :
    definition ≠ 0#u32 ∧ Relation.ReflTransGen
      (fun source target => (∃ writes, code.cfg.edge source target writes) ∧
        ¬referenceSegment f base target definition) base pc := by
  have anchor : referenceSegment f base (blockPc f base before.length + 0) definition :=
    by simpa only [Nat.add_zero] using definitionAt
  have excludes {pc : Nat} (path : PcPathAvoiding code.cfg (blockPc f base before.length) pc) :
      ¬referenceSegment f base pc definition := by
    intro assigned
    obtain ⟨index, inside, located⟩ := reference_segment_pc_located code layout
      (Nat.zero_le _) anchor (PcPathAvoiding.inside code.closed path) assigned
    exact reference_avoids_block_entry code layout afterEntry inside located path
  refine ⟨fun equal => excludes (pc := base) .refl (equal.symm ▸ reference_root code), ?_⟩
  induction path with
  | refl => exact .refl
  | tail prior step ih =>
    exact ih.tail ⟨step.1, excludes (prior.tail step)⟩

private theorem reference_instruction_position {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {base : Nat} {row column : Std.Usize} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start tag label : Std.U32}
    (built : ssa.verify.build_segments f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (atInstruction : alloc.vec.Vec.index_usize block.instrs column = ok instruction)
    (atStart : alloc.vec.Vec.index_usize graph.base row = ok start)
    (atTag : graph.seg_of row column = ok tag)
    (numbered : start + tag = ok label) :
    referenceSegment f base (blockPc f base row.val + column.val) label := by
  obtain ⟨rowInside, atRow⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atBlock)
  have read : f.blocks.val[row.val]? = some block :=
    (List.getElem?_eq_getElem rowInside).trans (congrArg some atRow.symm)
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup read
  obtain ⟨columnInside, _⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atInstruction)
  obtain ⟨blockStart, instructionTag⟩ :=
    verifier_instruction_segment built fits atBlock atInstruction atStart atTag
  have resolved := UScalar.add_equiv start tag
  rw [numbered] at resolved
  simp at resolved
  have prefixBlocks : f.blocks.val.take row.val = before := by
    rw [layout, ← rowAt, List.take_left]
  unfold referenceSegment
  rw [resolved.2.1, blockStart, instructionTag, prefixBlocks, ← rowAt]
  exact reference_segment_at layout (Nat.le_of_lt columnInside)

private theorem reference_verifier_segment_required {program : Program} {f : ssa.SsaFunction}
    {graph : ssa.verify.SegGraph} {base pc : Nat} {definition use : Std.U32}
    (code : ReferenceFunctionCode program f base)
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (atUse : referenceSegment f base pc use)
    (every : ∀ path, BeamcProofs.Ssa.SegmentWalk graph use.val path → definition.val ∈ path)
    (nonroot : definition ≠ 0#u32)
    (bypass : Relation.ReflTransGen
      (fun source target => (∃ writes, code.cfg.edge source target writes) ∧
        ¬referenceSegment f base target definition) base pc) : False := by
  obtain ⟨last, path, atLast, walked, absent⟩ :=
    code.verifier_walk_avoiding built edgesFit nonroot bypass
  have equal : last = use.val := Option.some.inj (atLast.symm.trans atUse)
  exact absent (every path (equal ▸ walked))

private theorem reference_index_fits {f : ssa.SsaFunction} {block : ssa.SsaBlock}
    {i : Nat}
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (present : block ∈ f.blocks.val)
    (inside : i ≤ block.instrs.val.length) : i < 2 ^ 32 := by
  have each : block.instrs.val.length ≤ instructionCount f.blocks.val :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨block, present, rfl⟩)
  exact (inside.trans each).trans_lt fits

private theorem reference_signed_index {i : Std.Usize} (fits : i.val < 2 ^ 32) :
    (UScalar.hcast .I64 i).val = (i.val : Int) := by
  rw [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
  apply Int.bmod_eq_of_le
  · norm_num
  · norm_num
    omega

private theorem reference_parameter_write_dominates {program : Program} {f : ssa.SsaFunction}
    {graph : ssa.verify.SegGraph} {base pc : Nat}
    {value : ssa.ValId} {definition use : Std.U32}
    {row : Std.Usize} {block : ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (atUse : referenceSegment f base pc use)
    (every : ∀ path, BeamcProofs.Ssa.SegmentWalk graph use.val path → definition.val ∈ path)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (atEntry : alloc.vec.Vec.index_usize graph.base row = ok definition)
    (parameter : value ∈ block.params.val) :
    ∃ writer, ReferenceWriteSite f base value writer ∧
      (writer = base ∨ ¬PcPathAvoiding code.cfg writer pc) := by
  obtain ⟨rowInside, atRow⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atBlock)
  have read : f.blocks.val[row.val]? = some block :=
    (List.getElem?_eq_getElem rowInside).trans (congrArg some atRow.symm)
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup read
  refine ⟨blockPc f base row.val, ⟨row.val, 0, block, block.params.val, read,
    rfl, parameter, (Nat.add_zero _).symm⟩, ?_⟩
  rw [← rowAt]
  by_cases atRoot : blockPc f base before.length = base
  · exact .inl atRoot
  refine .inr fun bypass => ?_
  have afterEntry : base < blockPc f base before.length := by
    have start := lowered_block_pc (base := base) layout
    omega
  have entryLabel : referenceSegment f base (blockPc f base before.length) definition := by
    obtain ⟨inside, placed⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atEntry)
    have number : (graph.base.val.map UScalar.val)[before.length]? = some definition.val := by
      rw [rowAt, List.getElem?_map, List.getElem?_eq_getElem inside, ← placed]
      rfl
    have label := Option.some.inj ((verifier_block_segment built layout).symm.trans number)
    unfold referenceSegment
    rw [← label]
    exact reference_block_entry_label layout
  obtain ⟨nonroot, skipped⟩ := reference_avoids_parameter_segment code layout afterEntry entryLabel bypass
  exact reference_verifier_segment_required code built edgesFit atUse every nonroot skipped

private theorem reference_value_add {left right answer : Std.U32} (run : left + right = ok answer) :
    answer.val = left.val + right.val := by
  have calculation := UScalar.add_equiv left right
  rw [run] at calculation
  simp at calculation
  exact calculation.2.1

private theorem reference_destination_write_dominates {program : Program} {f : ssa.SsaFunction}
    {graph : ssa.verify.SegGraph} {base : Nat}
    {value : ssa.ValId} {definition use start tag : Std.U32} {pos : Std.I64}
    {row column useIndex : Std.Usize} {block useBlock : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {useBefore useAfter : List ssa.SsaBlock}
    (code : ReferenceFunctionCode program f base)
    (built : ssa.verify.build_segments f = ok graph)
    (edgesFit : graph.slist.val.length < 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atUseBlock : f.blocks.val = useBefore ++ useBlock :: useAfter)
    (useInside : useIndex.val ≤ useBlock.instrs.val.length)
    (atUse : referenceSegment f base (blockPc f base useBefore.length + useIndex.val) use)
    (every : ∀ path, BeamcProofs.Ssa.SegmentWalk graph use.val path → definition.val ∈ path)
    (ordered : definition = use → pos.val < (UScalar.hcast .I64 useIndex).val)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (atInstr : alloc.vec.Vec.index_usize block.instrs column = ok instruction)
    (atEntry : alloc.vec.Vec.index_usize graph.base row = ok start)
    (atTag : graph.seg_of row column = ok tag)
    (position : BeamcProofs.Ssa.DefinitionPosition instruction column start tag definition pos)
    (defines : value ∈ verifierDestinations instruction) :
    ∃ writer, ReferenceWriteSite f base value writer ∧
      (writer = base ∨ ¬PcPathAvoiding code.cfg writer (blockPc f base useBefore.length + useIndex.val)) := by
  obtain ⟨rowInside, atRow⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atBlock)
  have read : f.blocks.val[row.val]? = some block :=
    (List.getElem?_eq_getElem rowInside).trans (congrArg some atRow.symm)
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup read
  obtain ⟨columnInside, found⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atInstr)
  have readInstr : block.instrs.val[column.val]? = some instruction :=
    (List.getElem?_eq_getElem columnInside).trans (congrArg some found.symm)
  refine ⟨blockPc f base row.val + (column.val + 1), ⟨row.val, column.val + 1, block,
    verifierDestinations instruction, read, ?_, defines, rfl⟩, ?_⟩
  · simp [blockDefinitionSites, List.getElem?_map, readInstr]
  rw [← rowAt]
  obtain ⟨firstSegment, tagNum⟩ := verifier_instruction_segment built fits atBlock atInstr atEntry atTag
  have earlierBlocks : f.blocks.val.take row.val = before := by rw [layout, ← rowAt, List.take_left]
  rw [earlierBlocks] at firstSegment
  have number : definition.val = segmentCount before +
      sideExitCount (block.instrs.val.take column.val) + (edgeOf instruction).isSome.toNat := by
    rcases position with ⟨noExit, numbered, _⟩ | ⟨target, current, exits, numbered, next, _⟩
    · have none : edgeOf instruction = none :=
        Result.ok_injective ((instr_edge_eq instruction).symm.trans noExit)
      rw [reference_value_add numbered, firstSegment, tagNum, none]
      simp
    · have someExit : edgeOf instruction = some target :=
        Result.ok_injective ((instr_edge_eq instruction).symm.trans exits)
      rw [reference_value_add next, reference_value_add numbered, firstSegment, tagNum, someExit]
      simp
  have continuation : referenceSegment f base (blockPc f base before.length + (column.val + 1)) definition := by
    unfold referenceSegment
    rw [number]
    have labeled := reference_segment_at (base := base) layout (Nat.succ_le_of_lt columnInside)
    rw [reference_trim_next readInstr] at labeled
    simpa only [Nat.add_assoc] using labeled
  refine .inr fun bypass => ?_
  by_cases same : definition = use
  · have useAtDef : referenceSegment f base (blockPc f base useBefore.length + useIndex.val) definition :=
      same.symm ▸ atUse
    obtain ⟨samePrefix, sameBlock⟩ := reference_segment_same_block layout atUseBlock
      (Nat.succ_le_of_lt columnInside) useInside continuation useAtDef
    subst useBefore useBlock
    have strict : column.val < useIndex.val := by
      rcases position with ⟨_, _, equal⟩ | ⟨target, current, exits, _, _, _⟩
      · have beforeUse := ordered same
        rw [equal,
          reference_signed_index (reference_index_fits fits
            ((List.getElem?_eq_some_iff.mp read).2 ▸ List.getElem_mem rowInside) (Nat.le_of_lt columnInside)),
          reference_signed_index (reference_index_fits fits (by rw [layout]; simp) useInside)] at beforeUse
        omega
      · have edge : edgeOf instruction = some target :=
          Result.ok_injective ((instr_edge_eq instruction).symm.trans exits)
        rw [edge] at number
        have useLabel := reference_segment_at (base := base) layout useInside
        have sameLabel := Option.some.inj (useAtDef.symm.trans useLabel)
        simp only [Option.isSome_some, Bool.toNat_true] at number
        by_contra notBefore
        have counts := side_exits_take_mono block.instrs.val
          (show useIndex.val ≤ column.val from Nat.le_of_not_gt notBefore)
        omega
    exact reference_avoiding_earlier_index code layout (by omega) (by omega)
      useInside rfl bypass
  · rcases reference_avoiding_before_definition code layout columnInside continuation bypass
        with early | ⟨nonroot, skipped⟩
    · exact same (reference_segment_unique early.2 atUse)
    · exact reference_verifier_segment_required code built edgesFit atUse every nonroot skipped

/-- The accepted verifier proves an operand's actual reference write point
dominates the instruction that reads it. -/
theorem ReferenceFunctionCode.verified_operand_writer {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {value : ssa.ValId} {operands : alloc.vec.Vec ssa.ValId}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (row : Std.Usize) (rowInside : row.val < f.blocks.val.length)
    (column : Std.Usize) (columnInside : column.val < f.blocks.val[row.val].instrs.val.length)
    (reads : ssa.verify.instr_uses f.blocks.val[row.val].instrs.val[column.val]
      (alloc.vec.Vec.new ssa.ValId) = ok operands)
    (used : value ∈ operands.val) :
    ∃ writer, ReferenceWriteSite f base value writer ∧
      (writer = base ∨ ¬Relation.ReflTransGen (fun before next =>
        (∃ writes, code.cfg.edge before next writes) ∧ next ≠ writer)
        base (blockPc f base row.val + column.val)) := by
  obtain ⟨graph, _, built, checkedUses⟩ := BeamcProofs.Ssa.verify_code_def_before_use f accepted
  obtain ⟨start, segment, use, atStart, tagged, added, defBefore⟩ :=
    (checkedUses row rowInside).2 column columnInside value operands reads used
  let block := f.blocks.val[row.val]
  let instruction := block.instrs.val[column.val]
  have atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block := by
    simp [alloc.vec.Vec.index_usize, block, List.getElem?_eq_getElem rowInside]
  have atInstr : alloc.vec.Vec.index_usize block.instrs column = ok instruction := by
    obtain ⟨_, run, rfl⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
      (alloc.vec.Vec.index_usize_spec block.instrs column columnInside)
    exact run
  have blockAt : f.blocks.val[row.val]? = some block := List.getElem?_eq_getElem rowInside
  obtain ⟨useBefore, useAfter, useLayout, useRow⟩ := block_layout_for_lookup blockAt
  have atUse : referenceSegment f base (blockPc f base row.val + column.val) use :=
    reference_instruction_position built fits atBlock atInstr atStart tagged added
  obtain ⟨valueInside, posInside, origin, every, ordered⟩ := defBefore
  cases origin with
  | parameter defRow defBlock atDefBlock atDefSegment defined _ =>
    obtain ⟨parameter, inBlock, same⟩ := defined
    have member : value ∈ defBlock.params.val := UScalar.eq_of_val_eq same ▸ inBlock
    exact reference_parameter_write_dominates code built (edgesFit graph built) atUse every
      atDefBlock atDefSegment member
  | destination defRow defIndex defBlock defInstr defStart defTag destinations
        atDefBlock atDefInstr atDefStart atDefTag computed defined position =>
    obtain ⟨dst, inDestinations, same⟩ := defined
    have member : value ∈ verifierDestinations defInstr := by
      rw [verifierDestinations_eq computed, ← UScalar.eq_of_val_eq same]
      exact inDestinations
    rw [← useRow] at atUse ⊢
    exact reference_destination_write_dominates code built (edgesFit graph built) fits
      useLayout (Nat.le_of_lt columnInside) atUse every ordered atDefBlock atDefInstr atDefStart atDefTag position member

/-- The post-instruction PC denotes the successful definition of each source destination. -/
theorem ReferenceWriteSite.instruction {f : ssa.SsaFunction} {base row index : Nat}
    {block : ssa.SsaBlock} {source : ssa.SsaInstr} {value : ssa.ValId}
    (atBlock : f.blocks.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some source)
    (defined : value ∈ verifierDestinations source) :
    ReferenceWriteSite f base value (blockPc f base row + (index + 1)) := by
  refine ⟨row, index + 1, block, verifierDestinations source, atBlock, ?_, defined, rfl⟩
  simp [blockDefinitionSites, List.getElem?_map, atInstruction]

theorem ReferenceFunctionCode.instruction_predecessor {program : Program} {f : ssa.SsaFunction}
    {base row index pc : Nat} {block : ssa.SsaBlock} {writes : List Nat}
    (code : ReferenceFunctionCode program f base)
    (atBlock : f.blocks.val[row]? = some block) (valid : index < block.instrs.val.length)
    (inside : code.cfg.contains pc)
    (takes : code.cfg.edge pc (blockPc f base row + (index + 1)) writes) :
    pc = blockPc f base row + index := by
  obtain ⟨before, after, layout, atRow⟩ := block_layout_for_lookup atBlock
  have advances := code.into_block_linear layout (by omega) (Nat.succ_le_of_lt valid)
    (by rw [atRow]) inside takes
  omega

/-- Every visit to a successful continuation has an incoming transfer from
the exact instruction in that activation. -/
theorem ReferenceFunctionCode.incoming_for_instruction {program : Program} {f : ssa.SsaFunction}
    {base row index : Nat} {block : ssa.SsaBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (atBlock : f.blocks.val[row]? = some block)
    (valid : index < block.instrs.val.length)
    (located : state.frame.point.pc = blockPc f base row + (index + 1))
    (run : FunctionRun code.cfg runtime program process args callers state) :
    ∃ previous writes, FunctionRun code.cfg runtime program process args callers previous ∧
      previous.frame.point.pc = blockPc f base row + index ∧
      FunctionTransfer runtime program previous state writes ∧
      code.cfg.edge previous.frame.point.pc state.frame.point.pc writes := by
  obtain ⟨before, after, layout, atRow⟩ := block_layout_for_lookup atBlock
  rw [← atRow] at located ⊢
  exact reference_continuation_incoming code layout valid located run


private theorem reference_terminator_segment {f : ssa.SsaFunction} {graph : ssa.verify.SegGraph}
    {base : Nat} {row : Std.Usize} {block : ssa.SsaBlock} {label : Std.U32}
    (built : ssa.verify.build_segments f = ok graph)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block)
    (numbered : ssa.verify.term_node graph block row = ok label) :
    referenceSegment f base (blockPc f base row.val + block.instrs.val.length) label := by
  obtain ⟨inside, atRow⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans atBlock)
  have found : f.blocks.val[row.val]? = some block :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atRow.symm)
  obtain ⟨before, after, layout, rowAt⟩ := block_layout_for_lookup found
  have atPosition := reference_segment_at (base := base) layout (le_rfl : block.instrs.val.length ≤ _)
  rw [List.take_length] at atPosition
  have starts {start : Std.U32}
      (read : alloc.vec.Vec.index_usize graph.base row = ok start) :
      start.val = segmentCount before := by
    obtain ⟨startInside, atStart⟩ := vidx_ok _ _ _ ((alloc.vec.Vec.index_slice_index _ _).trans read)
    have known : (graph.base.val.map UScalar.val)[before.length]? = some start.val := by
      rw [rowAt, List.getElem?_map, List.getElem?_eq_getElem startInside, ← atStart]
      rfl
    exact Option.some.inj (known.symm.trans (verifier_block_segment built layout))
  unfold ssa.verify.term_node at numbered
  dsimp only at numbered
  split at numbered
  · rename_i empty
    have noInstructions : block.instrs.val = [] := by
      apply List.length_eq_zero_iff.mp
      exact congrArg UScalar.val empty
    have labelValue := starts ((alloc.vec.Vec.index_slice_index _ _).symm.trans numbered)
    unfold referenceSegment
    rw [← rowAt, labelValue]
    simpa [noInstructions, sideExitCount] using atPosition
  · simp only [bind_eq_ok] at numbered
    obtain ⟨last, previous, instruction, atLast, exit, foundExit, numbered⟩ := numbered
    have lastValue := UScalar.sub_equiv block.instrs.len (1#usize)
    rw [previous] at lastValue
    simp at lastValue
    have width : block.instrs.val.length = last.val + 1 := by simpa using lastValue.2.1
    obtain ⟨insideLast, selected⟩ := vidx_ok _ _ _ atLast
    have selectedAt : block.instrs.val[last.val]? = some instruction :=
      (List.getElem?_eq_getElem insideLast).trans (congrArg some selected.symm)
    have allInstructions := reference_trim_next selectedAt
    rw [← width, List.take_length] at allInstructions
    have edge : edgeOf instruction = exit :=
      Result.ok_injective ((instr_edge_eq _).symm.trans foundExit)
    have labels {start offset : Std.U32}
        (atStart : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) graph.base row = ok start)
        (tagged : graph.seg_of row last = ok offset) :
        start.val + offset.val + exit.isSome.toNat = label.val →
        referenceSegment f base (blockPc f base row.val + block.instrs.val.length) label := by
      intro valueAt
      obtain ⟨startValue, offsetValue⟩ := verifier_instruction_segment built fits atBlock
        ((alloc.vec.Vec.index_slice_index _ _).symm.trans atLast)
        ((alloc.vec.Vec.index_slice_index _ _).symm.trans atStart) tagged
      have earlier : f.blocks.val.take row.val = before := by rw [layout, ← rowAt, List.take_left]
      rw [earlier] at startValue
      rw [startValue, offsetValue, ← edge, Nat.add_assoc, ← allInstructions] at valueAt
      unfold referenceSegment
      rw [← rowAt, ← valueAt]
      exact atPosition
    cases exit with
    | none =>
      simp only [bind_eq_ok] at numbered
      obtain ⟨start, read, offset, tagged, summed⟩ := numbered
      exact labels read tagged (by rw [reference_value_add summed]; rfl)
    | some exit =>
      simp only [bind_eq_ok] at numbered
      obtain ⟨start, read, offset, tagged, current, summed, advanced⟩ := numbered
      exact labels read tagged (by rw [reference_value_add advanced, reference_value_add summed]; rfl)

/-- Accepted CoreSSA terminator operands also have a reference write point
that dominates their read, including the argument registers of each branch. -/
theorem ReferenceFunctionCode.verified_terminator_writer {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {value : ssa.ValId} {operands : alloc.vec.Vec ssa.ValId}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (row : Std.Usize) (rowInside : row.val < f.blocks.val.length)
    (reads : ssa.verify.term_uses f.blocks.val[row.val].term (alloc.vec.Vec.new ssa.ValId) = ok operands)
    (used : value ∈ operands.val) :
    ∃ writer, ReferenceWriteSite f base value writer ∧
      (writer = base ∨ ¬Relation.ReflTransGen (fun before next =>
        (∃ writes, code.cfg.edge before next writes) ∧ next ≠ writer)
        base (blockPc f base row.val + f.blocks.val[row.val].instrs.val.length)) := by
  obtain ⟨graph, _, built, checkedUses⟩ := BeamcProofs.Ssa.verify_code_def_before_use f accepted
  obtain ⟨node, labeled, defBefore⟩ := (checkedUses row rowInside).1 value operands reads used
  let block := f.blocks.val[row.val]
  have atBlock : alloc.vec.Vec.index_usize f.blocks row = ok block := by
    simp [alloc.vec.Vec.index_usize, block, List.getElem?_eq_getElem rowInside]
  have blockAt : f.blocks.val[row.val]? = some block := List.getElem?_eq_getElem rowInside
  obtain ⟨useBefore, useAfter, useLayout, useRow⟩ := block_layout_for_lookup blockAt
  have atUse := reference_terminator_segment (base := base) built fits atBlock labeled
  obtain ⟨_, _, origin, every, ordered⟩ := defBefore
  cases origin with
  | parameter defRow defBlock atDefBlock atDefSegment defined _ =>
    obtain ⟨parameter, inBlock, same⟩ := defined
    have member : value ∈ defBlock.params.val := UScalar.eq_of_val_eq same ▸ inBlock
    exact reference_parameter_write_dominates code built (edgesFit graph built) atUse every
      atDefBlock atDefSegment member
  | destination defRow defIndex defBlock defInstr defStart defTag destinations
        atDefBlock atDefInstr atDefStart atDefTag computed defined position =>
    obtain ⟨dst, inDestinations, same⟩ := defined
    have member : value ∈ verifierDestinations defInstr := by
      rw [verifierDestinations_eq computed, ← UScalar.eq_of_val_eq same]
      exact inDestinations
    change referenceSegment f base (blockPc f base row.val + block.instrs.val.length) node at atUse
    change ∃ writer, ReferenceWriteSite f base value writer ∧
      (writer = base ∨ ¬PcPathAvoiding code.cfg writer (blockPc f base row.val + block.instrs.val.length))
    rw [← useRow] at atUse ⊢
    exact reference_destination_write_dominates (useIndex := block.instrs.len)
      code built (edgesFit graph built) fits useLayout (le_refl _) atUse every ordered
      atDefBlock atDefInstr atDefStart atDefTag position member

end BeamcProofs.Opt.FullPassSound.Gvn
