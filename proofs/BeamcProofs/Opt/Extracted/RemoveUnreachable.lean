import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.LiftCfgSimulation
import BeamcProofs.Opt.Extracted.NativeTco
import BeamcProofs.Opt.FullPassSound.Gvn.BlockSuccessors

namespace BeamcProofs.Opt.Extracted.RemoveUnreachable

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (add1_ok bind_eq_ok termTargets)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev Ids := alloc.vec.Vec U32
private abbrev Graph := alloc.vec.Vec Ids

private theorem liveIndices_succ (live : opt.util.BitSet) (n : Nat) :
    liveIndices live (n + 1) =
      liveIndices live n ++ (if bmem live n then [n] else []) := by
  unfold liveIndices
  rw [List.range_succ, List.filter_append]
  cases seen : bmem live n <;> simp [seen]

/-- The map written by the production scan assigns every retained index
its position in the ordered list of live blocks. -/
theorem index_map {live : opt.util.BitSet} {n : Usize} {initial mapping : Ids} {count : U32}
    (initialized : initial.val.length = n.val)
    (run : opt.rewrite.remove_unreachable_loop0 live n initial 0#u32 0#usize = ok (mapping, count)) :
    mapping.val.length = n.val ∧ count.val = (liveIndices live n.val).length ∧
    ∀ (j i : Nat), (liveIndices live n.val)[j]? = some i →
      ∃ (dest : U32), mapping.val[i]? = some dest ∧ dest.val = j := by
  let indexed (map : Ids) (k : Nat) : Prop :=
    ∀ (j i : Nat), (liveIndices live k)[j]? = some i →
      ∃ (dest : U32), map.val[i]? = some dest ∧ dest.val = j
  let invariant (state : Ids × U32 × Usize) : Prop :=
    state.1.val.length = n.val ∧ state.2.2.val ≤ n.val ∧
    state.2.1.val = (liveIndices live state.2.2.val).length ∧
    indexed state.1 state.2.2.val
  unfold opt.rewrite.remove_unreachable_loop0 at run
  refine loop_partial _ invariant
    (fun (map, next) => map.val.length = n.val ∧ next.val = (liveIndices live n.val).length ∧
      indexed map n.val) ?_ _ ?_ _ run
  · rintro ⟨map, next, cursor⟩ inv
    obtain ⟨sized, bounded, countAt, indexedAt⟩ := inv
    change map.val.length = n.val at sized
    change cursor.val ≤ n.val at bounded
    change next.val = (liveIndices live cursor.val).length at countAt
    change indexed map cursor.val at indexedAt
    constructor
    · intro output stopped
      simp only [opt.rewrite.remove_unreachable_loop0.body, contains_eq, bind_ok] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i endOfInput
        cases Result.ok_injective stopped
        have complete : cursor.val = n.val := by
          change ¬cursor.val < n.val at endOfInput
          omega
        exact ⟨sized, complete ▸ countAt, complete ▸ indexedAt⟩
    · intro state advance
      simp only [opt.rewrite.remove_unreachable_loop0.body, contains_eq, bind_ok] at advance
      split at advance
      · rename_i remaining
        change cursor.val < n.val at remaining
        by_cases kept : bmem live cursor.val = true
        · simp only [kept, ↓reduceIte] at advance
          obtain ⟨⟨newMap, newCount⟩, edit, advance⟩ := (bind_eq_ok _ _ _).mp advance
          obtain ⟨⟨_, put⟩, mutable, edit⟩ := (bind_eq_ok _ _ _).mp edit
          obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ mutable
          obtain ⟨increment, sum, edit⟩ := (bind_eq_ok _ _ _).mp edit
          have updated : (map.set cursor next, increment) = (newMap, newCount) :=
            Result.ok_injective edit
          have updatedMap : map.set cursor next = newMap := congrArg Prod.fst updated
          have updatedCount : increment = newCount := congrArg Prod.snd updated
          subst newMap
          subst newCount
          obtain ⟨k, step, advance⟩ := (bind_eq_ok _ _ _).mp advance
          cases Result.ok_injective advance
          have following := add1_ok _ _ step
          have counted := UScalar.add_equiv next 1#u32
          rw [sum] at counted
          simp only [Result.match.ok] at counted
          have grew : increment.val = next.val + 1 := by simpa using counted.2.1
          change (map.set cursor next).val.length = n.val ∧ k.val ≤ n.val ∧
            increment.val = (liveIndices live k.val).length ∧ indexed (map.set cursor next) k.val
          simp only [following, liveIndices_succ, kept, ↓reduceIte]
          refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using sized,
            by omega, by simp only [grew, countAt, List.length_append, List.length_singleton], ?_⟩
          intro j i read
          simp only [liveIndices_succ, kept, ↓reduceIte] at read
          by_cases earlier : j < (liveIndices live cursor.val).length
          · rw [List.getElem?_append_left earlier] at read
            obtain ⟨dest, atDest, rank⟩ := indexedAt j i read
            have prior : i < cursor.val := List.mem_range.mp
              (List.mem_filter.mp (List.mem_of_getElem? read)).1
            exact ⟨dest, by rwa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)], rank⟩
          · have atEnd : j = (liveIndices live cursor.val).length := by
              have inside := (List.getElem?_eq_some_iff.mp read).1
              simp only [List.length_append, List.length_singleton] at inside
              omega
            rw [atEnd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at read
            have same : i = cursor.val := (Option.some.inj read).symm
            subst i
            exact ⟨next, by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside], countAt.trans atEnd.symm⟩
        · have omitted : bmem live cursor.val = false := Bool.eq_false_iff.mpr kept
          simp only [omitted, Bool.false_eq_true, ↓reduceIte, bind_ok] at advance
          obtain ⟨k, step, advance⟩ := (bind_eq_ok _ _ _).mp advance
          cases Result.ok_injective advance
          change map.val.length = n.val ∧ k.val ≤ n.val ∧
            next.val = (liveIndices live k.val).length ∧ indexed map k.val
          rw [add1_ok _ _ step]
          have same : liveIndices live (cursor.val + 1) = liveIndices live cursor.val := by
            simp [liveIndices_succ, omitted]
          refine ⟨sized, by omega, by rwa [same], ?_⟩
          intro j i read
          rw [same] at read
          exact indexedAt j i read
      · cases Result.ok_injective advance
  · exact ⟨initialized, by simp, by simp [liveIndices], by simp [indexed, liveIndices]⟩

/-- Both production passes use the same rewrite of terminator destinations,
including the switch rows and default arm. -/
theorem optimizer_remap_term (term : ssa.SsaTerm) (ids : Slice U32) :
    opt.ir.term_remap_blocks term ids = ssa.verify.remap_term term ids := by
  cases term <;> rfl

/-- The optimizer and verifier also implement the same side-exit
renumbering. In particular, no non-edge part of an instruction changes. -/
theorem optimizer_remap_instruction (instruction : ssa.SsaInstr) (ids : Slice U32) :
    opt.ir.instr_remap_blocks instruction ids = ssa.verify.set_instr_edge instruction ids := by
  cases instruction <;>
    simp only [opt.ir.instr_remap_blocks, opt.ir.instr_side_exit, ssa.verify.set_instr_edge,
      opt.ir.set_side_exit, lift, bind_ok]
  all_goals split <;> rfl

/-- All retained instruction sites use the optimizer's real edge map. -/
theorem remapped_instruction_rows {ids : Ids} {source target : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.rewrite.remove_unreachable_loop1_loop0 ids source 0#usize = ok target) :
    target.val.length = source.val.length ∧
    ∀ (i : Nat) instruction, source.val[i]? = some instruction →
      ∃ updated, target.val[i]? = some updated ∧
        opt.ir.instr_remap_blocks instruction ids.deref = ok updated := by
  have same : opt.rewrite.remove_unreachable_loop1_loop0 ids source 0#usize =
      ssa.verify.compact_and_mark_loops_core_loop1_loop0 ids source 0#usize := by
    unfold opt.rewrite.remove_unreachable_loop1_loop0 ssa.verify.compact_and_mark_loops_core_loop1_loop0
    congr 1
    funext state
    rcases state with ⟨instructions, i⟩
    simp only [opt.rewrite.remove_unreachable_loop1_loop0.body,
      ssa.verify.compact_and_mark_loops_core_loop1_loop0.body, optimizer_remap_instruction]
  rw [same] at run
  obtain ⟨width, rows⟩ := LiftEdges.remap_instruction_runs run
  exact ⟨width, fun i instr atRow =>
    let ⟨updated, placed, step⟩ := rows i instr atRow
    ⟨updated, placed, by rwa [optimizer_remap_instruction]⟩⟩

/-- The exact retained rows of a successful production deletion. Mapping
entries are indexed by the old numeric block ids. -/
structure Layout (source target : ssa.SsaFunction) where
  graph : Graph
  live : opt.util.BitSet
  ids : Ids
  graphRun : opt.cfg.all_succs source = ok graph
  reach : ∀ i, bmem live i = true ↔ Reaches graph i
  shape : target = { source with blocks := target.blocks }
  rows : List.Forall₂ (CompactedBlock source.blocks ids)
    (liveIndices live source.blocks.val.length) target.blocks.val
  indexed : ∀ (j i : Nat), (liveIndices live source.blocks.val.length)[j]? = some i →
    ∃ (dest : U32), ids.val[i]? = some dest ∧ dest.val = j

/-- Either the production fast path is an identity or the exact traversal,
map scan, and rewrite describe the output. -/
theorem production_layout {source target : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable source = ok target) :
    target = source ∨ Nonempty (Layout source target) := by
  rcases remove_unreachable_indexed_output run with same |
    ⟨live, initial, ids, _, traversal, initialized, numbered, shape, retained⟩
  · exact .inl same
  · obtain ⟨graph, graphRun, reach⟩ := reachable_set_correct traversal
    have resize := alloc.vec.Vec.resize_spec core.clone.CloneU32
      (alloc.vec.Vec.new U32) source.blocks.len 0#u32 rfl
    rw [initialized] at resize
    have initialSize : initial.val.length = source.blocks.len.val := by
      have contents := (WP.spec_ok initial).mp resize
      rw [contents]
      simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
    have indices := (index_map initialSize numbered).2.2
    exact .inr ⟨⟨graph, live, ids, graphRun, reach, shape, retained, indices⟩⟩

/-- The destination in the actual mapping is a real dense row of the
output, with the original parameters and all remaps witnessed by Rust. -/
theorem Layout.retained {source target : ssa.SsaFunction} (layout : Layout source target)
    {i : Nat} {original : ssa.SsaBlock} (read : source.blocks.val[i]? = some original)
    (reachable : Reaches layout.graph i) :
    ∃ (dest : U32) (output : ssa.SsaBlock),
      (liveIndices layout.live source.blocks.val.length)[dest.val]? = some i ∧
      layout.ids.val[i]? = some dest ∧ target.blocks.val[dest.val]? = some output ∧
      output.id = dest ∧ output.params = original.params ∧
      opt.rewrite.remove_unreachable_loop1_loop0 layout.ids original.instrs 0#usize = ok output.instrs ∧
      ssa.verify.remap_term original.term layout.ids.deref = ok output.term := by
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have live : i ∈ liveIndices layout.live source.blocks.val.length := by
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bound, (layout.reach i).mpr reachable⟩
  obtain ⟨j, inList, selected⟩ := List.getElem_of_mem live
  have atRow : (liveIndices layout.live source.blocks.val.length)[j]? = some i := by
    rw [List.getElem?_eq_getElem inList, selected]
  have inOut : j < target.blocks.val.length := layout.rows.length_eq ▸ inList
  obtain ⟨dest, mapped, rank⟩ := layout.indexed j i atRow
  let output := target.blocks.val[j]
  have related : CompactedBlock source.blocks layout.ids i output := by
    simpa only [List.get_eq_getElem, selected, output] using layout.rows.get inList inOut
  obtain ⟨old, originalAt, idAt, params, body, term⟩ := related
  have same : old = original := Option.some.inj (originalAt.symm.trans read)
  subst old
  refine ⟨dest, output, by rwa [rank], mapped, ?_,
    Option.some.inj (idAt.symm.trans mapped), params, body, ?_⟩
  · rw [rank, List.getElem?_eq_getElem inOut]
  · rwa [← optimizer_remap_term]

/-- The entry of a nonempty source is retained at dense index zero. -/
theorem Layout.entry {source target : ssa.SsaFunction} (layout : Layout source target)
    {original : ssa.SsaBlock} (read : source.blocks.val[0]? = some original) :
    ∃ output, target.blocks.val[0]? = some output ∧ output.id = 0#u32 ∧
      output.params = original.params := by
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have graphLength := (FullPassSound.Gvn.production_block_successors layout.graphRun).1
  have atEntry : Reaches layout.graph 0 := .entry (by omega)
  obtain ⟨dest, output, _, mapped, placed, id, params, _, _⟩ := layout.retained read atEntry
  have atZero : (liveIndices layout.live source.blocks.val.length)[0]? = some 0 := by
    cases lengthEq : source.blocks.val.length with
    | zero => omega
    | succ n =>
      have rangeZero : List.range (n + 1) = 0 :: List.range' 1 n := by
        rw [List.range_eq_range']
        rfl
      simp [liveIndices, rangeZero, (layout.reach 0).mpr atEntry]
  obtain ⟨zeroId, zeroAt, zeroVal⟩ := layout.indexed 0 0 atZero
  have same : dest = zeroId := Option.some.inj (mapped.symm.trans zeroAt)
  have rank : dest.val = 0 := by rwa [same]
  refine ⟨output, by simpa only [rank] using placed, ?_, params⟩
  exact id.trans (UScalar.eq_of_val_eq (by simpa using rank))

/-- Every dense output row has a reachable source block at that position
in the retained-index list. -/
theorem Layout.origin {source target : ssa.SsaFunction} (layout : Layout source target)
    {j : Nat} {output : ssa.SsaBlock} (placed : target.blocks.val[j]? = some output) :
    ∃ i original, source.blocks.val[i]? = some original ∧ Reaches layout.graph i ∧
      output.id.val = j ∧ output.params = original.params := by
  have inTarget := (List.getElem?_eq_some_iff.mp placed).1
  have inList : j < (liveIndices layout.live source.blocks.val.length).length :=
    layout.rows.length_eq.symm ▸ inTarget
  let i := (liveIndices layout.live source.blocks.val.length)[j]
  have atIndex : (liveIndices layout.live source.blocks.val.length)[j]? = some i :=
    List.getElem?_eq_getElem inList
  have related : CompactedBlock source.blocks layout.ids i output := by
    simpa only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp placed).2, i]
      using layout.rows.get inList inTarget
  obtain ⟨original, sourceAt, atId, params, _, _⟩ := related
  have member := List.mem_filter.mp (List.mem_of_getElem? atIndex)
  obtain ⟨id, mapped, rank⟩ := layout.indexed j i atIndex
  have same : output.id = id := Option.some.inj (atId.symm.trans mapped)
  exact ⟨i, original, sourceAt, (layout.reach i).mp member.2,
    (congrArg UScalar.val same).trans rank, params⟩

theorem retained_order (live : opt.util.BitSet) (n : Nat)
    {old other i j : Nat}
    (atOld : (liveIndices live n)[i]? = some old)
    (atOther : (liveIndices live n)[j]? = some other) : j ≤ i ↔ other ≤ old := by
  have ordered : List.Pairwise (· < ·) (liveIndices live n) :=
    List.pairwise_lt_range.filter _
  obtain ⟨inOld, oldValue⟩ := List.getElem?_eq_some_iff.mp atOld
  obtain ⟨inOther, otherValue⟩ := List.getElem?_eq_some_iff.mp atOther
  constructor
  · intro before
    rcases Nat.lt_or_eq_of_le before with earlier | eq
    · have values := ordered.rel_getElem_of_lt inOther inOld earlier
      rw [oldValue, otherValue] at values
      omega
    · subst j
      have eq := Option.some.inj (atOld.symm.trans atOther)
      omega
  · intro order
    by_contra! reversed
    have values := ordered.rel_getElem_of_lt inOld inOther reversed
    rw [oldValue, otherValue] at values
    omega

open Spec FullMachine FullSsa

/-- The retained control site and every reachable destination use the same
production ids. The projected FullSsa edges preserve their parameter writes
and the backward-edge test at the two terminator PCs. -/
theorem Layout.control_site {source target : ssa.SsaFunction} (layout : Layout source target)
    (base : Nat) (entry : List ssa.ValId) {index : Nat} {original : ssa.SsaBlock}
    (sourceAt : source.blocks.val[index]? = some original) (reachable : Reaches layout.graph index) :
    ∃ (dense : U32) (output : ssa.SsaBlock), layout.ids.val[index]? = some dense ∧
      target.blocks.val[dense.val]? = some output ∧
      ssa.verify.remap_term original.term layout.ids.deref = ok output.term ∧
      ∀ (dest : U32) (block : ssa.SsaBlock) (args : List ssa.ValId),
        source.blocks.val[dest.val]? = some block → Reaches layout.graph dest.val →
        block.params.val.length = args.length →
        ∃ (newDest : U32) (left right : Edge), layout.ids.val[dest.val]? = some newDest ∧
          CoreToFullSsa.edge source base entry dest args = some left ∧
          CoreToFullSsa.edge target base entry newDest args = some right ∧
          right.arguments = left.arguments ∧
          right.target = CoreToFullSsa.blockPc target base newDest.val ∧
          (right.target ≤ CoreToFullSsa.blockPc target base dense.val + output.instrs.val.length ↔
            left.target ≤ CoreToFullSsa.blockPc source base index + original.instrs.val.length) := by
  obtain ⟨dense, output, selected, mapped, placed, _, _, _, term⟩ := layout.retained sourceAt reachable
  refine ⟨dense, output, mapped, placed, term, ?_⟩
  intro dest block args atDest reaches arity
  obtain ⟨newDest, newBlock, selectedDest, mappedDest, newAt, _, params, _, _⟩ :=
    layout.retained atDest reaches
  obtain ⟨left, right, oldEdge, newEdge, sameArgs, leftPc, rightPc⟩ :=
    LiftEdges.remapped_edge_projection source target base entry args atDest newAt params arity
  refine ⟨newDest, left, right, mappedDest, oldEdge, newEdge, sameArgs, rightPc, ?_⟩
  rw [leftPc, rightPc, LiftLayout.edge_before_terminator_iff _ _ sourceAt
    (List.getElem?_eq_some_iff.mp atDest).1, LiftLayout.edge_before_terminator_iff _ _ placed
    (List.getElem?_eq_some_iff.mp newAt).1]
  exact retained_order _ _ selected selectedDest

/-- Every in-range terminator destination and instruction side exit of a
reachable production block remains reachable in the graph used by deletion. -/
theorem Layout.edge_reachable {source target : ssa.SsaFunction} (layout : Layout source target)
    {i : Nat} {block : ssa.SsaBlock} {dest : U32}
    (blockAt : source.blocks.val[i]? = some block) (reachable : Reaches layout.graph i)
    (inRange : dest < UScalar.cast .U32 source.blocks.len)
    (edge : FullPassSound.Gvn.blockSideExit block dest ∨ dest ∈ termTargets block.term) :
    Reaches layout.graph dest.val := by
  obtain ⟨length, records⟩ := FullPassSound.Gvn.production_block_successors layout.graphRun
  have bound : i < layout.graph.val.length := length.symm ▸ (List.getElem?_eq_some_iff.mp blockAt).1
  let row := layout.graph.val[i]
  have rowAt : layout.graph.val[i]? = some row := List.getElem?_eq_getElem bound
  obtain ⟨original, originalAt, members⟩ := records i row rowAt
  cases Option.some.inj (originalAt.symm.trans blockAt)
  exact .next rowAt ((members dest).mpr ⟨inRange, edge⟩) reachable

/-- A projected jump at a reachable terminator of the deleted function and
its production-renumbered counterpart take the same FullSsa step at their
actual addresses, including the reduction charge and parameter writes. -/
theorem Layout.jump_steps {source target : ssa.SsaFunction} (layout : Layout source target)
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {i : Nat} {old : ssa.SsaBlock} {dest : U32} {args : alloc.vec.Vec ssa.ValId}
    {oldTarget : ssa.SsaBlock}
    (row : source.blocks.val[i]? = some old) (reachable : Reaches layout.graph i)
    (terminator : old.term = .Jump dest args)
    (destination : source.blocks.val[dest.val]? = some oldTarget)
    (destInRange : dest < UScalar.cast .U32 source.blocks.len)
    (arity : oldTarget.params.val.length = args.val.length) :
    ∃ (site newDest : U32) (output : ssa.SsaBlock),
      target.blocks.val[site.val]? = some output ∧ output.term = .Jump newDest args ∧
      ∀ (runtime : Runtime World) (before after : Program) (s : State World),
        let pc := CoreToFullSsa.blockPc target base site.val + output.instrs.val.length
        s.frame.point.pc = CoreToFullSsa.blockPc source base i + old.instrs.val.length →
        (before.blocks s.currentModule)[s.frame.point.pc]? =
          (CoreToFullSsa.term source base entry localEntry old.term).map Block.control →
        (after.blocks s.currentModule)[pc]? =
          (CoreToFullSsa.term target base entry localEntry output.term).map Block.control →
        step runtime after (s.atPc pc) =
          match step runtime before s with
          | .next trace next => .next trace (next.atPc (CoreToFullSsa.blockPc target base newDest.val))
          | other => other := by
  have destReachable := layout.edge_reachable row reachable destInRange
    (.inr (by simp [terminator, termTargets]))
  obtain ⟨site, output, _, placed, rename, edges⟩ := layout.control_site base entry row reachable
  obtain ⟨newDest, left, right, mapped, leftAt, rightAt, sameArgs, targetPc, direction⟩ :=
    edges dest oldTarget args.val destination destReachable arity
  rw [terminator] at rename
  obtain ⟨found, lookup, targetTerm⟩ := LiftEdges.remap_jump rename
  have id : found = newDest := Option.some.inj
    ((show layout.ids.val[dest.val]? = some found by simpa using lookup).symm.trans mapped)
  subst found
  refine ⟨site, newDest, output, placed, targetTerm, ?_⟩
  dsimp only
  intro runtime before after s oldPc oldCode newCode
  rw [terminator] at oldCode
  rw [targetTerm] at newCode
  have sourceJump : step runtime before s = execEdge runtime s left := by
    simp [step, oldCode, CoreToFullSsa.term, leftAt, exec, execTerm, Operand.read]
  let newPc := CoreToFullSsa.blockPc target base site.val + output.instrs.val.length
  have codeAtPc : (after.blocks (s.atPc newPc).currentModule)[(s.atPc newPc).frame.point.pc]? =
      (CoreToFullSsa.term target base entry localEntry (.Jump newDest args)).map Block.control :=
    newCode
  have targetJump : step runtime after (s.atPc newPc) = execEdge runtime (s.atPc newPc) right := by
    simp [step, codeAtPc, CoreToFullSsa.term, rightAt, exec, execTerm, Operand.read]
  rw [sourceJump, targetJump, ← targetPc]
  exact LiftEdges.exec_remapped_edge runtime s newPc left right sameArgs
    (by simpa only [oldPc, newPc] using direction)

/-- The two branch arms in a retained block have the same condition and
parallel arguments after deletion. The chosen FullSsa transfer has the
same effect, with its destination PC relocated. -/
theorem Layout.branch_steps {source target : ssa.SsaFunction} (layout : Layout source target)
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {i : Nat} {old yesBlock noBlock : ssa.SsaBlock} {cond : ssa.ValId} {yes no : U32}
    {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (row : source.blocks.val[i]? = some old) (reachable : Reaches layout.graph i)
    (term : old.term = .Branch cond yes yesArgs no noArgs)
    (yesAt : source.blocks.val[yes.val]? = some yesBlock)
    (yesInRange : yes < UScalar.cast .U32 source.blocks.len)
    (yesArity : yesBlock.params.val.length = yesArgs.val.length)
    (noAt : source.blocks.val[no.val]? = some noBlock)
    (noInRange : no < UScalar.cast .U32 source.blocks.len)
    (noArity : noBlock.params.val.length = noArgs.val.length) :
    ∃ (site yesId noId : U32) (output : ssa.SsaBlock),
      target.blocks.val[site.val]? = some output ∧
      output.term = .Branch cond yesId yesArgs noId noArgs ∧
      ∀ (runtime : Runtime World) (before after : Program) (s : State World) (choose : Bool),
        let pc := CoreToFullSsa.blockPc target base site.val + output.instrs.val.length
        s.frame.point.pc = CoreToFullSsa.blockPc source base i + old.instrs.val.length →
        (CoreToFullSsa.operand entry cond).read s.frame.regs = some (.bool choose) →
        (before.blocks s.currentModule)[s.frame.point.pc]? =
          (CoreToFullSsa.term source base entry localEntry old.term).map Block.control →
        (after.blocks s.currentModule)[pc]? =
          (CoreToFullSsa.term target base entry localEntry output.term).map Block.control →
        step runtime after (s.atPc pc) =
          match step runtime before s with
          | .next trace next => .next trace
            (next.atPc (if choose then CoreToFullSsa.blockPc target base yesId.val
              else CoreToFullSsa.blockPc target base noId.val))
          | other => other := by
  obtain ⟨site, output, _, placed, rename, edges⟩ := layout.control_site base entry row reachable
  have yesReach := layout.edge_reachable row reachable yesInRange (.inr (by simp [term, termTargets]))
  have noReach := layout.edge_reachable row reachable noInRange (.inr (by simp [term, termTargets]))
  obtain ⟨yesId, yesBefore, yesAfter, yesMap, yesOld, yesNew, yesArgsEq, yesPc, yesDir⟩ :=
    edges yes yesBlock yesArgs.val yesAt yesReach yesArity
  obtain ⟨noId, noBefore, noAfter, noMap, noOld, noNew, noArgsEq, noPc, noDir⟩ :=
    edges no noBlock noArgs.val noAt noReach noArity
  rw [term] at rename
  obtain ⟨newYes, newNo, yesLookup, noLookup, branch⟩ := LiftEdges.remap_branch rename
  have eqYes : newYes = yesId := Option.some.inj
    ((show layout.ids.val[yes.val]? = some newYes by simpa using yesLookup).symm.trans yesMap)
  have eqNo : newNo = noId := Option.some.inj
    ((show layout.ids.val[no.val]? = some newNo by simpa using noLookup).symm.trans noMap)
  subst newYes
  subst newNo
  refine ⟨site, yesId, noId, output, placed, branch, ?_⟩
  dsimp only
  intro runtime before after s choose oldPc read oldCode newCode
  rw [term] at oldCode
  rw [branch] at newCode rename
  have exactStep := (LiftEdges.remapped_branch_steps runtime source target before after s _ base entry
    localEntry rename yesOld noOld yesNew noNew yesArgsEq noArgsEq
    (by simpa only [oldPc] using yesDir) (by simpa only [oldPc] using noDir)
    read oldCode newCode).2.2
  cases outcome : step runtime before s <;>
    simp only [outcome, yesPc, noPc] at exactStep ⊢ <;> exact exactStep

/-- Deletion preserves the selected switch arm, including the default.
When the selected sites are projected into FullSsa, that arm has the
same binding and reduction behavior at its relocated destination. -/
theorem Layout.switch_steps {source target : ssa.SsaFunction} (layout : Layout source target)
    (base : Nat) (entry : List ssa.ValId)
    {i : Nat} {old destination : ssa.SsaBlock} {scrutinee : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback dest : U32}
    {args : alloc.vec.Vec ssa.ValId} {values : List ssa.ValId} (value : FullVal)
    (row : source.blocks.val[i]? = some old) (reachable : Reaches layout.graph i)
    (term : old.term = .Switch scrutinee kind cases fallback args)
    (selected : LiftCfgSimulation.switchChoice kind value cases fallback args = some (dest, values))
    (destAt : source.blocks.val[dest.val]? = some destination)
    (destInRange : dest < UScalar.cast .U32 source.blocks.len)
    (arity : destination.params.val.length = values.length) :
    ∃ (site newDest newFallback : U32) (output : ssa.SsaBlock)
      (newCases : alloc.vec.Vec ssa.SwitchCase) (left right : Edge),
      target.blocks.val[site.val]? = some output ∧
      output.term = .Switch scrutinee kind newCases newFallback args ∧
      LiftCfgSimulation.switchChoice kind value newCases newFallback args = some (newDest, values) ∧
      CoreToFullSsa.edge source base entry dest values = some left ∧
      CoreToFullSsa.edge target base entry newDest values = some right ∧
      ∀ (runtime : Runtime World) (before after : Program) (s : State World),
        let pc := CoreToFullSsa.blockPc target base site.val + output.instrs.val.length
        s.frame.point.pc = CoreToFullSsa.blockPc source base i + old.instrs.val.length →
        (before.blocks s.currentModule)[s.frame.point.pc]? = some (LiftCfgSimulation.selectedEdge left) →
        (after.blocks s.currentModule)[pc]? = some (LiftCfgSimulation.selectedEdge right) →
        step runtime after (s.atPc pc) =
          match step runtime before s with
          | .next trace next => .next trace (next.atPc right.target)
          | other => other := by
  obtain ⟨site, output, _, placed, rename, edges⟩ := layout.control_site base entry row reachable
  have member : dest ∈ termTargets old.term := by
    rw [term]
    simp only [termTargets, List.mem_append, List.mem_map, List.mem_singleton]
    unfold LiftCfgSimulation.switchChoice at selected
    split at selected
    · rename_i index _
      cases lookup : cases.val[index]? with
      | none => simp [lookup] at selected
      | some arm =>
        rw [lookup, Option.map_some] at selected
        have targetEq := congrArg Prod.fst (Option.some.inj selected)
        exact .inl ⟨arm, List.mem_of_getElem? lookup, targetEq⟩
    · exact .inr (congrArg Prod.fst (Option.some.inj selected)).symm
  have destReach := layout.edge_reachable row reachable destInRange (.inr member)
  obtain ⟨newDest, left, right, mapped, leftAt, rightAt, argsEq, _, direction⟩ :=
    edges dest destination values destAt destReach arity
  rw [term] at rename
  obtain ⟨cases', fallback', found, switch, choice, lookup⟩ :=
    LiftCfgSimulation.remapped_switch_choice rename value selected
  have id : found = newDest := Option.some.inj
    ((show layout.ids.val[dest.val]? = some found by simpa using lookup).symm.trans mapped)
  subst found
  refine ⟨site, newDest, fallback', output, cases', left, right, placed, switch, choice, leftAt, rightAt, ?_⟩
  dsimp only
  intro runtime before after s oldPc beforeCode afterCode
  let pc := CoreToFullSsa.blockPc target base site.val + output.instrs.val.length
  have placedAfter :
      (after.blocks (s.atPc pc).currentModule)[(s.atPc pc).frame.point.pc]? =
        some (LiftCfgSimulation.selectedEdge right) := afterCode
  have first : step runtime before s = execEdge runtime s left := by
    simp only [step, beforeCode, LiftCfgSimulation.selectedEdge, exec, execTerm, Operand.read,
      ↓reduceIte]
  have second : step runtime after (s.atPc pc) = execEdge runtime (s.atPc pc) right := by
    simp only [step, placedAfter, LiftCfgSimulation.selectedEdge, exec, execTerm, Operand.read,
      ↓reduceIte]
  change step runtime after (s.atPc pc) = _
  rw [first, second]
  exact LiftEdges.exec_remapped_edge runtime s pc left right argsEq
    (by simpa only [oldPc, pc] using direction)

open ProgramSimulation FullPassSound

/-- The production pass preserves finite observable traces and terminal
results for linked executions with a verified correspondence at their
reachable sites. Coverage is stated using the actual retained layout. -/
theorem semantic_refinement (runtime : Runtime World)
    {source target : ssa.SsaFunction} (run : opt.rewrite.remove_unreachable source = ok target)
    {before after : Program} (relocation : Relocation) (s₀ t₀ : State World)
    (start : StateAgreement relocation s₀ t₀)
    (identity : target = source → before = after ∧ s₀ = t₀)
    (covered : ∀ (_layout : Layout source target) s t,
      PairedReachable (step runtime before) (step runtime after) s₀ t₀ s t →
      StateAgreement relocation s t → Site runtime before after relocation s t) :
    ObservableTraceRefines (executionTraces runtime after t₀) (executionTraces runtime before s₀) ∧
    ∀ (fuel : Nat) (trace : Trace) (final : Final),
      TracedStep.run (step runtime after) fuel t₀ = (trace, some (.inl final)) →
      ∃ sourceFuel events, TracedStep.run (step runtime before) sourceFuel s₀ =
        (events, some (.inl final)) ∧ eraseInternalEvents events = eraseInternalEvents trace := by
  rcases production_layout run with same | changed
  · obtain ⟨programEq, stateEq⟩ := identity same
    rw [programEq, stateEq]
    exact ⟨fun _ trace => trace, fun fuel trace _ finished => ⟨fuel, trace, finished, rfl⟩⟩
  · obtain ⟨layout⟩ := changed
    have transfer (s t : State World)
        (reached : PairedReachable (step runtime before) (step runtime after) s₀ t₀ s t)
        (related : StateAgreement relocation s t) :
        MatchStep (step runtime before) (StateAgreement relocation) s (step runtime after t) :=
      (covered layout s t reached related).match_step related
    exact ⟨observable_trace_refines_paired runtime before after (StateAgreement relocation) s₀ t₀
      start transfer, fun _ _ _ terminated => NativeTco.matched_final_run transfer
        ⟨[], [], .refl _, .refl _, rfl⟩ start terminated⟩

end BeamcProofs.Opt.Extracted.RemoveUnreachable
