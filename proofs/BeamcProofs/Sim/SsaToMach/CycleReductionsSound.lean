import BeamcProofs.Sim.SsaToMach.CycleReductionsEdges

namespace BeamcProofs.Sim.SsaToMach.CycleReductions

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok edgeOf termTargets add1_ok cast_usize)

private abbrev Counts := alloc.vec.Vec U32

/-- CFG edges carry an exit position. For a terminator it is the length of
the instruction row. For an instruction it is the position of its side exit. -/
def SourceExit (block : ssa.SsaBlock) (exit target : Nat) : Prop :=
  (∃ row, block.instrs.val[exit]? = some row ∧ ∃ id, edgeOf row = some id ∧ id.val = target) ∨
  (exit = block.instrs.val.length ∧ ∃ id ∈ termTargets block.term, id.val = target)

/-- This contract is the production edge-collector boundary. In particular,
it requires that every real exit be represented in the extracted verifier input. -/
structure Collects (f : ssa.SsaFunction) (edges : lower_rt.EdgeList) (rows : List EdgeRow) : Prop where
  columns : EdgeRows edges rows
  endpoints : ∀ row ∈ rows, row.source.val < f.blocks.val.length
  contains : ∀ {src exit target block}, f.blocks.val[src]? = some block → SourceExit block exit target →
    ∃ row ∈ rows, row.source.val = src ∧ row.exit.val = exit ∧ row.target.val = target

def UnchargedExit (f : ssa.SsaFunction) (src target : Nat) : Prop :=
  ∃ block exit, f.blocks.val[src]? = some block ∧ SourceExit block exit target ∧
    ¬ ChargedBefore block.instrs.val exit

private theorem exit_bound {block : ssa.SsaBlock} {exit target}
    (h : SourceExit block exit target) : exit ≤ block.instrs.val.length := by
  rcases h with ⟨row, atRow, _⟩ | ⟨same, _⟩
  · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).1
  · omega

private theorem initial_zeros {n : Usize} {table : Counts}
    (run : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n 0#u32 = ok table) :
    table.val.length = n.val ∧ ∀ v, degree table v = 0 := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) n 0#u32 rfl
  rw [run] at spec
  have contents := (WP.spec_ok table).mp spec
  refine ⟨by rw [contents, List.resize_length], ?_⟩
  intro v
  rw [degree, contents]
  simp [alloc.vec.Vec.new, List.resize, List.getElem?_replicate]
  split <;> rfl

private theorem counts_cons (row : EdgeRow) (edges : List EdgeRow) (nodes : List Nat) (target : Nat)
    (distinct : nodes.Nodup) :
    rowDegree (outgoing (row :: edges)) nodes target = rowDegree (outgoing edges) nodes target +
      (if row.source.val ∈ nodes ∧ row.target.val = target then 1 else 0) := by
  induction nodes with
  | nil => simp [rowDegree]
  | cons n rest ih =>
    obtain ⟨fresh, remaining⟩ := List.nodup_cons.mp distinct
    have previous := ih remaining
    by_cases same : row.source.val = n
    · subst n
      simp only [List.mem_cons, true_or, true_and, rowDegree, List.map_cons, List.sum_cons]
      have tail : rowDegree (outgoing (row :: edges)) rest target =
          rowDegree (outgoing edges) rest target := by simpa [fresh] using previous
      simp only [rowDegree] at tail
      rw [tail]
      by_cases dst : row.target.val = target
      · simp [outgoing, dst]
        omega
      · simp [outgoing, dst]
    · have first : outgoing (row :: edges) n = outgoing edges n := by
        simp [outgoing, same]
      simp only [List.mem_cons, same, false_or, rowDegree, List.map_cons, List.sum_cons, first]
      simp only [rowDegree] at previous
      rw [previous, Nat.add_assoc]

private theorem outgoing_counts (rows : List EdgeRow) (size : Nat)
    (sources : ∀ r ∈ rows, r.source.val < size) (target : Nat) :
    rowDegree (outgoing rows) (List.range size) target = incoming rows target := by
  induction rows with
  | nil =>
    simp [rowDegree, outgoing, incoming]
  | cons row rest ih =>
    rw [counts_cons row rest _ _ List.nodup_range, ih (fun r mem => sources r (List.mem_cons_of_mem _ mem))]
    have present := List.mem_range.mpr (sources _ (List.mem_cons_self ..))
    by_cases same : row.target.val = target
    · simp [incoming, present, same]
    · simp [incoming, present, same]

private theorem graph_of_adjacency {size : Nat} {starts adj : Counts} {kept : List EdgeRow}
    (startSize : starts.val.length = size + 1)
    (offsets : ∀ n ≤ size, degree starts n = rowStart kept n)
    (stored : ∀ n j x, n < size → (outgoing kept n)[j]? = some x →
      adj.val[rowStart kept n + j]? = some x) :
    ∃ graph : Adjacency size starts adj, graph.targets = outgoing kept := by
  refine ⟨⟨outgoing kept, ?_⟩, rfl⟩
  intro n inside
  have loWithin : n < starts.val.length := by omega
  have hiWithin : n + 1 < starts.val.length := by omega
  let lo := starts.val[n]
  let hi := starts.val[n + 1]
  have atLo : starts.val[n]? = some lo := List.getElem?_eq_getElem loWithin
  have atHi : starts.val[n + 1]? = some hi := List.getElem?_eq_getElem hiWithin
  have loValue : lo.val = rowStart kept n := by simpa [degree, atLo] using offsets n (by omega)
  have hiValue : hi.val = rowStart kept n + (outgoing kept n).length := by
    simpa [degree, atHi, rowStart_next] using offsets (n + 1) (by omega)
  have width : hi.val - lo.val = (outgoing kept n).length := by omega
  refine ⟨lo, hi, atLo, atHi, by omega, ?_⟩
  apply List.ext_getElem?
  intro j
  rw [width, loValue, List.getElem?_take]
  by_cases inRow : j < (outgoing kept n).length
  · rw [ite_eq_left inRow, List.getElem?_drop]
    obtain ⟨x, found⟩ : ∃ x, (outgoing kept n)[j]? = some x := ⟨_, List.getElem?_eq_getElem inRow⟩
    rw [found, stored _ _ _ inside found]
  · rw [ite_eq_right inRow, List.getElem?_eq_none (by omega)]

/-- Every successful run of the generated cycle verifier yields a strict
rank on the uncharged CoreSSA graph. The edge collector is supplied through
its coverage contract, and indices must fit the production u32 representation. -/
theorem verify_cycle_reductions_bounded_rank {f : ssa.SsaFunction}
    {collectEdges : ssa.SsaFunction → Result lower_rt.EdgeList}
    (collects : ∀ edges, collectEdges f = ok edges → ∃ rows, Collects f edges rows)
    (vertices : f.blocks.val.length ≤ UScalar.max .U32 + 1)
    (instrs : ∀ block ∈ f.blocks.val, block.instrs.val.length ≤ U32.max)
    (accepted : lower_rt.verify_cycle_reductions collectEdges f = ok (.Ok ())) :
    ∃ rank : Nat → Nat, (∀ b, rank b ≤ f.blocks.val.length) ∧
      (∀ {src target}, UnchargedExit f src target → rank src < rank target) := by
  unfold lower_rt.verify_cycle_reductions at accepted
  obtain ⟨edges, collected, rest⟩ := (bind_eq_ok _ _ _).mp accepted
  obtain ⟨rows, realEdges⟩ := collects edges collected
  obtain ⟨first, firstRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨initialIn, zeroIn, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨widthSize, widthSizeRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨initialOut, zeroOut, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨⟨srcs, dsts, indeg, widths, keep⟩, countsRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨starts, startsRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨fill, zeroFill, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
  simp only [lift, bind_ok] at rest
  obtain ⟨scratch, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨adj, adjRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨seeds, seedsRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨final, finalRun, done⟩ := (bind_eq_ok _ _ _).mp rest
  have complete : final.val.length = f.blocks.val.length := by
    split at done
    · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp done
      cases Result.ok_injective impossible
    · rename_i succeeds
      simpa using succeeds
  obtain ⟨lenIn, inZero⟩ := initial_zeros zeroIn
  obtain ⟨lenOut, outZero⟩ := initial_zeros zeroOut
  obtain ⟨_, fillZero⟩ := initial_zeros zeroFill
  obtain ⟨src, dst, mask, indegLen, widthsLen, counted, rowWidths, atZero, targetBounds⟩ :=
    classify_edges realEdges.columns inZero outZero countsRun
  subst srcs
  subst dsts
  obtain ⟨startsLen, offsets⟩ := prefix_offsets atZero rowWidths startsRun
  have size : starts.val.length = f.blocks.val.length + 1 := by
    rw [startsLen, widthsLen, lenOut, add1_ok _ _ widthSizeRun]
    rfl
  obtain ⟨graph, targets⟩ := graph_of_adjacency size offsets
    (fill_adjacency realEdges.columns mask realEdges.endpoints
      offsets fillZero adjRun)
  have exactIndeg (v : Nat) :
      degree indeg v = rowDegree graph.targets (List.range f.blocks.val.length) v := by
    rw [targets, outgoing_counts _ _ (fun row member =>
      realEdges.endpoints _ (List.mem_filter.mp member).1) _, counted]
  obtain ⟨rank, bounded, order⟩ := kahn_rank graph (indegLen.trans lenIn) exactIndeg
    (seeds_ready (nb := f.blocks.len) vertices seedsRun) finalRun complete
  obtain ⟨firstSize, firstCorrect⟩ := first_check_table instrs firstRun
  refine ⟨rank, bounded, ?_⟩
  intro source target edge
  obtain ⟨block, exit, atBlock, exitAt, noCharge⟩ := edge
  obtain ⟨row, inRows, fromRow, exitRow, toRow⟩ := realEdges.contains atBlock exitAt
  have fromBound := realEdges.endpoints row inRows
  have checkBound : source < first.val.length := by rw [firstSize, ← fromRow]; exact fromBound
  let check := first.val[source]
  have checkAt : first.val[source]? = some check := List.getElem?_eq_getElem checkBound
  have free : ¬check.val < exit :=
    fun before => noCharge ((firstCorrect _ _ _ atBlock checkAt exit (exit_bound exitAt)).mp before)
  have present : row ∈ rows.filter (keepEdge first) := by
    apply List.mem_filter.mpr
    refine ⟨inRows, ?_⟩
    simp only [keepEdge, fromRow, checkAt, Option.getD_some, exitRow, decide_eq_true_eq]
    omega
  have toBound := targetBounds row present
  rw [lenIn] at toBound
  apply order
  refine ⟨fromRow ▸ fromBound, toRow ▸ toBound, row.target, ?_, toRow⟩
  rw [targets]
  exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨present, by simp [fromRow]⟩, rfl⟩

theorem verify_cycle_reductions_rank {f : ssa.SsaFunction}
    {collectEdges : ssa.SsaFunction → Result lower_rt.EdgeList}
    (collects : ∀ edges, collectEdges f = ok edges → ∃ rows, Collects f edges rows)
    (vertices : f.blocks.val.length ≤ UScalar.max .U32 + 1)
    (instrs : ∀ block ∈ f.blocks.val, block.instrs.val.length ≤ U32.max)
    (accepted : lower_rt.verify_cycle_reductions collectEdges f = ok (.Ok ())) :
    ∃ rank : Nat → Nat, ∀ {src target}, UnchargedExit f src target → rank src < rank target := by
  obtain ⟨rank, _, order⟩ := verify_cycle_reductions_bounded_rank collects vertices instrs accepted
  exact ⟨rank, order⟩

theorem verify_cycle_reductions_noCycle {f : ssa.SsaFunction}
    {collectEdges : ssa.SsaFunction → Result lower_rt.EdgeList}
    (collects : ∀ edges, collectEdges f = ok edges → ∃ rows, Collects f edges rows)
    (vertices : f.blocks.val.length ≤ UScalar.max .U32 + 1)
    (instrs : ∀ block ∈ f.blocks.val, block.instrs.val.length ≤ U32.max)
    (accepted : lower_rt.verify_cycle_reductions collectEdges f = ok (.Ok ()))
    {root : Nat} (cycle : Relation.TransGen (UnchargedExit f) root root) : False := by
  obtain ⟨rank, _, order⟩ := verify_cycle_reductions_bounded_rank collects vertices instrs accepted
  exact ReductionPlacement.noCycle_of_rank rank order cycle

end BeamcProofs.Sim.SsaToMach.CycleReductions
