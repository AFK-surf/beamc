import BeamcProofs.Opt.FullPassSound.Licm.Production

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok spec_iff_ok vidx_ok)
open Extracted (loop_partial pending stack_push_pending stack_take_pending)

private abbrev Pending := opt.util.Stack U32

def hasPredecessor (graph : opt.cfg.Cfg) (node : Nat) (pred : U32) : Prop :=
  ∃ row, graph.preds.val[node]? = some row ∧ pred ∈ row.val

def cfgReachable (graph : opt.cfg.Cfg) (node : U32) : Prop :=
  opt.cfg.Cfg.reachable graph (UScalar.cast .Usize node) = ok true

private structure FloodState (graph : opt.cfg.Cfg) (header : Nat)
    (valid : Nat → Prop) (active : Option Nat) (stack : Pending) (marks : opt.util.BitSet) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  queued : ∀ node ∈ pending stack, bmem marks node.val = true
  markedHeader : bmem marks header = true
  closed : ∀ node, node ≠ header → active ≠ some node → bmem marks node = true →
    (∀ member ∈ pending stack, member.val ≠ node) →
    ∀ pred, hasPredecessor graph node pred → cfgReachable graph pred → bmem marks pred.val = true
  provenance : ∀ node, bmem marks node = true → valid node
  away : ∀ node ∈ pending stack, node.val ≠ header

private def MarkedPrefix (graph : opt.cfg.Cfg) (marks : opt.util.BitSet) (node cursor : Nat) : Prop :=
  ∀ row, graph.preds.val[node]? = some row →
    ∀ i (inside : i < row.val.length), i < cursor →
      cfgReachable graph row.val[i] → bmem marks row.val[i].val = true

private theorem finish_row {graph : opt.cfg.Cfg} {header : Nat} {node : Usize}
    {stack result : Pending} {marks output : opt.util.BitSet}
    {valid : Nat → Prop}
    (backwards : ∀ pred, hasPredecessor graph node.val pred →
      cfgReachable graph pred → valid pred.val)
    (start : FloodState graph header valid (some node.val) stack marks)
    (executed : opt.cfg.natural_loops_loop0_loop2_loop0 graph.succs graph.preds graph.rpo
      graph.rpo_index graph.idom graph.dom_pre graph.dom_last stack marks node 0#usize =
        ok (result, output)) :
    FloodState graph header valid none result output ∧
      ∀ index, bmem marks index = true → bmem output index = true := by
  unfold opt.cfg.natural_loops_loop0_loop2_loop0 at executed
  refine loop_partial _
    (fun (queue, seen, cursor) => FloodState graph header valid (some node.val) queue seen ∧
      MarkedPrefix graph seen node.val cursor.val ∧
      ∀ index, bmem marks index = true → bmem seen index = true)
    (fun (queue, seen) => FloodState graph header valid none queue seen ∧
      ∀ index, bmem marks index = true → bmem seen index = true) ?_ _
    ⟨start, by intro row atRow i inside earlier; simp at earlier, fun _ marked => marked⟩ _ executed
  rintro ⟨queue, seen, cursor⟩ ⟨inv, prefixMarks, initialMarks⟩
  constructor
  · intro out done
    simp only [opt.cfg.natural_loops_loop0_loop2_loop0.body] at done
    rw [bind_eq_ok] at done
    obtain ⟨row, readRow, done⟩ := done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      refine ⟨⟨inv.bounded, inv.queued, inv.markedHeader, ?_, inv.provenance, inv.away⟩, initialMarks⟩
      intro n notHeader _ marked unqueued pred incoming reachable
      by_cases current : n = node.val
      · subst n
        obtain ⟨r, found, mem⟩ := incoming
        obtain ⟨i, atIndex, rfl⟩ := List.getElem_of_mem mem
        obtain ⟨b, actual⟩ := vidx_ok _ _ _ readRow
        have sameRow : r = row := Option.some.inj (found.symm.trans
          (List.getElem?_eq_some_iff.mpr ⟨b, actual.symm⟩))
        have passes : r.val.length ≤ cursor.val := by simpa [sameRow] using exhausted
        exact prefixMarks r found i atIndex (atIndex.trans_le passes) reachable
      · exact inv.closed n notHeader (by simp [Ne.symm current]) marked unqueued pred incoming reachable
  · rintro ⟨queue', seen', following⟩ step
    simp only [opt.cfg.natural_loops_loop0_loop2_loop0.body] at step
    rw [bind_eq_ok] at step
    obtain ⟨row, readRow, step⟩ := step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨pred, readPred, step⟩ := step
    simp only [lift, bind_ok] at step
    rw [bind_eq_ok] at step
    obtain ⟨reachable, tested, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨⟨queueNext, marksNext⟩, processed, step⟩ := step
    change Std.bind (cursor + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨next, advance, step⟩ := step
    change ok (cont (queueNext, marksNext, next)) = ok (cont (queue', seen', following)) at step
    have stateEq := ControlFlow.cont.inj (Result.ok_injective step)
    have sameQueue : queueNext = queue' := congrArg Prod.fst stateEq
    have sameMarks : marksNext = seen' := congrArg (fun output => output.2.1) stateEq
    have sameIndex : next = following := congrArg (fun output => output.2.2) stateEq
    subst queue' seen' following
    obtain ⟨rowAt, rowEq⟩ := vidx_ok _ _ _ readRow
    obtain ⟨predAt, predEq⟩ := vidx_ok _ _ _ readPred
    have advanceIndex := add1_ok _ _ advance
    have actualRow : graph.preds.val[node.val]? = some row :=
      List.getElem?_eq_some_iff.mpr ⟨rowAt, rowEq.symm⟩
    have predecessor : hasPredecessor graph node.val pred :=
      ⟨row, actualRow, by rw [predEq]; exact List.getElem_mem predAt⟩
    have markFacts :
        (∀ b, bmem seen b = true → bmem marksNext b = true) ∧
        queueNext.len.val ≤ queueNext.items.val.length ∧
        (∀ b ∈ pending queueNext, bmem marksNext b.val = true) ∧
        (∀ b ∈ pending queue, b ∈ pending queueNext) ∧
        (∀ b, bmem marksNext b = true → bmem seen b = true ∨
          ∃ added ∈ pending queueNext, added.val = b) ∧
        (cfgReachable graph pred → bmem marksNext pred.val = true) ∧
        (∀ b, bmem marksNext b = true → valid b) ∧
        (∀ b ∈ pending queueNext, b.val ≠ header) := by
      cases reachable
      · change ok (queue, seen) = ok (queueNext, marksNext) at processed
        cases Result.ok_injective processed
        refine ⟨fun _ found => found, inv.bounded, inv.queued, fun _ found => found,
          fun _ found => Or.inl found, ?_, inv.provenance, inv.away⟩
        intro reachable
        unfold cfgReachable at reachable
        rw [tested] at reachable
        cases Result.ok_injective reachable
      · obtain ⟨updated, insert, marked⟩ := insert_spec seen (UScalar.cast .Usize pred)
        simp only [ite_true, insert, bind_ok] at processed
        change Std.bind
          (if !bmem seen (UScalar.cast .Usize pred).val then
            opt.util.Stack.push core.marker.CopyU32 queue (UScalar.cast .U32 (UScalar.cast .Usize pred))
          else ok queue) _ = _ at processed
        rw [bind_eq_ok] at processed
        obtain ⟨pushed, push, processed⟩ := processed
        have same := Result.ok_injective processed
        have sameQueue : pushed = queueNext := congrArg Prod.fst same
        have sameMarks : updated = marksNext := congrArg Prod.snd same
        subst queueNext marksNext
        have rule (b : Nat) : bmem updated b = (bmem seen b || decide (b = pred.val)) := by
          simpa only [cast_usize] using marked b
        have evidence (b : Nat) (belongs : bmem updated b = true) : valid b := by
          simp only [rule, Bool.or_eq_true, decide_eq_true_eq] at belongs
          rcases belongs with old | rfl
          · exact inv.provenance b old
          · exact backwards pred predecessor tested
        have keep {b} (before : bmem seen b = true) : bmem updated b = true := by simp [rule, before]
        have newest : bmem updated pred.val = true := by simp [rule]
        have pushValue : UScalar.cast .U32 (UScalar.cast .Usize pred) = pred := by
          apply UScalar.eq_of_val_eq
          simp
        rw [cast_usize, pushValue] at push
        by_cases already : bmem seen pred.val = true
        · simp only [already, Bool.not_true, Bool.false_eq_true, ite_false] at push
          have sameStack := Result.ok_injective push
          subst pushed
          refine ⟨fun _ found => keep found, inv.bounded, fun b hb => keep (inv.queued b hb),
            fun _ hb => hb, ?_, fun _ => newest, evidence, inv.away⟩
          intro b found
          simp only [rule, Bool.or_eq_true, decide_eq_true_eq] at found
          exact Or.inl (found.elim id (fun eq => eq ▸ already))
        · have fresh : bmem seen pred.val = false := Bool.eq_false_iff.mpr already
          simp only [fresh, Bool.not_false, ite_true] at push
          obtain ⟨bounded, extended⟩ := stack_push_pending inv.bounded push
          refine ⟨fun _ found => keep found, bounded, ?_,
            fun b member => by simp [extended, member], ?_, fun _ => newest, evidence, ?_⟩
          · intro b member
            rw [extended, List.mem_append] at member
            rcases member with old | new
            · exact keep (inv.queued b old)
            · obtain rfl := List.mem_singleton.mp new
              exact newest
          · intro b found
            simp only [rule, Bool.or_eq_true, decide_eq_true_eq] at found
            exact found.imp_right (fun equal => ⟨pred, by simp [extended], equal.symm⟩)
          · intro b member
            rw [extended, List.mem_append, List.mem_singleton] at member
            rcases member with previous | rfl
            · exact inv.away b previous
            · intro atHeader
              exact already (atHeader.symm ▸ inv.markedHeader)
    obtain ⟨persists, bounded, queued, pendingPersists, latest, marksPred, provenance, away⟩ := markFacts
    refine ⟨⟨bounded, queued, persists _ inv.markedHeader, ?_, provenance, away⟩, ?_, fun i marked => persists i (initialMarks i marked)⟩
    · intro n notHeader notActive seenAt notQueued p incoming reachable
      rcases latest n seenAt with old | ⟨pushed, waiting, equal⟩
      · exact persists _ (inv.closed n notHeader notActive old
          (fun b member => notQueued b (pendingPersists b member)) p incoming reachable)
      · exact (notQueued pushed waiting equal).elim
    · intro r read i inside earlier reachable
      have eq : r = row := Option.some.inj (read.symm.trans actualRow)
      subst r
      by_cases same : i = cursor.val
      · subst i
        rw [← predEq] at reachable ⊢
        exact marksPred reachable
      · exact persists _ (prefixMarks row read i inside (by omega) reachable)

/-- The production reverse traversal closes every marked non-header row
under reachable predecessors. The header starts marked so its own
predecessors are deliberately not traversed. -/
private theorem flood_marks {graph : opt.cfg.Cfg} {header : Nat}
    {before after : opt.util.BitSet} {initial final : Pending} {valid : Nat → Prop}
    (supports : ∀ b, bmem before b = true → valid b)
    (backwards : ∀ node, node ≠ header → valid node → ∀ pred,
      hasPredecessor graph node pred → cfgReachable graph pred → valid pred.val)
    (bounded : initial.len.val ≤ initial.items.val.length)
    (queued : ∀ node ∈ pending initial, bmem before node.val = true)
    (unmarkedHeader : ∀ node ∈ pending initial, node.val ≠ header)
    (markedHeader : bmem before header = true)
    (markedPending : ∀ node, node ≠ header → bmem before node = true →
      ∃ item ∈ pending initial, item.val = node)
    (executed : opt.cfg.natural_loops_loop0_loop2 graph.succs graph.preds graph.rpo
      graph.rpo_index graph.idom graph.dom_pre graph.dom_last initial before = ok (final, after)) :
    final.len.val ≤ final.items.val.length ∧ pending final = [] ∧ bmem after header = true ∧
      (∀ node, node ≠ header → bmem after node = true →
        ∀ pred, hasPredecessor graph node pred → cfgReachable graph pred → bmem after pred.val = true) ∧
      (∀ node, bmem after node = true → valid node) ∧
      ∀ node, bmem before node = true → bmem after node = true := by
  unfold opt.cfg.natural_loops_loop0_loop2 at executed
  refine loop_partial _ (fun (stack, marks) => FloodState graph header valid none stack marks ∧
    ∀ index, bmem before index = true → bmem marks index = true)
    (fun (stack, marks) => stack.len.val ≤ stack.items.val.length ∧ pending stack = [] ∧ bmem marks header = true ∧
      (∀ node, node ≠ header → bmem marks node = true →
        ∀ pred, hasPredecessor graph node pred → cfgReachable graph pred → bmem marks pred.val = true) ∧
      (∀ node, bmem marks node = true → valid node) ∧
      ∀ node, bmem before node = true → bmem marks node = true)
    ?_ _ ⟨⟨bounded, queued, markedHeader, ?_, supports, unmarkedHeader⟩, fun _ found => found⟩ _ executed
  swap
  · intro node outside _ marked absent
    obtain ⟨item, member, value⟩ := markedPending node outside marked
    exact (absent item member value).elim
  rintro ⟨stack, marks⟩ ⟨inv, retained⟩
  constructor
  · intro result done
    simp only [opt.cfg.natural_loops_loop0_loop2.body, opt.util.Stack.is_empty, bind_ok] at done
    split at done
    · rename_i empty
      cases Result.ok_injective done
      have zero : stack.len = 0#usize := by simpa using empty
      have noPending : pending stack = [] := by simp [pending, zero]
      exact ⟨inv.bounded, noPending, inv.markedHeader, (fun node notHeader marked =>
        inv.closed node notHeader (by simp) marked (by simp [noPending])), inv.provenance, retained⟩
    · simp [bind_eq_ok] at done
  · rintro ⟨updated, visited⟩ step
    simp only [opt.cfg.natural_loops_loop0_loop2.body, opt.util.Stack.is_empty, bind_ok] at step
    split at step
    · cases Result.ok_injective step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨top, rest⟩, popped, step⟩ := step
      have opened := stack_take_pending popped
      have restInvariant : FloodState graph header valid (some (UScalar.cast .Usize top).val) rest marks := by
        refine ⟨opened.1, fun b member => inv.queued b (by simp [opened.2, member]),
          inv.markedHeader, ?_, inv.provenance,
          fun b member => inv.away b (by simp [opened.2, member])⟩
        intro node notHeader notTop marked noQueued
        apply inv.closed node notHeader (by simp) marked
        intro b member
        rw [opened.2, List.mem_append] at member
        rcases member with restMember | last
        · exact noQueued b restMember
        · obtain rfl := List.mem_singleton.mp last
          intro same
          exact notTop (by rw [cast_usize, same])
      simp only [lift, bind_ok] at step
      change Std.bind (opt.cfg.natural_loops_loop0_loop2_loop0 graph.succs graph.preds
        graph.rpo graph.rpo_index graph.idom graph.dom_pre graph.dom_last rest marks
        (UScalar.cast .Usize top) 0#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨queue, seen⟩, traversed, step⟩ := step
      cases Result.ok_injective step
      have topAt : top ∈ pending stack := by simp [opened.2]
      have admissible : valid (UScalar.cast .Usize top).val := by
        rw [cast_usize]
        exact inv.provenance _ (inv.queued top topAt)
      have notHeader : (UScalar.cast .Usize top).val ≠ header := by
        rw [cast_usize]
        exact inv.away top topAt
      obtain ⟨result, persists⟩ := finish_row (backwards _ notHeader admissible) restInvariant traversed
      exact ⟨result, fun i found => persists i (retained i found)⟩

private def SeedQueue (queue : Pending) (marks : opt.util.BitSet) (valid : Nat → Prop) : Prop :=
  queue.len.val ≤ queue.items.val.length ∧
    (∀ item ∈ pending queue, bmem marks item.val = true) ∧
    (∀ index, bmem marks index = true → ∃ item ∈ pending queue, item.val = index) ∧
    ∀ index, bmem marks index = true → valid index

private theorem seed_one {queue next : Pending} {marks result : opt.util.BitSet} {pred : U32}
    {valid : Nat → Prop} (candidate : valid pred.val)
    (earlier : SeedQueue queue marks valid)
    (step : (do
      let (fresh, updated) ← opt.util.BitSet.insert marks (UScalar.cast .Usize pred)
      let queue' ← if fresh then
        opt.util.Stack.push core.marker.CopyU32 queue (UScalar.cast .U32 (UScalar.cast .Usize pred))
        else ok queue
      ok (queue', updated)) = ok (next, result)) :
    SeedQueue next result valid ∧ bmem result pred.val = true ∧
      ∀ index, bmem marks index = true → bmem result index = true := by
  obtain ⟨updated, insert, membership⟩ := insert_spec marks (UScalar.cast .Usize pred)
  simp only [insert, bind_ok, cast_usize] at step
  have roundTrip : UScalar.cast .U32 (UScalar.cast .Usize pred) = pred := by
    apply UScalar.eq_of_val_eq
    simp
  rw [roundTrip] at step
  change Std.bind (if !bmem marks pred.val then opt.util.Stack.push core.marker.CopyU32 queue pred
    else ok queue) _ = _ at step
  rw [bind_eq_ok] at step
  obtain ⟨pushed, push, step⟩ := step
  have same := Result.ok_injective step
  have sameQueue : pushed = next := congrArg Prod.fst same
  have sameMarks : updated = result := congrArg Prod.snd same
  subst next result
  obtain ⟨bounded, contains, recorded, evidence⟩ := earlier
  have marksAt (b : Nat) : bmem updated b = (bmem marks b || decide (b = pred.val)) := by
    simpa only [cast_usize] using membership b
  have retain {b} (yes : bmem marks b = true) : bmem updated b = true := by simp [marksAt, yes]
  have inserted : bmem updated pred.val = true := by simp [marksAt]
  have provenance index (read : bmem updated index = true) : valid index := by
    simp only [marksAt, Bool.or_eq_true, decide_eq_true_eq] at read
    rcases read with before | rfl
    · exact evidence index before
    · exact candidate
  refine ⟨?_, inserted, fun _ found => retain found⟩
  cases seen : bmem marks pred.val with
  | false =>
    simp only [seen, Bool.not_false, ite_true] at push
    obtain ⟨safe, contents⟩ := stack_push_pending bounded push
    refine ⟨safe, ?_, ?_, provenance⟩
    · intro item member
      rw [contents, List.mem_append] at member
      rcases member with prior | singleton
      · exact retain (contains item prior)
      · obtain rfl := List.mem_singleton.mp singleton
        exact inserted
    · intro b found
      simp only [marksAt, Bool.or_eq_true, decide_eq_true_eq] at found
      rcases found with prior | rfl
      · obtain ⟨item, member, value⟩ := recorded b prior
        exact ⟨item, by simp [contents, member], value⟩
      · exact ⟨pred, by simp [contents], rfl⟩
  | true =>
    simp only [seen, Bool.not_true, Bool.false_eq_true, ite_false] at push
    cases Result.ok_injective push
    refine ⟨bounded, fun b member => retain (contains b member), ?_, provenance⟩
    intro b found
    simp only [marksAt, Bool.or_eq_true, decide_eq_true_eq] at found
    rcases found with prior | rfl
    · exact recorded b prior
    · exact recorded pred.val seen

private theorem seed_queue {graph : opt.cfg.Cfg} {header : Usize}
    {queue output : Pending} {marks result : opt.util.BitSet}
    {valid : Nat → Prop} (earlier : SeedQueue queue marks valid)
    (allowed : ∀ pred : U32, pred.val ≠ header.val → cfgReachable graph pred →
      opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true → valid pred.val)
    (executed : opt.cfg.natural_loops_loop0_loop1 graph.succs graph.preds graph.rpo
      graph.rpo_index graph.idom graph.dom_pre graph.dom_last queue header 0#usize marks =
        ok (output, result)) :
    SeedQueue output result valid ∧
      ∀ pred, pred.val ≠ header.val → hasPredecessor graph header.val pred → cfgReachable graph pred →
        opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true →
        bmem result pred.val = true := by
  let covered (bits : opt.util.BitSet) (cursor : Nat) := ∀ row,
    graph.preds.val[header.val]? = some row →
    ∀ i < cursor, ∀ pred : U32, row.val[i]? = some pred → pred.val ≠ header.val →
      cfgReachable graph pred →
      opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true →
      bmem bits pred.val = true
  unfold opt.cfg.natural_loops_loop0_loop1 at executed
  refine loop_partial _ (fun (st, cursor, bits) => SeedQueue st bits valid ∧ covered bits cursor.val)
    (fun (st, bits) => SeedQueue st bits valid ∧
      ∀ pred, pred.val ≠ header.val → hasPredecessor graph header.val pred → cfgReachable graph pred →
        opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true →
        bmem bits pred.val = true) ?_ _
    ⟨earlier, by intro row read i inside; simp at inside⟩ _ executed
  rintro ⟨stack, cursor, bits⟩ ⟨earlier, prefixMarks⟩
  constructor
  · intro answer done
    simp only [opt.cfg.natural_loops_loop0_loop1.body] at done
    rw [bind_eq_ok] at done
    obtain ⟨row, readRow, done⟩ := done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      refine ⟨earlier, ?_⟩
      intro pred different present reachable dominates
      obtain ⟨actual, atRow, listed⟩ := present
      obtain ⟨inside, actualRow⟩ := vidx_ok _ _ _ readRow
      have read : graph.preds.val[header.val]? = some row :=
        List.getElem?_eq_some_iff.mpr ⟨inside, actualRow.symm⟩
      have equal : actual = row := Option.some.inj (atRow.symm.trans read)
      subst actual
      obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp listed
      have doneAt : row.val.length ≤ cursor.val := by simpa using exhausted
      exact prefixMarks row read i ((List.getElem?_eq_some_iff.mp atI).1.trans_le doneAt)
        pred atI different reachable dominates
  · rintro ⟨updated, next, marked⟩ step
    simp only [opt.cfg.natural_loops_loop0_loop1.body] at step
    rw [bind_eq_ok] at step
    obtain ⟨row, readRow, step⟩ := step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨pred, readPred, step⟩ := step
    simp only [lift, bind_ok] at step
    rw [bind_eq_ok] at step
    obtain ⟨reaches, testedReach, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨⟨nextStack, nextBits⟩, changed, step⟩ := step
    change Std.bind (cursor + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨newIndex, advanced, step⟩ := step
    change ok (cont (nextStack, newIndex, nextBits)) = ok (cont (updated, next, marked)) at step
    have same := ControlFlow.cont.inj (Result.ok_injective step)
    have sameStack : nextStack = updated := congrArg Prod.fst same
    have sameIndex : newIndex = next := congrArg (fun x => x.2.1) same
    have sameBits : nextBits = marked := congrArg (fun x => x.2.2) same
    subst updated next marked
    have processed : SeedQueue nextStack nextBits valid ∧
        (∀ i, bmem bits i = true → bmem nextBits i = true) ∧
        (pred.val ≠ header.val → cfgReachable graph pred →
          opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true →
          bmem nextBits pred.val = true) := by
      cases reaches
      · change ok (stack, bits) = ok (nextStack, nextBits) at changed
        cases Result.ok_injective changed
        refine ⟨earlier, fun _ found => found, ?_⟩
        intro _ reached _
        cases Result.ok_injective (testedReach.symm.trans reached)
      · simp only [ite_true, bind_eq_ok] at changed
        obtain ⟨dominates, testedDom, changed⟩ := changed
        cases dominates
        · change ok (stack, bits) = ok (nextStack, nextBits) at changed
          cases Result.ok_injective changed
          refine ⟨earlier, fun _ found => found, ?_⟩
          intro _ _ dominant
          cases Result.ok_injective (testedDom.symm.trans dominant)
        · change (if (UScalar.cast .Usize pred != header) = true then _ else ok (stack, bits)) =
            ok (nextStack, nextBits) at changed
          split at changed
          · rename_i different
            have outside : pred.val ≠ header.val := by
              intro same
              have indexEq : UScalar.cast .Usize pred = header := UScalar.eq_of_val_eq (by
                rw [cast_usize, same])
              simp only [indexEq, bne_self_eq_false, Bool.false_eq_true] at different
            obtain ⟨result, inserted, retains⟩ :=
              seed_one (pred := pred) (allowed pred outside testedReach testedDom) earlier changed
            exact ⟨result, retains, fun _ _ _ => inserted⟩
          · rename_i equal
            cases Result.ok_injective changed
            refine ⟨earlier, fun _ found => found, ?_⟩
            intro different _ _
            have notEqual : UScalar.cast .Usize pred ≠ header := by
              intro eq
              exact different (by simpa only [cast_usize] using congrArg UScalar.val eq)
            simp [notEqual] at equal

    refine ⟨processed.1, ?_⟩
    intro actual atRow i before expected atI different reachable dominates
    obtain ⟨rowFit, rowAt⟩ := vidx_ok _ _ _ readRow
    have rowRead : graph.preds.val[header.val]? = some row :=
      List.getElem?_eq_some_iff.mpr ⟨rowFit, rowAt.symm⟩
    have actualRow : actual = row := Option.some.inj (atRow.symm.trans rowRead)
    subst actual
    have advance := add1_ok _ _ advanced
    by_cases atCursor : i = cursor.val
    · subst i
      obtain ⟨fits, located⟩ := vidx_ok _ _ _ readPred
      have found : row.val[cursor.val]? = some pred :=
        List.getElem?_eq_some_iff.mpr ⟨fits, located.symm⟩
      have samePred : expected = pred := Option.some.inj (atI.symm.trans found)
      subst expected
      exact processed.2.2 different reachable dominates
    · exact processed.2.1 _ (prefixMarks row rowRead i (by omega) expected atI different reachable dominates)

/-- Every reachable predecessor of a non-header member also belongs to the
same natural loop. Consequently a reachable outside edge can enter only
at the header. -/
structure ClosedLoop (graph : opt.cfg.Cfg) (header : Nat) (members : opt.util.BitSet) : Prop where
  headerMarked : bmem members header = true
  predecessor : ∀ node, node ≠ header → bmem members node = true →
    ∀ pred, hasPredecessor graph node pred → cfgReachable graph pred → bmem members pred.val = true

  backedge : ∀ pred, hasPredecessor graph header pred → cfgReachable graph pred →
    ∀ h : Usize, h.val = header →
    opt.cfg.Cfg.dominates graph h (UScalar.cast .Usize pred) = ok true → bmem members pred.val = true

private def BodyRows (graph : opt.cfg.Cfg) (valid : Nat → Nat → Prop) (headers : alloc.vec.Vec U32)
    (rows : alloc.vec.Vec opt.util.BitSet) : Prop :=
  headers.val.length = rows.val.length ∧
    ∀ (index : Nat) (header : U32) (body : opt.util.BitSet), headers.val[index]? = some header →
      rows.val[index]? = some body → ClosedLoop graph header.val body ∧
        ∀ node, bmem body node = true → valid header.val node

private theorem natural_loop_rows {graph : opt.cfg.Cfg} {n : Usize}
    {queue : Pending} {headers : alloc.vec.Vec U32} {rows : alloc.vec.Vec opt.util.BitSet}
    {valid : Nat → Nat → Prop}
    (headerValid : ∀ header, valid header header)
    (seedsValid : ∀ (header : Usize) (pred : U32), cfgReachable graph pred →
      opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true → valid header.val pred.val)
    (backwards : ∀ header node, node ≠ header → valid header node → ∀ pred,
      hasPredecessor graph node pred → cfgReachable graph pred → valid header pred.val)
    (bounded : queue.len.val ≤ queue.items.val.length)
    (empty : pending queue = [])
    (executed : opt.cfg.natural_loops_loop0 graph n (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new opt.util.BitSet) queue 0#usize = ok (headers, rows)) :
    BodyRows graph valid headers rows := by
  unfold opt.cfg.natural_loops_loop0 at executed
  refine loop_partial _
    (fun (hs, bs, stack, _) => BodyRows graph valid hs bs ∧
      stack.len.val ≤ stack.items.val.length ∧ pending stack = [])
    (fun (hs, bs) => BodyRows graph valid hs bs) ?_ _ ?_ _ executed
  swap
  · exact ⟨⟨rfl, by intro i h b found; simp at found⟩, bounded, empty⟩
  rintro ⟨hs, bs, stack, cursor⟩ ⟨rows, safe, noPending⟩
  constructor
  · intro output done
    simp only [opt.cfg.natural_loops_loop0.body] at done
    split at done
    · simp only [bind_eq_ok, lift, bind_ok] at done
      obtain ⟨_, _, isHeader, _, done⟩ := done
      cases isHeader <;> simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact rows
  · rintro ⟨hs', bs', stack', next⟩ step
    simp only [opt.cfg.natural_loops_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨raw, _, step⟩ := step
    simp only [lift, bind_ok] at step
    let header := UScalar.cast .Usize raw
    rw [bind_eq_ok] at step
    obtain ⟨isHeader, _, step⟩ := step
    cases isHeader
    · simp only [Bool.false_eq_true, ite_false, bind_eq_ok] at step
      obtain ⟨index, _, step⟩ := step
      cases ControlFlow.cont.inj (Result.ok_injective step)
      exact ⟨rows, safe, noPending⟩
    · simp only [ite_true] at step
      obtain ⟨zero, emptySet, noneMarked⟩ := new_spec n
      rw [emptySet, bind_ok, bind_eq_ok] at step
      obtain ⟨⟨seeds, seedMarks⟩, seeded, step⟩ := step
      obtain ⟨withHeader, insert, members⟩ := insert_spec seedMarks header
      change Std.bind (opt.util.BitSet.insert seedMarks header) _ = _ at step
      rw [insert, bind_ok] at step
      change Std.bind (opt.cfg.natural_loops_loop0_loop2 graph.succs graph.preds graph.rpo
        graph.rpo_index graph.idom graph.dom_pre graph.dom_last seeds withHeader) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨rest, result⟩, traversed, step⟩ := step
      have castHeader : UScalar.cast .U32 header = raw := by
        apply UScalar.eq_of_val_eq
        simp [header]
      change (do
        let headers ← alloc.vec.Vec.push hs (UScalar.cast .U32 header)
        let bodies ← alloc.vec.Vec.push bs result
        let index ← cursor + 1#usize
        ok (cont (headers, bodies, rest, index))) = ok (cont (hs', bs', stack', next)) at step
      rw [castHeader, bind_eq_ok] at step
      obtain ⟨newHeaders, pushHead, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨newBodies, pushBody, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨nextIndex, _, step⟩ := step
      cases ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨⟨seedBound, markedSeed, pendingSeed, seedOrigin⟩, allSeeds⟩ :=
        seed_queue (graph := graph) (header := header) (marks := zero)
          (valid := fun node => node ≠ header.val ∧ valid header.val node)
          ⟨safe, by simp [noPending], by simp [noneMarked], by simp [noneMarked]⟩
          (fun pred other reach known => ⟨other, seedsValid header pred reach known⟩) seeded
      have supports node (marked : bmem withHeader node = true) : valid header.val node := by
        simp only [members, Bool.or_eq_true, decide_eq_true_eq] at marked
        rcases marked with previous | rfl
        · exact (seedOrigin node previous).2
        · exact headerValid _
      obtain ⟨resultBound, finished, markedHeader, closed, provenance, retains⟩ := flood_marks
        (graph := graph) (header := header.val) supports (backwards _)
        seedBound (fun item present => by rw [members]; simp [markedSeed item present])
        (fun item present => (seedOrigin _ (markedSeed item present)).1)
        (by simp [members])
        (fun node outside found => pendingSeed node (by simpa [members, outside] using found))
        traversed
      have backedge (pred : U32) (present : hasPredecessor graph header.val pred)
          (reachable : cfgReachable graph pred) (h : Usize) (headerAt : h.val = header.val)
          (dominates : opt.cfg.Cfg.dominates graph h (UScalar.cast .Usize pred) = ok true) :
          bmem result pred.val = true := by
        have headed : h = header := UScalar.eq_of_val_eq headerAt
        subst h
        by_cases equal : pred.val = header.val
        · rw [equal]
          exact markedHeader
        · have seeded := allSeeds pred equal present reachable dominates
          apply retains pred.val
          simp [members, seeded]
      have relation : ClosedLoop graph raw.val result ∧
          ∀ node, bmem result node = true → valid raw.val node := by
        simpa only [header, cast_usize] using And.intro (ClosedLoop.mk markedHeader closed backedge) provenance
      have hdrs := push_ok _ _ _ pushHead
      have bodies := push_ok _ _ _ pushBody
      refine ⟨⟨by simp [hdrs, bodies, rows.1], ?_⟩, resultBound, finished⟩
      · intro index outputHeader outputBody headerAt bodyAt
        by_cases oldIndex : index < hs.val.length
        · have beforeBody : index < bs.val.length := rows.1 ▸ oldIndex
          rw [hdrs, List.getElem?_append_left oldIndex] at headerAt
          rw [bodies, List.getElem?_append_left beforeBody] at bodyAt
          exact rows.2 index outputHeader outputBody headerAt bodyAt
        · have indexAt : index = hs.val.length := by
            have present := (List.getElem?_eq_some_iff.mp headerAt).1
            simp only [hdrs, List.length_append, List.length_singleton] at present
            omega
          subst index
          rw [hdrs, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at headerAt
          rw [rows.1, bodies, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at bodyAt
          cases Option.some.inj headerAt
          cases Option.some.inj bodyAt
          exact relation

/-- Any property true at the header and accepted backedge sources, and
preserved through each reachable predecessor of a non-header member, holds
on every block actually marked by the production natural-loop traversal. -/
theorem natural_loop_marks {f : ssa.SsaFunction} {graph : opt.cfg.Cfg} {loops : opt.cfg.Loops}
    {index : Nat} {header : U32} {body : opt.util.BitSet} {valid : Nat → Nat → Prop}
    (headerValid : ∀ header, valid header header)
    (seedsValid : ∀ (header : Usize) (pred : U32), cfgReachable graph pred →
      opt.cfg.Cfg.dominates graph header (UScalar.cast .Usize pred) = ok true → valid header.val pred.val)
    (backwards : ∀ header node, node ≠ header → valid header node → ∀ pred,
      hasPredecessor graph node pred → cfgReachable graph pred → valid header pred.val)
    (executed : opt.cfg.natural_loops f graph = ok loops)
    (headerAt : loops.headers.val[index]? = some header)
    (bodyAt : loops.bodies.val[index]? = some body) :
    ClosedLoop graph header.val body ∧ ∀ node, bmem body node = true → valid header.val node := by
  simp only [opt.cfg.natural_loops, opt.util.Stack.new, bind_ok] at executed
  rw [bind_eq_ok] at executed
  obtain ⟨⟨headers, bodies⟩, scanned, executed⟩ := executed
  have rows := natural_loop_rows (graph := graph) headerValid seedsValid backwards
    (by simp) (by simp [pending]) scanned
  change Std.bind (alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
    f.blocks.len 0#u32) _ = _ at executed
  rw [bind_eq_ok] at executed
  obtain ⟨depth, _, executed⟩ := executed
  rw [bind_eq_ok] at executed
  obtain ⟨finalDepth, _, executed⟩ := executed
  change ok (⟨headers, bodies, finalDepth⟩ : opt.cfg.Loops) = ok loops at executed
  cases Result.ok_injective executed
  exact rows.2 index header body headerAt bodyAt

theorem natural_loop_closed {f : ssa.SsaFunction} {graph : opt.cfg.Cfg} {loops : opt.cfg.Loops}
    {index : Nat} {header : U32} {body : opt.util.BitSet}
    (executed : opt.cfg.natural_loops f graph = ok loops)
    (headerAt : loops.headers.val[index]? = some header)
    (bodyAt : loops.bodies.val[index]? = some body) :
    ClosedLoop graph header.val body :=
  (natural_loop_marks (valid := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) executed headerAt bodyAt).1

theorem clone_members (bits : opt.util.BitSet) :
    opt.util.BitSet.Insts.CoreCloneClone.clone bits = ok bits := by
  have copied := Slice.clone_spec (s := bits.words.slice)
    (clone := core.clone.CloneU64.clone) (fun _ _ => rfl)
  obtain ⟨slice, run, rfl⟩ := (spec_iff_ok _ _).mp copied
  have words : alloc.vec.CloneVec.clone core.clone.CloneU64 bits.words = ok bits.words := by
    unfold alloc.vec.CloneVec.clone
    change Std.bind (Slice.clone core.clone.CloneU64.clone bits.words.slice) _ = _
    rw [run, bind_ok]
  rw [opt.util.BitSet.Insts.CoreCloneClone.clone, words, bind_ok]

/-- The body used in the hoist is the exact closed set returned by the
production analysis for this round's CFG. -/
theorem HoistRound.closedBody {fi : Usize} {input output : ssa.SsaProgram}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi input output fx fx') :
    ClosedLoop round.graph round.header.val round.body := by
  have closed := natural_loop_closed round.natural round.headerAt round.bodyAt
  have sameBody := Result.ok_injective ((clone_members round.originalBody).symm.trans round.copied)
  have sameHeader : round.rawHeader.val = round.header.val := by
    simpa only [cast_usize] using congrArg UScalar.val round.headerValue
  rw [sameHeader, sameBody] at closed
  exact closed

theorem ClosedLoop.enter_only_at_header {graph : opt.cfg.Cfg} {body : opt.util.BitSet}
    {header node : Nat} (closed : ClosedLoop graph header body)
    (inside : bmem body node = true) {pred : U32} (outside : bmem body pred.val = false)
    (edge : hasPredecessor graph node pred) (reachable : cfgReachable graph pred) :
    node = header := by
  by_contra other
  have member := closed.predecessor node other inside pred edge reachable
  rw [outside] at member
  cases member

end BeamcProofs.Opt.FullPassSound.Licm
