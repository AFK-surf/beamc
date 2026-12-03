import BeamcProofs.Opt.FullPassSound.Fold.Executable
import BeamcProofs.Opt.FullPassSound.Gvn.Dfs

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (bind_eq_ok cast_usize add1_ok)
open Gvn (stackEntries stack_pop_entries stack_push_entries)

private abbrev Worklist := opt.util.Stack U32
private def pending (work : Worklist) (row : Nat) : Prop :=
  row ∈ (stackEntries work).map (fun id : U32 => id.val)

private structure ExecutableScan (before after : opt.util.BitSet)
    (initial final : Worklist) : Prop where
  bounded : final.len.val ≤ final.items.val.length
  marked : ∀ {row}, bmem before row = true → bmem after row = true
  waiting : ∀ {row}, pending initial row → pending final row
  fresh : ∀ {row}, bmem before row ≠ true → bmem after row = true → pending final row

private theorem ExecutableScan.refl {bits : opt.util.BitSet} {work : Worklist}
    (bounded : work.len.val ≤ work.items.val.length) : ExecutableScan bits bits work work :=
  ⟨bounded, fun found => found, fun waits => waits, fun absent found => (absent found).elim⟩

private theorem ExecutableScan.trans {a b c : opt.util.BitSet} {x y z : Worklist}
    (ab : ExecutableScan a b x y) (bc : ExecutableScan b c y z) : ExecutableScan a c x z := by
  refine ⟨bc.bounded, fun read => bc.marked (ab.marked read),
    fun member => bc.waiting (ab.waiting member), ?_⟩
  intro row absent marked
  by_cases wasMarked : bmem b row = true
  · exact bc.waiting (ab.fresh absent wasMarked)
  · exact bc.fresh wasMarked marked

private theorem mark_executable_row {before after : opt.util.BitSet} {initial final : Worklist}
    {destination : U32} {inserted : Bool}
    (bounded : initial.len.val ≤ initial.items.val.length)
    (mark : before.insert (UScalar.cast .Usize destination) = ok (inserted, after))
    (enqueue : (if inserted then opt.util.Stack.push core.marker.CopyU32 initial destination else ok initial) =
      ok final) :
    ExecutableScan before after initial final ∧ bmem after destination.val = true := by
  obtain ⟨bits, computed, values⟩ := insert_spec before (UScalar.cast .Usize destination)
  cases Prod.mk.inj (Result.ok_injective (mark.symm.trans computed)) with
  | intro flag same =>
    subst inserted bits
    rw [cast_usize] at enqueue
    have atRow (row : Nat) : bmem after row = (bmem before row || decide (row = destination.val)) := by
      simpa only [cast_usize] using values row
    have present : bmem after destination.val = true := by rw [atRow]; simp
    refine ⟨⟨?_, fun {_} found => by rw [atRow, found]; rfl, ?_, ?_⟩, present⟩
    all_goals
      cases marked : bmem before destination.val <;> simp only [marked, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false] at enqueue
    · exact (stack_push_entries bounded enqueue).1
    · cases Result.ok_injective enqueue
      exact bounded
    · intro row earlier
      rw [pending, (stack_push_entries bounded enqueue).2, List.map_append]
      exact List.mem_append_left _ earlier
    · cases Result.ok_injective enqueue
      exact fun earlier => earlier
    · intro row absent found
      have same : row = destination.val := by
        cases absentAt : bmem before row
        · simpa only [atRow, absentAt, Bool.false_or, decide_eq_true_eq] using found
        · exact (absent absentAt).elim
      subst row
      rw [pending, (stack_push_entries bounded enqueue).2, List.map_append]
      exact List.mem_append_right _ (List.mem_cons_self)
    · cases Result.ok_injective enqueue
      intro row absent found
      have same : row = destination.val := by
        cases absentAt : bmem before row
        · simpa only [atRow, absentAt, Bool.false_or, decide_eq_true_eq] using found
        · exact (absent absentAt).elim
      exact (absent (same.symm ▸ marked)).elim

private theorem executable_side_exits {block : ssa.SsaBlock} {before after : opt.util.BitSet}
    {initial final : Worklist} {term : ssa.SsaTerm}
    (bounded : initial.len.val ≤ initial.items.val.length)
    (run : opt.fold.local_inductive_loop0_loop0 before initial block 0#usize = ok (after, final, term)) :
    ExecutableScan before after initial final ∧ term = block.term ∧
      ∀ {column : Nat} {instruction : ssa.SsaInstr} {destination : ssa.BlockId},
        block.instrs.val[column]? = some instruction →
        opt.ir.instr_side_exit instruction = ok (some destination) → bmem after destination.val = true := by
  let known (bits : opt.util.BitSet) (upto : Nat) : Prop :=
    ∀ {column : Nat} {instruction : ssa.SsaInstr} {destination : ssa.BlockId},
      column < upto → block.instrs.val[column]? = some instruction →
      opt.ir.instr_side_exit instruction = ok (some destination) → bmem bits destination.val = true
  unfold opt.fold.local_inductive_loop0_loop0 at run
  have finished : ExecutableScan before after initial final ∧ term = block.term ∧
      known after block.instrs.val.length := by
    refine Extracted.loop_partial _
      (fun (state : opt.util.BitSet × Worklist × Usize) =>
        ExecutableScan before state.1 initial state.2.1 ∧ known state.1 state.2.2.val)
      (fun state => ExecutableScan before state.1 initial state.2.1 ∧
        state.2.2 = block.term ∧ known state.1 block.instrs.val.length)
      ?_ _ ⟨.refl bounded, fun {_ _ _} impossible => (Nat.not_lt_zero _ impossible).elim⟩ _ run
    rintro ⟨bits, work, index⟩ ⟨scanned, seen⟩
    constructor
    · rintro ⟨result, next, terminator⟩ stopped
      simp only [opt.fold.local_inductive_loop0_loop0.body] at stopped
      split at stopped
      · simp only [bind_eq_ok] at stopped
        obtain ⟨_, _, _, _, _, _, stopped⟩ := stopped
        change Std.bind (index + 1#usize) _ = _ at stopped
        rw [bind_eq_ok] at stopped
        obtain ⟨_, _, stopped⟩ := stopped
        cases Result.ok_injective stopped
      · rename_i complete
        cases Result.ok_injective stopped
        exact ⟨scanned, rfl, fun {_ _ _} beforeEnd => seen (beforeEnd.trans_le (Nat.le_of_not_gt complete))⟩
    · rintro ⟨result, next, last⟩ advanced
      simp only [opt.fold.local_inductive_loop0_loop0.body] at advanced
      split at advanced
      swap
      · cases Result.ok_injective advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨opcode, opcodeAt, exit, exitAt, ⟨newBits, newPending⟩, queued, advanced⟩ := advanced
      change Std.bind (index + 1#usize) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨cursor, increment, finished⟩ := advanced
      cases Result.ok_injective finished
      have atColumn := vector_index.mp opcodeAt
      have nextAt := add1_ok _ _ increment
      have extend :
          ExecutableScan bits result work next ∧
          ∀ {destination}, exit = some destination → bmem result destination.val = true := by
        cases exit with
        | none =>
          cases Result.ok_injective queued
          exact ⟨.refl scanned.bounded, fun impossible => by cases impossible⟩
        | some destination =>
          simp only [lift, bind_ok, bind_eq_ok] at queued
          obtain ⟨⟨inserted, marked⟩, mark, queued⟩ := queued
          change Std.bind (if inserted then opt.util.Stack.push core.marker.CopyU32 work destination
            else ok work) _ = _ at queued
          rw [bind_eq_ok] at queued
          obtain ⟨waiting, wait, rest⟩ := queued
          cases Result.ok_injective rest
          obtain ⟨preserves, present⟩ := mark_executable_row scanned.bounded mark wait
          exact ⟨preserves, fun same => (Option.some.inj same) ▸ present⟩
      refine ⟨scanned.trans extend.1, ?_⟩
      intro column instruction destination prior found side
      have earlier : column < index.val + 1 := nextAt ▸ prior
      by_cases same : column = index.val
      · subst column
        cases Option.some.inj (atColumn.symm.trans found)
        exact extend.2 (Result.ok_injective (exitAt.symm.trans side))
      · have beforeIndex := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp earlier) same
        exact extend.1.marked (seen beforeIndex found side)
  refine ⟨finished.1, finished.2.1, ?_⟩
  intro column instruction destination atInstruction exit
  exact finished.2.2 (List.getElem?_eq_some_iff.mp atInstruction).1 atInstruction exit

private theorem executable_normal_arms {f : ssa.SsaFunction} {term : ssa.SsaTerm}
    {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)} {before after : opt.util.BitSet}
    {initial final : Worklist}
    (bounded : initial.len.val ≤ initial.items.val.length)
    (run : opt.fold.local_inductive_loop0_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types defs values before initial term arms 0#usize = ok (after, final)) :
    ExecutableScan before after initial final ∧
      ∀ {index : Nat} {arm : U32} {destination : ssa.BlockId} {refined : opt.facts.EdgeRefine},
        arms.val[index]? = some (arm, destination) →
        opt.facts.refine_arm f defs values term arm = ok refined →
        refined.feasible = true → bmem after destination.val = true := by
  let known (bits : opt.util.BitSet) (upto : Nat) : Prop :=
    ∀ {index : Nat} {arm : U32} {destination : ssa.BlockId} {refined : opt.facts.EdgeRefine},
      index < upto → arms.val[index]? = some (arm, destination) →
      opt.facts.refine_arm f defs values term arm = ok refined →
      refined.feasible = true → bmem bits destination.val = true
  let rebuilt := ssa.SsaFunction.mk f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types
  have fields : rebuilt = f := by cases f; rfl
  unfold opt.fold.local_inductive_loop0_loop1 at run
  have finished : ExecutableScan before after initial final ∧ known after arms.val.length := by
    refine Extracted.loop_partial _
      (fun (state : opt.util.BitSet × Worklist × Usize) =>
        ExecutableScan before state.1 initial state.2.1 ∧ known state.1 state.2.2.val)
      (fun state => ExecutableScan before state.1 initial state.2 ∧ known state.1 arms.val.length)
      ?_ _ ⟨.refl bounded, fun {_ _ _ _} impossible => (Nat.not_lt_zero _ impossible).elim⟩ _ run
    rintro ⟨bits, work, index⟩ ⟨scanned, seen⟩
    constructor
    · rintro ⟨result, next⟩ stopped
      simp only [opt.fold.local_inductive_loop0_loop1.body] at stopped
      split at stopped
      · rw [bind_eq_ok] at stopped
        obtain ⟨⟨arm, destination⟩, _, stopped⟩ := stopped
        change Std.bind (opt.facts.refine_arm rebuilt defs values term arm) _ = _ at stopped
        rw [bind_eq_ok] at stopped
        obtain ⟨refined, _, stopped⟩ := stopped
        rw [bind_eq_ok] at stopped
        obtain ⟨⟨learned, pending⟩, _, stopped⟩ := stopped
        change Std.bind (index + 1#usize) _ = _ at stopped
        rw [bind_eq_ok] at stopped
        obtain ⟨_, _, stopped⟩ := stopped
        cases Result.ok_injective stopped
      · rename_i complete
        cases Result.ok_injective stopped
        exact ⟨scanned, fun {_ _ _ _} beforeEnd => seen (beforeEnd.trans_le (Nat.le_of_not_gt complete))⟩
    · rintro ⟨result, next, last⟩ advanced
      simp only [opt.fold.local_inductive_loop0_loop1.body] at advanced
      split at advanced
      swap
      · cases Result.ok_injective advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨⟨arm, destination⟩, armAt, advanced⟩ := advanced
      change Std.bind (opt.facts.refine_arm rebuilt defs values term arm) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨refined, found, advanced⟩ := advanced
      rw [fields] at found
      rw [bind_eq_ok] at advanced
      obtain ⟨⟨learned, waiting⟩, queued, advanced⟩ := advanced
      change Std.bind (index + 1#usize) _ = _ at advanced
      rw [bind_eq_ok] at advanced
      obtain ⟨cursor, increment, finished⟩ := advanced
      cases Result.ok_injective finished
      have atArm := vector_index.mp armAt
      have nextAt := add1_ok _ _ increment
      have extend :
          ExecutableScan bits result work next ∧
          (refined.feasible = true → bmem result destination.val = true) := by
        split at queued
        · simp only [lift, bind_ok, bind_eq_ok] at queued
          obtain ⟨⟨inserted, marked⟩, mark, queued⟩ := queued
          change Std.bind (if inserted then opt.util.Stack.push core.marker.CopyU32 work destination
            else ok work) _ = _ at queued
          rw [bind_eq_ok] at queued
          obtain ⟨waiting, wait, rest⟩ := queued
          cases Result.ok_injective rest
          obtain ⟨preserves, present⟩ := mark_executable_row scanned.bounded mark wait
          exact ⟨preserves, fun _ => present⟩
        · rename_i infeasible
          cases Result.ok_injective queued
          exact ⟨.refl scanned.bounded, fun impossible => (infeasible impossible).elim⟩
      refine ⟨scanned.trans extend.1, ?_⟩
      intro position originalArm originalDestination resultRefinement prior located computed feasible
      have earlier : position < index.val + 1 := nextAt ▸ prior
      by_cases same : position = index.val
      · subst position
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atArm.symm.trans located))
        cases Result.ok_injective (found.symm.trans computed)
        exact extend.2 feasible
      · have beforeIndex := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp earlier) same
        exact extend.1.marked (seen beforeIndex located computed feasible)
  refine ⟨finished.1, ?_⟩
  intro index arm destination refined atArm computed feasible
  exact finished.2 (List.getElem?_eq_some_iff.mp atArm).1 atArm computed feasible

private def ClosedExecutableRows (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (values : Slice witness.ValFact) (bits : opt.util.BitSet) (work : Worklist) : Prop :=
  ∀ {row next : Nat}, bmem bits row = true → ¬ pending work row →
    ExecutableEdge f defs values row next → bmem bits next = true

private theorem executable_worklist_closed {f : ssa.SsaFunction}
    {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {before after : opt.util.BitSet} {initial : Worklist}
    (bounded : initial.len.val ≤ initial.items.val.length)
    (root : bmem before 0 = true)
    (closed : ClosedExecutableRows f defs values before initial)
    (run : opt.fold.local_inductive_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs values before initial = ok after) :
    bmem after 0 = true ∧
      ∀ {row next : Nat}, bmem after row = true → ExecutableEdge f defs values row next →
        bmem after next = true := by
  unfold opt.fold.local_inductive_loop0 at run
  refine Extracted.loop_partial _
    (fun (state : opt.util.BitSet × Worklist) =>
      state.2.len.val ≤ state.2.items.val.length ∧
      bmem state.1 0 = true ∧ ClosedExecutableRows f defs values state.1 state.2)
    (fun bits => bmem bits 0 = true ∧ ∀ {row next : Nat}, bmem bits row = true →
      ExecutableEdge f defs values row next → bmem bits next = true)
    ?_ _ ⟨bounded, root, closed⟩ _ run
  rintro ⟨bits, work⟩ ⟨bounded, root, closed⟩
  constructor
  · intro result stopped
    simp only [opt.fold.local_inductive_loop0.body, opt.util.Stack.is_empty, bind_ok] at stopped
    split at stopped
    · rename_i empty
      cases Result.ok_injective stopped
      refine ⟨root, fun {row next} marked edge => closed marked ?_ edge⟩
      have len : work.len = 0#usize := of_decide_eq_true empty
      simp [pending, stackEntries, len]
    · simp only [lift, bind_ok, bind_eq_ok] at stopped
      obtain ⟨⟨row, rest⟩, _, stopped⟩ := stopped
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) f.blocks
        (UScalar.cast .Usize row)) _ = _ at stopped
      simp only [bind_eq_ok] at stopped
      obtain ⟨block, _, ⟨first, queued, term⟩, _, stopped⟩ := stopped
      change Std.bind (opt.ir.term_arms term (alloc.vec.Vec.new _)) _ = _ at stopped
      simp only [bind_eq_ok] at stopped
      obtain ⟨arms, _, ⟨last, output⟩, _, stopped⟩ := stopped
      cases Result.ok_injective stopped
  · rintro ⟨result, output⟩ advanced
    simp only [opt.fold.local_inductive_loop0.body, opt.util.Stack.is_empty, bind_ok] at advanced
    split at advanced
    · cases Result.ok_injective advanced
    · rw [bind_eq_ok] at advanced
      obtain ⟨⟨row, rest⟩, popped, advanced⟩ := advanced
      change Std.bind (lift (UScalar.cast .Usize row)) _ = _ at advanced
      simp only [lift, bind_ok] at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨block, loaded, ⟨first, queued, term⟩, side, advanced⟩ := advanced
      change Std.bind (opt.ir.term_arms term (alloc.vec.Vec.new _)) _ = _ at advanced
      simp only [bind_eq_ok] at advanced
      obtain ⟨arms, enumerated, ⟨last, final⟩, normal, ended⟩ := advanced
      cases Result.ok_injective ended
      obtain ⟨restBound, fromStack⟩ := stack_pop_entries popped
      obtain ⟨sideScan, rfl, markedSide⟩ := executable_side_exits restBound side
      obtain ⟨armScan, markedNormal⟩ := executable_normal_arms sideScan.bounded normal
      have scanned := sideScan.trans armScan
      refine ⟨scanned.bounded, scanned.marked root, ?_⟩
      intro current next found complete edge
      by_cases currentRow : current = row.val
      · subst current
        obtain ⟨_, actual, atRow, step⟩ := edge
        have original : f.blocks.val[row.val]? = some block := by
          simpa only [cast_usize] using vector_index.mp loaded
        cases Option.some.inj (atRow.symm.trans original)
        rcases step with side | normal
        · obtain ⟨opcode, member, target, rfl, exit⟩ := side
          obtain ⟨column, located⟩ := List.mem_iff_getElem?.mp member
          exact armScan.marked (markedSide located exit)
        · obtain ⟨arm, target, observed, refinement, rfl, computed, member, atRef, feasible⟩ := normal
          cases Result.ok_injective (computed.symm.trans enumerated)
          obtain ⟨index, located⟩ := List.mem_iff_getElem?.mp member
          exact markedNormal located atRef feasible
      · have before : bmem bits current = true := by
          by_contra absent
          exact complete (scanned.fresh absent found)
        have notPending : ¬ pending work current := by
          intro waits
          rw [pending, fromStack, List.map_append, List.map_singleton] at waits
          rcases List.mem_append.mp waits with rest | top
          · exact complete (scanned.waiting rest)
          · exact currentRow (List.mem_singleton.mp top)
        exact scanned.marked (closed before notPending edge)

/-- The exact worklist in the extracted local checker marks every row
reachable by its feasible branches and instruction side exits. -/
theorem local_inductive_marks_paths {f : ssa.SsaFunction}
    {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {initial result : opt.util.BitSet} {staging work : opt.util.Stack U32} {fresh : Bool}
    (made : opt.util.BitSet.new f.blocks.len = ok initial)
    (empty : opt.util.Stack.new core.marker.CopyU32 = ok staging)
    (inserted : initial.insert 0#usize = ok (fresh, result))
    (started : opt.util.Stack.push core.marker.CopyU32 staging 0#u32 = ok work)
    {executable : opt.util.BitSet}
    (run : opt.fold.local_inductive_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs values result work = ok executable) :
    ∀ {row : Nat}, Relation.ReflTransGen (ExecutableEdge f defs values) 0 row →
      bmem executable row = true := by
  obtain ⟨zero, same, unmarked⟩ := new_spec f.blocks.len
  cases Result.ok_injective (same.symm.trans made)
  obtain ⟨bits, actual, sets⟩ := insert_spec initial 0#usize
  obtain ⟨_, markedAt⟩ := Prod.mk.inj (Result.ok_injective (inserted.symm.trans actual))
  have marked (row : Nat) : bmem result row = true ↔ row = 0 := by
    rw [markedAt, sets, unmarked, Bool.false_or, decide_eq_true_eq]
    rfl
  have bounded : staging.len.val ≤ staging.items.val.length := by
    cases Result.ok_injective empty
    exact Nat.zero_le _
  obtain ⟨bounded, first⟩ := stack_push_entries bounded started
  have closed : ClosedExecutableRows f defs values result work := by
    intro row next found absent
    have eq := (marked row).mp found
    subst row
    exfalso
    apply absent
    rw [pending, first, List.map_append]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨root, covers⟩ := executable_worklist_closed bounded ((marked 0).mpr rfl) closed run
  intro row history
  induction history with
  | refl => exact root
  | tail _ edge ih => exact covers ih edge

end BeamcProofs.Opt.FullPassSound.Fold
