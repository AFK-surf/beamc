import BeamcProofs.Sim.BeamToSsa.LiftTypeFlow

/-! # The lifter's register-type analysis: the worklist's result is closed

When the worklist of `prune_guard_failures` is empty, every entered block was last visited from its final entry
(`Settled`): from there each instruction's facts follow by the transfer, every failure target, handler and next
block is entered with no more facts than arrive, and a `bif_total` mark is the type test on the facts at the call
(`Visit`). `pruned_solution` states it for the lifter's run. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftTypeFlow

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

/-- A relation between a loop's start and its result, proved backward over the steps. -/
theorem loop_relates {α β : Type} (body : α → Result (ControlFlow α β)) (R : α → β → Prop)
    (onCont : ∀ x x' y, body x = ok (cont x') → R x' y → R x y)
    (onDone : ∀ x y, body x = ok (done y) → R x y) {x : α} {y : β} (run : loop body x = ok y) : R x y :=
  BeamcProofs.Opt.Escape.loop_success body (fun c => ∀ y, R c y → R x y) (fun y => R x y)
    (fun c c' held step y rel => held y (onCont c c' y step rel)) (fun c y held step => held y (onDone c y step))
    x y (fun _ rel => rel) run

theorem usize_sub_val {x y z : Usize} (run : x - y = ok z) : x.val = z.val + y.val := by
  have spec := UScalar.sub_equiv x y
  rw [run] at spec
  exact spec.2.1

/-! ## Rows up to the mark -/

/-- A row without its mark. -/
def bareRow (row : GuardEffect) : GuardEffect := { row with bif_total := false }

def bareRows (rows : alloc.vec.Vec GuardEffect) : List GuardEffect := rows.val.map bareRow

theorem bare_set {rows rows' : alloc.vec.Vec GuardEffect} {slot : Nat} {row : GuardEffect} {total : Bool}
    (rowAt : rows.val[slot]? = some row) (written : rows'.val = rows.val.set slot { row with bif_total := total }) :
    bareRows rows' = bareRows rows := by
  unfold bareRows
  rw [written]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases here : slot = i
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp rowAt).1, rowAt]
    rfl
  · rw [List.getElem?_set_ne here]

/-! ## The rest of a block -/

/-- **The facts `types` before instruction `i` of block `b` lead through the rest of the block**: each instruction
is a `Visit`, up to a terminator or into the next block. -/
inductive Rest (base : FnLift) (input : LiftInput) (unknown : List U16) (rows : List GuardEffect)
    (entries : Entries) (b limit : Nat) : Nat → Slice U16 → Prop where
  | exit {i : Nat} {types : Slice U16} : limit ≤ i →
      (b + 1 < entries.length → Enters entries (b + 1) types.val) →
      Rest base input unknown rows entries b limit i types
  | last {i : Usize} {types types' : Slice U16} : i.val < limit →
      Nonempty (Visit base input unknown rows entries i types types' false) →
      Rest base input unknown rows entries b limit i.val types
  | step {i : Usize} {types types' : Slice U16} : i.val < limit →
      Nonempty (Visit base input unknown rows entries i types types' true) →
      Rest base input unknown rows entries b limit (i.val + 1) types' →
      Rest base input unknown rows entries b limit i.val types

variable {base : FnLift} {input : LiftInput} {unknown : List U16}

/-- A visit holds over later entries and over rows that keep its own. -/
def Visit.later {rows rows' : List GuardEffect} {entries entries' : Entries} {i : Usize}
    {types types' : Slice U16} {falls : Bool}
    (visit : Visit base input unknown rows entries i types types' falls)
    (kept : ∀ slot, i - base.fi.start = ok slot → rows'[slot.val]? = rows[slot.val]?)
    (enters : ∀ b facts, Enters entries b facts → Enters entries' b facts) :
    Visit base input unknown rows' entries' i types types' falls :=
  { slot := visit.slot
    slotIs := visit.slotIs
    row := visit.row
    rowAt := (kept visit.slot visit.slotIs).trans visit.rowAt
    marked := visit.marked
    edges := fun off label member => by
      obtain ⟨target, facts, found, failure, entered⟩ := visit.edges off label member
      exact ⟨target, facts, found, failure, enters _ _ entered⟩
    handler := fun y label isCatch pushed => by
      obtain ⟨target, found, entered⟩ := visit.handler y label isCatch pushed
      exact ⟨target, found, enters _ _ entered⟩
    transfer := visit.transfer
    fallsIs := visit.fallsIs }

theorem Rest.later {rows rows' : List GuardEffect} {entries entries' : Entries} {b limit first : Nat}
    (length : entries'.length = entries.length)
    (kept : ∀ (i slot : Usize), first ≤ i.val → i.val < limit → i - base.fi.start = ok slot →
      rows'[slot.val]? = rows[slot.val]?)
    (enters : ∀ b facts, Enters entries b facts → Enters entries' b facts) {i : Nat} {types : Slice U16}
    (rest : Rest base input unknown rows entries b limit i types) (from' : first ≤ i) :
    Rest base input unknown rows' entries' b limit i types := by
  induction rest with
  | exit past next => exact .exit past fun inside => enters _ _ (next (length ▸ inside))
  | last inside visit =>
    obtain ⟨visit⟩ := visit
    exact .last inside ⟨visit.later (fun slot slotIs => kept _ slot from' inside slotIs) enters⟩
  | step inside visit _ ih =>
    obtain ⟨visit⟩ := visit
    exact .step inside ⟨visit.later (fun slot slotIs => kept _ slot from' inside slotIs) enters⟩ (ih (by omega))

/-! ## One visited block -/

/-- What the visit of a block from instruction `i` on leaves. -/
structure BlockLeft (base : FnLift) (input : LiftInput) (unknown : List U16) (b limit : Nat)
    (state after : FnLift) (entries entries' : Entries) (work work' : List Usize) (types : Slice U16) (i : Nat)
    (falls : Bool) : Prop where
  frame : EffsOnly base after
  grows : Grows entries entries' work work'
  bare : bareRows after.effs = bareRows state.effs
  kept : ∀ (j slot : Usize), j.val < i ∨ limit ≤ j.val → j - base.fi.start = ok slot →
    after.effs.val[slot.val]? = state.effs.val[slot.val]?
  rest : falls = true → Rest base input unknown after.effs.val entries' b limit i types

theorem block_loop {b : Usize} {facts : Slice U16} {limit : Usize}
    (limitAt : base.bend.val[b.val]? = some limit) {cursor : BlockTypeCursor} {out : BlockTypeResult}
    (run : loop (blockTypesBody input b facts) cursor = ok out) (frame : EffsOnly base cursor.1)
    (success : out.1 = .Ok ()) :
    BlockLeft base input facts.val b.val limit.val cursor.1 out.2.1 cursor.2.1.val out.2.2.1.val
      cursor.2.2.1.val out.2.2.2.val cursor.2.2.2.1.slice cursor.2.2.2.2.1.val cursor.2.2.2.2.2 := by
  refine loop_relates (blockTypesBody input b facts) (fun cursor out => EffsOnly base cursor.1 → out.1 = .Ok () →
    BlockLeft base input facts.val b.val limit.val cursor.1 out.2.1 cursor.2.1.val out.2.2.1.val
      cursor.2.2.1.val out.2.2.2.val cursor.2.2.2.1.slice cursor.2.2.2.2.1.val cursor.2.2.2.2.2)
    ?_ ?_ run frame success
  · rintro ⟨state, entries, work, types, i, falls⟩ next out step later frame success
    simp only [blockTypesBody, FnLift.propagate_types_loop.body] at step
    obtain ⟨bound, readBound, step⟩ := (bind_eq_ok _ _ _).mp step
    have boundIs : bound = limit := by
      have at' := vec_read readBound
      have stateIs : state = { base with effs := state.effs } := frame
      rw [stateIs] at at'
      exact Option.some.inj (at'.symm.trans limitAt)
    subst boundIs
    cases falls with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_self] at step
      cases Result.ok_injective step
    | true =>
      by_cases inside : i < bound
      · simp only [ite_eq_left inside, ite_true, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
        obtain ⟨⟨status, state1, moved, entries1, work1⟩, transfer, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        | Ok falls' =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue falls')) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨i', succ, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have next : i'.val = i.val + 1 := LiftF0Rows.usize_add_val succ
          have below : i.val < bound.val := inside
          have only1 : EffsOnly base state1 := EffsOnly.trans frame (instruction_type_frame transfer)
          have left := later only1 success
          obtain ⟨grows, ⟨slot, row, total, slotIs, rowAt, written⟩, ⟨visit⟩⟩ := instruction_visit frame transfer
          dsimp only at left ⊢
          refine ⟨left.frame, grows.trans left.grows, left.bare.trans (bare_set rowAt written), ?_, fun _ => ?_⟩
          · intro j slot' outside slot'Is
            rw [left.kept j slot' (by omega) slot'Is, written]
            refine List.getElem?_set_ne fun same => ?_
            have hi := usize_sub_val slotIs
            have hj := usize_sub_val slot'Is
            omega
          · have visit' := visit.later (rows' := out.2.1.effs.val) (entries' := out.2.2.1.val)
              (fun slot' slot'Is => left.kept i slot' (by omega) slot'Is)
              (fun _ _ entered => entered.grows left.grows)
            cases falls' with
            | false => exact .last below ⟨visit'⟩
            | true =>
              refine .step below ⟨visit'⟩ ?_
              rw [← next]
              exact left.rest rfl
      · simp only [ite_eq_right inside, ite_true] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · cases Result.ok_injective step
  · rintro ⟨state, entries, work, types, i, falls⟩ out step frame success
    simp only [blockTypesBody, FnLift.propagate_types_loop.body] at step
    obtain ⟨bound, readBound, step⟩ := (bind_eq_ok _ _ _).mp step
    have boundIs : bound = limit := by
      have at' := vec_read readBound
      have stateIs : state = { base with effs := state.effs } := frame
      rw [stateIs] at at'
      exact Option.some.inj (at'.symm.trans limitAt)
    subst boundIs
    cases falls with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_self] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨frame, Grows.refl _ _, rfl, fun _ _ _ _ => rfl, fun off => by cases off⟩
    | true =>
      by_cases inside : i < bound
      · simp only [ite_eq_left inside, ite_true, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
        obtain ⟨⟨status, _, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
          subst out
          cases success
        | Ok falls' =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue falls')) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · simp only [ite_eq_right inside, ite_true] at step
        obtain ⟨nextBlock, succ, step⟩ := (bind_eq_ok _ _ _).mp step
        have next : nextBlock.val = b.val + 1 := LiftF0Rows.usize_add_val succ
        have past : bound.val ≤ i.val := Nat.le_of_not_lt inside
        split at step
        · obtain ⟨⟨entry, back⟩, slot, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨entry', work1⟩, merged, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          obtain ⟨atEntry, written⟩ := slice_mut slot
          obtain ⟨grows, enters⟩ := merge_grows merged atEntry
          rw [← written] at grows enters
          refine ⟨frame, grows, rfl, fun _ _ _ _ => rfl, fun _ => .exit past fun _ => ?_⟩
          have derefIs : (alloc.vec.Vec.deref types).val = types.slice.val := by
            change _ = types.val
            simp [alloc.vec.Vec.deref]
          rw [next, derefIs] at enters
          exact enters
        · rename_i outside
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          refine ⟨frame, Grows.refl _ _, rfl, fun _ _ _ _ => rfl, fun _ => .exit past fun insideNext => ?_⟩
          refine absurd ?_ outside
          change nextBlock.val < _
          rw [next]
          simpa [Slice.len] using insideNext

/-- **One visited block**: its rest holds from its first instruction with the entry it was visited with. -/
theorem block_visit {state after : FnLift} {b : Usize} {facts : Slice U16} {entries entries' : GuardEntries}
    {work work' : GuardQueue} {limit : Usize} (limitAt : base.bend.val[b.val]? = some limit)
    (frame : EffsOnly base state)
    (run : FnLift.propagate_types state input b facts entries work = ok (.Ok (), after, entries', work')) :
    ∃ t first, entries.val[b.val]? = some (some t) ∧ base.bstart.val[b.val]? = some first ∧
      BlockLeft base input facts.val b.val limit.val state after entries.val entries'.val work.val work'.val
        t.slice first.val true := by
  unfold FnLift.propagate_types at run
  obtain ⟨entry, readEntry, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨entry1, asRef, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨t, unwrapped, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨copy, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨first, readFirst, run⟩ := (bind_eq_ok _ _ _).mp run
  have entryIs : entry = some t := by
    have same : entry1 = entry := by
      simp only [core.option.Option.as_ref] at asRef
      exact (Result.ok_injective asRef).symm
    subst same
    cases entry1 with
    | none => simp [core.option.Option.unwrap] at unwrapped
    | some held =>
      simp only [core.option.Option.unwrap, Result.ofOption] at unwrapped
      exact congrArg some (Result.ok_injective unwrapped)
  have copyIs : copy = t := by
    unfold alloc.vec.CloneVec.clone at cloned
    obtain ⟨slice, sliceCloned, cloned⟩ := (bind_eq_ok _ _ _).mp cloned
    obtain rfl := Result.ok_injective cloned
    unfold Slice.clone at sliceCloned
    obtain ⟨list, listCloned, sliceCloned⟩ := (bind_eq_ok _ _ _).mp sliceCloned
    obtain rfl := Result.ok_injective sliceCloned
    have spec := List.clone_spec (clone := core.clone.CloneU16.clone) (l := t.slice.val) (fun _ _ => rfl)
    rw [listCloned] at spec
    have listIs : list.val = t.slice.val := ((WP.spec_ok list).mp spec).1
    apply alloc.vec.Vec.ext
    change (Slice.from _ _).val = t.slice.val
    simp [listIs]
  rw [copyIs] at run
  have firstAt := vec_read readFirst
  have stateIs : state = { base with effs := state.effs } := frame
  rw [stateIs] at firstAt
  unfold FnLift.propagate_types_loop at run
  change loop (blockTypesBody input b facts) (state, entries, work, t, first, true) = _ at run
  exact ⟨t, first, by rw [slice_read readEntry, entryIs], firstAt, block_loop limitAt run frame rfl⟩

/-! ## The worklist -/

/-- Every block ends before the next ones start. -/
def BlocksOrdered (base : FnLift) : Prop :=
  (∀ (b : Nat) (first : Usize), base.bstart.val[b]? = some first → ∃ limit, base.bend.val[b]? = some limit) ∧
  ∀ (b b' : Nat) (limit first : Usize), b < b' → base.bend.val[b]? = some limit →
    base.bstart.val[b']? = some first → limit.val ≤ first.val

/-- Block `b`'s rest holds from its entry `t`. -/
def Settled (base : FnLift) (input : LiftInput) (unknown : List U16) (rows : List GuardEffect) (entries : Entries)
    (b : Nat) (t : alloc.vec.Vec U16) : Prop :=
  ∃ first limit, base.bstart.val[b]? = some first ∧ base.bend.val[b]? = some limit ∧
    Rest base input unknown rows entries b limit.val first.val t.slice

/-- What pruning leaves: rows with their marks, before the marked rows lose their edges, and the entries. -/
structure Solution (base : FnLift) (input : LiftInput) (unknown : List U16) (start : Entries)
    (rows : alloc.vec.Vec GuardEffect) (entries : Entries) : Prop where
  bare : bareRows rows = bareRows base.effs
  length : entries.length = start.length
  started : ∀ b facts, Enters start b facts → Enters entries b facts
  settled : ∀ (b : Nat) (t : alloc.vec.Vec U16), entries[b]? = some (some t) →
    Settled base input unknown rows.val entries b t

/-- The rows after pruning: a marked row has no edge and does not raise. -/
def erasedRow (row : GuardEffect) : GuardEffect :=
  if row.bif_total then { row with edges := alloc.vec.Vec.new U32, raises := false } else row

theorem erase_loop {state : FnLift} {out}
    (run : FnLift.prune_guard_failures_loop1_loop0 state 0#usize = ok out) :
    ∃ after, out = pruneFields after ∧ EffsOnly state after ∧
      after.effs.val = state.effs.val.map erasedRow := by
  unfold FnLift.prune_guard_failures_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : FnLift × Usize) => EffsOnly state c.1 ∧ c.1.effs.val.length = state.effs.val.length ∧
      ∀ j : Nat, c.1.effs.val[j]? =
        if j < c.2.val then state.effs.val[j]?.map erasedRow else state.effs.val[j]?)
    (fun out => ∃ after, out = pruneFields after ∧ EffsOnly state after ∧
      after.effs.val = state.effs.val.map erasedRow) ?_ ?_ _ _ ⟨EffsOnly.refl _, rfl, fun j => by simp⟩ run
  · rintro ⟨prior, i⟩ next ⟨frame, length, rows⟩ step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨row, back⟩, slot, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨edges, raises⟩, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i', succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have next : i'.val = i.val + 1 := LiftF0Rows.usize_add_val succ
      obtain ⟨atRow, written⟩ := vec_mut slot
      have inside : i.val < prior.effs.val.length := (List.getElem?_eq_some_iff.mp atRow).1
      have erasedIs : { row with edges := edges, raises := raises } = erasedRow row := by
        unfold erasedRow
        split at erased
        · rename_i total
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective erased)
          rw [if_pos total]
        · rename_i total
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective erased)
          rw [if_neg total]
      dsimp only at frame length rows ⊢
      refine ⟨EffsOnly.trans frame rfl, by rw [written, List.length_set]; exact length, fun j => ?_⟩
      rw [written, erasedIs, next]
      have here := rows i.val
      rw [if_neg (Nat.lt_irrefl _), atRow] at here
      by_cases same : i.val = j
      · subst same
        rw [List.getElem?_set_self inside, if_pos (by omega), ← here]
        rfl
      · rw [List.getElem?_set_ne same, rows j]
        by_cases before : j < i.val
        · rw [if_pos before, if_pos (by omega)]
        · rw [if_neg before, if_neg (by omega)]
    · cases Result.ok_injective step
  · rintro ⟨prior, i⟩ final ⟨frame, length, rows⟩ step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i finished
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨prior, rfl, frame, List.ext_getElem? fun j => ?_⟩
      have past : prior.effs.val.length ≤ i.val := by
        simpa [alloc.vec.Vec.len] using finished
      dsimp only at length rows
      rw [rows j, List.getElem?_map]
      by_cases before : j < i.val
      · rw [if_pos before]
      · rw [if_neg before, List.getElem?_eq_none (by omega)]
        rfl

/-- The worklist invariant: every entered block is queued or settled. -/
structure Working (base : FnLift) (input : LiftInput) (unknown : List U16) (start : Entries) (state : FnLift)
    (entries : Entries) (work : List Usize) (wi : Nat) : Prop where
  frame : EffsOnly base state
  bare : bareRows state.effs = bareRows base.effs
  length : entries.length = start.length
  started : ∀ b facts, Enters start b facts → Enters entries b facts
  blocks : ∀ (b : Nat) (t : alloc.vec.Vec U16), entries[b]? = some (some t) →
    (∃ (j : Nat) (u : Usize), wi ≤ j ∧ work[j]? = some u ∧ u.val = b) ∨
      Settled base input unknown state.effs.val entries b t

/-- One visit keeps the invariant. -/
theorem Working.visit (ordered : BlocksOrdered base) {start : Entries} {state after : FnLift} {facts : Slice U16}
    {entries entries' : GuardEntries} {work work' : GuardQueue} {wi : Nat} {c : Usize}
    (working : Working base input facts.val start state entries.val work.val wi) (current : work.val[wi]? = some c)
    (run : FnLift.propagate_types state input c facts entries work = ok (.Ok (), after, entries', work')) :
    Working base input facts.val start after entries'.val work'.val (wi + 1) := by
  have firstRead : ∃ first, base.bstart.val[c.val]? = some first := by
    have run' := run
    unfold FnLift.propagate_types at run'
    obtain ⟨_, _, run'⟩ := (bind_eq_ok _ _ _).mp run'
    obtain ⟨_, _, run'⟩ := (bind_eq_ok _ _ _).mp run'
    obtain ⟨_, _, run'⟩ := (bind_eq_ok _ _ _).mp run'
    obtain ⟨_, _, run'⟩ := (bind_eq_ok _ _ _).mp run'
    obtain ⟨first, readFirst, _⟩ := (bind_eq_ok _ _ _).mp run'
    have firstAt := vec_read readFirst
    have stateIs : state = { base with effs := state.effs } := working.frame
    rw [stateIs] at firstAt
    exact ⟨first, firstAt⟩
  obtain ⟨_, firstAt'⟩ := firstRead
  obtain ⟨limit, limitAt⟩ := ordered.1 _ _ firstAt'
  obtain ⟨t, first, entryAt, firstAt, left⟩ := block_visit limitAt working.frame run
  have rests := left.rest rfl
  have length := left.grows.1
  obtain ⟨more, workIs, back⟩ : ∃ more, work'.val = work.val ++ more ∧
      ∀ (b : Nat) (t : alloc.vec.Vec U16), entries'.val[b]? = some (some t) →
        entries.val[b]? = some (some t) ∨ ∃ u ∈ more, u.val = b := by
    obtain ⟨-, more, workIs, back, -⟩ := left.grows
    exact ⟨more, workIs, back⟩
  have inside : wi < work.val.length := (List.getElem?_eq_some_iff.mp current).1
  refine ⟨left.frame, left.bare.trans working.bare, length.symm.trans working.length,
    fun b facts entered => (working.started b facts entered).grows left.grows, fun b now nowAt => ?_⟩
  rcases back b now nowAt with old | ⟨u, member, same⟩
  · by_cases here : c.val = b
    · subst here
      rw [entryAt] at old
      obtain rfl := Option.some.inj (Option.some.inj old)
      exact .inr ⟨first, limit, firstAt, limitAt, rests⟩
    · rcases working.blocks b now old with ⟨j, u, from', at', same⟩ | ⟨first', limit', first'At, limit'At, rest⟩
      · refine .inl ⟨j, u, ?_, ?_, same⟩
        · rcases Nat.eq_or_lt_of_le from' with rfl | later
          · rw [current] at at'
            obtain rfl := Option.some.inj at'
            exact absurd same here
          · exact later
        · rw [workIs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]
          exact at'
      · refine .inr ⟨first', limit', first'At, limit'At, rest.later (first := first'.val) length.symm ?_
          (fun _ _ entered => entered.grows left.grows) (Nat.le_refl _)⟩
        intro i slot from' below slotIs
        refine left.kept i slot ?_ slotIs
        rcases Nat.lt_or_gt_of_ne here with before | after
        · exact .inr ((ordered.2 _ _ _ _ before limitAt first'At).trans from')
        · exact .inl (Nat.lt_of_lt_of_le below (ordered.2 _ _ _ _ after limit'At firstAt))
  · obtain ⟨k, insideMore, rfl⟩ := List.getElem_of_mem member
    refine .inl ⟨work.val.length + k, more[k], by omega, ?_, same⟩
    rw [workIs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem insideMore

/-- The worklist loop ends in a solution. -/
theorem worklist_solution (ordered : BlocksOrdered base) {facts : alloc.vec.Vec U16}
    {start : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {after : FnLift}
    (working : Working base input facts.val start.val base start.val work.val 0)
    (run : loop (guardWorkBody input facts) (base, start, work, 0#usize) = ok (.Ok (), after)) :
    EffsOnly base after ∧ ∃ rows entries, Solution base input facts.val start.val rows entries ∧
      after.effs.val = rows.val.map erasedRow := by
  have factsIs : (alloc.vec.Vec.deref facts).val = facts.val := by simp [alloc.vec.Vec.deref]
  refine (BeamcProofs.Opt.Escape.loop_success _
    (fun (c : GuardWorkCursor) =>
      Working base input facts.val start.val c.1 c.2.1.val c.2.2.1.val c.2.2.2.val)
    (fun (out : GuardWorkResult) => out.1 = .Ok () → EffsOnly base out.2 ∧
      ∃ rows entries, Solution base input facts.val start.val rows entries ∧
        out.2.effs.val = rows.val.map erasedRow)
    ?_ ?_ _ _ working run) rfl
  · rintro ⟨state, entries, work, wi⟩ next working step
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨c, readBlock, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨wi', succ, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at step
      obtain ⟨⟨status, _, _, _⟩, visit, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have next : wi'.val = wi.val + 1 := LiftF0Rows.usize_add_val succ
        have working' : Working base input (alloc.vec.Vec.deref facts).val start.val state entries.slice.val
            work.val wi.val := by
          rw [factsIs]
          exact working
        have kept := working'.visit ordered (vec_read readBlock) visit
        rw [factsIs, ← next] at kept
        exact kept
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨state, entries, work, wi⟩ final working step success
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst final
        cases success
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        cases Result.ok_injective step
    · rename_i finished
      obtain ⟨_, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨after, rfl, frame, rowsIs⟩ := erase_loop erased
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      dsimp only at working
      refine ⟨EffsOnly.trans working.frame frame, state.effs, entries.val,
        ⟨working.bare, working.length, working.started, ?_⟩, rowsIs⟩
      intro b t entryAt
      rcases working.blocks b t entryAt with ⟨j, u, from', at', -⟩ | settled
      · have inside : j < work.val.length := (List.getElem?_eq_some_iff.mp at').1
        have length : ¬ wi.val < work.val.length := by simpa [alloc.vec.Vec.len] using finished
        omega
      · exact settled

/-! ## The whole run -/

/-- The scan stops at the first row with an operand type, or at the end when there is none. -/
theorem guard_scan {state : FnLift} {out} (run : FnLift.prune_guard_failures_loop0 state 0#usize = ok out) :
    ∃ g : Usize, out = pruneScanFields state g ∧
      (g.val = state.effs.val.length → ∀ row ∈ state.effs.val, row.bif_type = none) := by
  unfold FnLift.prune_guard_failures_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (g : Usize) => ∀ (j : Nat) (row : GuardEffect), j < g.val → state.effs.val[j]? = some row →
      row.bif_type = none)
    (fun out => ∃ g : Usize, out = pruneScanFields state g ∧
      (g.val = state.effs.val.length → ∀ row ∈ state.effs.val, row.bif_type = none))
    ?_ ?_ _ _ (fun j _ before => absurd before (by simp)) run
  · intro g next scanned step
    simp only [FnLift.prune_guard_failures_loop0.body] at step
    split at step
    · obtain ⟨row, readRow, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · rename_i isNone
        obtain ⟨g', succ, step⟩ := (bind_eq_ok _ _ _).mp step
        have grown : g'.val = g.val + 1 := LiftF0Rows.usize_add_val succ
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro j other before at'
        by_cases here : j = g.val
        · subst here
          rw [vec_read readRow] at at'
          obtain rfl := Option.some.inj at'
          cases kind : row.bif_type with
          | none => rfl
          | some _ => simp [kind, core.option.Option.is_none] at isNone
        · exact scanned j other (by omega) at'
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · intro g out scanned step
    have whole : g.val = state.effs.val.length → ∀ row ∈ state.effs.val, row.bif_type = none := by
      intro full row member
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
      exact scanned j _ (by omega) (List.getElem?_eq_getElem inside)
    simp only [FnLift.prune_guard_failures_loop0.body] at step
    split at step
    · obtain ⟨row, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · exact ⟨g, (ControlFlow.done.inj (Result.ok_injective step)).symm, whole⟩
    · exact ⟨g, (ControlFlow.done.inj (Result.ok_injective step)).symm, whole⟩

theorem filled {α : Type} {inst : core.clone.Clone α} {x : α} {n : Usize} {v : alloc.vec.Vec α}
    (copy : inst.clone x = ok x) (run : alloc.vec.from_elem_global inst x n = ok v) :
    v.val = List.replicate n.val x := by
  have spec := alloc.vec.from_elem_global_spec inst x n copy
  rw [run] at spec
  exact ((WP.spec_ok v).mp spec).1

/-- The function's entry: the block of the label right after `func_info`. -/
def EntryBlock (base : FnLift) (input : LiftInput) (block : Usize) : Prop :=
  ∃ index ins arg label, base.fi.info_idx + 1#usize = ok index ∧ input.m.code.val[index.val]? = some ins ∧
    ins.args.val[0]? = some arg ∧ BeamcCore.Lift.ssa.lift.uval arg = ok label ∧
    FnLift.block_of_label base input (UScalar.cast .U32 label) index = ok (.Ok block)

/-- **The analysis's result.** Without a typed call nothing changes. Otherwise block 0 and the function's entry
block are entered with no facts, every entered block is settled, and pruning erases the edges of marked rows. -/
theorem pruned_solution {after : FnLift} (ordered : BlocksOrdered base)
    (run : FnLift.prune_guard_failures base input = ok (.Ok (), after)) :
    (after = base ∧ ∀ row ∈ base.effs.val, row.bif_type = none) ∨
    ∃ (unknown : List U16) (start : Entries) (rows : alloc.vec.Vec GuardEffect) (entries : Entries)
        (entry : Usize), EffsOnly base after ∧ (∀ x ∈ unknown, x = 0#u16) ∧
      start.length = base.bstart.val.length ∧ Enters start 0 unknown ∧ EntryBlock base input entry ∧
      Enters start entry.val unknown ∧ Solution base input unknown start rows entries ∧
      after.effs.val = rows.val.map erasedRow := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨out, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl, whole⟩ := guard_scan scanned
  change (if g = base.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), base) else _) = _ at run
  split at run
  · rename_i full
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    exact .inl ⟨rfl, whole (by rw [full]; simp [alloc.vec.Vec.len])⟩
  · simp only [lift, bind_ok] at run
    obtain ⟨total, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨unknown, unknownRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨empty, emptyRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨index, indexRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ins, readIns, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨arg, readArg, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, labelRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨status, found, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨first, back0⟩, slot0, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨first', work0⟩, merged0, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨second, back1⟩, slot1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨second', work1⟩, merged1, run⟩ := (bind_eq_ok _ _ _).mp run
      change loop (guardWorkBody input unknown) (base, back1 second', work1, 0#usize) = _ at run
      have facts : (alloc.vec.Vec.deref unknown).val = unknown.val := by simp [alloc.vec.Vec.deref]
      have emptyIs : empty.val = List.replicate base.bstart.len.val none := filled rfl emptyRun
      obtain ⟨at0, written0⟩ := vec_mut slot0
      obtain ⟨grows0, enters0⟩ := merge_grows merged0 at0
      rw [← written0] at grows0 enters0
      obtain ⟨at1, written1⟩ := vec_mut slot1
      obtain ⟨grows1, enters1⟩ := merge_grows merged1 at1
      rw [← written1] at grows1 enters1
      rw [facts] at enters0 enters1
      have grows := grows0.trans grows1
      have length := grows.1
      have working : Working base input unknown.val (back1 second').val base (back1 second').val work1.val 0 := by
        refine ⟨EffsOnly.refl _, rfl, rfl, fun _ _ entered => entered, fun b t entered => .inl ?_⟩
        obtain ⟨-, more, workIs, back, -⟩ := grows
        rcases back b t entered with old | ⟨u, member, same⟩
        · rw [emptyIs, List.getElem?_replicate] at old
          split at old
          · cases Option.some.inj old
          · cases old
        · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
          refine ⟨j, more[j], Nat.zero_le _, ?_, same⟩
          rw [workIs]
          have none' : (alloc.vec.Vec.new Usize).val = [] := rfl
          rw [none', List.nil_append]
          exact List.getElem?_eq_getElem inside
      obtain ⟨frame, rows, entries, solution, rowsIs⟩ := worklist_solution ordered working run
      refine .inr ⟨unknown.val, (back1 second').val, rows, entries, block, frame, ?_, ?_, ?_,
        ⟨index, ins, arg, label, indexRun, vec_read readIns, ?_, labelRun, found⟩, enters1, solution, rowsIs⟩
      · intro x member
        rw [filled (inst := core.clone.CloneU16) rfl unknownRun] at member
        exact List.eq_of_mem_replicate member
      · rw [← length, emptyIs, List.length_replicate]
        simp [alloc.vec.Vec.len]
      · simpa using enters0.grows grows1
      · simpa using vec_read readArg

end BeamcProofs.Sim.BeamToSsa.LiftTypeFlow
