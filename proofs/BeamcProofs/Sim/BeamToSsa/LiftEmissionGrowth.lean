import BeamcProofs.Sim.BeamToSsa.LiftFrame

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every existing row keeps its parameters and can only gain instructions
at its end. Its terminator may change. Rows added later have no parameters. -/
def RowsGrow (before after : List ssa.SsaBlock) : Prop :=
  (∀ (i : Nat) row, before[i]? = some row → ∃ next, after[i]? = some next ∧
    next.params = row.params ∧ row.instrs.val <+: next.instrs.val) ∧
  ∀ (i : Nat) row, before[i]? = none → after[i]? = some row → row.params.val = []

theorem RowsGrow.refl (rows : List ssa.SsaBlock) : RowsGrow rows rows :=
  ⟨fun _ row found => ⟨row, found, rfl, List.prefix_rfl⟩, fun _ _ absent found => nomatch absent.symm.trans found⟩

theorem RowsGrow.trans {first second third : List ssa.SsaBlock} (left : RowsGrow first second)
    (right : RowsGrow second third) : RowsGrow first third := by
  refine ⟨fun i row found => ?_, fun i row absent found => ?_⟩
  · obtain ⟨middle, atMiddle, params, body⟩ := left.1 i row found
    obtain ⟨last, atLast, lastParams, lastBody⟩ := right.1 i middle atMiddle
    exact ⟨last, atLast, lastParams.trans params, body.trans lastBody⟩
  · cases atMiddle : second[i]? with
    | none => exact right.2 i row atMiddle found
    | some middle =>
      obtain ⟨last, atLast, lastParams, _⟩ := right.1 i middle atMiddle
      obtain rfl := Option.some.inj (atLast.symm.trans found)
      rw [lastParams]
      exact left.2 i middle absent atMiddle

private theorem RowsGrow.set {rows : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock}
    (found : rows[i]? = some row) (params : next.params = row.params) (body : row.instrs.val <+: next.instrs.val) :
    RowsGrow rows (rows.set i next) := by
  refine ⟨fun j old atOld => ?_, fun j _ absent found => ?_⟩
  · by_cases same : i = j
    · subst j
      obtain rfl := Option.some.inj (found.symm.trans atOld)
      exact ⟨next, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, params, body⟩
    · exact ⟨old, (List.getElem?_set_ne same).trans atOld, rfl, List.prefix_rfl⟩
  · have outside := List.getElem?_eq_none_iff.mp absent
    rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_set]; exact outside)] at found
    cases found

private theorem RowsGrow.append (rows : List ssa.SsaBlock) (fresh : ssa.SsaBlock) (empty : fresh.params.val = []) :
    RowsGrow rows (rows ++ [fresh]) := by
  refine ⟨fun _ row found => ⟨row, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1).trans found,
    rfl, List.prefix_rfl⟩, fun i row absent found => ?_⟩
  have outside := List.getElem?_eq_none_iff.mp absent
  rw [List.getElem?_append_right outside] at found
  rcases h : i - rows.length with _ | n
  · rw [h] at found
    obtain rfl := Option.some.inj found
    exact empty
  · rw [h] at found
    cases found

/-- The number of SSA values allocated so far. -/
abbrev count (state : FnLift) : Nat := state.val_types.val.length

/-- The number of SSA rows created so far. -/
abbrev rows (state : FnLift) : Nat := state.blocks.val.length

/-- Rows of `origin` other than its open row are never written again and the
cursor never returns to them. Once the row count reaches the width of a
block number, fresh numbers may wrap, so nothing is claimed. -/
def Frozen (origin : FnLift) (blocks : List ssa.SsaBlock) (cur : Option U32) : Prop :=
  2 ^ 32 ≤ blocks.length ∨ ∀ c : U32, c.val < origin.blocks.val.length → origin.cur ≠ some c →
    cur ≠ some c ∧ blocks[c.val]? = origin.blocks.val[c.val]?

/-- Live register names are below the allocation count or below a floor
fixed when the walk starts, such as the numbers of the block parameters. -/
def Names (floor values : Nat) (regs : List (Option ssa.ValId)) : Prop :=
  ∀ (i : Nat) id, regs[i]? = some (some id) → id.val < max floor values

private def KeepsFields (floor : Nat) (origin : FnLift) (lay : ssa.lift.Layout) (values : Nat)
    (blocks : List ssa.SsaBlock) (regs : List (Option ssa.ValId)) (params : alloc.vec.Vec (alloc.vec.Vec U32))
    (numbers : alloc.vec.Vec U32) (cur : Option U32) (types : List ssa.ValType) (lits : List ssa.LitNode) : Prop :=
  lay = origin.lay ∧ count origin ≤ values ∧ RowsGrow origin.blocks.val blocks ∧
    (Names floor values regs ∧ regs.length = origin.regs.val.length) ∧
    params = origin.param_regs ∧ numbers = origin.ssa_of ∧ Frozen origin blocks cur ∧
    origin.val_types.val <+: types ∧ origin.new_lits.val <+: lits

/-- The emitter's monotone part. Changing the handler stack preserves it
directly. The block parameter registers and block numbers stay fixed, the
cursor moves only to the open row or to fresh rows, and the value types and
the function's literal nodes only grow at their ends (`new_val`, `push_lit`). -/
def Keeps (floor : Nat) (origin state : FnLift) : Prop :=
  KeepsFields floor origin state.lay (count state) state.blocks.val state.regs.val state.param_regs state.ssa_of
    state.cur state.val_types.val state.new_lits.val

theorem Keeps.names {floor : Nat} {origin state : FnLift} (held : Keeps floor origin state) :
    Names floor (count state) state.regs.val := held.2.2.2.1.1

/-- Emission keeps the number of BEAM register slots. -/
theorem Keeps.width {floor : Nat} {origin state : FnLift} (held : Keeps floor origin state) :
    state.regs.val.length = origin.regs.val.length := held.2.2.2.1.2

theorem Keeps.frame {floor : Nat} {origin state : FnLift} (held : Keeps floor origin state) :
    state.param_regs = origin.param_regs ∧ state.ssa_of = origin.ssa_of := ⟨held.2.2.2.2.1, held.2.2.2.2.2.1⟩

theorem Keeps.frozen {floor : Nat} {origin state : FnLift} (held : Keeps floor origin state) :
    Frozen origin state.blocks.val state.cur := held.2.2.2.2.2.2.1

theorem Keeps.types {floor : Nat} {origin state : FnLift} (held : Keeps floor origin state) :
    origin.val_types.val <+: state.val_types.val := held.2.2.2.2.2.2.2.1

theorem Keeps.lits {floor : Nat} {origin state : FnLift} (held : Keeps floor origin state) :
    origin.new_lits.val <+: state.new_lits.val := held.2.2.2.2.2.2.2.2

theorem RowsGrow.length_le {before after : List ssa.SsaBlock} (grown : RowsGrow before after) :
    before.length ≤ after.length := by
  rcases before.length.eq_zero_or_pos with empty | inside
  · omega
  · obtain ⟨_, found, _⟩ := grown.1 (before.length - 1) _ (List.getElem?_eq_getElem (by omega))
    have := (List.getElem?_eq_some_iff.mp found).1
    omega

/-- Every successful result of a production action has the property. -/
def Post (action : Result α) (property : α → Prop) : Prop := ∀ value, action = ok value → property value

theorem post_mono {action : Result α} {first second : α → Prop} (run : Post action first)
    (weaken : ∀ value, first value → second value) : Post action second :=
  fun value done => weaken value (run value done)

theorem post_bind {first : Result α} {next : α → Result β} {middle : α → Prop} {property : β → Prop}
    (run : Post first middle) (rest : ∀ value, middle value → Post (next value) property) :
    Post (Std.bind first next) property := by
  intro out done
  obtain ⟨value, step, done⟩ := (bind_eq_ok _ _ _).mp done
  exact rest value (run value step) out done

theorem post_pure {first : Result α} {next : α → Result β} {property : β → Prop}
    (rest : ∀ value, Post (next value) property) : Post (Std.bind first next) property := by
  intro out done
  obtain ⟨value, _, done⟩ := (bind_eq_ok _ _ _).mp done
  exact rest value out done

private theorem post_lift {value : α} {next : α → Result β} {property : β → Prop}
    (rest : Post (next value) property) : Post (Std.bind (lift value) next) property := by
  simpa only [lift, bind_ok] using rest

theorem post_ok {value : α} {property : α → Prop} (holds : property value) : Post (ok value) property := by
  intro out done
  obtain rfl := Result.ok_injective done
  exact holds

private theorem post_fail {error : Error} {property : α → Prop} : Post (fail error) property :=
  fun _ done => (fail_not_ok done).elim

theorem post_ite {condition : Prop} [Decidable condition] {yes no : Result α} {property : α → Prop}
    (whenTrue : condition → Post yes property) (whenFalse : ¬condition → Post no property) :
    Post (if condition then yes else no) property := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using whenTrue h
  · simpa only [ite_eq_right h] using whenFalse h

private theorem post_dite {condition : Prop} [Decidable condition] {yes : condition → Result α}
    {no : ¬condition → Result α} {property : α → Prop}
    (whenTrue : ∀ h, Post (yes h) property) (whenFalse : ∀ h, Post (no h) property) :
    Post (dite condition yes no) property := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

private theorem post_transport {i j : ι} {cast : j = i} {action : Result α} {property : α → Prop}
    (holds : Post action property) :
    Post (Eq.ndrec_symm (motive := fun _ => Result α) action cast) property := by
  cases cast
  exact holds

private theorem post_branch {E : Type} {result : core.result.Result α E}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β} {property : β → Prop}
    (continues : ∀ value, result = .Ok value → Post (next (.Continue value)) property)
    (breaks : ∀ error, result = .Err error → Post (next (.Break (.Err error))) property) :
    Post (Std.bind (core.result.Result.Insts.CoreOpsTry.branch result) next) property := by
  cases result with
  | Ok value =>
    change Post (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) next) property
    rw [bind_ok]
    exact continues value rfl
  | Err error =>
    change Post (Std.bind (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err error))) next) property
    rw [bind_ok]
    exact breaks error rfl

private theorem post_residual {error : core.result.Result Never CompileError}
    {next : core.result.Result α CompileError → Result β} {property : β → Prop}
    (rest : ∀ failure, Post (next (.Err failure)) property) :
    Post (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame CompileError) error) next) property := by
  rcases error with impossible | failure
  · cases impossible
  · simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using rest failure

def flow (continues : α → Prop) (finishes : β → Prop) : ControlFlow α β → Prop
  | .cont next => continues next
  | .done out => finishes out

theorem post_loop {α β : Type} {body : α → Result (ControlFlow α β)} {invariant : α → Prop} {property : β → Prop}
    {start : α} (initial : invariant start) (step : ∀ a, invariant a → Post (body a) (flow invariant property)) :
    Post (loop body start) property := by
  intro out done
  exact BeamcProofs.Opt.Escape.loop_success body invariant property
    (fun a _ held edge => step a held _ edge) (fun a _ held edge => step a held _ edge) start out initial done

section Fields

variable {floor : Nat} {origin state : FnLift}

/-- Reading back an updated register finds the new entry or an old one. -/
theorem updated_entry {regs : alloc.vec.Vec (Option ssa.ValId)} {i : Usize} {entry : Option ssa.ValId} {j : Nat}
    {id : ssa.ValId} (bound : (regs.set i entry).val[j]? = some (some id)) :
    entry = some id ∨ regs.val[j]? = some (some id) := by
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at bound
  split at bound
  · split at bound
    · exact .inl (Option.some.inj bound)
    · cases bound
  · exact .inr bound

private theorem Names.set {values : Nat} {regs : alloc.vec.Vec (Option ssa.ValId)} {i : Usize} {id : ssa.ValId}
    (names : Names floor values regs.val) (named : id.val < max floor values) :
    Names floor values (regs.set i (some id)).val := by
  intro j other bound
  rcases updated_entry bound with fresh | old
  · obtain rfl := Option.some.inj fresh
    exact named
  · exact names j other old

private theorem Names.clear {values : Nat} {regs : alloc.vec.Vec (Option ssa.ValId)} {i : Usize}
    (names : Names floor values regs.val) : Names floor values (regs.set i none).val :=
  fun j other bound => names j other ((updated_entry bound).resolve_left nofun)

theorem keeps_regs {regs : alloc.vec.Vec (Option ssa.ValId)} (held : Keeps floor origin state)
    (width : regs.val.length = state.regs.val.length)
    (names : Names floor (count state) regs.val) : Keeps floor origin { state with regs } :=
  ⟨held.1, held.2.1, held.2.2.1, ⟨names, width.trans held.width⟩, held.2.2.2.2⟩

/-- Writing a register slot keeps the number of slots. -/
theorem write_register_width {regs : Slice (Option ssa.ValId)} {r : U32} {v : ssa.ValId}
    {out : Slice (Option ssa.ValId)} (run : ssa.lift.write_register regs r v = ok out) :
    out.val.length = regs.val.length := by
  simp only [ssa.lift.write_register, lift, bind_ok] at run
  unfold Slice.update at run
  split at run
  · simp at run
  · rw [← Result.ok_injective run]
    simp only [Slice.from_val, List.length_set]

/-- A step that keeps every frozen row and moves the cursor only to rows
that were not frozen keeps the frozen part. -/
theorem frozen_of {blocks : List ssa.SsaBlock} {current : Option U32}
    (held : Keeps floor origin state) (len : state.blocks.val.length ≤ blocks.length)
    (step : 2 ^ 32 ≤ state.blocks.val.length ∨ ∀ c : U32, c.val < origin.blocks.val.length →
      state.cur ≠ some c → current ≠ some c ∧ blocks[c.val]? = state.blocks.val[c.val]?) :
    Frozen origin blocks current := by
  rcases held.frozen with full | kept
  · exact .inl (by omega)
  rcases step with full | step
  · exact .inl (by omega)
  refine .inr fun c inside opened => ?_
  obtain ⟨away, same⟩ := kept c inside opened
  obtain ⟨moved, rows⟩ := step c inside away
  exact ⟨moved, rows.trans same⟩

theorem keeps_close {blocks : alloc.vec.Vec ssa.SsaBlock} {current : Option U32}
    (held : Keeps floor origin state) (rows : RowsGrow state.blocks.val blocks.val)
    (step : 2 ^ 32 ≤ state.blocks.val.length ∨ ∀ c : U32, c.val < origin.blocks.val.length →
      state.cur ≠ some c → current ≠ some c ∧ blocks.val[c.val]? = state.blocks.val[c.val]?) :
    Keeps floor origin { state with blocks, cur := current } :=
  ⟨held.1, held.2.1, held.2.2.1.trans rows, held.2.2.2.1, held.2.2.2.2.1, held.2.2.2.2.2.1,
    frozen_of held rows.length_le step, held.types, held.lits⟩

/-- A terminator closes the open row and leaves the others. -/
theorem keeps_finish {blocks : alloc.vec.Vec ssa.SsaBlock} {current : Option U32}
    (held : Keeps floor origin state) (rows : RowsGrow state.blocks.val blocks.val)
    (kept : ∀ c : U32, state.cur ≠ some c → blocks.val[c.val]? = state.blocks.val[c.val]?)
    (closed : current = none) :
    Keeps floor origin { state with blocks, cur := current } :=
  keeps_close held rows (.inr fun c _ away => ⟨by rw [closed]; exact nofun, kept c away⟩)

/-- A branch closes the open row and continues in a fresh one. -/
theorem keeps_finish_fresh {blocks : alloc.vec.Vec ssa.SsaBlock} {current : Option U32} {next : U32}
    (held : Keeps floor origin state) (grown : RowsGrow state.blocks.val blocks.val)
    (kept : ∀ c : U32, state.cur ≠ some c → blocks.val[c.val]? = state.blocks.val[c.val]?)
    (opened : current = some next)
    (fresh : 2 ^ 32 ≤ rows state ∨ rows origin ≤ next.val) :
    Keeps floor origin { state with blocks, cur := current } := by
  refine keeps_close held grown ?_
  simp only [rows] at fresh
  rcases fresh with full | fresh
  · exact .inl full
  refine .inr fun c inside away => ⟨fun same => ?_, kept c away⟩
  rw [opened] at same
  have := congrArg UScalar.val (Option.some.inj same)
  omega

/-- The cursor moves to a fresh row. -/
theorem keeps_cur {next : U32} (held : Keeps floor origin state)
    (fresh : 2 ^ 32 ≤ rows state ∨ rows origin ≤ next.val) :
    Keeps floor origin { state with cur := some next } :=
  keeps_finish_fresh (blocks := state.blocks) (current := some next) held (.refl _) (fun _ _ => rfl) rfl fresh

theorem keeps_row {i : Usize} {row next : ssa.SsaBlock} (held : Keeps floor origin state)
    (found : state.blocks.val[i.val]? = some row) (params : next.params = row.params)
    (body : row.instrs.val <+: next.instrs.val)
    (away : 2 ^ 32 ≤ state.blocks.val.length ∨ ∀ c : U32, c.val < origin.blocks.val.length →
      state.cur ≠ some c → i.val ≠ c.val) :
    Keeps floor origin { state with blocks := state.blocks.set i next } := by
  have grown : RowsGrow state.blocks.val (state.blocks.set i next).val := by
    rw [alloc.vec.Vec.set_val_eq]; exact .set found params body
  refine keeps_close (current := state.cur) held grown ?_
  rcases away with full | away
  · exact .inl full
  refine .inr fun c inside open' => ⟨open', ?_⟩
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (away c inside open')]

/-- A fresh row is never frozen. -/
theorem fresh_away {t : U32}
    (fresh : 2 ^ 32 ≤ rows state ∨ rows origin ≤ t.val) :
    2 ^ 32 ≤ state.blocks.val.length ∨ ∀ c : U32, c.val < origin.blocks.val.length →
      state.cur ≠ some c → (UScalar.cast .Usize t).val ≠ c.val := by
  simp only [rows] at fresh
  rcases fresh with full | fresh
  · exact .inl full
  refine .inr fun c inside _ => ?_
  rw [BeamcProofs.Ssa.cast_usize]
  omega

/-- The open row is never frozen. -/
theorem open_away {i : Usize} {c : U32} (held : Keeps floor origin state) (opened : state.cur = some c)
    (index : i.val = c.val) :
    2 ^ 32 ≤ state.blocks.val.length ∨ ∀ k : U32, k.val < origin.blocks.val.length →
      state.cur ≠ some k → i.val ≠ k.val := by
  refine .inr fun k _ away same => away ?_
  rw [opened, show c = k from UScalar.eq_of_val_eq (index.symm.trans same)]

theorem keeps_term_fresh {t : U32} {row : ssa.SsaBlock} {term : ssa.SsaTerm}
    (held : Keeps floor origin state)
    (found : state.blocks.val[(UScalar.cast .Usize t).val]? = some row)
    (fresh : 2 ^ 32 ≤ rows state ∨ rows origin ≤ t.val) :
    Keeps floor origin { state with blocks := state.blocks.set (UScalar.cast .Usize t) { row with term } } :=
  keeps_row held found rfl List.prefix_rfl (fresh_away fresh)

end Fields

def NamesIn (floor values : Nat) (ids : List ssa.ValId) : Prop := ∀ id ∈ ids, id.val < max floor values

theorem NamesIn.mono {floor first second : Nat} {ids : List ssa.ValId} (held : NamesIn floor first ids)
    (grows : first ≤ second) : NamesIn floor second ids := by
  intro id member
  have := held id member
  omega

private theorem push_named {floor values : Nat} {ids : alloc.vec.Vec ssa.ValId} {id : ssa.ValId}
    (held : NamesIn floor values ids.val) (named : id.val < max floor values) :
    Post (alloc.vec.Vec.push ids id) (fun out => NamesIn floor values out.val) := by
  intro out run other member
  rw [BeamcProofs.Ssa.push_ok _ _ _ run] at member
  rcases List.mem_append.mp member with earlier | last
  · exact held other earlier
  · obtain rfl := List.mem_singleton.mp last
    exact named

private theorem index_named {floor values : Nat} {ids : Slice ssa.ValId} {i : Usize}
    (held : NamesIn floor values ids.val) :
    Post (Slice.index_usize ids i) (fun id => id.val < max floor values) := by
  intro id run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
  exact held _ (List.getElem_mem inside)

theorem index_mut_post {α : Type} (items : alloc.vec.Vec α) (i : Usize) :
    Post (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) items i)
      (fun out => items.val[i.val]? = some out.1 ∧ out.2 = items.set i) := by
  rintro ⟨item, put⟩ run
  obtain ⟨inside, read, stored⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ run
  exact ⟨by rw [List.getElem?_eq_getElem inside, read], stored⟩

/-- TRIM shifts the Y bank in place: the register count stays. -/
theorem lift_stack_loop_width {i n ny y : U32} {v out : alloc.vec.Vec (Option ssa.ValId)}
    (run : FnLift.lift_stack_loop i v n ny y = ok out) : out.val.length = v.val.length := by
  unfold FnLift.lift_stack_loop at run
  refine post_loop (invariant := fun cursor => cursor.1.val.length = v.val.length)
    (property := fun out => out.val.length = v.val.length) rfl ?_ _ run
  rintro ⟨regs, y⟩ width
  change regs.val.length = v.val.length at width
  change Post (FnLift.lift_stack_loop.body i n ny regs y) _
  unfold FnLift.lift_stack_loop.body
  refine post_ite (fun _ => ?_) (fun _ => post_ok width)
  simp only [lift, bind_ok]
  refine post_pure fun _ => post_pure fun _ => post_bind (index_mut_post _ _) ?_
  rintro ⟨_, put⟩ ⟨_, rfl⟩
  refine post_pure fun _ => post_ok ?_
  change (regs.set _ _).val.length = _
  rw [alloc.vec.Vec.set_val_eq, List.length_set]
  exact width

/-- A terminator grows the rows, keeps their number, writes only the open row
and clears the cursor. -/
private theorem terminate_post (blocks : Slice ssa.SsaBlock) (current : Option U32) (term : ssa.SsaTerm) :
    Post (ssa.lift.terminate_block blocks current term)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) := by
  rintro ⟨out, next⟩ run
  cases current with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨.refl _, rfl, fun _ _ => rfl, rfl⟩
  | some c =>
    by_cases inside : c.val < blocks.val.length
    · obtain ⟨actual, done, rows⟩ := BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec blocks c term inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      refine ⟨?_, by simp [rows], fun k away => ?_, rfl⟩
      · change RowsGrow blocks.val actual.val
        rw [rows]
        exact .set (List.getElem?_eq_getElem inside) rfl List.prefix_rfl
      · change actual.val[k.val]? = _
        rw [rows, List.getElem?_set_ne]
        intro same
        exact away (congrArg some (UScalar.eq_of_val_eq same))
    · simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact (inside bound).elim

namespace Finish

theorem terminate_block (blocks : Slice ssa.SsaBlock) (current : Option U32) (term : ssa.SsaTerm) :
    Post (ssa.lift.terminate_block blocks current term)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) :=
  terminate_post _ _ _

theorem finish_tail_call (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) :
    Post (ssa.lift.finish_tail_call blocks current target args)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) :=
  post_pure fun _ => terminate_post _ _ _

theorem finish_return (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId) :
    Post (ssa.lift.finish_return blocks current value)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) :=
  post_pure fun _ => terminate_post _ _ _

theorem finish_raise (blocks : Slice ssa.SsaBlock) (current : Option U32) (cls : U64) (reason : ssa.ValId) :
    Post (ssa.lift.finish_raise blocks current cls reason)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) :=
  terminate_post _ _ _

theorem finish_jump (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    Post (ssa.lift.finish_jump blocks current target args)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) :=
  terminate_post _ _ _

theorem finish_branch (blocks : Slice ssa.SsaBlock) (current : Option U32) (cond : ssa.ValId)
    (next failure : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) :
    Post (ssa.lift.finish_branch blocks current cond next failure args)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = some next) :=
  post_bind (terminate_post _ _ _) fun _ grown => post_ok ⟨grown.1, grown.2.1, grown.2.2.1, rfl⟩

theorem finish_switch (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    Post (ssa.lift.finish_switch blocks current value kind cases target args)
      (fun out => RowsGrow blocks.val out.1.val ∧ out.1.val.length = blocks.val.length ∧
        (∀ c : U32, current ≠ some c → out.1.val[c.val]? = blocks.val[c.val]?) ∧ out.2 = none) :=
  terminate_post _ _ _

end Finish

open Lean Meta Elab Tactic in
private partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

section Automation

open Lean Meta Elab Tactic Command

/-- Reduce the projections of the tuples returned by extracted functions. -/
private def tidy (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appFn!.appArg!
    if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then return .done e.appArg!.appArg!
    if e.isAppOfArity ``count 1 && e.appArg!.isAppOf ``FnLift.mk then
      let some field := (getStructureFields (← getEnv) ``FnLift).idxOf? `val_types | return .done e
      let values := e.appArg!.getAppArgs[field]!
      if values.isAppOfArity ``FnLift.val_types 1 then return .done (mkApp e.appFn! values.appArg!)
    if e.isAppOfArity ``rows 1 && e.appArg!.isAppOf ``FnLift.mk then
      let some field := (getStructureFields (← getEnv) ``FnLift).idxOf? `blocks | return .done e
      let blocks := e.appArg!.getAppArgs[field]!
      if blocks.isAppOfArity ``FnLift.blocks 1 then return .done (mkApp e.appFn! blocks.appArg!)
    return .done e)

private def lastState : MetaM (Expr × Expr × Expr) := do
  let found ← (← getLCtx).foldlM (init := none) fun found decl => do
    let type := (← instantiateMVars decl.type).consumeMData
    return if type.isAppOfArity ``Keeps 3 then some (type.getArg! 0, type.getArg! 1, type.getArg! 2) else found
  let some result := found | throwError "no emitter state in scope"
  return result

private partial def stateIn (type value : Expr) : MetaM (Option Expr) := do
  if type.isConstOf ``FnLift then return some value
  if type.isAppOfArity ``Prod 2 then
    if let some state ← stateIn type.appFn!.appArg! (← mkAppM ``Prod.fst #[value]) then return some state
    return ← stateIn type.appArg! (← mkAppM ``Prod.snd #[value])
  return none

private partial def conjuncts (floor origin last state type value : Expr) : MetaM (List Expr) := do
  let named (id : Expr) : MetaM Expr := do
    mkAppM ``LT.lt #[← mkAppM ``UScalar.val #[id], ← mkAppM ``max #[floor, mkApp (mkConst ``count) state]]
  if type.isConstOf ``FnLift then
    return [mkApp3 (mkConst ``Keeps) floor origin value,
      ← mkAppM ``LE.le #[mkApp (mkConst ``count) last, mkApp (mkConst ``count) value],
      ← mkAppM ``LE.le #[mkApp (mkConst ``rows) last, mkApp (mkConst ``rows) value]]
  if type.isAppOfArity ``Prod 2 then
    return (← conjuncts floor origin last state type.appFn!.appArg! (← mkAppM ``Prod.fst #[value])) ++
      (← conjuncts floor origin last state type.appArg! (← mkAppM ``Prod.snd #[value]))
  if type.isConstOf ``ssa.ValId then return [← named value]
  if type.isAppOf ``core.result.Result && type.getAppArgs[0]!.isConstOf ``ssa.ValId then
    return [← withLocalDeclD `id type.getAppArgs[0]! fun id => do
      let success ← mkAppOptM ``core.result.Result.Ok #[none, type.getAppArgs[1]!, id]
      mkForallFVars #[id] (← mkArrow (← mkEq value success) (← named id))]
  return []

/-- The postcondition read off a production result type. Each state is
monotone from `origin` and each returned SSA name is allocated. -/
private partial def outputFacts (floor origin last type : Expr) : MetaM (Option Expr) := do
  if type.isAppOfArity ``ControlFlow 2 then
    let some continues ← outputFacts floor origin last type.appFn!.appArg! | return none
    let some finishes ← outputFacts floor origin last type.appArg! | return none
    return some (← mkAppM ``flow #[continues, finishes])
  withLocalDeclD `out type fun value => do
    let some state ← stateIn type value | return none
    let parts ← conjuncts floor origin last state type value
    let body ← parts.dropLast.foldrM (fun part rest => mkAppM ``And #[part, rest]) parts.getLast!
    return some (← mkLambdaFVars #[value] body)

private partial def noteParts (goal : MVarId) (proof type : Expr) : MetaM MVarId := goal.withContext do
  let type ← tidy type
  if type.isAppOfArity ``And 2 then
    let goal ← noteParts goal (← mkAppM ``And.left #[proof]) type.appFn!.appArg!
    return ← goal.withContext do noteParts goal (← mkAppM ``And.right #[proof]) type.appArg!
  return (← goal.note `held proof type).2

private def openFlow (type : Expr) : MetaM Expr := do
  if type.headBeta.isAppOf ``flow then whnfCore (← unfoldDefinition type.headBeta) else return type

/-- Introduce an output with its postcondition, split into named parts. -/
private def introduce (goal : MVarId) : MetaM (List MVarId) := do
  let (value, goal) ← goal.intro1
  let outputs ← goal.withContext do
    if (← whnfR (← value.getType)).isAppOf ``ControlFlow then
      return (← goal.cases value).toList.map fun sub => (sub.mvarId, sub.fields[0]!.fvarId!)
    return [(goal, value)]
  outputs.mapM fun (goal, value) => do
    let goal ← splitProducts goal value
    let (facts, goal) ← goal.intro1
    goal.withContext do
      (← noteParts goal (mkFVar facts) (← openFlow (← instantiateMVars (← facts.getType)))).tryClear facts

private partial def proveFact (goal : MVarId) : TacticM Unit := goal.withContext do
  let type ← tidy (← openFlow (← instantiateMVars (← goal.getType)))
  let goal ← goal.replaceTargetDefEq type
  if type.isAppOfArity ``And 2 then
    (← goal.apply (mkConst ``And.intro)).forM proveFact
    return
  if type.isAppOfArity ``Keeps 3 then
    let state := type.appArg!
    let field (index : Name) : MetaM Expr := do
      let some position := (getStructureFields (← getEnv) ``FnLift).idxOf? index | throwError "missing field {index}"
      return state.getAppArgs[position]!
    let base ← if state.isAppOf ``FnLift.mk then pure (← field `val_types).appArg! else pure state
    let some held := (← getLCtx).decls.toList.reduceOption.find? fun decl =>
        decl.type.isAppOfArity ``Keeps 3 && decl.type.appArg! == base
      | throwError "no earlier fact for {base}"
    let unchanged (projection : Name) (index : Name) : MetaM Bool := do
      unless state.isAppOf ``FnLift.mk do return true
      return (← field index) == mkApp (mkConst projection) base
    unless (← unchanged ``FnLift.param_regs `param_regs) && (← unchanged ``FnLift.ssa_of `ssa_of) &&
        (← unchanged ``FnLift.new_lits `new_lits) do
      throwError "emitter changed a block frame field or the literal list outside push_lit: {state}"
    if (← unchanged ``FnLift.regs `regs) && (← unchanged ``FnLift.blocks `blocks) &&
        (← unchanged ``FnLift.cur `cur) then
      goal.assign held.toExpr
      return
    setGoals [goal]
    if ← unchanged ``FnLift.regs `regs then
      evalTactic (← `(tactic| first
        | exact keeps_finish (by assumption) (by assumption) (by assumption) (by assumption)
        | exact keeps_finish_fresh (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
        | exact keeps_term_fresh (by assumption) (by assumption) (by omega)
        | exact keeps_cur (by assumption) (by omega)))
    else
      evalTactic (← `(tactic| (
        refine keeps_regs (by assumption) (by first
          | rfl
          | (simp only [alloc.vec.Vec.set_val_eq, List.length_set]; done)
          | (simp only [alloc.vec.Vec.set_val_eq, List.length_set] at *; omega)
          | assumption) ?_
        repeat first
          | refine Names.set ?_ (by omega)
          | refine Names.clear ?_
          | exact Keeps.names (by assumption)
          | assumption)))
  else if type.isAppOf ``NamesIn then
    setGoals [goal]
    evalTactic (← `(tactic| first
      | exact NamesIn.mono (by assumption) (by omega)
      | (rw [BeamcProofs.Ssa.deref_val]; exact NamesIn.mono (by assumption) (by omega))
      | exact fun _ member => nomatch member))
  else if type.isAppOf ``Names then
    setGoals [goal]
    evalTactic (← `(tactic| exact Keeps.names (by assumption)))
  else
    setGoals [goal]
    evalTactic (← `(tactic| first
      | assumption
      | omega
      | (simp only [rows, alloc.vec.Vec.set_val_eq, List.length_set] at *; omega)
      | (simp only [rows, alloc.vec.Vec.val] at *; omega)
      | (intro id same; cases same; first | done | omega)))
  unless (← getUnsolvedGoals).isEmpty do throwError "unproved emission fact: {type}"

private def operationProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | return none
  let env ← getEnv
  let lemmaName := if (``FnLift).isPrefixOf operation then
      `BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.Worker ++ operation.replacePrefix ``FnLift .anonymous
    else `BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.Finish ++ .mkSimple operation.getString!
  unless env.contains lemmaName do return none
  return some (mkAppN (mkConst lemmaName) action.getAppArgs)

/-- Instantiate a worker theorem and discharge its state hypotheses. -/
private def useOperation (proof : Expr) : TacticM Expr := do
  let (hypotheses, _, _) ← forallMetaTelescope (← inferType proof)
  let applied := mkAppN proof hypotheses
  if hypotheses.size > 0 then
    let (floor, origin, _) ← lastState
    discard <| isDefEq hypotheses[0]! floor
    discard <| isDefEq hypotheses[1]! origin
    hypotheses.forM fun hypothesis => do
      unless (← hypothesis.mvarId!.isAssigned) || !(← isProp (← inferType hypothesis)) do
        proveFact hypothesis.mvarId!
  instantiateMVars applied

/-- Sequence a proved operation before the rest of the current body. -/
private def bindWith (goal : MVarId) (proof : Expr) : MetaM MVarId := goal.withContext do
  let rule ← mkConstWithFreshMVarLevels ``post_bind
  let (args, _, conclusion) ← forallMetaTelescope (← inferType rule)
  unless ← isDefEq conclusion (← goal.getType) do throwError "the body is not a bind"
  let run := args[args.size - 2]!
  unless ← isDefEq (← inferType run) (← inferType proof) do throwError "mismatched operation {proof}"
  run.mvarId!.assign proof
  let rest ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType args.back!))
  args.back!.mvarId!.assign rest
  goal.assign (← instantiateMVars (mkAppN rule args))
  return rest.mvarId!

private def noteSuccess (goal : MVarId) (value equation : FVarId) : MetaM MVarId := goal.withContext do
  let some (_, result, outcome) := (← instantiateMVars (← equation.getType)).eq? | return goal
  unless outcome.isAppOf ``core.result.Result.Ok do return goal
  (← getLCtx).foldlM (init := goal) fun goal decl => do
    let .forallE _ _ (.forallE _ premise _ _) _ := decl.type | return goal
    let some (_, left, _) := premise.eq? | return goal
    unless left == result do return goal
    let proof := mkApp2 decl.toExpr (mkFVar value) (mkFVar equation)
    return (← goal.note `held proof (← tidy (← inferType proof))).2

private partial def growthStep (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOfArity ``Post 3 do throwError "expected an emission postcondition"
  let property := target.appArg!
  let written := target.appFn!.appArg!.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  let change (action : Expr) : MetaM MVarId :=
    goal.replaceTargetDefEq (mkApp2 target.appFn!.appFn! action property)
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    return [← splitProducts (← change action) action.getAppArgs.back!.fvarId!]
  if action.isAppOf ``Aeneas.Std.uncurry then
    let args := action.getAppArgs
    let pair ← if args.back!.isAppOf ``Prod.mk then pure args.back! else unfoldDefinition args.back!
    return [← change (← whnfCore (← unfoldDefinition (mkAppN action.getAppFn (args.set! (args.size - 1) pair))))]
  if let some matcher := action.getAppFn.constName? then
    if (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome then
      let info ← getConstInfo matcher
      let some value := info.value? | throwError "missing production opcode matcher"
      let expanded := mkAppN
        (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
      return [← change (← whnfCore expanded)]
  if action.isAppOf ``dite then
    return ← (← goal.apply (← mkConstWithFreshMVarLevels ``post_dite)).mapM fun b => return (← b.intro1).2
  if action.isAppOf ``ite then
    return ← (← goal.apply (← mkConstWithFreshMVarLevels ``post_ite)).mapM fun b => return (← b.intro1).2
  if action.isAppOf ``Eq.ndrec_symm then
    let goals ← goal.apply (← mkConstWithFreshMVarLevels ``post_transport)
    return ← goals.filterM fun g => return !(← g.assumptionCore)
  if action.isAppOf ``Result.ok then
    (← goal.apply (← mkConstWithFreshMVarLevels ``post_ok)).forM proveFact
    return []
  if action.isAppOf ``Result.fail then
    return ← goal.apply (← mkConstWithFreshMVarLevels ``post_fail)
  if action.isAppOf ``Aeneas.Std.loop then
    let (floor, origin, last) ← lastState
    let some invariant ← outputFacts floor origin last (← inferType action.appArg!) | throwError "stateless loop"
    let rule ← mkAppOptM ``post_loop
      #[none, none, action.appFn!.appArg!, invariant, property, action.appArg!]
    let [initial, step] ← (← change action).apply rule | throwError "unexpected loop rule"
    proveFact initial
    return ← introduce step
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    let body ← change action
    if first.isAppOf ``Aeneas.Std.lift then
      return ← body.apply (← mkConstWithFreshMVarLevels ``post_lift)
    if first.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      let goals ← body.apply (← mkConstWithFreshMVarLevels ``post_branch)
      return ← goals.mapM fun g => do
        let (value, g) ← g.intro1
        let (equation, g) ← g.intro1
        noteSuccess g value equation
    if first.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual then
      return ← (← body.apply (← mkConstWithFreshMVarLevels ``post_residual)).mapM fun g =>
        return (← g.intro1).2
    if first.isAppOf ``alloc.vec.Vec.index_mut then
      let sub ← bindWith body (← mkAppM ``index_mut_post #[first.appFn!.appArg!, first.appArg!])
      let [sub] ← introduce sub | throwError "unexpected update output"
      return ← sub.withContext do
        let update := (← getLCtx).decls.toList.reduceOption.find? fun decl =>
          match decl.type.eq? with
          | some (_, left, right) => left.isFVar && right.isAppOf ``alloc.vec.Vec.set
          | none => false
        let some decl := update | throwError "missing update equation"
        return [← subst sub decl.fvarId]
    if let some sub ← namedVector first body then return sub
    if let some proof ← operationProof first then
      return ← introduce (← bindWith body (← useOperation proof))
    let (floor, origin, last) ← lastState
    let outType := (← inferType first).appArg!
    if let some middle ← outputFacts floor origin last outType then
      let goals ← body.apply (← mkAppOptM ``post_bind
        #[none, none, first, action.appArg!, middle, property])
      let [run, rest] := goals | throwError "unexpected nested bind"
      return run :: (← introduce rest)
    let [sub] ← body.apply (← mkConstWithFreshMVarLevels ``post_pure) | throwError "unexpected pure step"
    let (value, sub) ← sub.intro1
    return [← splitProducts sub value]
  if let some proof ← operationProof action then
    let run ← useOperation proof
    let [sub] ← (← change action).apply (← mkAppOptM ``post_mono
      #[none, action, (← inferType run).appArg!, property, run]) | throwError "unexpected tail rule"
    (← introduce sub).forM proveFact
    return []
  setGoals [← change action]
  evalTactic (← `(tactic| split))
  getGoals
where
  /-- Track the destination vectors that a later loop writes to registers. -/
  namedVector (first : Expr) (body : MVarId) : TacticM (Option (List MVarId)) := body.withContext do
    let pushes := first.isAppOfArity ``alloc.vec.Vec.push 3
    unless pushes || first.isAppOfArity ``Slice.index_usize 3 do return none
    let items := first.appFn!.appArg!
    unless (← (← getLCtx).decls.toList.reduceOption.anyM fun decl => do
      unless decl.type.isAppOf ``NamesIn do return false
      return decl.type.appArg!.find? (· == items) |>.isSome) do return none
    let (floor, _, last) ← lastState
    let values := mkApp (mkConst ``count) last
    let held ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``NamesIn
      #[floor, values, ← mkAppM (if pushes then ``alloc.vec.Vec.val else ``Slice.val) #[items]])
    proveFact held.mvarId!
    if pushes then
      let id := first.appArg!
      let named ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt
        #[← mkAppM ``UScalar.val #[id], ← mkAppM ``max #[floor, values]])
      proveFact named.mvarId!
      return some (← introduce (← bindWith body (← mkAppM ``push_named #[← instantiateMVars held, ← instantiateMVars named])))
    let proof ← mkAppOptM ``index_named #[none, none, none, first.appArg!, ← instantiateMVars held]
    return some (← introduce (← bindWith body proof))

private partial def growthAll (goals : List MVarId) : TacticM Unit := do
  match goals with
  | [] => setGoals []
  | goal :: rest => growthAll ((← growthStep goal) ++ rest)

private def unfoldOperation (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target := (← goal.getType).headBeta
  let action := target.appFn!.appArg!
  let some value ← delta? action | throwError "cannot unfold {action}"
  goal.replaceTargetDefEq (mkApp2 target.appFn!.appFn! value.headBeta target.appArg!)

scoped elab "growth" : tactic => do growthAll [← unfoldOperation (← getMainGoal)]

/-- State and prove the monotone postcondition of each named emitter. The
statement comes from the extracted result type and the proof follows its body. -/
scoped elab "emission_growth " operations:ident+ : command => liftTermElabM do
  operations.forM fun syntaxName => do
    let operation := ``FnLift ++ syntaxName.getId
    let statement ← forallTelescope (← getConstInfo operation).type fun args result => do
      let some self ← args.findM? fun arg => return (← inferType arg).isConstOf ``FnLift | throwError "no state"
      withLocalDecl `floor .implicit (mkConst ``Nat) fun floor =>
        withLocalDecl `origin .implicit (mkConst ``FnLift) fun origin =>
          withLocalDeclD `held (mkApp3 (mkConst ``Keeps) floor origin self) fun held => do
            let some property ← outputFacts floor origin self result.appArg! | throwError "stateless {operation}"
            mkForallFVars (args ++ #[floor, origin, held]) (← mkAppM ``Post #[mkAppN (mkConst operation) args, property])
    let proof ← Term.withSynthesize <| withRef syntaxName do
      Term.elabTermEnsuringType (← `(by intros; growth)) statement
    addDecl <| .thmDecl {
      «name» := `BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.Worker ++ syntaxName.getId
      levelParams := [], type := statement, value := ← instantiateMVars proof }

/-- Appending to a row and allocating a name are the two primitive growth steps. -/
private theorem emit_row {floor : Nat} {origin self : FnLift} (held : Keeps floor origin self) {i : Usize}
    {row : ssa.SsaBlock} (found : self.blocks.val[i.val]? = some row) (ins : ssa.SsaInstr)
    (away : 2 ^ 32 ≤ self.blocks.val.length ∨ ∀ c : U32, c.val < origin.blocks.val.length →
      self.cur ≠ some c → i.val ≠ c.val) :
    Post (alloc.vec.Vec.push row.instrs ins) (fun body =>
      Keeps floor origin { self with blocks := self.blocks.set i { row with instrs := body } } ∧
        rows self ≤ rows { self with blocks := self.blocks.set i { row with instrs := body } }) := by
  intro body push
  exact ⟨keeps_row held found rfl ⟨[ins], (BeamcProofs.Ssa.push_ok _ _ _ push).symm⟩ away,
    by simp [rows, alloc.vec.Vec.set_val_eq]⟩

namespace Worker

theorem emit (self : FnLift) (ins : ssa.SsaInstr) {floor : Nat} {origin : FnLift} (held : Keeps floor origin self) :
    Post (FnLift.emit self ins)
      (fun out => Keeps floor origin out ∧ count self ≤ count out ∧ rows self ≤ rows out) := by
  unfold FnLift.emit
  split
  · exact post_ok ⟨held, le_refl _, le_refl _⟩
  · rename_i c opened
    simp only [lift, bind_ok]
    refine post_bind (index_mut_post _ _) ?_
    rintro ⟨row, put⟩ ⟨found, rfl⟩
    refine post_bind (emit_row held found ins (open_away held opened ?_)) fun _ grown =>
      post_ok ⟨grown.1, le_refl _, grown.2⟩
    exact BeamcProofs.Ssa.cast_usize _

theorem emit_in (self : FnLift) (b : U32) (ins : ssa.SsaInstr) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (fresh : 2 ^ 32 ≤ rows self ∨ rows origin ≤ b.val) :
    Post (FnLift.emit_in self b ins) (fun out => Keeps floor origin out ∧ count self ≤ count out ∧
      rows self ≤ rows out) := by
  unfold FnLift.emit_in
  simp only [lift, bind_ok]
  refine post_bind (index_mut_post _ _) ?_
  rintro ⟨row, put⟩ ⟨found, rfl⟩
  exact post_bind (emit_row held found ins (fresh_away fresh)) fun _ grown =>
    post_ok ⟨grown.1, le_refl _, grown.2⟩

theorem new_val (self : FnLift) (ty : ssa.ValType) {floor : Nat} {origin : FnLift} (held : Keeps floor origin self) :
    Post (FnLift.new_val self ty) (fun out => out.1.val < max floor (count out.2) ∧
      Keeps floor origin out.2 ∧ count self ≤ count out.2 ∧ rows self ≤ rows out.2) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have size := congrArg List.length (BeamcProofs.Ssa.push_ok _ _ _ pushed)
  rw [List.length_append, List.length_singleton] at size
  change types.val.length = count self + 1 at size
  have offset := UScalar.sub_equiv (alloc.vec.Vec.len types) 1#usize
  rw [minusOne] at offset
  have total := offset.2.1
  change types.val.length = last.val + 1 at total
  have number : (UScalar.cast .U32 last).val ≤ last.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  change (UScalar.cast .U32 last).val < max floor types.val.length ∧ _ ∧ count self ≤ types.val.length ∧
    rows self ≤ rows self
  have pushedTypes := BeamcProofs.Ssa.push_ok _ _ _ pushed
  obtain ⟨lay, values, rows, ⟨names, width⟩, params, numbers, frozen, types', lits⟩ := held
  refine ⟨by omega, ⟨lay, ?_, rows, ⟨fun i id bound => ?_, width⟩, params, numbers, frozen,
    types'.trans (by rw [pushedTypes]; exact List.prefix_append _ _), lits⟩, by omega, le_refl _⟩
  · change count origin ≤ types.val.length
    omega
  · have below := names i id bound
    change id.val < max floor types.val.length
    omega

/-- Pushing a literal node only appends to the function's literal list. -/
theorem push_lit (self : FnLift) (n : ssa.LitNode) {floor : Nat} {origin : FnLift} (held : Keeps floor origin self) :
    Post (FnLift.push_lit self n)
      (fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2 ∧ rows self ≤ rows out.2) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.push_lit at run
  obtain ⟨lits, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have appended := BeamcProofs.Ssa.push_ok _ _ _ pushed
  obtain ⟨lay, values, rows, names, params, numbers, frozen, types, lits'⟩ := held
  exact ⟨⟨lay, values, rows, names, params, numbers, frozen, types,
    lits'.trans (by rw [appended]; exact List.prefix_append _ _)⟩, le_refl _, le_refl _⟩

/-- A fresh row number is at least the origin's row count unless the rows
already fill the block number width. -/
theorem new_block (self : FnLift) {floor : Nat} {origin : FnLift} (held : Keeps floor origin self) :
    Post (FnLift.new_block self) (fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2 ∧
      rows self ≤ rows out.2 ∧ (2 ^ 32 ≤ rows out.2 ∨ rows origin ≤ out.1.val)) := by
  unfold FnLift.new_block
  simp only [lift, bind_ok]
  intro out run
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  have appended := BeamcProofs.Ssa.push_ok _ _ _ pushed
  have longer : blocks.val.length = self.blocks.val.length + 1 := by simp [appended]
  have base := held.2.2.1.length_le
  refine ⟨keeps_close (current := self.cur) held (by rw [appended]; exact .append _ _ rfl) ?_,
    le_refl _, by change self.blocks.val.length ≤ blocks.val.length; omega, ?_⟩
  · refine .inr fun c inside away => ⟨away, ?_⟩
    rw [appended, List.getElem?_append_left (by omega)]
  · change 2 ^ 32 ≤ blocks.val.length ∨
      origin.blocks.val.length ≤ (UScalar.cast .U32 (alloc.vec.Vec.len self.blocks)).val
    by_cases full : 2 ^ 32 ≤ blocks.val.length
    · exact .inl full
    · refine .inr ?_
      rw [UScalar.cast_val_eq]
      have : (alloc.vec.Vec.len self.blocks).val = self.blocks.val.length := by simp
      rw [this, Nat.mod_eq_of_lt (by simp; omega)]
      exact base

theorem clobber_x (self : FnLift) {floor : Nat} {origin : FnLift} (held : Keeps floor origin self) :
    Post (FnLift.clobber_x self)
      (fun out => Keeps floor origin out ∧ count self ≤ count out ∧ rows self ≤ rows out) := by
  intro out run
  obtain ⟨shape, width, high, low⟩ := LiftFrame.clobber_x_fields run
  rw [shape]
  refine ⟨keeps_regs held width fun i id bound => ?_, le_refl _, le_refl _⟩
  by_cases inside : i < self.lay.nx.val
  · rw [low i inside] at bound
    cases bound
  · exact held.names i id ((high i (by omega)).symm.trans bound)

theorem kill_y (self : FnLift) {floor : Nat} {origin : FnLift} (held : Keeps floor origin self) :
    Post (FnLift.kill_y self)
      (fun out => Keeps floor origin out ∧ count self ≤ count out ∧ rows self ≤ rows out) := by
  intro out run
  obtain ⟨shape, width, kept, cleared⟩ := LiftFrame.kill_y_fields run
  rw [shape]
  refine ⟨keeps_regs held width fun i id bound => ?_, le_refl _, le_refl _⟩
  by_cases inside : i < self.lay.nx.val ∨ self.lay.nx.val + self.lay.ny.val ≤ i
  · exact held.names i id ((kept i inside).symm.trans bound)
  · have row := cleared (i - self.lay.nx.val) (by omega)
    rw [show self.lay.nx.val + (i - self.lay.nx.val) = i by omega, bound] at row
    cases row

theorem write (self : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId) (index : Usize) {floor : Nat}
    {origin : FnLift} (held : Keeps floor origin self) (named : v.val < max floor (count self)) :
    Post (FnLift.write self input a v index)
      (fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2 ∧ rows self ≤ rows out.2) := by
  unfold FnLift.write
  refine post_pure fun slot => ?_
  cases slot with
  | none => exact post_pure fun _ => post_ok ⟨held, le_refl _, le_refl _⟩
  | some slot =>
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    intro out run
    obtain ⟨regs, updated, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    refine ⟨keeps_regs held (by have w := write_register_width updated; exact w) fun i id bound => ?_,
      le_refl _, le_refl _⟩
    change regs.val[i]? = some (some id) at bound
    by_cases inside : slot.val < self.regs.val.length
    · obtain ⟨actual, done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.write_register_binding self.regs.slice slot v inside
      obtain rfl := Result.ok_injective (done.symm.trans updated)
      rw [rows, List.getElem?_set] at bound
      split at bound
      · split at bound
        · obtain rfl := Option.some.inj (Option.some.inj bound)
          exact named
        · cases bound
      · exact held.names i id bound
    · simp only [ssa.lift.write_register, lift, bind_ok, Slice.update] at updated
      split at updated
      · exact (fail_not_ok updated).elim
      · rename_i found
        have bound := (List.getElem?_eq_some_iff.mp found).1
        rw [BeamcProofs.Ssa.cast_usize] at bound
        exact (inside bound).elim

end Worker

namespace Worker

theorem reg_val (self : FnLift) (input : LiftInput) (r : U32) (index : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) :
    Post (FnLift.reg_val self input r index) (fun out => ∀ id, out = .Ok id → id.val < max floor (count self)) := by
  rintro out run id rfl
  unfold FnLift.reg_val at run
  obtain ⟨result, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err _ =>
    simp only [core.result.Result.map_err] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | Ok found =>
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    simp only [ssa.lift.read_register, lift, bind_ok] at read
    split at read
    · cases Result.ok_injective read
    · obtain ⟨binding, atSlot, read⟩ := (bind_eq_ok _ _ _).mp read
      cases binding with
      | none => cases Result.ok_injective read
      | some value =>
        obtain rfl := core.result.Result.Ok.inj (Result.ok_injective read)
        obtain ⟨inside, same⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atSlot
        have found := (List.getElem?_eq_getElem inside).trans (congrArg some same.symm)
        rw [BeamcProofs.Ssa.deref_val] at found
        exact held.names _ _ found

/-- TRIM shifts the Y bank. Every surviving entry was already in it. -/
private theorem lift_stack_loop_names (i : U32) (v : alloc.vec.Vec (Option ssa.ValId)) (n ny y : U32)
    {floor : Nat} {values : Nat} (names : Names floor values v.val) :
    Post (FnLift.lift_stack_loop i v n ny y) (fun out => Names floor values out.val) := by
  unfold FnLift.lift_stack_loop
  refine post_loop (invariant := fun cursor => Names floor values cursor.1.val) names ?_
  rintro ⟨regs, y⟩ names
  change Post (FnLift.lift_stack_loop.body i n ny regs y) _
  unfold FnLift.lift_stack_loop.body
  refine post_ite (fun _ => ?_) (fun _ => post_ok names)
  simp only [lift, bind_ok]
  refine post_bind (middle := fun entry => ∀ id, entry = some id → id.val < max floor values) ?_ ?_
  · refine post_ite (fun _ => post_pure fun _ => ?_) (fun _ => post_ok fun _ absent => nomatch absent)
    rintro entry read id rfl
    obtain ⟨inside, same⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
    exact names _ _ ((List.getElem?_eq_getElem inside).trans (congrArg some same.symm))
  · intro entry named
    refine post_pure fun _ => post_bind (index_mut_post _ _) ?_
    rintro ⟨_, put⟩ ⟨_, rfl⟩
    exact post_pure fun _ => post_ok fun j id bound => (updated_entry bound).elim (named id) (names j id)

/-- TRIM shifts the Y bank in place. Every surviving entry was already in it. -/
theorem lift_stack_loop (i : U32) (v : alloc.vec.Vec (Option ssa.ValId)) (n ny y : U32) {floor : Nat} {_origin : FnLift}
    {values : Nat} (names : Names floor values v.val) :
    Post (FnLift.lift_stack_loop i v n ny y) (fun out => Names floor values out.val ∧ out.val.length = v.val.length) :=
  fun out run => ⟨lift_stack_loop_names i v n ny y names out run, lift_stack_loop_width run⟩

end Worker

end Automation

end BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth
