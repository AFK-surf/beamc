import BeamcProofs.Top.LiftB0Test
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Sim.BeamToSsa.LiftBranchSites
import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
import BeamcProofs.Top.LiftEdgeLabelLanding

/-! Batch-0 lift row L9, `select_val` (59) on an X register with atom keys: a placed
`select_val` is a `LocalStepSite.selectToLabel`.

The source decodes it to one `.select` (`LiftGuard.decodeSelect`): read the subject, read the
keys, jump to the first case whose key is exactly equal, else to the fail label. When every key
has a table shape (`SwitchKeys`: atom, small integer) the lifter (`lift_select`, `switch_cases`) closes the current row with one
`Switch Exact` terminator on the subject's id, one case per key in order (`SwitchKey.Atom
(atom_map i)`), and the fail label's edge as default; the compaction keeps the keys and remaps the
targets; the projection (`LiftSsaExt.termBlock`) fetches it as `.select .Exact`. The compare-chain
path (a key that is neither an atom nor small) is not covered. -/

namespace BeamcProofs.Top.LiftB0Select

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftB0Test (dispatch_bounds read_x)

variable {World : Type}

open private terminate_fields from BeamcProofs.Sim.BeamToSsa.LiftLiteral


/-! ### The lifter side: the dispatch closes the row with one `Switch` -/

/-- **`select_val` (59) / `select_tuple_arity` (60), the dispatch on the table path.** The lifter reads the subject, resolves
the default edge, builds the case table and closes the current row with
`Switch value Exact cases default args`; nothing is skipped. -/
theorem select_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ operand value readState entriesArg entries failArg label defaultTarget defaultArgs
        cases allKeys,
      ins.args.val[0]? = some operand ∧
      FnLift.read state input operand index = ok (.Ok value, readState) ∧
      ins.args.val[2]? = some entriesArg ∧
      BeamcCore.Lift.ssa.lift.list_of entriesArg = ok entries ∧
      ins.args.val[1]? = some failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.target readState input label index = ok (.Ok (defaultTarget, defaultArgs)) ∧
      FnLift.switch_cases readState input entries index = ok (.Ok (cases, allKeys)) ∧
      LiftLiteral.SelectFinish readState input ins value entries defaultTarget defaultArgs cases index
        allKeys after := by
  obtain ⟨selected, skipped⟩ := LiftLiteral.select_dispatch_parts found opcode run
  obtain ⟨ins', operand, value, readState, entriesArg, entries, failArg, label, defaultTarget,
    defaultArgs, cases, allKeys, atIndex, argAt0, read, argAt2, listed, argAt1, labelled, resolved,
    switched, finished⟩ := LiftLiteral.lift_select_parts selected
  have same := Result.ok_injective (atIndex.symm.trans (LiftRegisters.indexed_of_getElem? _ _ _ found))
  subst same
  have arg : ∀ (k : Usize) (a : beam.BeamArg),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins'.args k = ok a →
      ins'.args.val[k.val]? = some a := fun k a indexed => by
    obtain ⟨inside, value⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
    rw [List.getElem?_eq_getElem inside, value]
  exact ⟨skipped, operand, value, readState, entriesArg, entries, failArg, label, defaultTarget,
    defaultArgs, cases, allKeys, arg _ _ argAt0, read, arg _ _ argAt2, listed, arg _ _ argAt1, labelled,
    resolved, switched, finished⟩

/-! ### The target side: the placed row's terminator is fetched as `.select` -/

set_option maxHeartbeats 800000 in
/-- **The closed switch row at the placement.** When the dispatch at a placement closes the
current row with `Switch value kind cases default args` and emits nothing else, the placement's
target point fetches the linked `.select` of that switch: the compaction keeps the keys and
remaps each case target and the default through the compaction's ids, and the linker turns each
remapped case into an edge to its dense row. -/
theorem switch_target {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := none) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {value : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {defaultTarget : ssa.BlockId} {defaultArgs : alloc.vec.Vec ssa.ValId}
    (closed : FnLift.terminate site.state (.Switch value kind cases defaultTarget defaultArgs) = ok after) :
    ∃ (visited ids : alloc.vec.Vec U32) (count : U32) (updated : alloc.vec.Vec ssa.SwitchCase)
        (newDefault : U32) (edges : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge),
      site.original.term = .Switch value kind cases defaultTarget defaultArgs ∧
      site.original.instrs = site.prefixRow.instrs ∧
      visited.val.length = site.lifted.emitted.blocks.val.length ∧
      (∀ i, BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable site.lifted.emitted.blocks i) ∧
      ssa.verify.compact_ids (alloc.vec.Vec.deref visited) = ok (ids, count) ∧
      ids.val[defaultTarget.val]? = some newDefault ∧
      updated.val.length = cases.val.length ∧
      (∀ (i : Nat) (c : ssa.SwitchCase), cases.val[i]? = some c → ∃ moved, updated.val[i]? = some moved ∧
        LiftEdges.RemappedCase (alloc.vec.Vec.deref ids) c moved) ∧
      List.Forall₂ (LiftBranchSites.LinkedCase site.fn site.base site.entry.params.val) updated.val edges ∧
      CoreToFullSsa.edge site.fn site.base site.entry.params.val newDefault defaultArgs.val = some fallback ∧
      (∀ j, LiftReachability.Reachable site.lifted.emitted.blocks j →
        ∃ id : U32, ids.val[j]? = some id ∧ id.val = LiftNumbering.reachableRank site.visited.val j) ∧
      program.fetch t.point =
        some (.select kind (CoreToFullSsa.operand site.entry.params.val value) edges fallback) := by
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have inside : site.current.val < site.state.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨afterEq, rows⟩ := terminate_fields site.active inside closed
  have cleared : after.cur = none := by rw [afterEq]
  have insideAfter : site.current.val < after.blocks.val.length := by
    rw [rows, List.length_set]; exact inside
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [cleared]; intro h; cases h) insideAfter bounded
  have closedAt : after.blocks.val[site.current.val]? =
      some { site.prefixRow with term := .Switch value kind cases defaultTarget defaultArgs } := by
    have pre : site.state.blocks.val[site.current.val] = site.prefixRow :=
      Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans site.prefixAt)
    rw [rows, List.getElem?_set_self inside, pre]
  rw [← final, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawTerm : site.original.term = .Switch value kind cases defaultTarget defaultArgs := by
    rw [rawEq]
  have rawBody : site.original.instrs = site.prefixRow.instrs := by rw [rawEq]
  -- the compacted row
  obtain ⟨visited, ids, count, width, _, _, reachable, compacted, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have insideEmitted := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq, site.rowAt] at finalAt
  obtain rfl := Option.some.inj finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  obtain ⟨updated, newDefault, shape, defaultAt, size, casesAt⟩ := LiftEdges.remap_switch keepTerm
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨entry, edges, fallback, head, linked, linkedDefault, fetched⟩ :=
    LiftBranchSites.linked_switch site.lifted.installed located projected site.rowAt (termAt.trans shape)
  rw [site.entryAt] at head
  obtain rfl := Option.some.inj head
  have offsetEq : site.offset = site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    have upper := site.widthUpper
    rw [rawBody] at lower upper this
    omega
  have ranks : ∀ j, LiftReachability.Reachable site.lifted.emitted.blocks j →
      ∃ id : U32, ids.val[j]? = some id ∧ id.val = LiftNumbering.reachableRank site.visited.val j := by
    intro j hj
    have inRange : j < site.lifted.emitted.blocks.val.length := by
      rw [← width]; exact BeamcProofs.Ssa.marked_in_range ((reachable j).mpr hj)
    obtain ⟨id, _, _, _, idAt, idRank, _⟩ :=
      retained j _ (List.getElem?_eq_getElem inRange) hj
    refine ⟨id, idAt, ?_⟩
    rw [idRank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  refine ⟨visited, ids, count, updated, newDefault, edges, fallback, rawTerm, rawBody, width, reachable,
    compacted, by simpa only [BeamcProofs.Ssa.deref_val] using defaultAt, size, casesAt, linked,
    linkedDefault, ranks, ?_⟩
  rw [site.targetPc, offsetEq]
  exact fetched

/-! ### The case table: one case per key/label pair -/

/-- A case key the lifter's table takes (`switch_key` gives `some`; check_narrow's
`SwitchKeysOk`): an atom, a small integer literal, or an unsigned integer below `2 ^ 59`. -/
def SwitchKeyShape : beam.BeamArg → Prop
  | .Atom _ => True
  | .LiteralInt x => BeamcCore.Lift.ssa.program.small_fits x = ok true
  | .Unsigned n => n.val < 2 ^ 59
  | _ => False

/-- Every key of a select case list has a table shape (the keys sit at the even positions of the
list; a trailing unpaired entry is ignored, as by the lifter and the decoder). -/
def SwitchKeys (entries : List beam.BeamArg) : Prop :=
  ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → m + 1 < entries.length → entries[m]? = some a →
    SwitchKeyShape a

/-- The lifter's table key for a key argument: an atom through the module's atom map, or a small
unsigned integer. -/
def KeyRow (input : LiftInput) (keyArg : beam.BeamArg) (key : ssa.SwitchKey) : Prop :=
  (∃ i g : U32, keyArg = .Atom i ∧ input.mc.atom_map.val[i.val]? = some g ∧ key = .Atom g) ∨
    (∃ x : I64, keyArg = .LiteralInt x ∧ key = .Small x) ∨
    (∃ n : U64, keyArg = .Unsigned n ∧ n.val < 2 ^ 59 ∧ key = .Small (UScalar.hcast .I64 n))

/-- Case `j` of the lifter's table: the `j`-th key/label pair, the key as `KeyRow`, the label
resolved by `FnLift.target`. -/
def CaseRow (state : FnLift) (input : LiftInput) (entries : List beam.BeamArg) (index : Usize)
    (j : Nat) (c : ssa.SwitchCase) : Prop :=
  ∃ (keyArg : beam.BeamArg) (label : U32) (labelArg : beam.BeamArg),
    entries[2 * j]? = some keyArg ∧ KeyRow input keyArg c.key ∧
    entries[2 * j + 1]? = some labelArg ∧ BeamcCore.Lift.ssa.lift.label_of labelArg = ok label ∧
    FnLift.target state input label index = ok (.Ok (c.target, c.args))

/-- `1 << 59` as the lifter computes it. -/
theorem shift59 : (1#u64 <<< 59#i32 : Result U64) = ok 576460752303423488#u64 := by rfl

/-- `switch_key` on a table key gives its `KeyRow` key. -/
theorem switch_key_row {input : LiftInput} {keyArg : beam.BeamArg} {key : Option ssa.SwitchKey}
    (ok' : SwitchKeyShape keyArg)
    (run : FnLift.switch_key (alloc.vec.Vec.deref input.mc.atom_map) keyArg = ok key) :
    ∃ k, key = some k ∧ KeyRow input keyArg k := by
  cases keyArg with
  | Atom i =>
    simp only [FnLift.switch_key, lift, bind_ok] at run
    obtain ⟨i2, mapped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    obtain ⟨inside, mappedVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ mapped
    refine ⟨_, rfl, .inl ⟨i, i2, rfl, ?_, rfl⟩⟩
    rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.cast_usize] using inside)]
    simpa [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.cast_usize] using mappedVal.symm
  | LiteralInt x =>
    simp only [SwitchKeyShape] at ok'
    simp only [FnLift.switch_key, ok', bind_ok, ite_true] at run
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨_, rfl, .inr (.inl ⟨x, rfl, rfl⟩)⟩
  | Unsigned n =>
    simp only [SwitchKeyShape] at ok'
    simp only [FnLift.switch_key, shift59, bind_ok] at run
    split at run
    · simp only [lift, bind_ok] at run
      obtain rfl := (Result.ok_injective run).symm
      exact ⟨_, rfl, .inr (.inr ⟨n, rfl, ok', rfl⟩)⟩
    · rename_i big
      exfalso
      apply big
      show n.val < (576460752303423488#u64 : U64).val
      have : (576460752303423488#u64 : U64).val = 2 ^ 59 := by decide
      omega
  | _ => simp [SwitchKeyShape] at ok'

set_option maxHeartbeats 800000 in
/-- **`switch_cases` on table keys.** Every key classifies (`allKeys`), and the table has one case
per key/label pair, in order. -/
theorem switch_cases_keys {state : FnLift} {input : LiftInput} {entries : Slice beam.BeamArg}
    {index : Usize} {cases : alloc.vec.Vec ssa.SwitchCase} {allKeys : Bool}
    (keys : SwitchKeys entries.val)
    (run : FnLift.switch_cases state input entries index = ok (.Ok (cases, allKeys))) :
    allKeys = true ∧ cases.val.length = entries.val.length / 2 ∧
      ∀ j c, cases.val[j]? = some c → CaseRow state input entries.val index j c := by
  unfold FnLift.switch_cases at run
  obtain ⟨half, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.switch_cases_loop at run
  simp only at run
  let Inv (cur : alloc.vec.Vec ssa.SwitchCase × Bool × Usize) : Prop :=
    cur.2.1 = true ∧ cur.2.2.val % 2 = 0 ∧ cur.2.2.val ≤ entries.val.length ∧
      cur.1.val.length = cur.2.2.val / 2 ∧
      ∀ j c, cur.1.val[j]? = some c → CaseRow state input entries.val index j c
  let Post (out : core.result.Result (alloc.vec.Vec ssa.SwitchCase × Bool) beamc_core.CompileError) : Prop :=
    ∀ cs b, out = .Ok (cs, b) → b = true ∧ cs.val.length = entries.val.length / 2 ∧
      ∀ j c, cs.val[j]? = some c → CaseRow state input entries.val index j c
  have lenVal : (Slice.len entries).val = entries.val.length := Slice.len_val entries
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_
    (alloc.vec.Vec.with_capacity ssa.SwitchCase half, true, 0#usize) _
    ⟨rfl, by simp, by simp, by simp [alloc.vec.Vec.with_capacity], fun j c h => by
      simp [alloc.vec.Vec.with_capacity] at h⟩ run cases allKeys rfl
  · rintro ⟨cur, okKeys, k⟩ ⟨next, okNext, k'⟩ ⟨okTrue, parity, bound, size, rows⟩ step
    simp only at okTrue parity bound size rows
    subst okTrue
    simp only [FnLift.switch_cases_loop.body] at step
    obtain ⟨k1, add1, step⟩ := (bind_eq_ok _ _ _).mp step
    have k1Val : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [add1] at this
      simpa using this.2.1
    split at step
    · rename_i inside
      have inside' : k.val + 1 < entries.val.length := by
        have : k1.val < (Slice.len entries).val := inside
        omega
      obtain ⟨keyArg, keyAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨key, keyRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨labelArg, labelAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨label, labelled, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, resolved, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, keyVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ keyAt
      obtain ⟨_, labelVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ labelAt
      have keyFound : entries.val[k.val]? = some keyArg := by
        rw [List.getElem?_eq_getElem (by omega), keyVal]
      have labelFound : entries.val[k.val + 1]? = some labelArg := by
        rw [← k1Val, List.getElem?_eq_getElem (by omega), labelVal]
      obtain ⟨kk, rfl, keyRow⟩ := switch_key_row (keys k.val keyArg parity inside' keyFound) keyRun
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok edge =>
        obtain ⟨target, args⟩ := edge
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨pair, matchRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨pushed, push, matchRun⟩ := (bind_eq_ok _ _ _).mp matchRun
        obtain rfl := (Result.ok_injective matchRun).symm
        obtain ⟨k2, add2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, rfl, rfl⟩ : pushed = next ∧ true = okNext ∧ k2 = k' := by
          have := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at this
          exact ⟨this.1, this.2.1, this.2.2⟩
        have k2Val : k2.val = k.val + 2 := by
          have := UScalar.add_equiv k 2#usize
          rw [add2] at this
          simpa using this.2.1
        have pushedVal := BeamcProofs.Ssa.push_ok _ _ _ push
        refine ⟨rfl, (show k2.val % 2 = 0 by omega), (show k2.val ≤ entries.val.length by omega),
          (show pushed.val.length = k2.val / 2 by rw [pushedVal, List.length_append, size]; simp; omega), ?_⟩
        show ∀ j c, pushed.val[j]? = some c → CaseRow state input entries.val index j c
        intro j c found
        rw [pushedVal] at found
        by_cases old : j < cur.val.length
        · rw [List.getElem?_append_left old] at found
          exact rows j c found
        · have jEq : j = cur.val.length := by
            have := (List.getElem?_eq_some_iff.mp found).1
            simp at this
            omega
          subst jEq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at found
          obtain rfl := Option.some.inj found.symm
          have twice : 2 * cur.val.length = k.val := by omega
          refine ⟨keyArg, label, labelArg, by rw [twice]; exact keyFound, keyRow,
            by rw [twice]; exact labelFound, labelled, ?_⟩
          exact resolved
    · cases Result.ok_injective step
  · rintro ⟨cur, okKeys, k⟩ out ⟨okTrue, parity, bound, size, rows⟩ step
    simp only at okTrue parity bound size rows
    simp only [FnLift.switch_cases_loop.body] at step
    obtain ⟨k1, add1, step⟩ := (bind_eq_ok _ _ _).mp step
    have k1Val : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [add1] at this
      simpa using this.2.1
    split at step
    · obtain ⟨keyArg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨key, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨labelArg, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨label, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨r, residual, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        obtain ⟨e, rfl⟩ := LiftCloseFields.residual_err residual
        intro cs b h
        cases h
      | Ok edge =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        split at step <;>
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro cs b h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj h)
      refine ⟨okTrue, ?_, rows⟩
      have : ¬ k1.val < entries.val.length := by
        intro h'; exact past (by rw [← lenVal] at h'; exact h')
      omega

/-! ### `FnLift.target`: the label's block, its number and its edge arguments -/

/-- A resolved label: its lifter block, that block's SSA number (not `NONE`), and the edge
arguments into it. -/
theorem target_parts {state : FnLift} {input : LiftInput} {label : U32} {index : Usize}
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.target state input label index = ok (.Ok (target, args))) :
    ∃ dest : Usize, LiftHandlerAnalysis.LabelBlock state label dest ∧
      state.ssa_of.val[dest.val]? = some target ∧ target ≠ BeamcCore.Lift.ssa.program.NONE ∧
      FnLift.edge_args state input dest none index = ok (.Ok args) := by
  unfold FnLift.target at run
  obtain ⟨r, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r with dest | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨number, numberRun, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · rename_i present
      obtain ⟨r1, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      rcases r1 with values | err
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        have same := Result.ok_injective run
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        obtain ⟨numberLt, numberVal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ numberRun
        refine ⟨dest, (LiftHandlerAnalysis.block_of_label_ok blockRun).1, ?_, present, edgeRun⟩
        rw [List.getElem?_eq_getElem numberLt, numberVal]
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        obtain ⟨e, h⟩ := LiftCloseFields.residual_err run
        cases h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨e, h⟩ := LiftCloseFields.residual_err run
    cases h

/-! ### The source side: the decoded select reads the atom keys in order -/

open private selectCases from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- `selectCases` decodes the key/label pairs in order (a trailing unpaired entry is dropped). -/
theorem selectCases_spec {ctx : Frontend.Context} :
    ∀ {entries : List beam.BeamArg} {decoded : List (FullBeam.Src × Nat)},
      selectCases ctx entries = some decoded →
      decoded.length = entries.length / 2 ∧
        ∀ j p, decoded[j]? = some p → ∃ key label, entries[2 * j]? = some key ∧
          entries[2 * j + 1]? = some label ∧ ctx.src key = some p.1 ∧ ctx.jumpTarget label = some p.2
  | [], decoded, h => by
    simp [selectCases] at h; subst h; simp
  | [_], decoded, h => by
    simp [selectCases] at h; subst h; simp
  | key :: label :: tail, decoded, h => by
    simp only [selectCases] at h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := (Option.some.inj h).symm
    obtain ⟨len, rows⟩ := selectCases_spec hrest
    refine ⟨by simp [len]; omega, ?_⟩
    intro j p found
    cases j with
    | zero =>
      obtain rfl := (Option.some.inj found).symm
      exact ⟨key, label, rfl, rfl, hk, hl⟩
    | succ j =>
      obtain ⟨key', label', a, b, c, d⟩ := rows j p (by simpa using found)
      refine ⟨key', label', ?_, ?_, c, d⟩
      · rw [show 2 * (j + 1) = 2 * j + 2 by omega]; simpa using a
      · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]; simpa using b

/-- **The decoded `select_val`.** On `[x r, fail, list]` the decoder's select is `Exact` on
register `r`, with the decoded pairs and the fail label's pc. -/
theorem decode_select_val {ctx : Frontend.Context} {ins : beam.BeamInstr} {instruction : LiftGuard.SourceSelect}
    {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (opcode : ins.opcode = 59#u16) (args : ins.args.val = [.XReg r, failArg, .List list])
    (decoded : LiftGuard.decodeSelect ctx ins = some instruction) :
    instruction.kind = .Exact ∧ r.val < 1024 ∧ instruction.operand = .reg r.val ∧
      selectCases ctx list.val = some instruction.cases ∧
      ctx.jumpTarget failArg = some instruction.fallback := by
  have op : ins.opcode.val = 59 := by rw [opcode]; rfl
  unfold LiftGuard.decodeSelect at decoded
  simp only [op, args, Frontend.Context.src, Frontend.source, Frontend.register] at decoded
  by_cases small : r.val < 1024
  · simp [small, Frontend.immediate] at decoded
    cases hcs : selectCases ctx list.val with
    | none => simp [hcs] at decoded
    | some cs =>
      cases hpc : ctx.jumpTarget failArg with
      | none => simp [hcs, hpc] at decoded
      | some pc =>
        simp [hcs, hpc] at decoded
        subst decoded
        exact ⟨rfl, small, rfl, rfl, rfl⟩
  · simp [small, Frontend.immediate] at decoded

/-- **The decoded `select_tuple_arity`.** On `[x r, fail, list]` the decoder's select is
`TupleArity` on register `r`, with the decoded pairs and the fail label's pc. -/
theorem decode_select_arity {ctx : Frontend.Context} {ins : beam.BeamInstr} {instruction : LiftGuard.SourceSelect}
    {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (opcode : ins.opcode = 60#u16) (args : ins.args.val = [.XReg r, failArg, .List list])
    (decoded : LiftGuard.decodeSelect ctx ins = some instruction) :
    instruction.kind = .TupleArity ∧ r.val < 1024 ∧ instruction.operand = .reg r.val ∧
      selectCases ctx list.val = some instruction.cases ∧
      ctx.jumpTarget failArg = some instruction.fallback := by
  have op : ins.opcode.val = 60 := by rw [opcode]; rfl
  unfold LiftGuard.decodeSelect at decoded
  simp only [op, args, Frontend.Context.src, Frontend.source, Frontend.register] at decoded
  by_cases small : r.val < 1024
  · simp [small, Frontend.immediate] at decoded
    cases hcs : selectCases ctx list.val with
    | none => simp [hcs] at decoded
    | some cs =>
      cases hpc : ctx.jumpTarget failArg with
      | none => simp [hcs, hpc] at decoded
      | some pc =>
        simp [hcs, hpc] at decoded
        subst decoded
        exact ⟨rfl, small, rfl, rfl, rfl⟩
  · simp [small, Frontend.immediate] at decoded

/-- The production kind of a select opcode: `Exact` for 59, `TupleArity` for 60. -/
theorem selectKind_of (ins : beam.BeamInstr) :
    LiftLiteral.selectKind ins = (if ins.opcode = 60#u16 then .TupleArity else .Exact) := by
  unfold LiftLiteral.selectKind
  have same : beam.opcodes.OP_SELECT_TUPLE_ARITY = 60#u16 := by
    unfold beam.opcodes.OP_SELECT_TUPLE_ARITY; rfl
  rw [same]

/-- **The decoded select, either opcode.** -/
theorem decode_select {ctx : Frontend.Context} {ins : beam.BeamInstr} {instruction : LiftGuard.SourceSelect}
    {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16) (args : ins.args.val = [.XReg r, failArg, .List list])
    (decoded : LiftGuard.decodeSelect ctx ins = some instruction) :
    instruction.kind = LiftLiteral.selectKind ins ∧ r.val < 1024 ∧ instruction.operand = .reg r.val ∧
      selectCases ctx list.val = some instruction.cases ∧
      ctx.jumpTarget failArg = some instruction.fallback := by
  rw [selectKind_of ins]
  rcases opcode with op | op
  · obtain ⟨kind, rest⟩ := decode_select_val op args decoded
    have : ¬ ins.opcode = 60#u16 := by rw [op]; decide
    rw [if_neg this]
    exact ⟨kind, rest⟩
  · obtain ⟨kind, rest⟩ := decode_select_arity op args decoded
    rw [if_pos op]
    exact ⟨kind, rest⟩

/-- An atom key decodes to its literal atom, read as the decoder's atom id. -/
theorem atom_key_read {ctx : Frontend.Context} {i g : U32} {key : FullBeam.Src} {regs : RegFile}
    (linked : Frontend.atomId ctx.link ctx.module i.val = some g.val)
    (decoded : ctx.src (.Atom i) = some key) : key.read regs = some (.atom g.val) := by
  simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, linked] at decoded
  subst decoded
  rfl

/-- A table key decodes to the value of its lifter key: an atom through the linkage, a small
unsigned integer as itself. -/
theorem table_key_read {ctx : Frontend.Context} {input : LiftInput}
    (atoms : ∀ (i : Nat) (g : U32), input.mc.atom_map.val[i]? = some g →
      Frontend.atomId ctx.link ctx.module i = some g.val)
    {keyArg : beam.BeamArg} {key : ssa.SwitchKey} {src : FullBeam.Src} {regs : RegFile}
    (row : KeyRow input keyArg key) (decoded : ctx.src keyArg = some src) :
    src.read regs = some (CoreToFullSsa.switchKey key) := by
  rcases row with ⟨i, g, rfl, mapped, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨n, rfl, small, rfl⟩
  · exact atom_key_read (atoms i.val g mapped) decoded
  · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
    subst decoded
    simp [FullBeam.Src.read, CoreToFullSsa.switchKey]
  · have lt : n.val < 2 ^ 63 := by omega
    simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate] at decoded
    obtain ⟨-, rfl⟩ := decoded
    have cast : (UScalar.hcast .I64 n).val = (n.val : Int) := by
      have toInt : (UScalar.hcast .I64 n).val = n.bv.toInt := by
        rw [UScalar.hcast_val_eq, BitVec.toInt_eq_toNat_bmod]; rfl
      rw [toInt, BitVec.toInt_eq_toNat_bmod]
      have : n.bv.toNat = n.val := rfl
      rw [this]
      simp only [Int.bmod]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega
    simp [FullBeam.Src.read, CoreToFullSsa.switchKey, cast]

/-! ### Helpers -/

/-- `Forall₂` from equal lengths and an index-wise relation. -/
theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ (i : Nat) (a : α) (b : β), l₁[i]? = some a → l₂[i]? = some b → R a b) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: xs, b :: bs, h, rel =>
    .cons (rel 0 a b rfl rfl) (forall₂_of_getElem? (by simpa using h)
      fun i a' b' ha hb => rel (i + 1) a' b' (by simpa using ha) (by simpa using hb))

/-- `mapM` succeeds when every element maps. -/
theorem mapM_exists {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | x :: rest, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := mapM_exists f rest fun z zm => h z (by simp [zm])
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- A `Forall₂` relates the elements at equal indices. -/
theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ (i : Nat) (a : α) (b : β), l₁[i]? = some a → l₂[i]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons head _, 0, _, _, ha, hb => by
    simp at ha hb; subst ha; subst hb; exact head
  | _, _, .cons _ tail, i + 1, a, b, ha, hb =>
    forall₂_getElem? tail i a b (by simpa using ha) (by simpa using hb)

/-! ### L9 -/

set_option maxHeartbeats 800000 in
/-- **A table select (`select_val` 59 / `select_tuple_arity` 60) on an X register with table keys,
at a frame placement.** The source reads the subject and the keys and jumps to the selected case's
label or the fail label; the target fetches the linked `.select kind` on the subject's slot with
the same keys in the same order; the chosen arm (case or default) lands through
`EDGE-LABEL-LANDING`. -/
theorem select_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := none) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (args : ins.args.val = [.XReg r, failArg, .List list]) (keys : SwitchKeys list.val)
    (srcRange : r.val < site.state.lay.nx.val)
    {instruction : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect site.context ins = some instruction)
    (fetched : source.fetch s.frame.point = some (.select instruction))
    {value : FullVal} (read : s.frame.regs r.val = some value)
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    (codeFits : LiftHopGeneric.F0CodeFits real) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  -- the lifter: the table path
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, operand, id, readState, entriesArg, entries, failArg', label, defaultTarget, defaultArgs,
    table, allKeys, operandAt, readRun, entriesAt, listed, failAt, labelled, resolvedDefault, switched,
    finished⟩ := select_dispatch found opcode dispatch
  rw [args] at operandAt entriesAt failAt
  obtain rfl := (Option.some.inj operandAt).symm
  obtain rfl := (Option.some.inj entriesAt).symm
  obtain rfl := (Option.some.inj failAt).symm
  obtain ⟨rfl, binding⟩ := read_x readRun
  simp only [BeamcCore.Lift.ssa.lift.list_of] at listed
  obtain rfl := (Result.ok_injective listed).symm
  have entriesVal : (alloc.vec.Vec.deref list).val = list.val := BeamcProofs.Ssa.deref_val list
  obtain ⟨rfl, tableSize, rows⟩ := switch_cases_keys (by rw [entriesVal]; exact keys) switched
  rw [entriesVal] at tableSize rows
  have closed : FnLift.terminate site.state
      (.Switch id (LiftLiteral.selectKind ins) table defaultTarget defaultArgs) = ok after := by
    cases finished with
    | table closed => exact closed
  -- the target: the linked select
  obtain ⟨visited, ids, count, updated, newDefault, edges, fallback, rawTerm, _, _, _, _, defaultAt, updatedSize,
    remapped, linkedCases, linkedDefault, ranks, targetAt⟩ :=
    switch_target site projected unique fits stopAt within dispatch closed
  -- the source: the decoded select
  obtain ⟨kindIs, small, operandIs, casesDecoded, fallbackIs⟩ := decode_select opcode args decoded
  obtain ⟨decodedSize, decodedRows⟩ := selectCases_spec casesDecoded
  -- every decoded key is the table's atom
  have atoms := fun (i : Nat) (g : U32) (mapped : site.lifted.input.mc.atom_map.val[i]? = some g) =>
    LiftAtomSite.constAtoms runtime core real program source s.frame t.frame setting site i g mapped
  have keyOf : ∀ (j : Nat) (p : FullBeam.Src × Nat), instruction.cases[j]? = some p →
      ∃ c : ssa.SwitchCase, table.val[j]? = some c ∧
        p.1.read s.frame.regs = some (CoreToFullSsa.switchKey c.key) := by
    intro j p pAt
    have inTable : j < table.val.length := by
      rw [tableSize, ← decodedSize]; exact (List.getElem?_eq_some_iff.mp pAt).1
    obtain ⟨c, cAt⟩ : ∃ c, table.val[j]? = some c := ⟨_, List.getElem?_eq_getElem inTable⟩
    obtain ⟨keyArg, _, _, keyAt, keyRow, _, _, _⟩ := rows j c cAt
    obtain ⟨key, _, keyAt', _, keySrc, _⟩ := decodedRows j p pAt
    rw [keyAt] at keyAt'
    obtain rfl := Option.some.inj keyAt'
    exact ⟨c, cAt, table_key_read atoms keyRow keySrc⟩
  -- the source reads the keys
  obtain ⟨cases, readKeys⟩ : ∃ cases, instruction.readCases s.frame.regs = some cases := by
    unfold LiftGuard.SourceSelect.readCases
    exact mapM_exists _ _ fun p mem => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨_, _, readKey⟩ := keyOf j _ (List.getElem?_eq_getElem hj)
      simp [readKey]
  have readRows := List.mapM_eq_some_iff_forall₂.mp readKeys
  -- a label of the select: resolved, listed, at its source pc, linked through the compaction
  let aligned : Nat → FullSsa.Edge → Prop := fun pc edge =>
    ∃ (label : U32) (target : ssa.BlockId) (eargs : alloc.vec.Vec ssa.ValId) (dense : U32),
      FnLift.target site.state site.lifted.input label site.bytecode = ok (.Ok (target, eargs)) ∧
      (∀ st e0, FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val) ∧
      site.context.pc label.val = some pc ∧ ids.val[target.val]? = some dense ∧
      CoreToFullSsa.edge site.fn site.base site.entry.params.val dense eargs.val = some edge ∧
      ∃ k : Nat, (LiftMixed.termEdges site.original.term)[k]? = some (target, eargs)
  have labelPc : ∀ (labelArg : beam.BeamArg) (label : U32) (pc : Nat),
      BeamcCore.Lift.ssa.lift.label_of labelArg = ok label → site.context.jumpTarget labelArg = some pc →
      site.context.pc label.val = some pc := by
    intro labelArg label pc named jumped
    cases labelArg with
    | Label v =>
      simp only [BeamcCore.Lift.ssa.lift.label_of] at named
      obtain rfl := (Result.ok_injective named).symm
      simp only [Frontend.Context.jumpTarget] at jumped
      split at jumped
      · cases jumped
      · exact jumped
    | _ => simp [Frontend.Context.jumpTarget] at jumped
  have edgesOf := fun st e0 (run : FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0)) =>
    LiftSelectEdges.select_edges found opcode run
  have paired : List.Forall₂ (fun a b => a.1 = b.1 ∧ aligned a.2 b.2) cases edges := by
    have casesLen : cases.length = instruction.cases.length := readRows.length_eq.symm
    have edgesLen : updated.val.length = edges.length := linkedCases.length_eq
    refine forall₂_of_getElem? (by omega) fun j a b aAt bAt => ?_
    obtain ⟨p, pAt, pRead⟩ : ∃ p, instruction.cases[j]? = some p ∧
        (p.1.read s.frame.regs).map (·, p.2) = some a := by
      have hj : j < instruction.cases.length := by
        rw [← casesLen]; exact (List.getElem?_eq_some_iff.mp aAt).1
      exact ⟨_, List.getElem?_eq_getElem hj,
        forall₂_getElem? readRows j _ a (List.getElem?_eq_getElem hj) aAt⟩
    obtain ⟨c, cAt, readKey⟩ := keyOf j p pAt
    rw [readKey] at pRead
    obtain rfl := (Option.some.inj pRead).symm
    obtain ⟨moved, movedAt, sameCase, movedTarget⟩ := remapped j c cAt
    obtain ⟨linkedKey, linkedEdge⟩ : LiftBranchSites.LinkedCase site.fn site.base site.entry.params.val moved b :=
      forall₂_getElem? linkedCases j moved b movedAt bAt
    obtain ⟨_, label, labelArg, _, _, labelAt, named, resolved⟩ := rows j c cAt
    obtain ⟨_, labelArg', _, labelAt', _, jumped⟩ := decodedRows j p pAt
    rw [labelAt] at labelAt'
    obtain rfl := Option.some.inj labelAt'
    refine ⟨?_, label, c.target, c.args, moved.target, resolved, fun st e0 run => ?_,
      labelPc labelArg label p.2 named jumped, by simpa only [BeamcProofs.Ssa.deref_val] using movedTarget, ?_⟩
    · rw [linkedKey, sameCase]
      try rfl
    · exact (edgesOf st e0 run).2 _ _ (2 * j + 1) labelArg label (by rw [args]; rfl) rfl (by omega)
        (by rw [entriesVal]; exact labelAt) named
    · rw [sameCase] at linkedEdge
      refine ⟨linkedEdge, j, ?_⟩
      rw [rawTerm]
      simp only [LiftMixed.termEdges]
      rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp cAt).1),
        List.getElem?_map, cAt]
      rfl
  have defaultAligned : aligned instruction.fallback fallback :=
    ⟨label, defaultTarget, defaultArgs, newDefault, resolvedDefault,
      fun st e0 run => (edgesOf st e0 run).1 failArg' label (by rw [args]; rfl) labelled,
      labelPc failArg' label _ labelled fallbackIs, defaultAt, linkedDefault, table.val.length,
      by rw [rawTerm]; simp [LiftMixed.termEdges]⟩
  obtain ⟨destLabel, target, eargs, dense, resolved, isListed, atPc, denseAt, edgeIs, k, edgeAt⟩ :=
    LiftBranchTrace.select_paired (kind := instruction.kind) (value := value) paired defaultAligned
  -- the chosen arm lands through `EDGE-LABEL-LANDING`
  obtain ⟨dest, named, numbered, present, edgeArgs⟩ := target_parts resolved
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by
    rcases opcode with h | h <;> rw [h] <;> decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by
    rcases opcode with h | h <;> rw [h] <;> decide
  obtain ⟨pc, destination, final, dense', writes, pcAt, destRow, reached, denseRank, finalAt, finalParams, _,
    writesRead, landingAll, pending⟩ :=
    LiftHopGeneric.edge_label_landing argsRead LiftHopGeneric.placementEntered setting codeFits site stopAt within found siteOther
      siteBif named numbered present edgeArgs isListed edgeAt t.frame.regs (fun _ _ => rfl)
  obtain ⟨id', idAt, idRank⟩ := ranks _ reached
  rw [denseAt] at idAt
  obtain rfl := Option.some.inj idAt
  obtain rfl : dense = dense' := UScalar.eq_of_val_eq (idRank.trans denseRank.symm)
  have pcEq := Option.some.inj (pcAt.symm.trans atPc)
  subst pcEq
  set e := LiftSsaExt.selectDestination instruction.kind value edges fallback with eDef
  have shape : e = ⟨CoreToFullSsa.blockPc site.fn site.base dense.val,
      (final.params.val.zip eargs.val).map (fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩ := by
    unfold CoreToFullSsa.edge at edgeIs
    obtain ⟨b, bAt, h⟩ := Option.bind_eq_some_iff.mp edgeIs
    rw [finalAt] at bAt
    obtain rfl := Option.some.inj bAt
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  have readEdge : LiftBranchTrace.EdgeWrites t e writes := by
    unfold LiftBranchTrace.EdgeWrites
    rw [shape]
    rw [finalParams]
    exact writesRead
  have start : ((LiftBranchTrace.writeEdge t writes).atPc e.target).frame.point =
      ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ := by
    simp only [LiftBranchTrace.writeEdge, State.atPc, State.withRegs]
    rw [shape, site.targetPc]
  have path := landingAll _ start
  have selectorRead : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value := by
    have agree := site.registers.1 r.val srcRange id binding
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) = some value
    rw [← agree]
    exact read
  have subject : instruction.operand.read s.frame.regs = some value := by
    rw [operandIs]; exact read
  rw [← kindIs] at targetAt
  exact ⟨some (final.instrs.val.length - destination.instrs.val.length + 1),
    .placed site (.selectToLabel fetched subject readKeys targetAt selectorRead
      (paired.imp fun _ _ pair => pair.1) readEdge path pending)⟩


/-- **L9: `select_val` (59) on an X register with table keys, at a frame placement** (`select_site`). -/
theorem select_val_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := none) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 59#u16)
    (args : ins.args.val = [.XReg r, failArg, .List list]) (keys : SwitchKeys list.val)
    (srcRange : r.val < site.state.lay.nx.val)
    {instruction : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect site.context ins = some instruction)
    (fetched : source.fetch s.frame.point = some (.select instruction))
    {value : FullVal} (read : s.frame.regs r.val = some value)
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    (codeFits : LiftHopGeneric.F0CodeFits real) :
    ∃ width, ContinuingSite runtime source program core s t width :=
  select_site setting site projected unique fits stopAt within found (.inl opcode) args keys srcRange decoded fetched read
    argsRead codeFits

/-- **M1: `select_tuple_arity` (60) on an X register with table keys, at a frame placement**
(`select_site`): the target fetches the linked `.select .TupleArity`; the source jumps by the
subject's tuple arity. -/
theorem select_tuple_arity_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {real : LiftHopGeneric.RealLift core}
    {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := none) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {r : U32} {failArg : beam.BeamArg} {list : alloc.vec.Vec beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 60#u16)
    (args : ins.args.val = [.XReg r, failArg, .List list]) (keys : SwitchKeys list.val)
    (srcRange : r.val < site.state.lay.nx.val)
    {instruction : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect site.context ins = some instruction)
    (fetched : source.fetch s.frame.point = some (.select instruction))
    {value : FullVal} (read : s.frame.regs r.val = some value)
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    (codeFits : LiftHopGeneric.F0CodeFits real) :
    ∃ width, ContinuingSite runtime source program core s t width :=
  select_site setting site projected unique fits stopAt within found (.inr opcode) args keys srcRange decoded fetched read
    argsRead codeFits
end BeamcProofs.Top.LiftB0Select
