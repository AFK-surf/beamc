import BeamcProofs.Top.LiftHopF0EntrySetup

/-! **`ENTRY-LIFT-F0`, field `sized`.** Every block start on the schedule of a linked lift has
`nx + ny + nf` BEAM register slots, at most `U32.max`. The entry allocation sizes the register
vector (`allocated_entry_registers_sized`); the entry parameters, their installation, the block
schedule and the entry jump keep its layout and length; every scheduled block keeps them
(`function_steps_grow`, `function_steps_width`), and so does the block setup
(`block_start_fields`, `block_start_width`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftStartParams

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open LiftEmissionGrowth (RowsGrow post_loop)

/-! ### Block parameters in allocation order

`new_val` names a value by the old value count, truncated to 32 bits. While the count stays below
`2 ^ 32` the names are the counts themselves, so every list of freshly allocated names is strictly
increasing. -/

/-- Every row lists its parameters in increasing order of their names. -/
def RowsSorted (rows : List ssa.SsaBlock) : Prop :=
  ∀ row ∈ rows, row.params.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)

theorem RowsSorted.set {rows : List ssa.SsaBlock} {i : Nat} {row : ssa.SsaBlock}
    {names : alloc.vec.Vec ssa.ValId} (held : RowsSorted rows)
    (sorted : names.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)) :
    RowsSorted (rows.set i { row with params := names }) := by
  intro next member
  obtain ⟨j, within, found⟩ := List.getElem_of_mem member
  by_cases here : j = i
  · subst j
    rw [List.getElem_set_self] at found
    subst found
    exact sorted
  · rw [List.getElem_set_ne (Ne.symm here)] at found
    exact held next (found ▸ List.getElem_mem _)

theorem RowsSorted.push {rows : List ssa.SsaBlock} {r : ssa.SsaBlock} (held : RowsSorted rows)
    (empty : r.params.val = []) : RowsSorted (rows ++ [r]) := by
  intro next member
  rcases List.mem_append.mp member with old | new
  · exact held next old
  · rw [List.mem_singleton.mp new, empty]
    exact List.Pairwise.nil

theorem RowsSorted.grow {before after : List ssa.SsaBlock} (held : RowsSorted before)
    (rows : RowsGrow before after) : RowsSorted after := by
  intro row member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  cases old : before[i]? with
  | none =>
    have empty := rows.2 i _ old (List.getElem?_eq_getElem inside)
    rw [empty]
    exact List.Pairwise.nil
  | some original =>
    obtain ⟨next, atNext, params, _⟩ := rows.1 i original old
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atNext)
    rw [params]
    exact held original (List.mem_of_getElem? old)

theorem sorted_push {names : List ssa.ValId} {n : Nat} {id : ssa.ValId}
    (sorted : names.Pairwise (fun a b : ssa.ValId => a.val < b.val)) (below : NamesBelow names n)
    (exact : id.val = n) : (names ++ [id]).Pairwise (fun a b : ssa.ValId => a.val < b.val) := by
  rw [List.pairwise_append]
  refine ⟨sorted, List.pairwise_singleton _ _, fun a member b other => ?_⟩
  rw [List.mem_singleton.mp other, exact]
  exact below a member

/-- Below `2 ^ 32` values, a fresh name is the old value count. -/
theorem new_val_exact {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (fresh : FnLift.new_val before ty = ok (id, after)) (small : after.val_types.val.length ≤ U32.max) :
    id.val = before.val_types.val.length := by
  unfold FnLift.new_val at fresh
  obtain ⟨types, pushed, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
  obtain ⟨last, minusOne, fresh⟩ := (bind_eq_ok _ _ _).mp fresh
  simp only [lift, bind_ok] at fresh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fresh)
  have size := congrArg List.length (BeamcProofs.Ssa.push_ok _ _ _ pushed)
  rw [List.length_append, List.length_singleton] at size
  have offset := UScalar.sub_equiv (alloc.vec.Vec.len types) 1#usize
  rw [minusOne] at offset
  have total := offset.2.1
  change types.val.length = last.val + 1 at total
  change types.val.length ≤ U32.max at small
  rw [U32.max_eq] at small
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The synthetic entry's formal parameters are allocated in increasing order. -/
theorem entry_args_sorted {initialized first : FnLift} {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters first args)) :
    initialized.val_types.val.length ≤ first.val_types.val.length ∧ first.blocks = initialized.blocks ∧
      (first.val_types.val.length ≤ U32.max → args.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)) := by
  unfold FnLift.lift_all_loop0 at run
  refine post_loop (body := fun cursor => FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2)
    (invariant := fun (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
      initialized.val_types.val.length ≤ cursor.1.val_types.val.length ∧ cursor.1.blocks = initialized.blocks ∧
      NamesBelow cursor.2.1.val cursor.1.val_types.val.length ∧
      (cursor.1.val_types.val.length ≤ U32.max → cursor.2.1.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)))
    (property := fun out => ∀ first args, out = LiftLiteral.entryParameters first args →
      initialized.val_types.val.length ≤ first.val_types.val.length ∧ first.blocks = initialized.blocks ∧
      (first.val_types.val.length ≤ U32.max → args.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)))
    ⟨le_refl _, rfl, fun _ member => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at member,
      fun _ => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩ ?_ _ run first args rfl
  rintro ⟨current, names, i⟩ ⟨grown, blocks, below, sorted⟩ step stepped
  change initialized.val_types.val.length ≤ current.val_types.val.length at grown
  change current.blocks = initialized.blocks at blocks
  change NamesBelow names.val current.val_types.val.length at below
  change current.val_types.val.length ≤ U32.max → names.val.Pairwise _ at sorted
  dsimp only at stepped
  unfold FnLift.lift_all_loop0.body at stepped
  split at stepped
  · obtain ⟨⟨id, after⟩, fresh, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨pushed, pushedAt, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    obtain ⟨shape, size, idLe⟩ := new_val_shape fresh
    have namesEq := BeamcProofs.Ssa.push_ok _ _ _ pushedAt
    refine ⟨?_, ?_, ?_, fun small => ?_⟩
    · show initialized.val_types.val.length ≤ after.val_types.val.length
      omega
    · show after.blocks = initialized.blocks
      rw [shape]
      exact blocks
    · show NamesBelow pushed.val after.val_types.val.length
      rw [namesEq]
      exact (below.mono (by omega)).push (by omega)
    · change after.val_types.val.length ≤ U32.max at small
      show pushed.val.Pairwise _
      rw [namesEq]
      exact sorted_push (sorted (by omega)) below (new_val_exact fresh small)
  · obtain rfl := Result.ok_injective stepped
    intro first args same
    simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at same
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, blocksEq, types, -, -, -, -, -, rfl⟩ := same
    refine ⟨by rw [← types]; exact grown, blocksEq.symm.trans blocks, fun small => sorted (by rw [types]; exact small)⟩

/-- The live-in parameters of a block are allocated in increasing order. -/
theorem live_sorted {state after : FnLift} {total : U32} {b : Usize}
    {pr pr' : alloc.vec.Vec U32} {ps ps' : alloc.vec.Vec ssa.ValId} {r : U32}
    (fresh : NamesBelow ps.val state.val_types.val.length)
    (sorted : state.val_types.val.length ≤ U32.max → ps.val.Pairwise (fun a b : ssa.ValId => a.val < b.val))
    (run : FnLift.lift_all_loop1_loop0 state total b pr ps r = ok (after, pr', ps')) :
    state.val_types.val.length ≤ after.val_types.val.length ∧ after.blocks = state.blocks ∧
      (after.val_types.val.length ≤ U32.max → ps'.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)) := by
  unfold FnLift.lift_all_loop1_loop0 at run
  refine post_loop
    (body := fun cursor => FnLift.lift_all_loop1_loop0.body total b cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2)
    (invariant := fun (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) =>
      state.val_types.val.length ≤ cursor.1.val_types.val.length ∧ cursor.1.blocks = state.blocks ∧
      NamesBelow cursor.2.2.1.val cursor.1.val_types.val.length ∧
      (cursor.1.val_types.val.length ≤ U32.max →
        cursor.2.2.1.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)))
    (property := fun out => state.val_types.val.length ≤ out.1.val_types.val.length ∧ out.1.blocks = state.blocks ∧
      (out.1.val_types.val.length ≤ U32.max → out.2.2.val.Pairwise (fun a b : ssa.ValId => a.val < b.val)))
    ⟨le_refl _, rfl, fresh, sorted⟩ ?_ _ run
  rintro ⟨current, regs, names, register⟩ ⟨grown, blocks, below, ordered⟩ step stepped
  change state.val_types.val.length ≤ current.val_types.val.length at grown
  change current.blocks = state.blocks at blocks
  change NamesBelow names.val current.val_types.val.length at below
  change current.val_types.val.length ≤ U32.max → names.val.Pairwise _ at ordered
  dsimp only at stepped
  unfold FnLift.lift_all_loop1_loop0.body at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨bit, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨next, _, nextNames⟩, chosen, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    split at chosen
    · obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨⟨id, allocated⟩, fresh, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨pushed, pushedAt, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      have eq := Result.ok_injective chosen
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      obtain ⟨shape, size, idLe⟩ := new_val_shape fresh
      have namesEq := BeamcProofs.Ssa.push_ok _ _ _ pushedAt
      refine ⟨?_, ?_, ?_, fun small => ?_⟩
      · show state.val_types.val.length ≤ allocated.val_types.val.length
        omega
      · show allocated.blocks = state.blocks
        rw [shape]
        exact blocks
      · show NamesBelow pushed.val allocated.val_types.val.length
        rw [namesEq]
        exact (below.mono (by omega)).push (by omega)
      · change allocated.val_types.val.length ≤ U32.max at small
        show pushed.val.Pairwise _
        rw [namesEq]
        exact sorted_push (ordered (by omega)) below (new_val_exact fresh small)
    · have eq := Result.ok_injective chosen
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨grown, blocks, below, ordered⟩
  · obtain rfl := Result.ok_injective stepped
    exact ⟨grown, blocks, ordered⟩

/-- Installing the formal parameters on the entry row keeps the rows sorted. -/
theorem install_sorted {params before : FnLift} {entry : U32} {args : alloc.vec.Vec ssa.ValId} {nb : Usize}
    (run : LiftLiteral.installEntryParams params entry args nb = ok before) :
    before.val_types = params.val_types ∧ (RowsSorted params.blocks.val →
      args.val.Pairwise (fun a b : ssa.ValId => a.val < b.val) → RowsSorted before.blocks.val) := by
  unfold LiftLiteral.installEntryParams at run
  obtain ⟨copied, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨row, update⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
  rw [LiftEmissionGrowth.clone_names args] at cloned
  obtain rfl := Result.ok_injective cloned
  refine ⟨rfl, fun held sorted => ?_⟩
  show RowsSorted (params.blocks.set _ _).val
  rw [alloc.vec.Vec.set_val_eq]
  exact held.set sorted

/-- Every reachable block receives its live-in parameters in increasing order. -/
theorem schedule_sorted {before scheduled : FnLift} {nb : Usize} {total : U32} {b : Usize}
    (held : before.val_types.val.length ≤ U32.max → RowsSorted before.blocks.val)
    (run : LiftLiteral.entrySchedule before nb total b = ok (LiftLiteral.entryScheduleFields scheduled)) :
    before.val_types.val.length ≤ scheduled.val_types.val.length ∧
      (scheduled.val_types.val.length ≤ U32.max → RowsSorted scheduled.blocks.val) := by
  change loop (LiftLiteral.entryScheduleBody nb total) (LiftLiteral.entryScheduleCursor before b) = _ at run
  refine post_loop (body := LiftLiteral.entryScheduleBody nb total)
    (invariant := fun c => before.val_types.val.length ≤ c.2.2.2.2.2.2.2.2.2.2.2.1.val.length ∧
      (c.2.2.2.2.2.2.2.2.2.2.2.1.val.length ≤ U32.max → RowsSorted c.2.2.2.2.2.2.2.2.2.2.1.val))
    (property := fun c => before.val_types.val.length ≤ c.2.2.2.2.2.2.2.2.2.2.2.1.val.length ∧
      (c.2.2.2.2.2.2.2.2.2.2.2.1.val.length ≤ U32.max → RowsSorted c.2.2.2.2.2.2.2.2.2.2.1.val))
    (start := LiftLiteral.entryScheduleCursor before b) ⟨le_refl _, held⟩ ?_ _ run
  rintro ⟨v, i, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12, index⟩ ⟨grown, sorted⟩ step stepped
  change before.val_types.val.length ≤ v8.val.length at grown
  change v8.val.length ≤ U32.max → RowsSorted v7.val at sorted
  dsimp only [LiftLiteral.entryScheduleBody] at stepped
  unfold FnLift.lift_all_loop1.body at stepped
  split at stepped
  · obtain ⟨slot, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    by_cases reachable : core.option.Option.is_some slot = true
    · simp only [ite_eq_left reachable, lift, bind_ok] at stepped
      obtain ⟨⟨id, made⟩, newBlock, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨_, numbered⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨live, regs, params⟩, allocated, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨row, put⟩, opened, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      unfold FnLift.new_block at newBlock
      simp only [lift, bind_ok] at newBlock
      obtain ⟨rows, pushed, newBlock⟩ := (bind_eq_ok _ _ _).mp newBlock
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective newBlock)
      have rowsEq := BeamcProofs.Ssa.push_ok _ _ _ pushed
      obtain ⟨liveGrown, liveBlocks, liveSorted⟩ := live_sorted
        (fun _ m => absurd m (by simp [alloc.vec.Vec.new])) (fun _ => by simp [alloc.vec.Vec.new]) allocated
      change v8.val.length ≤ live.val_types.val.length at liveGrown
      change live.blocks = rows at liveBlocks
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
      refine ⟨le_trans grown liveGrown, fun small => ?_⟩
      change live.val_types.val.length ≤ U32.max at small
      show RowsSorted (live.blocks.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      refine RowsSorted.set ?_ (liveSorted small)
      rw [liveBlocks, rowsEq]
      exact RowsSorted.push (sorted (by omega)) (by simp [alloc.vec.Vec.new])
    · simp only [ite_eq_right reachable] at stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact ⟨grown, sorted⟩
  · obtain rfl := Result.ok_injective stepped
    exact ⟨grown, sorted⟩

/-- The entry jump keeps the value count and every row's parameters. -/
theorem jump_sorted {input : LiftInput} {entry : U32} {args : alloc.vec.Vec ssa.ValId} {scheduled start : FnLift}
    (jump : LiftLiteral.EntryJump input entry args scheduled start) :
    start.val_types = scheduled.val_types ∧ (RowsSorted scheduled.blocks.val → RowsSorted start.blocks.val) := by
  obtain ⟨blocks, regs, cur, _, _, _, started, _, _, finished⟩ := jump
  have entered : RowsSorted scheduled.blocks.val →
      RowsSorted (LiftLiteral.entryWithRegisters scheduled blocks regs cur).blocks.val := by
    intro held
    simp only [ssa.lift.start_entry, lift, bind_ok] at started
    obtain ⟨⟨row, put⟩, opened, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
    unfold Slice.index_mut_usize at opened
    obtain ⟨picked, read, opened⟩ := (bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    intro next member
    change next ∈ (Slice.set _ _ _).val at member
    rw [Slice.set_val_eq] at member
    obtain ⟨j, within, found⟩ := List.getElem_of_mem member
    by_cases here : j = (UScalar.cast .Usize entry).val
    · subst j
      rw [List.getElem_set_self] at found
      subst found
      have mem : picked ∈ (alloc.vec.Vec.deref scheduled.blocks).val := by
        rw [value]
        exact List.getElem_mem _
      rw [BeamcProofs.Ssa.deref_val] at mem
      exact held picked mem
    · rw [List.getElem_set_ne (Ne.symm here)] at found
      have mem : next ∈ (alloc.vec.Vec.deref scheduled.blocks).val := found ▸ List.getElem_mem _
      rw [BeamcProofs.Ssa.deref_val] at mem
      exact held next mem
  simp only [FnLift.terminate, lift, bind_ok] at finished
  obtain ⟨⟨rows, current⟩, ended, finished⟩ := (bind_eq_ok _ _ _).mp finished
  obtain rfl := Result.ok_injective finished
  have grown := LiftEmissionGrowth.Finish.terminate_block _ _ _ _ ended
  exact ⟨rfl, fun held => (entered held).grow grown.1⟩

end BeamcProofs.Sim.BeamToSsa.LiftStartParams

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift)

theorem entryLift_sized {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {entry : U32} {initialized params : FnLift} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity BeamcCore.Opt.ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start) :
    ∀ blockIn b start, LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) →
      LiftLiteral.BlockStarts blockIn b start → LiftFrame.RegistersSized start.1 := by
  have sized := LiftLiteral.allocated_entry_registers_sized allocated
  obtain ⟨_, paramsRegs, paramsLay⟩ := LiftLiteral.entry_loop_shape arguments
  obtain ⟨beforeRegs, beforeLay⟩ := LiftLiteral.install_frame installed
  have scheduledRegs := LiftLiteral.entry_schedule_regs planned
  have scheduledLay : scheduled.lay = before.lay :=
    congrArg (fun x => x.2.2.2.2.2.2) (LiftStartTables.entry_schedule_effects planned)
  obtain ⟨startLay, startWidth⟩ := LiftStartParams.entry_jump_width jump
  intro blockIn b start steps started
  obtain ⟨stepsLay, _, _⟩ := LiftEmissionGrowth.function_steps_grow steps
  have stepsWidth := LiftEmissionGrowth.function_steps_width steps
  obtain ⟨blockLay, _⟩ := LiftEmissionGrowth.block_start_fields started
  have blockWidth := LiftEmissionGrowth.block_start_width started
  have lay : start.1.lay = initialized.lay := by
    rw [blockLay]
    change blockIn.lay = _ at stepsLay
    rw [stepsLay, startLay, scheduledLay, beforeLay, paramsLay]
  have width : start.1.regs.val.length = initialized.regs.val.length := by
    rw [blockWidth]
    change blockIn.regs.val.length = _ at stepsWidth
    rw [stepsWidth, startWidth, scheduledRegs, beforeRegs, paramsRegs]
  unfold LiftFrame.RegistersSized at sized ⊢
  rw [width, lay]
  exact sized

/-- **`ENTRY-LIFT-F0`, field `paramsDistinct`.** Below `2 ^ 32` values (the production
`ids_fit_u32` check), every emitted row lists distinct parameters: the entry's formal parameters
and every block's live-ins are allocated in increasing order, and emission keeps every row's
parameters. -/
theorem entryLift_paramsDistinct {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (types : lifted.emitted.val_types.val.length ≤ U32.max) :
    ∀ (r : Nat) row, lifted.emitted.blocks.val[r]? = some row → row.params.val.Nodup := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨_, _, _, _, blocksEmpty, _, _, _, _, _, _⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, _, walk⟩ := LiftLiteral.lift_all_start_run lifted.liftAll
  have initial : LiftStartParams.RowsSorted initialized.blocks.val := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp allocated
    unfold FnLift.new_block at allocated
    simp only [lift, bind_ok] at allocated
    obtain ⟨rows, pushed, allocated⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
    show LiftStartParams.RowsSorted rows.val
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed]
    refine LiftStartParams.RowsSorted.push ?_ (by simp [alloc.vec.Vec.new])
    intro row member
    change row ∈ lifted.ready.blocks.val at member
    rw [blocksEmpty] at member
    cases member
  obtain ⟨_, argsBlocks, argsSorted⟩ := LiftStartParams.entry_args_sorted arguments
  obtain ⟨installTypes, installSorted⟩ := LiftStartParams.install_sorted installed
  obtain ⟨jumpTypes, jumpSorted⟩ := LiftStartParams.jump_sorted jump
  obtain ⟨_, values, rows⟩ := LiftEmissionGrowth.function_steps_grow walk
  have startSmall : start.val_types.val.length ≤ U32.max := le_trans values types
  have scheduledSmall : scheduled.val_types.val.length ≤ U32.max := by rw [← jumpTypes]; exact startSmall
  have paramsSorted : LiftStartParams.RowsSorted params.blocks.val := by rw [argsBlocks]; exact initial
  obtain ⟨_, scheduleSorted⟩ := LiftStartParams.schedule_sorted (before := before) (fun small =>
    installSorted paramsSorted (argsSorted (by rw [← installTypes]; exact small))) planned
  have emitted := (jumpSorted (scheduleSorted scheduledSmall)).grow rows
  intro r row found
  exact (emitted row (List.mem_of_getElem? found)).imp fun less same => by
    rw [same] at less
    exact Nat.lt_irrefl _ less

end BeamcProofs.Top.LiftHopGeneric
