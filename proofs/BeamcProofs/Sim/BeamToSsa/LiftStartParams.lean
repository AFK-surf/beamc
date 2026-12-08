import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule
import BeamcProofs.Sim.BeamToSsa.LiftAnalysisGrowth
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftStartTables

/-!
The production `lift_all` prefix only installs freshly allocated values as
block parameters: the synthetic entry's formal parameters and the live-in
parameters of every reachable block. Together with the emitter growth
invariant, this gives allocated parameter names at every live cursor.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftStartParams

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput lift_function)
open BeamcProofs.Ssa (bind_eq_ok)
open LiftLiteral (ParamsBelow)
open LiftEmissionGrowth (count RowsGrow Post post_loop flow)

/-- A fresh value extends the type list by one and is numbered below it. -/
theorem new_val_shape {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (fresh : FnLift.new_val before ty = ok (id, after)) :
    after = { before with val_types := after.val_types } ∧
      after.val_types.val.length = before.val_types.val.length + 1 ∧ id.val ≤ before.val_types.val.length := by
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
  refine ⟨rfl, size, ?_⟩
  rw [UScalar.cast_val_eq]
  have := Nat.mod_le last.val (2 ^ UScalarTy.U32.numBits)
  omega

/-- A list of names all below a value count. -/
def NamesBelow (ids : List ssa.ValId) (n : Nat) : Prop := ∀ id ∈ ids, id.val < n

theorem NamesBelow.mono {ids : List ssa.ValId} {n m : Nat} (held : NamesBelow ids n) (le : n ≤ m) :
    NamesBelow ids m := fun id member => Nat.lt_of_lt_of_le (held id member) le

theorem NamesBelow.push {ids : List ssa.ValId} {n : Nat} {id : ssa.ValId} (held : NamesBelow ids n)
    (fresh : id.val < n) : NamesBelow (ids ++ [id]) n := by
  intro other member
  rcases List.mem_append.mp member with old | new
  · exact held other old
  · rw [List.mem_singleton.mp new]
    exact fresh

theorem ParamsBelow.new_val {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (held : ParamsBelow before) (fresh : FnLift.new_val before ty = ok (id, after)) :
    ParamsBelow after ∧ id.val < after.val_types.val.length := by
  obtain ⟨shape, size, below⟩ := new_val_shape fresh
  refine ⟨?_, by omega⟩
  intro row member other named
  rw [shape] at member
  have := held row member other named
  omega

theorem ParamsBelow.of_fields {state other : FnLift} (held : ParamsBelow state)
    (blocks : other.blocks = state.blocks) (types : other.val_types = state.val_types) : ParamsBelow other := by
  intro row member id named
  rw [types]
  rw [blocks] at member
  exact held row member id named

/-- The synthetic entry's formal parameters are fresh values. -/
theorem entry_parameters {initialized first : FnLift} {args : alloc.vec.Vec ssa.ValId}
    (held : ParamsBelow initialized)
    (run : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters first args)) :
    ParamsBelow first ∧ NamesBelow args.val (count first) := by
  unfold FnLift.lift_all_loop0 at run
  refine post_loop (body := fun cursor => FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2)
    (invariant := fun (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
      ParamsBelow cursor.1 ∧ NamesBelow cursor.2.1.val (count cursor.1))
    (property := fun out => ∀ first args, out = LiftLiteral.entryParameters first args →
      ParamsBelow first ∧ NamesBelow args.val (count first))
    ⟨held, fun _ member => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at member⟩ ?_ _ run first args rfl
  rintro ⟨state, params, i⟩ ⟨named, fresh⟩ step stepped
  change ParamsBelow state at named
  change NamesBelow params.val (count state) at fresh
  dsimp only at stepped
  unfold FnLift.lift_all_loop0.body at stepped
  split at stepped
  · obtain ⟨⟨id, after⟩, allocated, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨pushed, pushedAt, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    obtain ⟨afterNamed, below⟩ := ParamsBelow.new_val named allocated
    obtain ⟨_, size, _⟩ := new_val_shape allocated
    refine ⟨afterNamed, ?_⟩
    change NamesBelow pushed.val (count after)
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushedAt]
    exact (fresh.mono (by simp only [count]; omega)).push below
  · obtain rfl := Result.ok_injective stepped
    intro first args same
    simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at same
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, blocks, types, -, -, -, -, -, rfl⟩ := same
    exact ⟨ParamsBelow.of_fields named blocks.symm types.symm, by simpa only [count, types] using fresh⟩

/-- Installing the formal parameters on the entry row keeps every parameter
allocated. -/
theorem install_entry {params before : FnLift} {entry : U32} {args : alloc.vec.Vec ssa.ValId} {nb : Usize}
    (held : ParamsBelow params) (fresh : NamesBelow args.val (count params))
    (run : LiftLiteral.installEntryParams params entry args nb = ok before) : ParamsBelow before := by
  unfold LiftLiteral.installEntryParams at run
  obtain ⟨copied, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨row, update⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
  have cloneEq := LiftEmissionGrowth.clone_names args
  rw [cloneEq] at cloned
  obtain rfl := Result.ok_injective cloned
  intro next member id named
  change next ∈ (params.blocks.set _ _).val at member
  rw [alloc.vec.Vec.set_val_eq] at member
  obtain ⟨i, within, found⟩ := List.getElem_of_mem member
  by_cases here : i = (UScalar.cast .Usize entry).val
  · subst i
    rw [List.getElem_set_self] at found
    subst found
    exact fresh id named
  · rw [List.getElem_set_ne (Ne.symm here)] at found
    exact held next (found ▸ List.getElem_mem _) id named

/-- The live-in parameters of a block are fresh values. -/
theorem live_parameters {state after : FnLift} {total : U32} {b : Usize}
    {pr pr' : alloc.vec.Vec U32} {ps ps' : alloc.vec.Vec ssa.ValId} {r : U32}
    (held : ParamsBelow state) (fresh : NamesBelow ps.val (count state))
    (run : FnLift.lift_all_loop1_loop0 state total b pr ps r = ok (after, pr', ps')) :
    ParamsBelow after ∧ NamesBelow ps'.val (count after) ∧ after.blocks = state.blocks := by
  unfold FnLift.lift_all_loop1_loop0 at run
  refine post_loop
    (body := fun cursor => FnLift.lift_all_loop1_loop0.body total b cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2)
    (invariant := fun (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) =>
      ParamsBelow cursor.1 ∧ NamesBelow cursor.2.2.1.val (count cursor.1) ∧ cursor.1.blocks = state.blocks)
    (property := fun out => ParamsBelow out.1 ∧ NamesBelow out.2.2.val (count out.1) ∧ out.1.blocks = state.blocks)
    ⟨held, fresh, rfl⟩ ?_ _ run
  rintro ⟨current, regs, names, register⟩ ⟨named, below, blocks⟩ step stepped
  change ParamsBelow current at named
  change NamesBelow names.val (count current) at below
  change current.blocks = state.blocks at blocks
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
      obtain ⟨allocatedNamed, idBelow⟩ := ParamsBelow.new_val named fresh
      obtain ⟨shape, size, _⟩ := new_val_shape fresh
      refine ⟨allocatedNamed, ?_, by rw [shape]; exact blocks⟩
      change NamesBelow pushed.val (count allocated)
      rw [BeamcProofs.Ssa.push_ok _ _ _ pushedAt]
      exact (below.mono (by simp only [count]; omega)).push idBelow
    · have eq := Result.ok_injective chosen
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨named, below, blocks⟩
  · obtain rfl := Result.ok_injective stepped
    exact ⟨named, below, blocks⟩

/-- The live-in parameter registers of a block are listed in increasing order,
and allocating their names keeps the earlier blocks' registers. -/
theorem live_slots {state after : FnLift} {total : U32} {b : Usize}
    {pr pr' : alloc.vec.Vec U32} {ps ps' : alloc.vec.Vec ssa.ValId} {r : U32}
    (sorted : pr.val.Pairwise (fun x y => x.val < y.val)) (below : ∀ x ∈ pr.val, x.val < r.val)
    (run : FnLift.lift_all_loop1_loop0 state total b pr ps r = ok (after, pr', ps')) :
    pr'.val.Pairwise (fun x y => x.val < y.val) ∧ after.param_regs = state.param_regs := by
  unfold FnLift.lift_all_loop1_loop0 at run
  refine post_loop
    (body := fun cursor => FnLift.lift_all_loop1_loop0.body total b cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2)
    (invariant := fun (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) =>
      cursor.2.1.val.Pairwise (fun x y => x.val < y.val) ∧ (∀ x ∈ cursor.2.1.val, x.val < cursor.2.2.2.val) ∧
        cursor.1.param_regs = state.param_regs)
    (property := fun out => out.2.1.val.Pairwise (fun x y => x.val < y.val) ∧ out.1.param_regs = state.param_regs)
    ⟨sorted, below, rfl⟩ ?_ _ run
  rintro ⟨current, regs, names, register⟩ ⟨ordered, bounded, same⟩ step stepped
  dsimp only at stepped ordered bounded same
  unfold FnLift.lift_all_loop1_loop0.body at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨bit, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨next, nextRegs, nextNames⟩, chosen, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨following, increment, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    have advanced : following.val = register.val + 1 := by
      have shape := UScalar.add_equiv register 1#u32
      rw [increment] at shape
      exact shape.2.1
    split at chosen
    · obtain ⟨pushed, pushedAt, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨⟨id, allocated⟩, fresh, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective chosen) |>.imp_right Prod.mk.inj
      obtain ⟨shape, _, _⟩ := new_val_shape fresh
      have pushedVal := BeamcProofs.Ssa.push_ok _ _ _ pushedAt
      refine ⟨?_, ?_, by rw [shape]; exact same⟩
      · change pushed.val.Pairwise _
        rw [pushedVal, List.pairwise_append]
        exact ⟨ordered, List.pairwise_singleton _ _, fun x member y other => by
          rw [List.mem_singleton] at other
          subst y
          exact bounded x member⟩
      · intro x member
        change x.val < following.val
        rw [pushedVal, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · have := bounded x old
          omega
        · omega
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective chosen) |>.imp_right Prod.mk.inj
      exact ⟨ordered, fun x member => by have := bounded x member; change x.val < following.val; omega, same⟩
  · obtain rfl := Result.ok_injective stepped
    exact ⟨ordered, same⟩

/-- Parameter names stay allocated while the emitter only appends rows
without parameters and allocates further values. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftLiteral.ParamsBelow.grow {before after : FnLift} (held : ParamsBelow before)
    (rows : RowsGrow before.blocks.val after.blocks.val) (values : count before ≤ count after) :
    ParamsBelow after := by
  intro row member id named
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  cases old : before.blocks.val[i]? with
  | none =>
    have empty := rows.2 i _ old (List.getElem?_eq_getElem inside)
    rw [empty] at named
    cases named
  | some original =>
    obtain ⟨next, atNext, params, _⟩ := rows.1 i original old
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atNext)
    rw [params] at named
    have := held original (List.mem_of_getElem? old) id named
    change id.val < count after
    simp only [count] at values this ⊢
    omega

/-- A new block has no parameters. -/
theorem new_block_named {state after : FnLift} {id : U32} (held : ParamsBelow state)
    (run : FnLift.new_block state = ok (id, after)) : ParamsBelow after := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  intro row member other named
  change row ∈ blocks.val at member
  rw [BeamcProofs.Ssa.push_ok _ _ _ pushed] at member
  rcases List.mem_append.mp member with old | new
  · exact held row old other named
  · rw [List.mem_singleton.mp new] at named
    cases named

/-- Rows whose parameters are replaced by a list of allocated names. -/
private theorem set_params {rows : List ssa.SsaBlock} {n : Nat} {i : Nat} {row : ssa.SsaBlock}
    {names : alloc.vec.Vec ssa.ValId} (held : ∀ row ∈ rows, ∀ id ∈ row.params.val, id.val < n)
    (fresh : NamesBelow names.val n) :
    ∀ next ∈ rows.set i { row with params := names }, ∀ id ∈ next.params.val, id.val < n := by
  intro next member id named
  obtain ⟨j, within, found⟩ := List.getElem_of_mem member
  by_cases here : j = i
  · subst j
    rw [List.getElem_set_self] at found
    subst found
    exact fresh id named
  · rw [List.getElem_set_ne (Ne.symm here)] at found
    exact held next (found ▸ List.getElem_mem _) id named

/-- Every reachable block receives fresh live-in parameters. -/
theorem entry_schedule {before scheduled : FnLift} {nb : Usize} {total : U32} {b : Usize}
    (held : ParamsBelow before)
    (run : LiftLiteral.entrySchedule before nb total b = ok (LiftLiteral.entryScheduleFields scheduled)) :
    ParamsBelow scheduled := by
  change loop (LiftLiteral.entryScheduleBody nb total) (LiftLiteral.entryScheduleCursor before b) = _ at run
  refine post_loop (body := LiftLiteral.entryScheduleBody nb total)
    (invariant := fun c => ∀ row ∈ c.2.2.2.2.2.2.2.2.2.2.1.val, ∀ id ∈ row.params.val,
      id.val < c.2.2.2.2.2.2.2.2.2.2.2.1.val.length)
    (property := fun c => ∀ row ∈ c.2.2.2.2.2.2.2.2.2.2.1.val, ∀ id ∈ row.params.val,
      id.val < c.2.2.2.2.2.2.2.2.2.2.2.1.val.length)
    (start := LiftLiteral.entryScheduleCursor before b) (by exact held) ?_ _ run
  rintro ⟨v, i, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12, index⟩ named step stepped
  change ∀ row ∈ v7.val, ∀ id ∈ row.params.val, id.val < v8.val.length at named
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
      have madeNamed := new_block_named (by exact named) newBlock
      obtain ⟨liveNamed, fresh, sameBlocks⟩ := live_parameters
        (ParamsBelow.of_fields (other := { made with ssa_of := numbered id }) madeNamed rfl rfl)
        (fun _ m => absurd m (by simp [alloc.vec.Vec.new])) allocated
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
      change ∀ next ∈ (live.blocks.set _ _).val, ∀ id ∈ next.params.val, id.val < live.val_types.val.length
      rw [alloc.vec.Vec.set_val_eq]
      exact set_params liveNamed fresh
    · simp only [ite_eq_right reachable] at stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact named
  · obtain rfl := Result.ok_injective stepped
    exact named

/-- The register names of any state are 32-bit, so every state keeps its own
growth relation with the widest floor. -/
private theorem keeps_start (state : FnLift) : LiftEmissionGrowth.Keeps (2 ^ 32) state state := by
  refine ⟨rfl, le_refl _, .refl _, fun _ id _ => ?_, rfl, rfl⟩
  have : id.val < 2 ^ 32 := by scalar_tac
  exact lt_max_of_lt_left this

/-- Every block's parameter registers are listed without repetition. -/
def SlotsDistinct (state : FnLift) : Prop := ∀ row ∈ state.param_regs.val, row.val.Nodup

/-- The block schedule lists each block's live-in registers in increasing
order, and unreachable blocks get no parameters. -/
theorem schedule_slots {before scheduled : FnLift} {nb : Usize} {total : U32} {b : Usize}
    (held : SlotsDistinct before)
    (run : LiftLiteral.entrySchedule before nb total b = ok (LiftLiteral.entryScheduleFields scheduled)) :
    SlotsDistinct scheduled := by
  change loop (LiftLiteral.entryScheduleBody nb total) (LiftLiteral.entryScheduleCursor before b) = _ at run
  refine post_loop (body := LiftLiteral.entryScheduleBody nb total)
    (invariant := fun c => ∀ row ∈ c.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val, row.val.Nodup)
    (property := fun c => ∀ row ∈ c.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val, row.val.Nodup)
    (start := LiftLiteral.entryScheduleCursor before b) (by exact held) ?_ _ run
  rintro ⟨v, i, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12, index⟩ distinct step stepped
  change ∀ row ∈ v10.val, row.val.Nodup at distinct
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
      obtain ⟨pushed, pushedAt, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have madeFrame := (LiftEmissionGrowth.Worker.new_block _ (keeps_start _) _ newBlock).1.frame.1
      obtain ⟨sorted, liveFrame⟩ := live_slots (List.Pairwise.nil) (fun _ member => by
        simp [alloc.vec.Vec.new] at member) allocated
      change ∀ next ∈ pushed.val, next.val.Nodup
      rw [BeamcProofs.Ssa.push_ok _ _ _ pushedAt]
      intro next member
      rw [List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · have sameRows : made.param_regs = v10 := madeFrame
        change next ∈ live.param_regs.val at old
        rw [liveFrame] at old
        change next ∈ made.param_regs.val at old
        rw [sameRows] at old
        exact distinct next old
      · exact sorted.imp (fun less => Nat.ne_of_lt less |> fun ne same => ne (congrArg UScalar.val same))
    · simp only [ite_eq_right reachable] at stepped
      obtain ⟨pushed, pushedAt, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      change ∀ next ∈ pushed.val, next.val.Nodup
      rw [BeamcProofs.Ssa.push_ok _ _ _ pushedAt]
      intro next member
      rw [List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact distinct next old
      · simp [alloc.vec.Vec.new]
  · obtain rfl := Result.ok_injective stepped
    exact distinct

/-- The entry jump only appends a reduction check and a terminator. -/
theorem entry_jump {input : LiftInput} {entry : U32} {args : alloc.vec.Vec ssa.ValId} {scheduled start : FnLift}
    (held : ParamsBelow scheduled) (jump : LiftLiteral.EntryJump input entry args scheduled start) :
    ParamsBelow start := by
  obtain ⟨blocks, regs, cur, _, _, _, started, _, _, finished⟩ := jump
  have entered : ParamsBelow (LiftLiteral.entryWithRegisters scheduled blocks regs cur) := by
    simp only [ssa.lift.start_entry, lift, bind_ok] at started
    obtain ⟨⟨row, put⟩, opened, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
    unfold Slice.index_mut_usize at opened
    obtain ⟨picked, read, opened⟩ := (bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    intro next member id named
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
      exact held picked mem id named
    · rw [List.getElem_set_ne (Ne.symm here)] at found
      have mem : next ∈ (alloc.vec.Vec.deref scheduled.blocks).val := found ▸ List.getElem_mem _
      rw [BeamcProofs.Ssa.deref_val] at mem
      exact held next mem id named
  simp only [FnLift.terminate, lift, bind_ok] at finished
  obtain ⟨⟨rows, current⟩, ended, finished⟩ := (bind_eq_ok _ _ _).mp finished
  obtain rfl := Result.ok_injective finished
  have grown := LiftEmissionGrowth.Finish.terminate_block _ _ _ _ ended
  exact entered.grow grown (le_refl _)

/-- The synthetic entry block, its formal parameters and their installation
keep the block parameter registers. -/
theorem entry_frame {state initialized params before : FnLift} {entry : U32} {args : alloc.vec.Vec ssa.ValId}
    {nb : Usize}
    (allocated : LiftLiteral.allocateEntryBlock state = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args nb = ok before) :
    before.param_regs = state.param_regs := by
  have first : initialized.param_regs = state.param_regs := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨regs, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    exact (LiftEmissionGrowth.Worker.new_block _ (keeps_start _) _ allocated).1.frame.1
  have second : params.param_regs = initialized.param_regs := by
    unfold FnLift.lift_all_loop0 at arguments
    refine post_loop (body := fun cursor => FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2)
      (invariant := fun (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
        cursor.1.param_regs = initialized.param_regs)
      (property := fun out => ∀ first args, out = LiftLiteral.entryParameters first args →
        first.param_regs = initialized.param_regs)
      rfl ?_ _ arguments params args rfl
    rintro ⟨current, names, i⟩ same step stepped
    change current.param_regs = initialized.param_regs at same
    dsimp only at stepped
    unfold FnLift.lift_all_loop0.body at stepped
    split at stepped
    · obtain ⟨⟨id, after⟩, fresh, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      obtain ⟨shape, _, _⟩ := new_val_shape fresh
      change after.param_regs = _
      rw [shape]
      exact same
    · obtain rfl := Result.ok_injective stepped
      intro first args equal
      simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at equal
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rows, -⟩ := equal
      exact rows.symm.trans same
  unfold LiftLiteral.installEntryParams at installed
  obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
  obtain rfl := Result.ok_injective installed
  exact second.trans first

/-- The entry jump keeps the block parameter registers. -/
theorem entry_jump_frame {input : LiftInput} {entry : U32} {args : alloc.vec.Vec ssa.ValId}
    {scheduled start : FnLift} (jump : LiftLiteral.EntryJump input entry args scheduled start) :
    start.param_regs = scheduled.param_regs := by
  obtain ⟨blocks, regs, cur, _, _, _, _, _, _, finished⟩ := jump
  simp only [FnLift.terminate, lift, bind_ok] at finished
  obtain ⟨⟨rows, current⟩, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
  obtain rfl := Result.ok_injective finished
  rfl

/-- The six analysis phases leave the block parameter registers empty. -/
theorem prepared_slots {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) : ready.param_regs.val = [] := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, prunedRun,
    handlerRun, liveRun⟩ := prepared
  let initial := LiftFunction.initialState input info labels
  have splitRows := (LiftEmissionGrowth.Worker.split_blocks initial input (keeps_start initial) _ splitRun).1.frame.1
  have layoutRows : layout.param_regs = split.param_regs := by
    rw [LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun]
  have effectsRows :=
    (LiftEmissionGrowth.Worker.compute_effects layout input (keeps_start layout) _ effectsRun).1.frame.1
  have prunedRows :=
    (LiftEmissionGrowth.Worker.prune_guard_failures effects input (keeps_start effects) _ prunedRun).1.frame.1
  have handlerRows :=
    (LiftEmissionGrowth.Worker.handler_analysis pruned input (keeps_start pruned) _ handlerRun).1.frame.1
  have liveRows := (LiftEmissionGrowth.Worker.liveness handlers (keeps_start handlers) _ liveRun).1.frame.1
  rw [liveRows, handlerRows, prunedRows, effectsRows, layoutRows, splitRows]
  rfl

/-- The production `lift_all` prefix names every block parameter with an
allocated value. -/
theorem lift_all_start_named {state emitted : FnLift} {input : LiftInput}
    (run : FnLift.lift_all state input = ok (.Ok (), emitted)) (ready : ParamsBelow state)
    (empty : state.param_regs.val = []) :
    ∃ start, ParamsBelow start ∧ SlotsDistinct start ∧ LiftLiteral.HandlerEffects start = LiftLiteral.HandlerEffects state ∧
      LiftMixed.analysisTables start = LiftMixed.analysisTables state ∧
      LiftCfgSim.FunctionEmissionSteps input (start, 0#usize) (emitted, alloc.vec.Vec.len state.bstart) := by
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total, allocated, arguments, installed,
    planned, jump, effects, walk⟩ := LiftLiteral.lift_all_start_run run
  have initial : ParamsBelow initialized := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨regs, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    exact new_block_named (ParamsBelow.of_fields (other := { state with regs }) ready rfl rfl) allocated
  obtain ⟨formal, fresh⟩ := entry_parameters initial arguments
  have slots : SlotsDistinct before := by
    intro row member
    rw [entry_frame allocated arguments installed, empty] at member
    cases member
  have scheduledSlots := schedule_slots slots planned
  refine ⟨start, entry_jump (entry_schedule (install_entry formal fresh installed) planned) jump, ?_, effects,
    LiftStartTables.lift_all_start_tables allocated arguments installed planned jump, walk⟩
  intro row member
  rw [entry_jump_frame jump] at member
  exact scheduledSlots row member

private theorem named_of_keeps {floor : Nat} {origin state : FnLift} (start : ParamsBelow origin)
    (kept : LiftEmissionGrowth.Keeps floor origin state) : ParamsBelow state :=
  start.grow kept.2.2.1 kept.2.1

/-- The six analysis phases of `lift_function` add no block rows, so the
analysed state has no unallocated parameter names. -/
theorem prepared_named {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) : ParamsBelow ready := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, prunedRun,
    handlerRun, liveRun⟩ := prepared
  let initial := LiftFunction.initialState input info labels
  have empty : ParamsBelow initial := fun _ member => by cases member
  have splitNamed := named_of_keeps empty
    (LiftEmissionGrowth.Worker.split_blocks initial input (keeps_start initial) _ splitRun).1
  have layoutNamed : ParamsBelow layout := by
    have shape := LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun
    exact ParamsBelow.of_fields splitNamed (by rw [shape]) (by rw [shape])
  have effectsNamed := named_of_keeps layoutNamed
    (LiftEmissionGrowth.Worker.compute_effects layout input (keeps_start layout) _ effectsRun).1
  have prunedNamed := named_of_keeps effectsNamed
    (LiftEmissionGrowth.Worker.prune_guard_failures effects input (keeps_start effects) _ prunedRun).1
  have handlersNamed := named_of_keeps prunedNamed
    (LiftEmissionGrowth.Worker.handler_analysis pruned input (keeps_start pruned) _ handlerRun).1
  exact named_of_keeps handlersNamed (LiftEmissionGrowth.Worker.liveness handlers (keeps_start handlers) _ liveRun).1

/-- Every production `lift_function` run that installs a function gives a
linked lift of it, including the parameter bound at its schedule start. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftMixed.linked_lift {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {prog : BeamcCore.Lift.beam.BeamProgram} {ctx : BeamcCore.Lift.ssa.program.ProgCtx}
    {lits : Slice ssa.LitNode} {id : ssa.FuncId} {locals : alloc.vec.Vec ssa.LitNode}
    (run : lift_function prog ctx lits id = ok (.Ok (f, locals)))
    (installed : f ∈ core.functions.val) : Nonempty (LiftMixed.LinkedLift core f) := by
  obtain ⟨info, m, mc, _, _, _, _, _, _, _, _, _, _, ready, emitted, prepared, all, compact, _, _⟩ :=
    LiftFunction.lift_function_emission run
  obtain ⟨start, named, slots, effects, tables, schedule⟩ :=
    lift_all_start_named all (prepared_named prepared) (prepared_slots prepared)
  exact ⟨⟨⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩,
    ready, emitted, installed, ⟨info, prepared⟩, all, compact, start, effects,
    alloc.vec.Vec.len ready.bstart, schedule, named, slots, tables⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftStartParams
