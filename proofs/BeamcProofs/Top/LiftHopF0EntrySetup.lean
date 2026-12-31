/-
**`ENTRY-LIFT-F0` setup facts (Front C).** The `lift_all` prefix before the block schedule: the
synthetic entry has one parameter per function argument, all of them fit the X area (the entry binder
writes them into the register file, whose width is the layout's, which on F0 code has no Y or F
area), and no register is bound before the entry binder.
-/
import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.LiftHopF0Fallthrough
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Top.LiftHopSharedFacts

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

theorem new_val_frame {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) :
    after.regs = state.regs ∧ after.fi = state.fi ∧ after.lay = state.lay := by
  simp only [FnLift.new_val, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  exact ⟨rfl, rfl, rfl⟩

theorem new_block_frame {state after : FnLift} {id : U32}
    (run : FnLift.new_block state = ok (id, after)) : after.regs = state.regs := by
  simp only [FnLift.new_block, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

/-- The entry parameter loop allocates one value per argument and keeps registers and layout. -/
theorem entry_loop_shape {state after : FnLift} {args : alloc.vec.Vec ssa.ValId} {cap : Usize}
    (run : FnLift.lift_all_loop0 state (alloc.vec.Vec.with_capacity ssa.ValId cap) 0#u32 =
      ok (entryParameters after args)) :
    args.val.length = state.fi.arity.val ∧ after.regs = state.regs ∧ after.lay = state.lay := by
  unfold FnLift.lift_all_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : FnLift × alloc.vec.Vec ssa.ValId × U32) => c.1.regs = state.regs ∧ c.1.fi = state.fi ∧
      c.1.lay = state.lay ∧ c.2.1.val.length = c.2.2.val ∧ c.2.2.val ≤ state.fi.arity.val)
    (fun o => o = entryParameters after args →
      args.val.length = state.fi.arity.val ∧ after.regs = state.regs ∧ after.lay = state.lay)
    ?_ ?_ (state, alloc.vec.Vec.with_capacity ssa.ValId cap, 0#u32) _
    ⟨rfl, rfl, rfl, by simp [alloc.vec.Vec.with_capacity], by simp⟩ run rfl
  · rintro ⟨self, params, i⟩ next ⟨hr, hf, hl, hlen, hle⟩ step
    dsimp only at step hr hf hl hlen hle
    simp only [FnLift.lift_all_loop0.body] at step
    split at step
    · rename_i lt
      obtain ⟨⟨vi, self1⟩, newValue, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨params1, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨r1, f1, l1⟩ := new_val_frame newValue
      have pv := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have iv : i1.val = i.val + 1 := by
        have e := UScalar.add_equiv i 1#u32
        rw [inc] at e
        simp at e
        omega
      have ltv : i.val < self.fi.arity.val := lt
      rw [hf] at ltv
      refine ⟨r1.trans hr, f1.trans hf, l1.trans hl, ?_, ?_⟩
      · show params1.val.length = i1.val
        rw [pv, iv]; simp [hlen]
      · show i1.val ≤ state.fi.arity.val
        omega
    · cases Result.ok_injective step
  · rintro ⟨self, params, i⟩ out ⟨hr, hf, hl, hlen, hle⟩ step
    dsimp only at step hr hf hl hlen hle
    simp only [FnLift.lift_all_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i notLt
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro eq
      have hRegs : self.regs = after.regs := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) eq
      have hLay : self.lay = after.lay := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) eq
      have hArgs : params = args := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) eq
      have ge : self.fi.arity.val ≤ i.val := by
        have : ¬ i.val < self.fi.arity.val := notLt
        omega
      rw [hf] at ge
      subst hArgs
      exact ⟨by omega, hRegs.symm.trans hr, hLay.symm.trans hl⟩

/-- The entry allocation on a state without registers leaves every register unbound. -/
theorem allocate_unbound {state initialized : FnLift} {entry : U32} (empty : state.regs.val = [])
    (run : allocateEntryBlock state = ok (entry, initialized)) :
    (∀ (i : Nat) (id : ssa.ValId), initialized.regs.val[i]? ≠ some (some id)) ∧
      initialized.lay = state.lay ∧ initialized.fi = state.fi := by
  unfold allocateEntryBlock at run
  obtain ⟨total, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, resized, allocated⟩ := (bind_eq_ok _ _ _).mp run
  have shape : initialized = { state with regs, blocks := initialized.blocks } := by
    simp only [FnLift.new_block, lift, bind_ok] at allocated
    obtain ⟨_, _, final⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain same := (Prod.mk.inj (Result.ok_injective final)).2.symm
    rw [same]
  have resizeSpec := alloc.vec.Vec.resize_spec (core.option.Option.Insts.CoreCloneClone
    ssa.ValId.Insts.CoreCloneClone) state.regs (UScalar.cast .Usize total) none rfl
  rw [resized] at resizeSpec
  have contents := (WP.spec_ok regs).mp resizeSpec
  rw [shape]
  refine ⟨fun i id found => ?_, rfl, rfl⟩
  change regs.val[i]? = some (some id) at found
  rw [contents, empty] at found
  simp [List.resize, List.getElem?_replicate] at found

/-- Installing the entry parameters touches only rows and block numbers. -/
theorem install_frame {params before : FnLift} {entry : U32} {args : alloc.vec.Vec ssa.ValId} {nb : Usize}
    (run : installEntryParams params entry args nb = ok before) :
    before.regs = params.regs ∧ before.lay = params.lay := by
  unfold installEntryParams at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Result.ok_injective run).symm
  exact ⟨rfl, rfl⟩

theorem live_parameter_loop_regs {state after : FnLift} {total i : U32} {block : Usize}
    {slots outSlots : alloc.vec.Vec U32} {args outArgs : alloc.vec.Vec ssa.ValId}
    (run : FnLift.lift_all_loop1_loop0 state total block slots args i = ok (after, outSlots, outArgs)) :
    after.regs = state.regs := by
  let body (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop1_loop0.body total block cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2
  refine LiftStartTables.loop_preserves_fields body (fun a => a.1.regs) (fun a => a.1.regs)
    ?_ ?_ (initial := (state, slots, args, i)) run
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, assign, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      split at assign
      · obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨⟨_, _⟩, newValue, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        exact (new_val_frame newValue).1
      · obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        rfl
    · cases Result.ok_injective step

/-- The block schedule keeps the register file. -/
theorem entry_schedule_regs {state after : FnLift} {nb b : Usize} {total : U32}
    (run : entrySchedule state nb total b = ok (entryScheduleFields after)) : after.regs = state.regs := by
  refine LiftStartTables.loop_preserves_fields (entryScheduleBody nb total)
    (fun (_, _, _, _, _, _, _, _, _, _, _, _, _, _, regs, _, _, _) => regs)
    (fun (_, _, _, _, _, _, _, _, _, _, _, _, _, _, regs, _, _) => regs)
    ?_ ?_ (initial := entryScheduleCursor state b) run
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, newBlock, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, params, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact (live_parameter_loop_regs params).trans (new_block_frame newBlock)
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        rfl
    · cases Result.ok_injective step

/-- The entry binder writes every parameter into the register file, so there are at most as many
parameters as registers. -/
theorem start_entry_width {blocks out : Slice ssa.SsaBlock} {regs after : Slice (Option ssa.ValId)}
    {cur next : Option U32} {entry : U32} {params : Slice ssa.ValId}
    (run : ssa.lift.start_entry blocks regs cur entry params = ok (out, after, next)) :
    params.val.length ≤ regs.val.length := by
  simp only [ssa.lift.start_entry, lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, assigned, _⟩ := (bind_eq_ok _ _ _).mp run
  unfold ssa.lift.start_entry_loop at assigned
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : Slice (Option ssa.ValId) × Usize) => c.1.val.length = regs.val.length ∧
      c.2.val ≤ regs.val.length)
    (fun _ => params.val.length ≤ regs.val.length) ?_ ?_ (regs, 0#usize) _ ⟨rfl, by simp⟩ assigned
  · rintro ⟨curr, k⟩ cursor ⟨width, bound⟩ step
    dsimp only at step width bound
    simp only [ssa.lift.start_entry_loop.body] at step
    split at step
    · obtain ⟨id, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨updated, write, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have increment := BeamcProofs.Ssa.add1_ok _ _ inc
      have fits : k.val < curr.val.length := by
        by_contra tooFar
        have absent : curr.val[k.val]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt tooFar)
        simp [Slice.update, absent] at write
      have values : updated.val = curr.val.set k.val (some id) := by
        have spec := Slice.update_spec curr k (some id) fits
        rw [write] at spec
        have updatedEq : updated = curr.set k (some id) := (WP.spec_ok updated).mp spec
        rw [updatedEq, Slice.set_val_eq]
      refine ⟨by show updated.val.length = _; rw [values, List.length_set]; exact width, ?_⟩
      show k1.val ≤ _
      omega
    · cases Result.ok_injective step
  · rintro ⟨curr, k⟩ output ⟨width, bound⟩ step
    dsimp only at step width bound
    simp only [ssa.lift.start_entry_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i past
      have le : params.val.length ≤ k.val := by
        have : ¬ k.val < (Slice.len params).val := past
        simp at this
        omega
      omega

end BeamcProofs.Sim.BeamToSsa.LiftLiteral

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Split

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)

/-- Every label-table entry names a recorded block whose start is a `label` instruction carrying
that label number. -/
def LabelTable (code : alloc.vec.Vec beam.BeamInstr) (starts : alloc.vec.Vec Usize)
    (labels : alloc.vec.Vec U32) : Prop :=
  ∀ (l : Nat) (x : U32), labels.val[l]? = some x → x ≠ ssa.program.NONE →
    ∃ (p : Usize) (ins : beam.BeamInstr) (a : beam.BeamArg) (w : U64),
      starts.val[x.val]? = some p ∧ code.val[p.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_LABEL ∧
      ins.args.val[0]? = some a ∧ ssa.lift.uval a = ok w ∧ (UScalar.cast .Usize w).val = l

theorem split_label_table {self after : FnLift} {input : LiftInput}
    (emptyStarts : self.bstart.val = [])
    (unset : ∀ (l : Nat) (x : U32), self.label_block.val[l]? = some x → x = ssa.program.NONE)
    (fits : input.m.code.val.length ≤ U32.max)
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    LabelTable input.m.code after.bstart after.label_block := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    LabelTable input.m.code state.1 state.2.2.1 ∧ state.1.val.length ≤ state.2.2.2.val
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → LabelTable input.m.code o.2.1 o.2.2.2
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    refine ⟨fun l x found named => (named (unset l x found)).elim, by simp [emptyStarts]⟩
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next ⟨held, lenI⟩ step
    change LabelTable input.m.code cur labels1 at held
    change cur.val.length ≤ i.val at lenI
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨biInside, biEq⟩ := vidx_ok _ _ _ biAt
      have biAt' : input.m.code.val[i.val]? = some bi := by
        rw [biEq]; exact List.getElem?_eq_getElem biInside
      split at step
      · rename_i isLabel
        obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ends2, labels2⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts3, pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ends3, pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨baInside, baEq⟩ := vidx_ok _ _ _ baAt
        have baAt' : bi.args.val[0]? = some ba := by
          rw [baEq]; exact List.getElem?_eq_getElem baInside
        simp only [lift] at labRun numberRun
        obtain rfl := Result.ok_injective labRun
        obtain rfl := Result.ok_injective numberRun
        obtain ⟨labInside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ backRun
        have labelsEq : labels2 = labels1.set (UScalar.cast .Usize v)
            (UScalar.cast .U32 (alloc.vec.Vec.len cur)) := by
          split at pairRun
          · exact (Prod.mk.inj (Result.ok_injective pairRun)).2.symm
          · obtain ⟨_, _, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨⟨_, _⟩, _, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            exact (Prod.mk.inj (Result.ok_injective pairRun)).2.symm
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
        have nextIndex := add1_ok _ _ advance
        have numberVal : (UScalar.cast .U32 (alloc.vec.Vec.len cur)).val = cur.val.length := by
          rw [UScalar.cast_val_eq]
          simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, UScalarTy.U32_numBits_eq]
          apply Nat.mod_eq_of_lt
          have : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
          omega
        refine ⟨?_, ?_⟩
        · intro l x found named
          rw [labelsEq, alloc.vec.Vec.set_val_eq, List.getElem?_set] at found
          split at found
          · obtain rfl := Option.some.inj found
            rename_i here
            refine ⟨i, bi, ba, v, ?_, biAt', isLabel, baAt', vRun, here⟩
            rw [numberVal, startsEq, List.getElem?_append_right (le_refl _)]
            simp
          · obtain ⟨p, ins, a, w, atStart, rest⟩ := held l x found named
            refine ⟨p, ins, a, w, ?_, rest⟩
            rw [startsEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atStart).1]
            exact atStart
        · change starts3.val.length ≤ i'.val
          rw [startsEq]; simp; omega
      · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have nextIndex := add1_ok _ _ advance
          exact ⟨held, by change cur.val.length ≤ i'.val; omega⟩
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out ⟨held, -⟩ step
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          intro failed
          cases failed
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro _
      exact held

end BeamcProofs.Sim.BeamToSsa.LiftF0Split

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift)

/-- The layout of a linked lift is the one `compute_layout` produced for its function. -/
theorem linked_lay {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {f : BeamcCore.Opt.ssa.SsaFunction}
    (lifted : LiftMixed.LinkedLift core f) :
    ∃ (split layout : FnLift), split.fi = lifted.ready.fi ∧
      FnLift.compute_layout split lifted.input = ok layout ∧ lifted.ready.lay = layout.lay := by
  obtain ⟨info, labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun,
    pruneRun, handlerRun, liveRun⟩ := lifted.prepared
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split lifted.input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have liveShape : lifted.ready = { handlers with live := lifted.ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have handled := LiftRowsFixed.Worker.handler_analysis pruned lifted.input (LiftRowsFixed.Same.refl pruned) _
    handlerRun
  have handlersFi : handlers.fi = pruned.fi := handled.2.2.2.2.2.1
  have handlersLay : handlers.lay = pruned.lay := by
    have := LiftEmissionGrowth.Worker.handler_analysis pruned lifted.input (keeps_self' pruned) _ handlerRun
    exact this.1.1
  refine ⟨split, layout, ?_, layoutRun, ?_⟩
  · rw [liveShape]
    change split.fi = handlers.fi
    rw [handlersFi, pruneShape, effectsShape, layoutShape]
  · rw [liveShape]
    change handlers.lay = layout.lay
    rw [handlersLay, pruneShape, effectsShape]
where
  keeps_self' (state : FnLift) : LiftEmissionGrowth.Keeps (2 ^ 32) state state := by
    refine ⟨rfl, le_refl _, .refl _, ⟨fun _ id _ => ?_, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl state, List.prefix_refl _, List.prefix_refl _⟩
    have : id.val < 2 ^ 32 := by scalar_tac
    exact lt_max_of_lt_left this

/-- `compute_layout` starts the X area at the arity (at least three), only raises it, and caps it at
`MAX_REG + 2`: an arity below the cap fits the X area. -/
theorem compute_layout_arity {self : FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {out : FnLift}
    (run : FnLift.compute_layout self input = ok out) (small : self.fi.arity.val ≤ 1026) :
    self.fi.arity.val ≤ out.lay.nx.val := by
  unfold FnLift.compute_layout at run
  obtain ⟨mx, mxRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have start : self.fi.arity.val ≤ mx.val := by
    split at mxRun <;> (obtain rfl := (Result.ok_injective mxRun).symm) <;> scalar_tac
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨grown, -⟩ := SharedRegisters.compute_layout_loop_spec _ _ _ _ _ _ _ loopRun
  have raised : mx.val ≤ mx1.val := grown.1
  obtain ⟨cap, capRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have capVal : cap.val = 1026 := by
    have := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at this
    simp [beamc_core.beam.MAX_REG] at this
    omega
  obtain ⟨nx, nxRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have wide : self.fi.arity.val ≤ nx.val := by
    split at nxRun <;> (obtain rfl := (Result.ok_injective nxRun).symm) <;> omega
  split at run <;> (obtain rfl := (Result.ok_injective run).symm) <;> exact wide

/-- **`EntryLiftFacts.setup`.** On F0 code (simple, non-allocating operands) the synthetic entry has
one parameter per argument, all in the X area, and no register is bound before the entry binder. -/
theorem entryLift_setup {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (small : lifted.ready.fi.arity.val ≤ 1026)
    {entry : U32} {initialized params : FnLift} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity BeamcCore.Opt.ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start) :
    args.val.length = lifted.ready.fi.arity.val ∧ args.val.length ≤ scheduled.lay.nx.val ∧
      ∀ (i : Nat) (id : BeamcCore.Opt.ssa.ValId), scheduled.regs.val[i]? ≠ some (some id) := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨_, _, _, _, _, _, _, _, _, _, readyRegs⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨unbound, initLay, initFi⟩ := LiftLiteral.allocate_unbound readyRegs allocated
  obtain ⟨argsLen, paramsRegs, paramsLay⟩ := LiftLiteral.entry_loop_shape arguments
  obtain ⟨beforeRegs, beforeLay⟩ := LiftLiteral.install_frame installed
  have schedRegs := LiftLiteral.entry_schedule_regs planned
  have schedLay : scheduled.lay = before.lay :=
    congrArg (fun x => x.2.2.2.2.2.2) (LiftStartTables.entry_schedule_effects planned)
  have regsEq : scheduled.regs = initialized.regs := schedRegs.trans (beforeRegs.trans paramsRegs)
  have layEq : scheduled.lay = lifted.ready.lay := schedLay.trans (beforeLay.trans (paramsLay.trans initLay))
  -- the X area covers the arity (frames switch: any Y area, `compute_layout_arity`)
  obtain ⟨split, layout, splitFi, layoutRun, readyLay⟩ := linked_lay lifted
  have wide := compute_layout_arity layoutRun (by rw [splitFi]; exact small)
  rw [splitFi] at wide
  have count : args.val.length = lifted.ready.fi.arity.val := by rw [argsLen, initFi]
  refine ⟨count, ?_, fun i id => by rw [regsEq]; exact unbound i id⟩
  rw [layEq, readyLay, count]
  exact wide

/-- A linked lift of the real program lifts one of its modules. -/
theorem linked_module_mem {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {f : BeamcCore.Opt.ssa.SsaFunction}
    (linked : LiftMixed.LinkedLift core f) : linked.input.m ∈ real.beam.modules.val := by
  obtain ⟨_, _, _, _, atM, _⟩ := linked.origin _ setting.prog
  exact List.mem_of_getElem? atM

/-- **`EntryLiftFacts.width`.** The schedule start has at most one block per instruction. -/
theorem entryLift_width {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {f : BeamcCore.Opt.ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    (fits : lifted.input.m.code.val.length ≤ U32.max) : lifted.start.bstart.val.length ≤ U32.max := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨labels, split, _, splitRun, _, _, sameStarts, _, _, _, _⟩ := LiftF0Split.prepared_frame prepared
  have startStarts : lifted.start.bstart = lifted.ready.bstart :=
    congrArg (fun x => x.2.2.1) lifted.startTables
  obtain ⟨-, -, -, -, len⟩ := LiftF0Split.split_ends_labels
    (self := LiftFunction.initialState lifted.input info labels) rfl rfl splitRun
  rw [startStarts, sameStarts]
  omega

/-- **Named input (E1, #1380 `check_labels`).** A module the label check accepts has an
`Unsigned` operand below `label_count` on every `label` instruction, and no two `label`
instructions carry the same number (`check_labels_bound`, `check_labels_unique`). -/
def LabelDefsF0 : Prop :=
  ∀ (m : beamc_core.beam.BeamModule) dv, beamc_core.beam.validate.check_labels m = ok (.Ok dv) →
    (∀ (k : Nat) (ins : beamc_core.beam.BeamInstr), m.code.val[k]? = some ins →
      ins.opcode = beamc_core.beam.opcodes.OP_LABEL →
      ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val < m.label_count.val) ∧
    ∀ (i j : Nat) (ins ins' : beamc_core.beam.BeamInstr) (w : U64),
      m.code.val[i]? = some ins → ins.opcode = beamc_core.beam.opcodes.OP_LABEL →
      ins.args.val[0]? = some (.Unsigned w) →
      m.code.val[j]? = some ins' → ins'.opcode = beamc_core.beam.opcodes.OP_LABEL →
      ins'.args.val[0]? = some (.Unsigned w) → i = j

private theorem cast_usize_small {w : U64} (h : w.val < 2 ^ 32) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, bits] <;> omega

private theorem cast_u32_small {w : U64} (h : w.val < 2 ^ 32) : (UScalar.cast .U32 w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.U32_numBits_eq]
  omega

/-- **`EntryLiftFacts.entryBlock`.** The block the entry label names starts at the entry label. -/
theorem entryLift_entryBlock (labelDefs : LabelDefsF0) {World : Type} {runtime : BeamcProofs.Spec.Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {f : BeamcCore.Opt.ssa.SsaFunction} (linked : LiftMixed.LinkedLift core f)
    (entryLabel : ∃ ins : beamc_core.beam.BeamInstr,
      linked.input.m.code.val[linked.ready.fi.info_idx.val + 1]? = some ins ∧
        ins.opcode = beamc_core.beam.opcodes.OP_LABEL)
    (label : U32) (b : Usize)
    (readRun : LiftLiteral.readEntryLabel linked.input linked.ready.fi.info_idx = ok label)
    (named : LiftHandlerAnalysis.LabelBlock linked.ready label b) :
    ∃ index : Usize, linked.ready.bstart.val[b.val]? = some index ∧
      index.val = linked.ready.fi.info_idx.val + 1 := by
  obtain ⟨info, prepared⟩ := linked.prepared
  obtain ⟨labs, split, labelRun, splitRun, _, _, sameStarts, _, sameLabels, _, _⟩ :=
    LiftF0Split.prepared_frame prepared
  have mem := linked_module_mem setting linked
  -- the module's labels are well formed
  obtain ⟨bytes, d, decodedRun, hd⟩ := real.decoded _ mem
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
  obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
  obtain ⟨unsignedAll, uniqueAll⟩ := labelDefs d dv hl
  have codeEq : linked.input.m.code = d.code := by rw [hd]; rfl
  have countEq : linked.input.m.label_count = d.label_count := by rw [hd]; rfl
  -- the split's label table
  have unset : ∀ (l : Nat) (x : U32),
      (LiftFunction.initialState linked.input info labs).label_block.val[l]? = some x →
        x = BeamcCore.Lift.ssa.program.NONE := by
    intro l x found
    have resizeSpec := alloc.vec.Vec.resize_spec Std.core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize linked.input.m.label_count) BeamcCore.Lift.ssa.program.NONE rfl
    rw [labelRun] at resizeSpec
    have contents := (WP.spec_ok labs).mp resizeSpec
    change labs.val[l]? = some x at found
    rw [contents] at found
    simp [List.resize, List.getElem?_replicate] at found
    exact found.2.symm
  have table := LiftF0Split.split_label_table (self := LiftFunction.initialState linked.input info labs)
    rfl unset (codeFits _ mem) splitRun
  obtain ⟨x, xAt, xNe, bx⟩ := named
  rw [sameLabels] at xAt
  obtain ⟨p, ins, a, w, pAt, insAt, op, argAt, uvalRun, castEq⟩ := table _ _ xAt xNe
  -- the entry label
  obtain ⟨ins1, ins1At, op1⟩ := entryLabel
  unfold LiftLiteral.readEntryLabel at readRun
  obtain ⟨pc, pcRun, readRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp readRun
  obtain ⟨ins2, ins2Run, readRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp readRun
  obtain ⟨a1, a1Run, readRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp readRun
  obtain ⟨v, vRun, readRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp readRun
  obtain rfl := (Result.ok_injective readRun).symm
  have pcV := BeamcProofs.Ssa.add1_ok _ _ pcRun
  obtain ⟨ins2In, ins2Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ins2Run
  have ins2At : linked.input.m.code.val[pc.val]? = some ins2 := by
    rw [ins2Eq]; exact List.getElem?_eq_getElem ins2In
  rw [pcV, ins1At] at ins2At
  obtain rfl : ins1 = ins2 := Option.some.inj ins2At
  obtain ⟨a1In, a1Eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1Run
  have a1At : ins1.args.val[0]? = some a1 := by rw [a1Eq]; exact List.getElem?_eq_getElem a1In
  rw [codeEq] at ins1At insAt
  obtain ⟨w1, arg1, w1Small⟩ := unsignedAll _ _ ins1At op1
  obtain ⟨w2, arg2, w2Small⟩ := unsignedAll _ _ insAt op
  rw [a1At] at arg1
  obtain rfl := Option.some.inj arg1
  rw [argAt] at arg2
  obtain rfl := Option.some.inj arg2
  simp only [BeamcCore.Lift.ssa.lift.uval] at vRun uvalRun
  obtain rfl := (Result.ok_injective vRun).symm
  obtain rfl := (Result.ok_injective uvalRun).symm
  have countSmall : d.label_count.val < 2 ^ 32 := by
    have := d.label_count.hBounds
    simpa using this
  have same : v = w := by
    apply UScalar.eq_of_val_eq
    rw [← cast_usize_small (by omega : w.val < 2 ^ 32), castEq, cast_u32_small (by omega)]
  subst same
  have pEq := uniqueAll _ _ _ _ _ insAt op argAt ins1At op1 a1At
  refine ⟨p, ?_, pEq⟩
  rw [sameStarts, bx]
  exact pAt

end BeamcProofs.Top.LiftHopGeneric
