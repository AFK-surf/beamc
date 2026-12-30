import BeamcProofs.Sim.BeamToSsa.LiftTypeSolution

/-! # Where the type bits after an instruction come from

`transfer_bits`: a type bit the analysis keeps after an instruction was tested by it, or belongs to the value it
moves, or was there before in a register the instruction neither writes nor clears (`Carried`; `trim` renumbers the
Y registers). `forget_bits` is the same for the facts on a failure edge. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftTypeFlow

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

set_option maxHeartbeats 1000000

/-- Register `id` has type bit `k`. -/
def Bit (types : List U16) (id k : Nat) : Prop := ∃ x, types[id]? = some x ∧ x.bv.getLsbD k = true

theorem no_bit {k : Nat} : ¬ (0#u16 : U16).bv.getLsbD k = true := by
  intro on
  first
    | (simp at on; done)
    | (change (0#16).getLsbD k = true at on
       simp at on)

theorem bit_set {types : List U16} {i id k : Nat} {v : U16} (bit : Bit (types.set i v) id k) :
    (id = i ∧ v.bv.getLsbD k = true) ∨ (id ≠ i ∧ Bit types id k) := by
  obtain ⟨x, found, on⟩ := bit
  by_cases here : i = id
  · subst here
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.length_set] at inside
    rw [List.getElem?_set_self inside] at found
    obtain rfl := Option.some.inj found
    exact .inl ⟨rfl, on⟩
  · rw [List.getElem?_set_ne here] at found
    exact .inr ⟨fun same => here same.symm, x, found, on⟩

theorem slice_update {α : Type} {rows after : Slice α} {i : Usize} {x : α}
    (run : Slice.update rows i x = ok after) : after.val = rows.val.set i.val x := by
  unfold Slice.update at run
  split at run
  · simp at run
  · rw [← Result.ok_injective run, Slice.from_val]

theorem cast_usize (r : U32) : (UScalar.cast .Usize r : Usize).val = r.val := by simp

/-! ## Clearing registers -/

theorem clear_x {types out : Slice U16} {nx x : Usize}
    (run : FnLift.transfer_types_loop0 types nx x = ok out) (id k : Nat) (bit : Bit out.val id k) :
    Bit types.val id k ∧ ¬ (x.val ≤ id ∧ id < nx.val) := by
  unfold FnLift.transfer_types_loop0 at run
  refine loop_relates _ (fun (c : Slice U16 × Usize) (out : Slice U16) => ∀ id k, Bit out.val id k →
    Bit c.1.val id k ∧ ¬ (c.2.val ≤ id ∧ id < nx.val)) ?_ ?_ (x := (types, x)) run id k bit
  · rintro ⟨types, x⟩ ⟨types', x'⟩ out step later id k bit
    simp only [FnLift.transfer_types_loop0.body] at step
    split at step
    · obtain ⟨_, updated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have next := LiftF0Rows.usize_add_val succ
      have one : (1#usize).val = 1 := rfl
      obtain ⟨before, outside⟩ := later id k bit
      dsimp only at before outside ⊢
      rw [slice_update updated] at before
      rcases bit_set before with ⟨-, on⟩ | ⟨other, before⟩
      · exact absurd on no_bit
      · exact ⟨before, by omega⟩
    · cases Result.ok_injective step
  · rintro ⟨types, x⟩ out step id k bit
    simp only [FnLift.transfer_types_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have past : ¬ x.val < nx.val := past
      exact ⟨bit, by dsimp only; omega⟩

/-- The Y window after clearing it or moving it down by `trim`, from register `y` on. -/
theorem shift_y {b : Bool} {types out : Slice U16} {nx ny trim y : Usize}
    (run : FnLift.transfer_types_loop1 b types nx ny trim y = ok out) (id k : Nat) (bit : Bit out.val id k) :
    (Bit types.val id k ∧ (id < nx.val + y.val ∨ nx.val + ny.val ≤ id)) ∨
      (b = false ∧ nx.val + y.val ≤ id ∧ id + trim.val < nx.val + ny.val ∧ Bit types.val (id + trim.val) k) := by
  unfold FnLift.transfer_types_loop1 at run
  refine loop_relates _ (fun (c : Slice U16 × Usize) (out : Slice U16) => ∀ id k, Bit out.val id k →
    (Bit c.1.val id k ∧ (id < nx.val + c.2.val ∨ nx.val + ny.val ≤ id)) ∨
      (b = false ∧ nx.val + c.2.val ≤ id ∧ id + trim.val < nx.val + ny.val ∧ Bit c.1.val (id + trim.val) k))
    ?_ ?_ (x := (types, y)) run id k bit
  · rintro ⟨types, y⟩ ⟨types', y'⟩ out step later id k bit
    simp only [FnLift.transfer_types_loop1.body] at step
    split at step
    · rename_i inside
      have inside : y.val < ny.val := inside
      obtain ⟨v, valueRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨slot, slotRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, updated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have next := LiftF0Rows.usize_add_val succ
      have slotIs := LiftF0Rows.usize_add_val slotRun
      have one : (1#usize).val = 1 := rfl
      have value : ∀ k, v.bv.getLsbD k = true →
          b = false ∧ y.val + trim.val < ny.val ∧ Bit types.val (nx.val + y.val + trim.val) k := by
        intro k on
        cases b with
        | true =>
          simp only [ite_true] at valueRun
          obtain rfl := Result.ok_injective valueRun
          exact absurd on no_bit
        | false =>
          simp only [Bool.false_eq_true, ite_false] at valueRun
          obtain ⟨sum, sumRun, valueRun⟩ := (bind_eq_ok _ _ _).mp valueRun
          have sumIs := LiftF0Rows.usize_add_val sumRun
          split at valueRun
          · rename_i small
            have small : sum.val < ny.val := small
            obtain ⟨a, aRun, valueRun⟩ := (bind_eq_ok _ _ _).mp valueRun
            obtain ⟨c, cRun, read⟩ := (bind_eq_ok _ _ _).mp valueRun
            have aIs := LiftF0Rows.usize_add_val aRun
            have cIs := LiftF0Rows.usize_add_val cRun
            have position : nx.val + y.val + trim.val = c.val := by omega
            exact ⟨rfl, by omega, v, by rw [position]; exact slice_read read, on⟩
          · obtain rfl := Result.ok_injective valueRun
            exact absurd on no_bit
      have result := later id k bit
      dsimp only at result ⊢
      rw [slice_update updated] at result
      rcases result with ⟨before, side⟩ | ⟨off, low, high, before⟩
      · rcases bit_set before with ⟨here, on⟩ | ⟨other, before⟩
        · obtain ⟨off, small, source⟩ := value k on
          have position : id + trim.val = nx.val + y.val + trim.val := by omega
          exact .inr ⟨off, by omega, by omega, by rw [position]; exact source⟩
        · exact .inl ⟨before, by omega⟩
      · rcases bit_set before with ⟨here, _⟩ | ⟨_, before⟩
        · omega
        · exact .inr ⟨off, by omega, high, before⟩
    · cases Result.ok_injective step
  · rintro ⟨types, y⟩ out step id k bit
    simp only [FnLift.transfer_types_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have past : ¬ y.val < ny.val := past
      exact .inl ⟨bit, by dsimp only; omega⟩

/-! ## Written registers -/

theorem forget_kills {e : GuardEffect} {types : Slice U16} {out : alloc.vec.Vec U32 × Slice U16} {j : Usize}
    (run : FnLift.forget_writes_loop0 e types j = ok out) :
    out.1 = e.defs ∧ ∀ id k, Bit out.2.val id k →
      Bit types.val id k ∧ ∀ m r, j.val ≤ m → e.kills.val[m]? = some r → r.val ≠ id := by
  unfold FnLift.forget_writes_loop0 at run
  refine loop_relates _ (fun (c : Slice U16 × Usize) (out : alloc.vec.Vec U32 × Slice U16) => out.1 = e.defs ∧
    ∀ id k, Bit out.2.val id k →
      Bit c.1.val id k ∧ ∀ m r, c.2.val ≤ m → e.kills.val[m]? = some r → r.val ≠ id) ?_ ?_ (x := (types, j)) run
  · rintro ⟨types, j⟩ ⟨types', j'⟩ out step ⟨same, later⟩
    simp only [FnLift.forget_writes_loop0.body] at step
    split at step
    · obtain ⟨r, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨slot, castRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, updated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have slotIs : slot.val = r.val := by rw [← Result.ok_injective castRun, cast_usize]
      have next := LiftF0Rows.usize_add_val succ
      have one : (1#usize).val = 1 := rfl
      refine ⟨same, fun id k bit => ?_⟩
      obtain ⟨before, outside⟩ := later id k bit
      dsimp only at before outside ⊢
      rw [slice_update updated] at before
      rcases bit_set before with ⟨-, on⟩ | ⟨other, before⟩
      · exact absurd on no_bit
      · refine ⟨before, fun m r' low found => ?_⟩
        by_cases here : m = j.val
        · rw [here, vec_read read] at found
          obtain rfl := Option.some.inj found
          omega
        · exact outside m r' (by omega) found
    · cases Result.ok_injective step
  · rintro ⟨types, j⟩ out step
    simp only [FnLift.forget_writes_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have past : ¬ j.val < e.kills.val.length := by simpa [alloc.vec.Vec.len] using past
      refine ⟨rfl, fun id k bit => ⟨bit, fun m r low found => ?_⟩⟩
      have inside := (List.getElem?_eq_some_iff.mp found).1
      dsimp only at low
      omega

theorem forget_defs {v : alloc.vec.Vec U32} {types out : Slice U16} {j : Usize}
    (run : FnLift.forget_writes_loop1 v types j = ok out) (id k : Nat) (bit : Bit out.val id k) :
    Bit types.val id k ∧ ∀ m r, j.val ≤ m → v.val[m]? = some r → r.val ≠ id := by
  unfold FnLift.forget_writes_loop1 at run
  refine loop_relates _ (fun (c : Slice U16 × Usize) (out : Slice U16) => ∀ id k, Bit out.val id k →
    Bit c.1.val id k ∧ ∀ m r, c.2.val ≤ m → v.val[m]? = some r → r.val ≠ id) ?_ ?_ (x := (types, j)) run id k bit
  · rintro ⟨types, j⟩ ⟨types', j'⟩ out step later id k bit
    simp only [FnLift.forget_writes_loop1.body] at step
    split at step
    · obtain ⟨r, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨slot, castRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, updated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have slotIs : slot.val = r.val := by rw [← Result.ok_injective castRun, cast_usize]
      have next := LiftF0Rows.usize_add_val succ
      have one : (1#usize).val = 1 := rfl
      obtain ⟨before, outside⟩ := later id k bit
      dsimp only at before outside ⊢
      rw [slice_update updated] at before
      rcases bit_set before with ⟨-, on⟩ | ⟨other, before⟩
      · exact absurd on no_bit
      · refine ⟨before, fun m r' low found => ?_⟩
        by_cases here : m = j.val
        · rw [here, vec_read read] at found
          obtain rfl := Option.some.inj found
          omega
        · exact outside m r' (by omega) found
    · cases Result.ok_injective step
  · rintro ⟨types, j⟩ out step id k bit
    simp only [FnLift.forget_writes_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have past : ¬ j.val < v.val.length := by simpa [alloc.vec.Vec.len] using past
      refine ⟨bit, fun m r low found => ?_⟩
      have inside := (List.getElem?_eq_some_iff.mp found).1
      dsimp only at low
      omega

/-- **The facts without an instruction's writes**: a bit that is left was there, in a register that is not
written. -/
theorem forget_bits {e : GuardEffect} {types out : Slice U16} (run : FnLift.forget_writes e types = ok out)
    {id k : Nat} (bit : Bit out.val id k) :
    Bit types.val id k ∧ (∀ r ∈ e.kills.val, r.val ≠ id) ∧ ∀ r ∈ e.defs.val, r.val ≠ id := by
  unfold FnLift.forget_writes at run
  obtain ⟨⟨v, mid⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  have run : FnLift.forget_writes_loop1 v mid 0#usize = ok out := run
  obtain ⟨same, kills⟩ := forget_kills first
  have same : v = e.defs := same
  subst same
  obtain ⟨bit, defs⟩ := forget_defs run id k bit
  obtain ⟨bit, kills⟩ := kills id k bit
  refine ⟨bit, fun r member => ?_, fun r member => ?_⟩
  · obtain ⟨m, inside, rfl⟩ := List.getElem_of_mem member
    exact kills m _ (Nat.zero_le _) (List.getElem?_eq_getElem inside)
  · obtain ⟨m, inside, rfl⟩ := List.getElem_of_mem member
    exact defs m _ (Nat.zero_le _) (List.getElem?_eq_getElem inside)

/-! ## The transfer -/

/-- The end of the transfer: the moved value's facts at the destination, then the tested type. -/
def finish (self : FnLift) (ins : beam.BeamInstr) (moved : U16) (types : Slice U16) : Result (Slice U16) := do
  let o ← FnLift.move_destination self ins
  let types' ←
    match o with
    | none => ok types
    | some dst =>
      do
      let i ← lift (UScalar.cast .Usize dst)
      Slice.update types i moved
  let o1 ← FnLift.tested_register self ins
  match o1 with
  | none => ok types'
  | some p =>
    let (reg, tested) := p
    let i ← lift (UScalar.cast .Usize reg)
    let i1 ← Slice.index_usize types' i
    let i2 ← lift (i1 ||| tested)
    Slice.update types' i i2

/-- Where a bit after the transfer comes from; `Before` is what is left without the move and the test. -/
def From (self : FnLift) (ins : beam.BeamInstr) (moved : U16) (Before : Prop) (id k : Nat) : Prop :=
  (∃ r t, FnLift.tested_register self ins = ok (some (r, t)) ∧ r.val = id ∧ t.bv.getLsbD k = true) ∨
  (∃ d, FnLift.move_destination self ins = ok (some d) ∧ d.val = id ∧ moved.bv.getLsbD k = true) ∨
  (Before ∧ ∀ d, FnLift.move_destination self ins = ok (some d) → d.val ≠ id)

theorem finish_bits {self : FnLift} {ins : beam.BeamInstr} {moved : U16} {types out : Slice U16}
    (run : finish self ins moved types = ok out) {id k : Nat} (bit : Bit out.val id k) :
    From self ins moved (Bit types.val id k) id k := by
  unfold finish at run
  obtain ⟨o, destination, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨mid, movedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨o1, testedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have middle : Bit mid.val id k → From self ins moved (Bit types.val id k) id k := by
    intro bit
    cases o with
    | none =>
      obtain rfl := Result.ok_injective movedRun
      refine .inr (.inr ⟨bit, fun d there => ?_⟩)
      rw [destination] at there
      cases Result.ok_injective there
    | some d =>
      obtain ⟨slot, castRun, updated⟩ := (bind_eq_ok _ _ _).mp movedRun
      have slotIs : slot.val = d.val := by rw [← Result.ok_injective castRun, cast_usize]
      rw [slice_update updated] at bit
      rcases bit_set bit with ⟨here, on⟩ | ⟨other, before⟩
      · exact .inr (.inl ⟨d, destination, by omega, on⟩)
      · refine .inr (.inr ⟨before, fun d' there => ?_⟩)
        rw [destination] at there
        obtain rfl := Option.some.inj (Result.ok_injective there)
        omega
  cases o1 with
  | none =>
    obtain rfl := Result.ok_injective run
    exact middle bit
  | some p =>
    obtain ⟨r, t⟩ := p
    obtain ⟨slot, castRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨old, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨both, orRun, updated⟩ := (bind_eq_ok _ _ _).mp run
    have slotIs : slot.val = r.val := by rw [← Result.ok_injective castRun, cast_usize]
    rw [slice_update updated] at bit
    rcases bit_set bit with ⟨here, on⟩ | ⟨-, before⟩
    · have on : (old.bv ||| t.bv).getLsbD k = true := by
        rw [← Result.ok_injective orRun] at on
        exact on
      rw [BitVec.getLsbD_or, Bool.or_eq_true] at on
      rcases on with on | on
      · exact middle ⟨old, by rw [here]; exact slice_read read, on⟩
      · exact .inl ⟨r, t, testedRun, by omega, on⟩
    · exact middle before

/-- The bit was there before the instruction, in a register it does not clear. The Y registers move down by the
row's `trim`. -/
structure Carried (e : GuardEffect) (nx ny : Nat) (types : List U16) (id k : Nat) : Prop where
  x : id < nx → e.kill_x = false
  y : nx ≤ id → id < nx + ny → e.kill_y = false ∧ id + e.trim.val < nx + ny ∧ Bit types (id + e.trim.val) k
  others : id < nx ∨ nx + ny ≤ id → Bit types id k

/-- **A type bit after an instruction** was tested by it, belongs to the moved value, or was carried over in a
register it does not write. -/
theorem transfer_bits {self : FnLift} {input : LiftInput} {idx : Usize} {ins : beam.BeamInstr} {e : GuardEffect}
    {types out : Slice U16} (atIndex : input.m.code.val[idx.val]? = some ins)
    (run : FnLift.transfer_types self input idx e types = ok out) {id k : Nat} (bit : Bit out.val id k) :
    ∃ moved, FnLift.move_source_type self ins types = ok moved ∧
      From self ins moved (Carried e self.lay.nx.val self.lay.ny.val types.val id k ∧
        (∀ r ∈ e.kills.val, r.val ≠ id) ∧ ∀ r ∈ e.defs.val, r.val ≠ id) id k := by
  unfold FnLift.transfer_types at run
  obtain ⟨ins', read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Option.some.inj ((vec_read read).symm.trans atIndex)
  obtain ⟨nx, nxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, nyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨moved, movedRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have nxIs : nx.val = self.lay.nx.val := by rw [← Result.ok_injective nxRun, cast_usize]
  have nyIs : ny.val = self.lay.ny.val := by rw [← Result.ok_injective nyRun, cast_usize]
  refine ⟨moved, movedRun, ?_⟩
  have close : ∀ {mid after : Slice U16},
      (∀ id k, Bit mid.val id k → Carried e self.lay.nx.val self.lay.ny.val types.val id k) →
      FnLift.forget_writes e mid = ok after → finish self ins' moved after = ok out →
      From self ins' moved (Carried e self.lay.nx.val self.lay.ny.val types.val id k ∧
        (∀ r ∈ e.kills.val, r.val ≠ id) ∧ ∀ r ∈ e.defs.val, r.val ≠ id) id k := by
    intro mid after carried forget final
    rcases finish_bits final bit with tested | moved | ⟨before, other⟩
    · exact .inl tested
    · exact .inr (.inl moved)
    · obtain ⟨before, kills, defs⟩ := forget_bits forget before
      exact .inr (.inr ⟨⟨carried id k before, kills, defs⟩, other⟩)
  have zero : (0#usize).val = 0 := rfl
  -- the Y window, from facts whose X registers are as `mid`
  have window : ∀ {mid after : Slice U16} {trim : Usize} {b : Bool}, trim.val = e.trim.val → b = e.kill_y →
      FnLift.transfer_types_loop1 b mid nx ny trim 0#usize = ok after →
      (∀ id k, Bit mid.val id k → (id < nx.val → e.kill_x = false) ∧ Bit types.val id k) →
      ∀ id k, Bit after.val id k → Carried e self.lay.nx.val self.lay.ny.val types.val id k := by
    intro mid after trim b trimIs bIs shifted before id k bit
    rcases shift_y shifted id k bit with ⟨was, side⟩ | ⟨off, low, high, was⟩
    · obtain ⟨clear, was⟩ := before id k was
      exact ⟨fun inX => clear (by omega), fun low high => by omega, fun _ => was⟩
    · refine ⟨fun inX => by omega, fun _ _ => ⟨bIs ▸ off, by omega, ?_⟩, fun side => by omega⟩
      rw [← trimIs]
      exact (before _ k was).2
  have still : e.kill_y = false → e.trim.val = 0 → ∀ {mid : Slice U16},
      (∀ id k, Bit mid.val id k → (id < nx.val → e.kill_x = false) ∧ Bit types.val id k) →
      ∀ id k, Bit mid.val id k → Carried e self.lay.nx.val self.lay.ny.val types.val id k := by
    intro off none' mid before id k bit
    obtain ⟨clear, was⟩ := before id k bit
    exact ⟨fun inX => clear (by omega), fun _ high => ⟨off, by omega, by rw [none']; exact was⟩, fun _ => was⟩
  have trimZero : ¬ e.trim > 0#u32 → e.trim.val = 0 := by
    intro small
    have small : ¬ (0#u32 : U32).val < e.trim.val := small
    have none' : (0#u32 : U32).val = 0 := rfl
    omega
  split at run
  · obtain ⟨cleared, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have before : ∀ id k, Bit cleared.val id k → (id < nx.val → e.kill_x = false) ∧ Bit types.val id k := by
      intro id k bit
      obtain ⟨was, outside⟩ := clear_x clearRun id k bit
      exact ⟨fun inX => absurd ⟨by omega, inX⟩ outside, was⟩
    split at run
    · obtain ⟨trim, trimRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨shifted, shiftRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨after, forget, run⟩ := (bind_eq_ok _ _ _).mp run
      exact close (window (by rw [← Result.ok_injective trimRun, cast_usize]) rfl shiftRun before) forget run
    · rename_i keepY
      have keepY : e.kill_y = false := by simpa using keepY
      split at run
      · obtain ⟨trim, trimRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨shifted, shiftRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨after, forget, run⟩ := (bind_eq_ok _ _ _).mp run
        have shiftRun : FnLift.transfer_types_loop1 e.kill_y cleared nx ny trim 0#usize = ok shifted := shiftRun
        exact close (window (by rw [← Result.ok_injective trimRun, cast_usize]) rfl shiftRun before) forget run
      · rename_i noTrim
        obtain ⟨after, forget, run⟩ := (bind_eq_ok _ _ _).mp run
        exact close (still keepY (trimZero noTrim) before) forget run
  · rename_i keepX
    have keepX : e.kill_x = false := by simpa using keepX
    have before : ∀ id k, Bit types.val id k → (id < nx.val → e.kill_x = false) ∧ Bit types.val id k :=
      fun _ _ was => ⟨fun _ => keepX, was⟩
    split at run
    · obtain ⟨trim, trimRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨shifted, shiftRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨after, forget, run⟩ := (bind_eq_ok _ _ _).mp run
      have shiftRun : FnLift.transfer_types_loop1 e.kill_y types nx ny trim 0#usize = ok shifted := shiftRun
      exact close (window (by rw [← Result.ok_injective trimRun, cast_usize]) rfl shiftRun before) forget run
    · rename_i keepY
      have keepY : e.kill_y = false := by simpa using keepY
      split at run
      · obtain ⟨trim, trimRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨shifted, shiftRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨after, forget, run⟩ := (bind_eq_ok _ _ _).mp run
        have shiftRun : FnLift.transfer_types_loop1 e.kill_y types nx ny trim 0#usize = ok shifted := shiftRun
        exact close (window (by rw [← Result.ok_injective trimRun, cast_usize]) rfl shiftRun before) forget run
      · rename_i noTrim
        obtain ⟨after, forget, run⟩ := (bind_eq_ok _ _ _).mp run
        exact close (still keepY (trimZero noTrim) before) forget run

end BeamcProofs.Sim.BeamToSsa.LiftTypeFlow
