import BeamcProofs.Sim.BeamToSsa.LiftPruneGood
import BeamcProofs.Sim.BeamToSsa.LiftF0Block

/-! # The lifter's register-type analysis: joins and one instruction

`prune_guard_failures` is a forward must-analysis: every block has an entry (one set of type bits per register)
that only loses bits, and a block whose entry changes is visited again. This file has the order on facts, what a
join (`merge_types`) does, and what one visited instruction leaves behind (`Visit`): its failure targets and its
handler are entered with no more than the facts on that edge, and its `bif_total` mark is the type test on the
facts before it. `LiftTypeSolution` carries this through the worklist.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftTypeFlow

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

/-! ## The order on facts -/

/-- Every type bit of `x` is a bit of `y`. -/
def Has (x y : U16) : Prop := ∀ k, x.bv.getLsbD k = true → y.bv.getLsbD k = true

theorem Has.refl (x : U16) : Has x x := fun _ bit => bit

theorem Has.trans {x y z : U16} (first : Has x y) (second : Has y z) : Has x z :=
  fun k bit => second k (first k bit)

theorem has_and_left (x y : U16) : Has (x &&& y) x := by
  intro k bit
  have both : (x.bv &&& y.bv).getLsbD k = true := bit
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at both
  exact both.1

theorem has_and_right (x y : U16) : Has (x &&& y) y := by
  intro k bit
  have both : (x.bv &&& y.bv).getLsbD k = true := bit
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at both
  exact both.2

/-- The analysis's test `types & ty == ty`. -/
theorem has_of_test {x ty : U16} (test : x &&& ty = ty) : Has ty x := by
  have held := has_and_left x ty
  rwa [test] at held

/-- `a` knows no more than `b`: every register of `a` is a register of `b` with at least its bits. -/
def Fewer (a b : List U16) : Prop :=
  ∀ (i : Nat) (x : U16), a[i]? = some x → ∃ y, b[i]? = some y ∧ Has x y

theorem Fewer.refl (a : List U16) : Fewer a a := fun _ x at' => ⟨x, at', Has.refl x⟩

theorem Fewer.trans {a b c : List U16} (first : Fewer a b) (second : Fewer b c) : Fewer a c := by
  intro i x at'
  obtain ⟨y, atY, xy⟩ := first i x at'
  obtain ⟨z, atZ, yz⟩ := second i y atY
  exact ⟨z, atZ, xy.trans yz⟩

/-! ## Reading and writing one slot -/

theorem slice_read {α : Type} {rows : Slice α} {i : Usize} {x : α} (read : Slice.index_usize rows i = ok x) :
    rows.val[i.val]? = some x := by
  unfold Slice.index_usize at read
  have same : rows[i]? = rows.val[i.val]? := rfl
  rw [same] at read
  cases found : rows.val[i.val]? with
  | none => simp [found] at read
  | some y =>
    simp only [found] at read
    exact congrArg some (Result.ok_injective read)

theorem vec_read {α : Type} {rows : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) rows i = ok x) :
    rows.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

theorem slice_mut {α : Type} {rows : Slice α} {i : Usize} {old : α} {back : α → Slice α}
    (read : Slice.index_mut_usize rows i = ok (old, back)) :
    rows.val[i.val]? = some old ∧ ∀ x, (back x).val = rows.val.set i.val x := by
  unfold Slice.index_mut_usize at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  exact ⟨slice_read indexed, fun x => Slice.set_val_eq _ _ _⟩

theorem vec_mut {α : Type} {rows : alloc.vec.Vec α} {i : Usize} {old : α} {back : α → alloc.vec.Vec α}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) rows i = ok (old, back)) :
    rows.val[i.val]? = some old ∧ ∀ x, (back x).val = rows.val.set i.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  exact ⟨vec_read indexed, fun x => alloc.vec.Vec.set_val_eq _ _ _⟩

theorem vec_push {α : Type} {rows after : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push rows x = ok after) :
    after.val = rows.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · simp at run
    subst run
    simp
  · simp at run

theorem to_vec_val {s : Slice U16} {v : alloc.vec.Vec U16}
    (run : alloc.slice.Slice.to_vec core.clone.CloneU16 s = ok v) : v.val = s.val := by
  have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneU16 s (fun _ _ => rfl)
  rw [run] at spec
  have same : s = v.slice := (WP.spec_ok v).mp spec
  rw [same]
  rfl

/-! ## Joins -/

/-- The loop of a join: bitwise and, and `changed` when a register lost a bit. -/
theorem merge_loop {incoming : Slice U16} {old new : alloc.vec.Vec U16} {changed : Bool}
    (run : FnLift.merge_types_loop incoming old false 0#usize = ok (new, changed)) :
    Fewer new.val old.val ∧ Fewer new.val incoming.val ∧ (changed = false → new.val = old.val) := by
  unfold FnLift.merge_types_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : alloc.vec.Vec U16 × Bool × Usize) => Fewer c.1.val old.val ∧
      (∀ (i : Nat) (x : U16), i < c.2.2.val → c.1.val[i]? = some x →
        ∃ y, incoming.val[i]? = some y ∧ Has x y) ∧
      (c.2.1 = false → c.1.val = old.val))
    (fun (out : alloc.vec.Vec U16 × Bool) => Fewer out.1.val old.val ∧ Fewer out.1.val incoming.val ∧
      (out.2 = false → out.1.val = old.val)) ?_ ?_ _ _ ?_ run
  · rintro ⟨now, changed, r⟩ next ⟨below, joined, same⟩ step
    simp only [FnLift.merge_types_loop.body] at step
    split at step
    · obtain ⟨x, readX, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨y, readY, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨x', back⟩, slot, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r', succ, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have atX := vec_read readX
      have atY := slice_read readY
      obtain ⟨-, written⟩ := vec_mut slot
      have next : r'.val = r.val + 1 := LiftF0Rows.usize_add_val succ
      have inside : r.val < now.val.length := (List.getElem?_eq_some_iff.mp atX).1
      dsimp only at below joined same ⊢
      rw [written]
      refine ⟨?_, ?_, ?_⟩
      · refine Fewer.trans ?_ below
        intro i z atZ
        by_cases here : r.val = i
        · subst here
          rw [List.getElem?_set_self inside] at atZ
          obtain rfl := Option.some.inj atZ
          exact ⟨x, atX, has_and_left x y⟩
        · rw [List.getElem?_set_ne here] at atZ
          exact ⟨z, atZ, Has.refl z⟩
      · intro i z before atZ
        by_cases here : r.val = i
        · subst here
          rw [List.getElem?_set_self inside] at atZ
          obtain rfl := Option.some.inj atZ
          exact ⟨y, atY, has_and_right x y⟩
        · rw [List.getElem?_set_ne here] at atZ
          exact joined i z (by omega) atZ
      · intro unchanged
        obtain ⟨before, kept⟩ := Bool.or_eq_false_iff.mp unchanged
        have equal : x &&& y = x := by simpa using kept
        rw [equal, ← same before]
        exact List.ext_getElem? fun i => by
          by_cases here : r.val = i
          · subst here
            rw [List.getElem?_set_self inside, atX]
          · rw [List.getElem?_set_ne here]
    · cases Result.ok_injective step
  · rintro ⟨now, changed, r⟩ final ⟨below, joined, same⟩ step
    simp only [FnLift.merge_types_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i finished
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨below, fun i x at' => joined i x ?_ at', same⟩
      have inside : i < now.val.length := (List.getElem?_eq_some_iff.mp at').1
      have length : ¬ r.val < now.val.length := by simpa [alloc.vec.Vec.len] using finished
      dsimp only
      omega
  · exact ⟨Fewer.refl _, fun i x before => absurd before (by simp), fun _ => rfl⟩

abbrev Entries := List (Option (alloc.vec.Vec U16))

/-- Block `b` is entered with no more than `facts`. -/
def Enters (entries : Entries) (b : Nat) (facts : List U16) : Prop :=
  ∃ t, entries[b]? = some (some t) ∧ Fewer t.val facts

/-- Entries only lose facts, and a block whose entry is new or changed is queued. -/
def Grows (old new : Entries) (work work' : List Usize) : Prop :=
  old.length = new.length ∧ ∃ more, work' = work ++ more ∧
    (∀ (b : Nat) (t : alloc.vec.Vec U16), new[b]? = some (some t) →
      old[b]? = some (some t) ∨ ∃ u ∈ more, u.val = b) ∧
    ∀ (b : Nat) (t : alloc.vec.Vec U16), old[b]? = some (some t) →
      ∃ t', new[b]? = some (some t') ∧ Fewer t'.val t.val

theorem Grows.refl (entries : Entries) (work : List Usize) : Grows entries entries work work :=
  ⟨rfl, [], (List.append_nil _).symm, fun _ _ at' => .inl at', fun _ t at' => ⟨t, at', Fewer.refl _⟩⟩

theorem Grows.trans {a b c : Entries} {u v w : List Usize} (first : Grows a b u v) (second : Grows b c v w) :
    Grows a c u w := by
  obtain ⟨len1, more1, rfl, back1, down1⟩ := first
  obtain ⟨len2, more2, rfl, back2, down2⟩ := second
  refine ⟨len1.trans len2, more1 ++ more2, List.append_assoc _ _ _, ?_, ?_⟩
  · intro i t at'
    rcases back2 i t at' with old | ⟨x, member, same⟩
    · rcases back1 i t old with older | ⟨x, member, same⟩
      · exact .inl older
      · exact .inr ⟨x, List.mem_append_left _ member, same⟩
    · exact .inr ⟨x, List.mem_append_right _ member, same⟩
  · intro i t at'
    obtain ⟨t1, at1, less1⟩ := down1 i t at'
    obtain ⟨t2, at2, less2⟩ := down2 i t1 at1
    exact ⟨t2, at2, less2.trans less1⟩

theorem Enters.grows {old new : Entries} {work work' : List Usize} {b : Nat} {facts : List U16}
    (enters : Enters old b facts) (grows : Grows old new work work') : Enters new b facts := by
  obtain ⟨t, at', less⟩ := enters
  obtain ⟨-, _, -, -, down⟩ := grows
  obtain ⟨t', atNew, less'⟩ := down b t at'
  exact ⟨t', atNew, less'.trans less⟩

theorem Enters.weaken {entries : Entries} {b : Nat} {facts more : List U16}
    (enters : Enters entries b facts) (less : Fewer facts more) : Enters entries b more := by
  obtain ⟨t, at', below⟩ := enters
  exact ⟨t, at', below.trans less⟩

/-- **A join** at `block`: its entry is entered with no more than the incoming facts, the others are kept, and it
is queued unless it is unchanged. -/
theorem merge_grows {old : Entries} {entry entry' : Option (alloc.vec.Vec U16)} {incoming : Slice U16}
    {work work' : alloc.vec.Vec Usize} {block : Usize}
    (run : FnLift.merge_types entry incoming work block = ok (entry', work'))
    (at' : old[block.val]? = some entry) :
    Grows old (old.set block.val entry') work.val work'.val ∧
      Enters (old.set block.val entry') block.val incoming.val := by
  have inside : block.val < old.length := (List.getElem?_eq_some_iff.mp at').1
  unfold FnLift.merge_types at run
  cases entry with
  | none =>
    obtain ⟨copy, copied, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨queued, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨⟨by simp, [block], vec_push pushed, ?_, ?_⟩, copy, List.getElem?_set_self inside, ?_⟩
    · intro b t atNew
      by_cases here : block.val = b
      · exact .inr ⟨block, List.mem_singleton.mpr rfl, here⟩
      · rw [List.getElem?_set_ne here] at atNew
        exact .inl atNew
    · intro b t atOld
      by_cases here : block.val = b
      · subst here
        rw [at'] at atOld
        cases atOld
      · exact ⟨t, by rw [List.getElem?_set_ne here]; exact atOld, Fewer.refl _⟩
    · rw [to_vec_val copied]
      exact Fewer.refl _
  | some before =>
    obtain ⟨⟨joined, changed⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨down, incomingDown, same⟩ := merge_loop loops
    have down' : ∀ (b : Nat) (t : alloc.vec.Vec U16), old[b]? = some (some t) →
        ∃ t', (old.set block.val (some joined))[b]? = some (some t') ∧ Fewer t'.val t.val := by
      intro b t atOld
      by_cases here : block.val = b
      · subst here
        rw [at'] at atOld
        obtain rfl := Option.some.inj (Option.some.inj atOld)
        exact ⟨joined, List.getElem?_set_self inside, down⟩
      · exact ⟨t, by rw [List.getElem?_set_ne here]; exact atOld, Fewer.refl _⟩
    cases changed with
    | true =>
      simp only [uncurry_apply_pair, ite_true] at run
      obtain ⟨queued, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      refine ⟨⟨by simp, [block], vec_push pushed, ?_, down'⟩, joined, List.getElem?_set_self inside,
        incomingDown⟩
      intro b t atNew
      by_cases here : block.val = b
      · exact .inr ⟨block, List.mem_singleton.mpr rfl, here⟩
      · rw [List.getElem?_set_ne here] at atNew
        exact .inl atNew
    | false =>
      simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have equal : joined = before := alloc.vec.Vec.ext _ _ (same rfl)
      refine ⟨⟨by simp, [], (List.append_nil _).symm, ?_, down'⟩, joined, List.getElem?_set_self inside,
        incomingDown⟩
      intro b t atNew
      by_cases here : block.val = b
      · subst here
        rw [List.getElem?_set_self inside] at atNew
        obtain rfl := Option.some.inj (Option.some.inj atNew)
        exact .inl (by rw [at', equal])
      · rw [List.getElem?_set_ne here] at atNew
        exact .inl atNew

/-! ## One instruction -/

/-- The facts on an instruction's failure edge: those before it, without the registers it may already have
written. -/
def FailureFacts (row : GuardEffect) (types : Slice U16) (facts : List U16) : Prop :=
  (row.defs.val = [] ∧ row.kills.val = [] ∧ facts = types.val) ∨
    ∃ after, FnLift.forget_writes row types = ok after ∧ facts = after.val

/-- **What the analysis leaves at a visited instruction**, over the final rows and entries. `base` is the lifter's
state before pruning; pruning changes only effect rows. -/
structure Visit (base : FnLift) (input : LiftInput) (unknown : List U16) (rows : List GuardEffect)
    (entries : Entries) (i : Usize) (types types' : Slice U16) (falls : Bool) where
  slot : Usize
  slotIs : i - base.fi.start = ok slot
  row : GuardEffect
  rowAt : rows[slot.val]? = some row
  /-- A marked call's operand has the type its BIF needs. -/
  marked : row.bif_total = true →
    ∃ r ty x, row.bif_type = some (r, ty) ∧ types.val[r.val]? = some x ∧ Has ty x
  edges : row.bif_total = false → ∀ label ∈ row.edges.val, ∃ target facts,
    FnLift.block_of_label base input label i = ok (.Ok target) ∧ FailureFacts row types facts ∧
      Enters entries target.val facts
  handler : ∀ y label isCatch, row.push = some (y, label, isCatch) → ∃ target,
    FnLift.block_of_label base input label i = ok (.Ok target) ∧ Enters entries target.val unknown
  transfer : FnLift.transfer_types base input i row types = ok types'
  fallsIs : falls = !row.terminator

theorem block_of_label_effs (base : FnLift) (rows : alloc.vec.Vec GuardEffect) (input : LiftInput) (label : U32)
    (i : Usize) : FnLift.block_of_label { base with effs := rows } input label i =
      FnLift.block_of_label base input label i := by
  unfold FnLift.block_of_label
  rfl

/-- The transfer reads neither the effect rows nor the mark. -/
theorem transfer_effs (base : FnLift) (rows : alloc.vec.Vec GuardEffect) (input : LiftInput) (i : Usize)
    (row : GuardEffect) (total : Bool) (types : Slice U16) :
    FnLift.transfer_types { base with effs := rows } input i row types =
      FnLift.transfer_types base input i { row with bif_total := total } types := by
  unfold FnLift.transfer_types
  rfl

theorem forget_mark (row : GuardEffect) (total : Bool) (types : Slice U16) :
    FnLift.forget_writes { row with bif_total := total } types = FnLift.forget_writes row types := by
  unfold FnLift.forget_writes
  rfl

/-- The loop over the failure edges, the handler edge, and the mark. -/
theorem instruction_loop {state : FnLift} {input : LiftInput} {i ei : Usize} {unknown types branch : Slice U16}
    {row : GuardEffect} {total : Bool} {entries0 : GuardEntries} {work0 : GuardQueue} {falls : Bool}
    {rows' : alloc.vec.Vec GuardEffect} {types' : Slice U16} {entries' : GuardEntries} {work' : GuardQueue}
    (rowAt : state.effs.val[ei.val]? = some row)
    (run : loop (instructionTypesBody state input i unknown types ei row total branch) (entries0, work0, 0#usize) =
      ok (.Ok falls, rows', types', entries', work')) :
    Grows entries0.val entries'.val work0.val work'.val ∧
    rows'.val = state.effs.val.set ei.val { row with bif_total := total } ∧
    (total = false → ∀ label ∈ row.edges.val, ∃ target,
      FnLift.block_of_label state input label i = ok (.Ok target) ∧ Enters entries'.val target.val branch.val) ∧
    (∀ y label isCatch, row.push = some (y, label, isCatch) → ∃ target,
      FnLift.block_of_label state input label i = ok (.Ok target) ∧ Enters entries'.val target.val unknown.val) ∧
    FnLift.transfer_types state input i row types = ok types' ∧ falls = !row.terminator := by
  refine (BeamcProofs.Opt.Escape.loop_success _
    (fun (c : InstructionTypeCursor) => Grows entries0.val c.1.val work0.val c.2.1.val ∧
      (total = false → ∀ (k : Nat) (label : U32), k < c.2.2.val → row.edges.val[k]? = some label → ∃ target,
        FnLift.block_of_label state input label i = ok (.Ok target) ∧ Enters c.1.val target.val branch.val))
    (fun (out : core.result.Result Bool CompileError × alloc.vec.Vec GuardEffect × Slice U16 × GuardEntries ×
        GuardQueue) => ∀ falls, out.1 = .Ok falls →
      Grows entries0.val out.2.2.2.1.val work0.val out.2.2.2.2.val ∧
      out.2.1.val = state.effs.val.set ei.val { row with bif_total := total } ∧
      (total = false → ∀ label ∈ row.edges.val, ∃ target,
        FnLift.block_of_label state input label i = ok (.Ok target) ∧
          Enters out.2.2.2.1.val target.val branch.val) ∧
      (∀ y label isCatch, row.push = some (y, label, isCatch) → ∃ target,
        FnLift.block_of_label state input label i = ok (.Ok target) ∧
          Enters out.2.2.2.1.val target.val unknown.val) ∧
      FnLift.transfer_types state input i row types = ok out.2.2.1 ∧ falls = !row.terminator)
    ?_ ?_ _ _ ⟨Grows.refl _ _, fun _ k _ before => absurd before (by simp)⟩ run) falls rfl
  · rintro ⟨entries, work, k⟩ next ⟨grows, edges⟩ step
    simp only [instructionTypesBody, FnLift.propagate_instruction_types_loop.body] at step
    split at step
    · obtain ⟨label, readLabel, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, found, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok target =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨entries1, work1⟩, joined, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k', succ, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have next : k'.val = k.val + 1 := LiftF0Rows.usize_add_val succ
        have atLabel := vec_read readLabel
        cases total with
        | true =>
          simp only [ite_true] at joined
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective joined)
          exact ⟨grows, fun off => by cases off⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at joined
          obtain ⟨⟨entry, back⟩, slot, joined⟩ := (bind_eq_ok _ _ _).mp joined
          obtain ⟨⟨entry', work2⟩, merged, joined⟩ := (bind_eq_ok _ _ _).mp joined
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective joined)
          obtain ⟨atEntry, written⟩ := slice_mut slot
          obtain ⟨more, enters⟩ := merge_grows merged atEntry
          rw [← written] at more enters
          refine ⟨grows.trans more, fun off j other before atOther => ?_⟩
          by_cases here : j = k.val
          · subst here
            rw [atLabel] at atOther
            obtain rfl := Option.some.inj atOther
            exact ⟨target, found, enters⟩
          · obtain ⟨target', found', enters'⟩ := edges off j other (by dsimp only at before ⊢; omega) atOther
            exact ⟨target', found', enters'.grows more⟩
    · cases pushed : row.push with
      | none =>
        simp only [pushed] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | some item =>
        obtain ⟨y, label, isCatch⟩ := item
        simp only [pushed] at step
        obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        | Ok target =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
  · rintro ⟨entries, work, k⟩ final ⟨grows, edges⟩ step falls success
    simp only [instructionTypesBody, FnLift.propagate_instruction_types_loop.body] at step
    split at step
    · obtain ⟨label, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst final
        cases success
      | Ok target =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i finished
      have all : ∀ (j : Nat) (label : U32), row.edges.val[j]? = some label → j < k.val := by
        intro j label at'
        have inside : j < row.edges.val.length := (List.getElem?_eq_some_iff.mp at').1
        have length : ¬ k.val < row.edges.val.length := by simpa [alloc.vec.Vec.len] using finished
        omega
      cases pushed : row.push with
      | none =>
        simp only [pushed] at step
        obtain ⟨moved, transfer, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨old, back⟩, slot, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        obtain ⟨atOld, written⟩ := vec_mut slot
        rw [rowAt] at atOld
        obtain rfl := Option.some.inj atOld
        obtain rfl := core.result.Result.Ok.inj success
        refine ⟨grows, ?_, fun off label member => ?_,
          fun y label isCatch impossible => (by cases impossible), ?_, by cases row.terminator <;> rfl⟩
        · rw [← pushed]
          exact written _
        · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
          have at' := List.getElem?_eq_getElem inside
          exact edges off j _ (all j _ at') at'
        · first
            | exact transfer
            | (rw [← pushed] at transfer; exact transfer)
      | some item =>
        obtain ⟨y, label, isCatch⟩ := item
        simp only [pushed] at step
        obtain ⟨status, found, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
          subst final
          cases success
        | Ok target =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨⟨entry, back⟩, entrySlot, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨entry', work1⟩, merged, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨moved, transfer, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨old, backRow⟩, slot, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          obtain ⟨atEntry, writtenEntry⟩ := slice_mut entrySlot
          obtain ⟨more, enters⟩ := merge_grows merged atEntry
          rw [← writtenEntry] at more enters
          obtain ⟨atOld, written⟩ := vec_mut slot
          rw [rowAt] at atOld
          obtain rfl := Option.some.inj atOld
          obtain rfl := core.result.Result.Ok.inj success
          refine ⟨grows.trans more, ?_, fun off label member => ?_,
            fun y' label' isCatch' same => ?_, ?_, by cases row.terminator <;> rfl⟩
          · rw [← pushed]
            exact written _
          · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
            have at' := List.getElem?_eq_getElem inside
            obtain ⟨target', found', enters'⟩ := edges off j _ (all j _ at') at'
            exact ⟨target', found', enters'.grows more⟩
          · have parts : y = y' ∧ label = label' ∧ isCatch = isCatch' := by simpa using same
            obtain ⟨-, rfl, -⟩ := parts
            exact ⟨target, found, enters⟩
          · first
              | exact transfer
              | (rw [← pushed] at transfer; exact transfer)

/-- The copy of the facts the failure edge starts from. -/
private theorem forgotten {row : GuardEffect} {types branch : Slice U16}
    (run : (Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU16 (alloc.vec.Vec.new U16) types)
      fun failure => Std.bind (FnLift.forget_writes row failure.slice) fun after =>
        ok (alloc.vec.Vec.deref { slice := after })) = ok branch) :
    ∃ after, FnLift.forget_writes row types = ok after ∧ branch.val = after.val := by
  obtain ⟨copy, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨after, forgets, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  have same : copy.slice = types := by
    unfold alloc.vec.Vec.extend_from_slice at copied
    split at copied
    · obtain ⟨list, cloned, copied⟩ := (bind_eq_ok _ _ _).mp copied
      obtain rfl := Result.ok_injective copied
      have spec := List.clone_spec (clone := core.clone.CloneU16.clone) (l := types.val) (fun _ _ => rfl)
      rw [cloned] at spec
      have listIs : list.val = types.val := ((WP.spec_ok list).mp spec).1
      apply Slice.ext
      change (alloc.vec.Vec.from _ _).val = _
      simp [listIs]
    · exact (fail_not_ok copied).elim
  rw [same] at forgets
  exact ⟨after, forgets, by simp [alloc.vec.Vec.deref]; rfl⟩

/-- **One visited instruction**: the entries only lose facts, only its own row changes (the mark), and the visit
holds over the rows and entries it leaves. -/
theorem instruction_visit {base state after : FnLift} {input : LiftInput} {i : Usize}
    {unknown types types' : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {falls : Bool}
    (frame : EffsOnly base state)
    (run : FnLift.propagate_instruction_types state input i unknown types entries work =
      ok (.Ok falls, after, types', entries', work')) :
    Grows entries.val entries'.val work.val work'.val ∧
    (∃ (slot : Usize) (row : GuardEffect) (total : Bool), i - base.fi.start = ok slot ∧
      state.effs.val[slot.val]? = some row ∧
      after.effs.val = state.effs.val.set slot.val { row with bif_total := total }) ∧
    Nonempty (Visit base input unknown.val after.effs.val entries'.val i types types' falls) := by
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨slot, slotIs, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, readRow, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bifType, total⟩, tested, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨branch, branched, run⟩ := (bind_eq_ok _ _ _).mp run
  -- the test
  have test : bifType = row.bif_type ∧ (total = true →
      ∃ r ty x, row.bif_type = some (r, ty) ∧ types.val[r.val]? = some x ∧ Has ty x) := by
    cases kind : row.bif_type with
    | none =>
      simp only [kind] at tested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tested)
      exact ⟨rfl, fun off => by cases off⟩
    | some pair =>
      obtain ⟨r, ty⟩ := pair
      simp only [kind, lift, bind_ok] at tested
      obtain ⟨x, readX, tested⟩ := (bind_eq_ok _ _ _).mp tested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tested)
      refine ⟨rfl, fun on => ⟨r, ty, x, rfl, ?_, has_of_test (by simpa using on)⟩⟩
      have at' := slice_read readX
      rwa [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := r.hBounds; scalar_tac)] at at'
  obtain ⟨rfl, marked⟩ := test
  have rowAt := vec_read readRow
  change Std.bind (loop (instructionTypesBody state input i unknown types slot
    { row with bif_type := row.bif_type } total branch) (entries, work, 0#usize)) _ = _ at run
  obtain ⟨⟨status, rows', moved, entries1, work1⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨grows, written, edges, handler, transfer, fallsIs⟩ := instruction_loop rowAt loops
  have stateIs : state = { base with effs := state.effs } := frame
  have start : state.fi.start = base.fi.start := by rw [stateIs]
  have labelIs : ∀ label, FnLift.block_of_label state input label i = FnLift.block_of_label base input label i := by
    intro label
    rw [stateIs]
    exact block_of_label_effs base _ input label i
  -- the facts on the failure edge
  have failure : total = false → row.edges.val ≠ [] → FailureFacts row types branch.val := by
    intro off some
    subst off
    simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.is_empty, bind_ok] at branched
    have notEmpty : ¬ row.edges.val.length = 0 := fun zero => some (List.length_eq_zero_iff.mp zero)
    by_cases noDefs : row.defs.val = []
    · by_cases noKills : row.kills.val = []
      · refine .inl ⟨noDefs, noKills, ?_⟩
        simp [noDefs, noKills, some] at branched
        rw [branched]
      · simp [noDefs, noKills, some, lift] at branched
        exact .inr (forgotten branched)
    · simp [noDefs, some, lift] at branched
      exact .inr (forgotten branched)
  refine ⟨grows, ⟨slot, row, total, start ▸ slotIs, rowAt, written⟩, ⟨{
    slot := slot
    slotIs := start ▸ slotIs
    row := { row with bif_total := total }
    rowAt := by
      exact (congrArg (·[slot.val]?) written).trans
        (List.getElem?_set_self (List.getElem?_eq_some_iff.mp rowAt).1)
    marked := marked
    edges := fun off label member => ?_
    handler := fun y label isCatch pushed => ?_
    transfer := ?_
    fallsIs := fallsIs }⟩⟩
  · obtain ⟨target, found, enters⟩ := edges off label member
    refine ⟨target, branch.val, (labelIs label).symm.trans found, ?_, enters⟩
    rcases failure off (List.ne_nil_of_mem member) with same | ⟨after, forgets, same⟩
    · exact .inl same
    · exact .inr ⟨after, (forget_mark row total types).trans forgets, same⟩
  · obtain ⟨target, found, enters⟩ := handler y label isCatch pushed
    exact ⟨target, (labelIs label).symm.trans found, enters⟩
  · rw [stateIs] at transfer
    exact (transfer_effs base _ input i row total types).symm.trans transfer

end BeamcProofs.Sim.BeamToSsa.LiftTypeFlow
