import BeamcProofs.Sim.BeamToSsa.LiftHandlerStack

/-! The analysed handler stacks at block entry.

`handler_analysis` walks every block reached from the function entry with a
worklist. In each block it applies the instructions' effects to the entry
stack and propagates the current stack to every label the effect names. A
label already reached with a different stack is an error. So after a
successful analysis every propagated stack is the one recorded at the
destination's entry. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

abbrev Stack := alloc.vec.Vec (U32 × U32 × Bool)

private theorem anyM_false {α : Type} {p : α → Result Bool} {items : List α}
    (run : List.anyM p items = ok false) : ∀ x ∈ items, p x = ok false := by
  induction items with
  | nil => intro _ member; cases member
  | cons head rest ih =>
    simp only [List.anyM] at run
    obtain ⟨first, firstRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases first
    · intro x member
      rcases List.mem_cons.mp member with rfl | inside
      · exact firstRun
      · exact ih run x inside
    · cases Result.ok_injective run

private theorem entry_ne_false {x y : U32 × U32 × Bool}
    (run : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU32 core.cmp.PartialEqU32
      core.cmp.PartialEqBool x y = ok false) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, liftFun2, core.cmp.impls.PartialEqU32.ne,
    core.cmp.impls.PartialEqBool.eq, bind_ok] at run
  by_cases first : a = a'
  · by_cases second : b = b'
    · by_cases third : c = c'
      · rw [first, second, third]
      · simp [first, second, third] at run
    · simp [first, second] at run
  · simp [first] at run

/-- Equal handler stacks are the only ones `propagate` accepts. -/
theorem stack_ne_false {old st : Stack}
    (run : core.cmp.impls.PartialEqShared.ne (core.cmp.PartialEqVec
      (TupleVUT.Insts.CoreCmpPartialEqTupleVUT core.cmp.PartialEqU32 core.cmp.PartialEqU32
        core.cmp.PartialEqBool)) old st = ok false) : old = st := by
  simp only [core.cmp.impls.PartialEqShared.ne, alloc.vec.partial_eq.PartialEqVec.ne] at run
  split at run
  · rename_i lengths
    have pairs := anyM_false run
    apply alloc.vec.Vec.ext
    change old.val.length = st.val.length at lengths
    apply List.ext_getElem lengths
    intro i left right
    have member : (old.val[i], st.val[i]) ∈ old.val.zip st.val := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
    exact entry_ne_false (pairs _ member)
  · cases Result.ok_injective run

/-- The analysed stack recorded at a block's entry. -/
def Recorded (s : FnLift) (b : Nat) (st : Stack) : Prop := s.entry_state.val[b]? = some (some st)

/-- Analysis steps only record entry stacks, and never overwrite one. -/
structure Grows (s t : FnLift) : Prop where
  frozen : t = { s with entry_state := t.entry_state }
  width : t.entry_state.val.length = s.entry_state.val.length
  kept : ∀ b st, Recorded s b st → Recorded t b st

theorem Grows.refl (s : FnLift) : Grows s s := ⟨rfl, rfl, fun _ _ held => held⟩

theorem Grows.trans {s t u : FnLift} (first : Grows s t) (second : Grows t u) : Grows s u := by
  refine ⟨?_, second.width.trans first.width, fun b st held => second.kept b st (first.kept b st held)⟩
  rw [second.frozen, first.frozen]

/-- Every recorded block is on the worklist. -/
def Listed (s : FnLift) (work : alloc.vec.Vec U32) : Prop :=
  ∀ b st, Recorded s b st → ∃ (j : Nat) (w : U32), work.val[j]? = some w ∧ w.val = b

/-- The worklist only grows at its end. -/
def Extends (work work' : alloc.vec.Vec U32) : Prop := work.val <+: work'.val

/-- Every worklist item is a recorded block. -/
def Pending (s : FnLift) (work : alloc.vec.Vec U32) : Prop :=
  ∀ (j : Nat) (w : U32), work.val[j]? = some w → ∃ st, Recorded s w.val st

private theorem index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

private theorem clone_stack (stack : Stack) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × Bool)) stack = ok stack := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := stack.slice) (clone := (BuiltinClone (U32 × U32 × Bool)).clone) (fun _ _ => rfl))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32 × Bool)).clone stack.slice) _ = _
  rw [run, bind_ok]

/-- A propagation records the stack at its destination, or finds it there
already, and otherwise fails. -/
theorem propagate_facts {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {b : Usize}
    {st : Stack} {«at» : Usize} {out} (small : b.val ≤ U32.max)
    (run : FnLift.propagate self input work b st «at» = ok out) :
    Grows self out.2.1 ∧ Extends work out.2.2 ∧
      (Listed self work → Listed out.2.1 out.2.2) ∧ (Pending self work → Pending out.2.1 out.2.2) ∧
      (out.1 = .Ok () → Recorded out.2.1 b.val st) := by
  unfold FnLift.propagate at run
  obtain ⟨old, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have found := index_some read
  cases old with
  | none =>
    dsimp only at run
    rw [clone_stack, bind_ok] at run
    obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
    obtain ⟨number, cast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨pushed, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    have pushedVal := BeamcProofs.Ssa.push_ok _ _ _ push
    simp only [lift] at cast
    have numberVal : number.val = b.val := by
      have := Result.ok_injective cast
      subst this
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp [U32.max, U32.numBits] at small ⊢; omega)
    have setVal : (self.entry_state.set b (some st)).val = self.entry_state.val.set b.val (some st) :=
      alloc.vec.Vec.set_val_eq _ _ _
    refine ⟨⟨rfl, by simp [setVal], fun k x held => ?_⟩, ⟨[number], pushedVal.symm⟩, ?_, ?_, ?_⟩
    · unfold Recorded at held ⊢
      change (self.entry_state.set b (some st)).val[k]? = _
      rw [setVal]
      by_cases same : k = b.val
      · subst same
        rw [found] at held
        cases held
      · rw [List.getElem?_set_ne (Ne.symm same)]
        exact held
    · intro listed k x held
      unfold Recorded at held
      change (self.entry_state.set b (some st)).val[k]? = _ at held
      rw [setVal] at held
      by_cases same : k = b.val
      · refine ⟨work.val.length, number, ?_, numberVal.trans same.symm⟩
        rw [pushedVal]
        simp
      · rw [List.getElem?_set_ne (Ne.symm same)] at held
        obtain ⟨j, w, at', val⟩ := listed k x held
        refine ⟨j, w, ?_, val⟩
        rw [pushedVal, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]
        exact at'
    · intro pending j w at'
      rw [pushedVal] at at'
      unfold Recorded
      change ∃ x, (self.entry_state.set b (some st)).val[w.val]? = some (some x)
      rw [setVal]
      by_cases inside' : j < work.val.length
      · rw [List.getElem?_append_left inside'] at at'
        obtain ⟨x, held⟩ := pending j w at'
        unfold Recorded at held
        by_cases same : w.val = b.val
        · rw [same] at held
          rw [found] at held
          cases held
        · exact ⟨x, by rw [List.getElem?_set_ne (Ne.symm same)]; exact held⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_gt inside')] at at'
        have : j - work.val.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp at').1
          simp at this
          omega
        rw [this] at at'
        obtain rfl := Option.some.inj (by simpa using at')
        refine ⟨st, ?_⟩
        rw [numberVal]
        simp [List.getElem?_set_self inside]
    · intro _
      unfold Recorded
      change (self.entry_state.set b (some st)).val[b.val]? = _
      rw [setVal]
      simp [List.getElem?_set_self inside]
  | some previous =>
    dsimp only at run
    obtain ⟨differs, compare, run⟩ := (bind_eq_ok _ _ _).mp run
    have unchanged : Grows self self ∧ Extends work work := ⟨Grows.refl _, List.prefix_rfl⟩
    cases differs
    · obtain rfl := (Result.ok_injective run).symm
      refine ⟨unchanged.1, unchanged.2, id, id, fun _ => ?_⟩
      show self.entry_state.val[b.val]? = some (some st)
      rw [found, stack_ne_false compare]
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := (Result.ok_injective run).symm
      exact ⟨unchanged.1, unchanged.2, id, id, fun ok => by cases ok⟩

/-- The block a label names, read from the label table. -/
def LabelBlock (s : FnLift) (label : U32) (t : Usize) : Prop :=
  ∃ number : U32, s.label_block.val[label.val]? = some number ∧ number ≠ BeamcCore.Lift.ssa.program.NONE ∧
    t.val = number.val

theorem block_of_label_ok {s : FnLift} {input : LiftInput} {label : U32} {«at» t : Usize}
    (run : FnLift.block_of_label s input label «at» = ok (.Ok t)) : LabelBlock s label t ∧ t.val ≤ U32.max := by
  unfold FnLift.block_of_label at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  · simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · obtain ⟨number, read, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
      · rename_i present
        obtain ⟨again, readAgain, run⟩ := (bind_eq_ok _ _ _).mp run
        have first := index_some read
        have second := index_some readAgain
        rw [first] at second
        obtain rfl := Option.some.inj second
        obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
        rw [BeamcProofs.Ssa.cast_usize] at first
        refine ⟨⟨number, first, present, BeamcProofs.Ssa.cast_usize number⟩, ?_⟩
        rw [BeamcProofs.Ssa.cast_usize]
        have bound := number.hBounds
        simp [U32.max, U32.numBits] at bound ⊢
        omega

theorem LabelBlock.frozen {s t : FnLift} {label : U32} {target : Usize} (grows : Grows s t)
    (named : LabelBlock t label target) : LabelBlock s label target := by
  rw [grows.frozen] at named
  exact named

theorem LabelBlock.grow {s t : FnLift} {label : U32} {target : Usize} (grows : Grows s t)
    (named : LabelBlock s label target) : LabelBlock t label target := by
  rw [grows.frozen]
  exact named

theorem LabelBlock.unique {s : FnLift} {label : U32} {t u : Usize} (left : LabelBlock s label t)
    (right : LabelBlock s label u) : t = u := by
  obtain ⟨n, at1, _, eq1⟩ := left
  obtain ⟨m, at2, _, eq2⟩ := right
  obtain rfl := Option.some.inj (at1.symm.trans at2)
  exact UScalar.eq_of_val_eq (eq1.trans eq2.symm)

/-- The facts a run of analysis steps keeps. -/
structure Keeps (s : FnLift) (work : alloc.vec.Vec U32) (s' : FnLift) (work' : alloc.vec.Vec U32) : Prop where
  grows : Grows s s'
  extends' : Extends work work'
  listed : Listed s work → Listed s' work'
  pending : Pending s work → Pending s' work'

theorem Keeps.refl (s : FnLift) (work : alloc.vec.Vec U32) : Keeps s work s work :=
  ⟨Grows.refl s, List.prefix_rfl, id, id⟩

theorem Keeps.trans {s t u : FnLift} {w v x : alloc.vec.Vec U32} (first : Keeps s w t v) (second : Keeps t v u x) :
    Keeps s w u x :=
  ⟨first.grows.trans second.grows, first.extends'.trans second.extends',
    second.listed ∘ first.listed, second.pending ∘ first.pending⟩

theorem propagate_keeps {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {b : Usize}
    {st : Stack} {«at» : Usize} {out} (small : b.val ≤ U32.max)
    (run : FnLift.propagate self input work b st «at» = ok out) :
    Keeps self work out.2.1 out.2.2 ∧ (out.1 = .Ok () → Recorded out.2.1 b.val st) := by
  obtain ⟨grows, extends', listed, pending, recorded⟩ := propagate_facts small run
  exact ⟨⟨grows, extends', listed, pending⟩, recorded⟩

/-- Propagating to the edges of an effect records the stack at every label's
block, or fails. -/
theorem propagate_edges_facts {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {edges : Slice U32} {st : Stack} {«at» k : Usize} {out}
    (run : FnLift.propagate_edges_loop self s a bm mc s1 work edges st «at» k = ok out) :
    Keeps self work out.2.1 out.2.2 ∧
      (out.1 = .Ok () → ∀ (j : Nat) (label : U32) (target : Usize), k.val ≤ j → edges.val[j]? = some label →
        LabelBlock self label target → Recorded out.2.1 target.val st) ∧
      (out.1 = .Ok () → ∀ (j : Nat) (label : U32), k.val ≤ j → edges.val[j]? = some label →
        ∃ target, LabelBlock self label target) := by
  let Cursor := FnLift × alloc.vec.Vec U32 × Usize
  let Inv (c : Cursor) : Prop := Keeps self work c.1 c.2.1 ∧ k.val ≤ c.2.2.val ∧
    (∀ (j : Nat) (label : U32) (target : Usize), k.val ≤ j → j < c.2.2.val → edges.val[j]? = some label →
      LabelBlock self label target → Recorded c.1 target.val st) ∧
    ∀ (j : Nat) (label : U32), k.val ≤ j → j < c.2.2.val → edges.val[j]? = some label →
      ∃ target, LabelBlock self label target
  let Post (o : (core.result.Result Unit CompileError) × FnLift × alloc.vec.Vec U32) : Prop :=
    Keeps self work o.2.1 o.2.2 ∧
      (o.1 = .Ok () → ∀ (j : Nat) (label : U32) (target : Usize), k.val ≤ j → edges.val[j]? = some label →
        LabelBlock self label target → Recorded o.2.1 target.val st) ∧
      (o.1 = .Ok () → ∀ (j : Nat) (label : U32), k.val ≤ j → edges.val[j]? = some label →
        ∃ target, LabelBlock self label target)
  unfold FnLift.propagate_edges_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, k) out
    ⟨Keeps.refl _ _, le_refl _, fun j _ _ low high => by change j < k.val at high; omega,
      fun j _ low high => by change j < k.val at high; omega⟩ run
  · rintro ⟨cur, curWork, i⟩ ⟨next, nextWork, i'⟩ ⟨keeps, low, recorded, exist⟩ step
    simp only [FnLift.propagate_edges_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨label, labelRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok target =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨r1, s2, w2⟩, prop, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨named, small⟩ := block_of_label_ok blockRun
        obtain ⟨keeps', recorded'⟩ := propagate_keeps small prop
        cases r1 with
        | Err _ =>
          simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at step
          obtain ⟨i1, advance, step⟩ := (bind_eq_ok _ _ _).mp step
          have next' := BeamcProofs.Ssa.add1_ok _ _ advance
          obtain ⟨rfl, rfl, rfl⟩ : (s2, w2, i1) = (next, nextWork, i') := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          change k.val ≤ i.val at low
          obtain ⟨inside', labelEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ labelRun
          have labelAt : edges.val[i.val]? = some label := by
            rw [labelEq]; exact List.getElem?_eq_getElem inside'
          refine ⟨keeps.trans keeps', by change k.val ≤ i'.val; omega,
            fun j label' target' lowJ highJ at' named' => ?_, fun j label' lowJ highJ at' => ?_⟩
          rotate_left
          · change j < i'.val at highJ
            by_cases here : j = i.val
            · subst here
              rw [labelAt] at at'
              obtain rfl := Option.some.inj at'
              exact ⟨target, LabelBlock.frozen keeps.grows named⟩
            · exact exist j label' lowJ (by change j < i.val; omega) at'
          change j < i'.val at highJ
          by_cases here : j = i.val
          · subst here
            rw [labelAt] at at'
            obtain rfl := Option.some.inj at'
            have selfNamed := LabelBlock.frozen keeps.grows named
            obtain ⟨n1, at1, _, v1⟩ := selfNamed
            obtain ⟨n2, at2, _, v2⟩ := named'
            rw [at1] at at2
            obtain rfl := Option.some.inj at2
            obtain rfl : target' = target := UScalar.eq_of_val_eq (v2.trans v1.symm)
            exact recorded' rfl
          · exact keeps'.grows.kept _ _ (recorded j label' target' lowJ (by change j < i.val; omega) at' named')
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, i⟩ o ⟨keeps, low, recorded, exist⟩ step
    simp only [FnLift.propagate_edges_loop.body] at step
    split at step
    · obtain ⟨label, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        exact ⟨keeps, fun ok => (by cases ok), fun ok => (by cases ok)⟩
      | Ok target =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨r1, s2, w2⟩, prop, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, small⟩ := block_of_label_ok blockRun
        obtain ⟨keeps', _⟩ := propagate_keeps small prop
        cases r1 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          subst step
          exact ⟨keeps.trans keeps', fun ok => (by cases ok), fun ok => (by cases ok)⟩
        | Ok _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have before {j : Nat} {label : U32} (at' : edges.val[j]? = some label) : j < i.val := by
        have inside := (List.getElem?_eq_some_iff.mp at').1
        simp only [Slice.len, not_lt] at past
        scalar_tac
      exact ⟨keeps, fun _ j label target lowJ at' named => recorded j label target lowJ (before at') at' named,
        fun _ j label lowJ at' => exist j label lowJ (before at') at'⟩

private theorem clone_vec {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (same : ∀ x : α, inst.clone x = ok x) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => same x))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [run, bind_ok]

private theorem clone_option {α : Type} (inst : core.clone.Clone α) (v : Option α)
    (same : ∀ x : α, inst.clone x = ok x) :
    core.option.Option.Insts.CoreCloneClone.clone inst v = ok v := by
  cases v <;> simp [core.option.Option.Insts.CoreCloneClone.clone, same, bind_ok]

private theorem clone_effect (effect : BeamcCore.Lift.ssa.lift.Eff) :
    BeamcCore.Lift.ssa.lift.Eff.Insts.CoreCloneClone.clone effect = ok effect := by
  have vec (v : alloc.vec.Vec U32) := clone_vec core.clone.CloneU32 v (fun _ => rfl)
  have pair (v : Option (U32 × U16)) := clone_option (BuiltinClone _) v (fun _ => rfl)
  have handler (v : Option (U32 × U32 × Bool)) := clone_option (BuiltinClone _) v (fun _ => rfl)
  have slot (v : Option U32) := clone_option core.clone.CloneU32 v (fun _ => rfl)
  cases effect
  simp only [BeamcCore.Lift.ssa.lift.Eff.Insts.CoreCloneClone.clone, vec, pair, handler, slot, lift, bind_ok]

/-- Every label an effect names, by an edge or as a handler, has a block. -/
def LabelsNamed (s : FnLift) (e : BeamcCore.Lift.ssa.lift.Eff) : Prop :=
  (∀ (j : Nat) (label : U32), e.edges.val[j]? = some label → ∃ target, LabelBlock s label target) ∧
    ∀ (y label : U32) (isCatch : Bool), e.push = some (y, label, isCatch) → ∃ target, LabelBlock s label target

theorem LabelsNamed.frozen {s t : FnLift} {e : BeamcCore.Lift.ssa.lift.Eff} (grows : Grows s t)
    (named : LabelsNamed t e) : LabelsNamed s e :=
  ⟨fun j label at' => (named.1 j label at').imp fun _ held => held.frozen grows,
    fun y label c pushed => (named.2 y label c pushed).imp fun _ held => held.frozen grows⟩

theorem LabelsNamed.grow {s t : FnLift} {e : BeamcCore.Lift.ssa.lift.Eff} (grows : Grows s t)
    (named : LabelsNamed s e) : LabelsNamed t e :=
  ⟨fun j label at' => (named.1 j label at').imp fun _ held => held.grow grows,
    fun y label c pushed => (named.2 y label c pushed).imp fun _ held => held.grow grows⟩

/-- One analysed instruction: its effect applies to the stack, and the
resulting stack is recorded at every edge's block. -/
theorem handler_instruction_facts {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32}
    {st : Stack} {i : Usize} {out}
    (run : FnLift.handler_instruction self input work st i = ok out) :
    Keeps self work out.2.1 out.2.2.1 ∧
      ∀ live, out.1 = .Ok live → ∃ e : BeamcCore.Lift.ssa.lift.Eff, FnLift.eff self i = ok e ∧
        FnLift.apply_stack st e = ok (true, out.2.2.2) ∧ live = !e.terminator ∧ LabelsNamed self e ∧
        (∀ (j : Nat) (label : U32) (target : Usize), e.edges.val[j]? = some label →
          LabelBlock self label target → Recorded out.2.1 target.val out.2.2.2) ∧
        ∀ (y label : U32) (isCatch : Bool) (target : Usize), e.push = some (y, label, isCatch) →
          LabelBlock self label target → Recorded out.2.1 target.val out.2.2.2 := by
  unfold FnLift.handler_instruction at run
  obtain ⟨e, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [clone_effect, bind_ok] at run
  obtain ⟨⟨fits, st1⟩, apply, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fits with
  | false =>
    simp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨Keeps.refl _ _, fun live ok => by cases ok⟩
  | true =>
    simp only at run
    obtain ⟨⟨r, self1, work1⟩, edgesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨keeps1, recorded1, exist1⟩ := propagate_edges_facts edgesRun
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      exact ⟨keeps1, fun live ok => by cases ok⟩
    | Ok _ =>
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      have edgesRecorded := recorded1 rfl
      have edgesNamed : ∀ (j : Nat) (label : U32), e.edges.val[j]? = some label →
          ∃ target, LabelBlock self label target := fun j label at' =>
        exist1 rfl j label (Nat.zero_le _) (by simpa [BeamcProofs.Ssa.deref_val] using at')
      have done (s' : FnLift) (w' : alloc.vec.Vec U32) (keeps' : Keeps self1 work1 s' w') :
          ∀ (j : Nat) (label : U32) (target : Usize), e.edges.val[j]? = some label →
            LabelBlock self label target → Recorded s' target.val st1 :=
        fun j label target at' named =>
          keeps'.grows.kept _ _ (edgesRecorded j label target (Nat.zero_le _)
            (by simpa [BeamcProofs.Ssa.deref_val] using at') named)
      cases push : e.push with
      | none =>
        simp only [push] at run
        obtain rfl := (Result.ok_injective run).symm
        exact ⟨keeps1, fun live ok => ⟨e, read, apply, (core.result.Result.Ok.inj ok).symm ▸ rfl,
          ⟨edgesNamed, fun _ _ _ pushed => by rw [push] at pushed; cases pushed⟩,
          done _ _ (Keeps.refl _ _), fun _ _ _ _ pushed => by rw [push] at pushed; cases pushed⟩⟩
      | some handler =>
        obtain ⟨y, lab, isCatch⟩ := handler
        simp only [push] at run
        obtain ⟨result, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases result with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          subst run
          exact ⟨keeps1, fun live ok => by cases ok⟩
        | Ok target =>
          simp only [bind_ok] at run
          obtain ⟨⟨r2, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨named0, small⟩ := block_of_label_ok blockRun
          obtain ⟨keeps2, recorded2⟩ := propagate_keeps small prop
          cases r2 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            exact ⟨keeps1.trans keeps2, fun live ok => by cases ok⟩
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            refine ⟨keeps1.trans keeps2, fun live ok => ⟨e, read, apply,
              (core.result.Result.Ok.inj ok).symm ▸ rfl, ⟨edgesNamed, ?_⟩, done _ _ keeps2, ?_⟩⟩
            · intro y' label' catch' pushed
              rw [push] at pushed
              simp only [Option.some.injEq, Prod.mk.injEq] at pushed
              obtain ⟨rfl, rfl, rfl⟩ := pushed
              exact ⟨target, named0.frozen keeps1.grows⟩
            intro y' label' catch' target' pushed named'
            rw [push] at pushed
            simp only [Option.some.injEq, Prod.mk.injEq] at pushed
            obtain ⟨rfl, rfl, rfl⟩ := pushed
            obtain rfl := (named'.grow keeps1.grows).unique named0
            exact recorded2 rfl

/-- The analysis walk inside a block: every visited instruction's effect fits
the stack, and the walk continues past an instruction only if it does not
end the block. -/
inductive AnalysisWalk (s : FnLift) (stop : Usize) : Stack × Usize → Stack × Usize → Prop
  | refl (cursor) : AnalysisWalk s stop cursor cursor
  | step {start : Stack × Usize} {st st' : Stack} {i next : Usize} {e : BeamcCore.Lift.ssa.lift.Eff} :
      AnalysisWalk s stop start (st, i) → i < stop → FnLift.eff s i = ok e →
      FnLift.apply_stack st e = ok (true, st') → e.terminator = false → next.val = i.val + 1 →
      AnalysisWalk s stop start (st', next)

theorem AnalysisWalk.index_le {s : FnLift} {stop : Usize} {start finish : Stack × Usize}
    (walk : AnalysisWalk s stop start finish) : start.2.val ≤ finish.2.val := by
  induction walk with
  | refl => exact le_refl _
  | @step _ _ i next _ _ _ _ _ _ width ih =>
    change start.2.val ≤ i.val at ih
    change start.2.val ≤ next.val
    omega

theorem AnalysisWalk.unique' {s : FnLift} {stop : Usize} {start c : Stack × Usize}
    (left : AnalysisWalk s stop start c) :
    ∀ c', AnalysisWalk s stop start c' → c'.2 = c.2 → c' = c := by
  induction left with
  | refl =>
    intro c' right same
    cases right with
    | refl => rfl
    | @step _ _ i next _ prior _ _ _ _ width =>
      have low := prior.index_le
      change start.2.val ≤ i.val at low
      have := congrArg UScalar.val same
      change next.val = start.2.val at this
      omega
  | @step st st' i next e prior _ read apply _ width ih =>
    intro c' right same
    cases right with
    | refl =>
      have low := prior.index_le
      change start.2.val ≤ i.val at low
      have := congrArg UScalar.val same
      change start.2.val = next.val at this
      omega
    | @step st2 st2' i2 next2 e2 prior2 _ read2 apply2 _ width2 =>
      have sameNext := congrArg UScalar.val same
      change next2.val = next.val at sameNext
      obtain rfl : i2 = i := UScalar.eq_of_val_eq (by omega)
      have earlier := ih _ prior2 rfl
      obtain rfl := (Prod.mk.inj earlier).1
      obtain rfl := Result.ok_injective (read.symm.trans read2)
      obtain rfl := (Prod.mk.inj (Result.ok_injective (apply.symm.trans apply2))).2
      change (_, next2) = (_, next)
      rw [show next2 = next from same]

/-- The walk is determined by its start. -/
theorem AnalysisWalk.unique {s : FnLift} {stop : Usize} {start : Stack × Usize} {a b : Stack} {j : Usize}
    (left : AnalysisWalk s stop start (a, j)) (right : AnalysisWalk s stop start (b, j)) : a = b :=
  (Prod.mk.inj (left.unique' _ right rfl)).1.symm

/-- A walk past the block end ends at the block's stop, or did not move. -/
theorem AnalysisWalk.final {s : FnLift} {stop : Usize} {start c : Stack × Usize}
    (walk : AnalysisWalk s stop start c) (past : stop.val ≤ c.2.val) : c = start ∨ c.2.val = stop.val := by
  cases walk with
  | refl => exact .inl rfl
  | step _ inside _ _ _ width =>
    right
    simp only at past ⊢
    have : _ < stop.val := inside
    omega

/-- Two walks past the block end end at the same cursor. -/
theorem AnalysisWalk.same_end {s : FnLift} {stop : Usize} {start c d : Stack × Usize}
    (left : AnalysisWalk s stop start c) (right : AnalysisWalk s stop start d)
    (pastLeft : stop.val ≤ c.2.val) (pastRight : stop.val ≤ d.2.val) : c = d := by
  have lowLeft := left.index_le
  have lowRight := right.index_le
  have sameIndex : c.2 = d.2 := by
    apply UScalar.eq_of_val_eq
    rcases left.final pastLeft with rfl | atLeft <;> rcases right.final pastRight with rfl | atRight <;> omega
  exact (left.unique' d right sameIndex.symm).symm

/-- A walk beyond an index passes it with a continuing instruction. -/
theorem AnalysisWalk.passes {s : FnLift} {stop : Usize} {start : Stack × Usize} {stj : Stack} {j k : Usize}
    (walk : AnalysisWalk s stop start (stj, j)) (low : start.2.val ≤ k.val) (high : k.val < j.val) :
    ∃ (stk : Stack) (e : BeamcCore.Lift.ssa.lift.Eff), AnalysisWalk s stop start (stk, k) ∧
      FnLift.eff s k = ok e ∧ e.terminator = false := by
  generalize hc : (stj, j) = c at walk
  induction walk generalizing stj j with
  | refl =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    omega
  | @step st st' i next e prior _ read _ term width ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    by_cases here : k.val = i.val
    · obtain rfl : k = i := UScalar.eq_of_val_eq here
      exact ⟨st, e, prior, read, term⟩
    · exact ih (by omega) rfl

/-- Instruction `j`'s effect fits `st`, every label it names has a block, and
its edges and handler label, after the effect applied to `st`, are recorded
in `s` at their blocks. -/
def EdgesRecorded (base s : FnLift) (st : Stack) (j : Usize) : Prop :=
  (∃ (e : BeamcCore.Lift.ssa.lift.Eff) (st' : Stack), FnLift.eff base j = ok e ∧
      FnLift.apply_stack st e = ok (true, st') ∧ LabelsNamed base e) ∧
    ∀ (e : BeamcCore.Lift.ssa.lift.Eff) (st' : Stack), FnLift.eff base j = ok e →
      FnLift.apply_stack st e = ok (true, st') →
      (∀ (k : Nat) (label : U32) (target : Usize), e.edges.val[k]? = some label →
        LabelBlock base label target → Recorded s target.val st') ∧
      ∀ (y label : U32) (isCatch : Bool) (target : Usize), e.push = some (y, label, isCatch) →
        LabelBlock base label target → Recorded s target.val st'

theorem EdgesRecorded.mono {base s t : FnLift} {st : Stack} {j : Usize} (held : EdgesRecorded base s st j)
    (grows : Grows s t) : EdgesRecorded base t st j :=
  ⟨held.1, fun e st' read apply => ⟨fun k label target at' named =>
    grows.kept _ _ ((held.2 e st' read apply).1 k label target at' named),
    fun y label c target pushed named => grows.kept _ _ ((held.2 e st' read apply).2 y label c target pushed named)⟩⟩

theorem eff_frozen {s t : FnLift} (grows : Grows s t) (j : Usize) : FnLift.eff t j = FnLift.eff s j := by
  rw [grows.frozen]
  rfl

/-- The analysis walk through a block records every visited instruction's
edges, and reaches the block end unless an instruction ends the block. -/
theorem reaches_facts {self : FnLift} {s : Slice String} {a : Array U32 7#usize} {bm : beam.BeamModule}
    {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32} {st : Stack}
    {i stop : Usize} {out}
    (run : FnLift.handler_reaches_block_end_loop self s a bm mc s1 work st i stop = ok out) :
    Keeps self work out.2.1 out.2.2.1 ∧
      ∀ live, out.1 = .Ok live →
        (∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st, i) (stj, j) → j.val < stop.val →
          EdgesRecorded self out.2.1 stj j) ∧
        (live = true → ∃ idx : Usize, stop.val ≤ idx.val ∧ AnalysisWalk self stop (st, i) (out.2.2.2, idx)) ∧
        (live = false → ∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st, i) (stj, j) → j.val < stop.val) := by
  let Cursor := FnLift × alloc.vec.Vec U32 × Stack × Usize
  let Inv (c : Cursor) : Prop := Keeps self work c.1 c.2.1 ∧ AnalysisWalk self stop (st, i) (c.2.2.1, c.2.2.2) ∧
    ∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st, i) (stj, j) → j.val < c.2.2.2.val →
      EdgesRecorded self c.1 stj j
  let Post (o : (core.result.Result Bool CompileError) × FnLift × alloc.vec.Vec U32 × Stack) : Prop :=
    Keeps self work o.2.1 o.2.2.1 ∧
      ∀ live, o.1 = .Ok live →
        (∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st, i) (stj, j) → j.val < stop.val →
          EdgesRecorded self o.2.1 stj j) ∧
        (live = true → ∃ idx : Usize, stop.val ≤ idx.val ∧ AnalysisWalk self stop (st, i) (o.2.2.2, idx)) ∧
        (live = false → ∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st, i) (stj, j) → j.val < stop.val)
  unfold FnLift.handler_reaches_block_end_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, st, i) out
    ⟨Keeps.refl _ _, .refl _, fun stj j walk high => by
      have := walk.index_le
      change i.val ≤ j.val at this
      change j.val < i.val at high
      omega⟩ run
  · rintro ⟨cur, curWork, stc, ic⟩ ⟨next, nextWork, stn, inext⟩ ⟨keeps, walk, facts⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · rename_i inside
      obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨keeps2, result⟩ := handler_instruction_facts instr
      cases r with
      | Err _ => simp at step
      | Ok live =>
        cases live with
        | false => simp at step
        | true =>
          obtain ⟨i1, advance, step⟩ := (bind_eq_ok _ _ _).mp step
          have width := BeamcProofs.Ssa.add1_ok _ _ advance
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (s2, w2, st2, i1) = (next, nextWork, stn, inext) := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          obtain ⟨e, read, apply, term, named, edges, pushes⟩ := result true rfl
          have selfRead : FnLift.eff self ic = ok e := (eff_frozen keeps.grows ic).symm.trans read
          have inside' : ic < stop := by simpa using inside
          refine ⟨keeps.trans keeps2, .step walk inside' selfRead apply (by simpa using term.symm) width,
            fun stj j walkJ highJ => ?_⟩
          change j.val < inext.val at highJ
          by_cases here : j.val = ic.val
          · obtain rfl : j = ic := UScalar.eq_of_val_eq here
            obtain rfl := walkJ.unique walk
            refine ⟨⟨e, _, selfRead, apply, named.frozen keeps.grows⟩, fun e' st' read' apply' => ?_⟩
            obtain rfl := Result.ok_injective (selfRead.symm.trans read')
            obtain rfl := (Prod.mk.inj (Result.ok_injective (apply.symm.trans apply'))).2
            exact ⟨fun k label target at' named => edges k label target at' (named.grow keeps.grows),
              fun y label c target pushed named => pushes y label c target pushed (named.grow keeps.grows)⟩
          · exact (facts stj j walkJ (by change j.val < ic.val; omega)).mono keeps2.grows
  · rintro ⟨cur, curWork, stc, ic⟩ o ⟨keeps, walk, facts⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have past' : stop.val ≤ ic.val := by simpa using past
      refine ⟨keeps, fun live ok => ⟨fun stj j walkJ highJ => facts stj j walkJ (by change j.val < ic.val; omega),
        fun _ => ⟨ic, past', walk⟩, fun no => ?_⟩⟩
      subst no
      cases ok
    · rename_i inside
      obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨keeps2, result⟩ := handler_instruction_facts instr
      cases r with
      | Err _ =>
        simp at step
        subst step
        exact ⟨keeps.trans keeps2, fun live ok => by cases ok⟩
      | Ok live =>
        cases live with
        | true =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        | false =>
          simp at step
          subst step
          obtain ⟨e, read, apply, term, named, edges, pushes⟩ := result false rfl
          have selfRead : FnLift.eff self ic = ok e := (eff_frozen keeps.grows ic).symm.trans read
          have insideVal : ic.val < stop.val := by simpa using inside
          have stopsAt : ∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st, i) (stj, j) → j.val ≤ ic.val := by
            intro stj j walkJ
            by_contra beyond
            have low := walk.index_le
            change i.val ≤ ic.val at low
            obtain ⟨_, e'', _, read'', term''⟩ := walkJ.passes (k := ic) low (by omega)
            obtain rfl := Result.ok_injective (selfRead.symm.trans read'')
            simp [term''] at term
          refine ⟨keeps.trans keeps2, fun live ok => ⟨fun stj j walkJ highJ => ?_, fun yes => ?_,
            fun _ stj j walkJ => lt_of_le_of_lt (stopsAt stj j walkJ) insideVal⟩⟩
          · by_cases before : j.val < ic.val
            · exact (facts stj j walkJ before).mono keeps2.grows
            · by_cases here : j.val = ic.val
              · obtain rfl : j = ic := UScalar.eq_of_val_eq here
                obtain rfl := walkJ.unique walk
                refine ⟨⟨e, _, selfRead, apply, named.frozen keeps.grows⟩, fun e' st' read' apply' => ?_⟩
                obtain rfl := Result.ok_injective (selfRead.symm.trans read')
                obtain rfl := (Prod.mk.inj (Result.ok_injective (apply.symm.trans apply'))).2
                exact ⟨fun k label target at' named => edges k label target at' (named.grow keeps.grows),
                  fun y label c target pushed named => pushes y label c target pushed (named.grow keeps.grows)⟩
              · have low := walk.index_le
                change i.val ≤ ic.val at low
                obtain ⟨_, e'', _, read'', term''⟩ := walkJ.passes (k := ic) low (by omega)
                obtain rfl := Result.ok_injective (selfRead.symm.trans read'')
                simp [term''] at term
          · have := (core.result.Result.Ok.inj ok)
            subst this
            cases yes

theorem AnalysisWalk.frozen {s t : FnLift} (grows : Grows s t) {stop : Usize} {start finish : Stack × Usize}
    (walk : AnalysisWalk t stop start finish) : AnalysisWalk s stop start finish := by
  induction walk with
  | refl => exact .refl _
  | step _ inside read apply term width ih =>
    exact .step ih inside ((eff_frozen grows _).symm.trans read) apply term width

theorem Recorded.unique {s : FnLift} {b : Nat} {x y : Stack} (left : Recorded s b x) (right : Recorded s b y) :
    x = y := Option.some.inj (Option.some.inj (left.symm.trans right))

/-- A processed block: its entry stack is recorded, the walk from it records
every visited instruction's edges, and a walk that reaches the block end
records its stack at the next block. Effects and blocks are read from
`s` itself, which only differs from the analysed state in recorded entries. -/
def BlockDone (s : FnLift) (b : Nat) : Prop :=
  (∃ st0, Recorded s b st0) ∧
    ∀ (st0 : Stack) (start stop : Usize), Recorded s b st0 → s.bstart.val[b]? = some start →
      s.bend.val[b]? = some stop →
      (∀ (stj : Stack) (j : Usize), AnalysisWalk s stop (st0, start) (stj, j) → j.val < stop.val →
        EdgesRecorded s s stj j) ∧
      ∀ (stEnd : Stack) (idx : Usize), AnalysisWalk s stop (st0, start) (stEnd, idx) → stop.val ≤ idx.val →
        b + 1 < s.bstart.val.length → Recorded s (b + 1) stEnd

theorem EdgesRecorded.frozen {base base' s : FnLift} {st : Stack} {j : Usize} (grows : Grows base base')
    (held : EdgesRecorded base s st j) : EdgesRecorded base' s st j := by
  obtain ⟨⟨e0, st0, read0, apply0, named0⟩, edges⟩ := held
  refine ⟨⟨e0, st0, (eff_frozen grows j).trans read0, apply0, named0.grow grows⟩, fun e st' read apply => ⟨?_, ?_⟩⟩
  · intro k label target at' named
    exact (edges e st' ((eff_frozen grows j).symm.trans read) apply).1 k label target at' (named.frozen grows)
  · intro y label c target pushed named
    exact (edges e st' ((eff_frozen grows j).symm.trans read) apply).2 y label c target pushed (named.frozen grows)

theorem BlockDone.mono {s t : FnLift} {b : Nat} (done : BlockDone s b) (grows : Grows s t) : BlockDone t b := by
  obtain ⟨⟨st0, recorded⟩, walks⟩ := done
  refine ⟨⟨st0, grows.kept _ _ recorded⟩, fun st0' start stop recorded' starts ends => ?_⟩
  obtain rfl := (grows.kept _ _ recorded).unique recorded'
  have frozen := grows.frozen
  rw [frozen] at starts ends
  obtain ⟨edges, fall⟩ := walks st0 start stop recorded starts ends
  refine ⟨fun stj j walk high => ((edges stj j (walk.frozen grows) high).mono grows).frozen grows,
    fun stEnd idx walk past room => grows.kept _ _ (fall stEnd idx (walk.frozen grows) past ?_)⟩
  rw [frozen] at room
  exact room

/-- Processing a recorded block walks it from its entry stack. -/
theorem handler_block_facts {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {b : Usize} {out}
    (small : b.val + 1 ≤ U32.max)
    (run : FnLift.handler_block self input work b = ok out) :
    Keeps self work out.2.1 out.2.2 ∧
      (out.1 = .Ok () → (∃ st0, Recorded self b.val st0) → BlockDone out.2.1 b.val) := by
  unfold FnLift.handler_block at run
  obtain ⟨entry, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have found := index_some read
  cases entry with
  | none =>
    obtain rfl := (Result.ok_injective run).symm
    refine ⟨Keeps.refl _ _, fun _ ⟨st0, recorded⟩ => ?_⟩
    unfold Recorded at recorded
    rw [found] at recorded
    cases recorded
  | some st0 =>
    dsimp only at run
    rw [clone_stack, bind_ok] at run
    obtain ⟨start, startRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨stop, stopRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, self1, work1, st1⟩, walkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨keeps1, walked⟩ := reaches_facts walkRun
    have recorded0 : Recorded self b.val st0 := found
    have startAt := index_some startRead
    have stopAt := index_some stopRead
    have finish (s' : FnLift) (w' : alloc.vec.Vec U32) (keeps' : Keeps self work s' w') (more : Grows self1 s')
        (facts : ∀ (stj : Stack) (j : Usize), AnalysisWalk self stop (st0, start) (stj, j) → j.val < stop.val →
          EdgesRecorded self self1 stj j)
        (fall : ∀ (stEnd : Stack) (idx : Usize), AnalysisWalk self stop (st0, start) (stEnd, idx) →
          stop.val ≤ idx.val → b.val + 1 < self.bstart.val.length → Recorded s' (b.val + 1) stEnd) :
        BlockDone s' b.val := by
      refine ⟨⟨st0, keeps'.grows.kept _ _ recorded0⟩, fun st0' start' stop' recorded' starts ends => ?_⟩
      obtain rfl := (keeps'.grows.kept _ _ recorded0).unique recorded'
      have frozen := keeps'.grows.frozen
      rw [frozen] at starts ends
      change self.bstart.val[b.val]? = some start' at starts
      change self.bend.val[b.val]? = some stop' at ends
      rw [startAt] at starts
      rw [stopAt] at ends
      obtain rfl := Option.some.inj starts
      obtain rfl := Option.some.inj ends
      refine ⟨fun stj j walk high => ((facts stj j (walk.frozen keeps'.grows) high).mono more).frozen keeps'.grows,
        fun stEnd idx walk past room => fall stEnd idx (walk.frozen keeps'.grows) past ?_⟩
      rw [frozen] at room
      exact room
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      exact ⟨keeps1, fun ok => by cases ok⟩
    | Ok live =>
      obtain ⟨facts, ends, stops⟩ := walked live rfl
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases live with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain rfl := (Result.ok_injective run).symm
        refine ⟨keeps1, fun _ _ => finish _ _ keeps1 (Grows.refl _) facts ?_⟩
        intro stEnd idx walk past _
        have := stops rfl stEnd idx walk
        omega
      | true =>
        obtain ⟨idx1, past1, walk1⟩ := ends rfl
        simp only [ite_true] at run
        obtain ⟨next, advance, run⟩ := (bind_eq_ok _ _ _).mp run
        have nextVal := BeamcProofs.Ssa.add1_ok _ _ advance
        split at run
        · obtain ⟨at', _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r1, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨keeps2, recorded2⟩ := propagate_keeps (by omega) prop
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            exact ⟨keeps1.trans keeps2, fun ok => by cases ok⟩
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            refine ⟨keeps1.trans keeps2, fun _ _ => finish _ _ (keeps1.trans keeps2) keeps2.grows facts ?_⟩
            intro stEnd idx walk past _
            obtain ⟨rfl, -⟩ := Prod.mk.inj (walk.same_end walk1 past past1)
            have recordedNext := recorded2 rfl
            rwa [nextVal] at recordedNext
        · rename_i beyond
          obtain rfl := (Result.ok_injective run).symm
          refine ⟨keeps1, fun _ _ => finish _ _ keeps1 (Grows.refl _) facts ?_⟩
          intro stEnd idx walk past room
          exfalso
          apply beyond
          have starts1 : self1.bstart = self.bstart := by
            have frozen := keeps1.grows.frozen
            simp only at frozen
            rw [frozen]
          rw [starts1]
          have lenVal : (alloc.vec.Vec.len self.bstart).val = self.bstart.val.length := alloc.vec.Vec.len_val _
          scalar_tac

private theorem cast_usize_u32 (x : U32) : (UScalar.cast .Usize x).val = x.val := BeamcProofs.Ssa.cast_usize x

theorem Extends.get {work work' : alloc.vec.Vec U32} (grows : Extends work work') {j : Nat} {w : U32}
    (at' : work.val[j]? = some w) : work'.val[j]? = some w := by
  obtain ⟨rest, eq⟩ := grows
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]
  exact at'

/-- The worklist loop processes every listed block. -/
theorem worklist_facts {self : FnLift} {s : Slice String} {a : Array U32 7#usize} {s1 : String}
    {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec beam.ExportEntry} {v2 : alloc.vec.Vec beam.ImportEntry}
    {v3 : alloc.vec.Vec beam.FunEntry} {v4 : alloc.vec.Vec (alloc.vec.Vec U8)}
    {v5 : alloc.vec.Vec beam.NativeRecordDef} {v6 : alloc.vec.Vec beam.LineEntry} {v7 : alloc.vec.Vec U8}
    {v8 : alloc.vec.Vec beam.BeamInstr} {i i1 i2 : U32} {v9 : alloc.vec.Vec beam.ExportEntry}
    {v10 : alloc.vec.Vec U8} {v11 : alloc.vec.Vec String} {v12 v13 v14 : alloc.vec.Vec U8}
    {o : Option (U32 × U32)} {v15 : alloc.vec.Vec (U32 × U32)} {i3 : U32} {mc : ssa.program.ModCtx}
    {s2 : Slice ssa.LitNode} {work : alloc.vec.Vec U32} {wi : Usize} {out}
    (width : self.entry_state.val.length ≤ U32.max)
    (listed : Listed self work) (pending : Pending self work)
    (done : ∀ (j : Nat) (w : U32), j < wi.val → work.val[j]? = some w → BlockDone self w.val)
    (run : FnLift.handler_analysis_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14
      o v15 i3 mc s2 work wi = ok out) :
    Grows self out.2 ∧ (out.1 = .Ok () → ∀ b st0, Recorded out.2 b st0 → BlockDone out.2 b) := by
  let Cursor := FnLift × alloc.vec.Vec U32 × Usize
  let Inv (c : Cursor) : Prop := Grows self c.1 ∧ Listed c.1 c.2.1 ∧ Pending c.1 c.2.1 ∧
    ∀ (j : Nat) (w : U32), j < c.2.2.val → c.2.1.val[j]? = some w → BlockDone c.1 w.val
  let Post (r : (core.result.Result Unit CompileError) × FnLift) : Prop :=
    Grows self r.2 ∧ (r.1 = .Ok () → ∀ b st0, Recorded r.2 b st0 → BlockDone r.2 b)
  unfold FnLift.handler_analysis_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, wi) out
    ⟨Grows.refl _, listed, pending, done⟩ run
  · rintro ⟨cur, curWork, ci⟩ ⟨next, nextWork, ni⟩ ⟨grows, listed', pending', done'⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨w, wRead, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨ci1, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have wAt := index_some wRead
      obtain ⟨st0, recorded⟩ := pending' _ _ wAt
      have small : (UScalar.cast .Usize w).val + 1 ≤ U32.max := by
        rw [cast_usize_u32]
        have inside' := (List.getElem?_eq_some_iff.mp recorded).1
        rw [grows.width] at inside'
        omega
      obtain ⟨keeps, blockDone⟩ := handler_block_facts small blockRun
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        have nextVal := BeamcProofs.Ssa.add1_ok _ _ advance
        obtain ⟨rfl, rfl, rfl⟩ : (s3, w3, ci1) = (next, nextWork, ni) := by
          simpa using (ControlFlow.cont.inj (Result.ok_injective step))
        refine ⟨grows.trans keeps.grows, keeps.listed listed', keeps.pending pending',
          fun j w' low at' => ?_⟩
        change j < ni.val at low
        by_cases here : j = ci.val
        · subst here
          have same : nextWork.val[ci.val]? = some w := keeps.extends'.get wAt
          rw [same] at at'
          obtain rfl := Option.some.inj at'
          have done'' := blockDone rfl ⟨st0, by rw [cast_usize_u32]; exact recorded⟩
          rw [cast_usize_u32] at done''
          exact done''
        · have earlier : j < ci.val := by omega
          obtain ⟨w0, at0⟩ : ∃ w0, curWork.val[j]? = some w0 := by
            have := (List.getElem?_eq_some_iff.mp wAt).1
            exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have same := keeps.extends'.get at0
          rw [same] at at'
          obtain rfl := Option.some.inj at'
          exact (done' j w0 earlier at0).mono keeps.grows
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, ci⟩ r ⟨grows, listed', pending', done'⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, wRead, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have wAt := index_some wRead
      obtain ⟨st0, recorded⟩ := pending' _ _ wAt
      have small : (UScalar.cast .Usize w).val + 1 ≤ U32.max := by
        rw [cast_usize_u32]
        have inside' := (List.getElem?_eq_some_iff.mp recorded).1
        rw [grows.width] at inside'
        omega
      obtain ⟨keeps, _⟩ := handler_block_facts small blockRun
      cases r' with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        exact ⟨grows.trans keeps.grows, fun ok => by cases ok⟩
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨grows, fun _ b st0 recorded => ?_⟩
      obtain ⟨j, w, at', val⟩ := listed' b st0 recorded
      have inside := (List.getElem?_eq_some_iff.mp at').1
      have low : j < ci.val := by
        simp only [alloc.vec.Vec.len, not_lt] at past
        scalar_tac
      have done'' := done' j w low at'
      rw [val] at done''
      exact done''

/-- After a successful handler analysis from no recorded entries, every block
with a recorded entry stack has been walked: the stack after each visited
instruction is recorded at the blocks its edges name. -/
theorem analysis_facts {self fin : FnLift} {input : LiftInput}
    (fresh : self.entry_state.val = []) (width : self.bstart.val.length ≤ U32.max)
    (run : FnLift.handler_analysis self input = ok (.Ok (), fin)) :
    fin = { self with entry_state := fin.entry_state } ∧
      (∀ b st0, Recorded fin b st0 → BlockDone fin b) ∧ ∃ st0, Recorded fin 0 st0 := by
  unfold FnLift.handler_analysis at run
  obtain ⟨v, resize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v', resized, vVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec (BuiltinClone (U32 × U32 × Bool)))) self.entry_state
      (alloc.vec.Vec.len self.bstart) none (by
        simp [core.option.Option.Insts.CoreCloneClone.clone]))
  obtain rfl := Result.ok_injective (resize.symm.trans resized)
  rw [fresh] at vVal
  let start : FnLift := { self with entry_state := v }
  have startWidth : start.entry_state.val.length ≤ U32.max := by
    change v.val.length ≤ U32.max
    rw [vVal]
    simpa [List.resize] using width
  have empty : ∀ b st, ¬Recorded start b st := by
    intro b st held
    change v.val[b]? = some (some st) at held
    rw [vVal] at held
    simp [List.resize, List.getElem?_replicate] at held
  have listed0 : Listed start (alloc.vec.Vec.new U32) := fun b st held => (empty b st held).elim
  have pending0 : Pending start (alloc.vec.Vec.new U32) := fun j w at' => by simp at at'
  obtain ⟨⟨r, self1, work⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨keeps1, recorded1⟩ := propagate_keeps (by simp [U32.max]) first
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨result, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok target =>
      simp only [bind_ok] at run
      obtain ⟨⟨r2, self2, work2⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, small⟩ := block_of_label_ok blockRun
      obtain ⟨keeps2, _⟩ := propagate_keeps small second
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        have keeps := keeps1.trans keeps2
        have width2 : self2.entry_state.val.length ≤ U32.max := by
          rw [keeps.grows.width]; exact startWidth
        obtain ⟨grows, facts⟩ := worklist_facts width2 (keeps.listed listed0) (keeps.pending pending0)
          (fun j w low _ => absurd low (by simp)) run
        exact ⟨(keeps.grows.trans grows).frozen, facts rfl, _,
          (keeps2.grows.trans grows).kept _ _ (recorded1 rfl)⟩

end BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis
