/-
The narrow certified build (C3 ruling 12-12, first closure): `compile_program` in the certified
mode runs `ssa::program::check_narrow` after lifting (`CompileSpec.narrow`). It refuses,
fail-closed, a program with
* an instruction outside the allowlist
  (`CERTIFIED_OPCODES` ⊆ the admission table, `BeamcProofs.Sim.BeamToSsa.LiftAdmit.certified_sub_admitted`,
  or an opcode of `data_opcode` (`move`, data, maps, closures, tests, switches, BIFs, remote calls, `send`, `swap`), with `data_narrow`'s operand shape);
* a caught `send` (`CallBif erlang:'!'/2` with an exception edge, `RECV-SEND-CAUGHT`).

This file proves what an accepted run gives: every instruction of every compiled module is
admitted or an instruction of `data_opcode` of its shape (`LiftAdmit.Certified`, `CompileSpec.f0Instr`), and the lifted program has
no caught `send` (`CompileSpec.kept`).
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.BeamToSsa.LiftFuncRows
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Lift.AtomTable

namespace BeamcProofs.Top.Narrow

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Arg F0SrcX)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (Admitted Certified wideOps wideOpcodes wideShape wide_of_val
  failShape noFailShape labelFailShape bifOpcodes testArityShape putTupleShape selectWideShape makeFunWideShape
  putMapShape mapKeysShape getMapShape bsCreateBinShape updateRecordShape
  recvEmptyShape recvLabel1Shape recvLabel2Shape recvArg1Shape recvArg2Shape
  bsMatchArg2Shape bsMatchArg3Shape bsMatchArg4Shape bsMatchShape
  floatArg2Shape floatZeroLabel4Shape floatZeroLabel3Shape
  admittedSpecs OpSpec opcodes_eq mem_label mem_funcInfo
  mem_intCodeEnd mem_call mem_callLast mem_callOnly mem_return mem_callExtOnly mem_line mem_testHeap
  mem_jump mem_allocate mem_allocateHeap mem_deallocate mem_initYregs mem_callFun mem_callFun2 mem_nifStart)


private theorem vec_index {α} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] :=
  BeamcProofs.Lift.AtomTable.vec_index_ok h

private theorem vidx_eq {α} {v : alloc.vec.Vec α} {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e, List.getElem?_eq_getElem hi]
  try rfl

private theorem sidx_eq {α} {s : Slice α} {i : Usize} (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  rw [Slice.index_usize, show s[i]? = s.val[i.val]? from rfl, List.getElem?_eq_getElem hi]
  try rfl

private theorem vlen {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

private theorem succ_val {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 :=
  BeamcProofs.Lift.AtomTable.add_one_val h

private theorem vlt {α : Type} {v : alloc.vec.Vec α} {i : Usize} :
    i < alloc.vec.Vec.len v ↔ i.val < v.val.length := by
  show i.val < (alloc.vec.Vec.len v).val ↔ _
  rw [vlen]

private theorem slt {α : Type} {s : Slice α} {i : Usize} :
    i < Slice.len s ↔ i.val < s.val.length := by
  simp [Slice.len]

private theorem cont_done {α β : Type} {a : α} {b : β} :
    (ok (ControlFlow.cont a) : Result (ControlFlow α β)) ≠ ok (ControlFlow.done b) := by
  intro h; cases Result.ok_injective h

private theorem done_cont {α β : Type} {a : α} {b : β} :
    (ok (ControlFlow.done b) : Result (ControlFlow α β)) ≠ ok (ControlFlow.cont a) := by
  intro h; cases Result.ok_injective h

/-! ### The allowlist -/

/-- An allowed opcode has an entry of the admission table. -/
theorem opcode_allowed_true {op : U16} (h : ssa.program.opcode_allowed op = ok true) :
    op.val ∈ admittedSpecs.map OpSpec.opcode := by
  unfold ssa.program.opcode_allowed ssa.program.opcode_allowed_loop at h
  refine loop_success _ (fun s : Bool × Usize => (fun found _ => found = true → op.val ∈ admittedSpecs.map OpSpec.opcode) s.1 s.2)
    (fun r => r = true → op.val ∈ admittedSpecs.map OpSpec.opcode) ?_ ?_ _ _ (by simp) h rfl
  · rintro ⟨found, k⟩ ⟨found', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.opcode_allowed_loop.body at step
    simp only [lift, bind_ok] at step
    by_cases lt : k < Slice.len (Array.to_slice ssa.program.CERTIFIED_OPCODES)
    · simp only [lt, ↓reduceIte] at step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨found1, hf, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro now
      by_cases same : x = op
      · subst same
        have mem : x ∈ ssa.program.CERTIFIED_OPCODES.val := by
          unfold Array.index_usize at hx
          split at hx
          · simp at hx
          · rename_i y hy
            have := Result.ok_injective hx
            subst this
            exact List.mem_of_getElem? hy
        simp [ssa.program.CERTIFIED_OPCODES, Array.make] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [opcodes_eq]
      · simp only [same, ↓reduceIte] at hf
        cases Result.ok_injective hf
        exact inv now
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨found, k⟩ r inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.opcode_allowed_loop.body at step
    simp only [lift, bind_ok] at step
    by_cases lt : k < Slice.len (Array.to_slice ssa.program.CERTIFIED_OPCODES)
    · simp only [lt, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact inv

theorem narrow_src_x_true {a : beam.BeamArg} (h : ssa.program.narrow_src_x a = ok true) :
    BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0FunSrc a := by
  cases a with
  | TypedReg _ isY _ => cases isY <;> simp_all [ssa.program.narrow_src_x, BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0FunSrc]
  | _ => simp_all [ssa.program.narrow_src_x, BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0FunSrc]

theorem narrow_arg_true {a : beam.BeamArg} (h : ssa.program.narrow_arg a = ok true) :
    BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf a := by
  cases a <;> simp_all [ssa.program.narrow_arg, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf]

/-- A scalar F0 operand is an F0 operand. -/
theorem leaf_arg {a : beam.BeamArg} (h : BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf a) : F0Arg a := by
  cases a <;> simp_all [F0Arg, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf]

theorem narrow_args_true {args : Slice beam.BeamArg} (h : ssa.program.narrow_args args = ok true) :
    ∀ a ∈ args.val, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf a := by
  unfold ssa.program.narrow_args ssa.program.narrow_args_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true → ∀ j (hj : j < args.val.length), j < UScalar.val k →
      BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf args.val[j]) s.1 s.2)
    (fun r : Bool => r = true → ∀ j (hj : j < args.val.length),
      BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf args.val[j]) ?_ ?_ (true, 0#usize) _
    (by (try dsimp only); exact fun _ j _ h2 => by simp at h2) h rfl
  · intro a mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact q j hj
  · rintro ⟨all, k⟩ ⟨all', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.narrow_args_loop.body at step
    by_cases lt : k < Slice.len args
    · simp only [lt, ↓reduceIte] at step
      have lt' := slt.mp lt
      rw [sidx_eq lt', bind_ok] at step
      obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨all1, hall1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have kv := succ_val hk1
      intro t j hj h2
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
        cases Result.ok_injective hall1; cases t
      · simp only [↓reduceIte] at hall1
        cases Result.ok_injective hall1
        rcases Nat.lt_or_ge j k.val with lt2 | ge
        · exact inv t j hj lt2
        · have : j = k.val := by omega
          subst this
          exact narrow_arg_true hb
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨all, k⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.narrow_args_loop.body at step
    by_cases lt : k < Slice.len args
    · simp only [lt, ↓reduceIte] at step
      rw [sidx_eq (slt.mp lt), bind_ok] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge : args.val.length ≤ k.val := by have := slt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro t j hj
      exact inv t j hj (by omega)


private theorem arity_below_true {a : beam.BeamArg} (h : ssa.program.arity_below a = ok true) :
    ∃ n : U64, a = .Unsigned n ∧ n.val ≤ 255 := by
  cases a <;> simp [ssa.program.arity_below] at h
  case Unsigned n => exact ⟨n, rfl, by scalar_tac⟩

private theorem vec_len_eq {α} {v : alloc.vec.Vec α} {n : Usize} (h : alloc.vec.Vec.len v = n) :
    v.val.length = n.val := by
  have := congrArg UScalar.val h
  rw [alloc.vec.Vec.len_val] at this
  simpa [alloc.vec.Vec.length] using this

private theorem vec_get {α} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, e⟩ := vec_index h
  rw [e]; exact List.getElem?_eq_getElem hi

private theorem list_two {α} {l : List α} {a b : α} (len : l.length = 2) (h0 : l[0]? = some a)
    (h1 : l[1]? = some b) : l = [a, b] := by
  match l, len with
  | [x, y], _ => simp_all

private theorem list_three {α} {l : List α} {a b c : α} (len : l.length = 3) (h0 : l[0]? = some a)
    (h1 : l[1]? = some b) (h2 : l[2]? = some c) : l = [a, b, c] := by
  match l, len with
  | [x, y, z], _ => simp_all

private theorem nonzero_label_true {a : beam.BeamArg} (h : ssa.program.nonzero_label a = ok true) :
    ∃ l : U32, a = .Label l ∧ l.val ≠ 0 := by
  cases a <;> simp [ssa.program.nonzero_label] at h
  case Label l =>
    refine ⟨l, rfl, fun z => ?_⟩
    have zero : l = 0#u32 := UScalar.eq_of_val_eq (by simpa using z)
    subst zero
    simp at h

private theorem switch_key_f0_true {a : beam.BeamArg}
    (h : ssa.program.switch_key_shape a = ok true) : BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0SwitchKey a := by
  cases a <;> simp only [ssa.program.switch_key_shape, ok.injEq] at h <;>
    simp only [BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0SwitchKey]
  case LiteralInt x => exact h
  case Unsigned x =>
    obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e : (1#u64 <<< 59#i32 : Result U64) = ok 576460752303423488#u64 := by rfl
    rw [e] at hi
    cases Result.ok_injective hi
    have := Result.ok_injective h
    simp only [decide_eq_true_eq] at this
    have lt : x.val < (576460752303423488#u64 : U64).val := this
    have v : (576460752303423488#u64 : U64).val = 2 ^ 59 := by rfl
    omega
  all_goals first | trivial | cases h

/-- `select_pairs_narrow`: an even list of at least two pairs, keys of table shape, non-zero labels. -/
private theorem select_pairs_true {items : Slice beam.BeamArg}
    (h : ssa.program.select_pairs_narrow items = ok true) :
    items.val.length % 2 = 0 ∧ 4 ≤ items.val.length ∧
      ∀ (k : Nat) (hk : k < items.val.length),
        (k % 2 = 0 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0SwitchKey items.val[k]) ∧
        (k % 2 = 1 → ∃ l : U32, items.val[k] = .Label l ∧ l.val ≠ 0) := by
  unfold ssa.program.select_pairs_narrow at h
  have lenv : (Slice.len items).val = items.val.length := Slice.len_val items
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have mv : m.val = items.val.length % 2 := by
    have sp := UScalar.rem_spec (Slice.len items) (y := 2#usize) (by decide)
    rw [hm] at sp
    simp only [Aeneas.Std.WP.spec_ok] at sp
    rw [sp, ← lenv]
    rfl
  obtain ⟨all0, hall0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have init : all0 = true → items.val.length % 2 = 0 ∧ 4 ≤ items.val.length := by
    intro t
    split at hall0
    · rename_i z
      have zv : m.val = 0 := by rw [z]; rfl
      obtain rfl := Result.ok_injective hall0
      refine ⟨by omega, ?_⟩
      have := t
      simp only [ge_iff_le, decide_eq_true_eq] at this
      have : (4#usize : Usize).val ≤ (Slice.len items).val := this
      simp at this
      omega
    · obtain rfl := Result.ok_injective hall0
      cases t
  unfold ssa.program.select_pairs_narrow_loop at h
  let P (k : Nat) (hk : k < items.val.length) : Prop :=
    (k % 2 = 0 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0SwitchKey items.val[k]) ∧
    (k % 2 = 1 → ∃ l : U32, items.val[k] = .Label l ∧ l.val ≠ 0)
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true →
      (items.val.length % 2 = 0 ∧ 4 ≤ items.val.length) ∧
        ∀ j (hj : j < items.val.length), j < UScalar.val k → P j hj) s.1 s.2)
    (fun r : Bool => r = true → (items.val.length % 2 = 0 ∧ 4 ≤ items.val.length) ∧
      ∀ j (hj : j < items.val.length), P j hj) ?_ ?_ (all0, 0#usize) _
    (by (try dsimp only); exact fun t => ⟨init t, fun j _ h2 => by simp at h2⟩) h rfl
  · obtain ⟨⟨even, four⟩, rows⟩ := q
    exact ⟨even, four, rows⟩
  · rintro ⟨all, k⟩ ⟨all', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.select_pairs_narrow_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      have lt' := slt.mp lt
      obtain ⟨par, hpar, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have parv : par.val = k.val % 2 := by
        have sp := UScalar.rem_spec k (y := 2#usize) (by decide)
        rw [hpar] at sp
        simp only [Aeneas.Std.WP.spec_ok] at sp
        rw [sp]
        rfl
      obtain ⟨all1, hall1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have kv := succ_val hk1
      intro t
      split at hall1
      · rename_i z
        have zv : k.val % 2 = 0 := by rw [← parv, z]; rfl
        rw [sidx_eq lt', bind_ok] at hall1
        obtain ⟨b, hb, hall1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hall1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
          cases Result.ok_injective hall1; cases t
        · simp only [↓reduceIte] at hall1
          cases Result.ok_injective hall1
          obtain ⟨base, rows⟩ := inv t
          refine ⟨base, fun j hj h2 => ?_⟩
          rcases Nat.lt_or_ge j k.val with lt2 | ge
          · exact rows j hj lt2
          · have : j = k.val := by omega
            subst this
            exact ⟨fun _ => switch_key_f0_true hb, fun odd => by omega⟩
      · rename_i z
        have zv : k.val % 2 = 1 := by
          have : par.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by simp [e]))
          omega
        rw [sidx_eq lt', bind_ok] at hall1
        obtain ⟨b, hb, hall1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hall1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
          cases Result.ok_injective hall1; cases t
        · simp only [↓reduceIte] at hall1
          cases Result.ok_injective hall1
          obtain ⟨base, rows⟩ := inv t
          refine ⟨base, fun j hj h2 => ?_⟩
          rcases Nat.lt_or_ge j k.val with lt2 | ge
          · exact rows j hj lt2
          · have : j = k.val := by omega
            subst this
            obtain ⟨l, hl, nz⟩ := nonzero_label_true hb
            exact ⟨fun even => by omega, fun _ => ⟨l, hl, nz⟩⟩
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨all, k⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.select_pairs_narrow_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge : items.val.length ≤ k.val := by have := slt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro t
      obtain ⟨base, rows⟩ := inv t
      exact ⟨base, fun j hj => rows j hj (by omega)⟩

private theorem reg_subject_true {a : beam.BeamArg} (h : ssa.program.reg_subject a = ok true) :
    Frontend.IsReg a := by
  cases a <;> first | trivial | (simp [ssa.program.reg_subject] at h)

private theorem source_operand_true {a : beam.BeamArg} (h : ssa.program.source_operand a = ok true) :
    Frontend.IsSource a := by
  cases a <;> first | trivial | (simp [ssa.program.source_operand, beam.is_source_arg] at h)

/-- `map_pairs_narrow`: an even list of at least one pair, keys that are sources, register destinations. -/
private theorem map_pairs_true {items : Slice beam.BeamArg}
    (h : ssa.program.map_pairs_narrow items = ok true) :
    items.val.length % 2 = 0 ∧ 2 ≤ items.val.length ∧
      ∀ (k : Nat) (hk : k < items.val.length),
        (k % 2 = 0 → Frontend.IsSource items.val[k]) ∧
        (k % 2 = 1 → Frontend.IsReg items.val[k]) := by
  unfold ssa.program.map_pairs_narrow at h
  have lenv : (Slice.len items).val = items.val.length := Slice.len_val items
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have mv : m.val = items.val.length % 2 := by
    have sp := UScalar.rem_spec (Slice.len items) (y := 2#usize) (by decide)
    rw [hm] at sp
    simp only [Aeneas.Std.WP.spec_ok] at sp
    rw [sp, ← lenv]
    rfl
  obtain ⟨all0, hall0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have init : all0 = true → items.val.length % 2 = 0 ∧ 2 ≤ items.val.length := by
    intro t
    split at hall0
    · rename_i z
      have zv : m.val = 0 := by rw [z]; rfl
      obtain rfl := Result.ok_injective hall0
      refine ⟨by omega, ?_⟩
      have := t
      simp only [ge_iff_le, decide_eq_true_eq] at this
      have : (2#usize : Usize).val ≤ (Slice.len items).val := this
      simp at this
      omega
    · obtain rfl := Result.ok_injective hall0
      cases t
  unfold ssa.program.map_pairs_narrow_loop at h
  let P (k : Nat) (hk : k < items.val.length) : Prop :=
    (k % 2 = 0 → Frontend.IsSource items.val[k]) ∧
    (k % 2 = 1 → Frontend.IsReg items.val[k])
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true →
      (items.val.length % 2 = 0 ∧ 2 ≤ items.val.length) ∧
        ∀ j (hj : j < items.val.length), j < UScalar.val k → P j hj) s.1 s.2)
    (fun r : Bool => r = true → (items.val.length % 2 = 0 ∧ 2 ≤ items.val.length) ∧
      ∀ j (hj : j < items.val.length), P j hj) ?_ ?_ (all0, 0#usize) _
    (by (try dsimp only); exact fun t => ⟨init t, fun j _ h2 => by simp at h2⟩) h rfl
  · obtain ⟨⟨even, two⟩, rows⟩ := q
    exact ⟨even, two, rows⟩
  · rintro ⟨all, k⟩ ⟨all', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.map_pairs_narrow_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      have lt' := slt.mp lt
      obtain ⟨par, hpar, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have parv : par.val = k.val % 2 := by
        have sp := UScalar.rem_spec k (y := 2#usize) (by decide)
        rw [hpar] at sp
        simp only [Aeneas.Std.WP.spec_ok] at sp
        rw [sp]
        rfl
      obtain ⟨all1, hall1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have kv := succ_val hk1
      intro t
      split at hall1
      · rename_i z
        have zv : k.val % 2 = 0 := by rw [← parv, z]; rfl
        rw [sidx_eq lt', bind_ok] at hall1
        obtain ⟨b, hb, hall1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hall1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
          cases Result.ok_injective hall1; cases t
        · simp only [↓reduceIte] at hall1
          cases Result.ok_injective hall1
          obtain ⟨base, rows⟩ := inv t
          refine ⟨base, fun j hj h2 => ?_⟩
          rcases Nat.lt_or_ge j k.val with lt2 | ge
          · exact rows j hj lt2
          · have : j = k.val := by omega
            subst this
            exact ⟨fun _ => source_operand_true hb, fun odd => by omega⟩
      · rename_i z
        have zv : k.val % 2 = 1 := by
          have : par.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by simp [e]))
          omega
        rw [sidx_eq lt', bind_ok] at hall1
        obtain ⟨b, hb, hall1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hall1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
          cases Result.ok_injective hall1; cases t
        · simp only [↓reduceIte] at hall1
          cases Result.ok_injective hall1
          obtain ⟨base, rows⟩ := inv t
          refine ⟨base, fun j hj h2 => ?_⟩
          rcases Nat.lt_or_ge j k.val with lt2 | ge
          · exact rows j hj lt2
          · have : j = k.val := by omega
            subst this
            exact ⟨fun even => by omega, fun _ => reg_subject_true hb⟩
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨all, k⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.map_pairs_narrow_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge : items.val.length ≤ k.val := by have := slt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro t
      obtain ⟨base, rows⟩ := inv t
      exact ⟨base, fun j hj => rows j hj (by omega)⟩

private theorem select_val_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.select_val_narrow args = ok true) :
    ∃ (a : beam.BeamArg) (f : U32) (items : alloc.vec.Vec beam.BeamArg),
      args.val = [a, .Label f, .List items] ∧ Frontend.IsReg a ∧ f.val ≠ 0 ∧ items.val.length % 2 = 0 ∧ 4 ≤ items.val.length ∧
      ∀ (k : Nat) (hk : k < items.val.length),
        (k % 2 = 0 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0SwitchKey items.val[k]) ∧
        (k % 2 = 1 → ∃ l : U32, items.val[k] = .Label l ∧ l.val ≠ 0) := by
  unfold ssa.program.select_val_narrow at h
  have lenv : (Slice.len args).val = args.val.length := Slice.len_val args
  dsimp only at h
  split at h
  · rename_i three
    have len3 : args.val.length = 3 := by
      have := congrArg UScalar.val three; rw [lenv] at this; simpa using this
    match hl : args.val, len3 with
    | [a0, a1, a2], _ =>
      have g0 : Slice.index_usize args 0#usize = ok a0 := by rw [sidx_eq (by simp [hl])]; simp [hl]
      have g1 : Slice.index_usize args 1#usize = ok a1 := by rw [sidx_eq (by simp [hl])]; simp [hl]
      have g2 : Slice.index_usize args 2#usize = ok a2 := by rw [sidx_eq (by simp [hl])]; simp [hl]
      rw [g0, bind_ok] at h
      obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b
      · simp at h
      have subj := reg_subject_true hb
      simp only [↓reduceIte] at h
      rw [g1, bind_ok] at h
      obtain ⟨c, hc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases c
      · simp at h
      simp only [↓reduceIte] at h
      rw [g2, bind_ok] at h
      obtain ⟨f, rfl, nz⟩ := nonzero_label_true hc
      cases a2 with
      | List items =>
        simp only at h
        have pairs := select_pairs_true h
        rw [BeamcProofs.Ssa.deref_val] at pairs
        exact ⟨a0, f, items, rfl, subj, nz, pairs⟩
      | _ => simp at h
  · simp at h

/-- `all_y`: every item is a plain y register. -/
private theorem all_y_true {items : Slice beam.BeamArg} (h : ssa.program.all_y items = ok true) :
    ∀ a ∈ items.val, ∃ r, a = .YReg r := by
  unfold ssa.program.all_y ssa.program.all_y_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true → ∀ j (hj : j < items.val.length), j < UScalar.val k →
      ∃ r, items.val[j] = .YReg r) s.1 s.2)
    (fun r : Bool => r = true → ∀ j (hj : j < items.val.length), ∃ r, items.val[j] = .YReg r) ?_ ?_
    (true, 0#usize) _ (by (try dsimp only); exact fun _ j _ h2 => by simp at h2) h rfl
  · intro a mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact q j hj
  · rintro ⟨all, k⟩ ⟨all', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.all_y_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      have lt' := slt.mp lt
      rw [sidx_eq lt', bind_ok] at step
      obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨all1, hall1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have kv := succ_val hk1
      intro t j hj h2
      have both : b = true ∧ all = true := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hall1 <;>
          cases Result.ok_injective hall1 <;> simp_all
      rcases Nat.lt_or_ge j k.val with lt2 | ge
      · exact inv both.2 j hj lt2
      · have : j = k.val := by omega
        subst this
        have hb' := both.1
        subst hb'
        generalize ex : items.val[k.val] = x at hb ⊢
        cases x <;> simp_all
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨all, k⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.all_y_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      rw [sidx_eq (slt.mp lt), bind_ok] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge : items.val.length ≤ k.val := by have := slt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro t j hj
      exact inv t j hj (by omega)

private theorem deref_args' {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

private theorem list_one {α} {l : List α} {a : α} (len : l.length = 1) (h0 : l[0]? = some a) :
    l = [a] := by
  match l, len with
  | [x], _ => simp_all

/-! ### The data, test and BIF opcodes -/

/-- `bif_opcode` answers membership in `LiftAdmit.bifOpcodes`. -/
private theorem bif_opcode_eq (op : U16) :
    ssa.program.bif_opcode op = ok (decide (op.val ∈ bifOpcodes)) := by
  unfold ssa.program.bif_opcode
  rw [beam.opcodes.OP_BIF0, beam.opcodes.OP_BIF1, beam.opcodes.OP_BIF2, beam.opcodes.OP_BIF3,
    beam.opcodes.OP_GC_BIF1, beam.opcodes.OP_GC_BIF2, beam.opcodes.OP_GC_BIF3]
  by_cases o9 : op = 9#u16
  · subst o9; simp [bifOpcodes]
  by_cases o10 : op = 10#u16
  · subst o10; simp [bifOpcodes]
  by_cases o11 : op = 11#u16
  · subst o11; simp [bifOpcodes]
  by_cases o185 : op = 185#u16
  · subst o185; simp [bifOpcodes]
  by_cases o124 : op = 124#u16
  · subst o124; simp [bifOpcodes]
  by_cases o125 : op = 125#u16
  · subst o125; simp [bifOpcodes]
  by_cases o152 : op = 152#u16
  · subst o152; simp [bifOpcodes]
  have other : ∀ {n : U16}, ¬ op = n → op.val ≠ n.val := fun differ same =>
    differ (UScalar.eq_of_val_eq same)
  have n9 : op.val ≠ 9 := by simpa using other o9
  have n10 : op.val ≠ 10 := by simpa using other o10
  have n11 : op.val ≠ 11 := by simpa using other o11
  have n185 : op.val ≠ 185 := by simpa using other o185
  have n124 : op.val ≠ 124 := by simpa using other o124
  have n125 : op.val ≠ 125 := by simpa using other o125
  have n152 : op.val ≠ 152 := by simpa using other o152
  have outside : op.val ∉ bifOpcodes := by
    simp only [bifOpcodes, List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [o9, o10, o11, o185, o124, o125, o152, outside, ↓reduceIte, decide_false]

private theorem data_opcode_75 : ssa.program.data_opcode 75#u16 = ok false := by
  unfold ssa.program.data_opcode
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_178 : ssa.program.data_opcode 178#u16 = ok false := by
  unfold ssa.program.data_opcode ssa.program.data_opcode_high
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_162 : ssa.program.data_opcode 162#u16 = ok true := by
  unfold ssa.program.data_opcode ssa.program.data_opcode_high
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_43 : ssa.program.data_opcode 43#u16 = ok true := by
  unfold ssa.program.data_opcode
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_169 : ssa.program.data_opcode 169#u16 = ok true := by
  unfold ssa.program.data_opcode ssa.program.data_opcode_high
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_59 : ssa.program.data_opcode 59#u16 = ok true := by
  unfold ssa.program.data_opcode
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_60 : ssa.program.data_opcode 60#u16 = ok true := by
  unfold ssa.program.data_opcode
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_64 : ssa.program.data_opcode 64#u16 = ok true := by
  unfold ssa.program.data_opcode
  rw [bif_opcode_eq]
  simp [bifOpcodes]

private theorem data_opcode_171 : ssa.program.data_opcode 171#u16 = ok true := by
  unfold ssa.program.data_opcode ssa.program.data_opcode_high
  rw [bif_opcode_eq]
  simp [bifOpcodes]

/-- One test of a chain: `split` gives up on a chain as long as `data_opcode`'s. -/
private theorem ite_total {p : Prop} [Decidable p] {a b : Result Bool} (ha : ∃ x, a = ok x)
    (hb : ∃ x, b = ok x) : ∃ x, (if p then a else b) = ok x := by
  split <;> assumption

private theorem ite_true {p : Prop} [Decidable p] {a b : Result Bool} (h : (if p then a else b) = ok true) :
    (p ∧ a = ok true) ∨ (¬ p ∧ b = ok true) := by
  split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

private theorem data_opcode_high_total (op : U16) : ∃ b, ssa.program.data_opcode_high op = ok b := by
  unfold ssa.program.data_opcode_high
  iterate 37 refine ite_total ⟨_, rfl⟩ ?_
  exact ⟨_, rfl⟩

private theorem data_opcode_total (op : U16) : ∃ b, ssa.program.data_opcode op = ok b := by
  unfold ssa.program.data_opcode
  rw [bif_opcode_eq, bind_ok]
  iterate 7 refine ite_total ⟨_, rfl⟩ ?_
  refine ite_total (data_opcode_high_total op) ?_
  iterate 7 refine ite_total ⟨_, rfl⟩ ?_
  exact ⟨_, rfl⟩

/-- `data_opcode` holds of the opcodes of `LiftAdmit.wideOps`. -/
theorem data_opcode_true {op : U16} (h : ssa.program.data_opcode op = ok true) : op ∈ wideOps := by
  apply wide_of_val
  by_cases isBif : op.val ∈ bifOpcodes
  · simp only [bifOpcodes, List.mem_cons, List.not_mem_nil, or_false] at isBif
    simp only [wideOpcodes, List.mem_cons, List.not_mem_nil, or_false]
    omega
  unfold ssa.program.data_opcode at h
  rw [bif_opcode_eq, bind_ok] at h
  rcases ite_true h with ⟨c, _⟩ | ⟨_, h⟩
  · exact absurd (of_decide_eq_true c) isBif
  clear isBif
  iterate 3
    rcases ite_true h with ⟨c, _⟩ | ⟨_, h⟩
    · subst c
      decide
  iterate 3
    rcases ite_true h with ⟨c, h⟩ | ⟨_, h⟩
    · have e := Result.ok_injective h
      clear h
      simp only [decide_eq_true_eq] at e
      simp only [wideOpcodes, List.mem_cons, List.not_mem_nil, or_false]
      scalar_tac
  rcases ite_true h with ⟨ge96, h⟩ | ⟨_, h⟩
  · unfold ssa.program.data_opcode_high at h
    rcases ite_true h with ⟨le102, _⟩ | ⟨_, h⟩
    · have : 96 ≤ op.val ∧ op.val ≤ 102 := by scalar_tac
      simp only [wideOpcodes, List.mem_cons, List.not_mem_nil, or_false]
      omega
    iterate 36
      rcases ite_true h with ⟨c, _⟩ | ⟨_, h⟩
      · subst c
        decide
    have e := Result.ok_injective h
    clear h
    simp only [decide_eq_true_eq] at e
    subst e
    decide
  · iterate 7
      rcases ite_true h with ⟨c, _⟩ | ⟨_, h⟩
      · subst c
        decide
    have e := Result.ok_injective h
    clear h
    simp only [decide_eq_true_eq] at e
    subst e
    decide

/-- `all_sources`: every item is a source operand. -/
private theorem all_sources_true {items : Slice beam.BeamArg} (h : ssa.program.all_sources items = ok true) :
    ∀ a ∈ items.val, Frontend.IsSource a := by
  unfold ssa.program.all_sources ssa.program.all_sources_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true → ∀ j (hj : j < items.val.length), j < UScalar.val k →
      Frontend.IsSource items.val[j]) s.1 s.2)
    (fun r : Bool => r = true → ∀ j (hj : j < items.val.length), Frontend.IsSource items.val[j]) ?_ ?_
    (true, 0#usize) _ (by (try dsimp only); exact fun _ j _ h2 => by simp at h2) h rfl
  · intro a mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact q j hj
  · rintro ⟨all, k⟩ ⟨all', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.all_sources_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      have lt' := slt.mp lt
      rw [sidx_eq lt', bind_ok] at step
      obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨all1, hall1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have kv := succ_val hk1
      intro t j hj h2
      have both : b = true ∧ all = true := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hall1 <;>
          cases Result.ok_injective hall1 <;> simp_all
      rcases Nat.lt_or_ge j k.val with lt2 | ge
      · exact inv both.2 j hj lt2
      · have : j = k.val := by omega
        subst this
        have hb' := both.1
        subst hb'
        exact source_operand_true hb
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨all, k⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.all_sources_loop.body at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      rw [sidx_eq (slt.mp lt), bind_ok] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge : items.val.length ≤ k.val := by have := slt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro t j hj
      exact inv t j hj (by omega)

private theorem slice_get {α} {v : Slice α} {i : Usize} {x : α} (h : Slice.index_usize v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h
  rw [e]; exact List.getElem?_eq_getElem hi

/-- The check of a test or a comparison: its fail label is not 0. -/
private theorem fail_narrow_true {args : Slice beam.BeamArg} {n : Usize}
    (h : (if Slice.len args = n then do
        let ba ← Slice.index_usize args 0#usize
        ssa.program.nonzero_label ba
      else ok false) = ok true) :
    ∀ l, args.val[0]? = some (.Label l) → l.val ≠ 0 := by
  split at h
  · obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨l0, rfl, nz⟩ := nonzero_label_true h
    intro l at0
    have g0 : args.val[0]? = some (.Label l0) := slice_get h0
    rw [g0] at at0
    cases at0
    exact nz
  · simp at h

private theorem zero_label_true {a : beam.BeamArg} (h : ssa.program.zero_label a = ok true) :
    a = .Label 0#u32 := by
  cases a <;> simp [ssa.program.zero_label] at h
  rw [h]

/-- `make_fun3`: an index, a destination and a list of sources. -/
private theorem make_fun_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.make_fun_narrow args = ok true) :
    ∃ (i : U64) (dst : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
      args.val = [.Unsigned i, dst, .List l] ∧ ∀ a ∈ l.val, Frontend.IsSource a := by
  unfold ssa.program.make_fun_narrow at h
  by_cases three : Slice.len args = 3#usize
  · simp only [three, ↓reduceIte] at h
    have len : args.val.length = 3 := by
      have := congrArg UScalar.val three
      simpa [Slice.len] using this
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have u : ∃ i, a0 = .Unsigned i := by
      cases a0 <;> first | exact ⟨_, rfl⟩ | (simp at hb; subst hb; simp at h)
    obtain ⟨i, rfl⟩ := u
    have bt : b = true := by simpa using hb.symm
    subst bt
    simp only [↓reduceIte] at h
    obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have lst : ∃ l, a2 = .List l := by
      cases a2 <;> first | exact ⟨_, rfl⟩ | simp at h
    obtain ⟨l, rfl⟩ := lst
    have sources := all_sources_true h
    rw [deref_args'] at sources
    obtain ⟨dst, h1⟩ : ∃ dst, args.val[1]? = some dst :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨i, dst, l, list_three len (slice_get h0) h1 (slice_get h2), sources⟩
  · simp [three] at h

/-- `put_map_assoc` and `put_map_exact` (`put_map_narrow`). -/
private theorem put_map_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.put_map_narrow args = ok true) :
    ∃ (src dst live : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
      args.val = [.Label 0#u32, src, dst, live, .List l] ∧ l.val.length % 2 = 0 ∧ 2 ≤ l.val.length ∧
        ∀ a ∈ l.val, Frontend.IsSource a := by
  unfold ssa.program.put_map_narrow at h
  by_cases five : Slice.len args = 5#usize
  · simp only [five, ↓reduceIte] at h
    have len : args.val.length = 5 := by
      have := congrArg UScalar.val five
      simpa [Slice.len] using this
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have bt : b = true := by cases b <;> first | rfl | simp at h
    subst bt
    simp only [↓reduceIte] at h
    have hz : a0 = .Label 0#u32 := zero_label_true hb
    obtain ⟨a4, h4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have lst : ∃ l, a4 = .List l := by
      cases a4 <;> first | exact ⟨_, rfl⟩ | simp at h
    obtain ⟨l, rfl⟩ := lst
    try dsimp only at h
    have lenl : (alloc.vec.Vec.len l).val = l.val.length := alloc.vec.Vec.len_val l
    by_cases two : alloc.vec.Vec.len l >= 2#usize
    · rw [if_pos two] at h
      obtain ⟨r, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have rv : r.val = l.val.length % 2 := by
        have sp := UScalar.rem_spec (alloc.vec.Vec.len l) (y := 2#usize) (by decide)
        rw [hr] at sp
        simp only [Aeneas.Std.WP.spec_ok] at sp
        rw [sp, ← lenl]
        rfl
      by_cases even : r = 0#usize
      · rw [if_pos even] at h
        have sources := all_sources_true h
        rw [deref_args'] at sources
        have two' : 2 ≤ l.val.length := by scalar_tac
        have ev : r.val = 0 := by rw [even]; rfl
        have g0 : args.val[0]? = some (.Label 0#u32) := by rw [← hz]; exact slice_get h0
        have g4 : args.val[4]? = some (.List l) := slice_get h4
        have hval : ∃ w x y, args.val = [.Label 0#u32, w, x, y, .List l] := by
          match hx : args.val with
          | [v, w, x, y, z] =>
            rw [hx] at g0 g4
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g4
            exact ⟨w, x, y, by rw [g0, g4]⟩
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
            rw [hx] at len; simp at len
        obtain ⟨src, dst, live, eq⟩ := hval
        exact ⟨src, dst, live, l, eq, by omega, by omega, sources⟩
      · rw [if_neg even] at h
        simp at h
    · rw [if_neg two] at h
      simp at h
  · simp [five] at h

/-- `has_map_fields` (`map_keys_narrow`). -/
private theorem map_keys_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.map_keys_narrow args = ok true) :
    ∃ (f : U32) (src : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
      args.val = [.Label f, src, .List l] ∧ f.val ≠ 0 ∧ 0 < l.val.length ∧ l.val.length ≤ 15 ∧
        ∀ a ∈ l.val, Frontend.IsSource a := by
  unfold ssa.program.map_keys_narrow at h
  by_cases three : Slice.len args = 3#usize
  · simp only [three, ↓reduceIte] at h
    have len : args.val.length = 3 := by
      have := congrArg UScalar.val three
      simpa [Slice.len] using this
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have bt : b = true := by cases b <;> first | rfl | simp at h
    subst bt
    simp only [↓reduceIte] at h
    obtain ⟨f, hf, nz⟩ := nonzero_label_true hb
    obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have lst : ∃ l, a2 = .List l := by
      cases a2 <;> first | exact ⟨_, rfl⟩ | simp at h
    obtain ⟨l, rfl⟩ := lst
    try dsimp only at h
    have lenl : (alloc.vec.Vec.len l).val = l.val.length := alloc.vec.Vec.len_val l
    obtain ⟨e, he, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases e
    swap
    · simp at h
    have pos : 0 < l.val.length := by
      rcases Nat.eq_zero_or_pos l.val.length with zero | pos
      · simp [alloc.vec.Vec.is_empty, zero] at he
      · exact pos
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases few : alloc.vec.Vec.len l <= 15#usize
    · rw [if_pos few] at h
      have sources := all_sources_true h
      rw [deref_args'] at sources
      have few' : l.val.length ≤ 15 := by scalar_tac
      obtain ⟨src, h1⟩ : ∃ src, args.val[1]? = some src := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨f, src, l, list_three len (by rw [← hf]; exact slice_get h0) h1 (slice_get h2), nz, pos, by omega, sources⟩
    · rw [if_neg few] at h
      simp at h
  · simp [three] at h

/-- `get_map_elements` (`get_map_narrow`). -/
private theorem get_map_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.get_map_narrow args = ok true) :
    ∃ (f : U32) (src : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
      args.val = [.Label f, src, .List l] ∧ f.val ≠ 0 ∧ l.val.length % 2 = 0 ∧ 2 ≤ l.val.length ∧
        ∀ (k : Nat) (hk : k < l.val.length),
          (k % 2 = 0 → Frontend.IsSource l.val[k]) ∧ (k % 2 = 1 → Frontend.IsReg l.val[k]) := by
  unfold ssa.program.get_map_narrow at h
  by_cases three : Slice.len args = 3#usize
  · simp only [three, ↓reduceIte] at h
    have len : args.val.length = 3 := by
      have := congrArg UScalar.val three
      simpa [Slice.len] using this
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have bt : b = true := by cases b <;> first | rfl | simp at h
    subst bt
    simp only [↓reduceIte] at h
    obtain ⟨f, hf, nz⟩ := nonzero_label_true hb
    obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have lst : ∃ l, a2 = .List l := by
      cases a2 <;> first | exact ⟨_, rfl⟩ | simp at h
    obtain ⟨l, rfl⟩ := lst
    try dsimp only at h
    have pairs := map_pairs_true h
    rw [BeamcProofs.Ssa.deref_val] at pairs
    obtain ⟨src, h1⟩ : ∃ src, args.val[1]? = some src := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨f, src, l, list_three len (by rw [← hf]; exact slice_get h0) h1 (slice_get h2), nz, pairs⟩
  · simp [three] at h

/-- `update_record_pos` returns `true` only on an `Unsigned` position in `1 ..= size`. -/
private theorem update_record_pos_true {a : beam.BeamArg} {size : U64}
    (h : ssa.program.update_record_pos a size = ok true) :
    ∃ v : U64, a = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val := by
  cases a <;> simp [ssa.program.update_record_pos] at h
  exact ⟨_, rfl, by scalar_tac, by scalar_tac⟩

/-- `update_record_pairs_narrow` checks even length `≥ 2`, a `1 ..= size` position at even indices,
and a source operand at odd indices. -/
private theorem update_record_pairs_true {items : Slice beam.BeamArg} {size : U64}
    (h : ssa.program.update_record_pairs_narrow items size = ok true) :
    items.val.length % 2 = 0 ∧ 2 ≤ items.val.length ∧
      ∀ (k : Nat) (hk : k < items.val.length),
        (k % 2 = 0 → ∃ v : U64, items.val[k] = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val) ∧
          (k % 2 = 1 → Frontend.IsSource items.val[k]) := by
  unfold ssa.program.update_record_pairs_narrow at h
  have lenv : (Slice.len items).val = items.val.length := Slice.len_val items
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have mv : m.val = items.val.length % 2 := by
    have sp := UScalar.rem_spec (Slice.len items) (y := 2#usize) (by decide)
    rw [hm] at sp
    simp only [Aeneas.Std.WP.spec_ok] at sp
    rw [sp, ← lenv]
    rfl
  obtain ⟨all0, hall0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have init : all0 = true → items.val.length % 2 = 0 ∧ 2 ≤ items.val.length := by
    intro is
    by_cases even : m = 0#usize
    · simp only [even, ↓reduceIte] at hall0
      have r := Result.ok_injective hall0
      have two : 2 ≤ items.val.length := by rw [is] at r; scalar_tac
      exact ⟨by rw [← mv, even]; rfl, two⟩
    · simp only [even, ↓reduceIte] at hall0
      cases Result.ok_injective hall0
      cases is
  unfold ssa.program.update_record_pairs_narrow_loop at h
  refine BeamcProofs.Ssa.loop_ind _ (fun st => items.val.length - st.2.val)
    (fun st => (st.1 = true → items.val.length % 2 = 0 ∧ 2 ≤ items.val.length) ∧
      (st.1 = true → ∀ j, j < st.2.val → ∀ (hj : j < items.val.length),
        (j % 2 = 0 → ∃ v : U64, items.val[j] = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val) ∧
          (j % 2 = 1 → Frontend.IsSource items.val[j])))
    (fun b => b = true → items.val.length % 2 = 0 ∧ 2 ≤ items.val.length ∧
      ∀ k (hk : k < items.val.length),
        (k % 2 = 0 → ∃ v : U64, items.val[k] = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val) ∧
          (k % 2 = 1 → Frontend.IsSource items.val[k]))
    ?_ (all0, 0#usize) true ⟨init, fun _ j hj => by simp at hj⟩ h rfl
  rintro ⟨all, k⟩ inv
  dsimp only at inv
  constructor
  · intro y doneStep is
    try dsimp only at doneStep
    simp only [ssa.program.update_record_pairs_narrow_loop.body] at doneStep
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at doneStep
      obtain ⟨_, _, doneStep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp doneStep
      obtain ⟨_, _, doneStep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp doneStep
      obtain ⟨_, _, doneStep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp doneStep
      exact absurd doneStep cont_done
    · simp only [lt, ↓reduceIte] at doneStep
      have r := ControlFlow.done.inj (Result.ok_injective doneStep)
      subst r
      have ge : items.val.length ≤ k.val := by scalar_tac
      exact ⟨(inv.1 is).1, (inv.1 is).2, fun j hj => inv.2 is j (by omega) hj⟩
  · rintro ⟨all1, k1⟩ step
    try dsimp only at step
    simp only [ssa.program.update_record_pairs_narrow_loop.body] at step
    by_cases lt : k < Slice.len items
    · simp only [lt, ↓reduceIte] at step
      have lt' : k.val < items.val.length := by scalar_tac
      obtain ⟨par, hpar, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have parv : par.val = k.val % 2 := by
        have sp := UScalar.rem_spec k (y := 2#usize) (by decide)
        rw [hpar] at sp
        simp only [Aeneas.Std.WP.spec_ok] at sp
        rw [sp]
        rfl
      obtain ⟨all1', hall1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1', hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have kv : k1'.val = k.val + 1 := succ_val hk1
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun is => ?_, fun is j hj hj' => ?_⟩, by dsimp only; omega⟩
      all_goals
        split at hall1
        · rename_i z
          have zv : k.val % 2 = 0 := by rw [← parv, z]; rfl
          rw [sidx_eq lt', bind_ok] at hall1
          obtain ⟨b, hb, hall1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hall1
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
            cases Result.ok_injective hall1; cases is
          · simp only [↓reduceIte] at hall1
            cases Result.ok_injective hall1
            first
              | exact inv.1 is
              | (dsimp only at hj
                 rcases Nat.lt_or_ge j k.val with lt2 | ge
                 · exact inv.2 is j lt2 hj'
                 · have same : j = k.val := by omega
                   subst same
                   exact ⟨fun _ => update_record_pos_true hb, fun o => by omega⟩)
        · rename_i z
          have zv : k.val % 2 = 1 := by
            have : par.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by simp [e]))
            omega
          rw [sidx_eq lt', bind_ok] at hall1
          obtain ⟨b, hb, hall1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hall1
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
            cases Result.ok_injective hall1; cases is
          · simp only [↓reduceIte] at hall1
            cases Result.ok_injective hall1
            first
              | exact inv.1 is
              | (dsimp only at hj
                 rcases Nat.lt_or_ge j k.val with lt2 | ge
                 · exact inv.2 is j lt2 hj'
                 · have same : j = k.val := by omega
                   subst same
                   exact ⟨fun e => by omega, fun _ => source_operand_true hb⟩)
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont

/-- `bs_create_bin` (`bs_create_bin_narrow`). -/
private theorem bs_create_bin_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.bs_create_bin_narrow args = ok true) :
    ∃ (heap : beam.BeamArg) (live unit : U64) (dst : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
      args.val = [.Label 0#u32, heap, .Unsigned live, .Unsigned unit, dst, .List l] ∧
        unit.val ≤ U32.max ∧ l.val.length % 6 = 0 := by
  unfold ssa.program.bs_create_bin_narrow at h
  by_cases six : Slice.len args = 6#usize
  · simp only [six, ↓reduceIte] at h
    have len : args.val.length = 6 := by
      have := congrArg UScalar.val six
      simpa [Slice.len] using this
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b0, hb0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b0t : b0 = true := by cases b0 <;> first | rfl | simp at h
    subst b0t
    simp only [↓reduceIte] at h
    have ha0 : a0 = .Label 0#u32 := zero_label_true hb0
    obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hlive : ∃ live, a2 = .Unsigned live := by
      cases a2 <;> first | exact ⟨_, rfl⟩ | (simp at hb2; subst hb2; simp at h)
    obtain ⟨live, hliveEq⟩ := hlive
    have b2t : b2 = true := by rw [hliveEq] at hb2; simpa using hb2.symm
    subst b2t
    simp only [↓reduceIte] at h
    obtain ⟨a3, h3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hunit : ∃ unit : U64, a3 = .Unsigned unit ∧ unit.val ≤ U32.max := by
      cases a3 with
      | Unsigned u =>
        have bu : b3 = true := by cases b3 <;> first | rfl | simp at h
        subst bu
        obtain ⟨u32m, hu32m, hb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb3
        have u32v : u32m.val = U32.max := by
          simp only [lift, Result.ok.injEq] at hu32m
          rw [← hu32m, UScalar.cast_val_eq]
          simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits, UScalarTy.U64_numBits_eq]
        have hle : u ≤ u32m := by
          have := Result.ok_injective hb3
          simpa using this
        exact ⟨u, rfl, by scalar_tac⟩
      | _ => simp at hb3; subst hb3; simp at h
    obtain ⟨unit, hunitEq, unitLe⟩ := hunit
    have b3t : b3 = true := by cases b3 <;> first | rfl | simp at h
    subst b3t
    simp only [↓reduceIte] at h
    obtain ⟨a5, h5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hlist : ∃ l, a5 = .List l ∧ l.val.length % 6 = 0 := by
      cases a5 with
      | List l =>
        refine ⟨l, rfl, ?_⟩
        simp only [alloc.vec.Vec.len] at h
        obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have hi2z : i2 = 0#usize := by simpa using Result.ok_injective h
        have sp := UScalar.rem_spec (alloc.vec.Vec.len l) (y := 6#usize) (by decide)
        rw [hi2] at sp
        simp only [Aeneas.Std.WP.spec_ok] at sp
        have hv : i2.val = l.val.length % 6 := by
          simpa [alloc.vec.Vec.len_val] using sp
        rw [← hv, hi2z]
        rfl
      | _ => simp at h
    obtain ⟨l, hlistEq, mod6⟩ := hlist
    have g0 : args.val[0]? = some (.Label 0#u32) := by rw [← ha0]; exact slice_get h0
    have g2 : args.val[2]? = some (.Unsigned live) := by rw [← hliveEq]; exact slice_get h2
    have g3 : args.val[3]? = some (.Unsigned unit) := by rw [← hunitEq]; exact slice_get h3
    have g5 : args.val[5]? = some (.List l) := by rw [← hlistEq]; exact slice_get h5
    have hval : ∃ heap dst, args.val = [.Label 0#u32, heap, .Unsigned live, .Unsigned unit, dst, .List l] := by
      match hx : args.val with
      | [v0, v1, v2, v3, v4, v5] =>
        rw [hx] at g0 g2 g3 g5
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g2 g3 g5
        exact ⟨v1, v4, by rw [g0, g2, g3, g5]⟩
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        rw [hx] at len; simp at len
    obtain ⟨heap, dst, argsEq⟩ := hval
    exact ⟨heap, live, unit, dst, l, argsEq, unitLe, mod6⟩
  · simp [six] at h

/-- `update_record` (`update_record_narrow`). -/
private theorem update_record_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.update_record_narrow args = ok true) :
    ∃ (i : U32) (size : U64) (src dst : beam.BeamArg) (l : alloc.vec.Vec beam.BeamArg),
      args.val = [.Atom i, .Unsigned size, src, dst, .List l] ∧
        size.val ≤ U32.max ∧ Frontend.IsSource src ∧ l.val.length % 2 = 0 ∧ 2 ≤ l.val.length ∧
        ∀ (k : Nat) (hk : k < l.val.length),
          (k % 2 = 0 → ∃ v : U64, l.val[k] = .Unsigned v ∧ 0 < v.val ∧ v.val ≤ size.val) ∧
            (k % 2 = 1 → Frontend.IsSource l.val[k]) := by
  unfold ssa.program.update_record_narrow at h
  by_cases five : Slice.len args = 5#usize
  · simp only [five, ↓reduceIte] at h
    have len : args.val.length = 5 := by
      have := congrArg UScalar.val five
      simpa [Slice.len] using this
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b0, hb0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hint : ∃ i, a0 = .Atom i := by
      cases a0 <;> first | exact ⟨_, rfl⟩ | (simp at hb0; subst hb0; simp at h)
    obtain ⟨i, hi⟩ := hint
    have b0t : b0 = true := by rw [hi] at hb0; simpa using hb0.symm
    subst b0t
    simp only [↓reduceIte] at h
    obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have sz : ∃ size, a1 = .Unsigned size := by
      cases a1 <;> first | exact ⟨_, rfl⟩ | simp at h
    obtain ⟨size, hsz⟩ := sz
    rw [hsz] at h
    try dsimp only at h
    obtain ⟨u32m, hu32m, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have u32v : u32m.val = U32.max := by
      simp only [lift, Result.ok.injEq] at hu32m
      rw [← hu32m, UScalar.cast_val_eq]
      simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits, UScalarTy.U64_numBits_eq]
    by_cases fit : size <= u32m
    · rw [if_pos fit] at h
      obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have bt : b = true := by cases b <;> first | rfl | simp at h
      subst bt
      simp only [↓reduceIte] at h
      have srcOk : Frontend.IsSource a2 := source_operand_true hb
      obtain ⟨a4, h4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have lst : ∃ l, a4 = .List l := by
        cases a4 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨l, hl⟩ := lst
      rw [hl] at h
      try dsimp only at h
      have pairs := update_record_pairs_true h
      rw [BeamcProofs.Ssa.deref_val] at pairs
      have g0 : args.val[0]? = some (.Atom i) := by rw [← hi]; exact slice_get h0
      have g1 : args.val[1]? = some (.Unsigned size) := by rw [← hsz]; exact slice_get h1
      have g2 : args.val[2]? = some a2 := slice_get h2
      have g4 : args.val[4]? = some (.List l) := by rw [← hl]; exact slice_get h4
      have hval : ∃ d, args.val = [.Atom i, .Unsigned size, a2, d, .List l] := by
        match hx : args.val with
        | [v0, v1, v2, v3, v4] =>
          rw [hx] at g0 g1 g2 g4
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1 g2 g4
          exact ⟨v3, by rw [g0, g1, g2, g4]⟩
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
          rw [hx] at len; simp at len
      obtain ⟨dst, eq⟩ := hval
      exact ⟨i, size, a2, dst, l, eq, by scalar_tac, srcOk, pairs⟩
    · rw [if_neg fit] at h; simp at h
  · simp [five] at h

/-- **`data_narrow` gives the shape of the opcode** (`LiftAdmit.wideShape`). -/
private theorem data_narrow_true {ins : beam.BeamInstr}
    (h : ssa.program.data_narrow ins.opcode (alloc.vec.Vec.deref ins.args) = ok true) :
    wideShape ins.opcode.val ins := by
  have args : (alloc.vec.Vec.deref ins.args).val = ins.args.val := deref_args' ins.args
  unfold ssa.program.data_narrow at h
  by_cases o9 : ins.opcode = 9#u16
  · have v9 : ins.opcode.val = 9 := by simp [o9]
    simp only [wideShape, v9, true_or, ↓reduceIte]
    trivial
  have n9 : ins.opcode.val ≠ 9 := fun same => o9 (UScalar.eq_of_val_eq (by simpa using same))
  by_cases o7 : ins.opcode = 7#u16
  · have v7 : ins.opcode.val = 7 := by simp [o7]
    simp only [wideShape, v7, true_or, or_true, ↓reduceIte]
    trivial
  have n7 : ins.opcode.val ≠ 7 := fun same => o7 (UScalar.eq_of_val_eq (by simpa using same))
  by_cases o8 : ins.opcode = 8#u16
  · have v8 : ins.opcode.val = 8 := by simp [o8]
    simp only [wideShape, v8, or_true, ↓reduceIte]
    trivial
  have n8 : ins.opcode.val ≠ 8 := fun same => o8 (UScalar.eq_of_val_eq (by simpa using same))
  by_cases o20 : ins.opcode = 20#u16
  · have v20 : ins.opcode.val = 20 := by simp [o20]
    simp only [wideShape, v20, or_true, ↓reduceIte]
    trivial
  have n20 : ins.opcode.val ≠ 20 := fun same => o20 (UScalar.eq_of_val_eq (by simpa using same))
  rw [beam.opcodes.OP_BIF0, if_neg o9, if_neg o7, if_neg o8, if_neg o20] at h
  by_cases o21 : ins.opcode = 21#u16
  · simp only [o21, ↓reduceIte] at h
    have shape : recvEmptyShape ins := by
      unfold recvEmptyShape
      simp only [core.slice.Slice.is_empty, Result.ok.injEq, decide_eq_true_eq] at h
      exact List.eq_nil_of_length_eq_zero (by simpa [Slice.len, args] using h)
    simpa [wideShape, o21] using shape
  have n21 : ins.opcode.val ≠ 21 := fun same => o21 (UScalar.eq_of_val_eq (by simpa using same))
  rw [if_neg o21] at h
  by_cases o22 : ins.opcode = 22#u16
  · simp only [o22, ↓reduceIte] at h
    have shape : recvEmptyShape ins := by
      unfold recvEmptyShape
      simp only [core.slice.Slice.is_empty, Result.ok.injEq, decide_eq_true_eq] at h
      exact List.eq_nil_of_length_eq_zero (by simpa [Slice.len, args] using h)
    simpa [wideShape, o22] using shape
  have n22 : ins.opcode.val ≠ 22 := fun same => o22 (UScalar.eq_of_val_eq (by simpa using same))
  rw [if_neg o22] at h
  by_cases o23 : ins.opcode = 23#u16
  · simp only [o23, ↓reduceIte] at h
    split at h
    · rename_i two
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨l, rfl, lnz⟩ := nonzero_label_true h
      have len : ins.args.val.length = 2 := by
        have := congrArg UScalar.val two
        simpa [Slice.len, args] using this
      have g0 : ins.args.val[0]? = some (.Label l) := by rw [← args]; exact slice_get h0
      have shape : recvLabel2Shape ins := by
        match hx : ins.args.val with
        | [v0, v1] =>
          rw [hx] at g0
          have hv0 : v0 = .Label l := Option.some.inj (by simpa using g0)
          exact ⟨l, v1, by rw [hx, hv0], fun e => lnz (congrArg UScalar.val e)⟩
        | [] | [_] | _ :: _ :: _ :: _ => rw [hx] at len; simp at len
      simpa [wideShape, o23] using shape
    · simp at h
  have n23 : ins.opcode.val ≠ 23 := fun same => o23 (UScalar.eq_of_val_eq (by simpa using same))
  rw [if_neg o23] at h
  by_cases o26 : ins.opcode = 26#u16
  · simp only [o26, ↓reduceIte] at h
    split at h
    · rename_i two
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨l, rfl, lnz⟩ := nonzero_label_true h
      have len : ins.args.val.length = 2 := by
        have := congrArg UScalar.val two
        simpa [Slice.len, args] using this
      have g0 : ins.args.val[0]? = some (.Label l) := by rw [← args]; exact slice_get h0
      have shape : recvLabel2Shape ins := by
        match hx : ins.args.val with
        | [v0, v1] =>
          rw [hx] at g0
          have hv0 : v0 = .Label l := Option.some.inj (by simpa using g0)
          exact ⟨l, v1, by rw [hx, hv0], fun e => lnz (congrArg UScalar.val e)⟩
        | [] | [_] | _ :: _ :: _ :: _ => rw [hx] at len; simp at len
      simpa [wideShape, o26] using shape
    · simp at h
  have n26 : ins.opcode.val ≠ 26 := fun same => o26 (UScalar.eq_of_val_eq (by simpa using same))
  rw [if_neg o26] at h
  by_cases o24 : ins.opcode = 24#u16
  · simp only [o24, ↓reduceIte] at h
    split at h
    · rename_i one
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨l, rfl, lnz⟩ := nonzero_label_true h
      have len : ins.args.val.length = 1 := by
        have := congrArg UScalar.val one
        simpa [Slice.len, args] using this
      have g0 : ins.args.val[0]? = some (.Label l) := by rw [← args]; exact slice_get h0
      have shape : recvLabel1Shape ins := by
        match hx : ins.args.val with
        | [v0] =>
          rw [hx] at g0
          have hv0 : v0 = .Label l := Option.some.inj (by simpa using g0)
          exact ⟨l, by rw [hx, hv0], fun e => lnz (congrArg UScalar.val e)⟩
        | [] | _ :: _ :: _ => rw [hx] at len; simp at len
      simpa [wideShape, o24] using shape
    · simp at h
  have n24 : ins.opcode.val ≠ 24 := fun same => o24 (UScalar.eq_of_val_eq (by simpa using same))
  rw [if_neg o24] at h
  by_cases o25 : ins.opcode = 25#u16
  · simp only [o25, ↓reduceIte] at h
    split at h
    · rename_i one
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨l, rfl, lnz⟩ := nonzero_label_true h
      have len : ins.args.val.length = 1 := by
        have := congrArg UScalar.val one
        simpa [Slice.len, args] using this
      have g0 : ins.args.val[0]? = some (.Label l) := by rw [← args]; exact slice_get h0
      have shape : recvLabel1Shape ins := by
        match hx : ins.args.val with
        | [v0] =>
          rw [hx] at g0
          have hv0 : v0 = .Label l := Option.some.inj (by simpa using g0)
          exact ⟨l, by rw [hx, hv0], fun e => lnz (congrArg UScalar.val e)⟩
        | [] | _ :: _ :: _ => rw [hx] at len; simp at len
      simpa [wideShape, o25] using shape
    · simp at h
  have n25 : ins.opcode.val ≠ 25 := fun same => o25 (UScalar.eq_of_val_eq (by simpa using same))
  rw [if_neg o25, bif_opcode_eq, bind_ok] at h
  by_cases isBif : ins.opcode.val ∈ bifOpcodes
  · simp only [isBif, decide_true, ↓reduceIte] at h
    have shape : labelFailShape ins := by
      split at h
      · obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases a0 <;> simp at h
        rename_i l
        have g0 : (alloc.vec.Vec.deref ins.args).val[0]? = some (.Label l) := slice_get h0
        rw [args] at g0
        exact ⟨l, g0⟩
      · simp at h
    simpa [wideShape, n9, n7, n8, n20, n21, n22, n23, n26, n24, n25, isBif] using shape
  simp only [isBif, decide_false, Bool.false_eq_true, ↓reduceIte] at h
  by_cases o44 : ins.opcode ≤ 44#u16
  · simp only [o44, ↓reduceIte] at h
    have shape := fail_narrow_true h
    rw [args] at shape
    have le : ins.opcode.val ≤ 44 := by scalar_tac
    simpa [wideShape, failShape, le, n9, n7, n8, n20, n21, n22, n23, n26, n24, n25, isBif] using shape
  simp only [o44, ↓reduceIte] at h
  by_cases o48 : ins.opcode = 48#u16
  · simp only [o48, ↓reduceIte] at h
    have shape := fail_narrow_true h
    rw [args] at shape
    simpa [wideShape, failShape, bifOpcodes, o48] using shape
  simp only [o48, ↓reduceIte] at h
  by_cases o52 : ins.opcode = 52#u16
  · simp only [o52, ↓reduceIte] at h
    have shape := fail_narrow_true h
    rw [args] at shape
    simpa [wideShape, failShape, bifOpcodes, o52] using shape
  simp only [o52, ↓reduceIte] at h
  by_cases o56 : ins.opcode = 56#u16
  · simp only [o56, ↓reduceIte] at h
    have shape := fail_narrow_true h
    rw [args] at shape
    simpa [wideShape, failShape, bifOpcodes, o56] using shape
  simp only [o56, ↓reduceIte] at h
  by_cases o57 : ins.opcode = 57#u16
  · simp only [o57, ↓reduceIte] at h
    have shape := fail_narrow_true h
    rw [args] at shape
    simpa [wideShape, failShape, bifOpcodes, o57] using shape
  simp only [o57, ↓reduceIte] at h
  by_cases o156 : ins.opcode = 156#u16
  · simp only [o156, ↓reduceIte] at h
    have shape := fail_narrow_true h
    rw [args] at shape
    simpa [wideShape, failShape, bifOpcodes, o156] using shape
  simp only [o156, ↓reduceIte] at h
  by_cases o58 : ins.opcode = 58#u16
  · simp only [o58, ↓reduceIte] at h
    have shape : testArityShape ins := by
      split at h
      · obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b
        · simp at h
        simp only [↓reduceIte] at h
        obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨l0, rfl, nz⟩ := nonzero_label_true hb
        have g0 : ins.args.val[0]? = some (.Label l0) := by rw [← args]; exact slice_get h0
        have g2 : ins.args.val[2]? = some a2 := by rw [← args]; exact slice_get h2
        refine ⟨fun l at0 => ?_, fun n at2 => ?_⟩
        · rw [g0] at at0
          cases at0
          exact nz
        · rw [g2] at at2
          cases at2
          simp only [lift, bind_ok] at h
          have le := Result.ok_injective h
          simp only [decide_eq_true_eq] at le
          have : (UScalar.cast .U64 core.num.U32.MAX).val = U32.max := by
            simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
          scalar_tac
      · simp at h
    simpa [wideShape, bifOpcodes, o58] using shape
  simp only [o58, ↓reduceIte] at h
  by_cases o59 : ins.opcode = 59#u16
  · simp only [o59, ↓reduceIte] at h
    have shape : selectWideShape ins := by
      have shape := select_val_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o59] using shape
  simp only [o59, ↓reduceIte] at h
  by_cases o60 : ins.opcode = 60#u16
  · simp only [o60, ↓reduceIte] at h
    have shape : selectWideShape ins := by
      have shape := select_val_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o60] using shape
  simp only [o60, ↓reduceIte] at h
  by_cases o164 : ins.opcode = 164#u16
  · simp only [o164, ↓reduceIte] at h
    have shape : putTupleShape ins := by
      split at h
      · obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have g1 : ins.args.val[1]? = some a1 := by rw [← args]; exact slice_get h1
        intro dst values shape
        rw [shape] at g1
        obtain rfl : a1 = .List values := (Option.some.inj g1).symm
        simp only at h
        have sources := all_sources_true h
        rwa [deref_args' values] at sources
      · simp at h
    simpa [wideShape, bifOpcodes, o164] using shape
  simp only [o164, ↓reduceIte] at h
  by_cases o171 : ins.opcode = 171#u16
  · simp only [o171, ↓reduceIte] at h
    have shape : makeFunWideShape ins := by
      have shape := make_fun_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o171] using shape
  simp only [o171, ↓reduceIte] at h
  by_cases lt96 : ins.opcode < 96#u16
  · simp only [lt96, ↓reduceIte] at h
    have o96 : ins.opcode.val ≠ 96 := by scalar_tac
    have o97 : ins.opcode.val ≠ 97 := by scalar_tac
    have o98 : ins.opcode.val ≠ 98 := by scalar_tac
    have o99 : ins.opcode.val ≠ 99 := by scalar_tac
    have o100 : ins.opcode.val ≠ 100 := by scalar_tac
    have o101 : ins.opcode.val ≠ 101 := by scalar_tac
    have o102 : ins.opcode.val ≠ 102 := by scalar_tac
    have o133 : ins.opcode.val ≠ 133 := by scalar_tac
    have o154 : ins.opcode.val ≠ 154 := by scalar_tac
    have o155 : ins.opcode.val ≠ 155 := by scalar_tac
    have o157 : ins.opcode.val ≠ 157 := by scalar_tac
    have o158 : ins.opcode.val ≠ 158 := by scalar_tac
    have o161 : ins.opcode.val ≠ 161 := by scalar_tac
    have o165 : ins.opcode.val ≠ 165 := by scalar_tac
    have o166 : ins.opcode.val ≠ 166 := by scalar_tac
    have o167 : ins.opcode.val ≠ 167 := by scalar_tac
    have o168 : ins.opcode.val ≠ 168 := by scalar_tac
    have o170 : ins.opcode.val ≠ 170 := by scalar_tac
    have o173 : ins.opcode.val ≠ 173 := by scalar_tac
    have o174 : ins.opcode.val ≠ 174 := by scalar_tac
    have o175 : ins.opcode.val ≠ 175 := by scalar_tac
    have o176 : ins.opcode.val ≠ 176 := by scalar_tac
    have o177 : ins.opcode.val ≠ 177 := by scalar_tac
    have o181 : ins.opcode.val ≠ 181 := by scalar_tac
    have o182 : ins.opcode.val ≠ 182 := by scalar_tac
    have other : ∀ {n : U16}, ¬ ins.opcode = n → ins.opcode.val ≠ n.val := fun differ same =>
      differ (UScalar.eq_of_val_eq same)
    have n44 : ¬ ins.opcode.val ≤ 44 := by scalar_tac
    have n48 : ins.opcode.val ≠ 48 := by simpa using other o48
    have n52 : ins.opcode.val ≠ 52 := by simpa using other o52
    have n56 : ins.opcode.val ≠ 56 := by simpa using other o56
    have n57 : ins.opcode.val ≠ 57 := by simpa using other o57
    have n58 : ins.opcode.val ≠ 58 := by simpa using other o58
    have n59 : ins.opcode.val ≠ 59 := by simpa using other o59
    have n60 : ins.opcode.val ≠ 60 := by simpa using other o60
    have n156 : ins.opcode.val ≠ 156 := by simpa using other o156
    have n164 : ins.opcode.val ≠ 164 := by simpa using other o164
    have n171 : ins.opcode.val ≠ 171 := by simpa using other o171
    simp only [wideShape, n9, n7, n8, n20, n21, n22, n23, n24, n25, n26, isBif, n44, n48, n52,
      n56, n57, n58, n59, n60, o96, o97, o98, o99, o100, o101, o102, o133,
      o154, o155, n156, o157, o158, o161, n164, o165, o166, o167, o168, o170, n171,
      o173, o174, o175, o176, o177, o181, o182,
      or_self, ↓reduceIte]
    trivial
  simp only [lt96, ↓reduceIte] at h
  by_cases le102 : ins.opcode <= 102#u16
  · simp only [le102, ↓reduceIte] at h
    unfold ssa.program.float_narrow at h
    have r96 : 96 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 102 := by scalar_tac
    by_cases o96 : ins.opcode = 96#u16
    · simp only [o96, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
      have shape : floatArg2Shape ins := by
        unfold floatArg2Shape
        have := congrArg UScalar.val h
        simpa [Slice.len, args] using this
      simpa [wideShape, bifOpcodes, o96] using shape
    rw [if_neg o96] at h
    by_cases o97 : ins.opcode = 97#u16
    · simp only [o97, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
      have shape : floatArg2Shape ins := by
        unfold floatArg2Shape
        have := congrArg UScalar.val h
        simpa [Slice.len, args] using this
      simpa [wideShape, bifOpcodes, o97] using shape
    rw [if_neg o97] at h
    by_cases o102 : ins.opcode = 102#u16
    · simp only [o102, ↓reduceIte] at h
      split at h
      · rename_i three
        obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have hz : a0 = .Label 0#u32 := zero_label_true h
        have len : ins.args.val.length = 3 := by
          have := congrArg UScalar.val three
          simpa [Slice.len, args] using this
        have g0 : ins.args.val[0]? = some (.Label 0#u32) := by rw [← hz, ← args]; exact slice_get h0
        have shape : floatZeroLabel3Shape ins := ⟨len, g0⟩
        simpa [wideShape, bifOpcodes, o102] using shape
      · simp at h
    rw [if_neg o102] at h
    dsimp only at h
    split at h
    · rename_i four
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have hz : a0 = .Label 0#u32 := zero_label_true h
      have len : ins.args.val.length = 4 := by
        have := congrArg UScalar.val four
        simpa [Slice.len, args] using this
      have g0 : ins.args.val[0]? = some (.Label 0#u32) := by rw [← hz, ← args]; exact slice_get h0
      have o98_101 : ins.opcode.val = 98 ∨ ins.opcode.val = 99 ∨ ins.opcode.val = 100 ∨ ins.opcode.val = 101 := by
        have n96 : ins.opcode.val ≠ 96 := fun e => o96 (UScalar.eq_of_val_eq (by simpa using e))
        have n97 : ins.opcode.val ≠ 97 := fun e => o97 (UScalar.eq_of_val_eq (by simpa using e))
        have n102 : ins.opcode.val ≠ 102 := fun e => o102 (UScalar.eq_of_val_eq (by simpa using e))
        omega
      have shape : floatZeroLabel4Shape ins := ⟨len, g0⟩
      rcases o98_101 with e | e | e | e <;>
        simpa [wideShape, bifOpcodes, e] using shape
    · simp at h
  simp only [le102, ↓reduceIte] at h
  unfold ssa.program.data_narrow_high at h
  by_cases o154 : ins.opcode = 154#u16
  · simp only [o154, ↓reduceIte] at h
    have shape : putMapShape ins := by
      have shape := put_map_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o154] using shape
  simp only [o154, ↓reduceIte] at h
  by_cases o155 : ins.opcode = 155#u16
  · simp only [o155, ↓reduceIte] at h
    have shape : putMapShape ins := by
      have shape := put_map_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o155] using shape
  simp only [o155, ↓reduceIte] at h
  by_cases o157 : ins.opcode = 157#u16
  · simp only [o157, ↓reduceIte] at h
    have shape : mapKeysShape ins := by
      have shape := map_keys_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o157] using shape
  simp only [o157, ↓reduceIte] at h
  by_cases o158 : ins.opcode = 158#u16
  · simp only [o158, ↓reduceIte] at h
    have shape : getMapShape ins := by
      have shape := get_map_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o158] using shape
  simp only [o158, ↓reduceIte] at h
  by_cases o133 : ins.opcode = 133#u16
  · simp only [o133, ↓reduceIte] at h
    have shape : recvEmptyShape ins := by
      unfold recvEmptyShape
      have hempty : ins.args.val.length = 0 := by
        simpa [core.slice.Slice.is_empty, args] using Result.ok_injective h
      exact List.eq_nil_of_length_eq_zero hempty
    simpa [wideShape, bifOpcodes, o133] using shape
  rw [ite_eq_right o133] at h
  by_cases o161 : ins.opcode = 161#u16
  · simp only [o161, ↓reduceIte] at h
    have shape : recvEmptyShape ins := by
      unfold recvEmptyShape
      have hempty : ins.args.val.length = 0 := by
        simpa [core.slice.Slice.is_empty, args] using Result.ok_injective h
      exact List.eq_nil_of_length_eq_zero hempty
    simpa [wideShape, bifOpcodes, o161] using shape
  rw [ite_eq_right o161] at h
  by_cases o165 : ins.opcode = 165#u16
  · simp only [o165, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : bsMatchArg3Shape ins := by
      unfold bsMatchArg3Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o165] using shape
  rw [ite_eq_right o165] at h
  by_cases o167 : ins.opcode = 167#u16
  · simp only [o167, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : bsMatchArg3Shape ins := by
      unfold bsMatchArg3Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o167] using shape
  rw [ite_eq_right o167] at h
  by_cases o168 : ins.opcode = 168#u16
  · simp only [o168, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : bsMatchArg2Shape ins := by
      unfold bsMatchArg2Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o168] using shape
  rw [ite_eq_right o168] at h
  by_cases o166 : ins.opcode = 166#u16
  · simp only [o166, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : bsMatchArg4Shape ins := by
      unfold bsMatchArg4Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o166] using shape
  rw [ite_eq_right o166] at h
  by_cases o170 : ins.opcode = 170#u16
  · simp only [o170, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : bsMatchArg4Shape ins := by
      unfold bsMatchArg4Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o170] using shape
  rw [ite_eq_right o170] at h
  by_cases o173 : ins.opcode = 173#u16
  · simp only [o173, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : recvArg2Shape ins := by
      unfold recvArg2Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o173] using shape
  rw [if_neg o173] at h
  by_cases o174 : ins.opcode = 174#u16
  · simp only [o174, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : recvArg1Shape ins := by
      unfold recvArg1Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o174] using shape
  rw [if_neg o174] at h
  by_cases o175 : ins.opcode = 175#u16
  · simp only [o175, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : recvArg1Shape ins := by
      unfold recvArg1Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o175] using shape
  rw [if_neg o175] at h
  by_cases o176 : ins.opcode = 176#u16
  · simp only [o176, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    have shape : recvArg1Shape ins := by
      unfold recvArg1Shape
      have := congrArg UScalar.val h
      simpa [Slice.len, args] using this
    simpa [wideShape, bifOpcodes, o176] using shape
  rw [if_neg o176] at h
  by_cases o177 : ins.opcode = 177#u16
  · simp only [o177, ↓reduceIte] at h
    have shape : bsCreateBinShape ins := by
      have shape := bs_create_bin_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o177] using shape
  simp only [o177, ↓reduceIte] at h
  by_cases o181 : ins.opcode = 181#u16
  · simp only [o181, ↓reduceIte] at h
    have shape : updateRecordShape ins := by
      have shape := update_record_narrow_true h
      rwa [args] at shape
    simpa [wideShape, bifOpcodes, o181] using shape
  simp only [o181, ↓reduceIte] at h
  by_cases o182 : ins.opcode = 182#u16
  · simp only [o182, ↓reduceIte] at h
    unfold ssa.program.bs_match_narrow at h
    dsimp only at h
    split at h
    · rename_i hlen
      obtain ⟨ba0, hba0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨ba1, hba1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have shape : bsMatchShape ins := by
          refine ⟨?_, ?_, ?_⟩
          · have := congrArg UScalar.val hlen; simpa [Slice.len, args] using this
          · have h0 : ins.args.val[0]? = some ba0 := by
              rw [← args]; exact slice_get hba0
            cases ba0 with
            | Label l =>
              refine ⟨l, h0, ?_⟩
              simp [ssa.program.nonzero_label] at hb
              exact fun h0 => hb (by simp [h0])
            | _ => simp [ssa.program.nonzero_label] at hb
          · have h2 : ins.args.val[2]? = some ba1 := by
              rw [← args]; exact slice_get hba1
            cases ba1 with
            | List cmds => exact ⟨cmds, h2⟩
            | _ => simp at h
        simpa [wideShape, bifOpcodes, o182] using shape
    · cases Result.ok_injective h
  have other : ∀ {n : U16}, ¬ ins.opcode = n → ins.opcode.val ≠ n.val := fun differ same =>
    differ (UScalar.eq_of_val_eq same)
  have n48 : ins.opcode.val ≠ 48 := by simpa using other o48
  have n52 : ins.opcode.val ≠ 52 := by simpa using other o52
  have n56 : ins.opcode.val ≠ 56 := by simpa using other o56
  have n57 : ins.opcode.val ≠ 57 := by simpa using other o57
  have n58 : ins.opcode.val ≠ 58 := by simpa using other o58
  have n59 : ins.opcode.val ≠ 59 := by simpa using other o59
  have n60 : ins.opcode.val ≠ 60 := by simpa using other o60
  have n156 : ins.opcode.val ≠ 156 := by simpa using other o156
  have n164 : ins.opcode.val ≠ 164 := by simpa using other o164
  have n171 : ins.opcode.val ≠ 171 := by simpa using other o171
  have n154 : ins.opcode.val ≠ 154 := by simpa using other o154
  have n155 : ins.opcode.val ≠ 155 := by simpa using other o155
  have n157 : ins.opcode.val ≠ 157 := by simpa using other o157
  have n158 : ins.opcode.val ≠ 158 := by simpa using other o158
  have n173 : ins.opcode.val ≠ 173 := by simpa using other o173
  have n174 : ins.opcode.val ≠ 174 := by simpa using other o174
  have n175 : ins.opcode.val ≠ 175 := by simpa using other o175
  have n176 : ins.opcode.val ≠ 176 := by simpa using other o176
  have n177 : ins.opcode.val ≠ 177 := by simpa using other o177
  have n181 : ins.opcode.val ≠ 181 := by simpa using other o181
  have n165 : ins.opcode.val ≠ 165 := by simpa using other o165
  have n166 : ins.opcode.val ≠ 166 := by simpa using other o166
  have n167 : ins.opcode.val ≠ 167 := by simpa using other o167
  have n168 : ins.opcode.val ≠ 168 := by simpa using other o168
  have n170 : ins.opcode.val ≠ 170 := by simpa using other o170
  have n182 : ins.opcode.val ≠ 182 := by simpa using other o182
  have n44 : ¬ ins.opcode.val ≤ 44 := by scalar_tac
  have n96 : ins.opcode.val ≠ 96 := by scalar_tac
  have n97 : ins.opcode.val ≠ 97 := by scalar_tac
  have n98 : ins.opcode.val ≠ 98 := by scalar_tac
  have n99 : ins.opcode.val ≠ 99 := by scalar_tac
  have n100 : ins.opcode.val ≠ 100 := by scalar_tac
  have n101 : ins.opcode.val ≠ 101 := by scalar_tac
  have n102 : ins.opcode.val ≠ 102 := by scalar_tac
  have n133 : ins.opcode.val ≠ 133 := by simpa using other o133
  have n161 : ins.opcode.val ≠ 161 := by simpa using other o161
  simp only [wideShape, n9, n7, n8, n20, n21, n22, n23, n24, n25, n26, isBif, n44, n48, n52, n56, n57, n58, n59, n60,
    n96, n97, n98, n99, n100, n101, n102, n133, n156, n161, n164, n171,
    n154, n155, n157, n158, n165, n166, n167, n168, n170, n173, n174, n175, n176, n177, n181, n182, or_self, ↓reduceIte]
  trivial

/-- **A data, test or BIF instruction the narrow check accepts has its opcode's shape.** -/
private theorem narrow_data_true {ins : beam.BeamInstr} (data : ssa.program.data_opcode ins.opcode = ok true)
    (h : ssa.program.narrow_instr ins = ok true) : Certified ins := by
  unfold ssa.program.narrow_instr at h
  simp only [data, bind_ok, ↓reduceIte] at h
  exact .inr ⟨data_opcode_true data, data_narrow_true h⟩

/-- **Every instruction the narrow check accepts, other than the opcodes of `data_opcode`
(`narrow_data_true`), is admitted** (the one case
split over the table outside its field theorems). The closure-call shapes come from
`narrow_fun_shapes`. -/
private theorem narrow_instr_rest {ins : beam.BeamInstr}
    (funs : (ins.opcode = 75#u16 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.callFunShape ins) ∧
      (ins.opcode = 178#u16 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.callFun2Shape ins))
    (narrow : ssa.program.data_opcode ins.opcode = ok false)
    (h : ssa.program.narrow_instr ins = ok true) : Admitted ins := by
  unfold ssa.program.narrow_instr at h
  simp only [narrow, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨allowed, ha, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases allowed
  · simp at h
  simp only [↓reduceIte] at h
  have member := opcode_allowed_true ha
  by_cases o172 : ins.opcode = 172#u16
  · -- `init_yregs [y...]`
    simp only [o172, ↓reduceIte] at h
    by_cases one : alloc.vec.Vec.len ins.args = 1#usize
    · simp only [one, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases a0 <;> simp at h
      rename_i items
      have ys := all_y_true h
      rw [deref_args' items] at ys
      have hargs := list_one (vec_len_eq one) (vec_get h0)
      refine ⟨_, mem_initYregs, by simp [o172, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specInitYregs], ⟨items, hargs, ys⟩, ?_⟩
      intro a mem
      rw [hargs] at mem
      simp only [List.mem_singleton] at mem
      subst mem
      intro x hx
      obtain ⟨r, rfl⟩ := ys x hx
      trivial
    · simp only [one, ↓reduceIte] at h
      simp at h
  simp only [o172, ↓reduceIte] at h
  by_cases o178 : ins.opcode = 178#u16
  · -- `call_fun2 Tag Arity Func` (Func may be a typed X register)
    have sh := funs.2 o178
    obtain ⟨tag, f, n, hargs, le, fsrc⟩ := sh
    simp only [o178, ↓reduceIte] at h
    by_cases three : alloc.vec.Vec.len ins.args = 3#usize
    · simp only [three, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b3
      · simp at h
      have ea0 : a0 = tag := by
        have g := vec_get h0; rw [hargs] at g; exact (Option.some.inj g).symm
      have ea1 : a1 = .Unsigned n := by
        have g := vec_get h1; rw [hargs] at g; exact (Option.some.inj g).symm
      rw [ea0] at hb2
      rw [ea1] at hb3
      refine ⟨_, mem_callFun2, by simp [o178, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specCallFun2],
        ⟨tag, f, n, hargs, le, fsrc⟩, ?_⟩
      intro a mem
      rw [hargs] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with ha | ha | ha
      · rw [ha]; exact leaf_arg (narrow_arg_true hb2)
      · rw [ha]; exact leaf_arg (narrow_arg_true hb3)
      · rw [ha]; cases f <;> simp_all [F0Arg, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Leaf,
          BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0FunSrc]
    · simp only [three, ↓reduceIte] at h
      simp at h
  simp only [o178, ↓reduceIte] at h
  obtain ⟨narrowArgs, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases narrowArgs
  · simp at h
  simp only [↓reduceIte] at h
  have args : ∀ a ∈ ins.args.val, F0Arg a := by
    have := narrow_args_true hn
    rw [deref_args' ins.args] at this
    exact fun a mem => leaf_arg (this a mem)
  have adm := fun (s : OpSpec) (mem : s ∈ admittedSpecs) (op : ins.opcode.val = s.opcode)
      (sh : s.shape ins) => (⟨s, mem, op, sh, args⟩ : Admitted ins)
  by_cases o78 : ins.opcode = 78#u16
  · simp only [o78, ↓reduceIte] at h
    refine adm _ mem_callExtOnly (by simp [o78, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specCallExtOnly]) (fun n i hargs => ?_)
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have g0 := vec_get hba
      have eb : ba = .Unsigned n := by rw [hargs] at g0; exact (Option.some.inj g0).symm
      subst eb
      simpa using h
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o78, ↓reduceIte] at h
  by_cases o4 : ins.opcode = 4#u16
  · simp only [o4, ↓reduceIte] at h
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      have lab : ∃ l, a1 = .Label l := by cases a1 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨l, rfl⟩ := lab
      exact adm _ mem_call (by simp [o4, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specCall])
        ⟨n, l, list_two (vec_len_eq two) (vec_get h0) (vec_get h1), le⟩
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o4, ↓reduceIte] at h
  by_cases o6 : ins.opcode = 6#u16
  · simp only [o6, ↓reduceIte] at h
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      have lab : ∃ l, a1 = .Label l := by cases a1 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨l, rfl⟩ := lab
      exact adm _ mem_callOnly (by simp [o6, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specCallOnly])
        ⟨n, l, list_two (vec_len_eq two) (vec_get h0) (vec_get h1), le⟩
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o6, ↓reduceIte] at h
  by_cases o75 : ins.opcode = 75#u16
  · exact adm _ mem_callFun (by simp [o75, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specCallFun]) (funs.1 o75)
  simp only [o75, ↓reduceIte] at h
  by_cases o5 : ins.opcode = 5#u16
  · simp only [o5, ↓reduceIte] at h
    by_cases three : alloc.vec.Vec.len ins.args = 3#usize
    · simp only [three, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b3
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      have lab : ∃ l, a1 = .Label l := by cases a1 <;> first | exact ⟨_, rfl⟩ | simp at hb3
      obtain ⟨l, rfl⟩ := lab
      have uns : ∃ k, a2 = .Unsigned k := by cases a2 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨k, rfl⟩ := uns
      exact adm _ mem_callLast (by simp [o5, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specCallLast])
        ⟨n, l, k, list_three (vec_len_eq three) (vec_get h0) (vec_get h1) (vec_get h2), le⟩
    · simp only [three, ↓reduceIte] at h
      simp at h
  simp only [o5, ↓reduceIte] at h
  by_cases o61 : ins.opcode = 61#u16
  · simp only [o61, ↓reduceIte] at h
    by_cases one : alloc.vec.Vec.len ins.args = 1#usize
    · simp only [one, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have lab : ∃ l, a0 = .Label l := by cases a0 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨l, rfl⟩ := lab
      exact adm _ mem_jump (by simp [o61, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specJump])
        ⟨l, list_one (vec_len_eq one) (vec_get h0)⟩
    · simp only [one, ↓reduceIte] at h
      simp at h
  simp only [o61, ↓reduceIte] at h
  by_cases o12 : ins.opcode = 12#u16
  · simp only [o12, ↓reduceIte] at h
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have u0 : ∃ k, a0 = .Unsigned k := by cases a0 <;> first | exact ⟨_, rfl⟩ | simp at hb2
      have u1 : ∃ k, a1 = .Unsigned k := by cases a1 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨n, rfl⟩ := u0
      obtain ⟨m, rfl⟩ := u1
      exact adm _ mem_allocate (by simp [o12, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specAllocate])
        ⟨n, m, list_two (vec_len_eq two) (vec_get h0) (vec_get h1)⟩
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o12, ↓reduceIte] at h
  by_cases o13 : ins.opcode = 13#u16
  · simp only [o13, ↓reduceIte] at h
    by_cases three : alloc.vec.Vec.len ins.args = 3#usize
    · simp only [three, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b3
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have u0 : ∃ k, a0 = .Unsigned k := by cases a0 <;> first | exact ⟨_, rfl⟩ | simp at hb2
      have u2 : ∃ k, a2 = .Unsigned k := by cases a2 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨n, rfl⟩ := u0
      obtain ⟨m, rfl⟩ := u2
      exact adm _ mem_allocateHeap (by simp [o13, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specAllocateHeap])
        ⟨n, a1, m, list_three (vec_len_eq three) (vec_get h0) (vec_get h1) (vec_get h2)⟩
    · simp only [three, ↓reduceIte] at h
      simp at h
  simp only [o13, ↓reduceIte] at h
  by_cases o18 : ins.opcode = 18#u16
  · simp only [o18, ↓reduceIte] at h
    by_cases one : alloc.vec.Vec.len ins.args = 1#usize
    · simp only [one, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have u0 : ∃ k, a0 = .Unsigned k := by cases a0 <;> first | exact ⟨_, rfl⟩ | simp at h
      obtain ⟨n, rfl⟩ := u0
      exact adm _ mem_deallocate (by simp [o18, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specDeallocate])
        ⟨n, list_one (vec_len_eq one) (vec_get h0)⟩
    · simp only [one, ↓reduceIte] at h
      simp at h
  simp only [o18, ↓reduceIte] at h
  by_cases o2 : ins.opcode = 2#u16
  · simp only [o2, ↓reduceIte] at h
    by_cases three : alloc.vec.Vec.len ins.args = 3#usize
    · simp only [three, ↓reduceIte] at h
      obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n, rfl, le⟩ := arity_below_true h
      have len := vec_len_eq three
      have g2 := vec_get h2
      obtain ⟨x, y, z, hl⟩ : ∃ x y z, ins.args.val = [x, y, z] := by
        match h' : ins.args.val, len with
        | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
      rw [hl] at g2
      have g2' : z = .Unsigned n := by simpa using g2
      subst g2'
      exact adm _ mem_funcInfo (by simp [o2, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specFuncInfo]) ⟨x, y, n, hl, le⟩
    · simp only [three, ↓reduceIte] at h
      simp at h
  simp only [o2, ↓reduceIte] at h
  by_cases o179 : ins.opcode = 179#u16
  · simp only [o179, ↓reduceIte] at h
    have empty : ins.args.val = [] := by
      unfold alloc.vec.Vec.is_empty at h
      have := Result.ok_injective h
      cases hl : ins.args.val with
      | nil => rfl
      | cons hd tl =>
        simp [hl] at this
    exact adm _ mem_nifStart (by simp [o179, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specNifStart]) empty
  simp only [o179, ↓reduceIte] at h
  -- The opcodes with no shape: `label`, `func_info`, `int_code_end`, `return`, `line`, `test_heap`.
  have mem := member
  rw [opcodes_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · exact adm _ mem_label e trivial
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o2
  · exact adm _ mem_intCodeEnd e trivial
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o4
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o5
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o6
  · exact adm _ mem_return e trivial
  · have is64 : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is64, data_opcode_64] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o78
  · exact adm _ mem_line e trivial
  · exact adm _ mem_testHeap e trivial
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o75
  · have is171 : ins.opcode = 171#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is171, data_opcode_171] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o178
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o61
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o12
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o13
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o18
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o172
  · have is169 : ins.opcode = 169#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is169, data_opcode_169] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · have is162 : ins.opcode = 162#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is162, data_opcode_162] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · have is43 : ins.opcode = 43#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is43, data_opcode_43] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · have is59 : ins.opcode = 59#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is59, data_opcode_59] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · have is60 : ins.opcode = 60#u16 := UScalar.eq_of_val_eq (by simp [e])
    rw [is60, data_opcode_60] at narrow
    exact absurd (Result.ok_injective narrow) (by decide)
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) o179

/-- `call_fun` / `call_fun2` accepted by the narrow check have their admitted shapes. -/
private theorem narrow_fun_shapes {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    (ins.opcode = 75#u16 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.callFunShape ins) ∧
      (ins.opcode = 178#u16 → BeamcProofs.Sim.BeamToSsa.LiftAdmit.callFun2Shape ins) := by
  unfold ssa.program.narrow_instr at h
  constructor
  · intro o
    simp only [o, data_opcode_75, bind_ok,
      Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨allowed, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases allowed
    · simp at h
    simp only [↓reduceIte, show ¬ (75#u16 = 172#u16) by decide,
      show ¬ (75#u16 = 178#u16) by decide] at h
    obtain ⟨na, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases na
    · simp at h
    simp only [↓reduceIte, show ¬ (75#u16 = 78#u16) by decide,
      show ¬ (75#u16 = 4#u16) by decide, show ¬ (75#u16 = 6#u16) by decide] at h
    by_cases one : alloc.vec.Vec.len ins.args = 1#usize
    · simp only [one, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n, rfl, le⟩ := arity_below_true h
      exact ⟨n, list_one (vec_len_eq one) (vec_get h0), le⟩
    · simp [one] at h
  · intro o
    simp only [o, data_opcode_178, bind_ok,
      Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨allowed, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases allowed
    · simp at h
    simp only [↓reduceIte, show ¬ (178#u16 = 172#u16) by decide] at h
    by_cases three : alloc.vec.Vec.len ins.args = 3#usize
    · simp only [three, ↓reduceIte] at h
      obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b0, hb0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b0
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have fsrc : BeamcProofs.Sim.BeamToSsa.LiftAdmit.F0FunSrc a2 := narrow_src_x_true h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      have len := vec_len_eq three
      have g1 := vec_get h1
      have g2 := vec_get h2
      obtain ⟨x, y, z, hl⟩ : ∃ x y z, ins.args.val = [x, y, z] := by
        match h' : ins.args.val, len with
        | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
      rw [hl] at g1 g2
      have g1' : y = .Unsigned n := by simpa using g1
      have g2' : z = a2 := by simpa using g2
      subst g1' g2'
      exact ⟨x, z, n, hl, le, fsrc⟩
    · simp [three] at h

/-- **Every instruction the narrow check accepts is certified**: admitted, or a data or test
instruction with its shape. -/
theorem narrow_instr_true {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    Certified ins := by
  obtain ⟨data, isData⟩ := data_opcode_total ins.opcode
  cases data
  · exact .inl (narrow_instr_rest (narrow_fun_shapes h) isData h)
  · exact narrow_data_true isData h

/-! ### No fallthrough into a label -/

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

theorem deref_val' {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := deref_val v

/-! ### Every module -/

/-- What `first_wide_module` accepted of module `m`: accepted instructions, at most `u32::MAX`
instructions. (A literal table is accepted: `DECODE-LIT-TOTAL` is `NarrowLiteralsTotal`.) -/
def NarrowModule (m : beam.BeamModule) : Prop :=
  (∀ ins ∈ m.code.val, ssa.program.narrow_instr ins = ok true) ∧ m.code.val.length ≤ U32.max

private theorem inner_loop (v : alloc.vec.Vec beam.BeamModule) (i : Usize)
    (hi : i.val < v.val.length) (code : alloc.vec.Vec beam.BeamInstr) :
    ∀ bad j r, bad.val ≤ v.val.length →
      ssa.program.first_wide_module_loop0_loop0 v bad i code j = ok r →
      r.val ≤ v.val.length ∧ (r.val = v.val.length → bad.val = v.val.length ∧
        ∀ j' (hj : j' < code.val.length), j.val ≤ j' →
          ssa.program.narrow_instr code.val[j'] = ok true) := by
  intro bad j r hbad run
  unfold ssa.program.first_wide_module_loop0_loop0 at run
  refine loop_success _
    (fun s : Usize × Usize => (fun b k => UScalar.val b ≤ v.val.length ∧ (UScalar.val b = v.val.length →
      bad.val = v.val.length ∧ ∀ j' (hj : j' < code.val.length), j.val ≤ j' → j' < UScalar.val k →
        ssa.program.narrow_instr code.val[j'] = ok true)) s.1 s.2)
    (fun r : Usize => r.val ≤ v.val.length ∧ (r.val = v.val.length → bad.val = v.val.length ∧
        ∀ j' (hj : j' < code.val.length), j.val ≤ j' →
          ssa.program.narrow_instr code.val[j'] = ok true)) ?_ ?_ (bad, j) _
    (by (try dsimp only); exact ⟨hbad, fun e => ⟨e, fun j' _ h1 h2 => absurd h2 (by omega)⟩⟩) run
  · rintro ⟨b, k⟩ ⟨b', k'⟩ ⟨hb, inv⟩ step
    try simp only at hb inv ⊢
    try dsimp only at step
    unfold ssa.program.first_wide_module_loop0_loop0.body at step
    by_cases same : b = alloc.vec.Vec.len v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true same)] at step
      have same' : b.val = v.val.length := by rw [same, vlen]
      by_cases lt : k < alloc.vec.Vec.len code
      · simp only [lt, ↓reduceIte] at step
        have lt' := vlt.mp lt
        rw [vidx_eq lt', bind_ok] at step
        obtain ⟨ok1, hok, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases ok1
        · simp only [Bool.false_eq_true, ↓reduceIte] at step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨by omega, fun e => absurd e (by omega)⟩
        · simp only [↓reduceIte] at step
          obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have kv := succ_val hk1
          refine ⟨hb, fun e => ⟨(inv e).1, fun j' hj h1 h2 => ?_⟩⟩
          rcases Nat.lt_or_ge j' k.val with lt2 | ge
          · exact (inv e).2 j' hj h1 lt2
          · have : j' = k.val := by omega
            subst this
            exact hok
      · simp only [lt, ↓reduceIte] at step
        exact absurd step done_cont
    · rw [ite_eq_right_of_eq_false _ _ (eq_false same)] at step
      exact absurd step done_cont
  · rintro ⟨b, k⟩ y ⟨hb, inv⟩ step
    try simp only at hb inv
    try dsimp only at step
    unfold ssa.program.first_wide_module_loop0_loop0.body at step
    by_cases same : b = alloc.vec.Vec.len v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true same)] at step
      by_cases lt : k < alloc.vec.Vec.len code
      · simp only [lt, ↓reduceIte] at step
        rw [vidx_eq (vlt.mp lt), bind_ok] at step
        obtain ⟨ok1, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases ok1
        · simp only [Bool.false_eq_true, ↓reduceIte] at step
          exact absurd step cont_done
        · simp only [↓reduceIte] at step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          exact absurd step cont_done
      · simp only [lt, ↓reduceIte] at step
        have ge : code.val.length ≤ k.val := by have := vlt.not.mp lt; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        exact ⟨hb, fun e => ⟨(inv e).1, fun j' hj h1 => (inv e).2 j' hj h1 (by omega)⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false same)] at step
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      refine ⟨hb, fun e => absurd ?_ same⟩
      apply UScalar.eq_of_val_eq; rw [vlen]; exact e

private theorem u32_max_usize :
    (UScalar.cast .Usize Aeneas.Std.core.num.U32.MAX).val = 2 ^ 32 - 1 := by
  rw [UScalar.cast_val_eq]
  have m : Aeneas.Std.core.num.U32.MAX.val = 2 ^ 32 - 1 := by
    (simp [Aeneas.Std.core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
  rw [m]
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]

/-- The code length check of one module (`ENTRY-LIFT-F0` width). -/
private theorem fits_step {v : alloc.vec.Vec beam.BeamModule} {i bad1 bad2 bound : Usize}
    (lt : i.val < v.val.length) (le1 : bad1.val ≤ v.val.length)
    (hbound : lift (UScalar.cast .Usize Aeneas.Std.core.num.U32.MAX) = ok bound)
    (h : (if alloc.vec.Vec.len v.val[i.val].code > bound then ok i else ok bad1) = ok bad2) :
    bad2.val ≤ v.val.length ∧ (bad2.val = v.val.length →
      bad1.val = v.val.length ∧ v.val[i.val].code.val.length ≤ U32.max) := by
  have boundVal : bound.val = 2 ^ 32 - 1 := by
    have e : UScalar.cast .Usize Aeneas.Std.core.num.U32.MAX = bound := Result.ok_injective hbound
    subst e
    exact u32_max_usize
  split at h
  · cases Result.ok_injective h
    exact ⟨by omega, fun e => absurd e (by omega)⟩
  · rename_i small
    cases Result.ok_injective h
    refine ⟨le1, fun e => ⟨e, ?_⟩⟩
    have : ¬ bound.val < (alloc.vec.Vec.len v.val[i.val].code).val := small
    rw [vlen] at this
    have m : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    rw [m]; omega

theorem first_wide_module_ok {prog : beam.BeamProgram} {r : Usize}
    (h : ssa.program.first_wide_module prog = ok r) (ge : prog.modules.val.length ≤ r.val) :
    ∀ m ∈ prog.modules.val, NarrowModule m := by
  unfold ssa.program.first_wide_module ssa.program.first_wide_module_loop0 at h
  have done := loop_success _
    (fun s : Usize × Usize => (fun b i => UScalar.val b ≤ prog.modules.val.length ∧
      (UScalar.val b = prog.modules.val.length → ∀ i' (hi : i' < prog.modules.val.length),
        i' < UScalar.val i → NarrowModule prog.modules.val[i'])) s.1 s.2)
    (fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i' (hi : i' < prog.modules.val.length), NarrowModule prog.modules.val[i'])) ?_ ?_ (alloc.vec.Vec.len prog.modules, 0#usize) _
    (by (try dsimp only); exact ⟨by rw [vlen], fun _ i' _ h2 => by simp at h2⟩) h
  · intro m mem
    obtain ⟨i', hi, rfl⟩ := List.getElem_of_mem mem
    exact (done.2 (by have := done.1; omega)) i' hi
  · rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨hb, inv⟩ step
    try simp only at hb inv ⊢
    try dsimp only at step
    unfold ssa.program.first_wide_module_loop0.body at step
    by_cases lt : i < alloc.vec.Vec.len prog.modules
    · simp only [lt, ↓reduceIte] at step
      have lt' := vlt.mp lt
      rw [vidx_eq lt', bind_ok] at step
      obtain ⟨bound, hbound, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨bf, hbf, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have bfle : bf.val ≤ prog.modules.val.length ∧ (bf.val = prog.modules.val.length →
          b.val = prog.modules.val.length ∧ prog.modules.val[i.val].code.val.length ≤ U32.max) :=
        fits_step lt' hb hbound hbf
      obtain ⟨b2le, b2eq⟩ := inner_loop prog.modules i lt' _ bf 0#usize b2 bfle.1 hb2
      by_cases small : b2 < alloc.vec.Vec.len prog.modules
      · simp only [small, ↓reduceIte] at step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have : b2.val < prog.modules.val.length := vlt.mp small
        exact ⟨by omega, fun e => absurd e (by omega)⟩
      · simp only [small, ↓reduceIte] at step
        have b2v : b2.val = prog.modules.val.length := by
          have := vlt.not.mp small; omega
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        obtain ⟨bfv, code⟩ := b2eq b2v
        obtain ⟨bv, fits⟩ := bfle.2 bfv
        refine ⟨by omega, fun _ i2 hi2 lt2 => ?_⟩
        rcases Nat.lt_or_ge i2 i.val with lt3 | ge3
        · exact (inv bv) i2 hi2 lt3
        · have : i2 = i.val := by omega
          subst this
          refine ⟨fun ins mem => ?_, fits⟩
          obtain ⟨j', hj, rfl⟩ := List.getElem_of_mem mem
          exact code j' hj (by simp)
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨b, i⟩ y ⟨hb, inv⟩ step
    try simp only at hb inv
    try dsimp only at step
    unfold ssa.program.first_wide_module_loop0.body at step
    by_cases lt : i < alloc.vec.Vec.len prog.modules
    · simp only [lt, ↓reduceIte] at step
      rw [vidx_eq (vlt.mp lt), bind_ok] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b2, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      by_cases small : b2 < alloc.vec.Vec.len prog.modules
      · simp only [small, ↓reduceIte] at step
        exact absurd step cont_done
      · simp only [small, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge' : prog.modules.val.length ≤ i.val := by have := vlt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact ⟨hb, fun e i2 hi2 => inv e i2 hi2 (by omega)⟩

/-! ### No `CallApply`, no caught `send` -/

/-- An SSA instruction the narrow build does not refuse, in a function with value types `vt`. -/
def Kept (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (ins : ssa.SsaInstr) : Prop :=
  ssa.program.refused_instr core vt ins = ok false

/-- `nif_query_row` accepts only the `-nifs` stub's query: `NifStart` on three operands, no exception
edge, one `Bool` destination. -/
theorem query_row_true {vt : Slice ssa.ValType} {d : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    (qRun : ssa.program.nif_query_row vt (alloc.vec.Vec.deref d) op (alloc.vec.Vec.deref args)
      (core.option.Option.is_none exc) = ok true) :
    exc = none ∧ op = .NifStart ∧ args.val.length = 3 ∧ ∃ dst, d.val = [dst] ∧ vt.val[dst.val]? = some .Bool := by
  unfold ssa.program.nif_query_row at qRun
  cases exc with
  | some _ => simp [core.option.Option.is_none] at qRun
  | none =>
    simp only [core.option.Option.is_none, ↓reduceIte] at qRun
    by_cases three : ((alloc.vec.Vec.deref args).len != 3#usize) = true
    · simp only [three, ↓reduceIte] at qRun
      cases Result.ok_injective qRun
    simp only [three, Bool.false_eq_true, ↓reduceIte] at qRun
    by_cases one : ((alloc.vec.Vec.deref d).len != 1#usize) = true
    · simp only [one, ↓reduceIte] at qRun
      cases Result.ok_injective qRun
    simp only [one, Bool.false_eq_true, ↓reduceIte] at qRun
    have argsLen : args.val.length = 3 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at three
      have := congrArg UScalar.val three
      simpa [Slice.len] using this
    have dstsLen : d.val.length = 1 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at one
      have := congrArg UScalar.val one
      simpa [Slice.len] using this
    obtain ⟨isNif, nifRun, qRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp qRun
    have opEq : op = .NifStart := by
      cases op <;> first | rfl | (cases Result.ok_injective nifRun; simp at qRun)
    subst opEq
    cases Result.ok_injective nifRun
    simp only [↓reduceIte] at qRun
    obtain ⟨dst, dstsEq⟩ : ∃ dst, d.val = [dst] := by
      match hd : d.val, dstsLen with
      | [dst], _ => exact ⟨dst, rfl⟩
    obtain ⟨vi, viRun, qRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp qRun
    have viEq : vi = dst := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, dstsEq] at viRun
      exact viRun.symm
    subst viEq
    simp only [lift, bind_ok] at qRun
    split at qRun
    · rename_i inside
      obtain ⟨ty, tyRun, qRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp qRun
      have castEq : (UScalar.cast .Usize vi).val = vi.val := BeamcProofs.Ssa.cast_usize vi
      have tyAt : vt.val[vi.val]? = some ty := by
        obtain ⟨inside', tyEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ tyRun
        subst tyEq
        rw [← List.getElem?_eq_getElem inside', castEq]
      cases ty <;> simp at qRun
      exact ⟨rfl, rfl, argsLen, vi, dstsEq, tyAt⟩
    · cases Result.ok_injective qRun

/-- `cmp_row_ok` accepts only a row with no exception edge and one `Bool` destination. -/
theorem cmp_row_true {vt : Slice ssa.ValType} {dsts : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    (run : ssa.program.cmp_row_ok vt (alloc.vec.Vec.deref dsts) (core.option.Option.is_none exc) = ok true) :
    exc = none ∧ ∃ d, dsts.val = [d] ∧ vt.val[d.val]? = some .Bool := by
  cases exc with
  | some e => simp [ssa.program.cmp_row_ok, Std.core.option.Option.is_none] at run
  | none =>
  refine ⟨rfl, ?_⟩
  unfold ssa.program.cmp_row_ok at run
  rw [if_pos (show Std.core.option.Option.is_none (none : Option ssa.BlockId) = true from rfl)] at run
  dsimp only at run
  split at run
  · rename_i one
    obtain ⟨d, hd, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    have len : dsts.val.length = 1 := by
      have := congrArg UScalar.val one
      simpa [Slice.len, deref_val'] using this
    obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hd
    have at0 : (alloc.vec.Vec.deref dsts).val[(0#usize : Usize).val]? = some d := by
      rw [List.getElem?_eq_getElem hi, e]
    rw [deref_val'] at at0
    have dstsEq : dsts.val = [d] := by
      match hl : dsts.val, len with
      | [x], _ =>
        rw [hl] at at0
        simp at at0
        rw [at0]
    have cv : (UScalar.cast .Usize d).val = d.val := by
      have := d.hBounds
      rw [UScalar.cast_val_eq]
      rcases System.Platform.numBits_eq with bits | bits <;>
        simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega
    refine ⟨d, dstsEq, ?_⟩
    split at run
    · rename_i lt
      have lt' : d.val < vt.val.length := by
        have h' : (UScalar.cast .Usize d).val < (Slice.len vt).val := lt
        rw [cv] at h'; simpa [Slice.len] using h'
      rw [sidx_eq (by rw [cv]; exact lt'), bind_ok] at run
      rw [show vt.val[d.val]? = vt.val[(UScalar.cast .Usize d).val]? by rw [cv]]
      rw [List.getElem?_eq_getElem (by rw [cv]; exact lt')]
      generalize vt.val[(UScalar.cast .Usize d).val] = v at run ⊢
      cases v <;> first | rfl | (cases Result.ok_injective run)
    · cases Result.ok_injective run
  · cases Result.ok_injective run

/-- The type, arity, function-arity, tagged-tuple and map-key tests the lifter emits. -/
def IsTest (op : ssa.PrimOp) : Prop :=
  (∃ t, op = .TypeTest t) ∨ op = .IsFunctionArity ∨ (∃ n, op = .TestArity n) ∨
    (∃ n a, op = .IsTaggedTuple n a) ∨ op = .HasMapFields

/-- A kept comparison or test row has no exception edge and writes one `Bool` value (`refused_instr`'s
`Cmp` and test arm, `cmp_row_ok`). -/
theorem kept_bool_row {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {d : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    (which : (∃ k, op = .Cmp k) ∨ IsTest op) (h : Kept core vt (.Prim d op args exc)) :
    exc = none ∧ ∃ v, d.val = [v] ∧ vt.val[v.val]? = some .Bool := by
  rcases which with ⟨k, rfl⟩ | ⟨t, rfl⟩ | rfl | ⟨n, rfl⟩ | ⟨n, a, rfl⟩ | rfl <;>
  · unfold Kept ssa.program.refused_instr at h
    obtain ⟨b1, run, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain rfl : b1 = true := by cases b1 <;> simp_all
    exact cmp_row_true run

/-- `three_term_vals`: all three destinations are in bounds and typed `Term`. -/
theorem three_term_vals_true {vt : Slice ssa.ValType} {d : Slice ssa.ValId}
    (len : d.val.length = 3) (h : ssa.program.three_term_vals vt d = ok true) :
    ∀ v ∈ d.val, vt.val[v.val]? = some .Term := by
  obtain ⟨v0, v1, v2, hval⟩ : ∃ a b c, d.val = [a, b, c] := by
    match hd : d.val with
    | [a, b, c] => exact ⟨a, b, c, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hd] at len
  unfold ssa.program.three_term_vals at h
  have g0 : Slice.index_usize d 0#usize = ok v0 := by rw [sidx_eq (by simp [hval])]; simp [hval]
  have g1 : Slice.index_usize d 1#usize = ok v1 := by rw [sidx_eq (by simp [hval])]; simp [hval]
  have g2 : Slice.index_usize d 2#usize = ok v2 := by rw [sidx_eq (by simp [hval])]; simp [hval]
  rw [g0, bind_ok] at h
  rw [show (lift (UScalar.cast .Usize v0) : Result Usize) = ok (UScalar.cast .Usize v0) from rfl, bind_ok] at h
  rw [g1, bind_ok] at h
  rw [show (lift (UScalar.cast .Usize v1) : Result Usize) = ok (UScalar.cast .Usize v1) from rfl, bind_ok] at h
  rw [g2, bind_ok] at h
  rw [show (lift (UScalar.cast .Usize v2) : Result Usize) = ok (UScalar.cast .Usize v2) from rfl, bind_ok] at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · obtain ⟨vt0, hvt0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b0, hb0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have t0 : vt0 = .Term ∧ b0 = true := by
          cases vt0 <;> simp at hb0
          · subst hb0; exact ⟨rfl, rfl⟩
          all_goals (subst hb0; simp at h)
        rcases t0 with ⟨rfl, rfl⟩
        simp only [↓reduceIte] at h
        obtain ⟨vt1, hvt1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have t1 : vt1 = .Term ∧ b1 = true := by
          cases vt1 <;> simp at hb1
          · subst hb1; exact ⟨rfl, rfl⟩
          all_goals (subst hb1; simp at h)
        rcases t1 with ⟨rfl, rfl⟩
        simp only [↓reduceIte] at h
        obtain ⟨vt2, hvt2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have t2 : vt2 = .Term := by cases vt2 <;> simp at h; rfl
        subst t2
        have h0 := slice_get hvt0
        have h1 := slice_get hvt1
        have h2 := slice_get hvt2
        have eq0 : (UScalar.cast .Usize v0).val = v0.val := by
          have hb := (List.getElem?_eq_some_iff.mp h0).1
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := vt.property; scalar_tac)
        have eq1 : (UScalar.cast .Usize v1).val = v1.val := by
          have hb := (List.getElem?_eq_some_iff.mp h1).1
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := vt.property; scalar_tac)
        have eq2 : (UScalar.cast .Usize v2).val = v2.val := by
          have hb := (List.getElem?_eq_some_iff.mp h2).1
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := vt.property; scalar_tac)
        rw [eq0] at h0; rw [eq1] at h1; rw [eq2] at h2
        intro v mem
        rw [hval] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> assumption
      · cases Result.ok_injective h
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- Whether a `BsCreateBin` row's segment list and operand count satisfy
`CoreToFullSsa.createBinWithUtf`'s preconditions: every `String` segment fits in `u32` bytes
with bit length divisible by `max 1 unit`, and every other segment takes two operands. -/
def BsCreateBinRowOk (segs : List ssa.BsSegment) (argsLen : Nat) : Prop :=
  (∀ s ∈ segs, s.kind = .String →
      s.bytes.val.length < 2 ^ 32 ∧ (s.bytes.val.length * 8) % max 1 s.unit.val = 0) ∧
    argsLen = (segs.filter (fun s => match s.kind with | .String => false | _ => true)).length * 2

private theorem bs_create_bin_seg_arity_val {seg : ssa.BsSegment} {n : Std.Usize}
    (h : ssa.program.bs_create_bin_seg_arity seg = ok n) :
    n.val = match seg.kind with | .String => 0 | _ => 2 := by
  unfold ssa.program.bs_create_bin_seg_arity at h
  cases hsk : seg.kind <;> rw [hsk] at h <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

private theorem bs_create_bin_seg_ok_true {seg : ssa.BsSegment}
    (h : ssa.program.bs_create_bin_seg_ok seg = ok true) :
    seg.kind = .String →
      seg.bytes.val.length < 2 ^ 32 ∧ (seg.bytes.val.length * 8) % max 1 seg.unit.val = 0 := by
  intro hk
  unfold ssa.program.bs_create_bin_seg_ok at h
  rw [hk] at h
  dsimp only at h
  have hunit : ∃ u : U64,
      (if seg.unit = 0#u32 then ok 1#u64 else ok (UScalar.cast .U64 seg.unit)) = ok u ∧
      u.val = max 1 seg.unit.val := by
    by_cases hz : seg.unit = 0#u32
    · refine ⟨1#u64, by simp [hz], ?_⟩
      have hzv : seg.unit.val = 0 := congrArg UScalar.val hz
      simp [hzv]
    · have hne : seg.unit.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e)
      refine ⟨UScalar.cast .U64 seg.unit, by simp [hz], ?_⟩
      have hlt : seg.unit.val < 2 ^ UScalarTy.U64.numBits :=
        lt_trans seg.unit.hBounds (by simp [UScalarTy.numBits])
      have hv : (UScalar.cast .U64 seg.unit).val = seg.unit.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hlt
      rw [hv]
      omega
  obtain ⟨u, hu, huVal⟩ := hunit
  rw [hu] at h
  simp only [bind_ok] at h
  obtain ⟨len, hlen, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hlenVal : len.val = seg.bytes.val.length := by
    simp only [lift, Result.ok.injEq, alloc.vec.Vec.len] at hlen
    subst hlen
    have hb : seg.bytes.val.length < 2 ^ UScalarTy.U64.numBits := by
      have hsz := (alloc.vec.Vec.len seg.bytes).hBounds
      rcases System.Platform.numBits_eq with hnb | hnb <;>
        simp [Usize.numBits, UScalarTy.numBits, hnb] at hsz ⊢ <;> omega
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt hb
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hmVal : m.val = 2 ^ 32 - 1 := by
    simp only [lift, Result.ok.injEq] at hm
    subst hm
    simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.max, U32.rMax, U32.numBits, UScalarTy.U64_numBits_eq]
  by_cases hgt : len > m
  · simp only [hgt, ↓reduceIte] at h
    cases Result.ok_injective h
  · simp only [hgt, ↓reduceIte] at h
    have hlt : seg.bytes.val.length < 2 ^ 32 := by
      have hle : len.val ≤ m.val := by scalar_tac
      omega
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hi2Val : i2.val = seg.bytes.val.length * 8 := by
      have e := UScalar.mul_equiv len 8#u64
      have hi2' : UScalar.mul len 8#u64 = ok i2 := hi2
      rw [hi2'] at e
      have := e.2.1
      simpa [hlenVal] using this
    obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hrv : i3.val = i2.val % u.val := by
      have e : i2 % u = UScalar.rem i2 u := rfl
      rw [e] at hi3
      unfold UScalar.rem at hi3
      have hy : (u.val != 0) = true := by simp [huVal]
      rw [if_pos hy] at hi3
      have h' := (Result.ok_injective hi3).symm
      subst h'
      have hv_umod : ∀ {n} (a b : BitVec n), (a.umod b).toNat = a.toNat % b.toNat :=
        fun a b => BitVec.toNat_umod
      exact hv_umod i2.bv u.bv
    have hzero : i3 = 0#u64 := of_decide_eq_true (Result.ok_injective h)
    refine ⟨hlt, ?_⟩
    have hv0 : i3.val = 0 := congrArg UScalar.val hzero
    rw [← huVal, ← hi2Val, ← hrv]
    exact hv0

private theorem bs_create_bin_row_ok_loop_true {segments : Slice ssa.BsSegment} :
    ∀ {need outNeed : Std.Usize} {ok1 outOk : Bool} {k : Std.Usize},
      k.val ≤ segments.val.length →
      ssa.program.bs_create_bin_row_ok_loop segments need ok1 k = ok (outNeed, outOk) →
      outOk = true →
      ok1 = true ∧
        (∀ s ∈ segments.val.drop k.val, s.kind = .String →
          s.bytes.val.length < 2 ^ 32 ∧ (s.bytes.val.length * 8) % max 1 s.unit.val = 0) ∧
        outNeed.val = need.val +
          ((segments.val.drop k.val).filter (fun s => match s.kind with | .String => false | _ => true)).length * 2 := by
  intro need outNeed ok1 outOk k hle hloop hout
  unfold ssa.program.bs_create_bin_row_ok_loop at hloop
  induction hfuel : segments.val.length - k.val generalizing need ok1 k with
  | zero =>
    rw [loop.eq_1] at hloop
    simp only [ssa.program.bs_create_bin_row_ok_loop.body, Slice.len] at hloop
    have hnot : ¬ k < segments.length := by scalar_tac
    simp [hnot] at hloop
    rcases hloop with ⟨rfl, rfl⟩
    have hdrop : segments.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]
    simp [hout]
  | succ fuel ih =>
    rw [loop.eq_1] at hloop
    simp only [ssa.program.bs_create_bin_row_ok_loop.body, Slice.len] at hloop
    have hlt : k < segments.length := by scalar_tac
    simp [hlt] at hloop
    obtain ⟨seg, hseg, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    have hsegAt : segments.val[k.val]? = some seg := by
      unfold Slice.index_usize at hseg
      cases hget : segments.val[k.val]? with
      | none => simp [hget] at hseg
      | some x => simp [hget] at hseg; exact congrArg some hseg
    obtain ⟨b, hb, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    obtain ⟨ok2, hok2, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    obtain ⟨arity, harity, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    obtain ⟨i1, hi1, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    obtain ⟨⟨need1, ok3⟩, hstep, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    obtain ⟨cf, hcf, hloop⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hloop
    obtain ⟨k1, hk1, hcfEq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
    cases Result.ok_injective hcfEq
    dsimp only at hloop
    have hk1Val : k1.val = k.val + 1 := by
      have e := UScalar.add_equiv k 1#usize
      rw [hk1] at e
      exact e.2.1
    have ⟨hok3True, htailStr, htailNeed⟩ := ih (by omega) hloop (by omega)
    have hok2True : ok2 = true ∧ need1.val = need.val + arity.val := by
      split at hstep
      · obtain ⟨need2, hneed2, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
        have heq := Result.ok_injective hstep
        have hok2Eq : ok2 = ok3 := by simpa using congrArg Prod.snd heq
        have hnEq : need2 = need1 := by simpa using congrArg Prod.fst heq
        have e := UScalar.add_equiv need arity
        rw [hneed2] at e
        have hval : need2.val = need.val + arity.val := e.2.1
        exact ⟨hok2Eq.trans hok3True, by rw [← hnEq, hval]⟩
      · have heq := Result.ok_injective hstep
        have hfalse : false = ok3 := by simpa using congrArg Prod.snd heq
        simp [hok3True] at hfalse
    have ⟨hbTrue, hok1True⟩ : b = true ∧ ok1 = true := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok2
        have := Result.ok_injective hok2
        simp [hok2True.1] at this
      · simp only [↓reduceIte] at hok2
        exact ⟨rfl, (Result.ok_injective hok2).trans hok2True.1⟩
    subst hbTrue
    have hsegStr := bs_create_bin_seg_ok_true hb
    have harityVal := bs_create_bin_seg_arity_val harity
    have hdrop : segments.val.drop k.val = seg :: segments.val.drop (k.val + 1) :=
      List.drop_eq_getElem_cons (by omega) |>.trans (by
        have hget : segments.val[k.val]'(by omega) = seg :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hsegAt)
        simp [hget])
    refine ⟨hok1True, ?_, ?_⟩
    · intro s hs
      rw [hdrop] at hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hsegStr
      · exact htailStr s (by rwa [hk1Val])
    · rw [hk1Val] at htailNeed
      rw [hdrop]
      cases hsk : seg.kind <;>
        simp [List.filter_cons, hsk] at harityVal htailNeed ⊢ <;>
        omega

private theorem bs_create_bin_row_ok_true {segments : Slice ssa.BsSegment} {argsLen : Std.Usize}
    (h : ssa.program.bs_create_bin_row_ok segments argsLen = ok true) :
    BsCreateBinRowOk segments.val argsLen.val := by
  unfold ssa.program.bs_create_bin_row_ok at h
  obtain ⟨⟨need, ok1⟩, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases ok1
  · simp at h
  · simp at h
    have hEq : need = argsLen := h
    obtain ⟨_, hstr, hneed⟩ := bs_create_bin_row_ok_loop_true (by simp) hloop rfl
    refine ⟨by simpa using hstr, ?_⟩
    have := congrArg (fun x : Std.Usize => x.val) hEq
    simpa using this.symm.trans hneed

/-- `one_term_val`: the single destination is in bounds and typed `Term`. -/
theorem one_term_val_true {vt : Slice ssa.ValType} {d : Slice ssa.ValId}
    (len : d.val.length = 1) (h : ssa.program.one_term_val vt d = ok true) :
    ∀ v ∈ d.val, vt.val[v.val]? = some .Term := by
  have toIdx : ∀ {i : ssa.ValId}, (UScalar.cast .Usize i).val = i.val := fun {i} => by
    have := i.hBounds
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with bits | bits <;>
      simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega
  unfold ssa.program.one_term_val at h
  obtain ⟨v0, hv0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨d0, hd0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hd0Val : d0.val = v0.val := by
    simp only [lift, Result.ok.injEq] at hd0
    subst hd0
    exact toIdx
  by_cases h0 : d0 < Slice.len vt
  · simp only [h0, ↓reduceIte] at h
    have lt0 : d0.val < vt.val.length := by
      have h' : d0.val < (Slice.len vt).val := h0
      simpa [Slice.len] using h'
    rw [sidx_eq lt0, bind_ok] at h
    have ht0 : vt.val[v0.val]? = some .Term := by
      rw [← hd0Val, List.getElem?_eq_getElem lt0]
      split at h <;> simp_all
    have g0 := slice_get hv0
    have hd : d.val = [v0] := by
      match hx : d.val with
      | [a] =>
        rw [hx] at g0
        have ha : a = v0 := Option.some.inj (by simpa using g0)
        rw [ha]
      | [] | _ :: _ :: _ => rw [hx] at len; simp at len
    intro v hv
    rw [hd] at hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ht0
  · simp only [h0, ↓reduceIte] at h
    cases Result.ok_injective h

/-- The receive primitive rows admitted by `refused_instr`: all have no exception edge and the
arity / destination shapes their lowering expects. -/
def RecvPrimOk (vt : Slice ssa.ValType) (op : ssa.PrimOp)
    (dsts args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId) : Prop :=
  exc = none ∧ (
    ((op = .RecvNext ∨ op = .RecvTimeout) ∧ args.val = [] ∧ dsts.val = []) ∨
    ((op = .CheckTimeout ∨ op = .RecvMarkerUse ∨ op = .RecvMarkerClear) ∧
      args.val.length = 1 ∧ dsts.val = []) ∨
    (op = .RecvMarkerBind ∧ args.val.length = 2 ∧ dsts.val = []) ∨
    (op = .RecvMarkerReserve ∧ args.val = [] ∧ dsts.val.length = 1 ∧
      ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term))

/-- `one_f64_val`: the single destination is in bounds and typed `F64`. -/
theorem one_f64_val_true {vt : Slice ssa.ValType} {d : Slice ssa.ValId}
    (len : d.val.length = 1) (h : ssa.program.one_f64_val vt d = ok true) :
    ∀ v ∈ d.val, vt.val[v.val]? = some .F64 := by
  have toIdx : ∀ {i : ssa.ValId}, (UScalar.cast .Usize i).val = i.val := fun {i} => by
    have := i.hBounds
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with bits | bits <;>
      simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega
  unfold ssa.program.one_f64_val at h
  obtain ⟨v0, hv0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨d0, hd0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hd0Val : d0.val = v0.val := by
    simp only [lift, Result.ok.injEq] at hd0
    subst hd0
    exact toIdx
  by_cases h0 : d0 < Slice.len vt
  · simp only [h0, ↓reduceIte] at h
    have lt0 : d0.val < vt.val.length := by
      have h' : d0.val < (Slice.len vt).val := h0
      simpa [Slice.len] using h'
    rw [sidx_eq lt0, bind_ok] at h
    have ht0 : vt.val[v0.val]? = some .F64 := by
      rw [← hd0Val, List.getElem?_eq_getElem lt0]
      split at h <;> simp_all
    have g0 := slice_get hv0
    have hd : d.val = [v0] := by
      match hx : d.val with
      | [a] =>
        rw [hx] at g0
        have ha : a = v0 := Option.some.inj (by simpa using g0)
        rw [ha]
      | [] | _ :: _ :: _ => rw [hx] at len; simp at len
    intro v hv
    rw [hd] at hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ht0
  · simp only [h0, ↓reduceIte] at h
    cases Result.ok_injective h

/-- The float primitive rows admitted by `refused_instr`: `FloatBox` (no edge, `Term` dst),
`FloatUnbox` (no edge, `F64` dst), `FloatFromTerm` (`F64` dst), `FloatArith Neg` (1 arg, `F64` dst),
and `FloatArith Add/Sub/Mul/Div` (2 args, `F64` dst). -/
def FloatPrimOk (vt : Slice ssa.ValType) (op : ssa.PrimOp)
    (dsts args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId) : Prop :=
  (exc = none ∧ op = .FloatBox ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term) ∨
  (exc = none ∧ op = .FloatUnbox ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .F64) ∨
  (op = .FloatFromTerm ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .F64) ∨
  (op = .FloatArith .Neg ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .F64) ∨
  ((op = .FloatArith .Add ∨ op = .FloatArith .Sub ∨ op = .FloatArith .Mul ∨ op = .FloatArith .Div) ∧
    args.val.length = 2 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .F64)

/-- The `bs_match` family primitive rows admitted by `refused_instr`. -/
def BsMatchPrimOk (vt : Slice ssa.ValType) (op : ssa.PrimOp)
    (dsts args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId) : Prop :=
  ((op = .BsStartMatch ∨ op = .BsGetTail) ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term) ∨
  (exc = none ∧ op = .BsGetPosition ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term) ∨
  (exc = none ∧ op = .BsSetPosition ∧ dsts.val = [] ∧ args.val.length = 2) ∨
  (∃ kind unit flags, op = .BsGet kind unit flags ∧
    (kind = .Integer ∨ (kind = .Float ∧ (flags &&& 256#u32) = 0#u32) ∨
      kind = .Binary ∨ kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧
    (args.val.length = 2 ∨ ((kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧ args.val.length = 1)) ∧
    dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term) ∨
  (∃ kind unit flags, op = .BsSkip kind unit flags ∧
    (kind = .Integer ∨ kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧
    dsts.val = [] ∧
    (args.val.length = 2 ∨ ((kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧ args.val.length = 1))) ∨
  (((∃ bits unit, op = .BsEnsureAtLeast bits unit) ∨
    (∃ bits, op = .BsEnsureExactly bits) ∨
    (∃ bits value, op = .BsEqual bits value ∧ bits.val ≤ 64)) ∧
    exc = none ∧ ∃ dst, dsts.val = [dst] ∧ vt.val[dst.val]? = some .Bool)

/-- The tail primitive rows admitted by `refused_instr`: `BsInitWritable` (no edge, 1 `Term`
destination, 1 arg) and `MapPutAssoc`/`MapPutExact` carrying a failure edge. -/
def TailPrimOk (vt : Slice ssa.ValType) (op : ssa.PrimOp)
    (dsts args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId) : Prop :=
  (exc = none ∧ op = .BsInitWritable ∧ args.val.length = 1 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term) ∨
  ((op = .MapPutAssoc ∨ op = .MapPutExact ∨ ∃ s idx ip, op = .UpdateRecord s idx ip) ∧
    ∃ e, exc = some e) ∨
  (op = .RawRaise ∧ args.val.length = 3 ∧ dsts.val.length = 1 ∧
    ∀ v ∈ dsts.val, vt.val[v.val]? = some .Term)

/-- A kept primitive row is a comparison with no exception edge, a test into one `Bool` with no
exception edge (`refused_instr`'s `Cmp` and test arm, `cmp_row_ok`), the `-nifs` stub's query
(`nif_query_row`), a map or record row (`put_map_*` / `update_record` with no exception edge,
`get_map_elements` with one), `GetException` (3 `Term` destinations, 0 args, no exception edge),
`ReRaise` (0 destinations, 2 args), `BsCreateBin` with no exception edge and valid segment /
operand counts (`BsCreateBinRowOk`), a receive primitive row (`RecvPrimOk`), or a float primitive
row (`FloatPrimOk`). -/
theorem kept_prim {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {d : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    (h : Kept core vt (.Prim d op args exc)) :
    ((∃ k, op = .Cmp k) ∧ exc = none) ∨
      (IsTest op ∧ exc = none ∧ ∃ dst, d.val = [dst] ∧ vt.val[dst.val]? = some .Bool) ∨
      (exc = none ∧ op = .NifStart ∧ args.val.length = 3 ∧ ∃ dst, d.val = [dst] ∧ vt.val[dst.val]? = some .Bool) ∨
      ((op = .MapPutAssoc ∨ op = .MapPutExact ∨ ∃ s idx ip, op = .UpdateRecord s idx ip) ∧ exc = none) ∨
      (op = .MapGetElements ∧ ∃ e, exc = some e) ∨
      (exc = none ∧ op = .GetException ∧ args.val.length = 0 ∧ d.val.length = 3 ∧
        ∀ v ∈ d.val, vt.val[v.val]? = some .Term) ∨
      (op = .ReRaise ∧ d.val = [] ∧ args.val.length = 2) ∨
      (exc = none ∧ ∃ u segs, op = .BsCreateBin u segs ∧ BsCreateBinRowOk segs.val args.val.length) ∨
      RecvPrimOk vt op d args exc ∨
      FloatPrimOk vt op d args exc ∨
      BsMatchPrimOk vt op d args exc ∨
      TailPrimOk vt op d args exc := by
  by_cases cmp : ∃ k, op = .Cmp k
  · exact .inl ⟨cmp, (kept_bool_row (.inl cmp) h).1⟩
  by_cases test : IsTest op
  · exact .inr (.inl ⟨test, kept_bool_row (.inr test) h⟩)
  cases op
  case Cmp k => exact absurd ⟨k, rfl⟩ cmp
  case TypeTest t => exact absurd (.inl ⟨t, rfl⟩) test
  case IsFunctionArity => exact absurd (.inr (.inl rfl)) test
  case TestArity n => exact absurd (.inr (.inr (.inl ⟨n, rfl⟩))) test
  case IsTaggedTuple n a => exact absurd (.inr (.inr (.inr (.inl ⟨n, a, rfl⟩)))) test
  case HasMapFields => exact absurd (.inr (.inr (.inr (.inr rfl)))) test
  case MapPutAssoc =>
    cases exc with
    | none => exact .inr (.inr (.inr (.inl ⟨.inl rfl, rfl⟩)))
    | some e =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, e, rfl⟩))))))))))))
  case MapPutExact =>
    cases exc with
    | none => exact .inr (.inr (.inr (.inl ⟨.inr (.inl rfl), rfl⟩)))
    | some e =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inl rfl), e, rfl⟩))))))))))))
  case UpdateRecord s idx ip =>
    cases exc with
    | none => exact .inr (.inr (.inr (.inl ⟨.inr (.inr ⟨s, idx, ip, rfl⟩), rfl⟩)))
    | some e =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inr ⟨s, idx, ip, rfl⟩), e, rfl⟩))))))))))))
  case RawRaise =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    split at hb1
    · rename_i a3
      split at hb1
      · rename_i hd1
        have aLen : args.val.length = 3 := by simpa using vec_len_eq a3
        have dLen : d.val.length = 1 := by simpa using vec_len_eq hd1
        exact .inr ⟨rfl, aLen, dLen, fun v hv =>
          one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) hb1 v
            (by simpa [alloc.vec.Vec.deref] using hv)⟩
      · cases Result.ok_injective hb1
    · cases Result.ok_injective hb1
  case MapGetElements =>
    refine .inr (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩))))
    cases exc with
    | some e => exact ⟨e, rfl⟩
    | none =>
      unfold Kept ssa.program.refused_instr at h
      simp [Std.core.option.Option.is_none] at h
  case GetException =>
    simp only [Kept, ssa.program.refused_instr] at h
    cases exc with
    | some _ =>
      rw [if_neg (by simp [Std.core.option.Option.is_none])] at h
      cases Result.ok_injective h
    | none =>
      rw [if_pos (show Std.core.option.Option.is_none (none : Option ssa.BlockId) = true from rfl)] at h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases Result.ok_injective h
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · rename_i d3
          have aLen : args.val.length = 0 := by
            simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
            exact hb1
          have dLen : d.val.length = 3 := by
            have := vec_len_eq d3
            simpa using this
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, aLen, dLen, fun v hv =>
            three_term_vals_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))))
        · cases Result.ok_injective h
  case ReRaise =>
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb1True : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst hb1True
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      cases Result.ok_injective hb1
    | true =>
      simp only [↓reduceIte] at hb1
      have dNil : d.val = [] := by
        simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb
        exact List.eq_nil_of_length_eq_zero hb
      have aLen : args.val.length = 2 := by
        have hEq : alloc.vec.Vec.len args = 2#usize := by simpa using Result.ok_injective hb1
        have := vec_len_eq hEq
        simpa using this
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, dNil, aLen⟩))))))
  case BsCreateBin u segs =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
    unfold Kept ssa.program.refused_instr at h
    cases exc with
    | some _ =>
      simp [Std.core.option.Option.is_some] at h
    | none =>
      simp only [Std.core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have hb1True : b1 = true := by
        have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
        cases b1 <;> simp at hnb ⊢
      subst hb1True
      refine ⟨rfl, u, segs, rfl, ?_⟩
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using bs_create_bin_row_ok_true hb1
  case RecvNext =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp only [Std.core.option.Option.is_none, ↓reduceIte] at hb1
      obtain ⟨b2, hb2, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      cases b2 with
      | false => simp at hb1
      | true =>
        simp only [↓reduceIte] at hb1
        have aNil : args.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb2
          exact List.eq_nil_of_length_eq_zero hb2
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
          exact List.eq_nil_of_length_eq_zero hb1
        exact .inl ⟨rfl, .inl ⟨.inl rfl, aNil, dNil⟩⟩
  case RecvTimeout =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp only [Std.core.option.Option.is_none, ↓reduceIte] at hb1
      obtain ⟨b2, hb2, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      cases b2 with
      | false => simp at hb1
      | true =>
        simp only [↓reduceIte] at hb1
        have aNil : args.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb2
          exact List.eq_nil_of_length_eq_zero hb2
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
          exact List.eq_nil_of_length_eq_zero hb1
        exact .inl ⟨rfl, .inl ⟨.inr rfl, aNil, dNil⟩⟩
  case CheckTimeout =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp [Std.core.option.Option.is_none] at hb1
      by_cases a1 : alloc.vec.Vec.len args = 1#usize
      · rw [if_pos a1] at hb1
        have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
          exact List.eq_nil_of_length_eq_zero hb1
        exact .inl ⟨rfl, .inr (.inl ⟨.inl rfl, aLen, dNil⟩)⟩
      · rw [if_neg a1] at hb1
        cases Result.ok_injective hb1
  case RecvMarkerUse =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp [Std.core.option.Option.is_none] at hb1
      by_cases a1 : alloc.vec.Vec.len args = 1#usize
      · rw [if_pos a1] at hb1
        have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
          exact List.eq_nil_of_length_eq_zero hb1
        exact .inl ⟨rfl, .inr (.inl ⟨.inr (.inl rfl), aLen, dNil⟩)⟩
      · rw [if_neg a1] at hb1
        cases Result.ok_injective hb1
  case RecvMarkerClear =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp [Std.core.option.Option.is_none] at hb1
      by_cases a1 : alloc.vec.Vec.len args = 1#usize
      · rw [if_pos a1] at hb1
        have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
          exact List.eq_nil_of_length_eq_zero hb1
        exact .inl ⟨rfl, .inr (.inl ⟨.inr (.inr rfl), aLen, dNil⟩)⟩
      · rw [if_neg a1] at hb1
        cases Result.ok_injective hb1
  case RecvMarkerBind =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp [Std.core.option.Option.is_none] at hb1
      by_cases a2 : alloc.vec.Vec.len args = 2#usize
      · rw [if_pos a2] at hb1
        have aLen : args.val.length = 2 := by simpa using vec_len_eq a2
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
          exact List.eq_nil_of_length_eq_zero hb1
        exact .inl ⟨rfl, .inr (.inr (.inl ⟨rfl, aLen, dNil⟩))⟩
      · rw [if_neg a2] at hb1
        cases Result.ok_injective hb1
  case RecvMarkerReserve =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at h
    | none =>
      simp only [Std.core.option.Option.is_none, ↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1 with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aNil : args.val = [] := by
            simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb1
            exact List.eq_nil_of_length_eq_zero hb1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact ⟨rfl, .inr (.inr (.inr ⟨rfl, aNil, dLen, fun v hv =>
            one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩))⟩
        · cases Result.ok_injective h
  case FloatFromTerm =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    split at h
    · rename_i a1
      split at h
      · rename_i d1
        obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have qTrue : q = true := by
          have hnb : (¬ q) = false := by simpa using Result.ok_injective h
          cases q <;> simp at hnb ⊢
        subst qTrue
        have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
        have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
        exact .inr (.inr (.inl ⟨rfl, aLen, dLen, fun v hv =>
          one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
            (by simpa [alloc.vec.Vec.deref] using hv)⟩))
      · cases Result.ok_injective h
    · cases Result.ok_injective h
  case FloatUnbox =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at h
    | none =>
      rw [if_pos (by rfl)] at h
      split at h
      · rename_i a1
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inr (.inl ⟨rfl, rfl, aLen, dLen, fun v hv =>
            one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)
        · cases Result.ok_injective h
      · cases Result.ok_injective h
  case FloatBox =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at h
    | none =>
      rw [if_pos (by rfl)] at h
      split at h
      · rename_i a1
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inl ⟨rfl, rfl, aLen, dLen, fun v hv =>
            one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩
        · cases Result.ok_injective h
      · cases Result.ok_injective h
  case FloatArith fo =>
    cases fo with
    | Sqrt =>
      unfold Kept ssa.program.refused_instr at h
      obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have qTrue : q = true := by
        have := Result.ok_injective h
        simpa using this
      subst qTrue
      exact .inr (.inr (.inl (query_row_true qRun)))
    | Neg =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      simp only [Kept, ssa.program.refused_instr] at h
      split at h
      · rename_i a1
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inr (.inr (.inr (.inl ⟨rfl, aLen, dLen, fun v hv =>
            one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))
        · cases Result.ok_injective h
      · cases Result.ok_injective h
    | Add =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      simp only [Kept, ssa.program.refused_instr] at h
      split at h
      · rename_i a2
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 2 := by simpa using vec_len_eq a2
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inr (.inr (.inr (.inr ⟨.inl rfl, aLen, dLen, fun v hv =>
            one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))
        · cases Result.ok_injective h
      · cases Result.ok_injective h
    | Sub =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      simp only [Kept, ssa.program.refused_instr] at h
      split at h
      · rename_i a2
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 2 := by simpa using vec_len_eq a2
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inr (.inr (.inr (.inr ⟨.inr (.inl rfl), aLen, dLen, fun v hv =>
            one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))
        · cases Result.ok_injective h
      · cases Result.ok_injective h
    | Mul =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      simp only [Kept, ssa.program.refused_instr] at h
      split at h
      · rename_i a2
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 2 := by simpa using vec_len_eq a2
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inr (.inr (.inr (.inr ⟨.inr (.inr (.inl rfl)), aLen, dLen, fun v hv =>
            one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))
        · cases Result.ok_injective h
      · cases Result.ok_injective h
    | Div =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))
      simp only [Kept, ssa.program.refused_instr] at h
      split at h
      · rename_i a2
        split at h
        · rename_i d1
          obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have qTrue : q = true := by
            have hnb : (¬ q) = false := by simpa using Result.ok_injective h
            cases q <;> simp at hnb ⊢
          subst qTrue
          have aLen : args.val.length = 2 := by simpa using vec_len_eq a2
          have dLen : d.val.length = 1 := by simpa using vec_len_eq d1
          exact .inr (.inr (.inr (.inr ⟨.inr (.inr (.inr rfl)), aLen, dLen, fun v hv =>
            one_f64_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))
        · cases Result.ok_injective h
      · cases Result.ok_injective h
  case BsStartMatch =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    split at h
    · rename_i a1
      split at h
      · rename_i hd1
        obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have qTrue : q = true := by
          have hnb : (¬ q) = false := by simpa using Result.ok_injective h
          cases q <;> simp at hnb ⊢
        subst qTrue
        have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
        have dLen : d.val.length = 1 := by simpa using vec_len_eq hd1
        exact .inl ⟨.inl rfl, aLen, dLen, fun v hv =>
          one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
            (by simpa [alloc.vec.Vec.deref] using hv)⟩
      · simp at h
    · simp at h
  case BsGetTail =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    split at h
    · rename_i a1
      split at h
      · rename_i hd1
        obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have qTrue : q = true := by
          have hnb : (¬ q) = false := by simpa using Result.ok_injective h
          cases q <;> simp at hnb ⊢
        subst qTrue
        have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
        have dLen : d.val.length = 1 := by simpa using vec_len_eq hd1
        exact .inl ⟨.inr rfl, aLen, dLen, fun v hv =>
          one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) qRun v
            (by simpa [alloc.vec.Vec.deref] using hv)⟩
      · simp at h
    · simp at h
  case BsGetPosition =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp only [Std.core.option.Option.is_none, ↓reduceIte] at hb1
      by_cases a1 : alloc.vec.Vec.len args = 1#usize
      · simp only [a1, ↓reduceIte] at hb1
        by_cases hd1 : alloc.vec.Vec.len d = 1#usize
        · simp only [hd1, ↓reduceIte] at hb1
          have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq hd1
          exact .inr (.inl ⟨rfl, rfl, aLen, dLen, fun v hv =>
            one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) hb1 v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)
        · simp only [hd1, ↓reduceIte] at hb1; cases Result.ok_injective hb1
      · simp only [a1, ↓reduceIte] at hb1; cases Result.ok_injective hb1
  case BsSetPosition =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases exc with
    | some _ => simp [Std.core.option.Option.is_none] at hb1
    | none =>
      simp only [Std.core.option.Option.is_none, ↓reduceIte] at hb1
      obtain ⟨b2, hb2, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      cases b2 with
      | false => simp at hb1
      | true =>
        simp only [↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at hb1
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb2
          exact List.eq_nil_of_length_eq_zero hb2
        have aLen : args.val.length = 2 := by simpa using vec_len_eq hb1
        exact .inr (.inr (.inl ⟨rfl, rfl, dNil, aLen⟩))
  case BsGet kind unit flags =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨kok, hkok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨iu, hiu, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨aok, haok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases kok with
    | false => simp at hb1
    | true =>
      simp only [↓reduceIte] at hb1
      cases aok with
      | false => simp at hb1
      | true =>
        simp only [↓reduceIte] at hb1
        split at hb1
        · rename_i hd1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq hd1
          have hk : kind = .Integer ∨ (kind = .Float ∧ (flags &&& 256#u32) = 0#u32) ∨
              kind = .Binary ∨ kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32 := by
            cases kind <;> simp at hkok ⊢
            obtain ⟨i, hi, hkok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkok
            have hi0 : i = 0#u32 := by simpa using Result.ok_injective hkok
            rw [hi0] at hi
            exact Result.ok_injective hi
          have hargs : args.val.length = 2 ∨
              ((kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧ args.val.length = 1) := by
            split at haok
            · rename_i a2
              exact .inl (by simpa using vec_len_eq a2)
            · cases iu with
              | false => simp at haok
              | true =>
                simp only [↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at haok
                have hutf : kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32 := by
                  cases kind <;> simp at hiu ⊢
                exact .inr ⟨hutf, by simpa using vec_len_eq haok⟩
          exact .inr (.inr (.inr (.inl ⟨kind, unit, flags, rfl, hk, hargs, dLen, fun v hv =>
            one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) hb1 v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩)))
        · cases Result.ok_injective hb1
  case BsSkip kind unit flags =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨kok, hkok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨iu, hiu, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨aok, haok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    cases kok with
    | false => simp at hb1
    | true =>
      simp only [↓reduceIte] at hb1
      obtain ⟨b2, hb2, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      cases b2 with
      | false => simp at hb1
      | true =>
        simp only [↓reduceIte, Result.ok.injEq] at hb1
        have dNil : d.val = [] := by
          simp only [alloc.vec.Vec.is_empty, Result.ok.injEq, decide_eq_true_eq] at hb2
          exact List.eq_nil_of_length_eq_zero hb2
        have hargs : args.val.length = 2 ∨
            ((kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧ args.val.length = 1) := by
          subst hb1
          split at haok
          · rename_i a2
            exact .inl (by simpa using vec_len_eq a2)
          · cases iu with
            | false => simp at haok
            | true =>
              simp only [↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at haok
              have hutf : kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32 := by
                cases kind <;> simp at hiu ⊢
              exact .inr ⟨hutf, by simpa using vec_len_eq haok⟩
        have hk : kind = .Integer ∨ kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32 := by
          cases kind <;> simp at hkok ⊢
        exact .inr (.inr (.inr (.inr (.inl ⟨kind, unit, flags, rfl, hk, dNil, hargs⟩))))
  case BsInitWritable =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    cases exc with
    | some _ =>
      rw [if_neg (by simp [Std.core.option.Option.is_none])] at h
      simp at h
    | none =>
      rw [if_pos (show Std.core.option.Option.is_none (none : Option ssa.BlockId) = true from rfl)] at h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have b1t : b1 = true := by
        have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
        cases b1 <;> simp at hnb ⊢
      subst b1t
      split at hb1
      · rename_i a1
        split at hb1
        · rename_i hd1
          have aLen : args.val.length = 1 := by simpa using vec_len_eq a1
          have dLen : d.val.length = 1 := by simpa using vec_len_eq hd1
          exact ⟨rfl, rfl, aLen, dLen, fun v hv =>
            one_term_val_true (d := alloc.vec.Vec.deref d) (by simpa [alloc.vec.Vec.deref] using dLen) hb1 v
              (by simpa [alloc.vec.Vec.deref] using hv)⟩
        · cases Result.ok_injective hb1
      · cases Result.ok_injective hb1
  case BsEnsureAtLeast bits unit =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    exact .inr (.inr (.inr (.inr (.inr ⟨.inl ⟨bits, unit, rfl⟩, cmp_row_true hb1⟩))))
  case BsEnsureExactly bits =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b1t : b1 = true := by
      have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
      cases b1 <;> simp at hnb ⊢
    subst b1t
    exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inl ⟨bits, rfl⟩), cmp_row_true hb1⟩))))
  case BsEqual bits value =>
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))
    simp only [Kept, ssa.program.refused_instr] at h
    by_cases hgt : bits > 64#u32
    · rw [ite_eq_left hgt] at h; cases Result.ok_injective h
    · rw [ite_eq_right hgt] at h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have b1t : b1 = true := by
        have hnb : (¬ b1) = false := by simpa using Result.ok_injective h
        cases b1 <;> simp at hnb ⊢
      subst b1t
      have hle : bits.val ≤ 64 := by scalar_tac
      exact .inr (.inr (.inr (.inr (.inr ⟨.inr (.inr ⟨bits, value, rfl, hle⟩), cmp_row_true hb1⟩))))
  all_goals
    unfold Kept ssa.program.refused_instr at h
    obtain ⟨q, qRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have qTrue : q = true := by
      have := Result.ok_injective h
      simpa using this
    subst qTrue
    exact .inr (.inr (.inl (query_row_true qRun)))

/-- A kept comparison with no exception edge writes one `Bool` value (`cmp_row_ok`). -/
theorem kept_cmp_bool {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {dsts : alloc.vec.Vec ssa.ValId}
    {k : ssa.CmpOp} {args : alloc.vec.Vec ssa.ValId} (h : Kept core vt (.Prim dsts (.Cmp k) args none)) :
    ∃ d, dsts.val = [d] ∧ vt.val[d.val]? = some .Bool :=
  (kept_bool_row (.inl ⟨k, rfl⟩) h).2

/-- A kept `ConstSmall` writes a `Term` value. -/
theorem kept_const_term {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {d : ssa.ValId} {n : Std.I64}
    (h : Kept core vt (.ConstSmall d n)) : vt.val[d.val]? = some .Term := by
  unfold Kept ssa.program.refused_instr at h
  simp only [lift, bind_ok] at h
  have cv : (UScalar.cast .Usize d).val = d.val := by
    have := d.hBounds
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with bits | bits <;>
      simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega
  split at h
  · rename_i lt
    have lt' : d.val < vt.val.length := by
      have h' : (UScalar.cast .Usize d).val < (Slice.len vt).val := lt
      rw [cv] at h'; simpa [Slice.len] using h'
    rw [sidx_eq (by rw [cv]; exact lt'), bind_ok] at h
    rw [show vt.val[d.val]? = vt.val[(UScalar.cast .Usize d).val]? by rw [cv]]
    rw [List.getElem?_eq_getElem (by rw [cv]; exact lt')]
    split at h <;> simp_all
  · cases Result.ok_injective h

/-- A block that does not end in a builtin tail call of `erlang:apply/2` or `/3`
(`IMPORT-NO-APPLY-BIF`). -/
def NoApplyBif (core : ssa.SsaProgram) (b : ssa.SsaBlock) : Prop :=
  ∀ m fn args, b.term = .TailCallBif m fn args →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3))

/-- A block the narrow build does not refuse: every instruction
kept, no `apply` builtin tail call. A direct tail call (`TailCallDirect`, an in-program callee,
across modules too) and a tail `apply` (`TailCallApply`) are kept. -/
def KeptBlock (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (b : ssa.SsaBlock) : Prop :=
  (∀ ins ∈ b.instrs.val, Kept core vt ins) ∧ NoApplyBif core b ∧ (∀ v k cases d args, b.term = .Switch v k cases d args → 2 ≤ cases.val.length)



/-- A refusal found stays a refusal. -/
private theorem block_loop_true (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (v : alloc.vec.Vec ssa.SsaInstr)
    (k : Usize) (r : Bool) (run : ssa.program.refused_block_loop core vt v true k = ok r) :
    r = true := by
  unfold ssa.program.refused_block_loop at run
  refine loop_success _ (fun s : Bool × Usize => (fun b _ => b = true) s.1 s.2) (fun r : Bool => r = true) ?_ ?_ _ _ rfl run
  · rintro ⟨b, i⟩ x' hb step
    try simp only at hb
    subst hb
    try dsimp only at step
    unfold ssa.program.refused_block_loop.body at step
    simp only [↓reduceIte] at step
    exact absurd step done_cont
  · rintro ⟨b, i⟩ y hb step
    try simp only at hb
    subst hb
    try dsimp only at step
    unfold ssa.program.refused_block_loop.body at step
    simp only [↓reduceIte] at step
    exact (ControlFlow.done.inj (Result.ok_injective step)).symm

private theorem block_loop (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (v : alloc.vec.Vec ssa.SsaInstr) :
    ∀ k r, ssa.program.refused_block_loop core vt v false k = ok r → r = false →
      ∀ j (hj : j < v.val.length), k.val ≤ j → Kept core vt v.val[j] := by
  intro k r run hr
  unfold ssa.program.refused_block_loop at run
  refine (loop_success _
    (fun s : Bool × Usize => (fun b i => b = false → ∀ j (hj : j < v.val.length), k.val ≤ j → j < UScalar.val i →
        Kept core vt v.val[j]) s.1 s.2)
    (fun r : Bool => r = false → ∀ j (hj : j < v.val.length), k.val ≤ j → Kept core vt v.val[j])
    ?_ ?_ (false, k) _ (by (try dsimp only); exact fun _ j _ h1 h2 => absurd h2 (by omega)) run) hr
  · rintro ⟨b, i⟩ ⟨b', i'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.refused_block_loop.body at step
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      by_cases lt : i < alloc.vec.Vec.len v
      · simp only [lt, ↓reduceIte] at step
        have lt' := vlt.mp lt
        rw [vidx_eq lt', bind_ok] at step
        obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        intro e j hj h1 h2
        rcases Nat.lt_or_ge j i.val with lt2 | ge
        · exact inv rfl j hj h1 lt2
        · have : j = i.val := by omega
          subst this
          rw [e] at hb1
          exact hb1
      · simp only [lt, ↓reduceIte] at step
        exact absurd step done_cont
    · simp only [↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨b, i⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.refused_block_loop.body at step
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      by_cases lt : i < alloc.vec.Vec.len v
      · simp only [lt, ↓reduceIte] at step
        rw [vidx_eq (vlt.mp lt), bind_ok] at step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        exact absurd step cont_done
      · simp only [lt, ↓reduceIte] at step
        have ge : v.val.length ≤ i.val := by have := vlt.not.mp lt; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        intro f j hj h1
        exact inv f j hj h1 (by omega)
    · simp only [↓reduceIte] at step
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro f; cases f

private theorem cast_u32_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega

private theorem str_eq_self (lit : String) (t : Str) (e : beamc_core.utf8Bytes lit = t.val) :
    alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq lit t = ok true := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq
  rw [e]; simp

/-- `apply_bif` answers `false` only off `erlang:apply/2|3`. -/
theorem apply_bif_false {pr : ssa.SsaProgram} {m fn : U32} {arity : Usize}
    (h : ssa.program.apply_bif pr m fn arity = ok false) :
    ¬ ((alloc.vec.Vec.deref pr.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref pr.atom_table).val[fn.val]? = some "apply" ∧
       (arity.val = 2 ∨ arity.val = 3)) := by
  rintro ⟨hm, hf, ha⟩
  rw [deref_val] at hm hf
  obtain ⟨mIn, mAt⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨fIn, fAt⟩ := List.getElem?_eq_some_iff.mp hf
  have lt1 : UScalar.cast .Usize m < alloc.vec.Vec.len pr.atom_table := by
    show (UScalar.cast .Usize m).val < (alloc.vec.Vec.len pr.atom_table).val
    rw [cast_u32_usize, vlen]; exact mIn
  have lt2 : UScalar.cast .Usize fn < alloc.vec.Vec.len pr.atom_table := by
    show (UScalar.cast .Usize fn).val < (alloc.vec.Vec.len pr.atom_table).val
    rw [cast_u32_usize, vlen]; exact fIn
  have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice String) pr.atom_table
      (UScalar.cast .Usize m) = ok "erlang" := by
    rw [vidx_eq (by rw [cast_u32_usize]; exact mIn)]
    simp only [cast_u32_usize, mAt]
  have i2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice String) pr.atom_table
      (UScalar.cast .Usize fn) = ok "apply" := by
    rw [vidx_eq (by rw [cast_u32_usize]; exact fIn)]
    simp only [cast_u32_usize, fAt]
  have e1 := str_eq_self "erlang" (toStr "erlang") (by first | rfl | decide +kernel)
  have e2 := str_eq_self "apply" (toStr "apply") (by first | rfl | decide +kernel)
  unfold ssa.program.apply_bif at h
  simp only [lift, bind_ok] at h
  rcases ha with a2 | a3
  · have : arity = 2#usize := UScalar.eq_of_val_eq (by rw [a2]; rfl)
    subst this
    simp only [↓reduceIte, lt1, lt2, i1, i2, e1, e2, bind_ok] at h
    cases Result.ok_injective h
  · have : arity = 3#usize := UScalar.eq_of_val_eq (by rw [a3]; rfl)
    subst this
    have n32 : ¬ ((3#usize : Usize) = 2#usize) := by decide
    simp only [n32, ↓reduceIte, lt1, lt2, i1, i2, e1, e2, bind_ok] at h
    cases Result.ok_injective h

/-- **A kept builtin call is not `erlang:apply/2,3`** (`CALL-NO-APPLY-BIF`): the narrow build
refuses that `CallBif`, as a tail call or not, since the runtime unwraps it before the export
table. -/
theorem kept_callBif_not_apply {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {d : ssa.ValId}
    {m fn : U32} {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    (h : Kept core vt (.CallBif d m fn args exc)) :
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3)) := by
  unfold Kept ssa.program.refused_instr at h
  obtain ⟨sent, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases sent
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := apply_bif_false h
    rwa [vlen] at this
  · simp at h

theorem refused_block_false {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {b : ssa.SsaBlock}
    (h : ssa.program.refused_block core vt b = ok false) : KeptBlock core vt b := by
  unfold ssa.program.refused_block at h
  obtain ⟨bad, hbad, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases bad
  · have na : NoApplyBif core b := by
      intro m fn args e
      rw [e] at hbad
      exact apply_bif_false hbad
    have two : ∀ v k cases d args, b.term = .Switch v k cases d args → 2 ≤ cases.val.length := by
      intro v k cases d args e
      rw [e] at hbad
      dsimp only at hbad
      have hf : ¬ (alloc.vec.Vec.len cases < 2#usize) := by
        intro c
        simp [c] at hbad
      have lv := vlen cases
      have : ¬ ((alloc.vec.Vec.len cases).val < 2) := fun c => hf (by scalar_tac)
      omega
    refine ⟨fun ins mem => ?_, na, two⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact block_loop core vt b.instrs 0#usize false h rfl j hj (by simp)
  · cases block_loop_true core vt b.instrs 0#usize false h

/-- **Every function of the lifted program is kept**: no `CallApply`, no caught `send`. -/
def KeptProgram (core : ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, KeptBlock core (alloc.vec.Vec.deref f.val_types) b

private theorem blocks_loop (core : ssa.SsaProgram) (blocks : alloc.vec.Vec ssa.SsaBlock)
    (vt : alloc.vec.Vec ssa.ValType) :
    ∀ r, ssa.program.first_refused_function_loop0_loop0 core.atom_table core.functions
        core.exports core.literals core.on_load core.records blocks vt false 0#usize = ok r →
      r = false → ∀ b ∈ blocks.val, KeptBlock core (alloc.vec.Vec.deref vt) b := by
  intro r run hr
  unfold ssa.program.first_refused_function_loop0_loop0 at run
  have q := loop_success _
    (fun s : Bool × Usize => (fun f i => f = false → ∀ j (hj : j < blocks.val.length), j < UScalar.val i →
        KeptBlock core (alloc.vec.Vec.deref vt) blocks.val[j]) s.1 s.2)
    (fun r : Bool => r = false → ∀ j (hj : j < blocks.val.length), KeptBlock core (alloc.vec.Vec.deref vt) blocks.val[j])
    ?_ ?_ (false, 0#usize) _ (by (try dsimp only); exact fun _ j _ h2 => by simp at h2) run hr
  · intro b mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact q j hj
  · rintro ⟨f, i⟩ ⟨f', i'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.first_refused_function_loop0_loop0.body at step
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      by_cases lt : i < alloc.vec.Vec.len blocks
      · simp only [lt, ↓reduceIte] at step
        have lt' := vlt.mp lt
        rw [vidx_eq lt', bind_ok] at step
        obtain ⟨f1, hf1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        intro e j hj h2
        rcases Nat.lt_or_ge j i.val with lt2 | ge
        · exact inv rfl j hj lt2
        · have : j = i.val := by omega
          subst this
          rw [e] at hf1
          exact refused_block_false hf1
      · simp only [lt, ↓reduceIte] at step
        exact absurd step done_cont
    · simp only [↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨f, i⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.first_refused_function_loop0_loop0.body at step
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      by_cases lt : i < alloc.vec.Vec.len blocks
      · simp only [lt, ↓reduceIte] at step
        rw [vidx_eq (vlt.mp lt), bind_ok] at step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        exact absurd step cont_done
      · simp only [lt, ↓reduceIte] at step
        have ge : blocks.val.length ≤ i.val := by have := vlt.not.mp lt; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        intro f j hj
        exact inv f j hj (by omega)
    · simp only [↓reduceIte] at step
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro f; cases f

theorem first_refused_function_ok {core : ssa.SsaProgram} {r : Usize}
    (h : ssa.program.first_refused_function core = ok r) (ge : core.functions.val.length ≤ r.val) :
    KeptProgram core := by
  unfold ssa.program.first_refused_function ssa.program.first_refused_function_loop0 at h
  have done := loop_success _
    (fun s : Usize × Usize => (fun b i => UScalar.val b ≤ core.functions.val.length ∧
      (UScalar.val b = core.functions.val.length → ∀ i' (hi : i' < core.functions.val.length),
        i' < UScalar.val i → ∀ b ∈ core.functions.val[i'].blocks.val,
          KeptBlock core (alloc.vec.Vec.deref core.functions.val[i'].val_types) b)) s.1 s.2)
    (fun r : Usize => r.val ≤ core.functions.val.length ∧ (r.val = core.functions.val.length →
      ∀ i' (hi : i' < core.functions.val.length), ∀ b ∈ core.functions.val[i'].blocks.val,
        KeptBlock core (alloc.vec.Vec.deref core.functions.val[i'].val_types) b)) ?_ ?_
      (alloc.vec.Vec.len core.functions, 0#usize) _
    (by (try dsimp only); exact ⟨by rw [vlen], fun _ i' _ h2 => by simp at h2⟩) h
  · intro f mem
    obtain ⟨i', hi, rfl⟩ := List.getElem_of_mem mem
    exact (done.2 (by have := done.1; omega)) i' hi
  · rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨hb, inv⟩ step
    try simp only at hb inv ⊢
    try dsimp only at step
    unfold ssa.program.first_refused_function_loop0.body at step
    by_cases lt : i < alloc.vec.Vec.len core.functions
    · simp only [lt, ↓reduceIte] at step
      have lt' := vlt.mp lt
      rw [vidx_eq lt', bind_ok] at step
      obtain ⟨found, hfound, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        have kept := blocks_loop core _ _ false hfound rfl
        refine ⟨hb, fun e i2 hi2 lt2 => ?_⟩
        rcases Nat.lt_or_ge i2 i.val with lt3 | ge3
        · exact inv e i2 hi2 lt3
        · have : i2 = i.val := by omega
          subst this
          exact kept
      · simp only [↓reduceIte] at step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨by omega, fun e => absurd e (by omega)⟩
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨b, i⟩ y ⟨hb, inv⟩ step
    try simp only at hb inv
    try dsimp only at step
    unfold ssa.program.first_refused_function_loop0.body at step
    by_cases lt : i < alloc.vec.Vec.len core.functions
    · simp only [lt, ↓reduceIte] at step
      rw [vidx_eq (vlt.mp lt), bind_ok] at step
      obtain ⟨found, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        exact absurd step cont_done
      · simp only [↓reduceIte] at step
        exact absurd step cont_done
    · simp only [lt, ↓reduceIte] at step
      have ge' : core.functions.val.length ≤ i.val := by have := vlt.not.mp lt; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact ⟨hb, fun e i2 hi2 => inv e i2 hi2 (by omega)⟩

/-! ### The certified run -/

/-- **`check_narrow` in the certified build**: every module narrow, the lifted program kept, at
most `u32::MAX` modules, no module's atom table repeats a name, and `first_untabled_module`
passes. -/
theorem check_narrow_ok' {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    (h : ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ((∀ m ∈ prog.modules.val, NarrowModule m) ∧ KeptProgram core ∧
      prog.modules.val.length ≤ 2 ^ 32 - 1 ∧
      ∀ m ∈ prog.modules.val, BeamcProofs.Sim.BeamToSsa.LiftFuncRows.ModuleShape m) ∧
      (∀ m ∈ prog.modules.val, m.atoms.val.Nodup) ∧
      ∃ t, ssa.program.first_untabled_module prog = ok t ∧ prog.modules.val.length ≤ t.val ∧
        ∃ w, ssa.program.first_wide_register_module prog = ok w ∧ prog.modules.val.length ≤ w.val ∧
          ∃ n, ssa.program.first_wide_literal_module prog = ok n ∧ prog.modules.val.length ≤ n.val ∧
            ∃ p, ssa.program.first_wide_pool_node core = ok p ∧ core.literals.val.length ≤ p.val ∧
              ∃ q, ssa.program.first_foreign_bif_module prog = ok q ∧ prog.modules.val.length ≤ q.val := by
  unfold ssa.program.check_narrow at h
  simp only [↓reduceIte] at h
  obtain ⟨bound, hbound, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have boundVal : bound.val = 2 ^ 32 - 1 := by
    have e : UScalar.cast .Usize Aeneas.Std.core.num.U32.MAX = bound := Result.ok_injective hbound
    subst e
    exact u32_max_usize
  split at h
  · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  rename_i notBig
  have few : prog.modules.val.length ≤ 2 ^ 32 - 1 := by
    have : ¬ bound.val < (alloc.vec.Vec.len prog.modules).val := notBig
    rw [vlen] at this; omega
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rename_i mge
    have mge' : prog.modules.val.length ≤ m.val := by
      have : ¬ m.val < (alloc.vec.Vec.len prog.modules).val := mge
      rw [vlen] at this; omega
    obtain ⟨r, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    rename_i rge
    have rge' : prog.modules.val.length ≤ r.val := by
      have : ¬ r.val < (alloc.vec.Vec.len prog.modules).val := rge
      rw [vlen] at this; omega
    obtain ⟨a, ha, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    rename_i age
    have age' : prog.modules.val.length ≤ a.val := by
      have : ¬ a.val < (alloc.vec.Vec.len prog.modules).val := age
      rw [vlen] at this; omega
    obtain ⟨f, hf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    · rename_i fge
      have fge' : core.functions.val.length ≤ f.val := by
        have : ¬ f.val < (alloc.vec.Vec.len core.functions).val := fge
        rw [vlen] at this; omega
      obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      rename_i tge
      have tge' : prog.modules.val.length ≤ t.val := by
        have : ¬ t.val < (alloc.vec.Vec.len prog.modules).val := tge
        rw [vlen] at this; omega
      obtain ⟨w, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      rename_i wge
      have wge' : prog.modules.val.length ≤ w.val := by
        have : ¬ w.val < (alloc.vec.Vec.len prog.modules).val := wge
        rw [vlen] at this; omega
      obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      rename_i nge
      have nge' : prog.modules.val.length ≤ n.val := by
        have : ¬ n.val < (alloc.vec.Vec.len prog.modules).val := nge
        rw [vlen] at this; omega
      obtain ⟨p, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      rename_i pge
      have pge' : core.literals.val.length ≤ p.val := by
        have : ¬ p.val < (alloc.vec.Vec.len core.literals).val := pge
        rw [vlen] at this; omega
      obtain ⟨q, hq, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      rename_i qge
      have qge' : prog.modules.val.length ≤ q.val := by
        have : ¬ q.val < (alloc.vec.Vec.len prog.modules).val := qge
        rw [vlen] at this; omega
      exact ⟨⟨first_wide_module_ok hm mge', first_refused_function_ok hf fge', few,
        BeamcProofs.Sim.BeamToSsa.LiftFuncRows.first_unranged_module_ok hr rge'⟩,
        BeamcProofs.Sim.BeamToSsa.LiftFuncRows.first_repeated_atoms_module_ok ha age', t, ht, tge',
        w, hw, wge', n, hn, nge', p, hp, pge', q, hq, qge'⟩

/-- **`check_narrow` in the certified build**: every module narrow, the lifted program kept, at
most `u32::MAX` modules, and no module's atom table repeats a name. -/
theorem check_narrow_all {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    (h : ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ((∀ m ∈ prog.modules.val, NarrowModule m) ∧ KeptProgram core ∧
      prog.modules.val.length ≤ 2 ^ 32 - 1 ∧
      ∀ m ∈ prog.modules.val, BeamcProofs.Sim.BeamToSsa.LiftFuncRows.ModuleShape m) ∧
      ∀ m ∈ prog.modules.val, m.atoms.val.Nodup :=
  let ⟨a, b, _⟩ := check_narrow_ok' h
  ⟨a, b⟩

/-- **`check_narrow` in the certified build**: every module narrow, the lifted program kept, at
most `u32::MAX` modules. -/
theorem check_narrow_ok {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    (h : ssa.program.check_narrow prog core true = ok (.Ok ())) :
    (∀ m ∈ prog.modules.val, NarrowModule m) ∧ KeptProgram core ∧
      prog.modules.val.length ≤ 2 ^ 32 - 1 ∧
      ∀ m ∈ prog.modules.val, BeamcProofs.Sim.BeamToSsa.LiftFuncRows.ModuleShape m :=
  (check_narrow_all h).1

/-- **`U1` in the certified build**: every compiled module's atom names are distinct
(`check_narrow`, `first_repeated_atoms_module`). -/
theorem CompileSpec.atomsUnique {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, m.atoms.val.Nodup := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  exact (check_narrow_all h).2

/-- **`F0Only` (E1)**: in the certified build every instruction of every compiled module is an
admitted (`LiftHopGeneric.F0Only real` for a `real` with `real.beam = st.beam`). -/
theorem CompileSpec.f0Instr {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, Certified ins := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  intro m mem ins insMem
  exact narrow_instr_true ((check_narrow_ok h).1 m mem |>.1 ins insMem)

/-- **No `CallApply`, no caught `send` (E1)**: in the certified build the lifted program
keeps every function (`KeptProgram`). -/
theorem CompileSpec.kept {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    KeptProgram st.core := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  exact (check_narrow_ok h).2.1

/-- **`F0CodeFits` (E1, statement by Front C, for `ENTRY-LIFT-F0`'s width)**: in the certified
build every module has at most `u32::MAX` instructions — the body of `LiftHopF0.F0CodeFits real`
for a `real` with `real.beam = st.beam`. -/
theorem CompileSpec.codeFits {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, m.code.val.length ≤ U32.max := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  intro m mem
  exact ((check_narrow_ok h).1 m mem).2

/-- **`F0-FUNCTION` (E1, C3 12-13)**: in the certified build every function range of every
module, cut from its scan the way `build_module` cuts it, meets `RangeOk`. -/
theorem CompileSpec.functionRanges {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, BeamcProofs.Sim.BeamToSsa.LiftFuncRows.FunctionRanges m := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  exact fun m mem => ((check_narrow_ok h).2.2.2 m mem).1

/-- In the certified build there are at most `u32::MAX` modules. -/
theorem CompileSpec.modulesFit {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    st.beam.modules.val.length ≤ 2 ^ 32 - 1 := by
  have h := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at h
  exact (check_narrow_ok h).2.2.1

/-- **`constTyped` (E1, C3 12-13)**: in the certified build every `ConstSmall` of the lifted
program writes a `Term` value. -/
theorem CompileSpec.constTyped {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d n,
      BeamcCore.Opt.ssa.SsaInstr.ConstSmall d n ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term := by
  intro f fMem b bMem d n mem
  have r := kept_const_term ((CompileSpec.kept compiled f fMem b bMem).1 _ mem)
  rwa [deref_val] at r

/-- **`IMPORT-NO-APPLY-BIF` (E1, C3 12-13; statement agreed with G4-try)**: in the certified
build no block of the lifted program ends in a builtin tail call of `erlang:apply/2` or `/3`. -/
theorem CompileSpec.noApplyBif {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
      ¬ ((alloc.vec.Vec.deref st.core.atom_table).val[m.val]? = some "erlang" ∧
         (alloc.vec.Vec.deref st.core.atom_table).val[fn.val]? = some "apply" ∧
         (args.val.length = 2 ∨ args.val.length = 3)) :=
  fun f fMem b bMem => (CompileSpec.kept compiled f fMem b bMem).2.1

end BeamcProofs.Top.Narrow
