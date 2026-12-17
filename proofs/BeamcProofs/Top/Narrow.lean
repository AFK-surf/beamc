/-
The narrow certified build (C3 ruling 12-12, first closure): `compile_program` in the certified
mode runs `ssa::program::check_narrow` after lifting (`CompileSpec.narrow`). It refuses,
fail-closed, a program with
* an instruction outside the allowlist
  (`CERTIFIED_OPCODES` ⊆ the admission table, `LiftAdmit.certified_sub_admitted`, a `move` from an F0 source into an x register);
* a fallback `apply` in the lifted program (`CallApply` / `TailCallApply`);
* a caught `send` (`CallBif erlang:'!'/2` with an exception edge, `RECV-SEND-CAUGHT`).

This file proves what an accepted run gives: every instruction of every compiled module is an
admitted (`CompileSpec.f0Instr`, which `F0Only real` is), and the lifted program has
no fallback `apply` and no caught `send` (`CompileSpec.noApply`).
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
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Src F0Atom F0Arg)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (Admitted admittedSpecs OpSpec opcodes_eq mem_label mem_funcInfo
  mem_intCodeEnd mem_call mem_callLast mem_callOnly mem_return mem_move mem_callExtOnly mem_line mem_testHeap mem_jump
  mem_test testOpcodes testShape specTest)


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
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [opcodes_eq]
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

theorem narrow_src_true {a : beam.BeamArg} (h : ssa.program.narrow_src a = ok true) : F0Src a := by
  cases a <;> simp_all [ssa.program.narrow_src, F0Src]

theorem narrow_arg_true {a : beam.BeamArg} (h : ssa.program.narrow_arg a = ok true) :
    F0Arg a := by
  cases a <;> simp_all [ssa.program.narrow_arg, F0Arg, F0Atom]

theorem narrow_args_true {args : Slice beam.BeamArg} (h : ssa.program.narrow_args args = ok true) :
    ∀ a ∈ args.val, F0Arg a := by
  unfold ssa.program.narrow_args ssa.program.narrow_args_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true → ∀ j (hj : j < args.val.length), j < UScalar.val k →
      F0Arg args.val[j]) s.1 s.2)
    (fun r : Bool => r = true → ∀ j (hj : j < args.val.length),
      F0Arg args.val[j]) ?_ ?_ (true, 0#usize) _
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

/-- What the narrow check establishes of one instruction, conjunct by conjunct (the operand
constraints of each admitted opcode, as `implication from the opcode`). -/
private def NarrowConj (ins : beam.BeamInstr) : Prop :=
  ins.opcode.val ∈ admittedSpecs.map OpSpec.opcode ∧ (ins.opcode = 64#u16 → ∀ a, ins.args.val[0]? = some a → F0Src a) ∧
    (ins.opcode = 64#u16 → ∀ a b, ins.args.val = [a, b] → ∃ r, b = .XReg r) ∧
    (∀ a ∈ ins.args.val, F0Arg a) ∧
    (ins.opcode = 78#u16 → ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] → n.val ≤ 255) ∧
    (ins.opcode = 6#u16 → ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) ∧
    (ins.opcode = 5#u16 →
      ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l, .Unsigned 0#u64] ∧ a.val ≤ 255) ∧
    (ins.opcode = 4#u16 → ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255)

/-- **The narrow check's conjuncts give each admitted opcode's shape** (the one case split over the
table outside its field theorems). -/
private theorem admitted_of_conj {ins : beam.BeamInstr} (h : NarrowConj ins)
    (jump : ins.opcode = 61#u16 → ∃ l : U32, ins.args.val = [.Label l])
    (tests : ins.opcode.val ∈ testOpcodes → testShape ins.opcode.val ins)
    (n59 : ¬ ins.opcode = 59#u16) (n60 : ¬ ins.opcode = 60#u16) : Admitted ins := by
  obtain ⟨member, src, dst, args, ext, callOnly, last, call⟩ := h
  have mem := member
  rw [opcodes_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  have test : ∀ o, ins.opcode.val = o → o ∈ testOpcodes → Admitted ins := fun o e m =>
    ⟨_, mem_test m, e, by rw [← e] at m ⊢; exact tests m, args⟩
  rcases mem with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e |
    e | e | e | e | e | e | e | e
  · exact ⟨_, mem_label, e, trivial, args⟩
  · exact ⟨_, mem_funcInfo, e, trivial, args⟩
  · exact ⟨_, mem_intCodeEnd, e, trivial, args⟩
  · exact ⟨_, mem_call, e, call (UScalar.eq_of_val_eq (by simp [e])), args⟩
  · exact ⟨_, mem_callLast, e, last (UScalar.eq_of_val_eq (by simp [e])), args⟩
  · exact ⟨_, mem_callOnly, e, callOnly (UScalar.eq_of_val_eq (by simp [e])), args⟩
  · exact ⟨_, mem_return, e, trivial, args⟩
  · have o : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simp [e])
    exact ⟨_, mem_move, e, ⟨src o, dst o⟩, args⟩
  · exact ⟨_, mem_callExtOnly, e, ext (UScalar.eq_of_val_eq (by simp [e])), args⟩
  · exact ⟨_, mem_line, e, trivial, args⟩
  · exact ⟨_, mem_testHeap, e, trivial, args⟩
  · exact ⟨_, mem_jump, e, jump (UScalar.eq_of_val_eq (by simp [e])), args⟩
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) n59
  · exact absurd (UScalar.eq_of_val_eq (by simp [e])) n60
  all_goals exact test _ e (by simp [testOpcodes])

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

private theorem list_one {α} {l : List α} {a : α} (len : l.length = 1) (h0 : l[0]? = some a) :
    l = [a] := by
  match l, len with
  | [x], _ => simp_all

/-- `test_opcode` accepts the tests the admission table lists. -/
private theorem test_opcode_of_mem {op : U16} (m : op.val ∈ testOpcodes) :
    ssa.program.test_opcode op = ok true := by
  simp only [testOpcodes, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m
  · obtain rfl : op = 39#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 40#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 41#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 42#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 43#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 44#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 45#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 46#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 47#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 49#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 50#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 51#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 53#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 55#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 77#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 114#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp
  · obtain rfl : op = 129#u16 := UScalar.eq_of_val_eq (by simpa using m)
    unfold ssa.program.test_opcode; simp

/-- `test_shape` accepts a fail label and one or more narrow sources. -/
private theorem test_shape_true {args : Slice beam.BeamArg} (h : ssa.program.test_shape args = ok true) :
    ∃ (l : U32) (rest : List beam.BeamArg), args.val = .Label l :: rest ∧ l.val ≠ 0 ∧ rest ≠ [] ∧
      ∀ a ∈ rest, F0Src a := by
  unfold ssa.program.test_shape at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  rename_i short
  obtain ⟨first, firstRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have long : 2 ≤ args.val.length := by
    first
      | scalar_tac
      | (have := (UScalar.lt_equiv _ _).not.mp short; simp [Slice.len] at this; omega)
  obtain ⟨_, firstEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ firstRun
  obtain ⟨lab, labRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  unfold ssa.program.test_shape_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => 1 ≤ k.val ∧ (all = true → lab = true ∧
      ∀ j (hj : j < args.val.length), 1 ≤ j → j < UScalar.val k → F0Src args.val[j])) s.1 s.2)
    (fun r : Bool => r = true → lab = true ∧ ∀ j (hj : j < args.val.length), 1 ≤ j → F0Src args.val[j])
    ?_ ?_ (lab, 1#usize) _ ⟨by simp, fun t => ⟨t, fun j _ h1 h2 => by simp at h2; omega⟩⟩ h rfl
  · obtain ⟨labTrue, q⟩ := q
    obtain ⟨label, rfl, nz⟩ : ∃ l, first = .Label l ∧ l.val ≠ 0 := by
      subst labTrue
      cases first <;> simp at labRun
      rename_i l
      refine ⟨l, rfl, fun z => ?_⟩
      have : l = 0#u32 := UScalar.eq_of_val_eq (by simp [z])
      simp [this] at labRun
    obtain ⟨tail, split⟩ : ∃ tail, args.val = .Label label :: tail := by
      cases e : args.val with
      | nil => simp [e] at long
      | cons x tail =>
        refine ⟨tail, ?_⟩
        have g : args.val[(0#usize).val]? = some (.Label label) := by
          rw [firstEq]; exact List.getElem?_eq_getElem _
        rw [e] at g
        have : x = .Label label := by simpa using g
        rw [this]
    refine ⟨label, tail, split, nz, ?_, fun a mem => ?_⟩
    · intro nil; rw [nil] at split; rw [split] at long; simp at long
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      have := q (j + 1) (by rw [split]; simp; omega) (by omega)
      simpa [split] using this
  · rintro ⟨all, k⟩ ⟨all', k'⟩ ⟨one, inv⟩ step
    try simp only at inv one ⊢
    try dsimp only at step
    unfold ssa.program.test_shape_loop.body at step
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
      refine ⟨by omega, fun t => ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
        cases Result.ok_injective hall1; cases t
      · simp only [↓reduceIte] at hall1
        cases Result.ok_injective hall1
        obtain ⟨labTrue, inv⟩ := inv t
        refine ⟨labTrue, fun j hj h1 h2 => ?_⟩
        rcases Nat.lt_or_ge j k.val with lt2 | ge
        · exact inv j hj h1 lt2
        · have : j = k.val := by omega
          subst this
          exact narrow_src_true hb
    · simp only [lt, ↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨all, k⟩ y ⟨one, inv⟩ step
    try simp only at inv one
    try dsimp only at step
    unfold ssa.program.test_shape_loop.body at step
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
      intro t
      obtain ⟨labTrue, inv⟩ := inv t
      exact ⟨labTrue, fun j hj h1 => inv j hj h1 (by omega)⟩

private theorem narrow_instr_conj {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true)
    (n59 : ¬ ins.opcode = 59#u16) (n60 : ¬ ins.opcode = 60#u16) : NarrowConj ins := by
  unfold ssa.program.narrow_instr at h
  rw [if_neg n59, if_neg n60] at h
  obtain ⟨allowed, ha, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases allowed
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨narrowArgs, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases narrowArgs
  · simp at h
  simp only [↓reduceIte] at h
  have args : ∀ a ∈ ins.args.val, F0Arg a := by
    have := narrow_args_true hn
    have dv : (alloc.vec.Vec.deref ins.args).val = ins.args.val := by
      show (Slice.from ins.args.val ins.args.property).val = ins.args.val
      rw [Slice.from_val]
    rwa [dv] at this
  have member := opcode_allowed_true ha
  by_cases o78 : ins.opcode = 78#u16
  · have noLocal : (ins.opcode = 6#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) ∧
        (ins.opcode = 5#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l, .Unsigned 0#u64] ∧ a.val ≤ 255) ∧
        (ins.opcode = 4#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) :=
      ⟨fun e => absurd (o78.symm.trans e) (by decide), fun e => absurd (o78.symm.trans e) (by decide),
        fun e => absurd (o78.symm.trans e) (by decide)⟩
    simp only [o78, ↓reduceIte] at h
    by_cases two78 : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two78, ↓reduceIte] at h
      obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, e0⟩ := vec_index hba
      refine ⟨member, fun e => absurd (o78.symm.trans e) (by decide),
        fun e => absurd (o78.symm.trans e) (by decide), args, fun _ n i hargs => ?_, noLocal⟩
      have g0 : ins.args.val[0]? = some ba := by rw [e0]; exact List.getElem?_eq_getElem hlt
      have eb : ba = .Unsigned n := by
        rw [hargs] at g0; exact (Option.some.inj g0).symm
      subst eb
      simpa using h
    · simp only [two78, ↓reduceIte] at h
      simp at h
  · simp only [o78, ↓reduceIte] at h
    have no78 : ins.opcode = 78#u16 → ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] →
        n.val ≤ 255 := fun e => absurd e o78
    by_cases o64 : ins.opcode = 64#u16
    · have noLocal : (ins.opcode = 6#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) ∧
          (ins.opcode = 5#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l, .Unsigned 0#u64] ∧ a.val ≤ 255) ∧
          (ins.opcode = 4#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) :=
        ⟨fun e => absurd (o64.symm.trans e) (by decide), fun e => absurd (o64.symm.trans e) (by decide),
          fun e => absurd (o64.symm.trans e) (by decide)⟩
      simp only [o64, ↓reduceIte] at h
      by_cases two : alloc.vec.Vec.len ins.args = 2#usize
      · simp only [two, ↓reduceIte] at h
        obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨s, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases s
        · simp at h
        simp only [↓reduceIte] at h
        obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨lt0, e0⟩ := vec_index h0
        obtain ⟨lt1, e1⟩ := vec_index h1
        refine ⟨member, fun _ a arg => ?_, fun _ a b ab => ?_, args, no78, noLocal⟩
        · have g0 : ins.args.val[0]? = some a0 := by
            rw [e0]; exact List.getElem?_eq_getElem lt0
          have : a = a0 := Option.some.inj (arg.symm.trans g0)
          subst this
          exact narrow_src_true hs
        · have g1 : ins.args.val[1]? = some a1 := by rw [e1]; exact List.getElem?_eq_getElem lt1
          have eb : a1 = b := by
            rw [ab] at g1; exact (Option.some.inj g1).symm
          subst eb
          cases a1 <;> first | exact ⟨_, rfl⟩ | simp at h
      · simp only [two, ↓reduceIte] at h
        simp at h
    · simp only [o64, ↓reduceIte] at h
      have base := fun (rest : (ins.opcode = 6#u16 → ∃ (a : U64) (l : U32),
            ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) ∧
          (ins.opcode = 5#u16 → ∃ (a : U64) (l : U32),
            ins.args.val = [.Unsigned a, .Label l, .Unsigned 0#u64] ∧ a.val ≤ 255) ∧
          (ins.opcode = 4#u16 → ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255)) =>
        (⟨member, fun e => absurd e o64, fun e => absurd e o64, args, no78, rest⟩ : NarrowConj ins)
      by_cases o4 : ins.opcode = 4#u16
      · simp only [o4, ↓reduceIte] at h
        have shape : ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255 := by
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
            exact ⟨n, l, list_two (vec_len_eq two) (vec_get h0) (vec_get h1), le⟩
          · simp only [two, ↓reduceIte] at h
            simp at h
        exact base ⟨fun e => absurd (o4.symm.trans e) (by decide),
          fun e => absurd (o4.symm.trans e) (by decide), fun _ => shape⟩
      · simp only [o4, ↓reduceIte] at h
        by_cases o6 : ins.opcode = 6#u16
        · simp only [o6, ↓reduceIte] at h
          have shape : ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255 := by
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
              exact ⟨n, l, list_two (vec_len_eq two) (vec_get h0) (vec_get h1), le⟩
            · simp only [two, ↓reduceIte] at h
              simp at h
          exact base ⟨fun _ => shape, fun e => absurd (o6.symm.trans e) (by decide),
            fun e => absurd e o4⟩
        · simp only [o6, ↓reduceIte] at h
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
              have zero : a2 = .Unsigned 0#u64 := by
                cases a2 <;> (try simp at h)
                case Unsigned i1 =>
                  first
                    | exact congrArg _ h
                    | (split at h <;> first | rfl | simp at h)
              subst zero
              exact base ⟨fun e => absurd e o6, fun _ =>
                ⟨n, l, list_three (vec_len_eq three) (vec_get h0) (vec_get h1) (vec_get h2), le⟩,
                fun e => absurd e o4⟩
            · simp only [three, ↓reduceIte] at h
              simp at h
          · exact base ⟨fun e => absurd e o6, fun e => absurd e o5, fun e => absurd e o4⟩

/-- A `jump` the narrow check accepts has one label operand (`LiftAdmit.jumpShape`). -/
private theorem narrow_instr_jump {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true)
    (o61 : ins.opcode = 61#u16) : ∃ l : U32, ins.args.val = [.Label l] := by
  have n78 : ¬ ins.opcode = 78#u16 := by rw [o61]; decide
  have n64 : ¬ ins.opcode = 64#u16 := by rw [o61]; decide
  have n4 : ¬ ins.opcode = 4#u16 := by rw [o61]; decide
  have n6 : ¬ ins.opcode = 6#u16 := by rw [o61]; decide
  have n5 : ¬ ins.opcode = 5#u16 := by rw [o61]; decide
  have n59 : ¬ ins.opcode = 59#u16 := by rw [o61]; decide
  have n60 : ¬ ins.opcode = 60#u16 := by rw [o61]; decide
  unfold ssa.program.narrow_instr at h
  rw [if_neg n59, if_neg n60] at h
  obtain ⟨allowed, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases allowed
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨narrowArgs, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases narrowArgs
  · simp at h
  simp only [↓reduceIte] at h
  rw [if_neg n78, if_neg n64, if_neg n4, if_neg n6, if_neg n5, if_pos o61] at h
  by_cases one : alloc.vec.Vec.len ins.args = 1#usize
  · rw [if_pos one] at h
    obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have lab : ∃ l, a0 = .Label l := by cases a0 <;> first | exact ⟨_, rfl⟩ | simp at h
    obtain ⟨l, rfl⟩ := lab
    exact ⟨l, list_one (vec_len_eq one) (vec_get h0)⟩
  · rw [if_neg one] at h
    simp at h

/-- A test the narrow check accepts has a fail label other than 0 and as many F0 sources as its
kind reads (`LiftAdmit.testShape`). -/
private theorem narrow_instr_tests {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true)
    (m : ins.opcode.val ∈ testOpcodes) : testShape ins.opcode.val ins := by
  have ne : ∀ c : U16, c.val ∉ testOpcodes → ¬ ins.opcode = c := by
    intro c out e
    exact out (e ▸ m)
  have n78 : ¬ ins.opcode = 78#u16 := ne _ (by simp [testOpcodes])
  have n64 : ¬ ins.opcode = 64#u16 := ne _ (by simp [testOpcodes])
  have n4 : ¬ ins.opcode = 4#u16 := ne _ (by simp [testOpcodes])
  have n6 : ¬ ins.opcode = 6#u16 := ne _ (by simp [testOpcodes])
  have n5 : ¬ ins.opcode = 5#u16 := ne _ (by simp [testOpcodes])
  have n61 : ¬ ins.opcode = 61#u16 := ne _ (by simp [testOpcodes])
  have n59 : ¬ ins.opcode = 59#u16 := ne _ (by simp [testOpcodes])
  have n60 : ¬ ins.opcode = 60#u16 := ne _ (by simp [testOpcodes])
  unfold ssa.program.narrow_instr at h
  rw [if_neg n59, if_neg n60] at h
  obtain ⟨allowed, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases allowed
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨narrowArgs, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases narrowArgs
  · simp at h
  simp only [↓reduceIte] at h
  rw [if_neg n78, if_neg n64, if_neg n4, if_neg n6, if_neg n5, if_neg n61] at h
  obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [test_opcode_of_mem m] at ht
  cases Result.ok_injective ht
  simp only [↓reduceIte] at h
  obtain ⟨width, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases len : alloc.vec.Vec.len ins.args = width
  · simp only [len, ↓reduceIte] at h
    obtain ⟨l, rest, split, nz, _, srcs⟩ := test_shape_true h
    have argsEq : ins.args.val = .Label l :: rest := by rw [← split, BeamcProofs.Ssa.deref_val]
    refine ⟨l, rest, argsEq, nz, ?_, srcs⟩
    have lenv : ins.args.val.length = width.val := by
      have := congrArg UScalar.val len
      simpa [alloc.vec.Vec.len] using this
    rw [argsEq, List.length_cons] at lenv
    by_cases small : ins.opcode ≤ 44#u16
    · simp only [small, ↓reduceIte] at hw
      cases Result.ok_injective hw
      have : ins.opcode.val ≤ 44 := by scalar_tac
      simp only [this, ↓reduceIte]
      simp at lenv; omega
    · simp only [small, ↓reduceIte] at hw
      cases Result.ok_injective hw
      have : ¬ ins.opcode.val ≤ 44 := by scalar_tac
      simp only [this, ↓reduceIte]
      simp at lenv; omega
  · simp only [len, ↓reduceIte] at h
    simp at h

/-! ### `select_val` (59) -/

private theorem shift59' : (1#u64 <<< 59#i32 : Result U64) = ok 576460752303423488#u64 := by rfl

private theorem nonzero_label_true {a : beam.BeamArg} (h : ssa.program.nonzero_label a = ok true) :
    ∃ g : U32, a = .Label g ∧ g.val ≠ 0 := by
  cases a with
  | Label l =>
    simp only [ssa.program.nonzero_label] at h
    have ne := Result.ok_injective h
    refine ⟨l, rfl, fun z => ?_⟩
    have : l = 0#u32 := UScalar.eq_of_val_eq (by simp [z])
    simp [this] at ne
  | _ => simp [ssa.program.nonzero_label] at h

private theorem switch_key_narrow_true {a : beam.BeamArg} (h : ssa.program.switch_key_narrow a = ok true) :
    BeamcProofs.Sim.BeamToSsa.LiftAdmit.SwitchKeyShape a := by
  cases a with
  | LiteralInt v =>
    simp only [ssa.program.switch_key_narrow] at h
    exact h
  | Atom _ => trivial
  | Unsigned n =>
    simp only [ssa.program.switch_key_narrow, shift59', bind_ok] at h
    have lt := Result.ok_injective h
    simp only [decide_eq_true_eq] at lt
    show n.val < 2 ^ 59
    have : (576460752303423488#u64 : U64).val = 2 ^ 59 := by decide
    scalar_tac
  | _ => simp [ssa.program.switch_key_narrow] at h

/-- The `select_val` loop accepts only when every entry is in a whole key/label pair, with a table
key and a nonzero label. -/
private theorem select_val_narrow_loop_true {entries : alloc.vec.Vec beam.BeamArg} {start : Bool}
    (h : ssa.program.select_val_narrow_loop entries start 0#usize = ok true) :
    start = true ∧
      (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → entries.val[m]? = some a →
        m + 1 < entries.val.length ∧ BeamcProofs.Sim.BeamToSsa.LiftAdmit.SwitchKeyShape a) ∧
      ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 1 → entries.val[m]? = some a → ∃ g : U32, a = .Label g ∧ g.val ≠ 0 := by
  unfold ssa.program.select_val_narrow_loop at h
  let Inv : Bool × Usize → Prop := fun st => st.2.val % 2 = 0 ∧ (st.1 = true → start = true ∧
    (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → m < st.2.val → entries.val[m]? = some a →
      m + 1 < entries.val.length ∧ BeamcProofs.Sim.BeamToSsa.LiftAdmit.SwitchKeyShape a) ∧
    ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 1 → m < st.2.val →
      entries.val[m]? = some a → ∃ g : U32, a = .Label g ∧ g.val ≠ 0)
  let Q : Bool → Prop := fun r => r = true → start = true ∧
    (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → entries.val[m]? = some a →
      m + 1 < entries.val.length ∧ BeamcProofs.Sim.BeamToSsa.LiftAdmit.SwitchKeyShape a) ∧
    ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 1 → entries.val[m]? = some a → ∃ g : U32, a = .Label g ∧ g.val ≠ 0
  have q := loop_success _ Inv Q ?_ ?_ (start, 0#usize) true
    ⟨by simp, fun t => ⟨t, fun m _ _ lt => by simp at lt, fun m _ _ lt => by simp at lt⟩⟩ h
  · exact q rfl
  · rintro ⟨ok1, k⟩ ⟨ok2, k2⟩ ⟨even, inv⟩ step
    simp only at even inv
    unfold ssa.program.select_val_narrow_loop.body at step
    dsimp only at step
    split at step
    · rename_i inside
      have inside' := vlt.mp inside
      obtain ⟨i, hi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have iv := succ_val hi
      obtain ⟨okNext, okRun, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have k1v : k1.val = k.val + 2 := by
        have e2 := UScalar.add_equiv k 2#usize
        rw [hk1] at e2
        simp at e2
        omega
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨by (try simp only); omega, fun t => ?_⟩
      split at okRun
      · rename_i pair
        have pair' := vlt.mp pair
        obtain ⟨key, keyRun, okRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp okRun
        have keyAt := vec_get keyRun
        obtain ⟨b, bRun, okRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp okRun
        cases b
        · simp at okRun; subst okRun; cases t
        · simp only [↓reduceIte] at okRun
          obtain ⟨lab, labRun, okRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp okRun
          have labAt := vec_get labRun
          obtain ⟨b1, b1Run, okRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp okRun
          cases b1
          · simp at okRun; subst okRun; cases t
          · simp only [↓reduceIte] at okRun
            cases Result.ok_injective okRun
            obtain ⟨st, keys, labels⟩ := inv t
            have keyOk := switch_key_narrow_true bRun
            have labOk := nonzero_label_true b1Run
            refine ⟨st, fun m a ev mlt at' => ?_, fun m a od mlt at' => ?_⟩
            · try simp only at mlt
              rcases Nat.lt_or_ge m k.val with lt2 | ge
              · exact keys m a ev lt2 at'
              · have : m = k.val := by omega
                subst this
                rw [keyAt] at at'
                cases at'; exact ⟨by omega, keyOk⟩
            · try simp only at mlt
              rcases Nat.lt_or_ge m k.val with lt2 | ge
              · exact labels m a od lt2 at'
              · have : m = k.val + 1 := by omega
                subst this
                rw [show k.val + 1 = i.val by omega, labAt] at at'
                cases at'; exact labOk
      · cases Result.ok_injective okRun; cases t
    · cases Result.ok_injective step
  · rintro ⟨ok1, k⟩ r ⟨even, inv⟩ step
    simp only at even inv
    unfold ssa.program.select_val_narrow_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i ge
      have ge' : ¬ (k.val < entries.val.length) := fun l => ge (vlt.mpr l)
      cases ControlFlow.done.inj (Result.ok_injective step)
      intro t
      obtain ⟨st, keys, labels⟩ := inv t
      refine ⟨st, fun m a ev at' => ?_, fun m a od at' => ?_⟩
      · have ml := (List.getElem?_eq_some_iff.mp at').1
        exact keys m a ev (by omega) at'
      · have ml := (List.getElem?_eq_some_iff.mp at').1
        exact labels m a od (by omega) at'

/-- **A `select_val` the narrow check accepts has `selectValShape`**, and its operands are F0
operands (an x register, a label, and a list of atomic keys and labels). -/
private theorem select_val_narrow_true {args : Slice beam.BeamArg}
    (h : ssa.program.select_val_narrow args = ok true) :
    ∃ (r f : U32) (l : alloc.vec.Vec beam.BeamArg), args.val = [.XReg r, .Label f, .List l] ∧
      f.val ≠ 0 ∧
      (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → l.val[m]? = some a →
        m + 1 < l.val.length ∧ BeamcProofs.Sim.BeamToSsa.LiftAdmit.SwitchKeyShape a) ∧
      ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 1 → l.val[m]? = some a → ∃ g : U32, a = .Label g ∧ g.val ≠ 0 := by
  unfold ssa.program.select_val_narrow at h
  by_cases three : args.len = 3#usize
  swap
  · simp [three] at h
  simp only [three, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  have len : args.val.length = 3 := by
    have := congrArg UScalar.val three
    simpa [Slice.len] using this
  obtain ⟨a0, a0Run, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨b, bRun, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  clear h1
  cases b
  · cases Result.ok_injective h2
  rw [if_pos rfl] at h2
  obtain ⟨a1, a1Run, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  clear h2
  obtain ⟨b1, b1Run, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
  clear h3
  cases b1
  · cases Result.ok_injective h4
  rw [if_pos rfl] at h4
  obtain ⟨f, rfl, fnz⟩ := nonzero_label_true b1Run
  obtain ⟨a2, a2Run, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  clear h4
  obtain ⟨l, rfl⟩ : ∃ l, a2 = .List l := by
    cases a2 <;> first | exact ⟨_, rfl⟩ | (cases Result.ok_injective h5)
  simp only at h5
  obtain ⟨_, keys, labels⟩ := select_val_narrow_loop_true h5
  obtain ⟨r, rfl⟩ : ∃ r, a0 = .XReg r := by
    cases a0 <;> first | exact ⟨_, rfl⟩ | (simp at bRun)
  refine ⟨r, f, l, ?_, fnz, keys, labels⟩
  obtain ⟨_, e0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run
  obtain ⟨_, e1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run
  obtain ⟨_, e2⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a2Run
  match hv : args.val, len with
  | [x, y, z], _ =>
    simp only [hv] at e0 e1 e2
    simp_all

/-- A `select_val` / `select_tuple_arity` the narrow check accepts is admitted under `spec`'s entry. -/
private theorem select_admitted {ins : beam.BeamInstr} {spec : OpSpec}
    (mem : spec ∈ admittedSpecs) (op : ins.opcode.val = spec.opcode)
    (sh : spec.shape ins = BeamcProofs.Sim.BeamToSsa.LiftAdmit.selectValShape ins)
    (h' : ssa.program.select_val_narrow (alloc.vec.Vec.deref ins.args) = ok true) : Admitted ins := by
  obtain ⟨r, f, l, args, fnz, keys, labels⟩ := select_val_narrow_true h'
  have argsEq : ins.args.val = [.XReg r, .Label f, .List l] := by
    rw [← args, BeamcProofs.Ssa.deref_val]
  refine ⟨spec, mem, op, by rw [sh]; exact ⟨r, f, l, argsEq, fnz, keys, labels⟩, ?_⟩
  intro a mem
  rw [argsEq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · trivial
  · trivial
  · intro b bm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem bm
    rcases Nat.mod_two_eq_zero_or_one j with ev | od
    · have key := (keys j _ ev (List.getElem?_eq_getElem hj)).2
      revert key; cases l.val[j] <;> simp [BeamcProofs.Sim.BeamToSsa.LiftAdmit.SwitchKeyShape, F0Atom]
    · obtain ⟨g, e, _⟩ := labels j _ od (List.getElem?_eq_getElem hj)
      rw [e]; trivial

/-- **One accepted instruction is admitted.** -/
theorem narrow_instr_true {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    Admitted ins := by
  by_cases o59 : ins.opcode = 59#u16
  · have h' := h
    unfold ssa.program.narrow_instr at h'
    rw [if_pos o59] at h'
    exact select_admitted BeamcProofs.Sim.BeamToSsa.LiftAdmit.mem_selectVal
      (by simp [o59, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specSelectVal]) rfl h'
  by_cases o60 : ins.opcode = 60#u16
  · have h' := h
    unfold ssa.program.narrow_instr at h'
    rw [if_neg o59, if_pos o60] at h'
    exact select_admitted BeamcProofs.Sim.BeamToSsa.LiftAdmit.mem_selectTupleArity
      (by simp [o60, BeamcProofs.Sim.BeamToSsa.LiftAdmit.specSelectTupleArity]) rfl h'
  exact admitted_of_conj (narrow_instr_conj h o59 o60) (narrow_instr_jump h) (narrow_instr_tests h) o59 o60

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

/-! ### No fallback `apply`, no caught `send` -/

/-- An SSA instruction the narrow build does not refuse, in a function with value types `vt`. -/
def Kept (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (ins : ssa.SsaInstr) : Prop :=
  ssa.program.refused_instr core vt ins = ok false

theorem kept_not_apply {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {ins : ssa.SsaInstr}
    (h : Kept core vt ins) : ∀ dst m f args exc, ins ≠ .CallApply dst m f args exc := by
  intro dst m f args exc e
  subst e
  simp [Kept, ssa.program.refused_instr] at h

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

/-- A kept guard primitive (no failure edge) writes one raw Boolean. -/
theorem kept_guard_bool {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {dsts args : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} (h : Kept core vt (.Prim dsts op args none)) :
    ∃ d, dsts.val = [d] ∧ vt.val[d.val]? = some .Bool := by
  unfold Kept ssa.program.refused_instr at h
  simp only [lift, bind_ok] at h
  by_cases one : alloc.vec.Vec.len dsts = 1#usize
  · simp only [one, ↓reduceIte] at h
    obtain ⟨d, hd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have single : dsts.val = [d] := list_one (vec_len_eq one) (vec_get hd)
    refine ⟨d, single, ?_⟩
    have cv : (UScalar.cast .Usize d).val = d.val := by
      have := d.hBounds
      rw [UScalar.cast_val_eq]
      rcases System.Platform.numBits_eq with bits | bits <;>
        simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq, bits] at * <;> omega
    split at h
    · rename_i lt
      have lt' : d.val < vt.val.length := by
        have h' : (UScalar.cast .Usize d).val < (Slice.len vt).val := lt
        rw [cv, Slice.len_val] at h'; exact h'
      rw [sidx_eq (by rw [cv]; exact lt'), bind_ok] at h
      rw [show vt.val[d.val]? = vt.val[(UScalar.cast .Usize d).val]? by rw [cv]]
      rw [List.getElem?_eq_getElem (by rw [cv]; exact lt')]
      split at h <;> simp_all
    · cases Result.ok_injective h
  · simp [one] at h

/-- A block that does not end in a builtin tail call of `erlang:apply/2` or `/3`
(`IMPORT-NO-APPLY-BIF`). -/
def NoApplyBif (core : ssa.SsaProgram) (b : ssa.SsaBlock) : Prop :=
  ∀ m fn args, b.term = .TailCallBif m fn args →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3))

/-- A block the narrow build does not refuse: no fallback-`apply` tail call, every instruction
kept, no `apply` builtin tail call. A direct tail call (`TailCallDirect`, an in-program callee,
across modules too) is kept. -/
def KeptBlock (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (b : ssa.SsaBlock) : Prop :=
  (∀ m f args, b.term ≠ .TailCallApply m f args) ∧ (∀ ins ∈ b.instrs.val, Kept core vt ins) ∧
    NoApplyBif core b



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

theorem refused_block_false {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {b : ssa.SsaBlock}
    (h : ssa.program.refused_block core vt b = ok false) : KeptBlock core vt b := by
  unfold ssa.program.refused_block at h
  obtain ⟨bad, hbad, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases bad
  · have nt : ∀ m f args, b.term ≠ .TailCallApply m f args := by
      intro m f args e
      rw [e] at hbad
      simp at hbad
    have na : NoApplyBif core b := by
      intro m fn args e
      rw [e] at hbad
      exact apply_bif_false hbad
    refine ⟨nt, fun ins mem => ?_, na⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact block_loop core vt b.instrs 0#usize false h rfl j hj (by simp)
  · cases block_loop_true core vt b.instrs 0#usize false h

/-- **Every function of the lifted program is kept**: no fallback `apply` (instruction or tail
call), no caught `send`. -/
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
          ∃ n, ssa.program.first_wide_literal_module prog = ok n ∧ prog.modules.val.length ≤ n.val := by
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
      exact ⟨⟨first_wide_module_ok hm mge', first_refused_function_ok hf fge', few,
        BeamcProofs.Sim.BeamToSsa.LiftFuncRows.first_unranged_module_ok hr rge'⟩,
        BeamcProofs.Sim.BeamToSsa.LiftFuncRows.first_repeated_atoms_module_ok ha age', t, ht, tge',
        w, hw, wge', n, hn, nge'⟩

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
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, m.atoms.val.Nodup := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  exact (check_narrow_all h).2

/-- **`F0Only` (E1)**: in the certified build every instruction of every compiled module is an
admitted (`LiftHopGeneric.F0Only real` for a `real` with `real.beam = st.beam`). -/
theorem CompileSpec.f0Instr {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, Admitted ins := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  intro m mem ins insMem
  exact narrow_instr_true ((check_narrow_ok h).1 m mem |>.1 ins insMem)

/-- **No fallback `apply`, no caught `send` (E1)**: in the certified build the lifted program
keeps every function (`KeptProgram`). -/
theorem CompileSpec.noApply {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    KeptProgram st.core := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  exact (check_narrow_ok h).2.1

/-- **No fallback-`apply` tail call** (E1; was `F0TailBifOnly`, C3 ruling 12-12, before the
narrow build kept in-program direct tail calls): in the certified build no block of the lifted
program ends in a fallback-`apply` tail call, so a `call_ext_only` import resolved to a builtin
(`TailCallBif`) or to a function of the program (`TailCallDirect`). -/
theorem CompileSpec.tailBifOnly {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ m f args, b.term ≠ .TailCallApply m f args :=
  fun f fMem b bMem => (CompileSpec.noApply compiled f fMem b bMem).1

/-- **`F0CodeFits` (E1, statement by Front C, for `ENTRY-LIFT-F0`'s width)**: in the certified
build every module has at most `u32::MAX` instructions — the body of `LiftHopF0.F0CodeFits real`
for a `real` with `real.beam = st.beam`. -/
theorem CompileSpec.codeFits {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, m.code.val.length ≤ U32.max := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  intro m mem
  exact ((check_narrow_ok h).1 m mem).2

/-- **`F0-FUNCTION` (E1, C3 12-13)**: in the certified build every function range of every
module, cut from its scan the way `build_module` cuts it, meets `RangeOk`. -/
theorem CompileSpec.functionRanges {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, BeamcProofs.Sim.BeamToSsa.LiftFuncRows.FunctionRanges m := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  exact fun m mem => ((check_narrow_ok h).2.2.2 m mem).1

/-- **`NO-ERLANG-MODULE` (E1, C3 12-13)**: in the certified build no module's module atom
(`atoms[0]`) is `erlang`. `NarrowFacts.noErlang_of_narrow` states it on the prepared modules. -/
theorem CompileSpec.noErlangModule {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, m.atoms.val[0]? ≠ some "erlang" := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  exact fun m mem => ((check_narrow_ok h).2.2.2 m mem).2.1

/-- In the certified build there are at most `u32::MAX` modules. -/
theorem CompileSpec.modulesFit {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    st.beam.modules.val.length ≤ 2 ^ 32 - 1 := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  exact (check_narrow_ok h).2.2.1

/-- **`constTyped` (E1, C3 12-13)**: in the certified build every `ConstSmall` of the lifted
program writes a `Term` value. -/
theorem CompileSpec.constTyped {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ d n,
      BeamcCore.Opt.ssa.SsaInstr.ConstSmall d n ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term := by
  intro f fMem b bMem d n mem
  have r := kept_const_term ((CompileSpec.noApply compiled f fMem b bMem).2.1 _ mem)
  rwa [deref_val] at r

/-- **`IMPORT-NO-APPLY-BIF` (E1, C3 12-13; statement agreed with G4-try)**: in the certified
build no block of the lifted program ends in a builtin tail call of `erlang:apply/2` or `/3`. -/
theorem CompileSpec.noApplyBif {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
      ¬ ((alloc.vec.Vec.deref st.core.atom_table).val[m.val]? = some "erlang" ∧
         (alloc.vec.Vec.deref st.core.atom_table).val[fn.val]? = some "apply" ∧
         (args.val.length = 2 ∨ args.val.length = 3)) :=
  fun f fMem b bMem => (CompileSpec.noApply compiled f fMem b bMem).2.2

end BeamcProofs.Top.Narrow
