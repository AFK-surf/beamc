/-
The narrow certified build (C3 ruling 12-12, first closure): `compile_program` in the certified
mode runs `ssa::program::check_narrow` after lifting (`CompileSpec.narrow`). It refuses,
fail-closed, a program with
* a module with a literal table, or an instruction outside the allowlist
  (`CERTIFIED_OPCODES` ⊆ the admission table, `LiftAdmit.certified_sub_admitted`, a `move` from an F0 source into an x register);
* a fallback `apply` in the lifted program (`CallApply` / `TailCallApply`);
* a caught `send` (`CallBif erlang:'!'/2` with an exception edge, `RECV-SEND-CAUGHT`).

This file proves what an accepted run gives: every instruction of every compiled module is an
admitted (`CompileSpec.f0Instr`, which `F0Only real` is), every literal table is empty
(`CompileSpec.literalsTotal`, `DECODE-LIT-TOTAL` on the narrow scope), and the lifted program has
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
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Src F0Arg)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (Admitted admittedSpecs OpSpec opcodes_eq mem_label mem_funcInfo
  mem_intCodeEnd mem_call mem_callLast mem_callOnly mem_return mem_move mem_callExtOnly mem_line mem_testHeap
  mem_testArity mem_test testOpcodes testShape testArityShape specTest specTestArity)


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

/-- An allowed opcode is F0 and, until the local-call switch adds them to `CERTIFIED_OPCODES`,
neither `call` (4), `call_last` (5) nor `call_only` (6). -/
theorem opcode_allowed_true_nonlocal {op : U16} (h : ssa.program.opcode_allowed op = ok true) :
    op.val ∈ admittedSpecs.map OpSpec.opcode ∧ op.val ≠ 4 ∧ op.val ≠ 5 ∧ op.val ≠ 6 := by
  unfold ssa.program.opcode_allowed ssa.program.opcode_allowed_loop at h
  refine loop_success _ (fun s : Bool × Usize => (fun found _ => found = true → op.val ∈ admittedSpecs.map OpSpec.opcode ∧ op.val ≠ 4 ∧ op.val ≠ 5 ∧ op.val ≠ 6) s.1 s.2)
    (fun r => r = true → op.val ∈ admittedSpecs.map OpSpec.opcode ∧ op.val ≠ 4 ∧ op.val ≠ 5 ∧ op.val ≠ 6) ?_ ?_ _ _ (by simp) h rfl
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
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [opcodes_eq]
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

theorem opcode_allowed_true {op : U16} (h : ssa.program.opcode_allowed op = ok true) :
    op.val ∈ admittedSpecs.map OpSpec.opcode :=
  (opcode_allowed_true_nonlocal h).1

theorem narrow_src_true {a : beam.BeamArg} (h : ssa.program.narrow_src a = ok true) : F0Src a := by
  cases a <;> simp_all [ssa.program.narrow_src, F0Src]

theorem narrow_arg_true {a : beam.BeamArg} (h : ssa.program.narrow_arg a = ok true) :
    F0Arg a := by
  cases a <;> simp_all [ssa.program.narrow_arg, F0Arg]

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
    (ins.opcode = 4#u16 → ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) ∧
    (ins.opcode = 58#u16 → testArityShape ins) ∧ (ins.opcode.val ∈ testOpcodes → testShape ins)

/-- **The narrow check's conjuncts give each admitted opcode's shape** (the one case split over the
table outside its field theorems). -/
private theorem admitted_of_conj {ins : beam.BeamInstr} (h : NarrowConj ins) : Admitted ins := by
  obtain ⟨member, src, dst, args, ext, callOnly, last, call, arity, tests⟩ := h
  have opc : ∀ n : Nat, ins.opcode.val = n → n < 2 ^ 16 → ins.opcode = UScalar.ofNat n := by
    intro n e _
    exact UScalar.eq_of_val_eq (by simp [e]; omega)
  have shape : ∀ s ∈ admittedSpecs, s.opcode = ins.opcode.val → s.shape ins :=
    LiftAdmit.forall_spec (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun e => call (UScalar.eq_of_val_eq (by simp [LiftAdmit.specCall] at e; simp [← e])))
      (fun e => last (UScalar.eq_of_val_eq (by simp [LiftAdmit.specCallLast] at e; simp [← e])))
      (fun e => callOnly (UScalar.eq_of_val_eq (by simp [LiftAdmit.specCallOnly] at e; simp [← e])))
      (fun _ => trivial)
      (fun e => have o : ins.opcode = 64#u16 :=
          UScalar.eq_of_val_eq (by simp [LiftAdmit.specMove] at e; simp [← e])
        ⟨src o, dst o⟩)
      (fun e => ext (UScalar.eq_of_val_eq (by simp [LiftAdmit.specCallExtOnly] at e; simp [← e])))
      (fun _ => trivial) (fun _ => trivial)
      (fun e => arity (UScalar.eq_of_val_eq (by simp [specTestArity] at e; simp [← e])))
      (fun o m e => tests (by simp only [specTest] at e; rw [← e]; exact m))
  obtain ⟨s, smem, sop⟩ := List.mem_map.mp member
  exact ⟨s, smem, sop.symm, shape s smem sop, args⟩

/-- `test_opcode` accepts the tests the admission table lists. -/
private theorem test_opcode_of_mem {op : U16} (m : op.val ∈ testOpcodes) :
    ssa.program.test_opcode op = ok true := by
  simp only [testOpcodes, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m
  all_goals
    obtain rfl : op = UScalar.ofNat (op.val) := UScalar.eq_of_val_eq (by simp)
    simp only [m]
    decide

/-- `test_shape` accepts a fail label and one or more narrow sources. -/
private theorem test_shape_true {args : Slice beam.BeamArg} (h : ssa.program.test_shape args = ok true) :
    ∃ (l : U32) (rest : List beam.BeamArg), args.val = .Label l :: rest ∧ rest ≠ [] ∧
      ∀ a ∈ rest, F0Src a := by
  unfold ssa.program.test_shape at h
  by_cases short : Slice.len args < 2#usize
  · simp [short] at h
  simp only [short, ↓reduceIte] at h
  obtain ⟨first, firstRun, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have long : 2 ≤ args.val.length := by
    have := slt.not.mp short
    simp only [Slice.len] at this
    scalar_tac
  obtain ⟨_, firstEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ firstRun
  obtain ⟨label, rfl⟩ : ∃ l, first = .Label l := by
    cases first <;> first | exact ⟨_, rfl⟩ | simp at h
  simp only [↓reduceIte] at h
  unfold ssa.program.test_shape_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => 1 ≤ k.val ∧ (all = true → ∀ j (hj : j < args.val.length),
      1 ≤ j → j < UScalar.val k → F0Src args.val[j])) s.1 s.2)
    (fun r : Bool => r = true → ∀ j (hj : j < args.val.length), 1 ≤ j → F0Src args.val[j]) ?_ ?_
    (true, 1#usize) _ ⟨by simp, fun _ j _ h1 h2 => by simp at h2; omega⟩ h rfl
  · obtain ⟨tail, split⟩ : ∃ tail, args.val = .Label label :: tail := by
      cases e : args.val with
      | nil => simp [e] at long
      | cons x tail =>
        refine ⟨tail, ?_⟩
        have : args.val[0]'(by omega) = x := by simp [e]
        rw [← firstEq] at this
        rw [this]
    refine ⟨label, tail, split, ?_, fun a mem => ?_⟩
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
      refine ⟨by omega, fun t j hj h1 h2 => ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hall1
        cases Result.ok_injective hall1; cases t
      · simp only [↓reduceIte] at hall1
        cases Result.ok_injective hall1
        rcases Nat.lt_or_ge j k.val with lt2 | ge
        · exact inv t j hj h1 lt2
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
      intro t j hj h1
      exact inv t j hj h1 (by omega)

private theorem narrow_instr_conj {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    NarrowConj ins := by
  unfold ssa.program.narrow_instr at h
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
  obtain ⟨member, no4, no5, no6⟩ := opcode_allowed_true_nonlocal ha
  have noLocal : (ins.opcode = 6#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) ∧
      (ins.opcode = 5#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l, .Unsigned 0#u64] ∧ a.val ≤ 255) ∧
      (ins.opcode = 4#u16 → ∃ a l, ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255) :=
    ⟨fun e => absurd (by rw [e]; rfl) no6, fun e => absurd (by rw [e]; rfl) no5,
      fun e => absurd (by rw [e]; rfl) no4⟩
  by_cases o78 : ins.opcode = 78#u16
  · simp only [o78, ↓reduceIte] at h
    by_cases two78 : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two78, ↓reduceIte] at h
      obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, e0⟩ := vec_index hba
      refine ⟨member, fun e => absurd (o78.symm.trans e) (by decide),
        fun e => absurd (o78.symm.trans e) (by decide), args, fun _ n i hargs => ?_, noLocal.1, noLocal.2.1,
        noLocal.2.2, fun e => absurd (o78.symm.trans e) (by decide),
        fun m => by rw [o78] at m; simp [testOpcodes] at m⟩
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
    · simp only [o64, ↓reduceIte] at h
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
        refine ⟨member, fun _ a arg => ?_, fun _ a b ab => ?_, args, no78, noLocal.1, noLocal.2.1, noLocal.2.2,
          fun e => absurd (o64.symm.trans e) (by decide), fun m => by rw [o64] at m; simp [testOpcodes] at m⟩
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
      by_cases o58 : ins.opcode = 58#u16
      · simp only [o58, ↓reduceIte] at h
        by_cases three : alloc.vec.Vec.len ins.args = 3#usize
        · simp only [three, ↓reduceIte] at h
          obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨isLabel, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨l, rfl⟩ : ∃ l, a0 = .Label l := by
            cases a0 <;> first | exact ⟨_, rfl⟩ | (cases Result.ok_injective hl; simp at h)
          cases Result.ok_injective hl
          simp only [↓reduceIte] at h
          obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨s1, hs1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases s1
          · simp at h
          simp only [↓reduceIte] at h
          obtain ⟨a2, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨n, rfl⟩ : ∃ n, a2 = .Unsigned n := by
            cases a2 <;> first | exact ⟨_, rfl⟩ | simp at h
          obtain ⟨lt0, e0⟩ := vec_index h0
          obtain ⟨lt1, e1⟩ := vec_index h1
          obtain ⟨lt2, e2⟩ := vec_index h2
          have len3 : ins.args.val.length = 3 := by
            have := congrArg UScalar.val three
            simpa [alloc.vec.Vec.len] using this
          have shape : ins.args.val = [.Label l, a1, .Unsigned n] := by
            apply List.ext_getElem (by simp [len3])
            intro j hj _
            have : j < 3 := by omega
            interval_cases j
            · simp [← e0]
            · simp [← e1]
            · simp [← e2]
          refine ⟨member, fun e => absurd (o58.symm.trans e) (by decide),
            fun e => absurd (o58.symm.trans e) (by decide), args, no78, noLocal.1, noLocal.2.1, noLocal.2.2,
            fun _ => ⟨l, a1, n, shape, narrow_src_true hs1⟩,
            fun m => by rw [o58] at m; simp [testOpcodes] at m⟩
        · simp only [three, ↓reduceIte] at h
          simp at h
      · simp only [o58, ↓reduceIte] at h
        obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have tests : ins.opcode.val ∈ testOpcodes → testShape ins := by
          intro m
          rw [test_opcode_of_mem m] at ht
          cases Result.ok_injective ht
          simp only [↓reduceIte] at h
          obtain ⟨l, rest, split, nonempty, srcs⟩ := test_shape_true h
          refine ⟨l, rest, ?_, nonempty, srcs⟩
          rw [← split, BeamcProofs.Ssa.deref_val]
        exact ⟨member, fun e => absurd e o64, fun e => absurd e o64, args, no78, noLocal.1, noLocal.2.1,
          noLocal.2.2, fun e => absurd e o58, tests⟩

/-- **One accepted instruction is admitted.** -/
theorem narrow_instr_true {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    Admitted ins :=
  admitted_of_conj (narrow_instr_conj h)

/-! ### No fallthrough into a label -/

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

theorem deref_val' {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := deref_val v

/-! ### Every module -/

/-- What `first_wide_module` accepted of module `m`: an empty literal table, accepted
instructions, at most `u32::MAX` instructions. -/
def NarrowModule (m : beam.BeamModule) : Prop :=
  m.literals.val = [] ∧ (∀ ins ∈ m.code.val, ssa.program.narrow_instr ins = ok true) ∧
    m.code.val.length ≤ U32.max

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
      obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨bound, hbound, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨bf, hbf, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have b1le : b1.val ≤ prog.modules.val.length ∧
          (b1.val = prog.modules.val.length → b.val = prog.modules.val.length ∧
            prog.modules.val[i.val].literals.val = []) := by
        by_cases nz : alloc.vec.Vec.len prog.modules.val[i.val].literals != 0#usize
        · simp only [nz, ↓reduceIte] at hb1
          cases Result.ok_injective hb1
          exact ⟨by omega, fun e => absurd e (by omega)⟩
        · simp only [nz, ↓reduceIte, Bool.false_eq_true] at hb1
          cases Result.ok_injective hb1
          refine ⟨hb, fun e => ⟨e, ?_⟩⟩
          have z : (alloc.vec.Vec.len prog.modules.val[i.val].literals).val = 0 := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at nz
            rw [nz]; rfl
          rw [vlen] at z
          exact List.eq_nil_of_length_eq_zero z
      have bfle : bf.val ≤ prog.modules.val.length ∧ (bf.val = prog.modules.val.length →
          b1.val = prog.modules.val.length ∧ prog.modules.val[i.val].code.val.length ≤ U32.max) :=
        fits_step lt' b1le.1 hbound hbf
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
        obtain ⟨b1v, fits⟩ := bfle.2 bfv
        obtain ⟨bv, lits⟩ := b1le.2 b1v
        refine ⟨by omega, fun _ i2 hi2 lt2 => ?_⟩
        rcases Nat.lt_or_ge i2 i.val with lt3 | ge3
        · exact (inv bv) i2 hi2 lt3
        · have : i2 = i.val := by omega
          subst this
          refine ⟨lits, fun ins mem => ?_, fits⟩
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
    obtain ⟨lt0, e0⟩ := vec_index hd
    have len1 : dsts.val.length = 1 := by
      have := congrArg UScalar.val one
      simpa [alloc.vec.Vec.len] using this
    have single : dsts.val = [d] := by
      cases e : dsts.val with
      | nil => simp [e] at len1
      | cons x tail =>
        have : tail = [] := by rw [e] at len1; simpa using len1
        subst this
        simp only [e, List.getElem_cons_zero] at e0
        rw [e0]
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
        rw [cv] at h'; simpa [Slice.len] using h'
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
  exact narrow_instr_true ((check_narrow_ok h).1 m mem |>.2.1 ins insMem)

/-- **`DECODE-LIT-TOTAL` on the narrow scope**: in the certified build every literal table is
empty, so every literal of every module converts. -/
theorem CompileSpec.literalsTotal {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st)
    (link : Frontend.Linkage) :
    ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  intro m mem values hv v vm
  have empty := ((check_narrow_ok h).1 m mem).1
  rw [empty] at hv
  simp [Frontend.literalValues] at hv
  subst hv
  simp at vm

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
  exact ((check_narrow_ok h).1 m mem).2.2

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
