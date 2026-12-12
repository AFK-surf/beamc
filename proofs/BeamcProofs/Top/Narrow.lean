/-
The narrow certified build (C3 ruling 12-12, first closure): `compile_program` in the certified
mode runs `ssa::program::check_narrow` after lifting (`CompileSpec.narrow`). It refuses,
fail-closed, a program with
* a module with a literal table, or an instruction outside the allowlist
  (`CERTIFIED_OPCODES` = `LiftF0Rows.F0Opcodes`, a `move` from an F0 source into an x register);
* a fallback `apply` in the lifted program (`CallApply` / `TailCallApply`);
* a caught `send` (`CallBif erlang:'!'/2` with an exception edge, `RECV-SEND-CAUGHT`).

This file proves what an accepted run gives: every instruction of every compiled module is an
`F0Instr` (`CompileSpec.f0Instr`, which `F0Only real` is), every literal table is empty
(`CompileSpec.literalsTotal`, `DECODE-LIT-TOTAL` on the narrow scope), and the lifted program has
no fallback `apply` and no caught `send` (`CompileSpec.noApply`).
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Lift.AtomTable

namespace BeamcProofs.Top.Narrow

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Instr F0Src F0Opcodes)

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

theorem opcode_allowed_true {op : U16} (h : ssa.program.opcode_allowed op = ok true) :
    op.val ∈ F0Opcodes := by
  unfold ssa.program.opcode_allowed ssa.program.opcode_allowed_loop at h
  refine loop_success _ (fun s : Bool × Usize => (fun found _ => found = true → op.val ∈ F0Opcodes) s.1 s.2)
    (fun r => r = true → op.val ∈ F0Opcodes) ?_ ?_ _ _ (by simp) h rfl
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
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [F0Opcodes]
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
    BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg a := by
  cases a <;> simp_all [ssa.program.narrow_arg, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg]

theorem narrow_args_true {args : Slice beam.BeamArg} (h : ssa.program.narrow_args args = ok true) :
    ∀ a ∈ args.val, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg a := by
  unfold ssa.program.narrow_args ssa.program.narrow_args_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => (fun all k => all = true → ∀ j (hj : j < args.val.length), j < UScalar.val k →
      BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg args.val[j]) s.1 s.2)
    (fun r : Bool => r = true → ∀ j (hj : j < args.val.length),
      BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg args.val[j]) ?_ ?_ (true, 0#usize) _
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

/-- **One accepted instruction is an `F0Instr`.** -/
theorem narrow_instr_true {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    F0Instr ins := by
  unfold ssa.program.narrow_instr at h
  obtain ⟨allowed, ha, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases allowed
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨narrowArgs, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases narrowArgs
  · simp at h
  simp only [↓reduceIte] at h
  have args : ∀ a ∈ ins.args.val, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg a := by
    have := narrow_args_true hn
    have dv : (alloc.vec.Vec.deref ins.args).val = ins.args.val := by
      show (Slice.from ins.args.val ins.args.property).val = ins.args.val
      rw [Slice.from_val]
    rwa [dv] at this
  have member := opcode_allowed_true ha
  by_cases o78 : ins.opcode = 78#u16
  · simp only [o78, ↓reduceIte] at h
    by_cases two78 : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two78, ↓reduceIte] at h
      obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, e0⟩ := vec_index hba
      refine ⟨member, fun e => absurd (o78.symm.trans e) (by decide),
        fun e => absurd (o78.symm.trans e) (by decide), args, fun _ n i hargs => ?_⟩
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
        refine ⟨member, fun _ a arg => ?_, fun _ a b ab => ?_, args, no78⟩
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
    · exact ⟨member, fun e => absurd e o64, fun e => absurd e o64, args, no78⟩

/-! ### Every module -/

/-- What `first_wide_module` accepted of module `m`: an empty literal table and accepted
instructions. -/
def NarrowModule (m : beam.BeamModule) : Prop :=
  m.literals.val = [] ∧ ∀ ins ∈ m.code.val, ssa.program.narrow_instr ins = ok true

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
      obtain ⟨b2le, b2eq⟩ := inner_loop prog.modules i lt' _ b1 0#usize b2 b1le.1 hb2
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
        obtain ⟨b1v, code⟩ := b2eq b2v
        obtain ⟨bv, lits⟩ := b1le.2 b1v
        refine ⟨by omega, fun _ i2 hi2 lt2 => ?_⟩
        rcases Nat.lt_or_ge i2 i.val with lt3 | ge3
        · exact (inv bv) i2 hi2 lt3
        · have : i2 = i.val := by omega
          subst this
          refine ⟨lits, fun ins mem => ?_⟩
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

/-- An SSA instruction the narrow build does not refuse. -/
def Kept (core : ssa.SsaProgram) (ins : ssa.SsaInstr) : Prop :=
  ssa.program.refused_instr core ins = ok false

theorem kept_not_apply {core : ssa.SsaProgram} {ins : ssa.SsaInstr} (h : Kept core ins) :
    ∀ dst m f args exc, ins ≠ .CallApply dst m f args exc := by
  intro dst m f args exc e
  subst e
  simp [Kept, ssa.program.refused_instr] at h

/-- A block the narrow build does not refuse: no fallback-`apply` tail call, every instruction
kept, no direct tail call (so a tail call is a `TailCallBif`). -/
def KeptBlock (core : ssa.SsaProgram) (b : ssa.SsaBlock) : Prop :=
  (∀ m f args, b.term ≠ .TailCallApply m f args) ∧ (∀ ins ∈ b.instrs.val, Kept core ins) ∧
    ∀ c args, b.term ≠ .TailCallDirect c args

/-- A refusal found stays a refusal. -/
private theorem block_loop_true (core : ssa.SsaProgram) (v : alloc.vec.Vec ssa.SsaInstr)
    (k : Usize) (r : Bool) (run : ssa.program.refused_block_loop core v true k = ok r) :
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

private theorem block_loop (core : ssa.SsaProgram) (v : alloc.vec.Vec ssa.SsaInstr) :
    ∀ k r, ssa.program.refused_block_loop core v false k = ok r → r = false →
      ∀ j (hj : j < v.val.length), k.val ≤ j → Kept core v.val[j] := by
  intro k r run hr
  unfold ssa.program.refused_block_loop at run
  refine (loop_success _
    (fun s : Bool × Usize => (fun b i => b = false → ∀ j (hj : j < v.val.length), k.val ≤ j → j < UScalar.val i →
        Kept core v.val[j]) s.1 s.2)
    (fun r : Bool => r = false → ∀ j (hj : j < v.val.length), k.val ≤ j → Kept core v.val[j])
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

theorem refused_block_false {core : ssa.SsaProgram} {b : ssa.SsaBlock}
    (h : ssa.program.refused_block core b = ok false) : KeptBlock core b := by
  unfold ssa.program.refused_block at h
  obtain ⟨bad, hbad, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases bad
  · have nt : ∀ m f args, b.term ≠ .TailCallApply m f args := by
      intro m f args e
      rw [e] at hbad
      simp at hbad
    have nd : ∀ c args, b.term ≠ .TailCallDirect c args := by
      intro c args e
      rw [e] at hbad
      simp at hbad
    refine ⟨nt, fun ins mem => ?_, nd⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact block_loop core b.instrs 0#usize false h rfl j hj (by simp)
  · cases block_loop_true core b.instrs 0#usize false h

/-- **Every function of the lifted program is kept**: no fallback `apply` (instruction or tail
call), no caught `send`. -/
def KeptProgram (core : ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, KeptBlock core b

private theorem blocks_loop (core : ssa.SsaProgram) (blocks : alloc.vec.Vec ssa.SsaBlock) :
    ∀ r, ssa.program.first_refused_function_loop0_loop0 core.atom_table core.functions
        core.exports core.literals core.on_load core.records blocks false 0#usize = ok r →
      r = false → ∀ b ∈ blocks.val, KeptBlock core b := by
  intro r run hr
  unfold ssa.program.first_refused_function_loop0_loop0 at run
  have q := loop_success _
    (fun s : Bool × Usize => (fun f i => f = false → ∀ j (hj : j < blocks.val.length), j < UScalar.val i →
        KeptBlock core blocks.val[j]) s.1 s.2)
    (fun r : Bool => r = false → ∀ j (hj : j < blocks.val.length), KeptBlock core blocks.val[j])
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
        i' < UScalar.val i → ∀ b ∈ core.functions.val[i'].blocks.val, KeptBlock core b)) s.1 s.2)
    (fun r : Usize => r.val ≤ core.functions.val.length ∧ (r.val = core.functions.val.length →
      ∀ i' (hi : i' < core.functions.val.length), ∀ b ∈ core.functions.val[i'].blocks.val,
        KeptBlock core b)) ?_ ?_ (alloc.vec.Vec.len core.functions, 0#usize) _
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
        have kept := blocks_loop core _ false hfound rfl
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

/-- **`check_narrow` in the certified build**: every module narrow, the lifted program kept. -/
theorem check_narrow_ok {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    (h : ssa.program.check_narrow prog core true = ok (.Ok ())) :
    (∀ m ∈ prog.modules.val, NarrowModule m) ∧ KeptProgram core := by
  unfold ssa.program.check_narrow at h
  simp only [↓reduceIte] at h
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rename_i mge
    have mge' : prog.modules.val.length ≤ m.val := by
      have : ¬ m.val < (alloc.vec.Vec.len prog.modules).val := mge
      rw [vlen] at this; omega
    obtain ⟨f, hf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    · rename_i fge
      have fge' : core.functions.val.length ≤ f.val := by
        have : ¬ f.val < (alloc.vec.Vec.len core.functions).val := fge
        rw [vlen] at this; omega
      exact ⟨first_wide_module_ok hm mge', first_refused_function_ok hf fge'⟩

/-- **`F0Only` (E1)**: in the certified build every instruction of every compiled module is an
`F0Instr` (`LiftHopGeneric.F0Only real` for a `real` with `real.beam = st.beam`). -/
theorem CompileSpec.f0Instr {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, F0Instr ins := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  intro m mem ins insMem
  exact narrow_instr_true ((check_narrow_ok h).1 m mem |>.2 ins insMem)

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
  exact (check_narrow_ok h).2

/-- **`F0TailBifOnly` (E1, C3 ruling 12-12)**: in the certified build no block of the lifted
program ends in a direct or a fallback-`apply` tail call. The lift ends a `call_ext_only` block
with `finish_tail_call` on `call_target (import …)`, so every `call_ext_only` import resolved to
`Callee::Bif` (a `TailCallBif`). -/
theorem CompileSpec.tailBifOnly {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ f ∈ st.core.functions.val, ∀ b ∈ f.blocks.val,
      (∀ c args, b.term ≠ .TailCallDirect c args) ∧ ∀ m f args, b.term ≠ .TailCallApply m f args :=
  fun f fMem b bMem =>
    have kb : KeptBlock st.core b := CompileSpec.noApply compiled f fMem b bMem
    ⟨kb.2.2, kb.1⟩

end BeamcProofs.Top.Narrow
