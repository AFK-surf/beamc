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

private theorem vlen {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

private theorem succ_val {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 :=
  BeamcProofs.Lift.AtomTable.add_one_val h

/-! ### The allowlist -/

theorem opcode_allowed_true {op : U16} (h : ssa.program.opcode_allowed op = ok true) :
    op.val ∈ F0Opcodes := by
  unfold ssa.program.opcode_allowed ssa.program.opcode_allowed_loop at h
  refine loop_success _ (fun s : Bool × Usize => s.1 = true → op.val ∈ F0Opcodes)
    (fun r => r = true → op.val ∈ F0Opcodes) ?_ ?_ _ _ (by simp) h rfl
  · rintro ⟨found, k⟩ ⟨found', k'⟩ inv step
    simp only [ssa.program.opcode_allowed_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨found1, hf, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨k1, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro now
      split at hf
      · rename_i same
        subst same
        have mem : x ∈ ssa.program.CERTIFIED_OPCODES.val := by
          unfold Array.index_usize at hx
          split at hx
          · cases hx
          · rename_i y hy
            have := Result.ok_injective hx
            subst this
            exact List.mem_of_getElem? hy
        simp [ssa.program.CERTIFIED_OPCODES, Array.make] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [F0Opcodes]
      · cases Result.ok_injective hf
        exact inv now
    · cases step
  · rintro ⟨found, k⟩ r inv step
    simp only [ssa.program.opcode_allowed_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact inv

theorem narrow_src_true {a : beam.BeamArg} (h : ssa.program.narrow_src a = ok true) : F0Src a := by
  cases a <;> simp_all [ssa.program.narrow_src, F0Src]

theorem narrow_arg_true {a : beam.BeamArg} (h : ssa.program.narrow_arg a = ok true) :
    BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg a := by
  cases a <;> simp_all [ssa.program.narrow_arg, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg]

private theorem slice_index {α} {s : Slice α} {i : Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  have e : s[i.val]? = s.val[i.val]? := rfl
  rw [e] at h
  rcases hx : s.val[i.val]? with _ | y
  · rw [hx] at h; simp at h
  · rw [hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem narrow_args_true {args : Slice beam.BeamArg} (h : ssa.program.narrow_args args = ok true) :
    ∀ a ∈ args.val, BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg a := by
  unfold ssa.program.narrow_args ssa.program.narrow_args_loop at h
  have q := loop_success _
    (fun s : Bool × Usize => s.1 = true → ∀ j (hj : j < args.val.length), j < s.2.val →
      BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg args.val[j])
    (fun r : Bool => r = true → ∀ j (hj : j < args.val.length),
      BeamcProofs.Sim.BeamToSsa.LiftF0Rows.F0Arg args.val[j]) ?_ ?_ _ _
    (fun _ j _ h2 => absurd h2 (by simp)) h rfl
  · intro a mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact q j hj
  · rintro ⟨all, k⟩ ⟨all', k'⟩ inv step
    simp only [ssa.program.narrow_args_loop.body] at step
    split at step
    · rename_i lt
      have lt' : k.val < args.val.length := by
        have := lt; simp [Slice.len] at this ⊢; omega
      obtain ⟨ba, hba, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, rfl⟩ := slice_index hba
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
    · cases step
  · rintro ⟨all, k⟩ y inv step
    simp only [ssa.program.narrow_args_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases step
    · rename_i ge
      have ge' : args.val.length ≤ k.val := by
        have := ge; simp [Slice.len] at this ⊢; omega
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
  · rw [if_pos o78] at h
    obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, e0⟩ := vec_index hba
    refine ⟨member, fun e => absurd (o78.symm.trans e) (by decide),
      fun e => absurd (o78.symm.trans e) (by decide), args, fun _ n i hargs => ?_⟩
    have : ba = .Unsigned n := by rw [e0]; simp [hargs]
    subst this
    simpa using h
  · rw [if_neg o78] at h
    have no78 : ins.opcode = 78#u16 → ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] →
        n.val ≤ 255 := fun e => absurd e o78
    by_cases o64 : ins.opcode = 64#u16
    · rw [if_pos o64] at h
      split at h
      · obtain ⟨a0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨s, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases s
        · simp at h
        simp only [↓reduceIte] at h
        obtain ⟨a1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, e0⟩ := vec_index h0
        obtain ⟨_, e1⟩ := vec_index h1
        refine ⟨member, fun _ a arg => ?_, fun _ a b ab => ?_, args, no78⟩
        · have : a = a0 := by
            rw [e0] at *; simpa [List.getElem?_eq_getElem] using arg.symm
          subst this
          exact narrow_src_true hs
        · have : b = a1 := by subst e1; simp [ab]
          subst this
          cases b <;> simp_all
      · simp at h
    · exact ⟨member, fun e => absurd e o64, fun e => absurd e o64, args, no78⟩

/-! ### Every module -/

/-- What `first_wide_module` accepted of module `m`: an empty literal table and accepted
instructions. -/
def Narrow (m : beam.BeamModule) : Prop :=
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
    (fun s : Usize × Usize => s.1.val ≤ v.val.length ∧ (s.1.val = v.val.length →
      bad.val = v.val.length ∧ ∀ j' (hj : j' < code.val.length), j.val ≤ j' → j' < s.2.val →
        ssa.program.narrow_instr code.val[j'] = ok true))
    (fun r : Usize => r.val ≤ v.val.length ∧ (r.val = v.val.length → bad.val = v.val.length ∧
        ∀ j' (hj : j' < code.val.length), j.val ≤ j' →
          ssa.program.narrow_instr code.val[j'] = ok true)) ?_ ?_ _ _
    ⟨hbad, fun e => ⟨e, fun j' _ h1 h2 => absurd h2 (by omega)⟩⟩ run
  · rintro ⟨b, k⟩ ⟨b', k'⟩ ⟨hb, inv⟩ step
    simp only [ssa.program.first_wide_module_loop0_loop0.body] at step
    split at step
    · rename_i same
      have same' : b.val = v.val.length := by rw [← vlen]; exact congrArg UScalar.val same
      split at step
      · rename_i lt
        have lt' : k.val < code.val.length := by rw [← vlen]; exact lt
        obtain ⟨ins, hins, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, rfl⟩ := vec_index hins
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
      · cases step
    · cases step
  · rintro ⟨b, k⟩ y ⟨hb, inv⟩ step
    simp only [ssa.program.first_wide_module_loop0_loop0.body] at step
    split at step
    · rename_i same
      split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨ok1, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases ok1
        · simp only [Bool.false_eq_true, ↓reduceIte] at step; cases step
        · simp only [↓reduceIte] at step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases step
      · rename_i ge
        have ge' : code.val.length ≤ k.val := by
          have : ¬ k.val < (alloc.vec.Vec.len code).val := ge
          rw [vlen] at this; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        exact ⟨hb, fun e => ⟨(inv e).1, fun j' hj h1 => (inv e).2 j' hj h1 (by omega)⟩⟩
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      rename_i ne
      refine ⟨hb, fun e => absurd ?_ ne⟩
      apply UScalar.eq_of_val_eq; rw [vlen]; exact e

theorem first_wide_module_ok {prog : beam.BeamProgram} {r : Usize}
    (h : ssa.program.first_wide_module prog = ok r) (ge : prog.modules.val.length ≤ r.val) :
    ∀ m ∈ prog.modules.val, Narrow m := by
  unfold ssa.program.first_wide_module ssa.program.first_wide_module_loop0 at h
  have done := loop_success _
    (fun s : Usize × Usize => s.1.val ≤ prog.modules.val.length ∧
      (s.1.val = prog.modules.val.length → ∀ i' (hi : i' < prog.modules.val.length), i' < s.2.val →
        Narrow prog.modules.val[i']))
    (fun r : Usize => r.val ≤ prog.modules.val.length ∧ (r.val = prog.modules.val.length →
      ∀ i' (hi : i' < prog.modules.val.length), Narrow prog.modules.val[i'])) ?_ ?_ _ _
    ⟨by rw [vlen], fun _ i' _ h2 => absurd h2 (by simp)⟩ h
  · intro m mem
    obtain ⟨i', hi, rfl⟩ := List.getElem_of_mem mem
    exact (done.2 (by have := done.1; omega)) i' hi
  · rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨hb, inv⟩ step
    simp only [ssa.program.first_wide_module_loop0.body] at step
    split at step
    · rename_i lt
      have lt' : i.val < prog.modules.val.length := by rw [← vlen]; exact lt
      obtain ⟨bm, hbm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, rfl⟩ := vec_index hbm
      obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have b1le : b1.val ≤ prog.modules.val.length ∧
          (b1.val = prog.modules.val.length → b.val = prog.modules.val.length ∧
            prog.modules.val[i.val].literals.val = []) := by
        split at hb1
        · cases Result.ok_injective hb1; exact ⟨by omega, fun e => absurd e (by omega)⟩
        · rename_i empty
          cases Result.ok_injective hb1
          refine ⟨hb, fun e => ⟨e, ?_⟩⟩
          have : (alloc.vec.Vec.len prog.modules.val[i.val].literals).val = 0 := by
            have := empty; simp_all
          rw [vlen] at this
          exact List.eq_nil_of_length_eq_zero this
      obtain ⟨b2le, b2eq⟩ := inner_loop prog.modules i lt' _ b1 0#usize b2 b1le.1 hb2
      split at step
      · have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rename_i small
        have : b2.val < prog.modules.val.length := by rw [← vlen]; exact small
        exact ⟨by omega, fun e => absurd e (by omega)⟩
      · rename_i big
        have b2v : b2.val = prog.modules.val.length := by
          have : ¬ b2.val < (alloc.vec.Vec.len prog.modules).val := big
          rw [vlen] at this; omega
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
    · cases step
  · rintro ⟨b, i⟩ y ⟨hb, inv⟩ step
    simp only [ssa.program.first_wide_module_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      split at step
      · cases step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases step
    · rename_i ge
      have ge' : prog.modules.val.length ≤ i.val := by
        have : ¬ i.val < (alloc.vec.Vec.len prog.modules).val := ge
        rw [vlen] at this; omega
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

private theorem block_loop (core : ssa.SsaProgram) (v : alloc.vec.Vec ssa.SsaInstr) :
    ∀ k r, ssa.program.refused_block_loop core v false k = ok r → r = false →
      ∀ j (hj : j < v.val.length), k.val ≤ j → Kept core v.val[j] := by
  intro k r run hr
  unfold ssa.program.refused_block_loop at run
  have q := loop_success _
    (fun s : Bool × Usize => s.1 = false → True)
    (fun r : Bool => True) (fun _ _ _ _ => fun _ => trivial) (fun _ _ _ _ => trivial) _ _
    (fun _ => trivial) run
  clear q
  refine (loop_success _
    (fun s : Bool × Usize => (s.1 = false → ∀ j (hj : j < v.val.length), k.val ≤ j → j < s.2.val →
        Kept core v.val[j]) ∧ (s.1 = true → True))
    (fun r : Bool => r = false → ∀ j (hj : j < v.val.length), k.val ≤ j → Kept core v.val[j])
    ?_ ?_ _ _ ⟨fun _ j _ h1 h2 => absurd h2 (by omega), fun _ => trivial⟩ run) hr
  · rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨inv, _⟩ step
    simp only [ssa.program.refused_block_loop.body] at step
    split at step
    · cases step
    · rename_i nb
      split at step
      · rename_i lt
        have lt' : i.val < v.val.length := by rw [← vlen]; exact lt
        obtain ⟨si, hsi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, rfl⟩ := vec_index hsi
        obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        have bf : b = false := by simpa using nb
        refine ⟨fun e j hj h1 h2 => ?_, fun _ => trivial⟩
        rcases Nat.lt_or_ge j i.val with lt2 | ge
        · exact inv bf j hj h1 lt2
        · have : j = i.val := by omega
          subst this
          rw [e] at hb1
          exact hb1
      · cases step
  · rintro ⟨b, i⟩ y ⟨inv, _⟩ step
    simp only [ssa.program.refused_block_loop.body] at step
    split at step
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro f; rename_i t; simp_all
    · split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases step
      · rename_i ge
        have ge' : v.val.length ≤ i.val := by
          have : ¬ i.val < (alloc.vec.Vec.len v).val := ge
          rw [vlen] at this; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        intro f j hj h1
        exact inv f j hj h1 (by omega)

/-- A block the narrow build does not refuse: no fallback-`apply` tail call, every instruction
kept. -/
def KeptBlock (core : ssa.SsaProgram) (b : ssa.SsaBlock) : Prop :=
  (∀ m f args, b.term ≠ .TailCallApply m f args) ∧ ∀ ins ∈ b.instrs.val, Kept core ins

theorem refused_block_false {core : ssa.SsaProgram} {b : ssa.SsaBlock}
    (h : ssa.program.refused_block core b = ok false) : KeptBlock core b := by
  unfold ssa.program.refused_block at h
  obtain ⟨bad, hbad, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have nt : ∀ m f args, b.term ≠ .TailCallApply m f args := by
    intro m f args e
    rw [e] at hbad
    cases Result.ok_injective hbad
    -- a refusal started in the loop stays a refusal
    unfold ssa.program.refused_block_loop at h
    have := loop_success _ (fun s : Bool × Usize => s.1 = true) (fun r : Bool => r = true)
      (fun x x' hx step => by
        obtain ⟨b0, k0⟩ := x
        simp only at hx; subst hx
        simp [ssa.program.refused_block_loop.body] at step)
      (fun x y hx step => by
        obtain ⟨b0, k0⟩ := x
        simp only at hx; subst hx
        simp [ssa.program.refused_block_loop.body] at step
        exact step.symm) _ _ rfl h
    cases this
  refine ⟨nt, ?_⟩
  have bf : bad = false := by
    cases ht : b.term <;> rw [ht] at hbad <;> first
      | exact (Result.ok_injective hbad).symm
      | exact absurd ht (nt _ _ _)
  subst bf
  intro ins mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  exact block_loop core b.instrs 0#usize false h rfl j hj (by simp)


private theorem blocks_loop (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec ssa.SsaFunction)
    (v2 : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)) (v3 : alloc.vec.Vec ssa.LitNode)
    (v4 : alloc.vec.Vec ssa.FuncId) (v5 : alloc.vec.Vec ssa.SsaRecordDef)
    (blocks : alloc.vec.Vec ssa.SsaBlock) :
    ∀ r, ssa.program.first_refused_function_loop0_loop0 v v1 v2 v3 v4 v5 blocks false 0#usize =
        ok r → r = false →
      ∀ b ∈ blocks.val, KeptBlock { atom_table := v, functions := v1, exports := v2,
        literals := v3, on_load := v4, records := v5 } b := by
  intro r run hr
  unfold ssa.program.first_refused_function_loop0_loop0 at run
  have q := loop_success _
    (fun s : Bool × Usize => s.1 = false → ∀ j (hj : j < blocks.val.length), j < s.2.val →
        KeptBlock { atom_table := v, functions := v1, exports := v2, literals := v3,
          on_load := v4, records := v5 } blocks.val[j])
    (fun r : Bool => r = false → ∀ j (hj : j < blocks.val.length),
        KeptBlock { atom_table := v, functions := v1, exports := v2, literals := v3,
          on_load := v4, records := v5 } blocks.val[j]) ?_ ?_ _ _
    (fun _ j _ h2 => absurd h2 (by simp)) run hr
  · intro b mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact q j hj
  · rintro ⟨f, i⟩ ⟨f', i'⟩ inv step
    simp only [ssa.program.first_refused_function_loop0_loop0.body] at step
    split at step
    · cases step
    · rename_i nf
      split at step
      · rename_i lt
        have lt' : i.val < blocks.val.length := by rw [← vlen]; exact lt
        obtain ⟨sb, hsb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, rfl⟩ := vec_index hsb
        obtain ⟨f1, hf1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        have ff : f = false := by simpa using nf
        intro e j hj h2
        rcases Nat.lt_or_ge j i.val with lt2 | ge
        · exact inv ff j hj lt2
        · have : j = i.val := by omega
          subst this
          rw [e] at hf1
          exact refused_block_false hf1
      · cases step
  · rintro ⟨f, i⟩ y inv step
    simp only [ssa.program.first_refused_function_loop0_loop0.body] at step
    split at step
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro h; simp_all
    · split at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases step
      · rename_i ge
        have ge' : blocks.val.length ≤ i.val := by
          have : ¬ i.val < (alloc.vec.Vec.len blocks).val := ge
          rw [vlen] at this; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        intro f j hj
        exact inv f j hj (by omega)

/-- **Every function of the lifted program is kept**: no fallback `apply` (instruction or tail
call), no caught `send`. -/
def KeptProgram (core : ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, KeptBlock core b

theorem first_refused_function_ok {core : ssa.SsaProgram} {r : Usize}
    (h : ssa.program.first_refused_function core = ok r) (ge : core.functions.val.length ≤ r.val) :
    KeptProgram core := by
  unfold ssa.program.first_refused_function ssa.program.first_refused_function_loop0 at h
  have done := loop_success _
    (fun s : Usize × Usize => s.1.val ≤ core.functions.val.length ∧
      (s.1.val = core.functions.val.length → ∀ i' (hi : i' < core.functions.val.length),
        i' < s.2.val → ∀ b ∈ core.functions.val[i'].blocks.val, KeptBlock core b))
    (fun r : Usize => r.val ≤ core.functions.val.length ∧ (r.val = core.functions.val.length →
      ∀ i' (hi : i' < core.functions.val.length), ∀ b ∈ core.functions.val[i'].blocks.val,
        KeptBlock core b)) ?_ ?_ _ _
    ⟨by rw [vlen], fun _ i' _ h2 => absurd h2 (by simp)⟩ h
  · intro f mem
    obtain ⟨i', hi, rfl⟩ := List.getElem_of_mem mem
    exact (done.2 (by have := done.1; omega)) i' hi
  · rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨hb, inv⟩ step
    simp only [ssa.program.first_refused_function_loop0.body] at step
    split at step
    · rename_i lt
      have lt' : i.val < core.functions.val.length := by rw [← vlen]; exact lt
      obtain ⟨sf, hsf, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, rfl⟩ := vec_index hsf
      obtain ⟨found, hfound, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        have kept := blocks_loop _ _ _ _ _ _ _ false hfound rfl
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
    · cases step
  · rintro ⟨b, i⟩ y ⟨hb, inv⟩ step
    simp only [ssa.program.first_refused_function_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨found, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases step
      · simp only [↓reduceIte] at step; cases step
    · rename_i ge
      have ge' : core.functions.val.length ≤ i.val := by
        have : ¬ i.val < (alloc.vec.Vec.len core.functions).val := ge
        rw [vlen] at this; omega
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      exact ⟨hb, fun e i2 hi2 => inv e i2 hi2 (by omega)⟩

/-! ### The certified run -/

/-- **`check_narrow` in the certified build**: every module narrow, the lifted program kept. -/
theorem check_narrow_ok {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    (h : ssa.program.check_narrow prog core true = ok (.Ok ())) :
    (∀ m ∈ prog.modules.val, Narrow m) ∧ KeptProgram core := by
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

end BeamcProofs.Top.Narrow
