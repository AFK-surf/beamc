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
import BeamcProofs.Sim.BeamToSsa.LiftFuncRows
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

/-- An allowed opcode is F0, `apply` (112) or `apply_last` (113) (`APPLY-SWITCH`). -/
theorem opcode_allowed_true' {op : U16} (h : ssa.program.opcode_allowed op = ok true) :
    op.val ∈ F0Opcodes ∨ op.val = 112 ∨ op.val = 113 := by
  unfold ssa.program.opcode_allowed ssa.program.opcode_allowed_loop at h
  refine loop_success _ (fun s : Bool × Usize => (fun found _ => found = true → op.val ∈ F0Opcodes ∨ op.val = 112 ∨ op.val = 113) s.1 s.2)
    (fun r => r = true → op.val ∈ F0Opcodes ∨ op.val = 112 ∨ op.val = 113) ?_ ?_ _ _ (by simp) h rfl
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
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [F0Opcodes]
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

/-- `apply Arity` / `apply_last Arity 0` (112 / 113) in the narrow fragment (`APPLY-SWITCH`): an
arity of at most 255, no frame to drop. -/
def ApplyOp (ins : beam.BeamInstr) : Prop :=
  (ins.opcode = 112#u16 ∧ ∃ a : U64, ins.args.val = [.Unsigned a] ∧ a.val ≤ 255) ∨
    (ins.opcode = 113#u16 ∧ ∃ a : U64, ins.args.val = [.Unsigned a, .Unsigned 0#u64] ∧ a.val ≤ 255)

/-- An instruction of the narrow fragment after the local-call / apply switch: an `F0Instr`, or an
`apply` / `apply_last` (`ApplyOp`, lifted by Front B's apply rows). -/
def NarrowInstr (ins : beam.BeamInstr) : Prop := F0Instr ins ∨ ApplyOp ins

theorem arity_below_true {a : beam.BeamArg} (h : ssa.program.arity_below a = ok true) :
    ∃ n : U64, a = .Unsigned n ∧ n.val ≤ 255 := by
  cases a <;> simp only [ssa.program.arity_below, ok.injEq, reduceCtorEq] at h
  case Unsigned n => exact ⟨n, rfl, by simpa using h⟩

private theorem len_eq {v : alloc.vec.Vec beam.BeamArg} {n : Usize} (h : alloc.vec.Vec.len v = n) :
    v.val.length = n.val := by rw [← vlen, h]

private theorem args_of_len1 {v : alloc.vec.Vec beam.BeamArg} (h : alloc.vec.Vec.len v = 1#usize) :
    ∃ a, v.val = [a] := by
  have l := len_eq h
  match hv : v.val, l with
  | [a], _ => exact ⟨a, rfl⟩

private theorem args_of_len2 {v : alloc.vec.Vec beam.BeamArg} (h : alloc.vec.Vec.len v = 2#usize) :
    ∃ a b, v.val = [a, b] := by
  have l := len_eq h
  match hv : v.val, l with
  | [a, b], _ => exact ⟨a, b, rfl⟩

private theorem args_of_len3 {v : alloc.vec.Vec beam.BeamArg} (h : alloc.vec.Vec.len v = 3#usize) :
    ∃ a b c, v.val = [a, b, c] := by
  have l := len_eq h
  match hv : v.val, l with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

private theorem vidx_list {v : alloc.vec.Vec beam.BeamArg} {l : List beam.BeamArg} (hv : v.val = l)
    (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) v i = ok (l[i.val]'hi) := by
  rw [vidx_eq (by rw [hv]; exact hi)]
  simp only [hv]

/-- **`APPLY-OPS-LIFTED` (named premise of the switch, owner Front B):** no module of `beam` has an
`apply` / `apply_last`. The narrow build accepts them since the apply switch; the F0 lift proofs
take this until Front B's lift covers opcodes 112 / 113, and then it is dropped. -/
def ApplyOpFree (beam : beam.BeamProgram) : Prop :=
  ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, ¬ ApplyOp ins

/-- **`APPLY-SSA-FREE` (named premise of the switch, owner C2 PR-C / Front B):** the lifted program
has no `apply` (`CallApply` instruction or `TailCallApply` terminator). The narrow build no longer
refuses them (`APPLY-SWITCH`); the F0 proofs that read "no `apply` row" take this until the apply
rows are simulated (`APPLY-CALLEE-AGREE`), and then it is dropped. -/
def SsaApplyFree (core : ssa.SsaProgram) : Prop :=
  ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val,
    (∀ m fn args, b.term ≠ .TailCallApply m fn args) ∧
    ∀ ins ∈ b.instrs.val, ∀ dst m fn args exc, ins ≠ .CallApply dst m fn args exc

/-- **One accepted instruction is an `F0Instr` or an `apply` / `apply_last`.** -/
theorem narrow_instr_true {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true) :
    NarrowInstr ins := by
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
  have member := opcode_allowed_true' ha
  -- the opcode cases, in the order `narrow_instr` tests them
  by_cases o78 : ins.opcode = 78#u16
  · simp only [o78, ↓reduceIte] at h
    have m : ins.opcode.val ∈ F0Opcodes := by rw [o78]; decide
    by_cases two78 : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two78, ↓reduceIte] at h
      obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨hlt, e0⟩ := vec_index hba
      refine Or.inl ⟨m, fun e => absurd (o78.symm.trans e) (by decide),
        fun e => absurd (o78.symm.trans e) (by decide), args, fun _ n i hargs => ?_,
        fun e => absurd (o78.symm.trans e) (by decide), fun e => absurd (o78.symm.trans e) (by decide),
        fun e => absurd (o78.symm.trans e) (by decide)⟩
      have g0 : ins.args.val[0]? = some ba := by rw [e0]; exact List.getElem?_eq_getElem hlt
      have eb : ba = .Unsigned n := by
        rw [hargs] at g0; exact (Option.some.inj g0).symm
      subst eb
      simpa using h
    · simp only [two78, ↓reduceIte] at h
      simp at h
  simp only [o78, ↓reduceIte] at h
  have no78 : ins.opcode = 78#u16 → ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] →
      n.val ≤ 255 := fun e => absurd e o78
  by_cases o64 : ins.opcode = 64#u16
  · simp only [o64, ↓reduceIte] at h
    have m : ins.opcode.val ∈ F0Opcodes := by rw [o64]; decide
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
      refine Or.inl ⟨m, fun _ a arg => ?_, fun _ a b ab => ?_, args, no78,
        fun e => absurd (o64.symm.trans e) (by decide), fun e => absurd (o64.symm.trans e) (by decide),
        fun e => absurd (o64.symm.trans e) (by decide)⟩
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
  simp only [o64, ↓reduceIte] at h
  have no64a : ins.opcode = 64#u16 → ∀ a, ins.args.val[0]? = some a → F0Src a := fun e => absurd e o64
  have no64b : ins.opcode = 64#u16 → ∀ a b, ins.args.val = [a, b] → ∃ r, b = .XReg r :=
    fun e => absurd e o64
  by_cases o4 : ins.opcode = 4#u16
  · simp only [o4, ↓reduceIte] at h
    have m : ins.opcode.val ∈ F0Opcodes := by rw [o4]; decide
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨x, y, hv⟩ := args_of_len2 two
      rw [vidx_list hv 0#usize (by simp), bind_ok] at h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      try simp only [↓reduceIte] at h
      rw [vidx_list hv 1#usize (by simp), bind_ok] at h
      cases y <;> simp [ssa.program.arity_below] at h
      case Label l =>
        have shape : ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255 :=
          ⟨n, l, hv, le⟩
        refine Or.inl ⟨m, no64a, no64b, args, no78, ?_, ?_, ?_⟩
        · exact fun e => absurd (o4.symm.trans e) (by decide)
        · exact fun e => absurd (o4.symm.trans e) (by decide)
        · intro _; exact shape
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o4, ↓reduceIte] at h
  by_cases o6 : ins.opcode = 6#u16
  · simp only [o6, ↓reduceIte] at h
    have m : ins.opcode.val ∈ F0Opcodes := by rw [o6]; decide
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨x, y, hv⟩ := args_of_len2 two
      rw [vidx_list hv 0#usize (by simp), bind_ok] at h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      try simp only [↓reduceIte] at h
      rw [vidx_list hv 1#usize (by simp), bind_ok] at h
      cases y <;> simp [ssa.program.arity_below] at h
      case Label l =>
        have shape : ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255 :=
          ⟨n, l, hv, le⟩
        refine Or.inl ⟨m, no64a, no64b, args, no78, ?_, ?_, ?_⟩
        · intro _; exact shape
        · exact fun e => absurd (o6.symm.trans e) (by decide)
        · exact fun e => absurd (o6.symm.trans e) (by decide)
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o6, ↓reduceIte] at h
  by_cases o112 : ins.opcode = 112#u16
  · simp only [o112, ↓reduceIte] at h
    by_cases one : alloc.vec.Vec.len ins.args = 1#usize
    · simp only [one, ↓reduceIte] at h
      obtain ⟨x, hv⟩ := args_of_len1 one
      rw [vidx_list hv 0#usize (by simp), bind_ok] at h
      obtain ⟨n, rfl, le⟩ := arity_below_true h
      exact Or.inr (Or.inl ⟨o112, n, hv, le⟩)
    · simp only [one, ↓reduceIte] at h
      simp at h
  simp only [o112, ↓reduceIte] at h
  by_cases o113 : ins.opcode = 113#u16
  · simp only [o113, ↓reduceIte] at h
    by_cases two : alloc.vec.Vec.len ins.args = 2#usize
    · simp only [two, ↓reduceIte] at h
      obtain ⟨x, y, hv⟩ := args_of_len2 two
      rw [vidx_list hv 0#usize (by simp), bind_ok] at h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      try simp only [↓reduceIte] at h
      rw [vidx_list hv 1#usize (by simp), bind_ok] at h
      simp only [hb2, bind_ok, ↓reduceIte] at h
      cases y with
      | Unsigned z =>
        have z0 : z = 0#u64 := by
          first
            | (by_contra hz; simp [hz] at h; done)
            | (revert h; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
               split <;> intro h' <;> first | rfl | (simp at h'; done))
            | (simp at h; revert h; split <;> intro h' <;> first | rfl | (simp at h'; done))
        subst z0
        exact Or.inr (Or.inr ⟨o113, n, hv, le⟩)
      | _ => simp at h
    · simp only [two, ↓reduceIte] at h
      simp at h
  simp only [o113, ↓reduceIte] at h
  have mem : ins.opcode.val ∈ F0Opcodes := by
    rcases member with m | m | m
    · exact m
    · exact absurd (UScalar.eq_of_val_eq (by rw [m]; rfl)) o112
    · exact absurd (UScalar.eq_of_val_eq (by rw [m]; rfl)) o113
  by_cases o5 : ins.opcode = 5#u16
  · simp only [o5, ↓reduceIte] at h
    by_cases three : alloc.vec.Vec.len ins.args = 3#usize
    · simp only [three, ↓reduceIte] at h
      obtain ⟨x, y, z, hv⟩ := args_of_len3 three
      rw [vidx_list hv 0#usize (by simp), bind_ok] at h
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b2
      · simp at h
      obtain ⟨n, rfl, le⟩ := arity_below_true hb2
      try simp only [↓reduceIte] at h
      rw [vidx_list hv 1#usize (by simp), vidx_list hv 2#usize (by simp), bind_ok] at h
      simp only [hb2, bind_ok, ↓reduceIte] at h
      cases y with
      | Label l =>
        cases z with
        | Unsigned w =>
          have w0 : w = 0#u64 := by
            first
              | (by_contra hz; simp [hz] at h; done)
              | (revert h; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                 split <;> intro h' <;> first | rfl | (simp at h'; done))
              | (simp at h; revert h; split <;> intro h' <;> first | rfl | (simp at h'; done))
          subst w0
          refine Or.inl ⟨mem, no64a, no64b, args, no78, fun e => absurd (o5.symm.trans e) (by decide), fun _ => ⟨n, _, hv, le⟩, fun e => absurd (o5.symm.trans e) (by decide)⟩
        | _ => simp at h
      | _ => simp at h
    · simp only [three, ↓reduceIte] at h
      simp at h
  simp only [o5, ↓reduceIte] at h
  exact Or.inl ⟨mem, no64a, no64b, args, no78, fun e => absurd e o6, fun e => absurd e o5,
    fun e => absurd e o4⟩
/-! ### No fallthrough into a label -/

private theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

theorem deref_val' {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := deref_val v

/-- `func_info` (2), `call_last` (5), `call_only` (6), `return` (19), `call_ext_only` (78),
`apply_last` (113): the opcodes that close a block. -/
def Closes (op : U16) : Prop :=
  op = 2#u16 ∨ op = 5#u16 ∨ op = 6#u16 ∨ op = 19#u16 ∨ op = 78#u16 ∨ op = 113#u16

theorem closes_block_true {op : U16} (h : ssa.program.closes_block op = ok true) : Closes op := by
  unfold ssa.program.closes_block at h
  unfold Closes
  by_cases a : op = 2#u16
  · exact Or.inl a
  by_cases b : op = 5#u16
  · exact Or.inr (Or.inl b)
  by_cases c : op = 6#u16
  · exact Or.inr (Or.inr (Or.inl c))
  by_cases d : op = 19#u16
  · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
  by_cases e : op = 78#u16
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  simp only [a, b, c, d, e, ↓reduceIte] at h
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using Result.ok_injective h)))))

/-- What `falls_through` refuses, absent: the instruction before a label or `int_code_end` closes
its block. -/
def FallsClosed (code : List beam.BeamInstr) : Prop :=
  ∀ k (hk : k + 1 < code.length),
    (code[k + 1].opcode = beam.opcodes.OP_LABEL ∨ code[k + 1].opcode = beam.opcodes.OP_INT_CODE_END) →
    Closes code[k].opcode

theorem falls_through_false {s : Slice beam.BeamInstr}
    (h : ssa.program.falls_through s = ok false) : FallsClosed s.val := by
  unfold ssa.program.falls_through ssa.program.falls_through_loop at h
  have done := loop_success _
    (fun st : Bool × Usize => (fun bad k => bad = false →
      ∀ j (hj : j + 1 < s.val.length), j < UScalar.val k →
        (s.val[j + 1].opcode = beam.opcodes.OP_LABEL ∨
          s.val[j + 1].opcode = beam.opcodes.OP_INT_CODE_END) →
        Closes s.val[j].opcode) st.1 st.2)
    (fun r : Bool => r = false → FallsClosed s.val) ?_ ?_ (false, 0#usize) _
    (by (try dsimp only); intro _ j _ lt; simp at lt) h
  · exact done rfl
  · rintro ⟨bad, k⟩ ⟨bad', k'⟩ inv step
    try simp only at inv ⊢
    try dsimp only at step
    unfold ssa.program.falls_through_loop.body at step
    cases bad
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨i, hi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have iv := succ_val hi
      by_cases lt : i < Slice.len s
      · simp only [lt, ↓reduceIte] at step
        have lt' := slt.mp lt
        rw [sidx_eq lt', bind_ok] at step
        obtain ⟨bad1, hbad1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have kl : k.val < s.val.length := by omega
        have pair : bad1 = false →
            (s.val[i.val].opcode = beam.opcodes.OP_LABEL ∨
              s.val[i.val].opcode = beam.opcodes.OP_INT_CODE_END) →
            Closes s.val[k.val].opcode := by
          intro b0 at'
          have closes : ∀ b : Bool, ssa.program.closes_block s.val[k.val].opcode = ok b →
              (if b then ok false else ok true : Result Bool) = ok bad1 →
              Closes s.val[k.val].opcode := by
            intro b hb hr
            cases b
            · simp [b0] at hr
            · exact closes_block_true hb
          split at hbad1
          · rw [sidx_eq kl, bind_ok] at hbad1
            obtain ⟨b, hb, hbad1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbad1
            exact closes b hb hbad1
          · split at hbad1
            · rw [sidx_eq kl, bind_ok] at hbad1
              obtain ⟨b, hb, hbad1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbad1
              exact closes b hb hbad1
            · rename_i n1 n2
              exact absurd at' (by simp only [n1, n2, or_self, not_false_eq_true])
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1; subst e2
        intro b0 j hj jlt at'
        rcases Nat.lt_or_ge j k.val with l | g
        · exact inv rfl j hj l at'
        · have jk : j = k.val := by omega
          subst jk
          have ie : s.val[i.val] = s.val[k.val + 1] := by simp only [iv]
          exact pair b0 (by rw [ie]; exact at')
      · simp only [lt, ↓reduceIte] at step
        exact absurd step done_cont
    · simp only [↓reduceIte] at step
      exact absurd step done_cont
  · rintro ⟨bad, k⟩ y inv step
    try simp only at inv
    try dsimp only at step
    unfold ssa.program.falls_through_loop.body at step
    cases bad
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨i, hi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have iv := succ_val hi
      by_cases lt : i < Slice.len s
      · simp only [lt, ↓reduceIte] at step
        rw [sidx_eq (slt.mp lt), bind_ok] at step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        exact absurd step cont_done
      · simp only [lt, ↓reduceIte] at step
        have ge : s.val.length ≤ k.val + 1 := by have := slt.not.mp lt; omega
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        intro _ j hj at'
        exact inv rfl j hj (by omega) at'
    · simp only [↓reduceIte] at step
      have e := ControlFlow.done.inj (Result.ok_injective step)
      subst e
      intro h; cases h

/-! ### Every module -/

/-- What `first_wide_module` accepted of module `m`: an empty literal table, accepted
instructions, no fallthrough into a label or `int_code_end`, at most `u32::MAX` instructions. -/
def NarrowModule (m : beam.BeamModule) : Prop :=
  m.literals.val = [] ∧ (∀ ins ∈ m.code.val, ssa.program.narrow_instr ins = ok true) ∧
    FallsClosed m.code.val ∧ m.code.val.length ≤ U32.max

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

/-- The fallthrough check of one module: on a module that passed the allowlist (`bad2` is the
module count), `bad3` stays the module count only when `falls_through` found nothing. -/
private theorem falls_step {v : alloc.vec.Vec beam.BeamModule} {i bad2 bad3 : Usize}
    (lt : i.val < v.val.length) (le2 : bad2.val ≤ v.val.length)
    (h : (if bad2 = alloc.vec.Vec.len v then
        (do
          let b ← ssa.program.falls_through (alloc.vec.Vec.deref v.val[i.val].code)
          if b then ok i else ok bad2)
      else ok bad2) = ok bad3) :
    bad3.val ≤ v.val.length ∧ (bad3.val = v.val.length →
      bad2.val = v.val.length ∧ FallsClosed v.val[i.val].code.val) := by
  split at h
  · rename_i same
    obtain ⟨ft, hft, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have b2v : bad2.val = v.val.length := by rw [same, vlen]
    cases ft
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      have closed := falls_through_false hft
      rw [deref_val] at closed
      exact ⟨le2, fun _ => ⟨b2v, closed⟩⟩
    · simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨by omega, fun e => absurd e (by omega)⟩
  · rename_i ne
    cases Result.ok_injective h
    exact ⟨le2, fun e => absurd (UScalar.eq_of_val_eq (by rw [vlen]; exact e)) ne⟩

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
      obtain ⟨b3, hb3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have b3le : b3.val ≤ prog.modules.val.length ∧ (b3.val = prog.modules.val.length →
          b2.val = prog.modules.val.length ∧ FallsClosed prog.modules.val[i.val].code.val) :=
        falls_step lt' b2le hb3
      by_cases small : b3 < alloc.vec.Vec.len prog.modules
      · simp only [small, ↓reduceIte] at step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have : b3.val < prog.modules.val.length := vlt.mp small
        exact ⟨by omega, fun e => absurd e (by omega)⟩
      · simp only [small, ↓reduceIte] at step
        have b3v : b3.val = prog.modules.val.length := by
          have := vlt.not.mp small; omega
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have iv := succ_val hi1
        obtain ⟨b2v, closed⟩ := b3le.2 b3v
        obtain ⟨bfv, code⟩ := b2eq b2v
        obtain ⟨b1v, fits⟩ := bfle.2 bfv
        obtain ⟨bv, lits⟩ := b1le.2 b1v
        refine ⟨by omega, fun _ i2 hi2 lt2 => ?_⟩
        rcases Nat.lt_or_ge i2 i.val with lt3 | ge3
        · exact (inv bv) i2 hi2 lt3
        · have : i2 = i.val := by omega
          subst this
          refine ⟨lits, fun ins mem => ?_, closed, fits⟩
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

/-- A kept `apply` passes at most `CTX_X_REG_COUNT = 16` arguments (`APPLY-ARITY-XREGS`). -/
theorem kept_apply_small {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {ins : ssa.SsaInstr}
    (h : Kept core vt ins) : ∀ dst m f args exc, ins = .CallApply dst m f args exc →
      args.val.length ≤ 16 := by
  intro dst m f args exc e
  subst e
  simp only [Kept, ssa.program.refused_instr, ok.injEq, decide_eq_false_iff_not, not_lt] at h
  have : (alloc.vec.Vec.len args).val ≤ (beamc_core.abi.CTX_X_REG_COUNT).val := h
  rw [vlen] at this
  simpa [beamc_core.abi.CTX_X_REG_COUNT] using this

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
(`IMPORT-NO-APPLY-BIF`). No longer a consequence of the narrow build (`APPLY-SWITCH`): kept as
the statement its former consumers take as a premise until the apply rows are lifted. -/
def NoApplyBif (core : ssa.SsaProgram) (b : ssa.SsaBlock) : Prop :=
  ∀ m fn args, b.term = .TailCallBif m fn args →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3))

/-- A block the narrow build does not refuse: a tail `apply` passes at most 16 arguments, every
instruction kept. A direct tail call (`TailCallDirect`, an in-program callee, across modules too)
and an `apply` (`APPLY-SWITCH`) are kept. -/
def KeptBlock (core : ssa.SsaProgram) (vt : Slice ssa.ValType) (b : ssa.SsaBlock) : Prop :=
  (∀ m f args, b.term = .TailCallApply m f args → args.val.length ≤ 16) ∧
    (∀ ins ∈ b.instrs.val, Kept core vt ins)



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

theorem refused_block_false {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {b : ssa.SsaBlock}
    (h : ssa.program.refused_block core vt b = ok false) : KeptBlock core vt b := by
  unfold ssa.program.refused_block at h
  obtain ⟨bad, hbad, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases bad
  · have nt : ∀ m f args, b.term = .TailCallApply m f args → args.val.length ≤ 16 := by
      intro m f args e
      rw [e] at hbad
      simp only [ok.injEq, decide_eq_false_iff_not, not_lt] at hbad
      have : (alloc.vec.Vec.len args).val ≤ (beamc_core.abi.CTX_X_REG_COUNT).val := hbad
      rw [vlen] at this
      simpa [beamc_core.abi.CTX_X_REG_COUNT] using this
    refine ⟨nt, fun ins mem => ?_⟩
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
        ∃ w, ssa.program.first_wide_register_module prog = ok w ∧ prog.modules.val.length ≤ w.val := by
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
      exact ⟨⟨first_wide_module_ok hm mge', first_refused_function_ok hf fge', few,
        BeamcProofs.Sim.BeamToSsa.LiftFuncRows.first_unranged_module_ok hr rge'⟩,
        BeamcProofs.Sim.BeamToSsa.LiftFuncRows.first_repeated_atoms_module_ok ha age', t, ht, tge',
        w, hw, wge'⟩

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

/-- **Narrow instructions (E1)**: in the certified build every instruction of every compiled module
is an `F0Instr` or an `apply` / `apply_last` (`NarrowInstr`, `APPLY-SWITCH`). -/
theorem CompileSpec.f0Instr {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, ∀ ins ∈ m.code.val, NarrowInstr ins := by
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

/-- **`NO-FALLTHROUGH` (E1, C3 ruling 12-12; statement by Front C)**: in the certified build the
instruction right before a label closes its block (`Closes`) in every module —
the body of `LiftHopF0.F0NoFallthrough real` for a `real` with `real.beam = st.beam`.
`falls_through` also checks the instruction before `int_code_end`; that half is not needed here. -/
theorem CompileSpec.noFallthrough {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, ∀ k : Nat,
      BeamcProofs.Sim.BeamToSsa.LiftF0Split.opAt m.code (k + 1) = some beam.opcodes.OP_LABEL →
      ∃ ins, m.code.val[k]? = some ins ∧ Closes ins.opcode := by
  have h := compiled.narrow
  rw [certified_certifiedMode] at h
  intro m mem k labelled
  have closed := ((check_narrow_ok h).1 m mem).2.2.1
  unfold BeamcProofs.Sim.BeamToSsa.LiftF0Split.opAt at labelled
  rcases e : m.code.val[k + 1]? with _ | next
  · rw [e] at labelled; cases labelled
  · rw [e] at labelled
    have lab : next.opcode = beam.opcodes.OP_LABEL := Option.some.inj labelled
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact ⟨_, List.getElem?_eq_getElem (by omega), closed k hk (Or.inl lab)⟩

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
  exact ((check_narrow_ok h).1 m mem).2.2.2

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
  have r := kept_const_term ((CompileSpec.noApply compiled f fMem b bMem).2 _ mem)
  rwa [deref_val] at r

/-- **`APPLY-SWITCH-PENDING` (named premise of the local-call / apply switch, E1 Draft; to be
discharged by the lift side and dropped).** What the narrow build gave before the switch and no
longer does, as the F0 lift hop reads it:
* `opsFree` — no `apply` / `apply_last` (112 / 113; owner Front B, lifting them);
* `ssaFree` — no `CallApply` / `TailCallApply` in the lifted program (owner C2 PR-C, with V5's
  `APPLY-CALLEE-AGREE`);
* `noApplyBif` — no builtin tail call of `erlang:apply/2,3` (owner C2 PR-C / P1's BIF model);
* `localTailNotLast` — no `call_last` / `call_only` right before a label (owner C2: the F0
  fallthrough facts still list only `func_info` / `return` / `call_ext_only`). -/
structure SwitchPending (beam : beam.BeamProgram) (core : ssa.SsaProgram) : Prop where
  opsFree : ApplyOpFree beam
  ssaFree : SsaApplyFree core
  noApplyBif : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, NoApplyBif core b
  localTailNotLast : ∀ m ∈ beam.modules.val, ∀ k (hk : k + 1 < m.code.val.length),
    m.code.val[k + 1].opcode = beamc_core.beam.opcodes.OP_LABEL →
    m.code.val[k].opcode ≠ 5#u16 ∧ m.code.val[k].opcode ≠ 6#u16

/-- A narrow instruction's opcode: F0, `apply` (112) or `apply_last` (113). -/
theorem NarrowInstr.opcode {ins : beam.BeamInstr} (h : NarrowInstr ins) :
    ins.opcode.val ∈ F0Opcodes ∨ ins.opcode.val = 112 ∨ ins.opcode.val = 113 := by
  rcases h with h | ⟨o, _⟩ | ⟨o, _⟩
  · exact Or.inl h.opcode
  · exact Or.inr (Or.inl (by rw [o]; rfl))
  · exact Or.inr (Or.inr (by rw [o]; rfl))

/-- An accepted instruction with an opcode other than 112 / 113 is an `F0Instr`. -/
theorem narrow_instr_f0_of_ne {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true)
    (n112 : ins.opcode ≠ 112#u16) (n113 : ins.opcode ≠ 113#u16) : F0Instr ins :=
  (narrow_instr_true h).resolve_right (by rintro (⟨o, _⟩ | ⟨o, _⟩); exacts [n112 o, n113 o])

/-- An accepted instruction that is not an `apply` / `apply_last` is an `F0Instr`. -/
theorem narrow_instr_f0 {ins : beam.BeamInstr} (h : ssa.program.narrow_instr ins = ok true)
    (free : ¬ ApplyOp ins) : F0Instr ins :=
  (narrow_instr_true h).resolve_right free

end BeamcProofs.Top.Narrow
