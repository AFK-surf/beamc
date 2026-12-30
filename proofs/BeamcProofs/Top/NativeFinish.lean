import BeamcProofs.Top.Orch

/-!
# What `finish_checked` accepting gives the native statement (owner K2)

`finish_checked_ok`: the ends' encoding `(out, w)` of the selected program passed
`verify_encoded_layout_certified` (the certified build, `certified = true`) or
`verify_encoded_layout`, and the finished program is `out` with the validator's sites, step
addresses and safepoint returns written in (the text, relocations, functions and target are
`out`'s). `Stmt.nativeMachEv` reads its instance (`instX86`) off these. `finish_checked_full` adds what happened to
`.rodata`: the reflection table was linked in at the export table (`link_reflection`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Top.Orch

/-- The extracted `Target` `!=` answering `false` means the targets are equal. -/
theorem target_eq_of_ne_false {a b : Target} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default Target.Insts.CoreCmpPartialEqTarget a b = ok r)
    (hr : ¬ r = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | (exfalso
       simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
         Target.Insts.CoreCmpPartialEqTarget.eq, read_discriminant,
         BeamcCore.Opt.Target.read_discriminant] at h
       simp_all)

/-- **What an accepted `finish_checked` returns**, with the link that made the finished `.rodata`. -/
theorem finish_checked_full {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (c : Bool) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target c = ok (.Ok final, e1)) :
    ∃ (out : encode.CompiledProgram) (w : encode.EncodeWitness)
      (sites : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
      (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
      (if c then encode.verify.verify_encoded_layout_certified mach out w
        else encode.verify.verify_encoded_layout mach out w) = ok (.Ok (sites, steps, rets)) ∧
      (final.target = out.target ∧ final.text = out.text ∧
      final.relocs = out.relocs ∧ final.funcs = out.funcs ∧ final.symbols = out.symbols ∧
      final.reds_sites = sites ∧ final.step_addrs = steps ∧ final.safepoint_rets = rets ∧
      final.stack_maps = out.stack_maps ∧ final.atom_table = out.atom_table ∧
      out.target = target) ∧
      ∃ (off : Std.Usize) (tail : Slice Std.U8) (lf : Bool),
        encode.verify.export_table_offset
          { out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets } = ok (some off) ∧
        BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf = ok (.Ok (), final.rodata) := by
  unfold BeamcCore.Orch.finish_checked at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r, ends1⟩, -, h⟩ := h
  cases r with
  | Err e =>
    try dsimp only at h
    simp [branch_err, residual_err] at h
  | Ok val =>
    obtain ⟨out, w⟩ := val
    simp [branch_ok] at h
    rw [bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [bind_eq_ok] at h
      obtain ⟨_, -, _, -, h⟩ := h
      simp at h
    · rename_i hne
      have htgt := target_eq_of_ne_false hb hne
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, if_true, if_false] at h ⊢
      all_goals
        rw [bind_eq_ok] at h
        obtain ⟨r1, hv, h⟩ := h
        cases r1 with
        | Err e =>
          try dsimp only at h
          simp [branch_err, residual_err] at h
        | Ok val1 =>
          obtain ⟨sites, steps, rets⟩ := val1
          simp [branch_ok] at h
          try dsimp only at h
          refine ⟨out, w, sites, steps, rets, hv, ?_⟩
          rw [bind_eq_ok] at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := h
          cases r2 with
          | Err e =>
            try dsimp only at h
            simp [branch_err, residual_err] at h
          | Ok val2 =>
            obtain ⟨atoms, tail, local_funs⟩ := val2
            simp [branch_ok] at h
            try dsimp only at h
            rw [bind_eq_ok] at h
            obtain ⟨b1, -, h⟩ := h
            split at h
            · -- the reflection-size checks (main 946ff8e3): both fail closed
              rw [bind_eq_ok] at h
              obtain ⟨i1, -, h⟩ := h
              split at h
              · simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              rw [bind_eq_ok] at h
              obtain ⟨i4, -, h⟩ := h
              split at h
              · simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              rw [bind_eq_ok] at h
              obtain ⟨o, ho, h⟩ := h
              cases o with
              | none =>
                simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              | some off =>
                simp only at h
                rw [bind_eq_ok] at h
                obtain ⟨⟨r3, v⟩, hlink, h⟩ := h
                cases r3 with
                | Ok u =>
                  try simp only at h
                  have := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
                  obtain ⟨rfl, -⟩ := this
                  cases u
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htgt⟩, off, _, local_funs, ho, hlink⟩
                | Err _ =>
                  simp [bind_eq_ok] at h
            · simp only [bind_eq_ok] at h
              obtain ⟨_, -, _, -, h⟩ := h
              simp at h

/-- `finish_checked_full` without the link. -/
theorem finish_checked_ok {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (c : Bool) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target c = ok (.Ok final, e1)) :
    ∃ (out : encode.CompiledProgram) (w : encode.EncodeWitness)
      (sites : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
      (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
      (if c then encode.verify.verify_encoded_layout_certified mach out w
        else encode.verify.verify_encoded_layout mach out w) = ok (.Ok (sites, steps, rets)) ∧
      final.target = out.target ∧ final.text = out.text ∧
      final.relocs = out.relocs ∧ final.funcs = out.funcs ∧ final.symbols = out.symbols ∧
      final.reds_sites = sites ∧ final.step_addrs = steps ∧ final.safepoint_rets = rets ∧
      final.stack_maps = out.stack_maps ∧ final.atom_table = out.atom_table ∧
      out.target = target := by
  obtain ⟨out, w, sites, steps, rets, hv, same, -⟩ := finish_checked_full ends eR mach target c final e1 h
  exact ⟨out, w, sites, steps, rets, hv, same⟩

end BeamcProofs.Top
