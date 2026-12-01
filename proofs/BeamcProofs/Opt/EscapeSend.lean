import BeamcProofs.Opt.EscapeCountBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def IsSendOf (dst msg : ssa.ValId) (ins : ssa.SsaInstr) : Prop :=
  ∃ pid flag, ins = .Send dst pid msg flag

def SendOf (f : ssa.SsaFunction) (dst msg : ssa.ValId) : Prop :=
  ∃ blk ∈ f.blocks.val, ∃ ins ∈ blk.instrs.val, IsSendOf dst msg ins

theorem send_result_sound (ins : ssa.SsaInstr) (msg dst : ssa.ValId) (prev : Option ssa.ValId)
    (h : opt.escape.send_result ins msg prev = ok (some dst)) : prev = some dst ∨ IsSendOf dst msg ins := by
  cases ins <;> simp only [opt.escape.send_result, ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at h
  all_goals first
  | exact Or.inl (Result.ok_injective h)
  | rename_i result pid sent flag
    split at h
    · rename_i heq
      have he := Result.ok_injective h
      simp at he heq
      exact Or.inr ⟨pid, flag, by simp [he, heq]⟩
    · exact Or.inl (Result.ok_injective h)

theorem block_send_result_sound (blk : ssa.SsaBlock) (msg dst : ssa.ValId) (prev : Option ssa.ValId)
    (h : opt.escape.block_send_result blk msg prev = ok (some dst)) :
    prev = some dst ∨ ∃ ins ∈ blk.instrs.val, IsSendOf dst msg ins := by
  unfold opt.escape.block_send_result opt.escape.block_send_result_loop at h
  let P := fun option => ∀ t : ssa.ValId, option = some t →
    prev = some t ∨ ∃ ins ∈ blk.instrs.val, IsSendOf t msg ins
  have hout := loop_success _ (fun (s : Option ssa.ValId × Std.Usize) => P s.1) P
    (x := (prev, 0#usize)) (y := some dst) ?_ ?_ (fun _ he => Or.inl he) h
  · exact hout dst rfl
  · rintro ⟨res, i⟩ next hinv hstep
    simp only [opt.escape.block_send_result_loop.body] at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨ins, hi, hstep⟩ := hstep
      obtain ⟨hin, rfl⟩ := vidx_ok _ _ _ hi
      rw [bind_eq_ok] at hstep; obtain ⟨res', hres, hstep⟩ := hstep
      rw [bind_eq_ok] at hstep; obtain ⟨j, _, hstep⟩ := hstep
      simp at hstep
      subst next
      intro t ht
      simp only at ht
      rw [ht] at hres
      rcases send_result_sound _ _ _ _ hres with hbefore | hhere
      · exact hinv t hbefore
      · exact Or.inr ⟨_, List.getElem_mem hin, hhere⟩
    · simp at hstep
  · rintro ⟨res, i⟩ out hinv hdone
    simp only [opt.escape.block_send_result_loop.body] at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · simp at hdone
      subst out
      exact hinv

theorem unused_send_result_sound (f : ssa.SsaFunction) (msg : ssa.ValId)
    (h : opt.escape.unused_send_result f msg = ok true) :
    ∃ dst, SendOf f dst msg ∧ countInFunction f dst = 0 := by
  unfold opt.escape.unused_send_result at h
  rw [bind_eq_ok] at h; obtain ⟨output, hloop, h⟩ := h
  let pack := fun result : Option ssa.ValId => (f.id, f.mod_atom, f.fun_atom, f.arity, f.conv,
    f.param_types, f.ret_types, f.blocks, f.val_types, result)
  let P := fun option => ∀ dst : ssa.ValId, option = some dst → SendOf f dst msg
  have hscan : ∃ r, output = pack r ∧ P r := by
    unfold opt.escape.unused_send_result_loop at hloop
    refine loop_success _ (fun (s : Option ssa.ValId × Std.Usize) => P s.1)
      (fun out => ∃ r, out = pack r ∧ P r) ?_ ?_ _ _ (by simp [P]) hloop
    · rintro ⟨res, b⟩ next hinv hstep
      simp only [opt.escape.unused_send_result_loop.body] at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨blk, hb, hstep⟩ := hstep
        obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hb
        rw [bind_eq_ok] at hstep; obtain ⟨res', hres', hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨j, _, hstep⟩ := hstep
        simp at hstep
        subst next
        intro dst hd
        simp only at hd
        rw [hd] at hres'
        rcases block_send_result_sound _ _ _ _ hres' with hp | ⟨ins, hin, hs⟩
        · exact hinv dst hp
        · exact ⟨_, List.getElem_mem hbl, ins, hin, hs⟩
      · simp at hstep
    · rintro ⟨res, b⟩ out hinv hdone
      simp only [opt.escape.unused_send_result_loop.body] at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · simp at hdone
        subst out
        exact ⟨res, rfl, hinv⟩
  obtain ⟨result, rfl, hs⟩ := hscan
  cases result with
  | none => simp [pack] at h
  | some dst =>
    change Std.bind (opt.escape.use_count f dst) _ = ok true at h
    rw [bind_eq_ok] at h; obtain ⟨count, hc, h⟩ := h
    have hz' : count = 0#u32 := by simpa using h
    have hz : count.val = 0 := by simp [hz']
    exact ⟨dst, hs dst rfl, (use_count_sound _ _ _ hc).symm.trans hz⟩

end BeamcProofs.Opt.Escape
