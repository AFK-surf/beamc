import BeamcProofs.CertCheck.ApplySrcProjs
import BeamcProofs.CertCheck.CmpOperands
import BeamcProofs.CertCheck.EventBarrier
import BeamcProofs.CertCheck.FinishBarrier
import BeamcProofs.CertCheck.NameField

open Aeneas Std Result
open BeamcCore.CertCheck

namespace BeamcProofs.CertCheck.TermsVal

/-- `name_known` never adds a `.Val` node to `st.terms` (`record_known_word` only admits `Load | Fresh`). -/
theorem name_known_terms_val {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} (h : certcheck_mach.name_known ar st = ok st')
    {w v : Std.U32} (hw : w ∈ st'.terms.val) (hval : ar.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val := by
  unfold certcheck_mach.name_known at h
  obtain ⟨known, hkt, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hik := BeamcProofs.CertCheck.FinishBarrier.known_terms_is_known hkt
  have hT : ∃ T', (∀ x ∈ T'.val, x ∈ st.terms.val ∨ certcheck_mach.is_known_term ar st x = ok true) ∧
      st' = { st with terms := T' } := by
    unfold certcheck_mach.name_known_loop at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s : certcheck_mach.MState × Std.Usize => ∃ T',
        (∀ x ∈ T'.val, x ∈ st.terms.val ∨ certcheck_mach.is_known_term ar st x = ok true) ∧
        s.1 = { st with terms := T' })
      (fun r : certcheck_mach.MState => ∃ T',
        (∀ x ∈ T'.val, x ∈ st.terms.val ∨ certcheck_mach.is_known_term ar st x = ok true) ∧
        r = { st with terms := T' })
      ?_ ?_ _ _ ⟨st.terms, fun _ hx => .inl hx, rfl⟩ h
    · rintro ⟨s, i⟩ y' ⟨T', hT', hs⟩ step
      unfold certcheck_mach.name_known_loop.body at step; try dsimp only at step
      split at step
      · obtain ⟨⟨ww, tg, sz⟩, hidx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hmem : (ww, tg, sz) ∈ known.val := by rw [← hv.symm]; exact List.getElem_mem hl
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨vv, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        refine ⟨vv, fun x hx => ?_, by dsimp only at hs ⊢; rw [hs]⟩
        split at hbr
        · have e := Result.ok_injective hbr; subst e
          exact hT' x (by have hs' : s = { st with terms := T' } := hs; rw [hs'] at hx; exact hx)
        · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hT' x (by have hs' : s = { st with terms := T' } := hs; rw [hs'] at hx; exact hx)
          · rw [List.mem_singleton] at hx; subst hx; exact .inr (hik (x, tg, sz) hmem)
      · cases Result.ok_injective step
    · rintro ⟨s, i⟩ y' ⟨T', hT', hs⟩ step
      unfold certcheck_mach.name_known_loop.body at step; try dsimp only at step
      split at step
      · obtain ⟨⟨ww, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨vv, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step
        exact ⟨T', hT', hs⟩
  obtain ⟨T', hT', rfl⟩ := hT
  rcases hT' w hw with h0 | hkw
  · exact h0
  · rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hkw).2 with h0 | hf | hi | hl
    · exact h0
    · exfalso; obtain ⟨_, _, _, hld, -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf
      rw [hval] at hld; cases hld
    · exfalso
      unfold certcheck_mach.is_immediate_term at hi
      obtain ⟨n, hn, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      have hn' := BeamcProofs.CertCheck.ArenaOk.get_ok hn
      rw [hval] at hn'; cases hn'
      cases Result.ok_injective hi
    · exfalso; obtain ⟨_, hlit⟩ := BeamcProofs.CertCheck.CmpOperands.literal_leaf hl
      rw [hval] at hlit; cases hlit

/-- `apply_src_projs` with empty `src_proj_words` never adds a `.Val` node to `st.terms`. -/
theorem terms_val_of_apply_src_projs
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hov : ar1.overflow = false)
    (htIn0 : ∀ t ∈ st.terms.val, t.val < ar.nodes.val.length)
    (hpw0 : ps.src_proj_words.val = [])
    {w v : Std.U32} (hw : w ∈ st1.terms.val) (hval : ar1.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val := by
  have hpwIn0 : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length := by
    intro q hq; rw [hpw0] at hq; cases hq
  have htts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts h hov htIn0 hpwIn0
  rcases htts.2.1 w hw with h0 | ⟨q, hq, hqw⟩
  · exact h0
  · exfalso
    rcases htts.2.2.2.2.2 q hq with hq0 | ⟨_, _, _, _, a, hld⟩
    · rw [hpw0] at hq0; cases hq0
    · rw [hqw, hval] at hld; cases hld

end BeamcProofs.CertCheck.TermsVal
