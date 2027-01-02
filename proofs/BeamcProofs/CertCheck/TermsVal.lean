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

/-- `finish_barrier` only adds nodes from `terms` (or `name_known`, which never adds `.Val`)
to `st.terms`, modulo the pre-barrier `barrier_gc_step`. -/
theorem terms_val_of_finish_barrier {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {s : opt_verify.seg.Segment} {st st' : certcheck_mach.MState}
    {step : Std.U32} {results terms : Aeneas.Std.Slice Std.U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    {w v : Std.U32}
    (hgc_val : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) →
      ∀ w v, w ∈ st1.terms.val → ar1.nodes.val[w.val]? = some (.Val v) →
      w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v))
    (hgc_pre : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) →
      ar1.nodes.val <+: ar'.nodes.val)
    (hlt_w : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) →
      w.val < ar1.nodes.val.length)
    (hw : w ∈ st'.terms.val) (hval : ar'.nodes.val[w.val]? = some (.Val v)) :
    (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨ w ∈ terms.val := by
  unfold certcheck_mach.finish_barrier at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨stp, hstp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hil, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp
  have hstps : s.steps.val[step.val]? = some stp := by
    have hiv : i.val = step.val := by
      have : i = UScalar.cast .Usize step := Result.ok_injective hi.symm
      subst this; simp
    rw [← hiv]
    exact List.getElem?_eq_some_iff.mpr ⟨hil, estp.symm⟩
  try dsimp only at h
  obtain ⟨bw, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases bw with
  | false => simp at h
  | true =>
  try simp only [↓reduceIte] at h
  obtain ⟨⟨ws, k, ok1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = ok (true, ar', st', cur') at h
  split at h
  · rename_i hok1; subst hok1
    change (if k = results.len then _ else _) = ok (true, ar', st', cur') at h
    split at h
    · try dsimp only at h
      obtain ⟨⟨o, ar1, st1⟩, hg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o with
      | none => simp at h
      | some c =>
        try dsimp only at h
        obtain ⟨nc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2a, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st2, hst2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨cm, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨v', hv', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨ar2, st3⟩, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨v1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        have hst3_terms : st3.terms = v' := by
          unfold certcheck_mach.finish_barrier_loop2 at h2
          refine BeamcProofs.Opt.Escape.loop_success _
            (fun x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Std.Usize => x.2.1.terms = v')
            (fun r : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState => r.2.terms = v')
            ?_ ?_ _ _ rfl h2
          · rintro ⟨a, ss, j⟩ y' htm step
            unfold certcheck_mach.finish_barrier_loop2.body at step; try dsimp only at step
            split at step
            · split at step
              · obtain ⟨w', -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨ss1, hss1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                cases Result.ok_injective step
                have htm1 : ss1.terms = ss.terms := by
                  cases hl : w'.loc <;> rw [hl] at hss1
                  · dsimp only at hss1
                    unfold certcheck_mach.reg_set at hss1
                    obtain ⟨_, -, hss1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hss1
                    try dsimp only at hss1
                    split at hss1
                    · obtain ⟨⟨k, _⟩, -, hss1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hss1
                      change (if k = _ then _ else _) = _ at hss1
                      split at hss1
                      · obtain ⟨⟨⟨_, _⟩, _⟩, -, hss1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hss1
                        cases Result.ok_injective hss1; rfl
                      · obtain ⟨_, -, hss1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hss1
                        cases Result.ok_injective hss1; rfl
                    · obtain ⟨_, -, hss1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hss1
                      cases Result.ok_injective hss1; rfl
                  · dsimp only at hss1; cases Result.ok_injective hss1; rfl
                  · dsimp only at hss1; cases Result.ok_injective hss1; rfl
                exact htm1.trans htm
              · cases Result.ok_injective step
            · cases Result.ok_injective step
          · rintro ⟨a, ss, j⟩ y' htm step
            unfold certcheck_mach.finish_barrier_loop2.body at step; try dsimp only at step
            split at step
            · split at step
              · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                cases Result.ok_injective step
              · cases Result.ok_injective step; exact htm
            · cases Result.ok_injective step; exact htm
        have hwv' : w ∈ v'.val := by simpa [hst3_terms] using hw
        have hv'_eq : v'.val = st2.terms.val ++ terms.val :=
          BeamcProofs.CertCheck.FinishBarrier.loop1_zero hv'
        rcases List.mem_append.mp (hv'_eq ▸ hwv') with hst2_mem | hterm_mem
        · rcases BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2 with ⟨_, _, _, _, est2⟩
          have hw2a : w ∈ st2a.terms.val := by rwa [est2] at hst2_mem
          have hpre1 : ar1.nodes.val <+: ar2.nodes.val := hgc_pre stp c ar1 st1 (alloc.vec.Vec.deref ws) hstps hg
          have hval1 : ar1.nodes.val[w.val]? = some (.Val v) := by
            have hlt1 : w.val < ar1.nodes.val.length := hlt_w stp c ar1 st1 (alloc.vec.Vec.deref ws) hstps hg
            cases hg1 : ar1.nodes.val[w.val]? with
            | none => rw [List.getElem?_eq_none_iff] at hg1; omega
            | some n1 =>
              have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre1 hg1
              rw [hval] at this; cases this; rfl
          have hw1 : w ∈ st1.terms.val := by
            split at hnk
            · exact name_known_terms_val hnk hw2a hval1
            · rw [(Result.ok_injective hnk).symm] at hw2a; exact hw2a
          exact .inl (hgc_val stp c ar1 st1 (alloc.vec.Vec.deref ws) hstps hg w v hw1 hval1)
        · exact .inr hterm_mem
    · simp at h
  · simp at h

/-- A barrier `tgt_event` only introduces `.Val` nodes into `st2.terms` from `st.terms`
or from the barrier's `terms` (subset of `res`). -/
theorem terms_val_of_tgt_event_bar {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hov : ar2.overflow = false)
    {w v : Std.U32} (hw : w ∈ st2.terms.val) (hval : ar2.nodes.val[w.val]? = some (.Val v))
    (htB : ∀ vals ar1 (res : alloc.vec.Vec Std.U32) terms arB stB psMid psAsp,
      EventBarrier.BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 →
      psMid.src_proj_words.val = [] →
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
      (∀ t ∈ stB.terms.val, t.val < arB.nodes.val.length) ∧
      ((∀ t ∈ stB.terms.val, ∀ u, arB.nodes.val[t.val]? = some (.Val u) →
        (t ∈ st.terms.val ∧ ar.nodes.val[t.val]? = some (.Val u)) ∨ t ∈ res.val))) :
    (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨
      ∃ res : alloc.vec.Vec Std.U32, w ∈ res.val := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hasp⟩ :=
    EventBarrier.barParts_of h
  obtain ⟨htInB, hsubB⟩ := htB vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp
  have hwB : w ∈ stB.terms.val :=
    terms_val_of_apply_src_projs hasp hov htInB hpw0 hw hval
  have hpreB : arB.nodes.val <+: ar2.nodes.val :=
    (BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp).1
  have hvalB : arB.nodes.val[w.val]? = some (.Val v) := by
    have hltB := htInB w hwB
    cases hg : arB.nodes.val[w.val]? with
    | none => rw [List.getElem?_eq_none_iff] at hg; omega
    | some n =>
      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpreB hg
      rw [hval] at this; cases this; rfl
  rcases hsubB w hwB v hvalB with h0 | hres
  · exact .inl h0
  · exact .inr ⟨res, hres⟩

end BeamcProofs.CertCheck.TermsVal
