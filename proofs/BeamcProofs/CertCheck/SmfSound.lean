import BeamcProofs.CertCheck.SrcMustFacts
import BeamcProofs.CertCheck.ArenaFactsOk
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.InstrSymGrows
import BeamcProofs.RouteB.Checker.DeriveFrame

-- ===== SmfSound.lean =====
/-!
# Soundness of `smf_take_branch` and `maybe_advance_smf`

`advance_smf_after_branch` runs on an isolated `Arena.snapshot` and only ever mutates
`st.tags` / `st.sizes` via `smf_take_branch`, which delegates straight to
`src_must_facts_from` (`src_must_facts_loop0_sound` in `SrcMustFacts.lean`).

This module transports `TagsSound` / `SizesSound` across:
- arena prefix extension (`TagsSound.of_prefix` / `SizesSound.of_prefix`),
- `smf_take_branch` (`smf_take_branch_sound`), and
- `maybe_advance_smf` (`maybe_advance_smf_sound`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.SrcMustFacts
  (TagsSound SizesSound PrefixSound OnlyFactsChanged OnlyTermsBelow
   src_must_facts_loop0_sound)

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

private theorem bind_ok_3 {α β γ δ} {x : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c⟩, hx, h⟩ := h; exact ⟨a, b, c, hx, h⟩

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

/-- `TagsSound` is preserved when the arena grows (prefix extension). -/
theorem TagsSound.mono_prefix {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 : certcheck_mach.MState} {ev : Std.U32 → Option FullVal}
    {tags : List (Std.U32 × Std.U64)}
    (pre : ar0.nodes.val <+: ar.nodes.val)
    (hs : TagsSound ar0 st0 ev tags) :
    TagsSound ar st0 ev tags := by
  intro e he
  rcases hs e he with h | ⟨hm, ov, hnode, hne, hnr, hp⟩
  · exact .inl h
  · refine .inr ⟨hm, ov, ?_, hne, hnr, hp⟩
    obtain ⟨t, ht⟩ := pre
    have hlt : e.1.val < ar0.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
    rw [← ht, List.getElem?_append_left hlt]
    exact hnode

/-- `SizesSound` is preserved when the arena grows (prefix extension). -/
theorem SizesSound.mono_prefix {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 : certcheck_mach.MState} {ev : Std.U32 → Option FullVal}
    {sizes : List (Std.U32 × Std.I64)}
    (pre : ar0.nodes.val <+: ar.nodes.val)
    (hs : SizesSound ar0 st0 ev sizes) :
    SizesSound ar st0 ev sizes := by
  intro e he
  rcases hs e he with h | ⟨hpos, hm, ov, hnode, hne, hnr, hsz⟩
  · exact .inl h
  · refine .inr ⟨hpos, hm, ov, ?_, hne, hnr, hsz⟩
    obtain ⟨t, ht⟩ := pre
    have hlt : e.1.val < ar0.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
    rw [← ht, List.getElem?_append_left hlt]
    exact hnode

/-- `TagsSound` only inspects `ar.nodes` at indices in `st0.terms`. -/
theorem TagsSound.of_prefix {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 : certcheck_mach.MState} {ev : Std.U32 → Option FullVal}
    {tags : List (Std.U32 × Std.U64)}
    (pre : ar0.nodes.val <+: ar.nodes.val)
    (hterm : ∀ w ∈ st0.terms.val, w.val < ar0.nodes.val.length)
    (hs : TagsSound ar st0 ev tags) :
    TagsSound ar0 st0 ev tags := by
  intro e he
  rcases hs e he with h | ⟨hm, ov, hnode, hne, hnr, hp⟩
  · exact .inl h
  · refine .inr ⟨hm, ov, ?_, hne, hnr, hp⟩
    have hlt := hterm e.1 hm
    obtain ⟨t, ht⟩ := pre
    have heq : ar.nodes.val[e.1.val]? = ar0.nodes.val[e.1.val]? := by
      rw [← ht, List.getElem?_append_left hlt]
    rw [heq] at hnode
    exact hnode

/-- `SizesSound` only inspects `ar.nodes` at indices in `st0.terms`. -/
theorem SizesSound.of_prefix {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 : certcheck_mach.MState} {ev : Std.U32 → Option FullVal}
    {sizes : List (Std.U32 × Std.I64)}
    (pre : ar0.nodes.val <+: ar.nodes.val)
    (hterm : ∀ w ∈ st0.terms.val, w.val < ar0.nodes.val.length)
    (hs : SizesSound ar st0 ev sizes) :
    SizesSound ar0 st0 ev sizes := by
  intro e he
  rcases hs e he with h | ⟨hpos, hm, ov, hnode, hne, hnr, hsz⟩
  · exact .inl h
  · refine .inr ⟨hpos, hm, ov, ?_, hne, hnr, hsz⟩
    have hlt := hterm e.1 hm
    obtain ⟨t, ht⟩ := pre
    have heq : ar.nodes.val[e.1.val]? = ar0.nodes.val[e.1.val]? := by
      rw [← ht, List.getElem?_append_left hlt]
    rw [heq] at hnode
    exact hnode

/-- `node_orig_val` returns either `NONE` or the original SSA value id of a `Node.Val`. -/
theorem node_orig_val_cases {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w ov : Std.U32}
    (h : certcheck_mach.path_check.node_orig_val ar w = ok ov) :
    ov = ssa_sym.sym.NONE ∨
      (w ≠ ssa_sym.sym.NONE ∧ ar.nodes.val[w.val]? = some (.Val ov)) := by
  unfold certcheck_mach.path_check.node_orig_val at h
  by_cases hw : w = ssa_sym.sym.NONE
  · simp [hw] at h
    exact .inl h.symm
  · have hne : (w != ssa_sym.sym.NONE) = true := by simpa [bne_iff_ne] using hw
    rw [if_pos hne] at h
    rw [bind_eq_ok] at h
    obtain ⟨n, hn, h⟩ := h
    have hget := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
    cases n <;> simp only at h
    case Val orig_u =>
      have := Result.ok_injective h
      subst this
      exact .inr ⟨hw, hget⟩
    all_goals
      have := Result.ok_injective h
      exact .inl this.symm

/-- Soundness of `smf_take_branch` when its target block entry satisfies `PrefixSound.At`. -/
theorem smf_take_branch_sound
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st0 st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    {ev : Std.U32 → Option FullVal}
    (ps : PrefixSound f ev)
    (htm : st.terms = st0.terms) (hraw : st.raw = st0.raw)
    (ht : TagsSound ar st0 ev st.tags.val)
    (hz : SizesSound ar st0 ev st.sizes.val)
    (hbranch : ∀ (aliases : alloc.vec.Vec (Std.U32 × Std.U32)),
      ps.At next_blk.val 0 aliases.val)
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    ar' = ar ∧
    TagsSound ar st0 ev st'.tags.val ∧
    SizesSound ar st0 ev st'.sizes.val := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
    exact ⟨rfl, ht, hz⟩
  · rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h
      obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
      exact ⟨rfl, ht, hz⟩
    · split at h
      · have hr := Result.ok_injective h
        obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
        exact ⟨rfl, ht, hz⟩
      · rw [bind_eq_ok] at h; obtain ⟨sb, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
          exact ⟨rfl, ht, hz⟩
        · rw [bind_eq_ok] at h; obtain ⟨vals, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨ia0, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, -, h⟩ := h
          change (do
            let i7 ← smf.dec + 1#usize
            let i8 ← smf.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f st next_blk ia1
            ok (true, ar, st1, { smf with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨st1, hsf, h⟩ := h
          have hr := Result.ok_injective h
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
          unfold certcheck_mach.path_check.src_must_facts_from at hsf
          have hs := src_must_facts_loop0_sound ps htm hraw ht hz (fun _ => hbranch ia1) hsf
          exact ⟨rfl, hs.1, hs.2⟩

/-- `maybe_advance_smf_loop` leaves `MState` untouched (only clears `env` entries `>= n`). -/
theorem maybe_advance_smf_sound
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    {ev : Std.U32 → Option FullVal}
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hadv : ∀ ar_smf ar1 st1 smf1 w1,
      certcheck_mach.path_check.advance_smf_after_branch ar_smf f pc px ps st smf work =
        ok (ar1, st1, smf1, w1) →
      TagsSound ar st0 ev st1.tags.val ∧ SizesSound ar st0 ev st1.sizes.val)
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    TagsSound ar st0 ev st'.tags.val ∧ SizesSound ar st0 ev st'.sizes.val := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        exact ⟨ht0, hz0⟩
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, -, h⟩ := h
        obtain ⟨ar1, st1, smf1, w1', hab, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, b, v⟩, -, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        exact hadv _ _ _ _ _ hab
    · have hr := Result.ok_injective h
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
      exact ⟨ht0, hz0⟩
  · have hr := Result.ok_injective h
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
    exact ⟨ht0, hz0⟩

/-- `advance_smf_after_branch_loop0` preserves `TagsSound` and `SizesSound` across all steps,
given arena prefix growth for `instr_sym` / `justifies` and soundness for `smf_take_branch`. -/
theorem advance_smf_after_branch_loop0_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work : Std.U64}
    {n0 hops steps : Std.Usize} {pause : Bool}
    {ev : Std.U32 → Option FullVal}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 : certcheck_mach.MState}
    {bi idx dec : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32} {work1 : Std.U64}
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hstep : ∀ a s sm ins r a' s' sm',
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_step_instr a f ps s sm ins = ok (r, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val)
    (hjust : ∀ a d cn fl w b a' w',
      certcheck_mach.path_check.justifies a ps px d cn fl w = ok (b, a', w') →
      a.nodes.val <+: a'.nodes.val)
    (htake : ∀ a s sm i7 s1 took a' s' sm',
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar1, st1, bi, idx, dec, bar, done1, env, work1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ st1.terms = st0.terms ∧ st1.raw = st0.raw ∧
      TagsSound ar1 st0 ev st1.tags.val ∧ SizesSound ar1 st0 ev st1.sizes.val := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => ar.nodes.val <+: x.1.nodes.val ∧ x.2.1.terms = st0.terms ∧ x.2.1.raw = st0.raw ∧
      TagsSound x.1 st0 ev x.2.1.tags.val ∧ SizesSound x.1 st0 ev x.2.1.sizes.val)
    (fun r => ar.nodes.val <+: r.1.nodes.val ∧ r.2.1.terms = st0.terms ∧ r.2.1.raw = st0.raw ∧
      TagsSound r.1 st0 ev r.2.1.tags.val ∧ SizesSound r.1 st0 ev r.2.1.sizes.val)
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar1, st1, bi, idx, dec, bar, done1, env, work1)
    ⟨List.prefix_refl _, htm0, hraw0, ht0, hz0⟩ h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ ⟨hpre, htm, hraw, ht, hz⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hpre htm hraw ht hz step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨r, a1', s1', sm1', hsi, step⟩ := bind_ok_4 step
                  obtain ⟨hp', htm', hraw', ht', hz'⟩ := hstep _ _ _ _ _ _ _ _ htm hraw ht hz hsi
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
                    exact ⟨hpre.trans hp', htm', hraw', ht', hz'⟩
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩ <;>
                      (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                       obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr;
                       exact ⟨hpre.trans hp', htm', hraw', ht', hz'⟩)
                · generalize b.term = tm at step
                  cases tm
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                      · rw [bind_eq_ok] at step; obtain ⟨arm, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                        · rw [bind_eq_ok] at step; obtain ⟨i6, -, step⟩ := step
                          rw [bind_eq_ok] at step; obtain ⟨cond_node, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                          · rw [bind_eq_ok] at step; obtain ⟨d, -, step⟩ := step
                            obtain ⟨b1, ar1', work1', hj, step⟩ := bind_ok_3 step
                            have hjp := hjust _ _ _ _ _ _ _ _ hj
                            have hpre := hpre.trans hjp
                            have ht := TagsSound.mono_prefix hjp ht
                            have hz := SizesSound.mono_prefix hjp hz
                            rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                              · rw [bind_eq_ok] at step; obtain ⟨b2, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨ar2', st1', smf1', took, hbr, step⟩ := bind_ok_4 step
                                  have hinv' : ar.nodes.val <+: ar2'.nodes.val ∧ st1'.terms = st0.terms ∧
                                      st1'.raw = st0.raw ∧ TagsSound ar2' st0 ev st1'.tags.val ∧
                                      SizesSound ar2' st0 ev st1'.sizes.val := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [bind_eq_ok] at hbr; obtain ⟨i7, -, hbr⟩ := hbr;
                                       obtain ⟨t1, a3, s2m, sm2m, htb, hbr⟩ := bind_ok_4 hbr;
                                       have hr := Result.ok_injective hbr;
                                       obtain ⟨rfl, rfl, -, -⟩ := Prod.mk.inj hr;
                                       obtain ⟨hp', htm', hraw', ht', hz'⟩ := htake _ _ _ _ _ _ _ _ _ htm hraw ht hz htb;
                                       exact ⟨hpre.trans hp', htm', hraw', ht', hz'⟩)
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact hinv'
                                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact hinv'
                                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                  obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                              obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr; exact ⟨hpre, htm, hraw, ht, hz⟩
                  all_goals
                    repeat' first
                      | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr;
                         exact ⟨hpre, htm, hraw, ht, hz⟩)
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (rw [bind_eq_ok] at step;
                         first
                           | (obtain ⟨⟨_, _⟩, -, step⟩ := step)
                           | (obtain ⟨_, -, step⟩ := step))
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r ⟨hpre, htm, hraw, ht, hz⟩ step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hpre htm hraw ht hz step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · nomatch Result.ok_injective step
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · nomatch Result.ok_injective step
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · cases (Result.ok_injective step)
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩ <;> cases (Result.ok_injective step)
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact ⟨hpre, htm, hraw, ht, hz⟩
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact ⟨hpre, htm, hraw, ht, hz⟩
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact ⟨hpre, htm, hraw, ht, hz⟩
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact ⟨hpre, htm, hraw, ht, hz⟩

/-- Wrapper around `advance_smf_after_branch_loop0_sound` for `advance_smf_after_branch`. -/
theorem advance_smf_after_branch_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st0 st : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work : Std.U64}
    {ev : Std.U32 → Option FullVal}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 : certcheck_mach.MState}
    {smf1 : certcheck_mach.path_check.SmfCur} {work1 : Std.U64}
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 ev st.tags.val)
    (hz0 : SizesSound ar st0 ev st.sizes.val)
    (hstep : ∀ a s sm ins r a' s' sm',
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_step_instr a f ps s sm ins = ok (r, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val)
    (hjust : ∀ a d cn fl w b a' w',
      certcheck_mach.path_check.justifies a ps px d cn fl w = ok (b, a', w') →
      a.nodes.val <+: a'.nodes.val)
    (htake : ∀ a s sm i7 s1 took a' s' sm',
      s.terms = st0.terms → s.raw = st0.raw →
      TagsSound a st0 ev s.tags.val → SizesSound a st0 ev s.sizes.val →
      certcheck_mach.path_check.smf_take_branch a f pc s sm i7 s1 = ok (took, a', s', sm') →
      a.nodes.val <+: a'.nodes.val ∧ s'.terms = st0.terms ∧ s'.raw = st0.raw ∧
        TagsSound a' st0 ev s'.tags.val ∧ SizesSound a' st0 ev s'.sizes.val)
    (h : certcheck_mach.path_check.advance_smf_after_branch ar f pc px ps st smf work =
      ok (ar1, st1, smf1, work1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ st1.terms = st0.terms ∧ st1.raw = st0.raw ∧
      TagsSound ar1 st0 ev st1.tags.val ∧ SizesSound ar1 st0 ev st1.sizes.val := by
  unfold certcheck_mach.path_check.advance_smf_after_branch at h
  dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨a1, s2, bi, idx, dec, bar, dn, env, w2⟩, hl, h⟩ := h
  have hr := Result.ok_injective h
  obtain ⟨rfl, rfl, -, rfl⟩ := Prod.mk.inj hr
  exact advance_smf_after_branch_loop0_sound htm0 hraw0 ht0 hz0 hstep hjust htake hl

end BeamcProofs.CertCheck.SmfSound

-- ===== SmfAt.lean =====
/-!
# Specifications for `smf_cur_init`, `maybe_advance_smf_loop`, and `smf_take_branch` loops

Small loop-invariant specifications connecting the extracted Aeneas functions to the
`SmfEnvSound` invariant needed to discharge `PrefixSound` for `smf_take_branch_sound`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfAt

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction ValId)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.SmfSound (node_orig_val_cases)

private theorem cast_u32_usize_val {u : Std.U32} {v : Std.Usize}
    (h : lift (UScalar.cast .Usize u) = ok v) : v.val = u.val := by
  have := Result.ok_injective h
  rw [← this]
  exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize u

private theorem add1_usize {i j : Std.Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

/-- Every non-`NONE` entry of `smf_cur_init_loop`'s output came from `st.terms` with
`ar.nodes.val[w.val]? = some (.Val ov)` and `ov.val = u`. -/
theorem smf_cur_init_loop_spec
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {env env' : alloc.vec.Vec Std.U32} {i : Std.Usize}
    (h0 : ∀ (u : Nat) (w : Std.U32), env.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      w ∈ st.terms.val ∧ ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u)
    (h : certcheck_mach.path_check.smf_cur_init_loop ar st env i = ok env') :
    ∀ (u : Nat) (w : Std.U32), env'.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      w ∈ st.terms.val ∧ ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u := by
  unfold certcheck_mach.path_check.smf_cur_init_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.smf_cur_init_loop.body ar st x.1 x.2)
    (fun x => ∀ (u : Nat) (w : Std.U32), x.1.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      w ∈ st.terms.val ∧ ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u)
    (fun r => ∀ (u : Nat) (w : Std.U32), r.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      w ∈ st.terms.val ∧ ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u)
    ?_ ?_ (env, i) env' h0 h
  · rintro ⟨e1, i1⟩ ⟨e2, i2⟩ hinv step
    unfold certcheck_mach.path_check.smf_cur_init_loop.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨w0, hw0_idx, step⟩ := step
      obtain ⟨hw0_lt, hw0_eq⟩ := vidx_ok _ _ _ hw0_idx
      have hw0_mem : w0 ∈ st.terms.val := by
        rw [hw0_eq]; exact List.getElem_mem hw0_lt
      rw [bind_eq_ok] at step; obtain ⟨n, hn, step⟩ := step
      have hget := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      rw [bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      cases n
      case Val ov =>
        dsimp only at he1'
        rw [bind_eq_ok] at he1'; obtain ⟨u0, hu0, he1'⟩ := he1'
        have hu0_val : u0.val = ov.val := cast_u32_usize_val hu0
        rw [ite_eq_iff] at he1'; rcases he1' with ⟨hult, he1'⟩ | ⟨_, he1'⟩
        · rw [bind_eq_ok] at he1'; obtain ⟨u1, hu1, he1'⟩ := he1'
          have hu1_val : u1.val = ov.val := cast_u32_usize_val hu1
          rw [bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hmut, he1'⟩ := he1'
          have hback := Result.ok_injective he1'
          subst hback
          intro u w he hwne
          have hset : (back w0).val = e1.val.set u1.val w0 :=
            (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 w0
          rw [hset] at he
          by_cases heq : u = u1.val
          · subst heq
            have hlt' : u1.val < e1.val.length := by simpa [hu1_val, hu0_val] using hult
            have : w0 = w := by simpa [List.getElem?_set_self hlt'] using he
            subst this
            exact ⟨hw0_mem, ov, hget, hu1_val.symm⟩
          · rw [List.getElem?_set_ne (Ne.symm heq)] at he
            exact hinv u w he hwne
        · have := Result.ok_injective he1'; subst this
          exact hinv
      all_goals
        dsimp only at he1'
        have := Result.ok_injective he1'; subst this
        exact hinv
    · nomatch Result.ok_injective step
  · rintro ⟨e1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.smf_cur_init_loop.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

/-- Every non-`NONE` entry of `smf_cur_init`'s output came from `st.terms` with
`ar.nodes.val[w.val]? = some (.Val ov)` and `ov.val = u`. -/
theorem smf_cur_init_spec
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction} {st : certcheck_mach.MState}
    {start_blk : Std.Usize} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {smf : certcheck_mach.path_check.SmfCur}
    (h : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf) :
    ∀ (u : Nat) (w : Std.U32), smf.env.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      w ∈ st.terms.val ∧ ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u := by
  unfold certcheck_mach.path_check.smf_cur_init at h
  rw [bind_eq_ok] at h; obtain ⟨env0, henv0, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨env1, henv1, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
  have h0 : ∀ (u : Nat) (w : Std.U32), env0.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      w ∈ st.terms.val ∧ ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u := by
    intro u w hu hwne
    have hrep := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len f.val_types) ssa_sym.sym.NONE rfl
    rw [henv0] at hrep
    have hall : ∀ x ∈ env0.val, x = ssa_sym.sym.NONE := by
      have hlen : env0.val = List.replicate (alloc.vec.Vec.len f.val_types).val ssa_sym.sym.NONE := by
        simpa [alloc.vec.Vec.new, List.resize] using hrep
      intro x hx
      rw [hlen] at hx
      exact List.eq_of_mem_replicate hx
    exact absurd (hall w (List.mem_of_getElem? hu)) hwne
  have h1 := smf_cur_init_loop_spec h0 henv1
  split at h
  · have hr := Result.ok_injective h; subst hr; exact h1
  · rw [bind_eq_ok] at h; obtain ⟨i0, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨i1, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h; subst hr; exact h1
    · dsimp only at h
      split at h
      · have hr := Result.ok_injective h; subst hr; exact h1
      · rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
        have hr := Result.ok_injective h; subst hr; exact h1

/-- `maybe_advance_smf_loop` leaves `bi`, `idx`, `dec`, `done` unchanged and only clears `env`
entries `>= n` back to `NONE`. -/
theorem maybe_advance_smf_loop_spec
    {smf : certcheck_mach.path_check.SmfCur} {n : Std.Usize}
    {bi idx dec bar : Std.Usize} {dn : Bool} {env' : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.maybe_advance_smf_loop smf n 0#usize = ok (bi, idx, dec, bar, dn, env')) :
    bi = smf.bi ∧ idx = smf.idx ∧ dec = smf.dec ∧ dn = smf.done ∧
    ∀ (u : Nat) (w : Std.U32), env'.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      smf.env.val[u]? = some w ∧ w.val < n.val := by
  unfold certcheck_mach.path_check.maybe_advance_smf_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.path_check.SmfCur × Std.Usize) =>
      certcheck_mach.path_check.maybe_advance_smf_loop.body n x.1 x.2)
    (fun x => x.1.bi = smf.bi ∧ x.1.idx = smf.idx ∧ x.1.dec = smf.dec ∧ x.1.done = smf.done ∧
      (∀ (u : Nat) (w : Std.U32), x.1.env.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
        smf.env.val[u]? = some w ∧ (u < x.2.val → w.val < n.val)))
    (fun r => r.1 = smf.bi ∧ r.2.1 = smf.idx ∧ r.2.2.1 = smf.dec ∧ r.2.2.2.2.1 = smf.done ∧
      ∀ (u : Nat) (w : Std.U32), r.2.2.2.2.2.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
        smf.env.val[u]? = some w ∧ w.val < n.val)
    ?_ ?_ (smf, 0#usize) (bi, idx, dec, bar, dn, env')
    ⟨rfl, rfl, rfl, rfl, fun u w h1 h2 => ⟨h1, by intro hu; exact absurd hu (by simp)⟩⟩ h
  · rintro ⟨s1, i1⟩ ⟨s2, i2⟩ ⟨hbi, hidx, hdec, hdn, henv⟩ step
    unfold certcheck_mach.path_check.maybe_advance_smf_loop.body at step
    dsimp only at hbi hidx hdec hdn henv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨w0, hw0_idx, step⟩ := step
      obtain ⟨hw0_lt, hw0_eq⟩ := vidx_ok _ _ _ hw0_idx
      rw [bind_eq_ok] at step; obtain ⟨v, hv, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', hi2, step⟩ := step
      have hi2_val : i2'.val = i1.val + 1 := add1_usize hi2
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      refine ⟨hbi, hidx, hdec, hdn, fun u w he hwne => ?_⟩
      rw [ite_eq_iff] at hv; rcases hv with ⟨hne, hv⟩ | ⟨hnone, hv⟩
      · rw [bind_eq_ok] at hv; obtain ⟨i2c, hi2c, hv⟩ := hv
        have hi2c_val : i2c.val = w0.val := cast_u32_usize_val hi2c
        rw [ite_eq_iff] at hv; rcases hv with ⟨hge, hv⟩ | ⟨hwnlt, hv⟩
        · rw [bind_eq_ok] at hv; obtain ⟨⟨_, back⟩, hmut, hv⟩ := hv
          have := Result.ok_injective hv; subst this
          have hset : (back ssa_sym.sym.NONE).val = s1.env.val.set i1.val ssa_sym.sym.NONE :=
            (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 ssa_sym.sym.NONE
          rw [hset] at he
          by_cases heq : u = i1.val
          · subst heq
            have : ssa_sym.sym.NONE = w := by simpa [List.getElem?_set_self hw0_lt] using he
            exact absurd this.symm hwne
          · rw [List.getElem?_set_ne (Ne.symm heq)] at he
            obtain ⟨h0, hlt0⟩ := henv u w he hwne
            exact ⟨h0, fun hu => hlt0 (by omega)⟩
        · have := Result.ok_injective hv; subst this
          obtain ⟨h0, hlt0⟩ := henv u w he hwne
          refine ⟨h0, fun hu => ?_⟩
          by_cases heq : u = i1.val
          · subst heq
            have : w0 = w := by
              rw [List.getElem?_eq_getElem hw0_lt, ← hw0_eq] at he
              exact Option.some.inj he
            subst this
            have : ¬ i2c.val ≥ n.val := hwnlt
            omega
          · exact hlt0 (by omega)
      · have := Result.ok_injective hv; subst this
        obtain ⟨h0, hlt0⟩ := henv u w he hwne
        refine ⟨h0, fun hu => ?_⟩
        by_cases heq : u = i1.val
        · subst heq
          have : w0 = w := by
            rw [List.getElem?_eq_getElem hw0_lt, ← hw0_eq] at he
            exact Option.some.inj he
          subst this
          exact absurd (UScalar.eq_of_val_eq (by simpa using hnone)) hwne
        · exact hlt0 (by omega)
    · nomatch Result.ok_injective step
  · rintro ⟨s1, i1⟩ r ⟨hbi, hidx, hdec, hdn, henv⟩ step
    unfold certcheck_mach.path_check.maybe_advance_smf_loop.body at step
    dsimp only at hbi hidx hdec hdn henv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      refine ⟨hbi, hidx, hdec, hdn, fun u w he hwne => ?_⟩
      obtain ⟨h0, hlt0⟩ := henv u w he hwne
      have hult : u < s1.env.val.length := (List.getElem?_eq_some_iff.mp he).1
      have hlen_le : s1.env.val.length ≤ i1.val := by
        simpa [alloc.vec.Vec.len] using hge
      exact ⟨h0, hlt0 (by omega)⟩

private theorem cast_usize_u32_val {u : Std.Usize} {v : Std.U32}
    (hlt : u.val < 2 ^ UScalarTy.U32.numBits)
    (h : lift (UScalar.cast .U32 u) = ok v) : v.val = u.val := by
  have := Result.ok_injective h
  rw [← this, UScalar.cast_val_eq .U32 u, Nat.mod_eq_of_lt hlt]

/-- `env_get` returns `s.val[u.val]?` when non-`NONE`. -/
theorem env_get_spec {s : Slice Std.U32} {u : Std.Usize} {w : Std.U32}
    (h : certcheck_mach.path_check.env_get s u = ok w) :
    (u.val < s.val.length ∧ s.val[u.val]? = some w) ∨ (s.val.length ≤ u.val ∧ w = ssa_sym.sym.NONE) := by
  unfold certcheck_mach.path_check.env_get at h
  rw [ite_eq_iff] at h; rcases h with ⟨hlt, h⟩ | ⟨hge, h⟩
  · have hlt' : u.val < s.val.length := by simpa [Slice.len] using hlt
    left; refine ⟨hlt', ?_⟩
    rw [Slice.index_usize] at h
    cases hg : s.val[u.val]? with
    | none => simp [hg] at h
    | some x =>
      simp [hg] at h
      exact congrArg some h
  · right; exact ⟨by simpa [Slice.len] using hge, (Result.ok_injective h).symm⟩

/-- Every element of `smf_take_branch_loop0`'s output equals `env[next_args[ai]]` (or `NONE`). -/
theorem smf_take_branch_loop0_spec
    {v : alloc.vec.Vec Std.U32} {next_args : Slice ValId}
    {vals vals' : alloc.vec.Vec Std.U32} {ai : Std.Usize}
    (h0 : ∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
      ∃ u : ValId, next_args.val[j]? = some u ∧ v.val[u.val]? = some w)
    (hlen0 : vals.val.length = ai.val)
    (h : certcheck_mach.path_check.smf_take_branch_loop0 v next_args vals ai = ok vals') :
    ∀ (j : Nat) (w : Std.U32), vals'.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
      ∃ u : ValId, next_args.val[j]? = some u ∧ v.val[u.val]? = some w := by
  unfold certcheck_mach.path_check.smf_take_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop0.body v next_args x.1 x.2)
    (fun x => x.1.val.length = x.2.val ∧
      ∀ (j : Nat) (w : Std.U32), x.1.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
        ∃ u : ValId, next_args.val[j]? = some u ∧ v.val[u.val]? = some w)
    (fun r => ∀ (j : Nat) (w : Std.U32), r.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
      ∃ u : ValId, next_args.val[j]? = some u ∧ v.val[u.val]? = some w)
    ?_ ?_ (vals, ai) vals' ⟨hlen0, h0⟩ h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨hlen1, hinv⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop0.body at step
    dsimp only at hlen1 hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨u, hu, step⟩ := step
      have hu_val : u.val = vi.val := cast_u32_usize_val hu
      rw [bind_eq_ok] at step; obtain ⟨w0, hw0, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hi2_val : i2'.val = i1.val + 1 := add1_usize hi2'
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      have hv1_eq : v1'.val = v1.val ++ [w0] := BeamcProofs.CertCheck.WalkRecord.push_val hv1'
      have hvi_get : next_args.val[i1.val]? = some vi := by
        have hlt' : i1.val < next_args.val.length := by simpa [Slice.len] using hlt
        rw [Slice.index_usize] at hvi
        cases hg : next_args.val[i1.val]? with
        | none => simp [hg] at hvi
        | some x => simp [hg] at hvi; exact congrArg some hvi
      refine ⟨by rw [hv1_eq, List.length_append, List.length_singleton, hlen1, hi2_val], fun j w hj hwne => ?_⟩
      rw [hv1_eq] at hj
      by_cases heq : j = v1.val.length
      · subst heq
        have hw_eq : w0 = w := by simpa using hj
        subst hw_eq
        rcases env_get_spec hw0 with ⟨_, hget⟩ | ⟨_, rfl⟩
        · exact ⟨vi, by rw [hlen1]; exact hvi_get, by simpa [hu_val, alloc.vec.Vec.deref] using hget⟩
        · exact absurd rfl hwne
      · by_cases hltj : j < v1.val.length
        · rw [List.getElem?_append_left hltj] at hj
          exact hinv j w hj hwne
        · rw [List.getElem?_append_right (by omega)] at hj
          have hge1 : [w0].length ≤ j - v1.val.length := by simp; omega
          rw [List.getElem?_eq_none hge1] at hj
          cases hj
    · nomatch Result.ok_injective step
  · rintro ⟨v1, i1⟩ r ⟨_, hinv⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop0.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

/-- Every alias `(ei, mapped)` produced by `smf_take_branch_loop1` is faithful to `env`:
either `mapped = NONE`, or `env.val[ei.val]? = some w` with `ar.nodes.val[w.val]? = some (.Val mapped)`. -/
theorem smf_take_branch_loop1_spec
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {v : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {ei : Std.Usize}
    (h0 : ∀ p ∈ al.val, p.2 = ssa_sym.sym.NONE ∨
      ∃ w, v.val[p.1.val]? = some w ∧ ar.nodes.val[w.val]? = some (.Val p.2))
    (hcov0 : ∀ (u : Nat) (w : Std.U32), u < ei.val → v.val[u]? = some w →
      (∃ p ∈ al.val, p.1.val = u) ∨ (∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u))
    (hlen : v.val.length ≤ ssa_sym.sym.NONE.val)
    (h : certcheck_mach.path_check.smf_take_branch_loop1 ar v al ei = ok al') :
    (∀ p ∈ al'.val, p.2 = ssa_sym.sym.NONE ∨
      ∃ w, v.val[p.1.val]? = some w ∧ ar.nodes.val[w.val]? = some (.Val p.2)) ∧
    (∀ (u : Nat) (w : Std.U32), v.val[u]? = some w →
      (∃ p ∈ al'.val, p.1.val = u) ∨ (∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u)) := by
  unfold certcheck_mach.path_check.smf_take_branch_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop1.body ar v x.1 x.2)
    (fun x =>
      (∀ p ∈ x.1.val, p.2 = ssa_sym.sym.NONE ∨
        ∃ w, v.val[p.1.val]? = some w ∧ ar.nodes.val[w.val]? = some (.Val p.2)) ∧
      (∀ (u : Nat) (w : Std.U32), u < x.2.val → v.val[u]? = some w →
        (∃ p ∈ x.1.val, p.1.val = u) ∨ (∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u)))
    (fun r =>
      (∀ p ∈ r.val, p.2 = ssa_sym.sym.NONE ∨
        ∃ w, v.val[p.1.val]? = some w ∧ ar.nodes.val[w.val]? = some (.Val p.2)) ∧
      (∀ (u : Nat) (w : Std.U32), v.val[u]? = some w →
        (∃ p ∈ r.val, p.1.val = u) ∨ (∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov.val = u)))
    ?_ ?_ (al, ei) al' ⟨h0, hcov0⟩ h
  · rintro ⟨a1, i1⟩ ⟨a2, i2⟩ ⟨hinv, hcov⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop1.body at step
    dsimp only at hinv hcov step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨w0, hw0_idx, step⟩ := step
      obtain ⟨hw0_lt, hw0_eq⟩ := vidx_ok _ _ _ hw0_idx
      rw [bind_eq_ok] at step; obtain ⟨mapped, hmap, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i1_32, hi1_32, step⟩ := step
      have hi1_lt_max : i1.val < 2 ^ UScalarTy.U32.numBits := by
        have hlt_v : i1.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
        exact lt_of_lt_of_le hlt_v (le_trans hlen (le_of_lt ssa_sym.sym.NONE.hBounds))
      have hi1_val : i1_32.val = i1.val := cast_usize_u32_val hi1_lt_max hi1_32
      rw [bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hi2_val : i2'.val = i1.val + 1 := add1_usize hi2'
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at ha1'; rcases ha1' with ⟨hne, ha1'⟩ | ⟨heq, ha1'⟩
      · rw [bind_eq_ok] at ha1'; obtain ⟨i2_32, hi2_32, ha1'⟩ := ha1'
        have hi2_32_val : i2_32.val = i1.val := cast_usize_u32_val hi1_lt_max hi2_32
        have ha_eq : a1'.val = a1.val ++ [(i2_32, mapped)] :=
          BeamcProofs.CertCheck.WalkRecord.push_val ha1'
        refine ⟨fun p hp => ?_, fun u w hu hw => ?_⟩
        · rw [ha_eq] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hinv p hp
          · rw [List.mem_singleton.mp hp]
            rcases node_orig_val_cases hmap with rfl | ⟨_, hn⟩
            · exact .inl rfl
            · exact .inr ⟨w0, by rw [hi2_32_val, List.getElem?_eq_getElem hw0_lt, ← hw0_eq], hn⟩
        · by_cases hequ : u = i1.val
          · subst hequ
            exact .inl ⟨(i2_32, mapped), by rw [ha_eq]; simp, hi2_32_val⟩
          · rcases hcov u w (by omega) hw with ⟨p, hp, hpu⟩ | hval
            · exact .inl ⟨p, by rw [ha_eq]; exact List.mem_append_left _ hp, hpu⟩
            · exact .inr hval
      · have := Result.ok_injective ha1'; subst this
        refine ⟨hinv, fun u w hu hw => ?_⟩
        by_cases hequ : u = i1.val
        · subst hequ
          have hw_eq : w0 = w := by
            rw [List.getElem?_eq_getElem hw0_lt, ← hw0_eq] at hw
            exact Option.some.inj hw
          subst hw_eq
          have hmv : mapped.val = i1.val := by
            have := congrArg UScalar.val (UScalar.eq_of_val_eq (by simpa using heq))
            rw [this, hi1_val]
          rcases node_orig_val_cases hmap with rfl | ⟨_, hn⟩
          · exfalso
            have hlt_v : i1.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
            have hmv' : ssa_sym.sym.NONE.val = i1.val := hmv
            omega
          · exact .inr ⟨mapped, hn, hmv⟩
        · exact hcov u w (by omega) hw
    · nomatch Result.ok_injective step
  · rintro ⟨a1, i1⟩ r ⟨hinv, hcov⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop1.body at step
    dsimp only at hinv hcov step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      refine ⟨hinv, fun u w hw => ?_⟩
      have hult : u < v.val.length := (List.getElem?_eq_some_iff.mp hw).1
      have hlen_le : v.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      exact hcov u w (by omega) hw

/-- `smf_take_branch_loop2` appends `(prm[pi], orig(vals[pi]))` to `init_aliases` and writes
`v[prm[pi]] := vals[pi]`, keeping `init_aliases` faithful to the updated `v` and keeping every
new non-`NONE` entry of `v` in the set of original `v` entries ∪ `vals`. -/
theorem smf_take_branch_loop2_spec
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec ValId} {vals : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {pi : Std.Usize}
    (h0 : ∀ (u : Nat) (w : Std.U32), v.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      (∃ ov, ar.nodes.val[w.val]? = some (.Val ov)) ∨ w ∈ vals.val)
    (hal0 : ∀ p ∈ al.val, p.2 = ssa_sym.sym.NONE ∨
      ∃ w : Std.U32, ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov = p.2)
    (h : certcheck_mach.path_check.smf_take_branch_loop2 ar v prm vals al pi = ok (v', al')) :
    (∀ p ∈ al'.val, p.2 = ssa_sym.sym.NONE ∨
      ∃ w : Std.U32, ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov = p.2) ∧
    (∀ (u : Nat) (w : Std.U32), v'.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
      (∃ ov, ar.nodes.val[w.val]? = some (.Val ov)) ∨ w ∈ vals.val) ∧
    (v'.val.length = v.val.length) := by
  unfold certcheck_mach.path_check.smf_take_branch_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop2.body ar prm vals x.1 x.2.1 x.2.2)
    (fun x =>
      (∀ p ∈ x.2.1.val, p.2 = ssa_sym.sym.NONE ∨
        ∃ w : Std.U32, ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov = p.2) ∧
      (∀ (u : Nat) (w : Std.U32), x.1.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
        (∃ ov, ar.nodes.val[w.val]? = some (.Val ov)) ∨ w ∈ vals.val) ∧
      x.1.val.length = v.val.length)
    (fun r =>
      (∀ p ∈ r.2.val, p.2 = ssa_sym.sym.NONE ∨
        ∃ w : Std.U32, ∃ ov, ar.nodes.val[w.val]? = some (.Val ov) ∧ ov = p.2) ∧
      (∀ (u : Nat) (w : Std.U32), r.1.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
        (∃ ov, ar.nodes.val[w.val]? = some (.Val ov)) ∨ w ∈ vals.val) ∧
      r.1.val.length = v.val.length)
    ?_ ?_ (v, al, pi) (v', al') ⟨hal0, h0, rfl⟩ h
  · rintro ⟨v1, a1, i1⟩ ⟨v2, a2, i2⟩ ⟨ha1, hv1, hlen1⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at ha1 hv1 hlen1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨w0, hw0_idx, step⟩ := step
      obtain ⟨hw0_lt, hw0_eq⟩ := vidx_ok _ _ _ hw0_idx
      have hw0_mem : w0 ∈ vals.val := by rw [hw0_eq]; exact List.getElem_mem hw0_lt
      rw [bind_eq_ok] at step; obtain ⟨mapped, hmap, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨vi, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      have ha_eq : a1'.val = a1.val ++ [(vi, mapped)] :=
        BeamcProofs.CertCheck.WalkRecord.push_val ha1'
      rw [bind_eq_ok] at step; obtain ⟨i1u, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
      refine ⟨fun p hp => ?_, ?_, ?_⟩
      · rw [ha_eq] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ha1 p hp
        · rw [List.mem_singleton.mp hp]
          rcases node_orig_val_cases hmap with rfl | ⟨_, hn⟩
          · exact .inl rfl
          · exact .inr ⟨w0, mapped, hn, rfl⟩
      · rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨hult, hv1'⟩ | ⟨_, hv1'⟩
        · rw [bind_eq_ok] at hv1'; obtain ⟨i3u, -, hv1'⟩ := hv1'
          rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
          have hback := Result.ok_injective hv1'
          subst hback
          have hset : (back w0).val = v1.val.set i3u.val w0 :=
            (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 w0
          intro u w hu hwne
          rw [hset] at hu
          by_cases heq : u = i3u.val
          · subst heq
            have hlt3 : i3u.val < v1.val.length :=
              (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).1
            have : w0 = w := by simpa [List.getElem?_set_self hlt3] using hu
            subst this; exact .inr hw0_mem
          · rw [List.getElem?_set_ne (Ne.symm heq)] at hu
            exact hv1 u w hu hwne
        · have := Result.ok_injective hv1'; subst this
          exact hv1
      · rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨_, hv1'⟩ | ⟨_, hv1'⟩
        · rw [bind_eq_ok] at hv1'; obtain ⟨i3u, -, hv1'⟩ := hv1'
          rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
          have hback := Result.ok_injective hv1'
          subst hback
          have hset : (back w0).val = v1.val.set i3u.val w0 :=
            (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 w0
          rw [hset, List.length_set, hlen1]
        · have := Result.ok_injective hv1'; subst this
          exact hlen1
    · nomatch Result.ok_injective step
  · rintro ⟨v1, a1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

end BeamcProofs.CertCheck.SmfAt
