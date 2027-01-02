import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.CutStartOb
import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.FactDefs
import BeamcProofs.CertCheck.FinishBarrierWalk
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.Sim.FullReprAlloc

/-!
# Preservation lemmas for `certcheck_mach::path_check::apply_src_projs`

`apply_src_projs` only reads `st.terms`/`ps.src_proj_words`, appends `Imm`/`Add`/`Load` nodes to
`ar`, appends to `st.terms`/`st.tags`/`st.sizes`, and appends `(dst, l)` pairs to
`ps.src_proj_words`. It never touches registers, flags, memory, epoch, region bounds, or `Val`
leaves.

Using `CutWalk.cohAtE_grow` (which already handles arbitrary arena growth), preserving `CohAtE`
and `CohAtP` across `apply_src_projs` reduces to:
* lookup specs (`term_val_lookup_mem`, `proj_word_lookup_mem`, `tag_list_has_false`);
* `cohAtE_update_tts` / `cohAtP_update_tts`: updating only `terms`/`tags`/`sizes` keeps
  `CohAtE` / `CohAtP` whenever the new terms and tags are in-bounds, `RL E.live`, and satisfy
  `RegionFacts.term` (discharged via `HeapZoneOf.termWord_heap` from `FullRepr` + `ObjFacts`).
-/

namespace BeamcProofs.CertCheck.ApplySrcProjs

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.FactDefs
open BeamcProofs.CertCheck.HeapZoneOf (ptag)
open BeamcProofs.CertCheck.Region (Zones RegionFacts TermWord)
open BeamcProofs.CertCheck.Walk (CohAtP FrameStable)

private theorem usize_add_one {i i2 : Usize} (h : i + 1#usize = ok i2) : i2.val = i.val + 1 := by
  have hs := UScalar.add_equiv i 1#usize
  rw [h] at hs; simp at hs; omega

/-! ## Lookup specifications -/

theorem term_val_lookup_mem {ar : Coh.Arena} {terms : Slice U32} {v w : U32}
    (h : certcheck_mach.path_check.term_val_lookup ar terms v = ok w)
    (hne : w ≠ ssa_sym.sym.NONE) :
    w ∈ terms.val ∧ ar.nodes.val[w.val]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val v) := by
  unfold certcheck_mach.path_check.term_val_lookup certcheck_mach.path_check.term_val_lookup_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun i => i.val ≤ terms.val.length)
    (fun r => r ≠ ssa_sym.sym.NONE →
      r ∈ terms.val ∧ ar.nodes.val[r.val]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val v))
    ?_ ?_ _ _ (Nat.zero_le _) h hne
  · intro i x' hi step
    unfold certcheck_mach.path_check.term_val_lookup_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      peel_bind step as x with hx
      peel_bind step as n with hn
      peel_bind step as b with hb
      split at step
      · simp at step
      · peel_bind step as i2 with hi2
        ok_inj step; subst step
        have := usize_add_one hi2
        have hlt' : i.val < terms.val.length := by simpa using hlt
        omega
    · simp at step
  · intro i r _ step
    unfold certcheck_mach.path_check.term_val_lookup_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      peel_bind step as x with hx
      peel_bind step as n with hn
      peel_bind step as b with hb
      split at step
      · rename_i hbt
        ok_inj step; subst step
        intro _
        obtain ⟨hi', he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
        have hmem : x ∈ terms.val := by rw [he]; exact List.getElem_mem hi'
        have hget : ar.nodes.val[x.val]? = some n := by
          unfold ssa_sym.sym.Arena.get at hn
          peel_bind hn as ix with hix
          obtain ⟨hxn, hne'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hn
          have hixv : ix.val = x.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hix).symm
          rw [← hixv, hne']; exact List.getElem?_eq_getElem hxn
        cases n with
        | Val u =>
          dsimp only at hb
          split at hb
          · rename_i huv
            have : u = v := huv
            exact ⟨hmem, by rw [hget, this]⟩
          · ok_inj hb; rw [← hb] at hbt; simp at hbt
        | _ =>
          ok_inj hb; rw [← hb] at hbt; simp at hbt
      · peel_bind step as i2; simp at step
    · ok_inj step; subst step
      intro hne'; exact absurd rfl hne'

theorem proj_word_lookup_mem {ws : Slice (U32 × U32)} {v w : U32}
    (h : certcheck_mach.path_check.proj_word_lookup ws v = ok w)
    (hne : w ≠ ssa_sym.sym.NONE) :
    (v, w) ∈ ws.val := by
  unfold certcheck_mach.path_check.proj_word_lookup certcheck_mach.path_check.proj_word_lookup_loop at h
  simp only [bind_ok] at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun i => i.val ≤ ws.val.length)
    (fun r => r ≠ ssa_sym.sym.NONE → (v, r) ∈ ws.val)
    ?_ ?_ _ _ (Nat.le_refl _) h hne
  · intro i x' hi step
    unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
    split at step
    · rename_i hgt
      peel_bind step as i1 with hi1
      peel_bind step as p with hp
      rcases p with ⟨i2, i3⟩
      change (if i2 = v then _ else _) = _ at step
      split at step
      · simp at step
      · ok_inj step; subst step
        have hsub := UScalar.sub_equiv i 1#usize
        rw [hi1] at hsub; simp at hsub; omega
    · simp at step
  · intro i r _ step
    unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
    split at step
    · rename_i hgt
      peel_bind step as i1 with hi1
      peel_bind step as p with hp
      rcases p with ⟨i2, i3⟩
      change (if i2 = v then _ else _) = _ at step
      split at step
      · rename_i hEq
        ok_inj step; subst step
        intro _
        obtain ⟨hi', he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
        have hmem : (i2, i3) ∈ ws.val := by rw [he]; exact List.getElem_mem hi'
        have hp1 : i2 = v := hEq
        rwa [← hp1]
      · simp at step
    · ok_inj step; subst step
      intro hne'; exact absurd rfl hne'

/-- Exact reverse-scan specification of `proj_word_lookup`: either it returns `NONE` and no
entry matches `v` (when no entry stores `NONE`), or it returns the **last** matching entry
`(v, w)` in `ws`. -/
theorem proj_word_lookup_spec {ws : Slice (U32 × U32)} {v w : U32}
    (h : certcheck_mach.path_check.proj_word_lookup ws v = ok w)
    (hnoNone : ∀ q ∈ ws.val, q.2 ≠ ssa_sym.sym.NONE) :
    (w = ssa_sym.sym.NONE ∧ ∀ q ∈ ws.val, q.1 ≠ v) ∨
    (w ≠ ssa_sym.sym.NONE ∧ ∃ (i : Nat) (hi : i < ws.val.length),
      ws.val[i] = (v, w) ∧ ∀ (j : Nat) (hj : j < ws.val.length), i < j → ws.val[j].1 ≠ v) := by
  unfold certcheck_mach.path_check.proj_word_lookup certcheck_mach.path_check.proj_word_lookup_loop at h
  simp only [bind_ok] at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun i => i.val ≤ ws.val.length ∧
      ∀ (j : Nat) (hj : j < ws.val.length), i.val ≤ j → ws.val[j].1 ≠ v)
    (fun r => (r = ssa_sym.sym.NONE ∧ ∀ q ∈ ws.val, q.1 ≠ v) ∨
      (r ≠ ssa_sym.sym.NONE ∧ ∃ (i : Nat) (hi : i < ws.val.length),
        ws.val[i] = (v, r) ∧ ∀ (j : Nat) (hj : j < ws.val.length), i < j → ws.val[j].1 ≠ v))
    ?_ ?_ _ _ ⟨Nat.le_refl _, fun _ hlt hj => absurd (Nat.lt_of_le_of_lt hj hlt) (Nat.lt_irrefl _)⟩ h
  · intro i x' ⟨hi, htail⟩ step
    unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
    split at step
    · rename_i hgt
      peel_bind step as i1 with hi1
      peel_bind step as p with hp
      rcases p with ⟨i2, i3⟩
      change (if i2 = v then _ else _) = _ at step
      split at step
      · simp at step
      · rename_i hne2
        ok_inj step; subst step
        have hsub := UScalar.sub_equiv i 1#usize
        rw [hi1] at hsub; simp at hsub
        have hi1v : i1.val = i.val - 1 := by omega
        obtain ⟨hi1lt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
        refine ⟨by omega, fun j hlt hj => ?_⟩
        by_cases hjeq : j = i1.val
        · subst hjeq
          have : ws.val[i1.val] = (i2, i3) := he.symm
          rw [this]; dsimp only; exact hne2
        · exact htail j hlt (by omega)
    · simp at step
  · intro i r ⟨hi, htail⟩ step
    unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
    split at step
    · rename_i hgt
      peel_bind step as i1 with hi1
      peel_bind step as p with hp
      rcases p with ⟨i2, i3⟩
      change (if i2 = v then _ else _) = _ at step
      split at step
      · rename_i hEq
        ok_inj step; subst step
        obtain ⟨hi1lt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
        have hmem : (i2, i3) ∈ ws.val := by rw [he]; exact List.getElem_mem hi1lt
        have hsub := UScalar.sub_equiv i 1#usize
        rw [hi1] at hsub; simp at hsub
        have hi1v : i1.val = i.val - 1 := by omega
        exact .inr ⟨hnoNone (i2, i3) hmem, i1.val, hi1lt, by simpa [hEq] using he.symm,
          fun j hlt hj => htail j hlt (by omega)⟩
      · simp at step
    · rename_i hng
      ok_inj step; subst step
      have hi0 : i.val = 0 := by simp at hng; exact hng
      exact .inl ⟨rfl, fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        exact htail j hj (by omega)⟩

theorem tag_list_has_false {tags : Slice (U32 × U64)} {w : U32}
    (h : certcheck_mach.path_check.tag_list_has tags w = ok false) :
    ∀ e ∈ tags.val, e.1 ≠ w := by
  unfold certcheck_mach.path_check.tag_list_has certcheck_mach.path_check.tag_list_has_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun i => ∃ h : i.val ≤ tags.val.length, ∀ j (hj : j < i.val), (tags.val[j]'(Nat.lt_of_lt_of_le hj h)).1 ≠ w)
    (fun r => r = false → ∀ e ∈ tags.val, e.1 ≠ w)
    ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ hj => by exact absurd hj (Nat.not_lt_zero _)⟩ h rfl
  · intro i x' ⟨hi, hpre⟩ step
    unfold certcheck_mach.path_check.tag_list_has_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      peel_bind step as e with he
      rcases e with ⟨i2, i2'⟩
      change (if i2 = w then _ else _) = _ at step
      split at step
      · simp at step
      · rename_i hne
        peel_bind step as i3 with hi3
        ok_inj step; subst step
        have hlt' : i.val < tags.val.length := by simpa using hlt
        have hi3v := usize_add_one hi3
        refine ⟨by omega, fun j hj => ?_⟩
        by_cases hji : j < i.val
        · exact hpre j hji
        · have hjEq : j = i.val := by omega
          subst hjEq
          obtain ⟨_, hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ he
          rw [← hget]
          exact hne
    · simp at step
  · intro i r ⟨hi, hpre⟩ step
    unfold certcheck_mach.path_check.tag_list_has_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      peel_bind step as e with he
      rcases e with ⟨i2, i2'⟩
      change (if i2 = w then _ else _) = _ at step
      split at step
      · ok_inj step; subst step; intro hf; cases hf
      · peel_bind step as i3; simp at step
    · rename_i hge
      ok_inj step; subst step
      intro _ e hmem
      have hiEq : i.val = tags.val.length := by
        have : ¬ i.val < tags.val.length := by simpa using hge
        omega
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hpre j (by omega)

/-! ## Updating only `terms`, `tags`, `sizes` preserves `CohAtE` and `CohAtP` -/

theorem cohAtE_update_tts {Zn : Zones} {R : Reads} {lits : certcheck_word.Lits}
    {ar : Coh.Arena} {st : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {ts : alloc.vec.Vec U32} {tg : alloc.vec.Vec (U32 × U64)} {sz : alloc.vec.Vec (U32 × I64)}
    (hc : CohAtE Zn R lits (ar, st) E ρ φ)
    (htIn : ∀ t ∈ ts.val, t.val < ar.nodes.val.length)
    (htCov : ∀ t ∈ ts.val, RL E.live ar t.val)
    (htgCov : ∀ e ∈ tg.val, RL E.live ar e.1.val)
    (htReg : ∀ b k w, 0 < w.val → TermWord b k w { st with terms := ts, tags := tg, sizes := sz } →
      (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat w.val) :
    CohAtE Zn R lits (ar, { st with terms := ts, tags := tg, sizes := sz }) E ρ φ := by
  obtain ⟨ba, bm, rb, lb, hco, opq, cov, lt, lrl⟩ := hc
  refine ⟨ba, bm, ⟨rb.1, htIn, rb.2.2⟩, lb,
    ⟨hco.pv, hco.fv, ⟨hco.hm.1, hco.hm.2, hco.hm.3, hco.hm.4, hco.hm.5⟩, hco.noOvf, hco.small, hco.mem8,
      ⟨hco.region.stack, hco.region.ctx, hco.region.alloc, htReg, hco.region.cursor⟩, hco.memSpCtx⟩,
    opq, ?_, lt, lrl⟩
  intro x hx
  rcases hx with hx | hx
  · rcases hx with hx | hx | hx | hx | hx
    · exact cov x (.inl (.inl hx))
    · exact cov x (.inl (.inr (.inl hx)))
    · obtain ⟨e, he, rfl⟩ := hx; exact htgCov e he
    · exact cov x (.inl (.inr (.inr (.inr (.inl hx)))))
    · obtain ⟨t, ht, rfl⟩ := hx; exact htCov t ht
  · exact cov x (.inr hx)

theorem cohAtP_update_tts {P : WEnv → Prop} {Zn : Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar : Coh.Arena} {st : MState}
    {ts : alloc.vec.Vec U32} {tg : alloc.vec.Vec (U32 × U64)} {sz : alloc.vec.Vec (U32 × I64)}
    (hc : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (htIn : ∀ t ∈ ts.val, t.val < ar.nodes.val.length)
    (htCov : ∀ (E : WEnv), E.valNode = vn → ∀ t ∈ ts.val, RL E.live ar t.val)
    (htgCov : ∀ (E : WEnv), E.valNode = vn → ∀ e ∈ tg.val, RL E.live ar e.1.val)
    (htReg : ∀ (E : WEnv) (ρ : Nat → BitVec 64), E.valNode = vn → E.view.Le hv →
      ∀ b k w, 0 < w.val → TermWord b k w { st with terms := ts, tags := tg, sizes := sz } →
      (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat w.val) :
    CohAtP P Zn R hv cm ma vn pin lits (ar, { st with terms := ts, tags := tg, sizes := sz }) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hco, opq, cov, lt, lrl, vw, ci, ecm, ema, evn, pn, hP⟩ := hc
  refine ⟨ba, bm, ⟨rb.1, htIn, rb.2.2⟩, lb, E, ρ, φ,
    ⟨hco.pv, hco.fv, ⟨hco.hm.1, hco.hm.2, hco.hm.3, hco.hm.4, hco.hm.5⟩, hco.noOvf, hco.small, hco.mem8,
      ⟨hco.region.stack, hco.region.ctx, hco.region.alloc, htReg E ρ evn vw, hco.region.cursor⟩, hco.memSpCtx⟩,
    opq, ?_, lt, lrl, vw, ci, ecm, ema, evn, pn, hP⟩
  intro x hx
  rcases hx with hx | hx
  · rcases hx with hx | hx | hx | hx | hx
    · exact cov x (.inl (.inl hx))
    · exact cov x (.inl (.inr (.inl hx)))
    · obtain ⟨e, he, rfl⟩ := hx; exact htgCov E evn e he
    · exact cov x (.inl (.inr (.inr (.inr (.inl hx)))))
    · obtain ⟨t, ht, rfl⟩ := hx; exact htCov E evn t ht
  · exact cov x (.inr hx)

/-! ## Provenance and in-bounds facts for `apply_src_projs` -/

/-- Every entry in `st1.terms`, `st1.tags`, `st1.sizes`, and `ps1.src_proj_words` after
`apply_src_projs ar st ps at_ = ok (ar1, st1, ps1)` either already existed before the call or
was pushed by an active projection `p ∈ ps.src_projs.val` with `p.at = at_`. -/
theorem apply_src_projs_tts {ar ar1 : Coh.Arena} {st st1 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hov : ar1.overflow = false)
    (htIn0 : ∀ t ∈ st.terms.val, t.val < ar.nodes.val.length)
    (hpwIn0 : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length) :
    (∀ t ∈ st1.terms.val, t.val < ar1.nodes.val.length) ∧
    (∀ t ∈ st1.terms.val, t ∈ st.terms.val ∨ ∃ q ∈ ps1.src_proj_words.val, q.2 = t) ∧
    (∀ q ∈ ps1.src_proj_words.val, q.2.val < ar1.nodes.val.length) ∧
    (∀ e ∈ st1.tags.val, e ∈ st.tags.val ∨
      ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ e.2 = p.tag ∧
        ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
         (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
         ∃ q ∈ ps1.src_proj_words.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
    (∀ e ∈ st1.sizes.val, e ∈ st.sizes.val ∨
      ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.size > 0#i64 ∧ e.2 = p.size ∧
        ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
         (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
         ∃ q ∈ ps1.src_proj_words.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
    (∀ q ∈ ps1.src_proj_words.val, q ∈ ps.src_proj_words.val ∨
      ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.dst = q.1 ∧
        ∃ a, ar1.nodes.val[q.2.val]? = some (.Load a st.epoch)) := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  suffices hres :
      (a'.overflow = false →
        (∀ t ∈ s'.terms.val, t.val < a'.nodes.val.length) ∧
        (∀ t ∈ s'.terms.val, t ∈ st.terms.val ∨ ∃ q ∈ w'.val, q.2 = t) ∧
        (∀ q ∈ w'.val, q.2.val < a'.nodes.val.length) ∧
        (∀ e ∈ s'.tags.val, e ∈ st.tags.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ e.2 = p.tag ∧
            ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
             (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
             ∃ q ∈ w'.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
        (∀ e ∈ s'.sizes.val, e ∈ st.sizes.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.size > 0#i64 ∧ e.2 = p.size ∧
            ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
             (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
             ∃ q ∈ w'.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
        (∀ q ∈ w'.val, q ∈ ps.src_proj_words.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.dst = q.1 ∧
            ∃ a, a'.nodes.val[q.2.val]? = some (.Load a st.epoch))) by
    exact hres hov
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y =>
      ar.nodes.val <+: y.1.nodes.val ∧
      y.2.1.epoch = st.epoch ∧
      (y.1.overflow = false →
        (∀ t ∈ y.2.1.terms.val, t.val < y.1.nodes.val.length) ∧
        (∀ t ∈ y.2.1.terms.val, t ∈ st.terms.val ∨ ∃ q ∈ y.2.2.1.val, q.2 = t) ∧
        (∀ t ∈ y.2.1.terms.val, t ∈ st.terms.val ∨
          (∃ q ∈ ps.src_proj_words.val, q.2 = t) ∨
          ∃ ad, y.1.nodes.val[t.val]? = some (.Load ad st.epoch)) ∧
        (∀ q ∈ y.2.2.1.val, q.2.val < y.1.nodes.val.length) ∧
        (∀ e ∈ y.2.1.tags.val, e ∈ st.tags.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ e.2 = p.tag ∧
            ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
             (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
             ∃ q ∈ y.2.2.1.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
        (∀ e ∈ y.2.1.sizes.val, e ∈ st.sizes.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.size > 0#i64 ∧ e.2 = p.size ∧
            ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
             (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
             ∃ q ∈ y.2.2.1.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
        (∀ q ∈ y.2.2.1.val, q ∈ ps.src_proj_words.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.dst = q.1 ∧
            ∃ a, y.1.nodes.val[q.2.val]? = some (.Load a st.epoch))))
    (fun y =>
      y.1.overflow = false →
        (∀ t ∈ y.2.1.terms.val, t.val < y.1.nodes.val.length) ∧
        (∀ t ∈ y.2.1.terms.val, t ∈ st.terms.val ∨ ∃ q ∈ y.2.2.val, q.2 = t) ∧
        (∀ q ∈ y.2.2.val, q.2.val < y.1.nodes.val.length) ∧
        (∀ e ∈ y.2.1.tags.val, e ∈ st.tags.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ e.2 = p.tag ∧
            ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
             (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
             ∃ q ∈ y.2.2.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
        (∀ e ∈ y.2.1.sizes.val, e ∈ st.sizes.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.size > 0#i64 ∧ e.2 = p.size ∧
            ((e.1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e.1.val]? = some (.Val v) ∧ p.obj = v) ∨
             (∃ q ∈ ps.src_proj_words.val, q.2 = e.1 ∧ ar.nodes.val[e.1.val]? = some (.Val p.obj)) ∨
             ∃ q ∈ y.2.2.val, q.1 = p.obj ∧ q.2 = e.1)) ∧
        (∀ q ∈ y.2.2.val, q ∈ ps.src_proj_words.val ∨
          ∃ p ∈ ps.src_projs.val, p.at = at_ ∧ p.dst = q.1 ∧
            ∃ a, y.1.nodes.val[q.2.val]? = some (.Load a st.epoch)))
    ?_ ?_ _ _ ⟨List.prefix_refl _, rfl, fun _ =>
      ⟨htIn0, fun _ h => .inl h, fun _ h => .inl h, hpwIn0, fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩⟩ hl
  · rintro ⟨a, s, ws, kl, j⟩ x' ⟨pre, hep, hinv⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · peel_bind step as p with hp
      obtain ⟨hjlt, hpget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
      have hpmem : p ∈ ps.src_projs.val := by rw [hpget]; exact List.getElem_mem hjlt
      peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
      peel_bind step as j1
      ok_inj step; subst step
      split at hbr
      · rename_i hpat
        have hpat' : p.at = at_ := hpat
        peel_bind hbr as bk
        peel_bind hbr as ⟨s2, w1⟩ with hw1
        have hw1_src : w1 = ssa_sym.sym.NONE ∨
            (∃ q ∈ ws.val, q.1 = p.obj ∧ q.2 = w1) ∨
            (w1 ∈ s.terms.val ∧ a.nodes.val[w1.val]? = some (.Val p.obj)) := by
          split at hw1
          · have e2 := Result.ok_injective hw1
            simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
            exact .inl rfl
          · peel_bind hw1 as w with hpwl
            split at hw1
            · rename_i hwn
              peel_bind hw1 as w2 with htvl
              have e2 := Result.ok_injective hw1
              simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
              by_cases h2 : w2 = ssa_sym.sym.NONE
              · exact .inl h2
              · have htv := term_val_lookup_mem (terms := s.terms.deref) htvl h2
                rw [BeamcProofs.Ssa.deref_val] at htv
                exact .inr (.inr htv)
            · rename_i hwn
              have e2 := Result.ok_injective hw1
              simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
              have hpv := proj_word_lookup_mem (ws := ws.deref) hpwl hwn
              rw [BeamcProofs.Ssa.deref_val] at hpv
              exact .inr (.inl ⟨(p.obj, w), hpv, rfl, rfl⟩)
        have es2 : s2 = s := by
          split at hw1
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · peel_bind hw1 as w
            split at hw1
            · peel_bind hw1 as w2
              exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · rename_i hneB
          have hne : w1 ≠ ssa_sym.sym.NONE := by simpa using hneB
          peel_bind hbr as b' with hb'
          peel_bind hbr as v3 with hv3
          peel_bind hbr as b1' with hb1'
          peel_bind hbr as v4 with hv4
          peel_bind hbr as v5 with hv5
          peel_bind hbr as i1' with hi1'
          obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          peel_bind hbr as v6 with hv6
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
          have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          have pre12 : a.nodes.val <+: a4.nodes.val := g1.1.trans (g2.1.trans g3.1)
          have hle := pre12.length_le
          have hv6_eq : v6.val = ws.val ++ [(p.dst, l)] := BeamcProofs.Ssa.push_ok _ _ _ hv6
          have hv3_eq : v3.val = s.terms.val ∨ v3.val = s.terms.val ++ [w1] := by
            split at hv3
            · rw [es2] at hv3; exact .inl (by rw [Result.ok_injective hv3])
            · rw [es2] at hv3; exact .inr (BeamcProofs.Ssa.push_ok _ _ _ hv3)
          have hv4_eq : v4.val = s.tags.val ∨ v4.val = s.tags.val ++ [(w1, p.tag)] := by
            split at hv4
            · rw [es2] at hv4; exact .inl (by rw [Result.ok_injective hv4])
            · rw [es2] at hv4; exact .inr (BeamcProofs.Ssa.push_ok _ _ _ hv4)
          have hv5_eq : v5.val = s.sizes.val ∨ (p.size > 0#i64 ∧ v5.val = s.sizes.val ++ [(w1, p.size)]) := by
            split at hv5
            · rename_i hpos
              peel_bind hv5 as i1_sz
              split at hv5
              · rw [es2] at hv5; exact .inr ⟨hpos, BeamcProofs.Ssa.push_ok _ _ _ hv5⟩
              · rw [es2] at hv5; exact .inl (by rw [Result.ok_injective hv5])
            · rw [es2] at hv5; exact .inl (by rw [Result.ok_injective hv5])
          have hv3_sub : ∀ t ∈ v3.val, t ∈ s.terms.val ∨ t = w1 := by
            intro t ht
            split at hv3
            · rw [es2] at hv3; exact .inl (by rw [← Result.ok_injective hv3] at ht; exact ht)
            · have hpv3 := BeamcProofs.Ssa.push_ok _ _ _ hv3
              rw [es2] at hpv3; rw [hpv3] at ht
              rcases List.mem_append.mp ht with h1 | h2
              · exact .inl h1
              · exact .inr (by simpa using h2)
          have hv4_sub : ∀ e ∈ v4.val, e ∈ s.tags.val ∨ e = (w1, p.tag) := by
            intro e he
            split at hv4
            · rw [es2] at hv4; exact .inl (by rw [← Result.ok_injective hv4] at he; exact he)
            · have hpv4 := BeamcProofs.Ssa.push_ok _ _ _ hv4
              rw [es2] at hpv4; rw [hpv4] at he
              rcases List.mem_append.mp he with h1 | h2
              · exact .inl h1
              · exact .inr (by simpa using h2)
          have hv5_sub : ∀ e ∈ v5.val, e ∈ s.sizes.val ∨ (p.size > 0#i64 ∧ e = (w1, p.size)) := by
            intro e he
            split at hv5
            · rename_i hpos
              peel_bind hv5 as i1_sz
              split at hv5
              · have hpv5 := BeamcProofs.Ssa.push_ok _ _ _ hv5
                rw [es2] at hpv5; rw [hpv5] at he
                rcases List.mem_append.mp he with h1 | h2
                · exact .inl h1
                · exact .inr ⟨hpos, by simpa using h2⟩
              · rw [es2] at hv5; exact .inl (by rw [← Result.ok_injective hv5] at he; exact he)
            · rw [es2] at hv5; exact .inl (by rw [← Result.ok_injective hv5] at he; exact he)
          refine ⟨pre.trans pre12, by rw [es2]; exact hep, fun h4o => ?_⟩
          have ha_o : a.overflow = false := by
            cases hao : a.overflow
            · rfl
            · exact absurd (g3.2 (g2.2.1 (g1.2 hao))) (by rw [h4o]; decide)
          obtain ⟨htIn, htWs, htOrig, hpwIn, htg, hsz, hpw⟩ := hinv ha_o
          have hw1_in : w1.val < a.nodes.val.length := by
            rcases hw1_src with h0 | ⟨q, hq, _, rfl⟩ | ⟨ht, _⟩
            · exact absurd h0 hne
            · exact hpwIn q hq
            · exact htIn w1 ht
          have hl_node : a4.nodes.val[l.val]? = some (.Load ad st.epoch) := by
            rw [es2, hep] at hint
            exact (BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) h4o).1
          have hl_in : l.val < a4.nodes.val.length := (List.getElem?_eq_some_iff.mp hl_node).1
          have hw1_orig : (w1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[w1.val]? = some (.Val v) ∧ p.obj = v) ∨
              (∃ q ∈ ps.src_proj_words.val, q.2 = w1 ∧ ar.nodes.val[w1.val]? = some (.Val p.obj)) ∨
              ∃ q ∈ v6.val, q.1 = p.obj ∧ q.2 = w1 := by
            rcases hw1_src with h0 | ⟨q, hq, hq1, hq2⟩ | ⟨ht, hval⟩
            · exact absurd h0 hne
            · exact .inr (.inr ⟨q, by rw [hv6_eq]; exact List.mem_append_left _ hq, hq1, hq2⟩)
            · have get_ar : ∀ (hlt0 : w1.val < ar.nodes.val.length), ar.nodes.val[w1.val]? = some (.Val p.obj) := by
                intro hlt0
                cases hget0 : ar.nodes.val[w1.val]? with
                | none => exact absurd hlt0 (by rw [List.getElem?_eq_none_iff] at hget0; omega)
                | some n0 =>
                  have hget1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hget0
                  rw [hval] at hget1
                  cases hget1; rfl
              rcases htOrig w1 ht with hmem0 | ⟨q, hq, rfl⟩ | ⟨ad0, hld0⟩
              · exact .inl ⟨hmem0, p.obj, get_ar (htIn0 w1 hmem0), rfl⟩
              · exact .inr (.inl ⟨q, hq, rfl, get_ar (hpwIn0 q hq)⟩)
              · rw [hval] at hld0; cases hld0
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t ht
            rcases hv3_sub t ht with h1 | rfl
            · exact Nat.lt_of_lt_of_le (htIn t h1) hle
            · exact Nat.lt_of_lt_of_le hw1_in hle
          · intro t ht
            rcases hv3_sub t ht with h1 | rfl
            · rcases htWs t h1 with h0 | ⟨q, hq, rfl⟩
              · exact .inl h0
              · exact .inr ⟨q, by rw [hv6_eq]; exact List.mem_append_left _ hq, rfl⟩
            · rcases hw1_src with h0 | ⟨q, hq, _, rfl⟩ | ⟨ht', _⟩
              · exact absurd h0 hne
              · exact .inr ⟨q, by rw [hv6_eq]; exact List.mem_append_left _ hq, rfl⟩
              · rcases htWs t ht' with h0 | ⟨q, hq, rfl⟩
                · exact .inl h0
                · exact .inr ⟨q, by rw [hv6_eq]; exact List.mem_append_left _ hq, rfl⟩
          · intro t ht
            rcases hv3_sub t ht with h1 | rfl
            · rcases htOrig t h1 with h0 | hq | ⟨ad0, hld0⟩
              · exact .inl h0
              · exact .inr (.inl hq)
              · exact .inr (.inr ⟨ad0, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre12 hld0⟩)
            · rcases hw1_src with h0 | ⟨q, hq, _, rfl⟩ | ⟨ht', _⟩
              · exact absurd h0 hne
              · rcases hpw q hq with h0 | ⟨_, _, _, _, ad0, hld0⟩
                · exact .inr (.inl ⟨q, h0, rfl⟩)
                · exact .inr (.inr ⟨ad0, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre12 hld0⟩)
              · rcases htOrig t ht' with h0 | hq | ⟨ad0, hld0⟩
                · exact .inl h0
                · exact .inr (.inl hq)
                · exact .inr (.inr ⟨ad0, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre12 hld0⟩)
          · intro q hq
            rw [hv6_eq] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact Nat.lt_of_lt_of_le (hpwIn q h1) hle
            · have : q = (p.dst, l) := by simpa using h2
              rw [this]; exact hl_in
          · intro e he
            rcases hv4_sub e he with h1 | rfl
            · rcases htg e h1 with h0 | ⟨p0, hp0, ha0, ht0, hsrc⟩
              · exact .inl h0
              · exact .inr ⟨p0, hp0, ha0, ht0, hsrc.imp_right fun h => h.imp_right fun ⟨q, hq, hq1, hq2⟩ =>
                  ⟨q, by rw [hv6_eq]; exact List.mem_append_left _ hq, hq1, hq2⟩⟩
            · exact .inr ⟨p, hpmem, hpat', rfl, hw1_orig⟩
          · intro e he
            rcases hv5_sub e he with h1 | ⟨hpos, rfl⟩
            · rcases hsz e h1 with h0 | ⟨p0, hp0, ha0, hpos0, hs0, hsrc⟩
              · exact .inl h0
              · exact .inr ⟨p0, hp0, ha0, hpos0, hs0, hsrc.imp_right fun h => h.imp_right fun ⟨q, hq, hq1, hq2⟩ =>
                  ⟨q, by rw [hv6_eq]; exact List.mem_append_left _ hq, hq1, hq2⟩⟩
            · exact .inr ⟨p, hpmem, hpat', hpos, rfl, hw1_orig⟩
          · intro q hq
            rw [hv6_eq] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · rcases hpw q h1 with h0 | ⟨p0, hp0, ha0, hd0, a0, hld0⟩
              · exact .inl h0
              · exact .inr ⟨p0, hp0, ha0, hd0, a0, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre12 hld0⟩
            · have : q = (p.dst, l) := by simpa using h2
              rw [this]
              exact .inr ⟨p, hpmem, hpat', rfl, ad, hl_node⟩
        · peel_bind hbr as kl2
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
          rw [es2]
          exact ⟨pre, hep, hinv⟩
      · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
        exact ⟨pre, hep, hinv⟩
    · simp at step
  · rintro ⟨a, s, ws, kl, j⟩ y ⟨_, _, hinv⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
    · ok_inj step; subst step
      intro ho
      obtain ⟨htIn, htWs, _, hpwIn, htg, hsz, hpw⟩ := hinv ho
      exact ⟨htIn, htWs, hpwIn, htg, hsz, hpw⟩

/-- `apply_src_projs` only appends to `st.terms`, `st.tags`, and `st.sizes`. -/
theorem apply_src_projs_tts_sub {ar ar1 : Coh.Arena} {st st1 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1)) :
    (∀ t ∈ st.terms.val, t ∈ st1.terms.val) ∧
    (∀ e ∈ st.tags.val, e ∈ st1.tags.val) ∧
    (∀ e ∈ st.sizes.val, e ∈ st1.sizes.val) := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y =>
      (∀ t ∈ st.terms.val, t ∈ y.2.1.terms.val) ∧
      (∀ e ∈ st.tags.val, e ∈ y.2.1.tags.val) ∧
      (∀ e ∈ st.sizes.val, e ∈ y.2.1.sizes.val))
    (fun y =>
      (∀ t ∈ st.terms.val, t ∈ y.2.1.terms.val) ∧
      (∀ e ∈ st.tags.val, e ∈ y.2.1.tags.val) ∧
      (∀ e ∈ st.sizes.val, e ∈ y.2.1.sizes.val))
    ?_ ?_ _ _ ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ hl
  · rintro ⟨a, s, ws, kl, j⟩ x' ⟨ht, htg, hsz⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · peel_bind step as p
      peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
      peel_bind step as j1
      ok_inj step; subst step
      split at hbr
      · peel_bind hbr as bk
        peel_bind hbr as ⟨s2, w1⟩ with hw1
        have es2 : s2 = s := by
          split at hw1
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · peel_bind hw1 as w_p
            split at hw1
            · peel_bind hw1 as w2
              exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · peel_bind hbr as b'
          peel_bind hbr as v3 with hv3
          peel_bind hbr as b1'
          peel_bind hbr as v4 with hv4
          peel_bind hbr as v5 with hv5
          peel_bind hbr as i1'
          obtain ⟨⟨k, a2⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨ad, a3⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨l, a4⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          peel_bind hbr as v6
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, -⟩ := e3
          refine ⟨fun t ht0 => ?_, fun e he0 => ?_, fun e he0 => ?_⟩
          · have hts := ht t ht0
            split at hv3
            · rw [es2] at hv3; rwa [← Result.ok_injective hv3]
            · rw [es2] at hv3; rw [BeamcProofs.Ssa.push_ok _ _ _ hv3]; exact List.mem_append_left _ hts
          · have hgs := htg e he0
            split at hv4
            · rw [es2] at hv4; rwa [← Result.ok_injective hv4]
            · rw [es2] at hv4; rw [BeamcProofs.Ssa.push_ok _ _ _ hv4]; exact List.mem_append_left _ hgs
          · have hss := hsz e he0
            split at hv5
            · peel_bind hv5 as i1_sz
              split at hv5
              · rw [es2] at hv5; rw [BeamcProofs.Ssa.push_ok _ _ _ hv5]; exact List.mem_append_left _ hss
              · rw [es2] at hv5; rwa [← Result.ok_injective hv5]
            · rw [es2] at hv5; rwa [← Result.ok_injective hv5]
        · peel_bind hbr as kl2
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, -⟩ := e3
          rw [es2]; exact ⟨ht, htg, hsz⟩
      · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, -⟩ := e3
        exact ⟨ht, htg, hsz⟩
    · simp at step
  · rintro ⟨a, s, ws, kl, j⟩ x' inv step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
    · ok_inj step; subst step; exact inv

/-- **`apply_src_projs` preserves `CohAtE`**: combines `CutWalk.cohAtE_grow`,
`PendFreeStart.apply_src_projs_cov`, `apply_src_projs_tts`, and `cohAtE_update_tts`. -/
theorem cohAtE_apply_src_projs {Zn : Zones} {R : Reads} {lits : certcheck_word.Lits}
    {ar ar1 : Coh.Arena} {st st1 : MState} {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hc : CohAtE Zn R lits (ar, st) E ρ φ)
    (fa1 : BeamcProofs.CertCheck.Walk.Facts ar1)
    (hlb : ∀ i, E.live i → i < ar.nodes.val.length)
    (hpwIn0 : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length)
    (hpwCov0 : ∀ q ∈ ps.src_proj_words.val, RL E.live ar q.2.val)
    (htReg : ∀ (E' : WEnv) (ρ' : Nat → BitVec 64), E'.live = E.live → E'.valNode = E.valNode →
      E'.view = E.view → ∀ b k w, 0 < w.val → TermWord b k w st1 →
      (ρ' b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ' b.val + k.bv).toNat w.val) :
    ∃ E' ρ' φ', CohAtE Zn R lits (ar1, st1) E' ρ' φ' ∧
      E'.live = E.live ∧ E'.valNode = E.valNode ∧
      (∀ k v, E.csr k = some v → E'.csr k = some v) ∧
      E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧ E'.view = E.view ∧
      KeepsSyms E E' := by
  obtain ⟨pre, hof, ⟨ts, tg, sz, hst1⟩, _⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields h
  obtain ⟨htIn, -, -, -, -, -⟩ := apply_src_projs_tts h fa1.2.2.1 hc.2.2.1.2.1 hpwIn0
  obtain ⟨E', ρ', φ', hcg, hlive, hval, hcsr, hsp, hctx, hview, hks⟩ :=
    cohAtE_grow R hc ⟨pre, hof⟩ fa1 hlb
  have hcov0 : Cov E.live ar st := hc.2.2.2.2.2.2.1
  have hcov1 : Cov E'.live ar1 st1 := by
    rw [hlive]
    exact (BeamcProofs.CertCheck.PendFreeStart.apply_src_projs_cov h hcov0 hpwCov0).1
  have hreg' := htReg E' ρ' hlive hval hview
  refine ⟨E', ρ', φ', ?_, hlive, hval, hcsr, hsp, hctx, hview, hks⟩
  rw [hst1] at hcov1 htIn hreg' ⊢
  exact cohAtE_update_tts hcg htIn
    (fun t ht => hcov1 t (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩))))))
    (fun e he => hcov1 e.1 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
    hreg'

/-- **`apply_src_projs` preserves `CohAtP`**: twin of `cohAtE_apply_src_projs` for the walk's
`CohAtP`, combining `FinishBarrierWalk.cohAtP_grow_pin`, `PendFreeStart.apply_src_projs_cov`,
`apply_src_projs_tts`, and `cohAtP_update_tts`. -/
theorem cohAtP_apply_src_projs {P : WEnv → Prop} (hP : FrameStable P)
    {Zn : Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar ar1 : Coh.Arena} {st st1 : MState} {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hc : CohAtP P Zn R hv cm ma vn pin lits (ar, st))
    (fa1 : BeamcProofs.CertCheck.Walk.Facts ar1)
    (nnv : NoNewVal (wArena ar) (wArena ar1))
    (hpwIn0 : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length)
    (htCov : ∀ (E : WEnv), E.valNode = vn → ∀ t ∈ st1.terms.val, RL E.live ar1 t.val)
    (htgCov : ∀ (E : WEnv), E.valNode = vn → ∀ e ∈ st1.tags.val, RL E.live ar1 e.1.val)
    (htReg : ∀ (E : WEnv) (ρ : Nat → BitVec 64), E.valNode = vn → E.view.Le hv →
      ∀ b k w, 0 < w.val → TermWord b k w st1 →
      (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat w.val) :
    CohAtP P Zn R hv cm ma vn pin lits (ar1, st1) := by
  obtain ⟨pre, hof, ⟨ts, tg, sz, hst1⟩, _⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields h
  obtain ⟨htIn, -, -, -, -, -⟩ := apply_src_projs_tts h fa1.2.2.1 hc.2.2.1.2.1 hpwIn0
  have hcg := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R hc ⟨pre, hof⟩ fa1 nnv
    (fun _ => none) (by simp)
  have hpin : (fun x => (pin x).or ((fun _ => none) x)) = pin := by
    funext x; simp
  rw [hpin] at hcg
  rw [hst1] at htIn htCov htgCov htReg ⊢
  exact cohAtP_update_tts hcg htIn htCov htgCov htReg

/-! ## `NoNewVal` across `apply_src_projs` -/

private theorem noNewVal_intern {ar ar' : Coh.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (hn : isValueNode (ofExtractedLeaf n) = false) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  obtain ⟨hnd, -⟩ := BeamcProofs.CertCheck.ArenaFacts.intern_nodes h
  rcases hnd with heq | happ
  · refine ⟨by rw [heq], fun i w hi hw => ?_⟩
    have hlt := (List.getElem?_eq_some_iff.mp hw).1
    simp only [wArena, List.length_map, heq] at hi hlt
    omega
  · refine ⟨⟨[n], happ.symm⟩, fun i w hi hw => ?_⟩
    have hlt := (List.getElem?_eq_some_iff.mp hw).1
    simp only [wArena, List.length_map, happ, List.length_append, List.length_singleton] at hi hlt
    have hie : i = ar.nodes.val.length := by omega
    subst hie
    simp only [wArena, List.getElem?_map, happ, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hw
    rw [← hw]
    exact hn

private theorem noNewVal_imm {ar ar' : Coh.Arena} {c : U64} {id : U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold ssa_sym.sym.Arena.imm at h
  exact noNewVal_intern h rfl

private theorem noNewVal_step {a b c : Coh.Arena}
    (h1 : a.nodes.val <+: b.nodes.val ∧ NoNewVal (wArena a) (wArena b))
    (h2 : b.nodes.val <+: c.nodes.val ∧ NoNewVal (wArena b) (wArena c)) :
    a.nodes.val <+: c.nodes.val ∧ NoNewVal (wArena a) (wArena c) :=
  ⟨h1.1.trans h2.1, fun i w hi hw => by
    by_cases hb : i < (wArena b).length
    · rw [wArena_getElem?_of_lt h2.1 (by simpa [wArena] using hb)] at hw
      exact h1.2 i w hi hw
    · exact h2.2 i w (by omega) hw⟩

private theorem noNewVal_refl' (a : Coh.Arena) :
    a.nodes.val <+: a.nodes.val ∧ NoNewVal (wArena a) (wArena a) :=
  ⟨List.prefix_refl _, fun i _ hi hw => by
    have := (List.getElem?_eq_some_iff.mp hw).1; omega⟩

private theorem noNewVal_rebuild_loop2 {ar ar' : Coh.Arena}
    {live : alloc.vec.Vec (U32 × Bool)} {acc acc' : U32} {i : Usize}
    (h : ssa_sym.sym.Arena.rebuild_loop2 ar live acc i = ok (ar', acc')) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold ssa_sym.sym.Arena.rebuild_loop2 at h
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun s => ar.nodes.val <+: s.1.nodes.val ∧ NoNewVal (wArena ar) (wArena s.1))
    (fun r => ar.nodes.val <+: r.1.nodes.val ∧ NoNewVal (wArena ar) (wArena r.1))
    (fun ⟨a, ac, j⟩ y hinv step => by
      unfold ssa_sym.sym.Arena.rebuild_loop2.body at step; dsimp only at step
      split at step
      · peel_bind step as ⟨i2, b⟩
        peel_bind step as ⟨a1, ac1⟩ with hbr
        peel_bind step as j1
        ok_inj step; subst step
        dsimp only
        have hstep : a.nodes.val <+: a1.nodes.val ∧ NoNewVal (wArena a) (wArena a1) := by
          split at hbr
          · ok_inj hbr; obtain ⟨rfl, rfl⟩ := hbr; exact noNewVal_refl' a
          · split at hbr
            · ok_inj hbr; obtain ⟨rfl, rfl⟩ := hbr; exact noNewVal_refl' a
            · peel_bind hbr as ⟨ac2, a2⟩ with hint
              have e := Result.ok_injective hbr
              cases e
              exact noNewVal_intern hint rfl
        exact noNewVal_step hinv hstep
      · simp at step)
    (fun ⟨a, ac, j⟩ r hinv step => by
      unfold ssa_sym.sym.Arena.rebuild_loop2.body at step; dsimp only at step
      split at step
      · peel_bind step as ⟨i2, b⟩
        peel_bind step as ⟨a1, ac1⟩
        peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact hinv)
    _ _ (noNewVal_refl' ar) h

private theorem noNewVal_rebuild_loop3 {ar ar' : Coh.Arena}
    {live : alloc.vec.Vec (U32 × Bool)} {acc acc' : U32} {i : Usize}
    (h : ssa_sym.sym.Arena.rebuild_loop3 ar live acc i = ok (ar', acc')) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold ssa_sym.sym.Arena.rebuild_loop3 at h
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun s => ar.nodes.val <+: s.1.nodes.val ∧ NoNewVal (wArena ar) (wArena s.1))
    (fun r => ar.nodes.val <+: r.1.nodes.val ∧ NoNewVal (wArena ar) (wArena r.1))
    (fun ⟨a, ac, j⟩ y hinv step => by
      unfold ssa_sym.sym.Arena.rebuild_loop3.body at step; dsimp only at step
      split at step
      · peel_bind step as ⟨i2, b⟩
        peel_bind step as ⟨a1, ac1⟩ with hbr
        peel_bind step as j1
        ok_inj step; subst step
        dsimp only
        have hstep : a.nodes.val <+: a1.nodes.val ∧ NoNewVal (wArena a) (wArena a1) := by
          split at hbr
          · peel_bind hbr as ⟨a2, base⟩ with hb
            peel_bind hbr as ⟨ac2, a3⟩ with hint
            have e := Result.ok_injective hbr
            cases e
            have hb' : a.nodes.val <+: a2.nodes.val ∧ NoNewVal (wArena a) (wArena a2) := by
              split at hb
              · peel_bind hb as ⟨base1, a3'⟩ with himm
                cases Result.ok_injective hb
                exact noNewVal_imm himm
              · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb; exact noNewVal_refl' a
            exact noNewVal_step hb' (noNewVal_intern hint rfl)
          · ok_inj hbr; obtain ⟨rfl, rfl⟩ := hbr; exact noNewVal_refl' a
        exact noNewVal_step hinv hstep
      · simp at step)
    (fun ⟨a, ac, j⟩ r hinv step => by
      unfold ssa_sym.sym.Arena.rebuild_loop3.body at step; dsimp only at step
      split at step
      · peel_bind step as ⟨i2, b⟩
        peel_bind step as ⟨a1, ac1⟩
        peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact hinv)
    _ _ (noNewVal_refl' ar) h

private theorem noNewVal_rebuild {ar ar' : Coh.Arena} {terms terms' : alloc.vec.Vec (U32 × Bool)}
    {k : U64} {id : U32}
    (h : ssa_sym.sym.Arena.rebuild ar terms k = ok (id, ar', terms')) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold ssa_sym.sym.Arena.rebuild at h
  peel_bind h as terms1
  peel_bind h as live
  peel_bind h as ⟨a1, ac1⟩ with hl2
  peel_bind h as ⟨a2, ac2⟩ with hl3
  have h12 := noNewVal_step (noNewVal_rebuild_loop2 hl2) (noNewVal_rebuild_loop3 hl3)
  change (if ac2 = ssa_sym.sym.NONE then _ else _) = _ at h
  split at h
  · peel_bind h as ⟨ac3, a3⟩ with himm
    cases Result.ok_injective h
    exact noNewVal_step h12 (noNewVal_imm himm)
  · split at h
    · ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h; exact h12
    · peel_bind h as ⟨c, a3⟩ with himm
      peel_bind h as ⟨ac3, a4⟩ with hint
      cases Result.ok_injective h
      exact noNewVal_step h12 (noNewVal_step (noNewVal_imm himm) (noNewVal_intern hint rfl))

private theorem noNewVal_add {ar ar' : Coh.Arena} {a b : U32} {neg : Bool} {id : U32}
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold ssa_sym.sym.Arena.add at h
  peel_bind h as ⟨b1, terms, k⟩
  peel_bind h as ⟨terms1, k1, ok1⟩
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · peel_bind h as ⟨i, a1, _⟩ with hreb
    cases Result.ok_injective h
    exact noNewVal_rebuild hreb
  · by_cases hneg : neg = true
    · rw [ite_eq_left hneg] at h
      peel_bind h as n with hn
      cases Result.ok_injective hn
      exact noNewVal_intern h rfl
    · rw [ite_eq_right hneg] at h
      peel_bind h as n with hn
      cases Result.ok_injective hn
      exact noNewVal_intern h rfl

/-- **`apply_src_projs` interns only `Imm`/`Add`/`Sub`/`Load` nodes**: never a value node. -/
theorem noNewVal_apply_src_projs {ar ar1 : Coh.Arena} {st st1 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ NoNewVal (wArena ar) (wArena ar1) := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  cases e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun s => ar.nodes.val <+: s.1.nodes.val ∧ NoNewVal (wArena ar) (wArena s.1))
    (fun r => ar.nodes.val <+: r.1.nodes.val ∧ NoNewVal (wArena ar) (wArena r.1))
    (fun ⟨a, s, ws, kl, j⟩ y hinv step => by
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as p
        peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
        peel_bind step as j1
        ok_inj step; subst step
        dsimp only
        have hstep : a.nodes.val <+: a1.nodes.val ∧ NoNewVal (wArena a) (wArena a1) := by
          split at hbr
          · peel_bind hbr as bk
            peel_bind hbr as ⟨s2, w1⟩
            change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = _ at hbr
            split at hbr
            · peel_bind hbr as b
              peel_bind hbr as v3
              peel_bind hbr as b1
              peel_bind hbr as v4
              peel_bind hbr as v5
              peel_bind hbr as i1
              peel_bind hbr as ⟨k, a2⟩ with himm
              peel_bind hbr as ⟨ad, a3⟩ with hadd
              peel_bind hbr as ⟨l, a4⟩ with hint
              peel_bind hbr as v6
              cases Result.ok_injective hbr
              exact noNewVal_step (noNewVal_imm himm)
                (noNewVal_step (noNewVal_add hadd) (noNewVal_intern hint rfl))
            · peel_bind hbr as kl2; cases Result.ok_injective hbr; exact noNewVal_refl' a
          · cases Result.ok_injective hbr; exact noNewVal_refl' a
        exact noNewVal_step hinv hstep
      · simp at step)
    (fun ⟨a, s, ws, kl, j⟩ r hinv step => by
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as p
        peel_bind step as ⟨a1, s1, ws1, kl1⟩
        peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact hinv)
    _ _ (noNewVal_refl' ar) hl

/-! ## No-op and `NodeFacts` preservation for `apply_src_projs` -/

theorem apply_src_projs_noop {ar ar1 : Coh.Arena} {st st1 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hnone : ∀ p ∈ ps.src_projs.val, p.at ≠ at_) :
    ar1 = ar ∧ st1 = st ∧ ps1 = ps := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  have hres := BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.1 = ar ∧ y.2.1 = st ∧ y.2.2.1 = ps.src_proj_words)
    (fun y => y.1 = ar ∧ y.2.1 = st ∧ y.2.2 = ps.src_proj_words)
    (fun ⟨a, s, ws, kl, j⟩ x' ⟨ha, hs, hws⟩ step => by
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as p with hp
        peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr
        peel_bind step as j1
        ok_inj step; subst step
        obtain ⟨hj, hpe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
        have hpmem : p ∈ ps.src_projs.val := by rw [hpe]; exact List.getElem_mem hj
        rw [if_neg (hnone p hpmem)] at hbr
        have e3 := Result.ok_injective hbr
        cases e3
        exact ⟨ha, hs, hws⟩
      · simp at step)
    (fun ⟨a, s, ws, kl, j⟩ x' ⟨ha, hs, hws⟩ step => by
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact ⟨ha, hs, hws⟩)
    _ _ ⟨rfl, rfl, rfl⟩ hl
  obtain ⟨rfl, rfl, rfl⟩ := hres
  exact ⟨rfl, rfl, rfl⟩

theorem nodeFacts_apply_src_projs {ar ar1 : Coh.Arena} {st st1 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hov : ar1.overflow = false)
    (htIn0 : ∀ t ∈ st.terms.val, t.val < ar.nodes.val.length)
    (hpwIn0 : ∀ q ∈ ps.src_proj_words.val, q.2.val < ar.nodes.val.length)
    (hpwNoVal : ∀ q ∈ ps.src_proj_words.val,
      ((wArena ar)[q.2.val]?.any BeamcProofs.SsaSym.W.isValueNode) = false)
    (nf : NodeFacts ar st vn)
    (hobj : ∀ p ∈ ps.src_projs.val, p.at = at_ → ∀ (t : U32) x,
      ar.nodes.val[t.val]? = some (.Val p.obj) →
      vn t.val = some (.Term, x) →
      ptag x = p.tag.val ∧ (p.size > 0#i64 → ∃ es, x = .tuple es ∧ p.size.val ≤ es.length + 1)) :
    NodeFacts ar1 st1 vn := by
  obtain ⟨pre, -, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields h
  obtain ⟨htIn, -, hpwIn, htg, hsz, hpwNew⟩ := apply_src_projs_tts h hov htIn0 hpwIn0
  have oldVal : ∀ (t : U32), t.val < ar.nodes.val.length →
      ((wArena ar1)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ((wArena ar)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
    intro t ht hv
    have hl : t.val < (wArena ar).length := by simpa [wArena] using ht
    rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre)
      (List.getElem?_eq_getElem hl), ← List.getElem?_eq_getElem hl] at hv
  have pwNoVal1 : ∀ q ∈ ps1.src_proj_words.val,
      ((wArena ar1)[q.2.val]?.any BeamcProofs.SsaSym.W.isValueNode) = false := by
    intro q hq
    rcases hpwNew q hq with h0 | ⟨_, _, _, _, ad, hld⟩
    · have hl : q.2.val < (wArena ar).length := by simpa [wArena] using hpwIn0 q h0
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre)
        (List.getElem?_eq_getElem hl), ← List.getElem?_eq_getElem hl]
      exact hpwNoVal q h0
    · have hw := BeamcProofs.CertCheck.Rebuild.w_plain hld (by simp [decodeLeaf])
      rw [hw]; simp [BeamcProofs.SsaSym.W.isValueNode, ofExtracted]
  have eIn : ∀ {e1 : U32} {p : certcheck_mach.path_check.SrcProj},
      ((e1 ∈ st.terms.val ∧ ∃ v, ar.nodes.val[e1.val]? = some (.Val v) ∧ p.obj = v) ∨
       (∃ q ∈ ps.src_proj_words.val, q.2 = e1 ∧ ar.nodes.val[e1.val]? = some (.Val p.obj)) ∨
       ∃ q ∈ ps1.src_proj_words.val, q.1 = p.obj ∧ q.2 = e1) →
      e1.val < ar1.nodes.val.length := by
    rintro e1 p (⟨ht0, -⟩ | ⟨q, hq, rfl, -⟩ | ⟨q, hq, -, rfl⟩)
    · exact Nat.lt_of_lt_of_le (htIn0 e1 ht0) pre.length_le
    · exact Nat.lt_of_lt_of_le (hpwIn0 q hq) pre.length_le
    · exact hpwIn q hq
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t x hv hvn => ⟨?_, ?_⟩⟩
  · rcases htg e he with h0 | ⟨p, -, -, -, hsrc⟩
    · exact Nat.lt_of_lt_of_le (nf.tagsIn e h0) pre.length_le
    · exact eIn hsrc
  · rcases hsz e he with h0 | ⟨p, -, -, -, -, hsrc⟩
    · exact Nat.lt_of_lt_of_le (nf.sizesIn e h0) pre.length_le
    · exact eIn hsrc
  · rcases hsz e he with h0 | ⟨_, -, -, hpos, heq, -⟩
    · exact nf.sizesPos e h0
    · rw [heq]; scalar_tac
  · rintro e he rfl
    rcases htg e he with h0 | ⟨p, hp, hpat, htag, hsrc⟩
    · exact (nf.val e.1 x (oldVal e.1 (nf.tagsIn e h0) hv) hvn).1 e h0 rfl
    · rw [htag]
      rcases hsrc with ⟨_, v, hval, rfl⟩ | ⟨_, _, _, hval⟩ | ⟨q, hq, -, hqe⟩
      · exact (hobj p hp hpat e.1 x hval hvn).1
      · exact (hobj p hp hpat e.1 x hval hvn).1
      · rw [← hqe, pwNoVal1 q hq] at hv; cases hv
  · rintro e he rfl
    rcases hsz e he with h0 | ⟨p, hp, hpat, hpos, hszEq, hsrc⟩
    · exact (nf.val e.1 x (oldVal e.1 (nf.sizesIn e h0) hv) hvn).2 e h0 rfl
    · rw [hszEq]
      rcases hsrc with ⟨_, v, hval, rfl⟩ | ⟨_, _, _, hval⟩ | ⟨q, hq, -, hqe⟩
      · exact (hobj p hp hpat e.1 x hval hvn).2 hpos
      · exact (hobj p hp hpat e.1 x hval hvn).2 hpos
      · rw [← hqe, pwNoVal1 q hq] at hv; cases hv

theorem apply_src_projs_start_noop {P : WEnv → Prop}
    {Zn : Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar ar1 : Coh.Arena} {st st1 : MState} {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hc : CohAtP P Zn R hv cm ma vn npin lits (ar, st))
    (htags0 : st.tags.val = []) (hsizes0 : st.sizes.val = [])
    (hpw0 : ps.src_proj_words.val = [])
    (hnone : ∀ p ∈ ps.src_projs.val, p.at ≠ at_) :
    CohAtP P Zn R hv cm ma vn npin lits (ar1, st1) ∧
    NodeFacts ar1 st1 vn ∧
    (∀ (t : U32) (p : U32 × U32), p ∈ ps1.src_proj_words.val → p.2 = t →
      WordNode ar1 t.val ∧ ∃ w x, npin t.val = some w ∧
        BeamcProofs.Sim.LaneRepr hv .Term w x ∧ ObjFacts st1 t x) := by
  obtain ⟨rfl, rfl, rfl⟩ := apply_src_projs_noop h hnone
  refine ⟨hc, NodeFacts.nil htags0 hsizes0, ?_⟩
  intro t p hp _
  rw [hpw0] at hp
  cases hp

/-! ## Field-word extraction and start-path `apply_src_projs` preservation -/

/-- A valid source projection step (`TupleGet`, `ConsHead`, or `ConsTail`) applied to a `FullRepr`
word yields a matching tag/size bound and a readable, 8-byte-aligned field word in `hv` that
represents the projected value `y`. -/
def ProjShape (p : certcheck_mach.path_check.SrcProj) (x y : BeamcProofs.Spec.FullVal) : Prop :=
  (p.tag = abi.TAG_PRIMARY_BOXED ∧
    ∃ (es : List BeamcProofs.Spec.FullVal) (idx : Nat) (hidx : idx < es.length),
      x = .tuple es ∧ p.size.val = 2 + idx ∧ p.off.val = 8 * idx + 6 ∧ y = es[idx]) ∨
  (p.tag = abi.TAG_PRIMARY_LIST ∧
    ∃ (hd tl : BeamcProofs.Spec.FullVal),
      x = .cons hd tl ∧ p.size = 0#i64 ∧
      ((p.off = (-1)#i64 ∧ y = hd) ∨ (p.off = 7#i64 ∧ y = tl)))

theorem proj_field_repr {hv : BeamcProofs.Sim.HeapView} {w : BitVec 64}
    {p : certcheck_mach.path_check.SrcProj} {x y : BeamcProofs.Spec.FullVal}
    (hr : BeamcProofs.Sim.FullRepr hv w x) (hp : ProjShape p x y)
    (hfin : ∀ ad x', hv.stable ad = some x' → ad + 8 ≤ 2 ^ 64) :
    ptag x = p.tag.val ∧
    (p.size > 0#i64 → ∃ es, x = .tuple es ∧ p.size.val ≤ es.length + 1) ∧
    ∃ w' : UInt64,
      hv.stable (w + p.off.bv).toNat = some w' ∧
      BeamcProofs.Sim.FullRepr hv (BitVec.ofNat 64 w'.toNat) y := by
  rcases hp with ⟨htag, es, idx, hidx, rfl, hsz, hoff, rfl⟩ | ⟨htag, hd, tl, rfl, hsz, hoff⟩
  · obtain ⟨ptr, ws, -, hlt, hw, hlen, -, hws, rws⟩ := BeamcProofs.Sim.FullRepr.tuple_fields hr
    have hidx' : idx < ws.length := by omega
    have hst := BeamcProofs.Sim.WordsAt.get idx hidx' hws
    have hbound := hfin _ _ hst
    have hr' := (List.forall₂_iff_get.mp rws).2 idx hidx' hidx
    have hptr : ptr + 8 + 8 * idx = (w + p.off.bv).toNat := by
      have hb := BeamcProofs.CertCheck.BootRegion.toNat_add_int (x := w) (k := p.off)
        (by omega) (by omega)
      omega
    refine ⟨by rw [htag]; simp [ptag, abi.TAG_PRIMARY_BOXED],
      fun _ => ⟨es, rfl, by omega⟩,
      ws[idx], by rw [← hptr]; exact hst, hr'⟩
  · obtain ⟨ptr, hw', tw', -, hlt, hw, ⟨hh, ht, _⟩, rh, rt⟩ := BeamcProofs.Sim.FullRepr.cons_cells hr
    refine ⟨by rw [htag]; simp [ptag, abi.TAG_PRIMARY_LIST],
      fun hpos => by rw [hsz] at hpos; simp at hpos, ?_⟩
    rcases hoff with ⟨hoff, rfl⟩ | ⟨hoff, rfl⟩
    · have hptr : (w + p.off.bv).toNat = ptr := by
        have hv : p.off.val = -1 := by rw [hoff]; decide
        have hb := BeamcProofs.CertCheck.BootRegion.toNat_add_int (x := w) (k := p.off)
          (by omega) (by omega)
        omega
      exact ⟨hw', by rw [hptr]; exact hh, rh⟩
    · have hbound := hfin _ _ ht
      have hptr : (w + p.off.bv).toNat = ptr + 8 := by
        have hv : p.off.val = 7 := by rw [hoff]; decide
        have hb := BeamcProofs.CertCheck.BootRegion.toNat_add_int (x := w) (k := p.off)
          (by omega) (by omega)
        omega
      exact ⟨tw', by rw [hptr]; exact ht, rt⟩

/-- `ObjFacts` is preserved when appending a matching tag entry for the same node. -/
theorem objFacts_push_tag {st st1 : MState} {t : U32} {x : BeamcProofs.Spec.FullVal}
    {e : U32 × U64} (ho : ObjFacts st t x) (htags : st1.tags.val = st.tags.val ++ [e])
    (hsizes : st1.sizes.val = st.sizes.val) (ht : e.1 = t → e.2.val = ptag x) :
    ObjFacts st1 t x := by
  refine ⟨fun e' he' hEq => ?_, fun e' he' hEq => ho.2 e' (hsizes ▸ he') hEq⟩
  rw [htags] at he'
  rcases List.mem_append.mp he' with h0 | h1
  · exact ho.1 e' h0 hEq
  · have : e' = e := by simpa using h1
    subst this; exact (ht hEq).symm

/-- `ObjFacts` is preserved when appending a matching size entry for the same node. -/
theorem objFacts_push_size {st st1 : MState} {t : U32} {x : BeamcProofs.Spec.FullVal}
    {e : U32 × I64} (ho : ObjFacts st t x) (htags : st1.tags.val = st.tags.val)
    (hsizes : st1.sizes.val = st.sizes.val ++ [e])
    (hsz : e.1 = t → ∃ es, x = .tuple es ∧ e.2.val ≤ es.length + 1) :
    ObjFacts st1 t x := by
  refine ⟨fun e' he' hEq => ho.1 e' (htags ▸ he') hEq, fun e' he' hEq => ?_⟩
  rw [hsizes] at he'
  rcases List.mem_append.mp he' with h0 | h1
  · exact ho.2 e' h0 hEq
  · have : e' = e := by simpa using h1
    subst this; exact hsz hEq

/-- If `st` keeps all prior `tags`/`sizes` and only adds entries matching `x`, `ObjFacts` is kept. -/
theorem objFacts_mono {st st1 : MState} {t : U32} {x : BeamcProofs.Spec.FullVal}
    (ht : ∀ e ∈ st1.tags.val, e ∈ st.tags.val ∨ (e.1 = t → e.2.val = ptag x))
    (hsz : ∀ e ∈ st1.sizes.val, e ∈ st.sizes.val ∨
      (e.1 = t → ∃ es, x = .tuple es ∧ e.2.val ≤ es.length + 1))
    (ho : ObjFacts st t x) : ObjFacts st1 t x :=
  ⟨fun e he hEq => (ht e he).elim (fun h0 => ho.1 e h0 hEq) (fun h1 => (h1 hEq).symm),
   fun e he hEq => (hsz e he).elim (fun h0 => ho.2 e h0 hEq) (fun h1 => h1 hEq)⟩

/-- `apply_src_projs_loop` only grows the arena and propagates overflow monotonically. -/
private theorem apply_src_projs_loop_prefix
    {ar ar' : Coh.Arena} {st st' : MState}
    {ps : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {ws ws' : alloc.vec.Vec (U32 × U32)} {killed : alloc.vec.Vec U32} {at_ : U32} {count j : Usize}
    (hl : certcheck_mach.path_check.apply_src_projs_loop ar st ps ws at_ count killed j = ok (ar', st', ws')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) := by
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun y => ar.nodes.val <+: y.1.nodes.val ∧ (ar.overflow = true → y.1.overflow = true))
    (fun y => ar.nodes.val <+: y.1.nodes.val ∧ (ar.overflow = true → y.1.overflow = true))
    (fun ⟨a, s, w, kl, i⟩ _ ⟨pre, hov⟩ step => by
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, w1, kl1⟩ with hbr; peel_bind step as i1
        ok_inj step; subst step
        split at hbr
        · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w2⟩ with hw2
          change (if (w2 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, w1, kl1) at hbr
          split at hbr
          · peel_bind hbr as b'; peel_bind hbr as v3; peel_bind hbr as b1'; peel_bind hbr as v4
            peel_bind hbr as v5; peel_bind hbr as i1'
            obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            peel_bind hbr as v6
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
            have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
            have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
            have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
            exact ⟨pre.trans (g1.1.trans (g2.1.trans g3.1)), fun h => g3.2 (g2.2.1 (g1.2 (hov h)))⟩
          · peel_bind hbr as kl2
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
            exact ⟨pre, hov⟩
        · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
          exact ⟨pre, hov⟩
      · simp at step)
    (fun ⟨a, s, w, kl, i⟩ _ inv step => by
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, w1, kl1⟩; peel_bind step as i1; simp at step
      · ok_inj step; subst step; exact inv)
    _ _ ⟨List.prefix_refl _, id⟩ hl

/-- If `s4` only extends `s`'s `tags`/`sizes` at `w1` with facts matching `x`, and `s4.terms` only
extends `s.terms` with `w1`, then every `TermWord` of `s4` stays in `Zn.heap`. -/
private theorem termWord_region_step {Zn : Zones} {hv : BeamcProofs.Sim.HeapView}
    {s s4 : MState} {w1 : U32} {p : certcheck_mach.path_check.SrcProj}
    {ρ : Nat → BitVec 64} {x : BeamcProofs.Spec.FullVal}
    (zone : ∀ ad x', hv.stable ad = some x' → ad + 8 ≤ 2 ^ 64 ∧ Zn.heap ad 8)
    (htags_sub : ∀ e ∈ s4.tags.val, e ∈ s.tags.val ∨ e = (w1, p.tag))
    (hsizes_sub : ∀ e ∈ s4.sizes.val, e ∈ s.sizes.val ∨ (p.size > 0#i64 ∧ e = (w1, p.size)))
    (hw1_tag : ptag x = p.tag.val)
    (hw1_sz : p.size > 0#i64 → ∃ es, x = .tuple es ∧ p.size.val ≤ es.length + 1)
    (hw1_obj : ObjFacts s w1 x)
    (hrep_of_term : ∀ b ∈ s.terms.val, ∃ x', BeamcProofs.Sim.FullRepr hv (ρ b.val) x' ∧ ObjFacts s b x')
    (hterm_sub : ∀ b ∈ s4.terms.val, b ∈ s.terms.val ∨ b = w1)
    {b : U32} {k : I64} {wd : U8} (htw : TermWord b k wd s4)
    (hnew : ∀ (q : U32) (hq : q = w1), ObjFacts s4 q x → TermWord q k wd s4 →
      (ρ q.val + k.bv).toNat + wd.val ≤ 2 ^ 64 ∧ Zn.heap (ρ q.val + k.bv).toNat wd.val) :
    (ρ b.val + k.bv).toNat + wd.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat wd.val := by
  by_cases hbw : b = w1
  · subst hbw
    have ho4 : ObjFacts s4 b x := objFacts_mono
      (fun e he => (htags_sub e he).imp_right fun h => by rw [h]; intro _; exact hw1_tag.symm)
      (fun e he => (hsizes_sub e he).imp_right fun ⟨hpos, h⟩ => by rw [h]; intro _; exact hw1_sz hpos)
      hw1_obj
    exact hnew b rfl ho4 htw
  · have hmem : b ∈ s4.terms.val := by
      have hm := BeamcProofs.CertCheck.Region.contains_mem (xs := s4.terms.deref) htw.1
      rwa [BeamcProofs.Ssa.deref_val] at hm
    have hb_s : b ∈ s.terms.val := (hterm_sub b hmem).resolve_right hbw
    obtain ⟨x', hrx', hox'⟩ := hrep_of_term b hb_s
    have hox4 : ObjFacts s4 b x' := objFacts_mono
      (fun e he => (htags_sub e he).imp_right fun h => by rw [h]; intro hEq; exact absurd hEq.symm hbw)
      (fun e he => (hsizes_sub e he).imp_right fun ⟨_, h⟩ => by rw [h]; intro hEq; exact absurd hEq.symm hbw)
      hox'
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone hrx' hox4 htw

private theorem contains_of_push_ne {xs ys : alloc.vec.Vec U32} {w1 b : U32}
    (heq : ys.val = xs.val ++ [w1]) (hbw : b ≠ w1)
    (h : certcheck_mach.contains (alloc.vec.Vec.deref ys) b = ok true) :
    certcheck_mach.contains (alloc.vec.Vec.deref xs) b = ok true := by
  have hm := BeamcProofs.CertCheck.Region.contains_mem h
  rw [BeamcProofs.Ssa.deref_val, heq] at hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact BeamcProofs.CertCheck.Region.contains_of_mem (by rwa [BeamcProofs.Ssa.deref_val])
  · simp only [List.mem_singleton] at h2; exact absurd h2 hbw

private theorem fact_of_snoc_ne {xs ys : alloc.vec.Vec (U32 × U64)} {w1 b : U32} {tv : U64}
    (heq : ys.val = xs.val ++ [(w1, tv)]) (hbw : b ≠ w1) {tag : U64}
    (h : certcheck_mach.fact_of (alloc.vec.Vec.deref ys) b = ok tag) :
    certcheck_mach.fact_of (alloc.vec.Vec.deref xs) b = ok tag := by
  unfold certcheck_mach.fact_of certcheck_mach.fact_of_loop at h ⊢
  suffices ∀ (i : Usize) (out : U64), i.val ≤ xs.val.length →
      loop (fun (i1, o1) => certcheck_mach.fact_of_loop.body ys.deref b i1 o1) (i, out) = ok tag →
      loop (fun (i1, o1) => certcheck_mach.fact_of_loop.body xs.deref b i1 o1) (i, out) = ok tag from
    this 0#usize core.num.U64.MAX (Nat.zero_le _) h
  intro i out hi hl
  generalize hk : xs.val.length - i.val = k
  induction k generalizing i out with
  | zero =>
    have hie : i.val = xs.val.length := by omega
    rw [loop.eq_1] at hl ⊢
    obtain ⟨r_y, hr_y, hl_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    unfold certcheck_mach.fact_of_loop.body at hr_y ⊢
    have hlt_y' : i < Slice.len ys.deref := by simp [Slice.len, alloc.vec.Vec.deref, heq]; omega
    have hge_x' : ¬ (i < Slice.len xs.deref) := by simp [Slice.len, alloc.vec.Vec.deref]; omega
    simp only [hlt_y', hge_x', ↓reduceIte] at hr_y ⊢
    by_cases ho : out = core.num.U64.MAX
    · simp only [ho, ↓reduceIte] at hr_y
      obtain ⟨⟨a, t⟩, hidx, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
      obtain ⟨hlt_idx, hget0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
      have hget : ys.val[i.val]? = some (a, t) := by
        rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hlt_idx)]
        exact congrArg some (by simpa [BeamcProofs.Ssa.deref_val] using hget0.symm)
      rw [heq, hie, List.getElem?_append_right (le_refl _)] at hget
      simp at hget; obtain ⟨rfl, rfl⟩ := hget
      have hne : w1 ≠ b := hbw.symm
      change (Std.bind (if w1 = b then ok tv else ok core.num.U64.MAX) fun out1 =>
        Std.bind (i + 1#usize) fun i4 => ok (ControlFlow.cont (i4, out1))) = ok r_y at hr_y
      rw [if_neg hne, bind_ok] at hr_y
      obtain ⟨i4, hi4, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
      have hr_eq := Result.ok_injective hr_y; subst hr_eq
      dsimp only at hl_y
      rw [loop.eq_1] at hl_y
      obtain ⟨r_y2, hr_y2, hl_y2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl_y
      unfold certcheck_mach.fact_of_loop.body at hr_y2
      have hge_y : ¬ (i4 < Slice.len ys.deref) := by
        have := usize_add_one hi4; simp [Slice.len, alloc.vec.Vec.deref, heq]; omega
      simp only [hge_y, ↓reduceIte] at hr_y2
      have hr_eq2 := Result.ok_injective hr_y2; subst hr_eq2
      dsimp only at hl_y2
      simp only [bind_ok, ho] at hl_y2 ⊢
      exact hl_y2
    · simp only [ho, ↓reduceIte] at hr_y
      have hr_eq := Result.ok_injective hr_y; subst hr_eq
      dsimp only at hl_y
      simp only [bind_ok] at hl_y ⊢
      exact hl_y
  | succ k ih =>
    have hlt_x : i < Slice.len xs.deref := by simp [Slice.len, alloc.vec.Vec.deref]; omega
    have hlt_y : i < Slice.len ys.deref := by simp [Slice.len, alloc.vec.Vec.deref, heq]; omega
    rw [loop.eq_1] at hl ⊢
    obtain ⟨r_y, hr_y, hl_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    unfold certcheck_mach.fact_of_loop.body at hr_y ⊢
    simp only [hlt_x, hlt_y, ↓reduceIte] at hr_y ⊢
    by_cases ho : out = core.num.U64.MAX
    · simp only [ho, ↓reduceIte] at hr_y ⊢
      obtain ⟨⟨a, t⟩, hidx, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
      obtain ⟨hlt_idx, hget0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
      have hget_y : ys.val[i.val]? = some (a, t) := by
        rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hlt_idx)]
        exact congrArg some (by simpa [BeamcProofs.Ssa.deref_val] using hget0.symm)
      have hget_x : xs.val[i.val]? = some (a, t) := by
        rwa [heq, List.getElem?_append_left (by omega)] at hget_y
      have hilt_x : i.val < xs.deref.val.length := by simp [alloc.vec.Vec.deref]; omega
      have hidx_x : Slice.index_usize xs.deref i = ok (a, t) := by
        unfold Slice.index_usize
        rw [show xs.deref[i]? = xs.val[i.val]? from by simp [alloc.vec.Vec.deref], hget_x]
      rw [hidx_x, bind_ok]
      obtain ⟨o1, ho1, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
      obtain ⟨i4, hi4, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
      have hr_eq := Result.ok_injective hr_y; subst hr_eq
      change (Std.bind (Std.bind (if a = b then ok t else ok core.num.U64.MAX) fun out1 =>
        Std.bind (i + 1#usize) fun i4 => ok (ControlFlow.cont (i4, out1))) _) = ok tag
      rw [ho1, bind_ok, hi4, bind_ok, bind_ok]
      dsimp only at hl_y ⊢
      exact ih i4 o1 (by have := usize_add_one hi4; omega) hl_y (by have := usize_add_one hi4; omega)
    · simp only [ho, ↓reduceIte] at hr_y ⊢
      have hr_eq := Result.ok_injective hr_y; subst hr_eq
      simp only [bind_ok] at hl_y ⊢
      exact hl_y

private theorem size_of_obj_snoc_ne {xs ys : alloc.vec.Vec (U32 × I64)} {w1 b : U32} {sv : I64}
    (heq : ys.val = xs.val ++ [(w1, sv)]) (hbw : b ≠ w1) {sz : I64}
    (h : certcheck_mach.size_of_obj (alloc.vec.Vec.deref ys) b = ok sz) :
    certcheck_mach.size_of_obj (alloc.vec.Vec.deref xs) b = ok sz := by
  unfold certcheck_mach.size_of_obj certcheck_mach.size_of_obj_loop at h ⊢
  suffices ∀ (i : Usize) (out : I64), i.val ≤ xs.val.length →
      loop (fun (i1, o1) => certcheck_mach.size_of_obj_loop.body ys.deref b i1 o1) (i, out) = ok sz →
      loop (fun (i1, o1) => certcheck_mach.size_of_obj_loop.body xs.deref b i1 o1) (i, out) = ok sz from
    this 0#usize 1#i64 (Nat.zero_le _) h
  intro i out hi hl
  generalize hk : xs.val.length - i.val = k
  induction k generalizing i out with
  | zero =>
    have hie : i.val = xs.val.length := by omega
    rw [loop.eq_1] at hl ⊢
    obtain ⟨r_y, hr_y, hl_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    unfold certcheck_mach.size_of_obj_loop.body at hr_y ⊢
    have hlt_y : i < Slice.len ys.deref := by simp [Slice.len, alloc.vec.Vec.deref, heq]; omega
    have hge_x : ¬ (i < Slice.len xs.deref) := by simp [Slice.len, alloc.vec.Vec.deref]; omega
    simp only [hlt_y, hge_x, ↓reduceIte] at hr_y ⊢
    obtain ⟨⟨a, t⟩, hidx, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
    obtain ⟨hlt_idx, hget0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
    have hget : ys.val[i.val]? = some (a, t) := by
      rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hlt_idx)]
      exact congrArg some (by simpa [BeamcProofs.Ssa.deref_val] using hget0.symm)
    rw [heq, hie, List.getElem?_append_right (le_refl _)] at hget
    simp at hget; obtain ⟨rfl, rfl⟩ := hget
    have hne : w1 ≠ b := hbw.symm
    change (Std.bind (if w1 = b then (if sv > out then ok sv else ok out) else ok out) fun out1 =>
      Std.bind (i + 1#usize) fun i4 => ok (ControlFlow.cont (i4, out1))) = ok r_y at hr_y
    rw [if_neg hne, bind_ok] at hr_y
    obtain ⟨i4, hi4, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
    have hr_eq := Result.ok_injective hr_y; subst hr_eq
    dsimp only at hl_y
    rw [loop.eq_1] at hl_y
    obtain ⟨r_y2, hr_y2, hl_y2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl_y
    unfold certcheck_mach.size_of_obj_loop.body at hr_y2
    have hge_y : ¬ (i4 < Slice.len ys.deref) := by
      have := usize_add_one hi4; simp [Slice.len, alloc.vec.Vec.deref, heq]; omega
    simp only [hge_y, ↓reduceIte] at hr_y2
    have hr_eq2 := Result.ok_injective hr_y2; subst hr_eq2
    simp only [bind_ok] at hl_y2 ⊢
    exact hl_y2
  | succ k ih =>
    have hlt_x : i < Slice.len xs.deref := by simp [Slice.len, alloc.vec.Vec.deref]; omega
    have hlt_y : i < Slice.len ys.deref := by simp [Slice.len, alloc.vec.Vec.deref, heq]; omega
    rw [loop.eq_1] at hl ⊢
    obtain ⟨r_y, hr_y, hl_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    unfold certcheck_mach.size_of_obj_loop.body at hr_y ⊢
    simp only [hlt_x, hlt_y, ↓reduceIte] at hr_y ⊢
    obtain ⟨⟨a, t⟩, hidx, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
    obtain ⟨hlt_idx, hget0⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hidx
    have hget_y : ys.val[i.val]? = some (a, t) := by
      rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hlt_idx)]
      exact congrArg some (by simpa [BeamcProofs.Ssa.deref_val] using hget0.symm)
    have hget_x : xs.val[i.val]? = some (a, t) := by
      rwa [heq, List.getElem?_append_left (by omega)] at hget_y
    have hilt_x : i.val < xs.deref.val.length := by simp [alloc.vec.Vec.deref]; omega
    have hidx_x : Slice.index_usize xs.deref i = ok (a, t) := by
      unfold Slice.index_usize
      rw [show xs.deref[i]? = xs.val[i.val]? from by simp [alloc.vec.Vec.deref], hget_x]
    rw [hidx_x, bind_ok]
    obtain ⟨o1, ho1, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
    obtain ⟨i4, hi4, hr_y⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr_y
    have hr_eq := Result.ok_injective hr_y; subst hr_eq
    change (Std.bind (Std.bind (if a = b then (if t > out then ok t else ok out) else ok out) fun out1 =>
      Std.bind (i + 1#usize) fun i4 => ok (ControlFlow.cont (i4, out1))) _) = ok sz
    rw [ho1, bind_ok, hi4, bind_ok, bind_ok]
    dsimp only at hl_y ⊢
    exact ih i4 o1 (by have := usize_add_one hi4; omega) hl_y (by have := usize_add_one hi4; omega)

private theorem termWord_back_of_ne {s s4 : MState} {w1 b : U32} {k : I64} {wd : U8}
    {tag_v : U64} {sz_v : I64}
    (hterm_eq : s4.terms.val = s.terms.val ∨ s4.terms.val = s.terms.val ++ [w1])
    (htags_eq : s4.tags.val = s.tags.val ∨ s4.tags.val = s.tags.val ++ [(w1, tag_v)])
    (hsizes_eq : s4.sizes.val = s.sizes.val ∨ (sz_v > 0#i64 ∧ s4.sizes.val = s.sizes.val ++ [(w1, sz_v)]))
    (hbw : b ≠ w1) (htw : TermWord b k wd s4) : TermWord b k wd s := by
  obtain ⟨hc, hwd, tag, hft, hbc⟩ := htw
  refine ⟨?_, hwd, tag, ?_, ?_⟩
  · rcases hterm_eq with h | h
    · have hm := BeamcProofs.CertCheck.Region.contains_mem hc
      rw [BeamcProofs.Ssa.deref_val, h] at hm
      exact BeamcProofs.CertCheck.Region.contains_of_mem (by rwa [BeamcProofs.Ssa.deref_val])
    · exact contains_of_push_ne h hbw hc
  · rcases htags_eq with h | h
    · have hd : s4.tags.deref = s.tags.deref := by
        have listN_len : ∀ {α : Type} {n : Nat} (a : Data.ListN.ListN α n),
            a.toList.length = n := by
          intro α n a; induction a with
          | nil => rfl
          | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
        have listN_inj : ∀ {α : Type} {n : Nat} {a b : Data.ListN.ListN α n},
            a.toList = b.toList → a = b := by
          intro α n a b
          induction a with
          | nil =>
            cases b with
            | nil => intro _; rfl
          | cons x xs ih =>
            cases b with
            | cons y ys =>
              intro h'
              simp only [Data.ListN.ListN.toList, List.cons.injEq] at h'
              obtain ⟨rfl, ht⟩ := h'
              exact congrArg (Data.ListN.ListN.cons x) (ih ht)
        cases h1 : s4.tags with | mk sl1 =>
        cases h2 : s.tags with | mk sl2 =>
        rw [h1, h2] at h
        cases sl1 with | mk l1 p1 b1 =>
        cases sl2 with | mk l2 p2 b2 =>
        have hl : l1 = l2 := by
          rw [← listN_len p1, ← listN_len p2]
          exact congrArg List.length h
        subst hl
        have hp : p1 = p2 := listN_inj h
        subst hp
        rfl
      rw [← hd]; exact hft
    · exact fact_of_snoc_ne h hbw hft
  · rcases hbc with hb | hcn
    · left
      unfold BeamcProofs.CertCheck.Region.boxedTest at hb ⊢
      rcases hsizes_eq with h | ⟨_, h⟩
      · have hd : s4.sizes.deref = s.sizes.deref := by
          have listN_len : ∀ {α : Type} {n : Nat} (a : Data.ListN.ListN α n),
              a.toList.length = n := by
            intro α n a; induction a with
            | nil => rfl
            | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
          have listN_inj : ∀ {α : Type} {n : Nat} {a b : Data.ListN.ListN α n},
              a.toList = b.toList → a = b := by
            intro α n a b
            induction a with
            | nil =>
              cases b with
              | nil => intro _; rfl
            | cons x xs ih =>
              cases b with
              | cons y ys =>
                intro h'
                simp only [Data.ListN.ListN.toList, List.cons.injEq] at h'
                obtain ⟨rfl, ht⟩ := h'
                exact congrArg (Data.ListN.ListN.cons x) (ih ht)
          cases h1 : s4.sizes with | mk sl1 =>
          cases h2 : s.sizes with | mk sl2 =>
          rw [h1, h2] at h
          cases sl1 with | mk l1 p1 b1 =>
          cases sl2 with | mk l2 p2 b2 =>
          have hl : l1 = l2 := by
            rw [← listN_len p1, ← listN_len p2]
            exact congrArg List.length h
          subst hl
          have hp : p1 = p2 := listN_inj h
          subst hp
          rfl
        rw [← hd]; exact hb
      · split at hb
        · rename_i htag
          rw [ite_eq_left htag]
          split at hb
          · rename_i hk
            rw [ite_eq_left hk]
            peel_bind hb as i1 with hi1
            peel_bind hb as i2 with hi2
            rw [hi1, bind_ok, hi2, bind_ok]
            split at hb
            · rename_i hmod
              rw [ite_eq_left hmod]
              peel_bind hb as i3 with hi3
              peel_bind hb as i4 with hsz
              have hsz0 := size_of_obj_snoc_ne h hbw hsz
              rw [hi3, bind_ok]
              change (do let i4 ← certcheck_mach.size_of_obj s.sizes.deref b; ok (decide (i3 < i4))) = ok true
              rw [hsz0, bind_ok]
              exact hb
            · simp at hb
          · simp at hb
        · simp at hb
    · exact .inr hcn

private theorem termWord_region_step_gen {Zn : Zones}
    {s s4 : MState} {w1 : U32} {p : certcheck_mach.path_check.SrcProj}
    {ρ : Nat → BitVec 64} {x : BeamcProofs.Spec.FullVal}
    (htags_eq : s4.tags.val = s.tags.val ∨ s4.tags.val = s.tags.val ++ [(w1, p.tag)])
    (hsizes_eq : s4.sizes.val = s.sizes.val ∨ (p.size > 0#i64 ∧ s4.sizes.val = s.sizes.val ++ [(w1, p.size)]))
    (hterm_eq : s4.terms.val = s.terms.val ∨ s4.terms.val = s.terms.val ++ [w1])
    (hw1_tag : ptag x = p.tag.val)
    (hw1_sz : p.size > 0#i64 → ∃ es, x = .tuple es ∧ p.size.val ≤ es.length + 1)
    (hw1_obj : ObjFacts s w1 x)
    (hreg0 : ∀ b k wd, 0 < wd.val → TermWord b k wd s →
      (ρ b.val + k.bv).toNat + wd.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat wd.val)
    {b : U32} {k : I64} {wd : U8} (hw : 0 < wd.val) (htw : TermWord b k wd s4)
    (hnew : ∀ (q : U32) (hq : q = w1), ObjFacts s4 q x → TermWord q k wd s4 →
      (ρ q.val + k.bv).toNat + wd.val ≤ 2 ^ 64 ∧ Zn.heap (ρ q.val + k.bv).toNat wd.val) :
    (ρ b.val + k.bv).toNat + wd.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat wd.val := by
  by_cases hbw : b = w1
  · subst hbw
    have htags_sub : ∀ e ∈ s4.tags.val, e ∈ s.tags.val ∨ e = (b, p.tag) := fun e he => by
      rcases htags_eq with h | h
      · exact .inl (h ▸ he)
      · rw [h] at he; simpa [List.mem_append] using he
    have hsizes_sub : ∀ e ∈ s4.sizes.val, e ∈ s.sizes.val ∨ (p.size > 0#i64 ∧ e = (b, p.size)) := fun e he => by
      rcases hsizes_eq with h | ⟨hpos, h⟩
      · exact .inl (h ▸ he)
      · rw [h] at he
        rcases List.mem_append.mp he with h1 | h2
        · exact .inl h1
        · exact .inr ⟨hpos, by simpa using h2⟩
    have ho4 : ObjFacts s4 b x := objFacts_mono
      (fun e he => (htags_sub e he).imp_right fun h => by rw [h]; intro _; exact hw1_tag.symm)
      (fun e he => (hsizes_sub e he).imp_right fun ⟨hpos, h⟩ => by rw [h]; intro _; exact hw1_sz hpos)
      hw1_obj
    exact hnew b rfl ho4 htw
  · exact hreg0 b k wd hw (termWord_back_of_ne hterm_eq htags_eq hsizes_eq hbw htw)

private theorem contains_false_not_mem {xs : Slice U32} {x : U32}
    (h : certcheck_mach.contains xs x = ok false) : x ∉ xs.val := by
  unfold certcheck_mach.contains certcheck_mach.contains_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (p : Usize × Bool) => certcheck_mach.contains_loop.body xs x p.1 p.2)
    (fun p => p.2 = false → ∀ j (hj : j < xs.val.length), j < p.1.val → xs.val[j] ≠ x)
    (fun b => b = false → x ∉ xs.val) ?_ ?_ (0#usize, false) false
    (fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)) h
  · exact post rfl
  · rintro ⟨i, found⟩ ⟨i', found'⟩ inv step
    unfold certcheck_mach.contains_loop.body at step; dsimp only at step
    split at step
    · split at step
      · simp at step
      · rename_i hnf
        have hf : found = false := by cases found with | false => rfl | true => exact absurd rfl hnf
        peel_bind step as v with hv
        peel_bind step as i1 with hi1
        ok_inj step; rcases step with ⟨rfl, rfl⟩
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
        have hi1v := usize_add_one hi1
        intro hf' j hj hltj
        have hne : v ≠ x := by simpa using hf'
        by_cases hjeq : j = i.val
        · subst hjeq; rw [← he]; exact hne
        · exact inv hf j hj (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (by dsimp only at hltj ⊢; rw [Nat.succ_eq_add_one, ← hi1v]; exact hltj)) hjeq)
    · simp at step
  · rintro ⟨i, found⟩ r inv step
    unfold certcheck_mach.contains_loop.body at step; dsimp only at step
    split at step
    · split at step
      · rename_i hft; ok_inj step; subst step; intro hf; rw [hft] at hf; cases hf
      · peel_bind step as _; peel_bind step as _; simp at step
    · rename_i hge
      ok_inj step; subst step
      intro hf hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have hge' : xs.val.length ≤ i.val := by simpa using hge
      exact inv hf j hj (Nat.lt_of_lt_of_le hj hge') rfl

set_option maxHeartbeats 1200000 in
/-- **Pin-extending `CohAtP` preservation for `apply_src_projs` at the start of a path**
(`st.tags = []`, `st.sizes = []`, `ps.src_proj_words = []`), supporting step-indexed SSA
redefinitions via `valOfStep` and `killed` (Bug #5+#6). -/
theorem cohAtP_apply_src_projs_barrier {P : WEnv → Prop} (hP : FrameStable P)
    {Zn : Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar ar1 : Coh.Arena} {st st1 : MState} {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    {valOfStep : Nat → Nat → Option BeamcProofs.Spec.FullVal}
    {rows : List Nat}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hc : CohAtP P Zn R hv cm ma vn npin lits (ar, st))
    (fa1 : BeamcProofs.CertCheck.Walk.Facts ar1)
    (nf0 : NodeFacts ar st vn)
    (hTags0 : ∀ e ∈ st.tags.val, ∀ a', ar.nodes.val[e.1.val]? ≠ some (.Load a' st.epoch))
    (hSizes0 : ∀ e ∈ st.sizes.val, ∀ a', ar.nodes.val[e.1.val]? ≠ some (.Load a' st.epoch))
    (hpw0 : ps.src_proj_words.val = [])
    (zone : ∀ a x, hv.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8)
    (hMem : ∀ M a x, ma st.epoch.val = some M → hv.stable a = some x → M.read64 a = BitVec.ofNat 64 x.toNat)
    (hHasMem : ∃ M, ma st.epoch.val = some M)
    (hVal : ∀ w v x, w ∈ st.terms.val → ar.nodes.val[w.val]? = some (.Val v) →
      vn w.val = some (.Term, x) → (∃ q ∈ ps.src_projs.val, q.at = at_ ∧ q.obj = v) →
      valOfStep 0 v.val = some x)
    (hTermTy : ∀ t ∈ st.terms.val, ((wArena ar)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (hLen : (ps.src_projs.val.filter (fun p => p.at == at_)).length = rows.length)
    (hPw : rows.Pairwise (· < ·))
    (hStep : ∀ (idx : Nat) (h1 : idx < rows.length) p,
      (ps.src_projs.val.filter (fun p => p.at == at_))[idx]? = some p →
      ∀ x, valOfStep rows[idx] p.obj.val = some x →
        ∃ y, ProjShape p x y ∧ valOfStep (rows[idx] + 1) p.dst.val = some y)
    (hFrame : ∀ (idx : Nat) (h1 : idx < rows.length) p,
      (ps.src_projs.val.filter (fun p => p.at == at_))[idx]? = some p →
      ∀ (v : Nat), v ≠ p.dst.val → valOfStep (rows[idx] + 1) v = valOfStep rows[idx] v)
    (hGap : ∀ k1 k2, k1 ≤ k2 → (∀ r ∈ rows, ¬ (k1 ≤ r ∧ r < k2)) →
      ∀ v, valOfStep k2 v = valOfStep k1 v) :
    ∃ npin' : Nat → Option (BitVec 64),
      (∀ i w, npin i = some w → npin' i = some w) ∧
      CohAtP P Zn R hv cm ma vn npin' lits (ar1, st1) ∧
      NodeFacts ar1 st1 vn ∧
      (∀ (t : U32) (p : U32 × U32), p ∈ ps1.src_proj_words.val → p.2 = t →
        BeamcProofs.CertCheck.CutWalk.WordNode ar1 t.val ∧ ∃ w x, npin' t.val = some w ∧
          BeamcProofs.Sim.LaneRepr hv .Term w x ∧ ObjFacts st1 t x) := by
  obtain ⟨M0, hM0⟩ := hHasMem
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  suffices hloop :
      ∀ (m : Nat) (j : Usize) (a : Coh.Arena) (s : MState) (ws : alloc.vec.Vec (U32 × U32))
        (kl : alloc.vec.Vec U32) (idx cur : Nat)
        (npinC : Nat → Option (BitVec 64)) (EC : WEnv) (ρC : Nat → BitVec 64) (φC : Nat → FlagState),
        ps.src_projs.val.length - j.val = m →
        j.val ≤ ps.src_projs.val.length →
        idx = ((ps.src_projs.val.take j.val).filter (fun p => p.at == at_)).length →
        (∀ r ∈ rows.drop idx, cur ≤ r) →
        (∀ r ∈ rows.take idx, r < cur) →
        certcheck_mach.path_check.apply_src_projs_loop a s ps.src_projs ws at_
          (alloc.vec.Vec.len ps.src_projs) kl j = ok (a', s', w') →
        s.epoch = st.epoch →
        (∀ i w, npin i = some w → npinC i = some w) →
        BeamcProofs.CertCheck.SubstState.Below (a, s) → BeamcProofs.CertCheck.SegStep.BelowM (a, s) → BeamcProofs.CertCheck.Region.RegionBelow s a.nodes.val.length →
        (∀ p ∈ lits.v.val, p.1.val < a.nodes.val.length) →
        Coh Zn R a s EC ρC φC → OpqFree EC →
        BeamcProofs.CertCheck.LiveWalk.Cov EC.live a s →
        LitsTrue ρC lits → BeamcProofs.CertCheck.LiveWalk.LitsRL EC.live a lits →
        EC.view.Le hv → BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena a) EC ρC →
        EC.cmpMem = cm → EC.memAt = ma → EC.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npinC a.nodes.val.length ρC → P EC →
        NodeFacts a s vn →
        (∀ w v x, w ∈ s.terms.val → a.nodes.val[w.val]? = some (.Val v) →
          vn w.val = some (.Term, x) → (∃ q ∈ ps.src_projs.val, q.at = at_ ∧ q.obj = v) →
          valOfStep 0 v.val = some x) →
        (∀ t ∈ s.terms.val, ((wArena a)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
          ∀ ty x, vn t.val = some (ty, x) → ty = .Term) →
        (∀ e ∈ s.tags.val, (∀ a', a.nodes.val[e.1.val]? ≠ some (.Load a' st.epoch)) ∨
          ∃ q ∈ ws.val, q.2 = e.1) →
        (∀ e ∈ s.sizes.val, (∀ a', a.nodes.val[e.1.val]? ≠ some (.Load a' st.epoch)) ∨
          ∃ q ∈ ws.val, q.2 = e.1) →
        (∀ q ∈ ws.val,
          BeamcProofs.CertCheck.CutWalk.WordNode a q.2.val ∧ ∃ w x, npinC q.2.val = some w ∧
            BeamcProofs.Sim.LaneRepr hv .Term w x ∧ ObjFacts s q.2 x ∧
            RL EC.live a q.2.val) →
        (∀ q ∈ ws.val, q.2 ≠ ssa_sym.sym.NONE) →
        (∀ (i : Nat) (hi : i < ws.val.length),
          ws.val[i].1 ∉ kl.val →
          (∀ (i' : Nat) (hi' : i' < ws.val.length), i < i' → ws.val[i'].1 ≠ ws.val[i].1) →
          ∀ w x, npinC ws.val[i].2.val = some w → BeamcProofs.Sim.LaneRepr hv .Term w x →
            valOfStep cur ws.val[i].1.val = some x) →
        (∀ (v : U32), v ∉ kl.val → (∀ q ∈ ws.val, q.1 ≠ v) →
          valOfStep cur v.val = valOfStep 0 v.val) →
        ∃ npin' : Nat → Option (BitVec 64),
          (∀ i w, npin i = some w → npin' i = some w) ∧
          CohAtP P Zn R hv cm ma vn npin' lits (a', s') ∧
          NodeFacts a' s' vn ∧
          (∀ q ∈ w'.val,
            BeamcProofs.CertCheck.CutWalk.WordNode a' q.2.val ∧ ∃ w x, npin' q.2.val = some w ∧
              BeamcProofs.Sim.LaneRepr hv .Term w x ∧ ObjFacts s' q.2 x) by
    obtain ⟨ba0, bm0, rb0, lb0, E0, ρ0, φ0, hco0, opq0, cov0, lt0, lrl0, vw0, ci0,
      ecm0, ema0, evn0, pn0, hPE0⟩ := hc
    obtain ⟨npin', hmono, hc', nf', hws'⟩ := hloop ps.src_projs.val.length 0#usize ar st ps.src_proj_words
      (alloc.vec.Vec.new U32) 0 0
      npin E0 ρ0 φ0 (by simp) (Nat.zero_le _) (by simp) (fun _ _ => Nat.zero_le _) (fun _ hr => by simp at hr)
      hl rfl (fun _ _ hw => hw)
      ba0 bm0 rb0 lb0 hco0 opq0 cov0 lt0 lrl0 vw0 ci0 ecm0 ema0 evn0 pn0 hPE0
      nf0 hVal hTermTy
      (fun e he => .inl (hTags0 e he))
      (fun e he => .inl (hSizes0 e he))
      (fun q hq => by rw [hpw0] at hq; cases hq)
      (fun q hq => by rw [hpw0] at hq; cases hq)
      (fun i hi => by rw [hpw0] at hi; simp at hi)
      (fun _ _ _ => rfl)
    exact ⟨npin', hmono, hc', nf', fun t p hp hpt => hpt ▸ hws' p hp⟩
  intro m
  induction m with
  | zero =>
    intro j a s ws kl idx cur npinC EC ρC φC hm hle _ _ _ hstep _ hmono
      baC bmC rbC lbC hcoC opqC covC ltC lrlC vwC ciC ecmC emaC evnC pnC hPEC nfC _ _ _ _ hwsC _ _ _
    unfold certcheck_mach.path_check.apply_src_projs_loop at hstep
    rw [loop.eq_1] at hstep
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at hstep; dsimp only at hstep
    have hge : ¬ j < alloc.vec.Vec.len ps.src_projs := by
      simp [alloc.vec.Vec.len]; omega
    rw [ite_eq_right hge] at hstep
    simp only [bind_ok] at hstep
    have er := Result.ok_injective hstep
    simp only [Prod.mk.injEq] at er
    obtain ⟨rfl, rfl, rfl⟩ := er
    exact ⟨npinC, hmono,
      ⟨baC, bmC, rbC, lbC, EC, ρC, φC, hcoC, opqC, covC, ltC, lrlC, vwC, ciC,
        ecmC, emaC, evnC, pnC, hPEC⟩,
      nfC, fun q hq => by
      obtain ⟨h1, w, x, h3, h4, h5, _⟩ := hwsC q hq
      exact ⟨h1, w, x, h3, h4, h5⟩⟩
  | succ m' ih =>
    intro j a s ws kl idx cur npinC EC ρC φC hm hle hidx hcur_le hcur_gt hstep hep hmono
      baC bmC rbC lbC hcoC opqC covC ltC lrlC vwC ciC ecmC emaC evnC pnC hPEC nfC hValC hTermTyC hTagsWs hSizesWs hwsC hws_nn hws_val hklC
    unfold certcheck_mach.path_check.apply_src_projs_loop at hstep
    rw [loop.eq_1] at hstep
    obtain ⟨cf, hbody, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at hbody; dsimp only at hbody
    have hlt : j.val < ps.src_projs.val.length := by omega
    rw [ite_eq_left (by simp; exact hlt)] at hbody
    peel_bind hbody as p with hp
    obtain ⟨hjlt, hpget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
    have hpmem : p ∈ ps.src_projs.val := by rw [hpget]; exact List.getElem_mem hjlt
    peel_bind hbody as ⟨a4, s4, ws4, kl4⟩ with hbr
    peel_bind hbody as j1 with hj1
    have hj1v : j1.val = j.val + 1 := usize_add_one hj1
    have hcf := Result.ok_injective hbody
    subst hcf
    dsimp only at hstep
    split at hbr
    · rename_i hpat
      have hpat' : p.at = at_ := hpat
      have htake_eq : (ps.src_projs.val.take j1.val).filter (fun q => q.at == at_) =
          (ps.src_projs.val.take j.val).filter (fun q => q.at == at_) ++ [p] := by
        rw [hj1v, List.take_succ_eq_append_getElem hjlt, List.filter_append, ← hpget]
        simp [hpat']
      have hfilt_sub : (ps.src_projs.val.take j1.val).filter (fun q => q.at == at_) <+:
          ps.src_projs.val.filter (fun q => q.at == at_) := by
        have hsplit : ps.src_projs.val = ps.src_projs.val.take j1.val ++ ps.src_projs.val.drop j1.val :=
          (List.take_append_drop j1.val ps.src_projs.val).symm
        conv_rhs => rw [hsplit, List.filter_append]
        exact List.prefix_append _ _
      have hidx_lt : idx < rows.length := by
        have := hfilt_sub.length_le
        rw [htake_eq, List.length_append, List.length_singleton, ← hidx, hLen] at this
        omega
      have hp_filt : (ps.src_projs.val.filter (fun q => q.at == at_))[idx]? = some p := by
        obtain ⟨sfx, hsfx⟩ := hfilt_sub
        rw [← hsfx, htake_eq, List.getElem?_append_left (by rw [List.length_append, List.length_singleton, ← hidx]; omega),
          List.getElem?_append_right (by rw [← hidx]), ← hidx, Nat.sub_self]; rfl
      have hidx1_eq : idx + 1 = ((ps.src_projs.val.take j1.val).filter (fun q => q.at == at_)).length := by
        rw [htake_eq, List.length_append, List.length_singleton, ← hidx]
      have hcur_le_r : cur ≤ rows[idx] :=
        hcur_le rows[idx] (by rw [List.drop_eq_getElem_cons hidx_lt]; exact List.mem_cons_self)
      have hgap_cur : ∀ v, valOfStep rows[idx] v = valOfStep cur v :=
        hGap cur rows[idx] hcur_le_r (fun r hr ⟨h1, h2⟩ => by
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
          by_cases hti : t < idx
          · have := hcur_gt rows[t] (by rw [List.mem_iff_getElem]; exact ⟨t, by simp; omega, by simp⟩)
            omega
          · have hgt : idx < t := by
              by_cases heq : t = idx
              · subst heq; omega
              · omega
            have hlt_pw := (List.pairwise_iff_getElem.mp hPw) idx t hidx_lt ht hgt
            omega)
      have hcur_le_next : ∀ r ∈ rows.drop (idx + 1), rows[idx] + 1 ≤ r := fun r hr => by
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
        have hti : idx + 1 + t < rows.length := by simp at ht; omega
        have heq : (rows.drop (idx + 1))[t] = rows[idx + 1 + t] := List.getElem_drop
        rw [heq]
        have := (List.pairwise_iff_getElem.mp hPw) idx (idx + 1 + t) hidx_lt hti (by omega)
        omega
      have hcur_gt_next : ∀ r ∈ rows.take (idx + 1), r < rows[idx] + 1 := fun r hr => by
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
        have hti : t < idx + 1 := by simp at ht; omega
        have heq : (rows.take (idx + 1))[t] = rows[t] := List.getElem_take
        rw [heq]
        by_cases hteq : t = idx
        · subst hteq; omega
        · have := (List.pairwise_iff_getElem.mp hPw) t idx (by omega) hidx_lt (by omega)
          omega
      peel_bind hbr as bk with hbk
      peel_bind hbr as ⟨s2, w1⟩ with hw1
      have es2 : s2 = s := by
        split at hw1
        · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        · peel_bind hw1 as w_p
          split at hw1
          · peel_bind hw1 as w2
            exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
      subst s2
      change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a4, s4, ws4, kl4) at hbr
      split at hbr
      · rename_i hneB
        have hne : w1 ≠ ssa_sym.sym.NONE := by simpa using hneB
        peel_bind hbr as b' with hb'
        peel_bind hbr as v3 with hv3
        peel_bind hbr as b1' with hb1'
        peel_bind hbr as v4 with hv4
        peel_bind hbr as v5 with hv5
        peel_bind hbr as i1' with hi1'
        obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
        obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
        obtain ⟨⟨l, a4'⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
        peel_bind hbr as v6 with hv6
        have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
        have ⟨pre4, hov4⟩ := apply_src_projs_loop_prefix hstep
        have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
        have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
        have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
        have pre14 : a.nodes.val <+: a4'.nodes.val := g1.1.trans (g2.1.trans g3.1)
        have fa4 : BeamcProofs.CertCheck.Walk.Facts a4' :=
          BeamcProofs.CertCheck.Walk.facts_back' (a := (a4', s)) (b := (a', s')) ⟨pre4, hov4⟩ fa1
        have hof4 : a4'.overflow = false := fa4.2.2.1
        have hof3 : a3.overflow = false := by
          cases h3o : a3.overflow
          · rfl
          · exact absurd (g3.2 h3o) (by rw [hof4]; decide)
        have hof2 : a2.overflow = false := by
          cases h2o : a2.overflow
          · rfl
          · exact absurd (g2.2.1 h2o) (by rw [hof3]; decide)
        have ha_of : a.overflow = false := by
          cases hao : a.overflow
          · rfl
          · exact absurd (g1.2 hao) (by rw [hof2]; decide)
        have g14 : BeamcProofs.CertCheck.AddSound.Grows a a4' :=
          ⟨pre14, fun h => absurd (g3.2 (g2.2.1 (g1.2 h))) (by rw [hof4]; decide)⟩
        have ha_wf : Arena.WF (wArena a) :=
          fun i n hi => fa4.1 i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix pre14) hi)
        have ha_sm : a.nodes.val.length ≤ 4294967295 := Nat.le_trans pre14.length_le fa4.2.2.2.1
        have hnnv14 : NoNewVal (wArena a) (wArena a4') :=
          (noNewVal_step (noNewVal_imm himm) (noNewVal_step (noNewVal_add hadd) (noNewVal_intern hint rfl))).2
        have hv6_eq : v6.val = ws.val ++ [(p.dst, l)] := BeamcProofs.Ssa.push_ok _ _ _ hv6
        have hv3_eq : v3.val = s.terms.val ∨ v3.val = s.terms.val ++ [w1] := by
          split at hv3
          · exact .inl (by rw [Result.ok_injective hv3])
          · exact .inr (BeamcProofs.Ssa.push_ok _ _ _ hv3)
        have hv4_eq : v4.val = s.tags.val ∨ v4.val = s.tags.val ++ [(w1, p.tag)] := by
          split at hv4
          · exact .inl (by rw [Result.ok_injective hv4])
          · exact .inr (BeamcProofs.Ssa.push_ok _ _ _ hv4)
        have hv5_eq : v5.val = s.sizes.val ∨ (p.size > 0#i64 ∧ v5.val = s.sizes.val ++ [(w1, p.size)]) := by
          split at hv5
          · rename_i hpos
            peel_bind hv5 as i1_sz
            split at hv5
            · exact .inr ⟨hpos, BeamcProofs.Ssa.push_ok _ _ _ hv5⟩
            · exact .inl (by rw [Result.ok_injective hv5])
          · exact .inl (by rw [Result.ok_injective hv5])
        have hv3_sub : ∀ t ∈ v3.val, t ∈ s.terms.val ∨ t = w1 := by
          intro t ht
          split at hv3
          · exact .inl (by rw [← Result.ok_injective hv3] at ht; exact ht)
          · have hpv3 := BeamcProofs.Ssa.push_ok _ _ _ hv3
            rw [hpv3] at ht
            rcases List.mem_append.mp ht with h1 | h2
            · exact .inl h1
            · exact .inr (by simpa using h2)
        have hv4_sub : ∀ e ∈ v4.val, e ∈ s.tags.val ∨ e = (w1, p.tag) := by
          intro e he
          split at hv4
          · exact .inl (by rw [← Result.ok_injective hv4] at he; exact he)
          · have hpv4 := BeamcProofs.Ssa.push_ok _ _ _ hv4
            rw [hpv4] at he
            rcases List.mem_append.mp he with h1 | h2
            · exact .inl h1
            · exact .inr (by simpa using h2)
        have hv5_sub : ∀ e ∈ v5.val, e ∈ s.sizes.val ∨ (p.size > 0#i64 ∧ e = (w1, p.size)) := by
          intro e he
          split at hv5
          · rename_i hpos
            peel_bind hv5 as i1_sz
            split at hv5
            · have hpv5 := BeamcProofs.Ssa.push_ok _ _ _ hv5
              rw [hpv5] at he
              rcases List.mem_append.mp he with h1 | h2
              · exact .inl h1
              · exact .inr ⟨hpos, by simpa using h2⟩
            · exact .inl (by rw [← Result.ok_injective hv5] at he; exact he)
          · exact .inl (by rw [← Result.ok_injective hv5] at he; exact he)
        -- Unpack source of `w1`
        have hw1_info :
            ∃ (x : BeamcProofs.Spec.FullVal),
              w1.val < a.nodes.val.length ∧
              BeamcProofs.Sim.LaneRepr hv .Term (ρC w1.val) x ∧
              ObjFacts s w1 x ∧
              RL EC.live a w1.val ∧
              valOfStep rows[idx] p.obj.val = some x ∧
              (∀ v, a.nodes.val[w1.val]? = some (.Val v) → v = p.obj) ∧
              (((wArena a)[w1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
                ∀ x', vn w1.val = some (.Term, x') → x' = x) := by
          split at hw1
          · exact absurd (Prod.mk.inj (Result.ok_injective hw1)).2.symm hne
          · rename_i hnbk
            have hbkf : bk = false := by cases bk with | false => rfl | true => exact absurd rfl hnbk
            have hnot_kl : p.obj ∉ kl.val := by
              have h' := contains_false_not_mem (hbkf ▸ hbk)
              rwa [BeamcProofs.Ssa.deref_val] at h'
            peel_bind hw1 as w with hpwl
            have hpspec := proj_word_lookup_spec hpwl (by rwa [BeamcProofs.Ssa.deref_val])
            split at hw1
            · rename_i hwn
              peel_bind hw1 as w2 with htvl
              have e2 := Result.ok_injective hw1
              simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
              subst hweq
              have hnot_ws : ∀ q ∈ ws.val, q.1 ≠ p.obj := by
                rcases hpspec with ⟨_, hall⟩ | ⟨hwn', _⟩
                · rwa [BeamcProofs.Ssa.deref_val] at hall
                · exact absurd hwn hwn'
              have htv := term_val_lookup_mem (terms := s.terms.deref) htvl hne
              rw [BeamcProofs.Ssa.deref_val] at htv
              have hcov_w1 : RL EC.live a w2.val :=
                covC w2.val (.inl (.inr (.inr (.inr (.inr ⟨w2, htv.1, rfl⟩)))))
              have hval_node : ((wArena a)[w2.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
                have := BeamcProofs.CertCheck.Rebuild.w_plain htv.2 (by simp [decodeLeaf])
                simp [this, BeamcProofs.SsaSym.W.isValueNode, ofExtracted]
              have hlive_w1 : EC.live w2.val := hcov_w1 a ⟨List.prefix_refl _, fun h => h⟩ ha_of ha_sm ha_wf w2.val .refl hval_node
              obtain ⟨ty, x, hvnx, hlr⟩ := hcoC.pv.value w2.val hlive_w1 hval_node
              have hvn_eq0 : vn w2.val = some (ty, x) := by rw [← evnC]; exact hvnx
              have hty : ty = .Term := hTermTyC w2 htv.1 hval_node ty x hvn_eq0
              subst hty
              have hvo0 : valOfStep 0 p.obj.val = some x :=
                hValC w2 p.obj x htv.1 htv.2 hvn_eq0 ⟨p, hpmem, hpat', rfl⟩
              refine ⟨x, rbC.2.1 w2 htv.1, BeamcProofs.Sim.FullRepr.mono vwC hlr,
                nfC.val w2 x hval_node hvn_eq0, hcov_w1,
                by rw [hgap_cur p.obj.val, hklC p.obj hnot_kl hnot_ws]; exact hvo0,
                fun v hv => by rw [htv.2] at hv; cases hv; rfl,
                fun _ x' hx' => by rw [hvn_eq0] at hx'; cases hx'; rfl⟩
            · rename_i hwn
              have e2 := Result.ok_injective hw1
              simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
              subst hweq
              rcases hpspec with ⟨hw0, _⟩ | ⟨_, wi, hwilt, hwieq, hwilast⟩
              · exact absurd hw0 hwn
              · have hwilt' : wi < ws.val.length := by simpa [BeamcProofs.Ssa.deref_val] using hwilt
                have hwieq' : ws.val[wi] = (p.obj, w) := by simpa [BeamcProofs.Ssa.deref_val] using hwieq
                have hwilast' : ∀ (j : Nat) (hj : j < ws.val.length), wi < j → ws.val[j].1 ≠ p.obj := by
                  intro j hj hgt; simpa [BeamcProofs.Ssa.deref_val] using hwilast j (by simpa [BeamcProofs.Ssa.deref_val] using hj) hgt
                have hpv : (p.obj, w) ∈ ws.val := by rw [← hwieq']; exact List.getElem_mem hwilt'
                obtain ⟨hwnode, w_obj, x, hpin_w, hlr, hobj, hrl_w⟩ := hwsC (p.obj, w) hpv
                obtain ⟨hwlt, hρw⟩ := pnC w.val w_obj hpin_w
                have hvo_cur : valOfStep cur p.obj.val = some x := by
                  have h := hws_val wi hwilt' (by rw [hwieq']; exact hnot_kl)
                    (fun i' hi' hgt => by rw [hwieq']; exact hwilast' i' hi' hgt)
                    w_obj x (by rw [hwieq']; exact hpin_w) hlr
                  simpa [hwieq'] using h
                refine ⟨x, hwlt, hρw ▸ hlr, hobj, hrl_w,
                  by rw [hgap_cur p.obj.val]; exact hvo_cur, ?_, ?_⟩
                · intro v hv
                  rcases hwnode with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> rw [hv] at hn <;> cases hn
                · intro hvt
                  have hval_f : ((wArena a)[w.val]?.any BeamcProofs.SsaSym.W.isValueNode) = false := by
                    rcases hwnode with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;>
                    · have := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
                      simp [this, BeamcProofs.SsaSym.W.isValueNode, ofExtracted]
                  rw [hval_f] at hvt; cases hvt
        obtain ⟨x, hw1_lt, hx_rep, hx_obj, hw1_rl, hvo_x, hw1_val_eq, hw1_vn_eq⟩ := hw1_info
        obtain ⟨y, hpshape, hvo_y⟩ := hStep idx hidx_lt p hp_filt x hvo_x
        obtain ⟨hptag, hpsz, w_elem, hstab, hy_rep⟩ := proj_field_repr hx_rep hpshape (fun ad x' h => (zone ad x' h).1)
        -- Extend arena `a → a4'` via `cohGrow_fv`
        have hcg := BeamcProofs.CertCheck.FinishBarrierWalk.cohGrow_fv R hcoC baC bmC rbC pre14
          fa4.1 fa4.2.1 opqC hof4 fa4.2.2.2.1 hnnv14 (fun _ => 0)
        set E1 := Ex (wArena a4') a.nodes.val.length EC ρC φC (fun _ => 0) (fun _ => (none, none))
        set ρ1 := ρx (wArena a4') a.nodes.val.length EC ρC φC (fun _ => 0) (fun _ => (none, none))
        set φ1 := φx (wArena a4') a.nodes.val.length EC ρC φC (fun _ => 0) (fun _ => (none, none))
        have ρold : ∀ i, i < a.nodes.val.length → ρ1 i = ρC i := fun i hi => ρx_old hi
        have hl_node : a4'.nodes.val[l.val]? = some (.Load ad st.epoch) := by
          rw [hep] at hint
          exact (BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) hof4).1
        have hl_lt : l.val < a4'.nodes.val.length := (List.getElem?_eq_some_iff.mp hl_node).1
        have hρ1_l : ρ1 l.val = BitVec.ofNat 64 w_elem.toNat := by
          have hl_w : (wArena a4')[l.val]? = some (.Load ad st.epoch) := by
            simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hl_node (by simp [decodeLeaf])
          have hload := hcg.pv.load l.val ad st.epoch M0 hl_w (by change EC.memAt st.epoch.val = _; rw [emaC]; exact hM0)
          rw [hload]
          have hsv1 : BeamcProofs.CertCheck.AddSound.SumVal ρ1 a4' :=
            ⟨fun i c h => (hcg.pv.imm i c (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf]))).trans
                (BeamcProofs.CertCheck.PathValBridge.ofNat_val c),
             fun i x y h => hcg.pv.add i x y (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])),
             fun i x y h => hcg.pv.sub i x y (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])),
             fa4.2.2.2.1,
             fun i x y h => hcg.pv.band i x y (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])),
             fun i x y h => hcg.pv.bor i x y (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])),
             fun i x y h => hcg.pv.bxor i x y (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])),
             fun i x y h => hcg.pv.mul i x y (by simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf]))⟩
          have hki : ρ1 k.val = i1'.bv :=
            (BeamcProofs.CertCheck.AddSound.imm_node himm (g2.1.trans g3.1) hof2 hsv1).1
          have hi1_bv : i1'.bv = p.off.bv := by
            have heq : ok (IScalar.hcast .U64 p.off) = ok i1' := hi1'
            have hi := Result.ok_injective heq
            subst hi
            exact BeamcProofs.CertCheck.SegprodSound.hcast_u64_bv p.off
          have had_val : ρ1 ad.val = ρC w1.val + p.off.bv := by
            have hadd_ev := (BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ1) hadd).2.2 a4' hsv1 g3.1 hof3
            change ρ1 ad.val = _ at hadd_ev
            rw [hadd_ev, ρold w1.val hw1_lt, hki, hi1_bv]
            simp [BeamcProofs.CertCheck.AddSound.sgn]
          rw [show ρ1 (BeamcProofs.SsaSym.W.u ad) = ρ1 ad.val from rfl, had_val]
          have hm := hMem M0 (ρC w1.val + p.off.bv).toNat w_elem hM0 hstab
          rwa [show ((ρC w1.val + p.off.bv).toNat : BitVec 64) = ρC w1.val + p.off.bv from by
            apply BitVec.eq_of_toNat_eq; simp] at hm
        set npin1 : Nat → Option (BitVec 64) :=
          fun i => (npinC i).or (if i = l.val then some (BitVec.ofNat 64 w_elem.toNat) else none)
        have hmono1 : ∀ i w, npin i = some w → npin1 i = some w := fun i w hw => by
          have hm0 := hmono i w hw
          show ((npinC i).or _) = some w
          rw [hm0]; rfl
        have hpn1 : BeamcProofs.CertCheck.Walk.Pinned npin1 a4'.nodes.val.length ρ1 := by
          intro i w hi
          change ((npinC i).or (if i = l.val then some (BitVec.ofNat 64 w_elem.toNat) else none)) = some w at hi
          cases hc0 : npinC i with
          | some w0 =>
            rw [hc0, Option.some_or] at hi; cases hi
            obtain ⟨hlt0, hρ0⟩ := pnC i w hc0
            exact ⟨Nat.lt_of_lt_of_le hlt0 pre14.length_le, (ρold i hlt0).trans hρ0⟩
          | none =>
            rw [hc0, Option.none_or] at hi
            split at hi
            · rename_i heq; subst heq; cases hi; exact ⟨hl_lt, hρ1_l⟩
            · cases hi
        have hpin_l : npin1 l.val = some (BitVec.ofNat 64 w_elem.toNat) := by
          simp only [npin1]
          cases hc0 : npinC l.val with
          | none => simp
          | some w0 =>
            obtain ⟨hlt0, hρ0⟩ := pnC l.val w0 hc0
            have : w0 = BitVec.ofNat 64 w_elem.toNat := by rw [← hρ0, ← ρold l.val hlt0, hρ1_l]
            simp [this]
        -- Build `NodeFacts a4' s4' vn`
        have nf4 : NodeFacts a4' { s with terms := v3, tags := v4, sizes := v5 } vn := by
          have oldVal : ∀ (t : U32), t.val < a.nodes.val.length →
              ((wArena a4')[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
              ((wArena a)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
            intro t ht hv
            have hl0 : t.val < (wArena a).length := by simpa [wArena] using ht
            rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre14)
              (List.getElem?_eq_getElem hl0), ← List.getElem?_eq_getElem hl0] at hv
          refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t x' hv hvn => ⟨?_, ?_⟩⟩
          · rcases hv4_sub e he with h0 | rfl
            · exact Nat.lt_of_lt_of_le (nfC.tagsIn e h0) pre14.length_le
            · exact Nat.lt_of_lt_of_le hw1_lt pre14.length_le
          · rcases hv5_sub e he with h0 | ⟨_, rfl⟩
            · exact Nat.lt_of_lt_of_le (nfC.sizesIn e h0) pre14.length_le
            · exact Nat.lt_of_lt_of_le hw1_lt pre14.length_le
          · rcases hv5_sub e he with h0 | ⟨hpos, rfl⟩
            · exact nfC.sizesPos e h0
            · exact hpos
          · rintro e he rfl
            rcases hv4_sub e he with h0 | rfl
            · exact (nfC.val e.1 x' (oldVal e.1 (nfC.tagsIn e h0) hv) hvn).1 e h0 rfl
            · have hv_a : ((wArena a)[w1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true :=
                oldVal w1 hw1_lt hv
              rw [hw1_vn_eq hv_a x' hvn]; exact hptag
          · rintro e he rfl
            rcases hv5_sub e he with h0 | ⟨hpos, rfl⟩
            · exact (nfC.val e.1 x' (oldVal e.1 (nfC.sizesIn e h0) hv) hvn).2 e h0 rfl
            · have hv_a : ((wArena a)[w1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true :=
                oldVal w1 hw1_lt hv
              rw [hw1_vn_eq hv_a x' hvn]; exact hpsz hpos
        -- Apply IH on the remaining iterations
        have hcov_new : ∀ t ∈ v3.val, RL E1.live a4' t.val := fun t ht => by
          rcases hv3_sub t ht with h0 | rfl
          · exact ((covC t.val (.inl (.inr (.inr (.inr (.inr ⟨t, h0, rfl⟩)))))).mono
              g14).monoL (fun _ h => Or.inl h)
          · exact (hw1_rl.mono g14).monoL (fun _ h => Or.inl h)
        have htg_new : ∀ e ∈ v4.val, RL E1.live a4' e.1.val := fun e he => by
          rcases hv4_sub e he with h0 | rfl
          · exact ((covC e.1.val (.inl (.inr (.inr (.inl ⟨e, h0, rfl⟩))))).mono
              g14).monoL (fun _ h => Or.inl h)
          · exact (hw1_rl.mono g14).monoL (fun _ h => Or.inl h)
        have hreg_new : ∀ b' k' wd', 0 < wd'.val →
            TermWord b' k' wd' { s with terms := v3, tags := v4, sizes := v5 } →
            (ρ1 b'.val + k'.bv).toNat + wd'.val ≤ 2 ^ 64 ∧ Zn.heap (ρ1 b'.val + k'.bv).toNat wd'.val := by
          intro b' k' wd' hw_pos htw
          exact termWord_region_step_gen hv4_eq hv5_eq hv3_eq hptag hpsz hx_obj
            (fun b0 k0 wd0 hw0 htw0 => by
              have hmem0 := BeamcProofs.CertCheck.Region.contains_mem htw0.1
              rw [BeamcProofs.Ssa.deref_val] at hmem0
              rw [ρold b0.val (rbC.2.1 b0 hmem0)]
              exact hcoC.region.term b0 k0 wd0 hw0 htw0)
            hw_pos htw
            (fun q hq ho4 htwq => BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone
              (hq ▸ ρold w1.val hw1_lt ▸ hx_rep) ho4 htwq)
        have hco1 : Coh Zn R a4' { s with terms := v3, tags := v4, sizes := v5 } E1 ρ1 φ1 :=
          ⟨hcg.pv, hcg.fv, ⟨hcg.hm.1, hcg.hm.2, hcg.hm.3, hcg.hm.4, hcg.hm.5⟩, hcg.noOvf, hcg.small, hcg.mem8,
            ⟨hcg.region.stack, hcg.region.ctx, hcg.region.alloc, hreg_new, hcg.region.cursor⟩, hcg.memSpCtx⟩
        have hcov1 : BeamcProofs.CertCheck.LiveWalk.Cov E1.live a4' { s with terms := v3, tags := v4, sizes := v5 } := by
          intro x' hx'
          rcases hx' with hx' | hx'
          · rcases hx' with hx' | hx' | hx' | hx' | hx'
            · exact ((covC x' (.inl (.inl hx'))).mono g14).monoL (fun _ h => Or.inl h)
            · exact ((covC x' (.inl (.inr (.inl hx')))).mono g14).monoL (fun _ h => Or.inl h)
            · obtain ⟨e, he, rfl⟩ := hx'; exact htg_new e he
            · exact ((covC x' (.inl (.inr (.inr (.inr (.inl hx')))))).mono g14).monoL (fun _ h => Or.inl h)
            · obtain ⟨t, ht, rfl⟩ := hx'; exact hcov_new t ht
          · exact ((covC x' (.inr hx')).mono g14).monoL (fun _ h => Or.inl h)
        have hrl_l : RL E1.live a4' l.val := by
          have g23 : BeamcProofs.CertCheck.AddSound.Grows a2 a4' := ⟨g2.1.trans g3.1, fun h => g3.2 (g2.2.1 h)⟩
          have hrl_imm_k : ∀ {ar0 ar1 : Coh.Arena} {c : U64} {ki : U32},
              ssa_sym.sym.Arena.imm ar0 c = ok (ki, ar1) → RL E1.live ar1 ki.val :=
            fun {ar0 ar1 c ki} hi T gT noT _ wfT y hy hv => by
              have hni : (wArena T)[ki.val]? = some (.Imm c) := by
                have ho1 : ar1.overflow = false := by
                  cases ho : ar1.overflow
                  · rfl
                  · exact absurd (gT.2 ho) (by rw [noT]; decide)
                have hn1 := (BeamcProofs.CertCheck.AddSound.intern_node hi gT.1 ho1).1
                simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hn1 (by simp [decodeLeaf])
              rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨mid, hkid, _⟩
              · simp [hni, BeamcProofs.SsaSym.W.isValueNode] at hv
              · simp [BeamcProofs.CertCheck.Live.Kid, BeamcProofs.CertCheck.EvalStable.kidsW, hni] at hkid
          have hrl_ad : RL E1.live a4' ad.val := by
            intro T gT noT smT wfT
            have h1 := BeamcProofs.CertCheck.AddReach.add_reach
              (BeamcProofs.CertCheck.AddReach.rl_closed E1.live (BeamcProofs.CertCheck.AddReach.At T))
              (BeamcProofs.CertCheck.AddReach.reach_at E1.live (a := w1) (b := k)
                (fun y hy hv => Or.inl (hw1_rl.mono ⟨g1.1, g1.2⟩ T (BeamcProofs.CertCheck.LiveWalk.grows_trans g23 gT) noT smT wfT y hy hv))
                (hrl_imm_k himm T (BeamcProofs.CertCheck.LiveWalk.grows_trans g23 gT) noT smT wfT))
              hadd
            exact h1.2 T rfl (g3.1.trans gT.1) hof3
          intro T gT _ _ _ y hy hv
          have hl_T : (wArena T)[l.val]? = some (.Load ad st.epoch) := by
            simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain
              (BeamcProofs.CertCheck.AddSound.prefix_getElem? gT.1 hl_node) (by simp [decodeLeaf])
          rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨mid, hkid, hrest⟩
          · simp [hl_T, BeamcProofs.SsaSym.W.isValueNode] at hv
          · have hmid : mid = ad.val :=
              (by simpa [BeamcProofs.CertCheck.Live.Kid, BeamcProofs.CertCheck.EvalStable.kidsW, hl_T] using hkid :
                BeamcProofs.SsaSym.W.isValueNode (.Load ad st.epoch) = false ∧ BeamcProofs.SsaSym.W.u ad = mid).2.symm
            rw [hmid] at hrest
            exact hrl_ad T gT ‹_› ‹_› ‹_› y hrest hv
        refine ih j1 a4' { s with terms := v3, tags := v4, sizes := v5 } v6 kl (idx + 1) (rows[idx] + 1) npin1 E1 ρ1 φ1
          (by omega) (by omega) hidx1_eq hcur_le_next hcur_gt_next hstep hep hmono1
          ⟨baC.1, fun r x hx => Nat.lt_of_lt_of_le (baC.2.1 r x hx) pre14.length_le,
           baC.2.2.imp id fun h => Nat.lt_of_lt_of_le h pre14.length_le⟩
          (fun e he => ⟨Nat.lt_of_lt_of_le (bmC e he).1 pre14.length_le, Nat.lt_of_lt_of_le (bmC e he).2 pre14.length_le⟩)
          ⟨fun h => Nat.lt_of_lt_of_le (rbC.1 h) pre14.length_le, fun t ht => by
            rcases hv3_sub t ht with h0 | rfl
            · exact Nat.lt_of_lt_of_le (rbC.2.1 t h0) pre14.length_le
            · exact Nat.lt_of_lt_of_le hw1_lt pre14.length_le,
           fun b hb => Nat.lt_of_lt_of_le (rbC.2.2 b hb) pre14.length_le⟩
          (fun q hq => Nat.lt_of_lt_of_le (lbC q hq) pre14.length_le)
          hco1 (fun k' a' b' hk' => opqC k' a' b' hk') hcov1
          (ltC.extend lbC ρold)
          (fun q hq => ((lrlC q hq).mono g14).monoL (fun _ h => Or.inl h))
          vwC
          (BeamcProofs.CertCheck.TermCmpCoh.cmpInv_extend fa4.1 (wArena_prefix pre14) (by simp [wArena]) ciC)
          ecmC emaC evnC hpn1 (hP _ _ BeamcProofs.CertCheck.Walk.FrameAgree.ex hPEC)
          nf4
          (fun t v x' ht hvt hvnt hq => by
            rcases hv3_sub t ht with h0 | htw1
            · have hvt_a : a.nodes.val[t.val]? = some (.Val v) := by
                have hlt0 := rbC.2.1 t h0
                cases hg : a.nodes.val[t.val]? with
                | none => rw [List.getElem?_eq_none_iff] at hg; omega
                | some n0 =>
                  have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hg
                  rw [hvt] at this; cases this; rfl
              exact hValC t v x' h0 hvt_a hvnt hq
            · subst htw1
              split at hw1
              · exact absurd (Prod.mk.inj (Result.ok_injective hw1)).2.symm hne
              · peel_bind hw1 as w with hpwl
                split at hw1
                · peel_bind hw1 as w2 with htvl
                  have e2 := Result.ok_injective hw1
                  simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
                  subst hweq
                  have htv := term_val_lookup_mem (terms := s.terms.deref) htvl hne
                  rw [BeamcProofs.Ssa.deref_val] at htv
                  have hv_a : a.nodes.val[w2.val]? = some (.Val v) := by
                    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 htv.2
                    rw [hvt] at this; cases this; exact htv.2
                  exact hValC w2 v x' htv.1 hv_a hvnt hq
                · rename_i hwn
                  have e2 := Result.ok_injective hw1
                  simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
                  subst hweq
                  have hpv := proj_word_lookup_mem (ws := ws.deref) hpwl hwn
                  rw [BeamcProofs.Ssa.deref_val] at hpv
                  obtain ⟨hwnode, _, _, _, _, _, _⟩ := hwsC (p.obj, w) hpv
                  have hv_a : a.nodes.val[w.val]? = some (.Val v) := by
                    cases hg : a.nodes.val[w.val]? with
                    | none => rw [List.getElem?_eq_none_iff] at hg; omega
                    | some n0 =>
                      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hg
                      rw [hvt] at this; cases this; rfl
                  rcases hwnode with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> rw [hv_a] at hn <;> cases hn)
          (fun t ht hvn4 ty x' hvnx => by
            have hv_a : ((wArena a)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
              rcases hv3_sub t ht with h0 | htw1
              · have hl0 : t.val < (wArena a).length := by simpa [wArena] using rbC.2.1 t h0
                rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre14)
                  (List.getElem?_eq_getElem hl0), ← List.getElem?_eq_getElem hl0] at hvn4
              · subst htw1
                have hl0 : t.val < (wArena a).length := by simpa [wArena] using hw1_lt
                rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre14)
                  (List.getElem?_eq_getElem hl0), ← List.getElem?_eq_getElem hl0] at hvn4
            rcases hv3_sub t ht with h0 | htw1
            · exact hTermTyC t h0 hv_a ty x' hvnx
            · subst htw1
              split at hw1
              · exact absurd (Prod.mk.inj (Result.ok_injective hw1)).2.symm hne
              · peel_bind hw1 as w with hpwl
                split at hw1
                · peel_bind hw1 as w2 with htvl
                  have e2 := Result.ok_injective hw1
                  simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
                  subst hweq
                  have htv := term_val_lookup_mem (terms := s.terms.deref) htvl hne
                  rw [BeamcProofs.Ssa.deref_val] at htv
                  exact hTermTyC w2 htv.1 hv_a ty x' hvnx
                · rename_i hwn
                  have e2 := Result.ok_injective hw1
                  simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
                  subst hweq
                  have hpv := proj_word_lookup_mem (ws := ws.deref) hpwl hwn
                  rw [BeamcProofs.Ssa.deref_val] at hpv
                  obtain ⟨hwnode, _, _, _, _, _, _⟩ := hwsC (p.obj, w) hpv
                  have hval_f : ((wArena a)[w.val]?.any BeamcProofs.SsaSym.W.isValueNode) = false := by
                    rcases hwnode with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;>
                    · have := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
                      simp [this, BeamcProofs.SsaSym.W.isValueNode, ofExtracted]
                  rw [hval_f] at hv_a; cases hv_a)
          (fun e he => by
            rcases hv4_sub e he with h0 | rfl
            · rcases hTagsWs e h0 with hnl | ⟨q0, hq0, hq0e⟩
              · exact .inl (fun a' ha' => by
                  have hlt0 := nfC.tagsIn e h0
                  cases hg : a.nodes.val[e.1.val]? with
                  | none => rw [List.getElem?_eq_none_iff] at hg; omega
                  | some n0 =>
                    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hg
                    rw [ha'] at this; cases this; exact hnl a' hg)
              · exact .inr ⟨q0, by rw [hv6_eq]; exact List.mem_append_left _ hq0, hq0e⟩
            · split at hw1
              · exact absurd (Prod.mk.inj (Result.ok_injective hw1)).2.symm hne
              · peel_bind hw1 as w with hpwl
                split at hw1
                · peel_bind hw1 as w2 with htvl
                  have e2 := Result.ok_injective hw1
                  simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
                  subst hweq
                  have htv := term_val_lookup_mem (terms := s.terms.deref) htvl hne
                  rw [BeamcProofs.Ssa.deref_val] at htv
                  exact .inl (fun a' ha' => by
                    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 htv.2
                    rw [ha'] at this; cases this)
                · rename_i hwn
                  have hpv := proj_word_lookup_mem (ws := ws.deref) hpwl hwn
                  rw [BeamcProofs.Ssa.deref_val] at hpv
                  have ew := (Prod.mk.inj (Result.ok_injective hw1)).2
                  exact .inr ⟨(p.obj, w), by rw [hv6_eq]; exact List.mem_append_left _ hpv, ew⟩)
          (fun e he => by
            rcases hv5_sub e he with h0 | ⟨_, rfl⟩
            · rcases hSizesWs e h0 with hnl | ⟨q0, hq0, hq0e⟩
              · exact .inl (fun a' ha' => by
                  have hlt0 := nfC.sizesIn e h0
                  cases hg : a.nodes.val[e.1.val]? with
                  | none => rw [List.getElem?_eq_none_iff] at hg; omega
                  | some n0 =>
                    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hg
                    rw [ha'] at this; cases this; exact hnl a' hg)
              · exact .inr ⟨q0, by rw [hv6_eq]; exact List.mem_append_left _ hq0, hq0e⟩
            · split at hw1
              · exact absurd (Prod.mk.inj (Result.ok_injective hw1)).2.symm hne
              · peel_bind hw1 as w with hpwl
                split at hw1
                · peel_bind hw1 as w2 with htvl
                  have e2 := Result.ok_injective hw1
                  simp only [Prod.mk.injEq] at e2; obtain ⟨_, hweq⟩ := e2
                  subst hweq
                  have htv := term_val_lookup_mem (terms := s.terms.deref) htvl hne
                  rw [BeamcProofs.Ssa.deref_val] at htv
                  exact .inl (fun a' ha' => by
                    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 htv.2
                    rw [ha'] at this; cases this)
                · rename_i hwn
                  have hpv := proj_word_lookup_mem (ws := ws.deref) hpwl hwn
                  rw [BeamcProofs.Ssa.deref_val] at hpv
                  have ew := (Prod.mk.inj (Result.ok_injective hw1)).2
                  exact .inr ⟨(p.obj, w), by rw [hv6_eq]; exact List.mem_append_left _ hpv, ew⟩)
          (fun q hq => by
            rw [hv6_eq] at hq
            rcases List.mem_append.mp hq with h0 | h1
            · obtain ⟨hwn, w0, x0, hpin0, hlr0, hobj0, hrl0⟩ := hwsC q h0
              have hwn' : BeamcProofs.CertCheck.CutWalk.WordNode a4' q.2.val :=
                hwn.imp (fun ⟨k', hk'⟩ => ⟨k', BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hk'⟩)
                  fun ⟨a', e', ha'⟩ => ⟨a', e', BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 ha'⟩
              refine ⟨hwn', w0, x0, by simp [npin1, hpin0], hlr0, ?_,
                (hrl0.mono g14).monoL (fun _ h => Or.inl h)⟩
              by_cases hqw : q.2 = w1
              · rw [hqw] at hobj0 ⊢
                have hρw0 : ρC w1.val = w0 := by
                  obtain ⟨-, hr⟩ := pnC q.2.val w0 hpin0
                  rw [hqw] at hr; exact hr
                have hx0_eq : x0 = x :=
                  BeamcProofs.Sim.FullRepr.functional' hlr0 hx_rep hρw0.symm
                subst hx0_eq
                exact objFacts_mono
                  (fun e he => (hv4_sub e he).imp_right fun h => by rw [h]; intro _; exact hptag.symm)
                  (fun e he => (hv5_sub e he).imp_right fun ⟨hpos, h⟩ => by rw [h]; intro _; exact hpsz hpos)
                  hobj0
              · exact objFacts_mono
                  (fun e he => (hv4_sub e he).imp_right fun h => by rw [h]; intro hEq; exact absurd hEq.symm hqw)
                  (fun e he => (hv5_sub e he).imp_right fun ⟨_, h⟩ => by rw [h]; intro hEq; exact absurd hEq.symm hqw)
                  hobj0
            · have : q = (p.dst, l) := by simpa using h1
              subst this
              have hl_nv : ((wArena a4')[l.val]?.any BeamcProofs.SsaSym.W.isValueNode) = false := by
                have := BeamcProofs.CertCheck.Rebuild.w_plain hl_node (by simp [decodeLeaf])
                simp [this, BeamcProofs.SsaSym.W.isValueNode, ofExtracted]
              have hxy_of_eq : w1 = l → x = y := fun heq => by
                have hρwl : ρC w1.val = BitVec.ofNat 64 w_elem.toNat := by
                  rw [← ρold w1.val hw1_lt, heq, hρ1_l]
                exact BeamcProofs.Sim.FullRepr.functional' hx_rep hy_rep hρwl
              refine ⟨.inr ⟨ad, st.epoch, hl_node⟩, BitVec.ofNat 64 w_elem.toNat, y, hpin_l, hy_rep, ?_, hrl_l⟩
              exact ⟨fun e he hEq => by
                  rcases hv4_sub e he with h0 | rfl
                  · rcases hTagsWs e h0 with hnl | ⟨q0, hq0, hq0e⟩
                    · have hlt0 := nfC.tagsIn e h0
                      have hg : a.nodes.val[e.1.val]? ≠ some (.Load ad st.epoch) := hnl ad
                      have hpre : a4'.nodes.val[e.1.val]? = a.nodes.val[e.1.val]? := by
                        cases hga : a.nodes.val[e.1.val]? with
                        | none => rw [List.getElem?_eq_none_iff] at hga; omega
                        | some n0 => exact BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hga
                      rw [hEq, hl_node] at hpre
                      rw [show (p.dst, l).2 = l from rfl] at hpre
                      rw [hEq] at hg
                      exact absurd hpre.symm hg
                    · obtain ⟨-, w0, y0, hpin0, hlr0, hobj0, -⟩ := hwsC q0 hq0
                      have hρw0 : ρ1 l.val = w0 := by
                        rw [hq0e, hEq] at hpin0
                        obtain ⟨hlt0, hr⟩ := pnC l.val w0 hpin0
                        exact (ρold l.val hlt0).trans hr
                      have hy0_eq : y0 = y :=
                        BeamcProofs.Sim.FullRepr.functional' hlr0 hy_rep (hρw0.symm.trans hρ1_l)
                      subst hy0_eq
                      exact hobj0.1 e h0 hq0e.symm
                  · dsimp only at hEq ⊢
                    rw [← hxy_of_eq hEq]
                    exact hptag,
                fun e he hEq => by
                  rcases hv5_sub e he with h0 | ⟨hpos, rfl⟩
                  · rcases hSizesWs e h0 with hnl | ⟨q0, hq0, hq0e⟩
                    · have hlt0 := nfC.sizesIn e h0
                      have hg : a.nodes.val[e.1.val]? ≠ some (.Load ad st.epoch) := hnl ad
                      have hpre : a4'.nodes.val[e.1.val]? = a.nodes.val[e.1.val]? := by
                        cases hga : a.nodes.val[e.1.val]? with
                        | none => rw [List.getElem?_eq_none_iff] at hga; omega
                        | some n0 => exact BeamcProofs.CertCheck.AddSound.prefix_getElem? pre14 hga
                      rw [hEq, hl_node] at hpre
                      rw [show (p.dst, l).2 = l from rfl] at hpre
                      rw [hEq] at hg
                      exact absurd hpre.symm hg
                    · obtain ⟨-, w0, y0, hpin0, hlr0, hobj0, -⟩ := hwsC q0 hq0
                      have hρw0 : ρ1 l.val = w0 := by
                        rw [hq0e, hEq] at hpin0
                        obtain ⟨hlt0, hr⟩ := pnC l.val w0 hpin0
                        exact (ρold l.val hlt0).trans hr
                      have hy0_eq : y0 = y :=
                        BeamcProofs.Sim.FullRepr.functional' hlr0 hy_rep (hρw0.symm.trans hρ1_l)
                      subst hy0_eq
                      exact hobj0.2 e h0 hq0e.symm
                  · dsimp only at hEq ⊢
                    rw [← hxy_of_eq hEq]
                    exact hpsz hpos⟩)
          (fun q hq => by
            rw [hv6_eq] at hq
            rcases List.mem_append.mp hq with h0 | h1
            · exact hws_nn q h0
            · have : q = (p.dst, l) := by simpa using h1
              subst this
              intro hl_n
              change l = ssa_sym.sym.NONE at hl_n
              have := fa4.2.2.2.1
              have : l.val = 4294967295 := by
                have := congrArg UScalar.val hl_n
                simpa [ssa_sym.sym.NONE, U32.rMax] using this
              omega)
          (fun wi hwi hnk hlast w0 x0 hpin0 hlr0 => by
            revert hwi hnk hlast hpin0
            rw [hv6_eq]
            intro hwi hnk hlast hpin0
            simp only [List.length_append, List.length_singleton] at hwi
            by_cases hlt_w : wi < ws.val.length
            · rw [List.getElem_append_left hlt_w] at hnk hlast hpin0 ⊢
              have hne_dst : ws.val[wi].1 ≠ p.dst := by
                have := hlast ws.val.length (by simp) (by omega)
                simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at this
                exact Ne.symm this
              have hnp_old : npinC ws.val[wi].2.val = some w0 := by
                change ((npinC ws.val[wi].2.val).or _) = some w0 at hpin0
                cases hc0 : npinC ws.val[wi].2.val with
                | some w_old => rw [hc0, Option.some_or] at hpin0; cases hpin0; rfl
                | none =>
                  obtain ⟨hwn0, w_old, _, hpin_old, _, _, _⟩ := hwsC ws.val[wi] (List.getElem_mem hlt_w)
                  rw [hc0] at hpin_old; cases hpin_old
              rw [hFrame idx hidx_lt p hp_filt ws.val[wi].1.val (fun e => hne_dst (UScalar.eq_of_val_eq e)),
                hgap_cur ws.val[wi].1.val]
              exact hws_val wi hlt_w hnk (fun i' hi' hgt => by
                have := hlast i' (by simp only [List.length_append, List.length_singleton]; omega) hgt
                rwa [List.getElem_append_left hi'] at this) w0 x0 hnp_old hlr0
            · have hweq : wi = ws.val.length := by omega
              subst hweq
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hpin0 ⊢
              have hw0_eq : w0 = BitVec.ofNat 64 w_elem.toNat := by
                rw [hpin_l] at hpin0; cases hpin0; rfl
              have hx0_eq : x0 = y :=
                BeamcProofs.Sim.FullRepr.functional' hlr0 hy_rep hw0_eq
              subst hx0_eq
              exact hvo_y)
          (fun v hnk hnone => by
            have hne_dst : v ≠ p.dst := fun e => hnone (p.dst, l) (by rw [hv6_eq]; simp) e.symm
            rw [hFrame idx hidx_lt p hp_filt v.val (fun e => hne_dst (UScalar.eq_of_val_eq e)),
              hgap_cur v.val]
            exact hklC v hnk (fun q hq => hnone q (by rw [hv6_eq]; exact List.mem_append_left _ hq)))
      · peel_bind hbr as kl2 with hkl2
        have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
        have hkl2_eq : kl2.val = kl.val ++ [p.dst] := BeamcProofs.Ssa.push_ok _ _ _ hkl2
        refine ih j1 a s ws kl2 (idx + 1) (rows[idx] + 1) npinC EC ρC φC
          (by omega) (by omega) hidx1_eq hcur_le_next hcur_gt_next hstep hep hmono
          baC bmC rbC lbC hcoC opqC covC ltC lrlC vwC ciC ecmC emaC evnC pnC hPEC nfC hValC hTermTyC hTagsWs hSizesWs hwsC hws_nn
          (fun wi hwi hnk hlast w0 x0 hpin0 hlr0 => by
            rw [hkl2_eq] at hnk
            have hnk_old : ws.val[wi].1 ∉ kl.val := fun hm => hnk (List.mem_append_left _ hm)
            have hne_dst : ws.val[wi].1 ≠ p.dst := fun e => hnk (by rw [e]; simp)
            rw [hFrame idx hidx_lt p hp_filt ws.val[wi].1.val (fun e => hne_dst (UScalar.eq_of_val_eq e)),
              hgap_cur ws.val[wi].1.val]
            exact hws_val wi hwi hnk_old hlast w0 x0 hpin0 hlr0)
          (fun v hnk hnone => by
            rw [hkl2_eq] at hnk
            have hnk_old : v ∉ kl.val := fun hm => hnk (List.mem_append_left _ hm)
            have hne_dst : v ≠ p.dst := fun e => hnk (by rw [e]; simp)
            rw [hFrame idx hidx_lt p hp_filt v.val (fun e => hne_dst (UScalar.eq_of_val_eq e)),
              hgap_cur v.val]
            exact hklC v hnk_old hnone)
    · rename_i hne_at
      have hidx1_eq : idx = ((ps.src_projs.val.take j1.val).filter (fun q => q.at == at_)).length := by
        rw [hj1v, List.take_succ_eq_append_getElem hjlt, List.filter_append, ← hpget]
        simp [hne_at, hidx]
      have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
      exact ih j1 a s ws kl idx cur npinC EC ρC φC
        (by omega) (by omega) hidx1_eq hcur_le hcur_gt hstep hep hmono
        baC bmC rbC lbC hcoC opqC covC ltC lrlC vwC ciC ecmC emaC evnC pnC hPEC nfC hValC hTermTyC hTagsWs hSizesWs hwsC hws_nn hws_val hklC

/-- Backwards-compatible wrapper for `cohAtP_apply_src_projs_barrier` when all existing
`st.terms`/`st.tags`/`st.sizes` entries are `Val` nodes (segment start). -/
theorem cohAtP_apply_src_projs_start {P : WEnv → Prop} (hP : FrameStable P)
    {Zn : Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar ar1 : Coh.Arena} {st st1 : MState} {ps ps1 : certcheck_mach.path_check.P} {at_ : U32}
    {valOfStep : Nat → Nat → Option BeamcProofs.Spec.FullVal}
    {rows : List Nat}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hc : CohAtP P Zn R hv cm ma vn npin lits (ar, st))
    (fa1 : BeamcProofs.CertCheck.Walk.Facts ar1)
    (nf0 : NodeFacts ar st vn)
    (hTags0 : ∀ e ∈ st.tags.val, ((wArena ar)[e.1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true)
    (hSizes0 : ∀ e ∈ st.sizes.val, ((wArena ar)[e.1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true)
    (hpw0 : ps.src_proj_words.val = [])
    (zone : ∀ a x, hv.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8)
    (hMem : ∀ M a x, ma st.epoch.val = some M → hv.stable a = some x → M.read64 a = BitVec.ofNat 64 x.toNat)
    (hHasMem : ∃ M, ma st.epoch.val = some M)
    (hVal : ∀ w v x, w ∈ st.terms.val → ar.nodes.val[w.val]? = some (.Val v) →
      vn w.val = some (.Term, x) → valOfStep 0 v.val = some x)
    (hTermTy : ∀ t ∈ st.terms.val, ((wArena ar)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (_hTerms0 : ∀ t ∈ st.terms.val, ((wArena ar)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true)
    (hLen : (ps.src_projs.val.filter (fun p => p.at == at_)).length = rows.length)
    (hPw : rows.Pairwise (· < ·))
    (hStep : ∀ (idx : Nat) (h1 : idx < rows.length) p,
      (ps.src_projs.val.filter (fun p => p.at == at_))[idx]? = some p →
      ∀ x, valOfStep rows[idx] p.obj.val = some x →
        ∃ y, ProjShape p x y ∧ valOfStep (rows[idx] + 1) p.dst.val = some y)
    (hFrame : ∀ (idx : Nat) (h1 : idx < rows.length) p,
      (ps.src_projs.val.filter (fun p => p.at == at_))[idx]? = some p →
      ∀ (v : Nat), v ≠ p.dst.val → valOfStep (rows[idx] + 1) v = valOfStep rows[idx] v)
    (hGap : ∀ k1 k2, k1 ≤ k2 → (∀ r ∈ rows, ¬ (k1 ≤ r ∧ r < k2)) →
      ∀ v, valOfStep k2 v = valOfStep k1 v) :
    ∃ npin' : Nat → Option (BitVec 64),
      (∀ i w, npin i = some w → npin' i = some w) ∧
      CohAtP P Zn R hv cm ma vn npin' lits (ar1, st1) ∧
      NodeFacts ar1 st1 vn ∧
      (∀ (t : U32) (p : U32 × U32), p ∈ ps1.src_proj_words.val → p.2 = t →
        BeamcProofs.CertCheck.CutWalk.WordNode ar1 t.val ∧ ∃ w x, npin' t.val = some w ∧
          BeamcProofs.Sim.LaneRepr hv .Term w x ∧ ObjFacts st1 t x) :=
  cohAtP_apply_src_projs_barrier hP h hc fa1 nf0
    (fun e he a' ha' => by
      have hv0 := hTags0 e he
      have hw := BeamcProofs.CertCheck.Rebuild.w_plain ha' (by simp [decodeLeaf])
      simp [wArena, ha', hw, BeamcProofs.SsaSym.W.isValueNode, ofExtracted,
        BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf] at hv0)
    (fun e he a' ha' => by
      have hv0 := hSizes0 e he
      have hw := BeamcProofs.CertCheck.Rebuild.w_plain ha' (by simp [decodeLeaf])
      simp [wArena, ha', hw, BeamcProofs.SsaSym.W.isValueNode, ofExtracted,
        BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
        BeamcProofs.RouteB.Checker.MachInv.decodeLeaf] at hv0)
    hpw0 zone hMem hHasMem (fun w v x h1 h2 h3 _ => hVal w v x h1 h2 h3) hTermTy hLen hPw hStep hFrame hGap

end BeamcProofs.CertCheck.ApplySrcProjs
