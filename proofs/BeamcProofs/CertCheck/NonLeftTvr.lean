import BeamcProofs.CertCheck.AliveCollect
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SrcProjSound
import BeamcProofs.CertCheck.TermsVal

open Aeneas Std Result
open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine

namespace BeamcProofs.CertCheck.CutWalk

variable {World : Type}

/-- Derives `NonLeftTvr` from `SrcPart`: the `SrcLeft` branch contradicts `¬ AtLeftTerm X σs`
immediately, and the `SrcSync` branch applies `termValRegs_of_envDenote`. -/
theorem nonLeftTvr_of_srcPart {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {sp : List certcheck_mach.path_check.SrcProj}
    {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {st : certcheck_mach.MState} {psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (hk : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs0 : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (htie : ∀ b k arS psS (Es : BeamcProofs.SsaSym.Env) (σp : State World),
      Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σs σp →
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      psS.next_pair.val = psT.bars.val.length →
      ar.nodes.val <+: arS.nodes.val ∧ TermsInEnv X pi sp ar st psS ∧ σp = σs) :
    NonLeftTvr X pi sp ar st vn σs := by
  intro hnl
  rcases hk arS0 psS0 wS0 hs0 with
    ⟨b, k, arS, psS, Es, σp, lag, sy, hnp, -, -, env, -, -, -, ⟨link, vin⟩, hnd, -, -, -, -⟩ |
    ⟨_, bu, sb, _, _, _, _, _, _, _, _, _, _, hsb, ⟨_, hterm, _⟩,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc, _⟩
  · obtain ⟨pre, tie, rfl⟩ := htie b k arS psS Es σp lag sy hnp
    exact termValRegs_of_envDenote pre tie env fun w v x hwS hvn => by
      rcases link w.val .Term x (vin w.val _ hvn) hvn with hd | hdead
      · exact hd
      · exact absurd hwS ((hnd w.val .Term x hdead hvn).2 v)
  · exact (hnl ⟨bu.val, sb, hsb, hterm, hpc⟩).elim

/-- At `StartRun`, every `.Val v` node in `st.terms` satisfies `envOf = NONE ∧ readable = true`
(when `StartRead` covers all `st.terms`), so `TermsInEnv` holds at the start of every path. -/
theorem termsInEnv_start {X : CutCtx World} {pi : Std.Usize} {c : Nat}
    {sp : List certcheck_mach.path_check.SrcProj}
    {ar0 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 w1 : Std.U64}
    {st : certcheck_mach.MState} {env : alloc.vec.Vec Std.U32} {rd : alloc.vec.Vec Bool}
    {lits : certcheck_word.Lits} {ps0 : certcheck_mach.path_check.P}
    (hsr : StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits)
    (hps_env : ps0.env = env) (hps_rd : ps0.readable = rd)
    (hread_of : ∀ w v, w ∈ st.terms.val → ar3.nodes.val[w.val]? = some (.Val v) →
      rd.val[v.val]? = some true ∧ v.val < X.f.val_types.val.length) :
    TermsInEnv X pi sp ar3 st ps0 := by
  intro _ _ w v hw hwv _
  obtain ⟨hread, hlt_v⟩ := hread_of w v hw hwv
  have hspec_e := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
  rw [StartRun.env_eq hsr] at hspec_e
  have hcontent : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
    simpa [List.resize] using (WP.spec_ok env).mp hspec_e
  refine .inr ⟨?_, by rwa [hps_rd]⟩
  unfold BeamcProofs.SsaSym.Ext.envOf
  rw [hps_env]
  change (env.val.map (·.val))[v.val]? = some BeamcProofs.SsaSym.NONE
  rw [hcontent, List.map_replicate, List.getElem?_replicate, ite_eq_left hlt_v]
  simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE]; decide

/-- `TermsInEnv` is preserved across any arena prefix and target state update whose `.Val` nodes in
`st'.terms` either came from `st.terms` or are bound in `envOf psS'`. -/
theorem termsInEnv_step {X : CutCtx World} {pi : Std.Usize}
    {sp : List certcheck_mach.path_check.SrcProj}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState}
    {psS psS' : certcheck_mach.path_check.P}
    (htie : TermsInEnv X pi sp ar st psS)
    (hmem : ∀ (w : Std.U32) (v : BeamcCore.Opt.ssa.ValId),
      w ∈ st'.terms.val → ar'.nodes.val[w.val]? = some (.Val v) →
      (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨
        ((BeamcProofs.SsaSym.Ext.envOf psS')[v.val]? = some w.val ∧ w.val ≠ BeamcProofs.SsaSym.NONE))
    (hkeep : ∀ (v : BeamcCore.Opt.ssa.ValId) (w : Std.U32),
      (((BeamcProofs.SsaSym.Ext.envOf psS)[v.val]? = some w.val ∧ w.val ≠ BeamcProofs.SsaSym.NONE) ∨
        ((BeamcProofs.SsaSym.Ext.envOf psS)[v.val]? = some BeamcProofs.SsaSym.NONE ∧
          psS.readable.val[v.val]? = some true)) →
      (((BeamcProofs.SsaSym.Ext.envOf psS')[v.val]? = some w.val ∧ w.val ≠ BeamcProofs.SsaSym.NONE) ∨
        ((BeamcProofs.SsaSym.Ext.envOf psS')[v.val]? = some BeamcProofs.SsaSym.NONE ∧
          psS'.readable.val[v.val]? = some true))) :
    TermsInEnv X pi sp ar' st' psS' := by
  intro hpc hnd w v hw hwv hq
  rcases hmem w v hw hwv with ⟨hw0, hwv0⟩ | hbound
  · exact hkeep v w (htie hpc hnd w v hw0 hwv0 hq)
  · exact .inl hbound

/-- `apply_src_projs` with empty `src_proj_words` preserves `TermsInEnv`. -/
theorem termsInEnv_apply_src_projs {X : CutCtx World} {pi : Std.Usize}
    {sp : List certcheck_mach.path_check.SrcProj}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState}
    {ps ps1 psS : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar1, st1, ps1))
    (hov : ar1.overflow = false)
    (htIn0 : ∀ t ∈ st.terms.val, t.val < ar.nodes.val.length)
    (hpw0 : ps.src_proj_words.val = [])
    (htie : TermsInEnv X pi sp ar st psS) :
    TermsInEnv X pi sp ar1 st1 psS := by
  refine termsInEnv_step htie (fun w v hw hwv => ?_) (fun _ _ h => h)
  have hpre : ar.nodes.val <+: ar1.nodes.val :=
    (BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields h).1
  have hw0 : w ∈ st.terms.val :=
    BeamcProofs.CertCheck.TermsVal.terms_val_of_apply_src_projs h hov htIn0 hpw0 hw hwv
  have hlt0 : w.val < ar.nodes.val.length := htIn0 w hw0
  cases hg : ar.nodes.val[w.val]? with
  | none => rw [List.getElem?_eq_none_iff] at hg; omega
  | some n0 =>
    have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
    rw [hwv] at this; cases this
    exact .inl ⟨hw0, rfl⟩

/-- A `WalkRun` preserves `TermsInEnv` whenever each `iter` and `event` step only introduces
`.Val` nodes into `st.terms` that are already bound in `envOf psS`. -/
theorem termsInEnv_walkRun {X : CutCtx World} {pi : Std.Usize}
    {sp : List certcheck_mach.path_check.SrcProj}
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {psS : certcheck_mach.path_check.P}
    (hw : WalkRun s choices x0 ps0 n y psT)
    (h0 : TermsInEnv X pi sp x0.1 x0.2.1 psS)
    (hiter : ∀ y1 y2, BeamcProofs.RouteB.Checker.Walk.Iter s choices y1 y2 →
      ∀ (w : Std.U32) (v : BeamcCore.Opt.ssa.ValId),
        w ∈ y2.2.1.terms.val → y2.1.nodes.val[w.val]? = some (.Val v) →
        (w ∈ y1.2.1.terms.val ∧ y1.1.nodes.val[w.val]? = some (.Val v)) ∨
          ((BeamcProofs.SsaSym.Ext.envOf psS)[v.val]? = some w.val ∧ w.val ≠ BeamcProofs.SsaSym.NONE))
    (hevent : ∀ ar st cur ev ps ar2 st2 ps1 cur2,
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      ∀ (w : Std.U32) (v : BeamcCore.Opt.ssa.ValId),
        w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val v) →
        (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨
          ((BeamcProofs.SsaSym.Ext.envOf psS)[v.val]? = some w.val ∧ w.val ≠ BeamcProofs.SsaSym.NONE)) :
    TermsInEnv X pi sp y.1 y.2.1 psS := by
  induction hw with
  | refl => exact h0
  | iter _ hi ih =>
    exact termsInEnv_step ih (fun w v hw hwv => hiter _ _ hi w v hw hwv) (fun _ _ h => h)
  | event _ he ih =>
    exact termsInEnv_step ih (fun w v hw hwv => hevent _ _ _ _ _ _ _ _ _ he w v hw hwv) (fun _ _ h => h)

/-- `name_field` never adds a `.Val` node to `st.terms` (`is_field` rejects `.Val`). -/
theorem name_field_terms_val {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {x : Std.U32}
    (h : certcheck_mach.name_field ar st x = ok st')
    {w : Std.U32} {v : BeamcCore.Opt.ssa.ValId}
    (hw : w ∈ st'.terms.val) (hval : ar.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val := by
  unfold certcheck_mach.name_field at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b
  · cases Result.ok_injective h; exact hw
  simp only [↓reduceIte] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact hw
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact hw
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact hw
  obtain ⟨T', hT', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  rw [BeamcProofs.Ssa.push_ok _ _ _ hT'] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hw
  · rw [List.mem_singleton] at hw; subst hw
    obtain ⟨_, _, _, hld, -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hb
    rw [hval] at hld; cases hld

/-- `apply_writes_loop1` preserves `st.terms` across all write locations (`Reg`, `Mem`, `Flags`). -/
theorem apply_writes_loop1_terms {st1 st2 : certcheck_mach.MState}
    {ws : Aeneas.Std.Slice opt_verify.seg.Write} {vals addrs : alloc.vec.Vec Std.U32}
    {ok1 : Bool} {i : Std.Usize}
    (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 i = ok st2) :
    st2.terms = st1.terms := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : certcheck_mach.MState × Std.Usize => x.1.terms = st1.terms)
    (fun st => st.terms = st1.terms) ?_ ?_ _ _ rfl h
  · rintro ⟨s, j⟩ y' ht step
    unfold certcheck_mach.apply_writes_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · obtain ⟨w, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨s3, hs3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have hts : s3.terms = s.terms := by
          cases hloc : w.loc with
          | Reg rr =>
            rw [hloc] at hs3; simp only at hs3
            obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            unfold certcheck_mach.reg_set at hreg
            obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
            try dsimp only at hreg
            split at hreg
            · obtain ⟨⟨k, _⟩, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
              change (if k = _ then _ else _) = _ at hreg
              split at hreg
              · obtain ⟨⟨⟨_, _⟩, _⟩, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
                rw [← Result.ok_injective hreg]
              · obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
                rw [← Result.ok_injective hreg]
            · obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
              rw [← Result.ok_injective hreg]
          | Mem _ _ =>
            rw [hloc] at hs3; simp only at hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            rw [← Result.ok_injective hs3]
          | Flags =>
            rw [hloc] at hs3; simp only at hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            rw [← Result.ok_injective hs3]
        exact hts.trans ht
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨s, j⟩ y' ht step
    unfold certcheck_mach.apply_writes_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step; exact ht
    · cases Result.ok_injective step; exact ht

/-- `apply_writes` preserves `st.terms`. -/
theorem apply_writes_terms (R : BeamcProofs.SsaSym.W.Reads) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ws : Aeneas.Std.Slice opt_verify.seg.Write} {b : Bool}
    (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) : st'.terms = st.terms := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have ht1 : st1.terms = st.terms := (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1.2.2.2.2.2.2.2.1
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  exact (apply_writes_loop1_terms h1).trans ht1

/-- Every non-`Fresh` term in `stF.terms` after `apply_gc` was already in `st.terms`. -/
theorem terms_val_of_applyGc (R : BeamcProofs.SsaSym.W.Reads)
    {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st stF : certcheck_mach.MState}
    {roots kept : Aeneas.Std.Slice opt_verify.seg.Loc} {room : Std.U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (hno : arF.overflow = false)
    {w : Std.U32} {v : Std.U32} (hw : w ∈ stF.terms.val)
    (hval : arF.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  obtain ⟨sv, carry, vv, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, ⟨-, recd⟩, ch, hep1, -, hcar, fg, -, hreg,
    -, hT, -, -, -, -, hfin⟩ := out
  have eh1 := BeamcProofs.CertCheck.TagsWalk.step_facts (a := (ar, st)) (b := (ar1, st1)) ch.1
  have hno2 : ar2.overflow = false := by
    rcases hfin with ⟨rfl, _⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · exact hno
    · exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1 hno
  have hno1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨fg.1, fg.2.1⟩ hno2
  have bm1 : BeamcProofs.CertCheck.SegStep.BelowM (ar1, st1) := BeamcProofs.CertCheck.Walk.belowM_mono ch.1 bm
  have hw2 : w ∈ st2.terms.val := by
    rcases hfin with ⟨_, rfl⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · exact hw
    · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
      rwa [hs.2.2.2.2.2.2.2.1] at hw
  have hval_pre : ∀ {k}, ar2.nodes.val[w.val]? = some (.Fresh k) → False := fun hfr => by
    rcases hfin with ⟨rfl, _⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · rw [hfr] at hval; cases hval
    · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hs.1.1 hfr
      rw [hval] at this; cases this
  rw [hst2] at hw2
  rcases hT w hw2 with ⟨h1, -⟩ | ⟨ep', ww, tag, sz, hep', hm, -⟩
  · rwa [ch.1.2.2.2.2.2.2.2.1] at h1
  · exfalso
    obtain ⟨-, nw, hnw, hall⟩ := recd
    rw [hnw] at hm
    rcases List.mem_append.mp hm with hold | hnew
    · have hle := hMv (ep', ww, w) (by rw [← eh1.2.1]; exact hold)
      dsimp only at hle; rw [hep1] at hep'; omega
    · rcases hall (ep', ww, w) hnew with hnm | hsm
      · obtain ⟨-, hne, j, hj, hj', h1, h2, -⟩ := hnm
        have hr := hreg j hj hj'
        rcases hr.2 with ⟨heq, -⟩ | hr2
        · exact hne (h1.symm.trans (heq.symm.trans h2))
        · dsimp only at h2; rw [← h2] at hval_pre
          obtain ⟨_, hk⟩ := (hr2 hno2).2
          exact hval_pre hk
      · obtain ⟨-, -, -, hge, u, hu, -, hmem⟩ := hsm
        rcases hcar _ hmem with hc1 | hc2 | hc3 | ⟨-, -, -, -, hfr⟩
        · obtain ⟨e', he', heq, -⟩ := hc1.2.2.1 hno1
          have hlt := (bm1 e' he').2; rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨r, -, -, hcsr⟩ := hc2.2.2.1
          have hlt : w.val < ar1.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp (hcsr hno1)).1
            simpa [BeamcProofs.RouteB.Checker.MachInv.wArena] using this
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨e', he', heq⟩ := hc3.2.2.2.1 hno1
          have hlt := (bm1 e' he').2; rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨_, hk⟩ := (hfr hno2).2.2
          exact hval_pre hk

/-- Case split for a `.Gc` event emitted by `next_event_loop.body`. -/
theorem iter_gc_apply (R : BeamcProofs.SsaSym.W.Reads) (s : opt_verify.seg.Segment)
    (choices : Aeneas.Std.Slice Std.U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {k : Std.U32}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Gc k, false))) :
    (∃ roots kept room en, certcheck_mach.apply_gc ar st roots kept room en = ok (true, ar', st')) ∨
    (∃ (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 st3 : certcheck_mach.MState),
      ar' = ar2 ∧ st2.terms = st.terms ∧
      certcheck_mach.name_known ar2 { st2 with flags := ssa_sym.sym.NONE } = ok st3 ∧
      st'.terms = st3.terms) := by
  have bad : ∀ {α} {P : Prop} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {b : certcheck_mach.MState}
      {c : certcheck_mach.Cursor} {e : certcheck_mach.Ev} {r : Bool},
      (ok (ControlFlow.cont (a, b, c, e, r)) : Result (ControlFlow (BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor × certcheck_mach.Ev × Bool) α)) =
        ok (ControlFlow.cont (ar', st', cur', .Gc k, false)) →
      (∀ (he : e = .Gc k) (hr : r = false), False) → P := by
    intro α P a b c e r heq hf
    have e := Result.ok_injective heq
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact False.elim (hf e.2.2.2.1 e.2.2.2.2)
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · exact bad h (by rintro ⟨⟩)
  split at h
  · exact bad h (by rintro ⟨⟩)
  obtain ⟨stp, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  case h_1 hk =>
    split at h
    · split at h
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · exact bad h (by rintro ⟨⟩)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h; exact bad h (by rintro ⟨⟩)
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h <;> exact bad h (by rintro ⟨⟩)
    · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h
      · exact bad h (by intro _ hr; cases hr)
      · exact bad h (by rintro ⟨⟩)
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact bad h (by intro _ hr; cases hr)
    · exact bad h (by rintro ⟨⟩)
  case h_3 op imm args hk =>
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, hra, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨⟨b1, ar2, st2⟩, haw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st3, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st4, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have ht1 := (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hra).1.2.2.2.2.2.2.2.1
        have ht2 := (apply_writes_terms R haw).trans ht1
        have ht4 : st4.terms = st3.terms := by
          unfold certcheck_mach.new_epoch at hne
          peel_bind hne
          peel_bind hne
          ok_inj hne
          rw [← hne]
        exact .inr ⟨ar2, st2, st3, rfl, ht2, hnk, ht4⟩
      · exact bad h (by rintro ⟨⟩)
    obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact bad h (by rintro ⟨⟩)
  case h_4 kk ro ke rm hk =>
    obtain ⟨⟨b, ar1, st1⟩, happ, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · rename_i hb
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      rw [hb] at happ
      exact .inl ⟨_, _, _, _, happ⟩
    · exact bad h (by rintro ⟨⟩)
  case h_5 cond th el hk =>
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨⟨ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;> exact bad h (by rintro ⟨⟩)
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact bad h (by intro _ hr; cases hr)
    · exact bad h (by rintro ⟨⟩)
  case h_7 hk =>
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    exact bad h (by rintro ⟨⟩)

/-- Every non-`Fresh` term in `st2.terms` after a `.Gc` walk step was already in `y.2.1.terms`. -/
theorem terms_val_of_iter_gc (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (har_eq : ar2 = ar) (hst_eq : st2 = st)
    (hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1))
    (hno2 : ar2.overflow = false)
    {w : Std.U32} {v : Std.U32} (hw : w ∈ st2.terms.val)
    (hval : ar2.nodes.val[w.val]? = some (.Val v)) :
    w ∈ y.2.1.terms.val := by
  rw [har_eq] at hno2 hval; rw [hst_eq] at hw
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, ry⟩ := y
  simp only at hr hMvY bm ⊢
  subst hr
  rcases iter_gc_apply R s choices hi with ⟨roots, kept, room, en, happ⟩ | ⟨ar2', st2', st3', rfl, ht2, hnk, ht4⟩
  · exact terms_val_of_applyGc R happ hMvY bm hno2 hw hval
  · rw [ht4] at hw
    have hw2 := BeamcProofs.CertCheck.TermsVal.name_known_terms_val hnk hw hval
    dsimp only at hw2
    rwa [ht2] at hw2

/-- Every non-`Fresh` `.Val` term in `y2.2.1.terms` after a `Branch` / `Gc` / `Float` / `End` /
non-barrier `Iter` step was already in `y1.2.1.terms`. -/
theorem terms_val_of_iter_nostep
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {y1 y2 : BeamcProofs.RouteB.Checker.Walk.WState}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y1 y2)
    (hs : s.steps.val[y1.2.2.1.step.val]? = none)
    {w : Std.U32} {v : BeamcCore.Opt.ssa.ValId}
    (hw : w ∈ y2.2.1.terms.val) (hval : y2.1.nodes.val[w.val]? = some (.Val v)) :
    w ∈ y1.2.1.terms.val ∧ y1.1.nodes.val[w.val]? = some (.Val v) := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y1
  obtain ⟨ar', st', cur', ev', run'⟩ := y2
  simp only at hr hs hw hval ⊢
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  have he := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
  exact ⟨by rwa [he.2] at hw, by rwa [he.1] at hval⟩

/-- `branch_facts` never adds a `.Val` node to `st.terms` (it calls at most `name_field`). -/
theorem terms_val_of_branch_facts {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {c : Std.U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st'))
    {w : Std.U32} {v : BeamcCore.Opt.ssa.ValId}
    (hw : w ∈ st'.terms.val) (hval : ar'.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v) := by
  obtain ⟨rfl, _, _, _, _, est, hnf⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape h
  refine ⟨?_, hval⟩
  rw [est] at hw; dsimp only at hw
  rcases hnf with rfl | ⟨gx, hgx, hif, -, -⟩
  · exact hw
  · rw [hgx, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · exfalso
      obtain ⟨_, _, _, hld, -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hif
      rw [hval] at hld; cases hld

/-- A `.Gc` event in `tgt_event` leaves `ar` and `st` unchanged (`ar2 = ar ∧ st2 = st`). -/
theorem tgt_event_gc_eq
    {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k : Std.U32}
    (hte : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ar2 = ar ∧ st2 = st := by
  obtain ⟨ep, -, -, h1, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
  obtain ⟨-, -, ha, hs, -⟩ := BeamcProofs.CertCheck.AliveCollect.gc_table hte h1
  exact ⟨ha, hs⟩

/-- Composes `tgt_event_gc_eq` and `terms_val_of_iter_gc`: a `.Gc` step + event introduces no
new `.Val` node into `st2.terms`. -/
theorem terms_val_of_tgt_event_gc (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k : Std.U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1))
    (hno2 : ar2.overflow = false)
    {w : Std.U32} {v : Std.U32} (hw : w ∈ st2.terms.val)
    (hval : ar2.nodes.val[w.val]? = some (.Val v)) :
    w ∈ y.2.1.terms.val := by
  obtain ⟨har_eq, hst_eq⟩ := tgt_event_gc_eq hte
  exact terms_val_of_iter_gc R hi har_eq hst_eq hMvY bm hno2 hw hval

/-- On a `src_row` step that binds `defs` and does not clear prior entries, `TermsInEnv` is
monotone in the source-side state (`psS -> psS'`). -/
theorem termsInEnv_of_env_keep {X : CutCtx World} {pi : Std.Usize}
    {sp : List certcheck_mach.path_check.SrcProj}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {psS psS' : certcheck_mach.path_check.P}
    (htie : TermsInEnv X pi sp ar st psS)
    (henv : ∀ (v w : Nat),
      ((BeamcProofs.SsaSym.Ext.envOf psS)[v]? = some w ∧ w ≠ BeamcProofs.SsaSym.NONE) →
      ((BeamcProofs.SsaSym.Ext.envOf psS')[v]? = some w ∧ w ≠ BeamcProofs.SsaSym.NONE))
    (hrd : ∀ (v : Nat),
      ((BeamcProofs.SsaSym.Ext.envOf psS)[v]? = some BeamcProofs.SsaSym.NONE ∧
        psS.readable.val[v]? = some true) →
      ((BeamcProofs.SsaSym.Ext.envOf psS')[v]? = some BeamcProofs.SsaSym.NONE ∧
        psS'.readable.val[v]? = some true)) :
    TermsInEnv X pi sp ar st psS' := by
  intro hpc hnd w v hw hwv hq
  rcases htie hpc hnd w v hw hwv hq with h1 | h2
  · exact .inl (henv v.val w.val h1)
  · exact .inr (hrd v.val h2)

/-- A `tgt_event` on `.Gc`, `.Branch`, or `.Barrier` only introduces `.Val` nodes into
`st2.terms` from `st.terms` (with the same `.Val v` node) or from the newly pushed barrier's
`results` (`bar ∈ ps1.bars.val`). -/
theorem tgt_event_terms_val_origin (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hnb : ∀ c, ev ≠ .Bad c)
    (hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1))
    (hno2 : ar2.overflow = false)
    (htB : ∀ step op imm args vals ar1 (res : alloc.vec.Vec Std.U32) terms arB stB psMid psAsp,
      ev = .Barrier step op imm args →
      EventBarrier.BarParts ar s st ps cur step vals ar1 res terms arB stB cur2 →
      psMid.src_proj_words.val = [] →
      certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
      (∀ t ∈ stB.terms.val, t.val < arB.nodes.val.length) ∧
      (∀ t ∈ stB.terms.val, ∀ u, arB.nodes.val[t.val]? = some (.Val u) →
        (t ∈ st.terms.val ∧ ar.nodes.val[t.val]? = some (.Val u)) ∨ t ∈ res.val))
    {w : Std.U32} {v : Std.U32}
    (hw : w ∈ st2.terms.val) (hval : ar2.nodes.val[w.val]? = some (.Val v)) :
    (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨
      ∃ bar ∈ ps1.bars.val, w ∈ bar.results.val := by
  cases ev with
  | Bad c => exact (hnb c rfl).elim
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at hte
    simp only at hte
    obtain ⟨_, -, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
    obtain ⟨_, -, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
    rw [ite_eq_iff] at hte
    rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
    · have e := Result.ok_injective hte
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.1 (by simp [certcheck.CC_END, opt_verify.VALID])
    · have e := Result.ok_injective hte
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      exact .inl ⟨hw, hval⟩
  | End => simp [certcheck_mach.path_check.tgt_event] at hte
  | Branch cond ch tgt =>
    unfold certcheck_mach.path_check.tgt_event at hte
    simp only at hte
    obtain ⟨_, -, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
    obtain ⟨_, -, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
    have e := Result.ok_injective hte
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact .inl ⟨hw, hval⟩
  | Gc k =>
    obtain ⟨har, hst⟩ := tgt_event_gc_eq hte
    exact .inl ⟨by rwa [← hst], by rwa [← har]⟩
  | Barrier step op imm args =>
    obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hasp⟩ :=
      EventBarrier.barParts_of hte
    obtain ⟨htInB, hsubB⟩ := htB step op imm args vals ar1 res terms arB stB psMid psAsp rfl bp hpw0 hasp
    have hwB : w ∈ stB.terms.val :=
      BeamcProofs.CertCheck.TermsVal.terms_val_of_apply_src_projs hasp hno2 htInB hpw0 hw hval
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
    · obtain ⟨-, -, -, -, i, ss, nres, t0, hi0, hss0, hn0, hl0, ht0, hl1, -⟩ := bp
      have hbar_res : ∃ bar ∈ ps1.bars.val, bar.results = res := by
        unfold certcheck_mach.path_check.tgt_event at hte
        simp only at hte
        peel_bind hte as i' with hi'
        peel_bind hte as ss' with hss'
        peel_bind hte as nres' with hn'
        peel_bind hte as t0' with hl0'
        cases Result.ok_injective (hi'.symm.trans hi0)
        cases Result.ok_injective (hss'.symm.trans hss0)
        cases Result.ok_injective (hn'.symm.trans hn0)
        cases Result.ok_injective (hl0'.symm.trans hl0)
        change (Std.bind _ _) = _ at hte
        peel_bind hte as ⟨ar1', res'⟩ with hl1'
        rw [ht0] at hl1'
        cases Result.ok_injective (hl1'.symm.trans hl1)
        change (Std.bind _ _) = _ at hte
        peel_bind hte as prev
        change (Std.bind _ _) = _ at hte
        peel_bind hte as terms'
        change (Std.bind _ _) = _ at hte
        peel_bind hte as ⟨b, ar3, st1, cur1⟩
        change (ite _ _ _) = _ at hte
        rw [ite_eq_iff] at hte
        rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
        · peel_bind hte as L
          peel_bind hte as ⟨_, _, psAsp'⟩ with hasp'
          obtain ⟨-, -, -, _, hpsAsp'⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp'
          peel_bind hte
          peel_bind hte
          peel_bind hte
          peel_bind hte as b1
          change (ite _ _ _) = _ at hte
          rw [ite_eq_iff] at hte
          rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
          · peel_bind hte
            peel_bind hte
            peel_bind hte
            peel_bind hte as v16 with h16
            have e := Result.ok_injective hte
            simp only [Prod.mk.injEq, true_and] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            have hb := BeamcProofs.Ssa.push_ok _ _ _ h16
            exact ⟨{ step, op, imm, args, results := res, epoch := st.epoch },
              by rw [hb]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
          · peel_bind hte
            peel_bind hte
            peel_bind hte
            peel_bind hte as v16 with h16
            have e := Result.ok_injective hte
            simp only [Prod.mk.injEq, true_and] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            have hb := BeamcProofs.Ssa.push_ok _ _ _ h16
            exact ⟨{ step, op, imm, args, results := res, epoch := st.epoch },
              by rw [hb]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · have e := Result.ok_injective hte
          simp only [Prod.mk.injEq] at e
          exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])
      obtain ⟨bar, hb_mem, hb_res⟩ := hbar_res
      exact .inr ⟨bar, hb_mem, by rwa [hb_res]⟩

/-- Every `.Val v` term in `y2.2.1.terms` after a non-`Bad` `Iter` step was already in
`y1.2.1.terms` with the same `.Val v` node in `y1.1`. -/
theorem iter_terms_val (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {y1 y2 : BeamcProofs.RouteB.Checker.Walk.WState}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y1 y2)
    (hnb : ∀ c, y2.2.2.2.1 ≠ .Bad c)
    (hMvY : ∀ m ∈ y1.2.1.moved.val, m.1.val ≤ y1.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y1.1, y1.2.1))
    (hno2 : y2.1.overflow = false)
    {w : Std.U32} {v : BeamcCore.Opt.ssa.ValId}
    (hw : w ∈ y2.2.1.terms.val) (hval : y2.1.nodes.val[w.val]? = some (.Val v)) :
    w ∈ y1.2.1.terms.val := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar, st, cur, ev, run⟩ := y1
  obtain ⟨ar', st', cur', ev', run'⟩ := y2
  simp only at hr hnb hMvY bm hno2 hw hval ⊢
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  have bad : ∀ {α} {P : Prop} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {b : certcheck_mach.MState}
      {c : certcheck_mach.Cursor} {e : certcheck_mach.Ev} {r : Bool},
      (ok (ControlFlow.cont (a, b, c, e, r)) : Result (ControlFlow (BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor × certcheck_mach.Ev × Bool) α)) =
        ok (ControlFlow.cont (ar', st', cur', ev', run')) →
      (∃ code, e = .Bad code) → P := by
    intro α P a b c e r heq ⟨code, hc⟩
    have e := Result.ok_injective heq
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (hnb code (by rw [← e.2.2.2.1, hc])).elim
  unfold certcheck_mach.next_event_loop.body at hi
  simp only [↓reduceIte, lift, bind_ok] at hi
  split at hi
  · have e := Result.ok_injective hi
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact (hnb _ e.2.2.2.1.symm).elim
  split at hi
  · have e := Result.ok_injective hi
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    rw [← e.2.1] at hw; exact hw
  obtain ⟨stp, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
  split at hi
  case h_1 hk =>
    split at hi
    · split at hi
      · exact bad hi ⟨_, rfl⟩
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      split at hi
      · exact bad hi ⟨_, rfl⟩
      obtain ⟨i8, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨⟨p, ar1, st1⟩, hs, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at hi
      split at hi
      · exact bad hi ⟨_, rfl⟩
      have ht1 := (BeamcProofs.CertCheck.SubstState.substS R hs).1
      have htm1 : st1.terms = st.terms := ht1.1.2.2.2.2.2.2.2.1
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at hi
        have e := Result.ok_injective hi
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        rw [← e.2.1, htm1] at hw; exact hw
      · simp only [h81, ↓reduceIte] at hi
        obtain ⟨⟨b, ar2, st2⟩, haw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
        change (if b = true then _ else _) = _ at hi
        split at hi
        · have e := Result.ok_injective hi
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          rw [← e.2.1, apply_writes_terms R haw, htm1] at hw; exact hw
        · exact bad hi ⟨_, rfl⟩
    · obtain ⟨⟨b, ar1, st1⟩, haw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if b = true then _ else _) = _ at hi
      split at hi
      · have e := Result.ok_injective hi
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        rw [← e.2.1, apply_writes_terms R haw] at hw; exact hw
      · exact bad hi ⟨_, rfl⟩
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, haw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (if b = true then _ else _) = _ at hi
    split at hi
    · have e := Result.ok_injective hi
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rw [← e.2.1, apply_writes_terms R haw] at hw; exact hw
    · exact bad hi ⟨_, rfl⟩
  case h_3 op imm args hk =>
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at hi
    simp only [decide_eq_true_eq] at hi
    split at hi
    · obtain ⟨⟨a, ar1, st1⟩, hra, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      obtain ⟨b, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      split at hi
      · exact bad hi ⟨_, rfl⟩
      obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      split at hi
      swap
      · exact bad hi ⟨_, rfl⟩
      obtain ⟨⟨b1, ar2, st2⟩, haw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      change (if b1 = true then _ else _) = _ at hi
      split at hi
      · obtain ⟨carry, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
        obtain ⟨st3, hnk, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
        obtain ⟨st4, hne, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
        have e := Result.ok_injective hi
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have ht1 := (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hra).1.2.2.2.2.2.2.2.1
        have ht2 := (apply_writes_terms R haw).trans ht1
        have ht4 : st4.terms = st3.terms := by
          unfold certcheck_mach.new_epoch at hne
          peel_bind hne
          peel_bind hne
          ok_inj hne
          rw [← hne]
        rw [ht4] at hw
        have hw2 := BeamcProofs.CertCheck.TermsVal.name_known_terms_val hnk hw hval
        dsimp only at hw2
        rwa [ht2] at hw2
      · exact bad hi ⟨_, rfl⟩
    obtain ⟨⟨a, ar1, st1⟩, hra, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    obtain ⟨b, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    have e := Result.ok_injective hi
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    have ht1 := (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hra).1.2.2.2.2.2.2.2.1
    rw [← e.2.1, ht1] at hw; exact hw
  case h_4 kk ro ke rm hk =>
    obtain ⟨⟨b, ar1, st1⟩, happ, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (if b = true then _ else _) = _ at hi
    split at hi
    · rename_i hb
      have e := Result.ok_injective hi
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      rw [hb] at happ
      exact terms_val_of_applyGc R happ hMvY bm hno2 hw hval
    · exact bad hi ⟨_, rfl⟩
  case h_5 cond th el hk =>
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨i8, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    obtain ⟨⟨cc, ar1, st1⟩, hs, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨⟨ar2, st2⟩, hbf, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    have ht1 : st1.terms = st.terms :=
      (BeamcProofs.CertCheck.SubstState.substS R hs).1.1.2.2.2.2.2.2.2.1
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at hi <;>
    · have e := Result.ok_injective hi
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      have hw1 := (terms_val_of_branch_facts hbf hw hval).1
      rwa [ht1] at hw1
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, haw, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (if b = true then _ else _) = _ at hi
    split at hi
    · have e := Result.ok_injective hi
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rw [← e.2.1, apply_writes_terms R haw] at hw; exact hw
    · exact bad hi ⟨_, rfl⟩
  case h_7 hk =>
    obtain ⟨o, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨⟨o1, ar1, st1⟩, hr, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    change (match o1 with | none => _ | some r => _) = _ at hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    obtain ⟨_, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
    split at hi
    · exact bad hi ⟨_, rfl⟩
    have e := Result.ok_injective hi
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    have hst1 : st1.terms = st.terms :=
      (BeamcProofs.CertCheck.Walk.chain_resolveEnd (lits := ⟨alloc.vec.Vec.new _⟩) R hr).1.2.2.2.2.2.2.2.1
    rw [← e.2.1, hst1] at hw; exact hw

/-- Along any `WalkRun`, every `.Val v` node in `y.2.1.terms` either came from `x0.2.1.terms`
(with the same `.Val v` node in `x0.1`) or belongs to `bar.results` for some `bar ∈ psT.bars`. -/
theorem walkRun_terms_val_origin (R : BeamcProofs.SsaSym.W.Reads)
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {P : Std.U32 → BeamcCore.Opt.ssa.ValId → Prop}
    (hw : WalkRun s choices x0 ps0 n y psT)
    (h0 : ∀ w v, w ∈ x0.2.1.terms.val → x0.1.nodes.val[w.val]? = some (.Val v) →
      P w v ∨ ∃ bar ∈ ps0.bars.val, w ∈ bar.results.val)
    (hstep : ∀ y1 y2, BeamcProofs.RouteB.Checker.Walk.Iter s choices y1 y2 →
      (∀ c, y2.2.2.2.1 ≠ .Bad c) ∧
      (∀ m ∈ y1.2.1.moved.val, m.1.val ≤ y1.2.1.epoch.val) ∧
      BeamcProofs.CertCheck.SegStep.BelowM (y1.1, y1.2.1) ∧
      y2.1.overflow = false ∧
      y1.1.nodes.val <+: y2.1.nodes.val ∧
      (∀ t ∈ y1.2.1.terms.val, t.val < y1.1.nodes.val.length))
    (hevent : ∀ ar st cur ev ps ar2 st2 ps1 cur2,
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      (∀ c, ev ≠ .Bad c) ∧
      (∀ bar ∈ ps.bars.val, bar ∈ ps1.bars.val) ∧
      (∀ w v, w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val v) →
        (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨
        ∃ bar ∈ ps1.bars.val, w ∈ bar.results.val)) :
    ∀ w v, w ∈ y.2.1.terms.val → y.1.nodes.val[w.val]? = some (.Val v) →
      P w v ∨ ∃ bar ∈ psT.bars.val, w ∈ bar.results.val := by
  induction hw with
  | refl => exact h0
  | @iter _ y1 y2 _ _ hi ih =>
    obtain ⟨hnb, hMv, bm, hno2, hpre, hin⟩ := hstep y1 y2 hi
    intro w v hw' hval'
    have hw1 := iter_terms_val R hi hnb hMv bm hno2 hw' hval'
    have hlt1 := hin w hw1
    have hval1 : y1.1.nodes.val[w.val]? = some (.Val v) := by
      cases hg : y1.1.nodes.val[w.val]? with
      | none => rw [List.getElem?_eq_none_iff] at hg; omega
      | some n1 =>
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
        rw [hval'] at this; cases this; rfl
    exact ih w v hw1 hval1
  | event _ he ih =>
    obtain ⟨_, hbars, horig⟩ := hevent _ _ _ _ _ _ _ _ _ he
    intro w v hw' hval'
    rcases horig w v hw' hval' with ⟨hw1, hval1⟩ | ⟨bar, hb, hr⟩
    · rcases ih w v hw1 hval1 with hp | ⟨bar, hb, hr⟩
      · exact .inl hp
      · exact .inr ⟨bar, hbars bar hb, hr⟩
    · exact .inr ⟨bar, hb, hr⟩

/-- Every `q ∈ src_projs` at a collecting barrier step (`step ≠ NONE32`) has `q.obj` equal to an
operand of a `TupleGet` / `ConsHead` / `ConsTail` instruction, so `RawFlow.uses` guarantees
`¬ RawId f q.obj`. -/
theorem src_projs_obj_not_raw {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {sp : alloc.vec.Vec certcheck_mach.path_check.SrcProj} {step ss0 : Std.U32}
    (hsp : certcheck_mach.path_check.src_projs f pc px = ok sp)
    (hstep : step ≠ ssa_sym.sym.NONE)
    (huniq : ∀ pr ∈ px.pairs.val, pr.1 = step → pr.2 = ss0)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f)
    {q : certcheck_mach.path_check.SrcProj} (hq : q ∈ sp.val) (hat : q.at = step) :
    ¬ BeamcProofs.SsaSym.Ext.RawId f q.obj := by
  obtain ⟨-, -, -, rows, -, -, -, -, hlen, hidx, -⟩ :=
    BeamcProofs.CertCheck.SrcProjSound.src_projs_step_seq hsp hstep huniq
  have hmem : q ∈ sp.val.filter (fun p => p.at == step) :=
    List.mem_filter.mpr ⟨hq, by simpa using hat⟩
  obtain ⟨idx, hget⟩ := List.mem_iff_getElem?.mp hmem
  have hlt : idx < rows.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨p, -, _, _, sb, ins, hp, -, hsb, hins, hpm⟩ := hidx idx hlt
  rw [hget] at hp; cases hp
  have hmem_sb : sb ∈ f.blocks.val := List.mem_of_getElem? hsb
  have hmem_ins : ins ∈ sb.instrs.val := List.mem_of_getElem? hins
  cases ins <;> simp only [BeamcProofs.CertCheck.SrcProjSound.ProjMatches] at hpm <;>
    try exact hpm.elim
  all_goals
    obtain ⟨hobj, -⟩ := hpm
    rw [hobj]
    exact rf.row sb hmem_sb _ hmem_ins (by rintro _ _ _ h; cases h) _
      (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])

/-- Folding `List.set` over `ps` preserves every index not written, and writes each `(d, x)`
when `vs` has distinct indices (modulo `d.val < e.length`). -/
private theorem foldl_set_getElem?_of_nodup {e : List Nat} {ps : List (BeamcCore.Opt.ssa.ValId × Std.U32)}
    (hnd : (ps.map (fun p => p.1.val)).Nodup)
    {d : BeamcCore.Opt.ssa.ValId} {x : Std.U32}
    (hmem : (d, x) ∈ ps) (hlt : d.val < e.length) :
    (ps.foldl (fun acc p => acc.set p.1.val p.2.val) e)[d.val]? = some x.val := by
  induction ps generalizing e with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hkeep : ∀ (l : List (BeamcCore.Opt.ssa.ValId × Std.U32)) (acc : List Nat),
          d.val ∉ l.map (fun p => p.1.val) →
          (l.foldl (fun a p => a.set p.1.val p.2.val) acc)[d.val]? = acc[d.val]? := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons a l' ihl =>
          intro acc hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          simp only [List.foldl_cons]
          rw [ihl _ hnot.2, List.getElem?_set_ne (fun h => hnot.1 h.symm)]
      rw [hkeep tl _ hnd.1, List.getElem?_set_self hlt]
    · exact ih hnd.2 htl (by simpa [List.length_set] using hlt)

/-- On a `BarBinds` step (from `BarNext`), every `.Val v` result node `x ∈ r` is immediately
bound in `envOf ps'` to itself (`(envOf ps')[v.val]? = some x.val ∧ x.val ≠ NONE`), and
`ps'.readable = ps1.readable`. -/
theorem barBinds_val_in_env {ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : List BeamcCore.Opt.ssa.ValId} {r : List Std.U32}
    {arp ar3 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hb : BeamcProofs.SsaSym.Ext.BarBinds ps1 ps' defs r arp ar3 ar')
    (hlen : defs.length = r.length)
    (hnd : (defs.map (·.val)).Nodup)
    (hbd : ∀ d ∈ defs, d.val < (BeamcProofs.SsaSym.Ext.envOf ps1).length)
    (hnone : arp.nodes.val.length < BeamcProofs.SsaSym.NONE) :
    ps'.readable = ps1.readable ∧
    ∀ x v, x ∈ r → arp.nodes.val[x.val]? = some (.Val v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v.val]? = some x.val ∧
      x.val ≠ BeamcProofs.SsaSym.NONE := by
  refine ⟨by rw [hb.binds.2], ?_⟩
  intro x v hx hval
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  have hj_lt : j < r.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjd : j < defs.length := by omega
  let d := defs[j]
  have hd : defs[j]? = some d := List.getElem?_eq_some_iff.mpr ⟨hjd, rfl⟩
  have hleaf := hb.leaf j d x hd hj
  rw [hval] at hleaf
  have hdv : d = v := by simpa using hleaf.symm
  have hzip_mem : (d, x) ∈ defs.zip r := by
    refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
    rw [List.getElem?_eq_some_iff]
    refine ⟨by simp [List.length_zip, hlen, hj_lt], ?_⟩
    simp only [List.getElem_zip]
    exact Prod.ext rfl (List.getElem?_eq_some_iff.mp hj).2
  have hzip_nd : ((defs.zip r).map (fun p => p.1.val)).Nodup := by
    have : (defs.zip r).map Prod.fst = defs := List.map_fst_zip (Nat.le_of_eq hlen)
    have hmap : (defs.zip r).map (fun p => p.1.val) = defs.map (·.val) := by
      have h1 : defs.map (·.val) = ((defs.zip r).map Prod.fst).map (·.val) := by rw [this]
      rw [h1, List.map_map]; rfl
    rwa [hmap]
  have hlt_x : x.val < arp.nodes.val.length := (List.getElem?_eq_some_iff.mp hval).1
  refine ⟨?_, by omega⟩
  rw [hb.binds.1, ← hdv]
  exact foldl_set_getElem?_of_nodup hzip_nd hzip_mem (hbd d (List.mem_of_getElem? hd))

/-- On a `call_bif_apply_row` returning `Next` (with `takes = false`), the single `.Val v`
result node `r0` is bound in `envOf ps'` to itself, and `ps'.readable = ps.readable`. -/
theorem callBifApply_val_in_env {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : Std.U32}
    {bargs : Aeneas.Std.Slice BeamcCore.Opt.ssa.ValId} {args : Aeneas.Std.Slice Std.U32}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {w w' : Std.U64}
    (h : certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins false w = ok (.Next, ar', ps', w'))
    (hdefs1 : ∀ ar3 s ar'', certcheck_mach.path_check.instr_sym ar3 f ins args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hbd : dst.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hnone : ar'.nodes.val.length < BeamcProofs.SsaSym.NONE) :
    ps'.readable = ps.readable ∧
    ∀ b x v, ps.bars.val[ps.next_bar.val]? = some b →
      x ∈ b.results.val → ar'.nodes.val[x.val]? = some (.Val v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v.val]? = some x.val ∧
      x.val ≠ BeamcProofs.SsaSym.NONE := by
  obtain ⟨_, _, b0, res, s, ar3, -, hb0, -, -, -, -, -, hres_eq, hlen_eq, -, his, -, hnamed,
    -, -, -, -, hset, heq⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full h
  refine ⟨congrArg (·.readable) heq, ?_⟩
  intro b x v hb hx hval
  rw [hb0] at hb; cases hb
  rw [← hres_eq] at hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  have hsd : s.defs.val.map (·.1) = [dst] := hdefs1 ar3 s ar' his
  have hslen : s.defs.val.length = 1 := by
    have := congrArg List.length hsd
    simpa [List.length_map] using this
  have hj0 : j = 0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  subst hj0
  unfold certcheck_mach.path_check.results_named at hnamed
  simp only [Bool.false_eq_true, ↓reduceIte] at hnamed
  have hd0 : ((alloc.vec.Vec.deref s.defs).val.map (·.1))[0]? = some dst := by
    rw [BeamcProofs.Ssa.deref_val, hsd]; rfl
  have hleaf := BeamcProofs.SsaSym.Ext.results_are_dsts_at hnamed 0 hd0 (by simpa [BeamcProofs.Ssa.deref_val] using hj)
  rw [hval] at hleaf; cases hleaf
  have hlt_x : x.val < ar'.nodes.val.length := (List.getElem?_eq_some_iff.mp hval).1
  refine ⟨?_, by omega⟩
  rw [hset x hj, List.getElem?_set_self hbd]

/-- On any `TailNext` row, `ps'.readable = ps.readable`, and every value not defined by `s3.defs`
keeps its entry in `envOf`. -/
theorem tailNext_env_readable {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : Std.U64}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : alloc.vec.Vec Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : BeamcProofs.SsaSym.Ext.TailNext f px ps w ins args s3 ar2 ar' ps' w') :
    ps'.readable = ps.readable ∧
    ∀ v : Nat, (∀ d ∈ s3.defs.val, d.1.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? := by
  rcases h with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, vi, i1, hd, -, he, hr, -⟩ |
    ⟨-, -, -, vi, i0, i2, i3, i4, hd, -, -, -, -, he, hr, -⟩ |
    ⟨-, vi, i1, d, ps1, hd, -, -, -, he, hr, -⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨hr, fun v hv => by
      rw [he, List.getElem?_set_ne (hv (vi, i1) (by rw [hd]; simp))]⟩
  · exact ⟨hr, fun v hv => by
      rw [he, List.getElem?_set_ne (hv (vi, i0) (by rw [hd]; simp))]⟩
  · exact ⟨hr, fun v hv => by
      rw [he, List.getElem?_set_ne (hv (vi, i1) (by rw [hd]; simp))]⟩

/-- `prim_bo_row` returning `Next` preserves `ps.readable`. -/
theorem prim_bo_row_readable_eq {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler : Std.U32}
    {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w')) :
    ps'.readable = ps.readable := by
  have hloop : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
      certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      p1.readable = p0.readable := by
    intro p0 p1 d0 hl
    unfold certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : certcheck_mach.path_check.P × Std.Usize => x.1.readable = p0.readable)
      (fun y : certcheck_mach.path_check.P => y.readable = p0.readable)
      ?_ ?_ (p0, d0) p1 rfl hl
    · rintro ⟨p, d⟩ x' inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · simp at h
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n1, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have e1 : ps1.readable = ps.readable := by rw [hp1]
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              rw [← e.2.2.1, hloop _ _ _ hl, e1]
            · simp at h
        · simp at h

/-- Any `src_row` returning `RowOut.Next` (with `takes = false`) preserves `ps.readable`. -/
theorem src_row_next_readable_eq {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) :
    ps'.readable = ps.readable := by
  by_cases hpair : ps'.next_pair ≠ ps.next_pair
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h hpair
    rcases hbr with ⟨-, _, _, -, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins, -, -, -, hcb⟩
    · rcases hbn with ⟨-, _, ps1, _, _, _, ps2, _, -, hpb, hov3, -, hex, hb⟩ |
        ⟨-, _, ps1, _, _, _, _, -, hpb, -, -, -, hbo⟩
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        obtain ⟨⟨_, hp2⟩, -⟩ := hex.shape hov3
        rw [hb.binds.2]; dsimp only
        rw [hp2]; dsimp only
        rw [hp1]
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        rw [prim_bo_row_readable_eq hbo, hp1]
    · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, heq⟩ :=
        BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
      exact congrArg (·.readable) heq
  · push_neg at hpair
    rcases BeamcProofs.SsaSym.Ext.src_row_tail h with ⟨ins, args, ar1, hst⟩ |
      ⟨-, dst, m, fn, bargs, exc, args, ar1, hcb⟩
    · obtain ⟨-, _, _, -, -, htn⟩ := BeamcProofs.SsaSym.Ext.srcTail_next hst hpair
      exact (tailNext_env_readable htn).1
    · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, heq⟩ :=
        BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
      exact congrArg (·.readable) heq

/-- Folding `List.set` over `ps` preserves every index not appearing in `ps`. -/
theorem foldl_set_getElem?_not_mem {e : List Nat} {ps : List (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {v : Nat} (hnot : ∀ p ∈ ps, p.1.val ≠ v) :
    (ps.foldl (fun acc p => acc.set p.1.val p.2.val) e)[v]? = e[v]? := by
  induction ps generalizing e with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp)),
      List.getElem?_set_ne (hnot hd (List.mem_cons_self ..))]

/-- On a `BarBinds` step, every value not in `defs` keeps its entry in `envOf`. -/
theorem barBinds_env_frame {ps1 ps' : certcheck_mach.path_check.P}
    {defs : List BeamcCore.Opt.ssa.ValId} {r : List Std.U32}
    {arp ar3 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hb : BeamcProofs.SsaSym.Ext.BarBinds ps1 ps' defs r arp ar3 ar')
    {v : Nat} (hnot : ∀ d ∈ defs, d.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v]? := by
  rw [hb.binds.1]
  exact foldl_set_getElem?_not_mem (fun p hp => hnot p.1 (List.of_mem_zip hp).1)

/-- On a `call_bif_apply_row` returning `Next` (with non-empty `b.results`), every value `≠ dst`
keeps its entry in `envOf`. -/
theorem callBifApply_env_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : Std.U32}
    {bargs : Aeneas.Std.Slice BeamcCore.Opt.ssa.ValId} {args : Aeneas.Std.Slice Std.U32}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {w w' : Std.U64}
    (h : certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins false w = ok (.Next, ar', ps', w'))
    (hne_res : ∀ b, ps.bars.val[ps.next_bar.val]? = some b → b.results.val ≠ [])
    {v : Nat} (hne : dst.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? := by
  obtain ⟨_, _, b0, res, _, _, -, hb0, -, -, -, -, -, hres_eq, -, -, -, -, -,
    -, -, -, -, hset, -⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full h
  have hne' : res.val ≠ [] := by rw [hres_eq]; exact hne_res b0 hb0
  cases hr : res.val with
  | nil => exact (hne' hr).elim
  | cons r0 _ =>
    rw [hset r0 (by rw [hr]; rfl), List.getElem?_set_ne hne]

/-- `prim_bo_row` returning `Next` (with `takes = false`) preserves every `envOf` entry not in
`defs`. -/
theorem prim_bo_row_env_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler : Std.U32}
    {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w'))
    {v : Nat} (hnot : ∀ d ∈ defs.val, d.1.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? := by
  have hloop : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
      certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      (BeamcProofs.SsaSym.Ext.envOf p1)[v]? = (BeamcProofs.SsaSym.Ext.envOf p0)[v]? := by
    intro p0 p1 d0 hl
    unfold certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : certcheck_mach.path_check.P × Std.Usize =>
        (BeamcProofs.SsaSym.Ext.envOf x.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf p0)[v]?)
      (fun y : certcheck_mach.path_check.P =>
        (BeamcProofs.SsaSym.Ext.envOf y)[v]? = (BeamcProofs.SsaSym.Ext.envOf p0)[v]?)
      ?_ ?_ (p0, d0) p1 rfl hl
    · rintro ⟨p, d⟩ x' inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, ci⟩, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        have hmem : (vi, ci) ∈ defs.val := by
          obtain ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
          rw [heq]; exact List.getElem_mem hlt
        have hne : vi.val ≠ v := hnot (vi, ci) hmem
        rw [← e]; dsimp only
        rw [BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hb, List.getElem?_set_ne hne]
        exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · simp at h
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n1, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have e1 : (BeamcProofs.SsaSym.Ext.envOf ps1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? := by
        unfold BeamcProofs.SsaSym.Ext.envOf
        have he : ps1.env = ps.env := by rw [hp1]
        rw [he]
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              rw [← e.2.2.1, hloop _ _ _ hl, e1]
            · simp at h
        · simp at h

/-- Any `src_row` returning `RowOut.Next` (with `takes = false`) preserves every `envOf` entry
for values not defined by the row's instruction (`verifierDestinations ins`). -/
theorem src_row_next_env_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hne_res : ∀ bar, ps.bars.val[ps.next_bar.val]? = some bar → bar.results.val ≠ [])
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    {v : Nat}
    (hnot : ∀ blk ins, f.blocks.val[b.val]? = some blk → blk.instrs.val[k.val]? = some ins →
      ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins, d.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? := by
  by_cases hpair : ps'.next_pair ≠ ps.next_pair
  · obtain ⟨blk, ins, _, args, ar1, hblk, hins, -, -, -, -, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h hpair
    have hnd := hnot blk ins hblk hins
    rcases hbr with ⟨-, s3, ar2, his, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, -, -, -, hcb⟩
    · have hd_sub : ∀ d ∈ s3.defs.val, d.1.val ≠ v := by
        intro d hd
        exact hnd d.1 (hdefs_sub ar1 s3 ar2 ins args.deref his d hd)
      rcases hbn with ⟨-, _, ps1, _, _, _, ps2, _, -, hpb, hov3, -, hex, hb⟩ |
        ⟨-, _, ps1, _, _, _, _, -, hpb, -, -, -, hbo⟩
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        obtain ⟨⟨_, hp2⟩, -⟩ := hex.shape hov3
        rw [barBinds_env_frame hb (fun d hd => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd; exact hd_sub p hp)]
        have he2 : ps2.env = ps1.env := by rw [hp2]
        have he1 : ps1.env = ps.env := by rw [hp1]
        unfold BeamcProofs.SsaSym.Ext.envOf; rw [he2, he1]
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        rw [prim_bo_row_env_frame hbo (by simpa [BeamcProofs.Ssa.deref_val] using hd_sub)]
        have he1 : ps1.env = ps.env := by rw [hp1]
        unfold BeamcProofs.SsaSym.Ext.envOf; rw [he1]
    · exact callBifApply_env_frame hcb hne_res
        (hnd dst (by rw [hins_eq]; simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]))
  · push_neg at hpair
    have h' := h
    unfold certcheck_mach.path_check.src_row at h'
    obtain ⟨blk, hblk, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
    obtain ⟨ins, hins, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
    obtain ⟨uses, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
    obtain ⟨⟨args, ar1⟩, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
    cases hov1 : ar1.overflow
    case true =>
      exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h') (by simp)
    case false =>
      replace h' := BeamcProofs.SsaSym.Ext.iteB_f hov1 h'
      obtain ⟨b1, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
      cases hb1 : b1
      case true =>
        exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1 h') (by simp)
      case false =>
        replace h' := BeamcProofs.SsaSym.Ext.iteB_f hb1 h'
        obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hblk
        obtain ⟨lt2, he_ins⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
        have hnd := hnot _ ins (List.getElem?_eq_getElem lt1)
          (by rw [he_ins]; exact List.getElem?_eq_getElem lt2)
        have htail_or :
            certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w') ∨
            ∃ (dst : BeamcCore.Opt.ssa.ValId) (m fn : Std.U32) (bargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
              (exc : Option BeamcCore.Opt.ssa.BlockId),
              ins = .CallBif dst m fn bargs exc ∧
              certcheck_mach.path_check.call_bif_apply_row
                ar1 f px ps dst m fn bargs.deref args.deref ins false w = ok (.Next, ar', ps', w') := by
          cases ins with
          | CallBif dst m fn bargs exc =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h'
            by_cases hlt : ps.next_bar < ps.bars.len
            · rw [ite_eq_left hlt] at h'
              obtain ⟨b2, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              by_cases hop : b2.op = certcheck_mach.path_check.B_CALL_APPLY
              · rw [ite_eq_left hop] at h'
                obtain ⟨i1, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
                by_cases he : i1 = ssa_sym.sym.NONE
                · rw [ite_eq_left he] at h'; subst he
                  exact .inr ⟨dst, m, fn, bargs, exc, rfl, h'⟩
                · rw [ite_eq_right he] at h'
                  obtain ⟨hk, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
                  cases hkb : hk
                  · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hkb h') (by simp)
                  · exact .inl (BeamcProofs.SsaSym.Ext.iteB_t hkb h')
              · rw [ite_eq_right hop] at h'
                obtain ⟨hk, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
                cases hkb : hk
                · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hkb h') (by simp)
                · exact .inl (BeamcProofs.SsaSym.Ext.iteB_t hkb h')
            · rw [ite_eq_right hlt] at h'
              obtain ⟨hk, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              cases hkb : hk
              · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hkb h') (by simp)
              · exact .inl (BeamcProofs.SsaSym.Ext.iteB_t hkb h')
          | _ => exact .inl h'
        rcases htail_or with hst | ⟨dst, m, fn, bargs, exc, rfl, hcb⟩
        · obtain ⟨-, s3, ar2, his, -, htn⟩ := BeamcProofs.SsaSym.Ext.srcTail_next hst hpair
          exact (tailNext_env_readable htn).2 v fun d hd =>
            hnd d.1 (hdefs_sub ar1 s3 ar2 ins args.deref his d hd)
        · exact callBifApply_env_frame hcb hne_res
            (hnd dst (by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations]))

/-- Along a `blkBody` run that stays in the block (`left = none`), `ps.readable` is unchanged. -/
theorem blkRun_readable_eq {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {s0 s1 : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      Std.Usize × Option certcheck_mach.path_check.SrcOut}
    (h : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s0 s1)
    (hl0 : s0.2.2.2.2 = none) (hl1 : s1.2.2.2.2 = none)
    (hfr : ∀ k, s0.2.2.2.1.val ≤ k → k < s1.2.2.2.1.val → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = k)) :
    s1.2.1.readable = s0.2.1.readable := by
  induction h with
  | refl => rfl
  | @tail mid fin hpre hstep ih =>
    rcases mid with ⟨arM, psM, wM, kM, lM⟩
    rcases fin with ⟨arF, psF, wF, kF, lF⟩
    dsimp only at hl1 hfr ⊢
    obtain ⟨_, hlm, takes, r, ar1, ps1, w1, left1, st1, k1, htakes, hrow, hleft, -, hk1, heq⟩ :=
      blk_cont hstep
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    have hr := row_left_none (by rwa [hl1] at hleft)
    have hlt_k : kM.val < kF.val := by
      have := UScalar.add_equiv kM 1#usize
      rw [hk1] at this; simp at this; omega
    have hmono : ∀ x0 x1, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x0 x1 →
        x0.2.2.2.1.val ≤ x1.2.2.2.1.val := by
      intro x0 x1 hab
      induction hab with
      | refl => exact Nat.le_refl _
      | @tail x y _ hxy ihy =>
        rcases x with ⟨ax, px', wx, kx, lx⟩
        rcases y with ⟨ay, py', wy, ky, ly⟩
        obtain ⟨_, -, _, _, _, _, _, _, _, ky1, -, -, -, -, hky, hye⟩ := blk_cont hxy
        simp only [Prod.mk.injEq] at hye
        obtain ⟨-, -, -, rfl, -⟩ := hye
        have hadd := UScalar.add_equiv kx 1#usize
        rw [hky] at hadd; simp at hadd; dsimp only at ihy ⊢; omega
    have hle0 := hmono _ _ hpre
    have hnt : takes = false := by
      cases takes
      · rfl
      · exact (hfr kM.val hle0 hlt_k (htakes.mp rfl)).elim
    subst hnt; subst hr
    have hr1 := src_row_next_readable_eq hrow
    exact hr1.trans (ih hlm (fun k hk1' hk2' => hfr k hk1' (Nat.lt_trans hk2' hlt_k)))

private theorem foldl_set_len (e : List Nat) (ps : List (BeamcCore.Opt.ssa.ValId × Std.U32)) :
    (ps.foldl (fun acc p => acc.set p.1.val p.2.val) e).length = e.length := by
  induction ps generalizing e with
  | nil => rfl
  | cons hd tl ih => simp [List.foldl_cons, ih, List.length_set]

/-- `clear_defs` preserves `(envOf ps).length` and `ps.bars`. -/
theorem clear_defs_envOf_len_bars {ps ps' : certcheck_mach.path_check.P}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    (h : certcheck_mach.path_check.clear_defs ps defs = ok ps') :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  unfold certcheck_mach.path_check.clear_defs certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_mach.path_check.P × Std.Usize) =>
      (BeamcProofs.SsaSym.Ext.envOf st.1).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
      st.1.bars = ps.bars)
    (fun r =>
      (BeamcProofs.SsaSym.Ext.envOf r).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
      r.bars = ps.bars) ?_ ?_ (ps, 0#usize) _ ⟨rfl, rfl⟩ h
  · rintro ⟨p, d⟩ ⟨p', d'⟩ ⟨hlen, hb⟩ step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨vi, vx⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have henv_s := BeamcProofs.SsaSym.Ext.env_set_none hm
      obtain ⟨⟨ve, vr⟩, hif, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      cases e
      split at hif
      · obtain ⟨⟨_, back1⟩, hm1, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
        rw [alloc.vec.Vec.index_mut_slice_index] at hm1
        unfold alloc.vec.Vec.index_mut_usize at hm1
        obtain ⟨_, -, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm1)
        have e1 := Result.ok_injective hif
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        refine ⟨?_, hb⟩
        change (BeamcProofs.SsaSym.Ext.envOf { p with env := back ssa_sym.sym.NONE }).length = _
        rw [henv_s, List.length_set, hlen]
      · have e1 := Result.ok_injective hif
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        refine ⟨?_, hb⟩
        change (BeamcProofs.SsaSym.Ext.envOf { p with env := back ssa_sym.sym.NONE }).length = _
        rw [henv_s, List.length_set, hlen]
    · cases Result.ok_injective step
  · rintro ⟨p, d⟩ r hinv step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · ok_inj step; subst step; exact hinv

/-- `BarBinds` preserves `(envOf ps).length` and `ps.bars`. -/
theorem barBinds_envOf_len_bars {ps1 ps' : certcheck_mach.path_check.P}
    {defs : List BeamcCore.Opt.ssa.ValId} {r : List Std.U32}
    {arp ar3 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hb : BeamcProofs.SsaSym.Ext.BarBinds ps1 ps' defs r arp ar3 ar') :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps1).length ∧
    ps'.bars = ps1.bars := by
  refine ⟨by rw [hb.binds.1]; exact foldl_set_len _ _, ?_⟩
  have hshape := hb.binds.2
  rw [hshape]

/-- `call_bif_apply_row` returning `Next` preserves `(envOf ps).length` and `ps.bars`. -/
theorem callBifApply_envOf_len_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : Std.U32}
    {bargs : Aeneas.Std.Slice BeamcCore.Opt.ssa.ValId}
    {args : Aeneas.Std.Slice Std.U32}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {w w' : Std.U64}
    (h : certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins false w = ok (.Next, ar', ps', w'))
    (hne_res : ∀ b, ps.bars.val[ps.next_bar.val]? = some b → b.results.val ≠ []) :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  obtain ⟨_, _, b0, res, _, _, -, hb0, -, -, -, -, -, hres_eq, -, -, -, -, -,
    -, -, -, -, hset, heq⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full h
  have hne' : res.val ≠ [] := by rw [hres_eq]; exact hne_res b0 hb0
  cases hr : res.val with
  | nil => exact (hne' hr).elim
  | cons r0 _ =>
    exact ⟨by rw [hset r0 (by rw [hr]; rfl), List.length_set], congrArg (·.bars) heq⟩

/-- `TailNext` preserves `(envOf ps).length` and `ps.bars`. -/
theorem tailNext_envOf_len_bars {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : alloc.vec.Vec Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : BeamcProofs.SsaSym.Ext.TailNext f px ps w ins args s3 ar2 ar' ps' w') :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  rcases h with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, vi, i1, -, -, he, hr, hb⟩ |
    ⟨-, -, -, vi, i0, i2, i3, i4, -, -, -, -, -, he, hr, hb⟩ |
    ⟨-, vi, i1, d, ps1, -, -, -, -, he, hr, hb⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by rw [he, List.length_set], congrArg (fun x => x.2.2.2.2.1) hb.2⟩
  · exact ⟨by rw [he, List.length_set], congrArg (fun x => x.2.2.2.2.1) hb.1.2⟩
  · exact ⟨by rw [he, List.length_set], congrArg (fun x => x.2.2.2.1) hb.1.2⟩

/-- `prim_bo_row` returning `Next` (with `takes = false`) preserves `(envOf ps).length` and
`ps.bars`. -/
theorem prim_bo_row_envOf_len_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler : Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w')) :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  have hloop : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
      certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      (BeamcProofs.SsaSym.Ext.envOf p1).length = (BeamcProofs.SsaSym.Ext.envOf p0).length ∧
      p1.bars = p0.bars := by
    intro p0 p1 d0 hl
    unfold certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : certcheck_mach.path_check.P × Std.Usize =>
        (BeamcProofs.SsaSym.Ext.envOf x.1).length = (BeamcProofs.SsaSym.Ext.envOf p0).length ∧
        x.1.bars = p0.bars)
      (fun y : certcheck_mach.path_check.P =>
        (BeamcProofs.SsaSym.Ext.envOf y).length = (BeamcProofs.SsaSym.Ext.envOf p0).length ∧
        y.bars = p0.bars) ?_ ?_ (p0, d0) p1 ⟨rfl, rfl⟩ hl
    · rintro ⟨p, d⟩ x' ⟨hlen, hbars⟩ step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; dsimp only
        exact ⟨by rw [BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hb, List.length_set, hlen], hbars⟩
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · simp at h
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have hlen1 : (BeamcProofs.SsaSym.Ext.envOf ps1).length = (BeamcProofs.SsaSym.Ext.envOf ps).length := by
        simp [BeamcProofs.SsaSym.Ext.envOf, hp1]
      have hbars1 : ps1.bars = ps.bars := by rw [hp1]
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨_, ar3, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              rw [← e.2.2.1]
              obtain ⟨hl2, hb2⟩ := hloop _ _ _ hl
              exact ⟨hl2.trans hlen1, hb2.trans hbars1⟩
            · simp at h
        · simp at h

/-- Any `src_row` returning `RowOut.Next` (with `takes = false`) preserves `(envOf ps).length`
and `ps.bars`. -/
theorem src_row_next_envOf_len_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hne_res : ∀ bar, ps.bars.val[ps.next_bar.val]? = some bar → bar.results.val ≠ []) :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  by_cases hpair : ps'.next_pair ≠ ps.next_pair
  · obtain ⟨blk, ins, _, args, ar1, -, -, -, -, -, -, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h hpair
    rcases hbr with ⟨-, s3, ar2, -, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, -, -, -, -, hcb⟩
    · rcases hbn with ⟨-, _, ps1, _, _, _, ps2, _, -, hpb, hov3, -, hex, hb⟩ |
        ⟨-, _, ps1, _, _, _, _, -, hpb, -, -, -, hbo⟩
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        obtain ⟨⟨_, hp2⟩, -⟩ := hex.shape hov3
        obtain ⟨hl, hba⟩ := barBinds_envOf_len_bars hb
        exact ⟨hl.trans (by simp [BeamcProofs.SsaSym.Ext.envOf, hp2, hp1]),
          hba.trans (by rw [hp2, hp1])⟩
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        obtain ⟨hl, hba⟩ := prim_bo_row_envOf_len_bars hbo
        exact ⟨hl.trans (by simp [BeamcProofs.SsaSym.Ext.envOf, hp1]),
          hba.trans (by rw [hp1])⟩
    · exact callBifApply_envOf_len_bars hcb hne_res
  · push_neg at hpair
    rcases BeamcProofs.SsaSym.Ext.src_row_tail h with ⟨ins, args, ar1, hst⟩ |
      ⟨-, dst, m, fn, bargs, exc, args, ar1, hcb⟩
    · obtain ⟨-, s3, ar2, -, -, htn⟩ := BeamcProofs.SsaSym.Ext.srcTail_next hst hpair
      exact tailNext_envOf_len_bars htn
    · exact callBifApply_envOf_len_bars hcb hne_res

/-- Along a `blkBody` run that stays in the block (`left = none`), `(envOf ps).length` and
`ps.bars` are preserved. -/
theorem blkRun_envOf_len_bars {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {s0 s1 : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      Std.Usize × Option certcheck_mach.path_check.SrcOut}
    (h : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s0 s1)
    (hl0 : s0.2.2.2.2 = none) (hl1 : s1.2.2.2.2 = none)
    (hne_res : ∀ bar ∈ s0.2.1.bars.val, bar.results.val ≠ []) :
    (BeamcProofs.SsaSym.Ext.envOf s1.2.1).length = (BeamcProofs.SsaSym.Ext.envOf s0.2.1).length ∧
    s1.2.1.bars = s0.2.1.bars := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @tail mid fin hpre hstep ih =>
    rcases mid with ⟨arM, psM, wM, kM, lM⟩
    rcases fin with ⟨arF, psF, wF, kF, lF⟩
    dsimp only at hl1 ⊢
    obtain ⟨_, hlm, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, heq⟩ :=
      blk_cont hstep
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    have hr := row_left_none (by rwa [hl1] at hleft)
    subst hr
    have hnt : takes = false := by
      cases takes
      · rfl
      · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    subst hnt
    obtain ⟨hlM, hbM⟩ := ih hlm
    obtain ⟨hlF, hbF⟩ := src_row_next_envOf_len_bars hrow
      (fun bar hbm => hne_res bar (by rw [← hbM]; exact List.mem_of_getElem? hbm))
    exact ⟨hlF.trans hlM, hbF.trans hbM⟩

/-- Along a `blkBody` run that stays in the block (`left = none`), every `envOf` entry for a
value not defined by rows `[s0.k, s1.k)` of block `b` is preserved. -/
theorem blkRun_env_frame {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {s0 s1 : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      Std.Usize × Option certcheck_mach.path_check.SrcOut}
    (h : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s0 s1)
    (hl0 : s0.2.2.2.2 = none) (hl1 : s1.2.2.2.2 = none)
    (hfr : ∀ k, s0.2.2.2.1.val ≤ k → k < s1.2.2.2.1.val → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = k))
    (hne_res : ∀ bar ∈ s0.2.1.bars.val, bar.results.val ≠ [])
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    {v : Nat}
    (hnot : ∀ k, s0.2.2.2.1.val ≤ k → k < s1.2.2.2.1.val →
      ∀ blk ins, f.blocks.val[b.val]? = some blk → blk.instrs.val[k]? = some ins →
      ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins, d.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf s1.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf s0.2.1)[v]? := by
  induction h with
  | refl => rfl
  | @tail mid fin hpre hstep ih =>
    rcases mid with ⟨arM, psM, wM, kM, lM⟩
    rcases fin with ⟨arF, psF, wF, kF, lF⟩
    dsimp only at hl1 hfr hnot ⊢
    obtain ⟨_, hlm, takes, r, ar1, ps1, w1, left1, st1, k1, htakes, hrow, hleft, -, hk1, heq⟩ :=
      blk_cont hstep
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    have hr := row_left_none (by rwa [hl1] at hleft)
    have hlt_k : kM.val < kF.val := by
      have := UScalar.add_equiv kM 1#usize
      rw [hk1] at this; simp at this; omega
    have hmono : ∀ x0 x1, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x0 x1 →
        x0.2.2.2.1.val ≤ x1.2.2.2.1.val := by
      intro x0 x1 hab
      induction hab with
      | refl => exact Nat.le_refl _
      | @tail x y _ hxy ihy =>
        rcases x with ⟨ax, px', wx, kx, lx⟩
        rcases y with ⟨ay, py', wy, ky, ly⟩
        obtain ⟨_, -, _, _, _, _, _, _, _, ky1, -, -, -, -, hky, hye⟩ := blk_cont hxy
        simp only [Prod.mk.injEq] at hye
        obtain ⟨-, -, -, rfl, -⟩ := hye
        have hadd := UScalar.add_equiv kx 1#usize
        rw [hky] at hadd; simp at hadd; dsimp only at ihy ⊢; omega
    have hle0 := hmono _ _ hpre
    have hnt : takes = false := by
      cases takes
      · rfl
      · exact (hfr kM.val hle0 hlt_k (htakes.mp rfl)).elim
    subst hnt; subst hr
    obtain ⟨-, hbM⟩ := blkRun_envOf_len_bars hpre hl0 hlm hne_res
    have hf1 := src_row_next_env_frame hrow
      (fun bar hbm => hne_res bar (by rw [← hbM]; exact List.mem_of_getElem? hbm))
      hdefs_sub (hnot kM.val hle0 hlt_k)
    exact hf1.trans (ih hlm
      (fun k hk1' hk2' => hfr k hk1' (Nat.lt_trans hk2' hlt_k))
      (fun k hk1' hk2' => hnot k hk1' (Nat.lt_trans hk2' hlt_k)))

/-- `join_row` returning `true` preserves both `envOf[v]` and `readable[v]` for every value `v`
not defined by `ins` (`verifierDestinations ins`). -/
theorem join_row_env_readable_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    {v : Nat}
    (hnot : ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
      (∃ ar1 s3 ar2 args,
        certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) ∧
        (s3.kind = .Marker ∨ s3.kind = .Pure)) → d.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
    ps'.readable.val[v]? = ps.readable.val[v]? := by
  obtain ⟨_, args, ar1, s3, -, -, -, -, his, -, tk⟩ := BeamcProofs.SsaSym.Ext.join_row_true h
  rcases tk with ⟨-, rfl, -⟩ | ⟨hk, vi, i1, hd, -, henv, -, -, -, hrd, -, -⟩
  · exact ⟨rfl, rfl⟩
  · have hne : vi.val ≠ v :=
      hnot vi (hdefs_sub ar1 s3 ar' ins args.deref his (vi, i1) (by rw [hd]; simp))
        ⟨ar1, s3, ar', args.deref, his, .inr hk⟩
    refine ⟨?_, ?_⟩
    · rw [henv, List.getElem?_set_ne hne]
    · rw [hrd, List.getElem?_set_ne hne]

/-- `bind_params` returning `true` preserves `readable` and preserves `envOf[w]` for every value
`w` not in `tblk.params`. -/
theorem bind_params_env_readable_frame {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {t : Std.U32} {a : Aeneas.Std.Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f ps t a = ok (true, ps'))
    {w : BeamcCore.Opt.ssa.ValId}
    (hnot : ∀ tblk, f.blocks.val[t.val]? = some tblk → w ∉ tblk.params.val) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[w.val]? = (BeamcProofs.SsaSym.Ext.envOf ps)[w.val]? ∧
    ps'.readable = ps.readable := by
  obtain ⟨tblk, htblk, -, hrd, -, -, -, hframe, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec h
  exact ⟨hframe w (hnot tblk htblk), hrd⟩

/-- `join_cond_loop0` preserves both `envOf[v]` and `readable[v]` (and never pushes `v` into
`saved`) for every value `v` not defined by any instruction in block `t`. -/
theorem join_cond_loop0_env_readable_frame {f : BeamcCore.Opt.ssa.SsaFunction} {t : Std.Usize}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P}
    {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)} {k : Std.Usize}
    (h : certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types ps t saved true k = ok (ar', ps', saved', true))
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    {v : Nat}
    (hnot : ∀ sb ins, f.blocks.val[t.val]? = some sb → ins ∈ sb.instrs.val →
      ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
        (∃ ar1 s3 ar2 args,
          certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) ∧
          (s3.kind = .Marker ∨ s3.kind = .Pure)) → d.val ≠ v)
    (hsv0 : ∀ x ∈ saved.val, x.1.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
    ps'.readable.val[v]? = ps.readable.val[v]? ∧
    ∀ x ∈ saved'.val, x.1.val ≠ v := by
  unfold certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
        alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize) =>
      st.2.2.2.1 = true →
        (BeamcProofs.SsaSym.Ext.envOf st.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        st.2.1.readable.val[v]? = ps.readable.val[v]? ∧
        ∀ x ∈ st.2.2.1.val, x.1.val ≠ v)
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
        alloc.vec.Vec (Std.Usize × Std.U32) × Bool) =>
      r.2.2.2 = true →
        (BeamcProofs.SsaSym.Ext.envOf r.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        r.2.1.readable.val[v]? = ps.readable.val[v]? ∧
        ∀ x ∈ r.2.2.1.val, x.1.val ≠ v) ?_ ?_ _ _ (fun _ => ⟨rfl, rfl, hsv0⟩) h rfl
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases BeamcProofs.SsaSym.Ext.join_loop0_body step with
      ⟨ar2, ps2, sv2, ok2, k2, ex, hok1, -, sb, si, hsb, hsi, hj⟩ | ⟨e, -⟩
    · cases ex
      intro hok2
      have hok2' : ok2 = true := hok2
      subst hok2'
      obtain ⟨he1, hr1, hsv1⟩ := I1 hok1
      have hnv : ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations si,
          (∃ ar1 s3 ar2 args,
            certcheck_mach.path_check.instr_sym ar1 f si args = ok (s3, ar2) ∧
            (s3.kind = .Marker ∨ s3.kind = .Pure)) → d.val ≠ v :=
        hnot sb si hsb (List.mem_of_getElem? hsi)
      obtain ⟨he2, hr2⟩ := join_row_env_readable_frame hj hdefs_sub hnv
      refine ⟨he2.trans he1, hr2.trans hr1, ?_⟩
      obtain ⟨_, args, ar1', s3, -, -, -, -, his, -, tk⟩ := BeamcProofs.SsaSym.Ext.join_row_true hj
      rcases tk with ⟨-, -, rfl⟩ | ⟨hk, vi, i1, hd, -, -, -, -, -, -, -, u, old, uv, hsv_eq⟩
      · exact hsv1
      · intro x hx
        rw [hsv_eq, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hsv1 x hx
        · rw [uv]
          exact hnv vi (hdefs_sub ar1' s3 ar2 si args.deref his (vi, i1) (by rw [hd]; simp))
            ⟨ar1', s3, ar2, args.deref, his, .inr hk⟩
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases BeamcProofs.SsaSym.Ext.join_loop0_body step with
      ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e; exact I1

/-- `join_cond` (when returning a non-`NONE` condition node) preserves both `envOf[v]` and
`readable[v]` for every value `v` not defined by any instruction in the joined block. -/
theorem join_cond_env_readable_frame {ar arJ : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps psJ : certcheck_mach.path_check.P} {b : Std.Usize}
    {edges : Aeneas.Std.Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)} {c2 : Std.U32}
    (h : certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, psJ))
    (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    {v : Nat}
    (hnot : ∀ (t : Nat) sb ins, f.blocks.val[t]? = some sb → ins ∈ sb.instrs.val →
      ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
        (∃ ar1 s3 ar2 args,
          certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) ∧
          (s3.kind = .Marker ∨ s3.kind = .Pure)) → d.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf psJ)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
    psJ.readable.val[v]? = ps.readable.val[v]? := by
  obtain ⟨t, ar1, ps1, saved, uses, ops, hl0, -, -, -, hl1⟩ :=
    BeamcProofs.SsaSym.Ext.join_cond_some h hc
  obtain ⟨he0, hr0, hsv⟩ :=
    join_cond_loop0_env_readable_frame hl0 hdefs_sub (hnot t.val) (by simp [alloc.vec.Vec.new])
  have sh := BeamcProofs.SsaSym.Ext.join_loop0_shape hl0 (BeamcProofs.SsaSym.Ext.L0Shape.start ps)
  have hL1 : psJ.readable = ps1.readable ∧
      ∀ v' : Nat, (BeamcProofs.SsaSym.Ext.envOf psJ)[v']? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v']? ∨
        ((BeamcProofs.SsaSym.Ext.envOf psJ)[v']? = some BeamcProofs.SsaSym.NONE ∧
          ∃ x ∈ saved.val, x.1.val = v') := by
    unfold certcheck_mach.path_check.join_cond_loop1 at hl1
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun st => st.1.readable = ps1.readable ∧
        (BeamcProofs.SsaSym.Ext.envOf st.1).length = (BeamcProofs.SsaSym.Ext.envOf ps1).length ∧
        ∀ v' : Nat, (BeamcProofs.SsaSym.Ext.envOf st.1)[v']? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v']? ∨
          ((BeamcProofs.SsaSym.Ext.envOf st.1)[v']? = some BeamcProofs.SsaSym.NONE ∧
            ∃ x ∈ saved.val, x.1.val = v'))
      (fun r => r.readable = ps1.readable ∧
        ∀ v' : Nat, (BeamcProofs.SsaSym.Ext.envOf r)[v']? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v']? ∨
          ((BeamcProofs.SsaSym.Ext.envOf r)[v']? = some BeamcProofs.SsaSym.NONE ∧
            ∃ x ∈ saved.val, x.1.val = v')) ?_ ?_ _ _ ⟨rfl, rfl, fun _ => .inl rfl⟩ hl1
    · rintro ⟨p, q⟩ x' ⟨hpr, hlen, hpe⟩ step
      unfold certcheck_mach.path_check.join_cond_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨qi, qi_v⟩, hq, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨q1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        ok_inj step; subst step
        have hmem_q : (qi, qi_v) ∈ saved.val := by
          obtain ⟨lt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          rw [he]; exact List.getElem_mem lt
        have henv_s := BeamcProofs.SsaSym.Ext.env_set_none hm
        refine ⟨hpr, by rw [henv_s, List.length_set, hlen], fun v' => ?_⟩
        by_cases he : qi.val = v'
        · subst he
          refine .inr ⟨?_, ⟨(qi, qi_v), hmem_q, rfl⟩⟩
          rw [henv_s, List.getElem?_set_self (by rw [show (BeamcProofs.SsaSym.Ext.envOf p).length = (BeamcProofs.SsaSym.Ext.envOf ps1).length from hlen]; exact (sh.2.1 (qi, qi_v) hmem_q).2)]
        · rw [henv_s, List.getElem?_set_ne he]; exact hpe v'
      · simp at step
    · rintro ⟨p, q⟩ r ⟨hpr, -, hpe⟩ step
      unfold certcheck_mach.path_check.join_cond_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
      · ok_inj step; subst step; exact ⟨hpr, hpe⟩
  refine ⟨?_, by rw [hL1.1]; exact hr0⟩
  rcases hL1.2 v with e | ⟨-, x, hx, he⟩
  · exact e.trans he0
  · exact (hsv x hx he).elim

private theorem switch_is_tuple_env_readable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ta : Bool} {b : Std.U8} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (b, ar', ps', w')) :
    ps'.env = ps.env ∧ ps'.readable = ps.readable ∧ ps'.bars = ps.bars := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]; exact ⟨rfl, rfl, rfl⟩
  replace h := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  cases o with
  | none =>
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl, rfl⟩
  | some d =>
    obtain ⟨⟨jj, ar2, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases jj
    · obtain ⟨⟨jj1, ar3, w2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases jj1
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl, rfl⟩

/-- `src_switch` returning `Edge` preserves `ps.env`, `ps.readable`, and `ps.bars`. -/
theorem src_switch_env_readable_eq {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {val : BeamcCore.Opt.ssa.ValId}
    {kind : BeamcCore.Opt.ssa.SwitchKind} {cs : Aeneas.Std.Slice BeamcCore.Opt.ssa.SwitchCase}
    {dflt : BeamcCore.Opt.ssa.BlockId} {dargs : Aeneas.Std.Slice BeamcCore.Opt.ssa.ValId}
    {arm : Std.U32} {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cs dflt dargs arm w =
      ok (.Edge t a, ar', ps', w')) :
    ps'.env = ps.env ∧ ps'.readable = ps.readable ∧ ps'.bars = ps.bars := by
  have bad : ∀ {c : Std.U8} {a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p1 : certcheck_mach.path_check.P}
      {d1 : Std.U64}, ok (certcheck_mach.path_check.SrcOut.Bad c, a1, p1, d1) ≠
      ok (certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e; simp at e'
  unfold certcheck_mach.path_check.src_switch at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨vi0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases cv : vi0 >= alloc.vec.Vec.len f.val_types
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t cv h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f cv h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b10, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb10 : b10
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb10 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb10 h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases c2 : i > Aeneas.Std.Slice.len cs
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c2 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c2 h
  obtain ⟨⟨v, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : ar1.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c3 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c3 h
  by_cases c4 : v = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c4 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c4 h
  obtain ⟨⟨t0, art, pst, wt⟩, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c4b : art.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c4b h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c4b h
  by_cases ct2 : t0 = 2#u8
  · replace h := BeamcProofs.SsaSym.Ext.iteP_t ct2 h
    by_cases cne : (i != cs.len) = true
    · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t cne h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteP_f cne h
    obtain ⟨⟨_, ar3⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases c7 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteB_f c7 h
    obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases c8 : b3
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c8 h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteB_f c8 h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
    exact switch_is_tuple_env_readable ht
  replace h := BeamcProofs.SsaSym.Ext.iteP_f ct2 h
  obtain ⟨last, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _, _, b1, ps1, _, ok1⟩, hlp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c5 : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c5 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c5 h
  cases c6 : ok1
  · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f c6 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_t c6 h
  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c7 : ar2.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c7 h
  obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c8 : b3
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c8 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c8 h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  rw [← e.2.2.1]
  unfold certcheck_mach.path_check.src_switch_loop at hlp
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
      certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) =>
      st.2.2.2.2.1.env = ps.env ∧ st.2.2.2.2.1.readable = ps.readable ∧ st.2.2.2.2.1.bars = ps.bars)
    (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
      certcheck_mach.path_check.P × Std.U64 × Bool) =>
      r.2.2.2.2.1.env = ps.env ∧ r.2.2.2.2.1.readable = ps.readable ∧ r.2.2.2.2.1.bars = ps.bars)
    ?_ ?_ _ _ (switch_is_tuple_env_readable ht) hlp
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ x' I1 step
    dsimp only at step
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl step); simp at e
    replace step := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt step); simp at e
    replace step := BeamcProofs.SsaSym.Ext.iteP_t hlt step
    obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨cd, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨_, p3, _, _⟩, hmid, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    cases ControlFlow.cont.inj (Result.ok_injective step)
    show p3.env = ps.env ∧ p3.readable = ps.readable ∧ p3.bars = ps.bars
    by_cases hcn : cd = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_t hcn hmid)
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    replace hmid := BeamcProofs.SsaSym.Ext.iteP_f hcn hmid
    obtain ⟨⟨od, p2⟩, hnd, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    cases od with
    | none =>
      have e := Result.ok_injective hmid
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    | some d =>
      obtain ⟨⟨jj, _, _⟩, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
      cases jj
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmid
        obtain ⟨⟨_, _, _⟩, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
        have e := Result.ok_injective hmid
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1]; exact I1
      · simp only [↓reduceIte] at hmid
        obtain ⟨_, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
        have e := Result.ok_injective hmid
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1]; exact I1
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ r I1 step
    dsimp only at step
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · cases ControlFlow.done.inj (Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl step)); exact I1
    replace step := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · cases ControlFlow.done.inj (Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt step)); exact I1
    replace step := BeamcProofs.SsaSym.Ext.iteP_t hlt step
    obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨⟨_, _, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    have e := Result.ok_injective step
    simp at e

/-- `src_term` returning `Edge` preserves both `envOf[v]` and `readable[v]` for every value `v`
not defined by any instruction in a joined block. -/
theorem src_term_edge_env_readable_frame {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {bu : Std.Usize} {arm : Std.U32} {w w1 : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk)
    (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1))
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    {v : Nat}
    (hnot : ∀ (t0 : Nat) sb ins, f.blocks.val[t0]? = some sb → ins ∈ sb.instrs.val →
      ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins,
        (∃ ar1 s3 ar2 args,
          certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) ∧
          (s3.kind = .Marker ∨ s3.kind = .Pure)) → d.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
    ps1.readable.val[v]? = ps.readable.val[v]? := by
  rcases (BeamcProofs.SsaSym.Ext.src_term_edge h hb).2 with hj | ⟨val, kind, cs, df, da, htm⟩ | ⟨args, htm⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, _, -, -, -, hcase⟩ :=
      BeamcProofs.SsaSym.Ext.src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps2, hnd, -, -, _, -, hps⟩ |
      ⟨-, -, d, ps2, ar2, w2, hnd, -, -, hbj, -⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      rw [hps, hnd_eq]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      obtain ⟨c2, _, arJ, hjc, hc2, hps_eq⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
      obtain ⟨he, hr⟩ := join_cond_env_readable_frame hjc hc2 hdefs_sub hnot
      rw [hnd_eq] at he hr
      exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf, hps_eq] using he,
        by simpa [hps_eq] using hr⟩
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    have hn : (f.blocks.val[bu.val]'lt).term = .Switch val kind cs df da := by rw [heq, htm]
    rw [hn] at h; dsimp only at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    obtain ⟨he, hr, -⟩ := src_switch_env_readable_eq h
    exact ⟨by simp [BeamcProofs.SsaSym.Ext.envOf, he], by rw [hr]⟩
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    have hn : (f.blocks.val[bu.val]'lt).term = .TailCallDirect f.id args := by rw [heq, htm]
    rw [hn] at h
    obtain ⟨tv, htv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    dsimp only [ssa_sym.ssa.term_sym] at htv
    obtain ⟨v0, -, htv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htv
    cases Result.ok_injective htv
    cases ha : (arm != 0#u32)
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t ha h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f ha h
    obtain ⟨so, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    have hps : ps1 = ps := e.2.2.1.symm
    rw [hps]; exact ⟨rfl, rfl⟩

/-- `join_row` returning `true` preserves `(envOf ps).length` and `ps.bars`. -/
theorem join_row_envOf_len_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved')) :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, tk⟩ := BeamcProofs.SsaSym.Ext.join_row_true h
  rcases tk with ⟨-, rfl, -⟩ | ⟨-, vi, i1, -, -, henv, -, hrest, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by rw [henv, List.length_set], congrArg (fun x => x.2.2.2.2.1) hrest⟩

/-- `join_cond` (when returning a non-`NONE` condition node) preserves `(envOf ps).length`
and `ps.bars`. -/
theorem join_cond_envOf_len_bars {ar arJ : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps psJ : certcheck_mach.path_check.P} {b : Std.Usize}
    {edges : Aeneas.Std.Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)} {c2 : Std.U32}
    (h : certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, psJ))
    (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) :
    (BeamcProofs.SsaSym.Ext.envOf psJ).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    psJ.bars = ps.bars := by
  obtain ⟨t, ar1, ps1, saved, uses, ops, hl0, -, -, -, hl1⟩ :=
    BeamcProofs.SsaSym.Ext.join_cond_some h hc
  have hL0 : (BeamcProofs.SsaSym.Ext.envOf ps1).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
      ps1.bars = ps.bars := by
    unfold certcheck_mach.path_check.join_cond_loop0 at hl0
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun (st : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
          alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize) =>
        st.2.2.2.1 = true →
          (BeamcProofs.SsaSym.Ext.envOf st.2.1).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
          st.2.1.bars = ps.bars)
      (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
          alloc.vec.Vec (Std.Usize × Std.U32) × Bool) =>
        r.2.2.2 = true →
          (BeamcProofs.SsaSym.Ext.envOf r.2.1).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
          r.2.1.bars = ps.bars) ?_ ?_ _ _ (fun _ => ⟨rfl, rfl⟩) hl0 rfl
    · rintro ⟨arA, psA, svA, okA, kA⟩ x' I1 step
      dsimp only at step
      rcases BeamcProofs.SsaSym.Ext.join_loop0_body step with
        ⟨_, _, _, okB, _, ex, hokA, -, _, _, _, _, hj⟩ | ⟨e, -⟩
      · cases ex
        intro hokB
        have hokB' : okB = true := hokB
        subst hokB'
        obtain ⟨hlA, hbA⟩ := I1 hokA
        obtain ⟨hlB, hbB⟩ := join_row_envOf_len_bars hj
        exact ⟨hlB.trans hlA, hbB.trans hbA⟩
      · cases e
    · rintro ⟨_, _, _, _, _⟩ r I1 step
      dsimp only at step
      rcases BeamcProofs.SsaSym.Ext.join_loop0_body step with
        ⟨_, _, _, _, _, e, -⟩ | ⟨e, -⟩
      · cases e
      · cases e; exact I1
  have hL1 : (BeamcProofs.SsaSym.Ext.envOf psJ).length = (BeamcProofs.SsaSym.Ext.envOf ps1).length ∧
      psJ.bars = ps1.bars := by
    unfold certcheck_mach.path_check.join_cond_loop1 at hl1
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun st => (BeamcProofs.SsaSym.Ext.envOf st.1).length = (BeamcProofs.SsaSym.Ext.envOf ps1).length ∧
        st.1.bars = ps1.bars)
      (fun r => (BeamcProofs.SsaSym.Ext.envOf r).length = (BeamcProofs.SsaSym.Ext.envOf ps1).length ∧
        r.bars = ps1.bars) ?_ ?_ _ _ ⟨rfl, rfl⟩ hl1
    · rintro ⟨p, q⟩ x' ⟨hl, hb⟩ step
      unfold certcheck_mach.path_check.join_cond_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨qi, qi_v⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨q1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        ok_inj step; subst step
        have henv_s := BeamcProofs.SsaSym.Ext.env_set_none hm
        exact ⟨by rw [henv_s, List.length_set, hl], hb⟩
      · simp at step
    · rintro ⟨p, q⟩ r hinv step
      unfold certcheck_mach.path_check.join_cond_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
      · ok_inj step; subst step; exact hinv
  exact ⟨hL1.1.trans hL0.1, hL1.2.trans hL0.2⟩

/-- `src_term` returning `Edge` preserves `(envOf ps).length` and `ps.bars`. -/
theorem src_term_edge_envOf_len_bars {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {bu : Std.Usize} {arm : Std.U32} {w w1 : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk)
    (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1)) :
    (BeamcProofs.SsaSym.Ext.envOf ps1).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps1.bars = ps.bars := by
  rcases (BeamcProofs.SsaSym.Ext.src_term_edge h hb).2 with hj | ⟨val, kind, cs, df, da, htm⟩ | ⟨args, htm⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, _, -, -, -, hcase⟩ :=
      BeamcProofs.SsaSym.Ext.src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps2, hnd, -, -, _, -, hps⟩ |
      ⟨-, -, d, ps2, ar2, w2, hnd, -, -, hbj, -⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      rw [hps, hnd_eq]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      obtain ⟨c2, _, arJ, hjc, hc2, hps_eq⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
      obtain ⟨hl, hba⟩ := join_cond_envOf_len_bars hjc hc2
      rw [hnd_eq] at hl hba
      exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf, hps_eq] using hl,
        by simpa [hps_eq] using hba⟩
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    have hn : (f.blocks.val[bu.val]'lt).term = .Switch val kind cs df da := by rw [heq, htm]
    rw [hn] at h; dsimp only at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    obtain ⟨he, -, hba⟩ := src_switch_env_readable_eq h
    exact ⟨by simp [BeamcProofs.SsaSym.Ext.envOf, he], hba⟩
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    have hn : (f.blocks.val[bu.val]'lt).term = .TailCallDirect f.id args := by rw [heq, htm]
    rw [hn] at h; dsimp only at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    obtain ⟨tv, htv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    dsimp only [ssa_sym.ssa.term_sym] at htv
    obtain ⟨v0, -, htv⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htv
    cases Result.ok_injective htv
    cases ha : (arm != 0#u32)
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t ha h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f ha h
    obtain ⟨so, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    have hps : ps1 = ps := e.2.2.1.symm
    rw [hps]; exact ⟨rfl, rfl⟩

/-- `src_row` returning a non-`Bad` `Left` outcome (with `takes = true`) preserves
`(envOf ps).length` and `ps.bars`. -/
theorem src_row_taken_envOf_len_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, tk, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  rcases tk with ⟨-, _, _, _, ps1, -, hnd, -, -, -, _, -, rfl⟩ |
    ⟨-, -, _, _, _, ps1, _, ps2, -, hpb, -, -, -, hex, hcl⟩ |
    ⟨-, -, _, _, _, ps1, _, -, hpb, -, -, hbo⟩
  · obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    exact ⟨by simp [BeamcProofs.SsaSym.Ext.envOf, hp1], by rw [hp1]⟩
  · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
    obtain ⟨_, hp2⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
    obtain ⟨⟨_, _, hps_eq⟩, -, -, hlen_cl⟩ := hcl
    exact ⟨hlen_cl.trans (by simp [BeamcProofs.SsaSym.Ext.envOf, hp2, hp1]),
      by rw [hps_eq]; dsimp only; rw [hp2, hp1]⟩
  · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
    unfold certcheck_mach.path_check.prim_bo_row at hbo
    obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
    split at hbo
    · simp at hbo
    · obtain ⟨⟨_, _⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      obtain ⟨⟨_, ar4⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      change (if ar4.overflow = true then _ else _) = _ at hbo
      split at hbo
      · simp at hbo
      · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        obtain ⟨_, hp2⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
        cases o with
        | none => simp at hbo
        | some x =>
          obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          split at hbo
          · obtain ⟨⟨_, ar5, _⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            change (if ar5.overflow = true then _ else _) = _ at hbo
            split at hbo
            · simp at hbo
            · split at hbo
              · obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                rw [ite_eq_iff] at hbo
                rcases hbo with ⟨_, hbo⟩ | ⟨_, hbo⟩
                · obtain ⟨ps3, hcd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                  have e := Result.ok_injective hbo
                  simp only [Prod.mk.injEq] at e
                  rw [← e.2.2.1]
                  obtain ⟨hl3, hb3⟩ := clear_defs_envOf_len_bars hcd
                  exact ⟨hl3.trans (by simp [BeamcProofs.SsaSym.Ext.envOf, hp2, hp1]),
                    hb3.trans (by rw [hp2, hp1])⟩
                · ok_inj hbo; simp at hbo
              · simp at hbo
          · simp at hbo

/-- `clear_defs` preserves both `envOf[v]` and `readable[v]` for every value `v` not in `defs`. -/
theorem clear_defs_env_readable_frame {ps ps' : certcheck_mach.path_check.P}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    (h : certcheck_mach.path_check.clear_defs ps defs = ok ps')
    {v : Nat} (hnot : ∀ d ∈ defs.val, d.1.val ≠ v) :
    (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
    ps'.readable.val[v]? = ps.readable.val[v]? := by
  unfold certcheck_mach.path_check.clear_defs certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_mach.path_check.P × Std.Usize) =>
      (BeamcProofs.SsaSym.Ext.envOf st.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      st.1.readable.val[v]? = ps.readable.val[v]?)
    (fun r =>
      (BeamcProofs.SsaSym.Ext.envOf r)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      r.readable.val[v]? = ps.readable.val[v]?) ?_ ?_ _ _ ⟨rfl, rfl⟩ h
  · rintro ⟨p, d⟩ x' ⟨he, hr⟩ step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨vi, vx⟩, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨u, hu, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have huv : u.val = vi.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hu).symm
      obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have hne : u.val ≠ v := by
        rw [huv]
        have hmem : (vi, vx) ∈ defs.val := by
          unfold Slice.index_usize at hvi
          rcases hx : defs.val[d.val]? with _ | y
          · have : defs[d]? = defs.val[d.val]? := rfl
            rw [this, hx] at hvi; simp at hvi
          · have : defs[d]? = defs.val[d.val]? := rfl
            rw [this, hx] at hvi
            have heq := Result.ok_injective hvi
            rw [← heq]
            exact List.mem_of_getElem? hx
        exact hnot (vi, vx) hmem
      have henv_s := BeamcProofs.SsaSym.Ext.env_set_none hm
      obtain ⟨⟨ve, vr⟩, hif, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      split at hif
      · obtain ⟨⟨_, back1⟩, hm1, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
        rw [alloc.vec.Vec.index_mut_slice_index] at hm1
        unfold alloc.vec.Vec.index_mut_usize at hm1
        obtain ⟨_, -, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm1)
        have e := Result.ok_injective hif
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨?_, ?_⟩
        · change (BeamcProofs.SsaSym.Ext.envOf { p with env := back ssa_sym.sym.NONE })[v]? = _
          rw [henv_s, List.getElem?_set_ne hne]; exact he
        · simpa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hne] using hr
      · have e := Result.ok_injective hif
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨?_, hr⟩
        change (BeamcProofs.SsaSym.Ext.envOf { p with env := back ssa_sym.sym.NONE })[v]? = _
        rw [henv_s, List.getElem?_set_ne hne]; exact he
    · cases Result.ok_injective step
  · rintro ⟨p, d⟩ r I1 step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · ok_inj step; subst step; exact I1

/-- If `src_projs_start_ok ps start_rd = ok true`, every barrier-keyed projection (`p.at ≠ NONE`)
whose object value was readable at start (`start_rd[p.obj] = true`) still satisfies
`envOf ps[p.obj] = some NONE ∧ ps.readable[p.obj] = some true`. -/
theorem src_projs_start_ok_spec {ps : certcheck_mach.path_check.P} {start_rd : Aeneas.Std.Slice Bool}
    (h : certcheck_mach.path_check.src_projs_start_ok ps start_rd = ok true) :
    ∀ p ∈ ps.src_projs.val, p.at ≠ ssa_sym.sym.NONE →
      start_rd.val[p.obj.val]? = some true →
      (BeamcProofs.SsaSym.Ext.envOf ps)[p.obj.val]? = some BeamcProofs.SsaSym.NONE ∧
      ps.readable.val[p.obj.val]? = some true := by
  unfold certcheck_mach.path_check.src_projs_start_ok certcheck_mach.path_check.src_projs_start_ok_loop at h
  have hlen_sp : (alloc.vec.Vec.len ps.src_projs).val = ps.src_projs.val.length := rfl
  refine (BeamcProofs.Opt.Escape.loop_success _
    (fun i : Std.Usize =>
      ∀ j, j < i.val → ∀ p, ps.src_projs.val[j]? = some p → p.at ≠ ssa_sym.sym.NONE →
        start_rd.val[p.obj.val]? = some true →
        (BeamcProofs.SsaSym.Ext.envOf ps)[p.obj.val]? = some BeamcProofs.SsaSym.NONE ∧
        ps.readable.val[p.obj.val]? = some true)
    (fun r : Bool => r = true →
      ∀ p ∈ ps.src_projs.val, p.at ≠ ssa_sym.sym.NONE →
        start_rd.val[p.obj.val]? = some true →
        (BeamcProofs.SsaSym.Ext.envOf ps)[p.obj.val]? = some BeamcProofs.SsaSym.NONE ∧
        ps.readable.val[p.obj.val]? = some true) ?_ ?_ (0#usize) _
    (fun j hj => absurd hj (Nat.not_lt_zero j)) h) rfl
  · rintro i i' inv step
    unfold certcheck_mach.path_check.src_projs_start_ok_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨p, hp, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨lt_p, hget_p⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
      have hcur :
          (p.at ≠ ssa_sym.sym.NONE → start_rd.val[p.obj.val]? = some true →
            (BeamcProofs.SsaSym.Ext.envOf ps)[p.obj.val]? = some BeamcProofs.SsaSym.NONE ∧
            ps.readable.val[p.obj.val]? = some true) →
          ∀ i6 : Std.Usize, i + 1#usize = ok i6 → i6 = i' →
          ∀ j, j < i'.val → ∀ p0, ps.src_projs.val[j]? = some p0 → p0.at ≠ ssa_sym.sym.NONE →
            start_rd.val[p0.obj.val]? = some true →
            (BeamcProofs.SsaSym.Ext.envOf ps)[p0.obj.val]? = some BeamcProofs.SsaSym.NONE ∧
            ps.readable.val[p0.obj.val]? = some true := by
        intro hq i6 hi6 heq j hj p0 hp0 hat hsrd
        have hi6v : i'.val = i.val + 1 := by
          subst heq
          have := UScalar.add_equiv i 1#usize
          rw [hi6] at this; simp at this; omega
        by_cases hlt : j < i.val
        · exact inv j hlt p0 hp0 hat hsrd
        · have hji : j = i.val := by omega
          subst hji
          rw [List.getElem?_eq_getElem lt_p] at hp0
          cases hp0
          rw [hget_p] at hq
          exact hq hat hsrd
      split at step
      · rename_i hne_at
        have hat_ne : p.at ≠ ssa_sym.sym.NONE := by simpa using hne_at
        obtain ⟨u, hu, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have huv : u.val = p.obj.val := by
          simpa [lift] using congrArg UScalar.val (Result.ok_injective hu).symm
        split at step
        · obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have hb_get : start_rd.val[p.obj.val]? = some b := by
            rw [← huv]
            unfold Slice.index_usize at hb
            rcases hx : start_rd.val[u.val]? with _ | y
            · have : start_rd[u]? = start_rd.val[u.val]? := rfl
              rw [this, hx] at hb; simp at hb
            · have : start_rd[u]? = start_rd.val[u.val]? := rfl
              rw [this, hx] at hb
              exact congrArg some (Result.ok_injective hb)
          split at step
          · rename_i hbt
            have hb_true : b = true := by simpa using hbt
            subst hb_true
            split at step
            · cases Result.ok_injective step
            · obtain ⟨i4, hi4, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              split at step
              · cases Result.ok_injective step
              · rename_i hi4_eq
                have hi4_none : i4 = ssa_sym.sym.NONE := UScalar.eq_of_val_eq (by simpa using hi4_eq)
                subst hi4_none
                obtain ⟨lt_e, hget_e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
                split at step
                · cases Result.ok_injective step
                · obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                  split at step
                  · rename_i hb1t
                    have hb1_true : b1 = true := by simpa using hb1t
                    subst hb1_true
                    obtain ⟨lt_r, hget_r⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb1
                    obtain ⟨i6, hi6, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                    have heq := ControlFlow.cont.inj (Result.ok_injective step)
                    exact hcur (fun _ _ => ⟨by
                        unfold BeamcProofs.SsaSym.Ext.envOf
                        rw [← huv]
                        rw [List.getElem?_map, List.getElem?_eq_getElem lt_e, ← hget_e]
                        simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE]; decide,
                      by
                        rw [← huv, List.getElem?_eq_getElem lt_r, hget_r]⟩) i6 hi6 heq
                  · cases Result.ok_injective step
          · rename_i hbf
            have hb_false : b = false := by simpa using hbf
            subst hb_false
            obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have heq := ControlFlow.cont.inj (Result.ok_injective step)
            exact hcur (fun _ hsrd => by rw [hb_get] at hsrd; cases hsrd) i3 hi3 heq
        · rename_i hge
          obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have heq := ControlFlow.cont.inj (Result.ok_injective step)
          exact hcur (fun _ hsrd => by
            have hlt := (List.getElem?_eq_some_iff.mp hsrd).1
            have : (Aeneas.Std.Slice.len start_rd).val = start_rd.val.length := rfl
            rw [← huv] at hlt
            simp only [ge_iff_le, UScalar.lt_equiv, _root_.not_lt] at hge
            omega) i3 hi3 heq
      · rename_i heq_at
        have hat_eq : p.at = ssa_sym.sym.NONE := UScalar.eq_of_val_eq (by simpa using heq_at)
        obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have heq := ControlFlow.cont.inj (Result.ok_injective step)
        exact hcur (fun hne _ => (hne hat_eq).elim) i2 hi2 heq
    · cases Result.ok_injective step
  · rintro i r inv step hr
    subst hr
    unfold certcheck_mach.path_check.src_projs_start_ok_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨p, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          split at step
          · split at step
            · simp at step
            · obtain ⟨i4, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
              split at step
              · simp at step
              · split at step
                · simp at step
                · obtain ⟨b1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                  split at step
                  · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
                    cases Result.ok_injective step
                  · simp at step
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i hge
      intro p hp hat hsrd
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
      have hj_lt : j < ps.src_projs.val.length := (List.getElem?_eq_some_iff.mp hj).1
      have : j < i.val := by
        have h1 : ¬ (i.val < ps.src_projs.val.length) := by
          simpa [hlen_sp] using hge
        omega
      exact inv j this p hj hat hsrd

/-- `v` is NOT in the start-readable state (`envOf = NONE ∧ readable = true`):
either `readable[v] ≠ some true`, or `envOf[v]` holds a non-`NONE` node.
Every `src_walk` step preserves `NotStartRd` forward. -/
def NotStartRd (ps : certcheck_mach.path_check.P) (v : Nat) : Prop :=
  ps.readable.val[v]? ≠ some true ∨
    ∃ w, (BeamcProofs.SsaSym.Ext.envOf ps)[v]? = some w ∧ w ≠ BeamcProofs.SsaSym.NONE

theorem envRd_of_not_notStartRd {ps : certcheck_mach.path_check.P} {v : Nat}
    (h : ¬ NotStartRd ps v) (hlt : v < (BeamcProofs.SsaSym.Ext.envOf ps).length) :
    (BeamcProofs.SsaSym.Ext.envOf ps)[v]? = some BeamcProofs.SsaSym.NONE ∧
    ps.readable.val[v]? = some true := by
  have hrd : ps.readable.val[v]? = some true :=
    Classical.byContradiction fun hne => h (.inl hne)
  refine ⟨?_, hrd⟩
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  exact Classical.byContradiction fun hne =>
    h (.inr ⟨(BeamcProofs.SsaSym.Ext.envOf ps)[v]'hlt, List.getElem?_eq_getElem hlt, hne⟩)

/-- `clear_defs` preserves `NotStartRd` for every value `v` (including cleared values, since
`clear_defs` also sets `readable[u] = false`). -/
theorem clear_defs_notStartRd {ps ps' : certcheck_mach.path_check.P}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    (h : certcheck_mach.path_check.clear_defs ps defs = ok ps') {v : Nat}
    (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  unfold certcheck_mach.path_check.clear_defs certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_mach.path_check.P × Std.Usize) => NotStartRd st.1 v)
    (fun r => NotStartRd r v) ?_ ?_ (ps, 0#usize) _ h0 h
  · rintro ⟨p, d⟩ ⟨p', d'⟩ hns step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨vi, vx⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨u, hu, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨z, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have henv_s := BeamcProofs.SsaSym.Ext.env_set_none hm
      obtain ⟨⟨ve, vr⟩, hif, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      cases e
      split at hif
      · obtain ⟨⟨_, back1⟩, hm1, hif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hif
        rw [alloc.vec.Vec.index_mut_slice_index] at hm1
        unfold alloc.vec.Vec.index_mut_usize at hm1
        obtain ⟨_, -, hm1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm1)
        have e1 := Result.ok_injective hif
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        by_cases heq : u.val = v
        · refine .inl ?_
          subst heq
          have hlt_r : u.val < p.readable.val.length := by
            have := UScalar.lt_equiv u (alloc.vec.Vec.len p.readable)
            assumption
          simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hlt_r]
        · rcases hns with hrd | ⟨w, hw, hne⟩
          · exact .inl (by simpa [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne heq] using hrd)
          · refine .inr ⟨w, ?_, hne⟩
            change (BeamcProofs.SsaSym.Ext.envOf { p with env := back ssa_sym.sym.NONE })[v]? = _
            rw [henv_s, List.getElem?_set_ne heq]; exact hw
      · rename_i hge
        have e1 := Result.ok_injective hif
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        by_cases heq : u.val = v
        · refine .inl ?_
          subst heq
          simp only [ge_iff_le, UScalar.lt_equiv, _root_.not_lt] at hge
          have hge' : p.readable.val.length ≤ u.val := hge
          rw [List.getElem?_eq_none hge']; decide
        · rcases hns with hrd | ⟨w, hw, hne⟩
          · exact .inl hrd
          · refine .inr ⟨w, ?_, hne⟩
            change (BeamcProofs.SsaSym.Ext.envOf { p with env := back ssa_sym.sym.NONE })[v]? = _
            rw [henv_s, List.getElem?_set_ne heq]; exact hw
    · cases Result.ok_injective step
  · rintro ⟨p, d⟩ r hns step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · ok_inj step; subst step; exact hns

/-- `join_row` returning `true` preserves `NotStartRd` for every value `v` (and every pushed
`saved` index already has `readable[u] = false`). -/
theorem join_row_notStartRd {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, tk⟩ := BeamcProofs.SsaSym.Ext.join_row_true h
  rcases tk with ⟨-, rfl, -⟩ | ⟨-, vi, i1, -, hne_i1, henv, -, -, -, hrd, hlt_v, -⟩
  · exact h0
  · by_cases heq : vi.val = v
    · subst heq
      refine .inr ⟨i1.val, ?_, hne_i1⟩
      rw [henv, List.getElem?_set_self hlt_v]
    · rcases h0 with hrf | ⟨w, hw, hne⟩
      · exact .inl (by rw [hrd, List.getElem?_set_ne heq]; exact hrf)
      · exact .inr ⟨w, by rw [henv, List.getElem?_set_ne heq]; exact hw, hne⟩

/-- `bind_params` returning `true` preserves `NotStartRd` for every value `v` whenever every
edge argument `a[q]` is non-`NONE`. -/
theorem bind_params_notStartRd {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {t : Std.U32} {a : Aeneas.Std.Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f ps t a = ok (true, ps'))
    (hne_a : ∀ q ∈ a.val, q.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  obtain ⟨tblk, -, hlen, hrd, -, -, -, hframe, hset⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec h
  unfold certcheck_mach.path_check.bind_params at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have hl : (alloc.vec.Vec.len (f.blocks.val[i.val]'lt).params != Slice.len a) = false := by
    cases hc : (alloc.vec.Vec.len (f.blocks.val[i.val]'lt).params != Slice.len a)
    · rfl
    · have := BeamcProofs.SsaSym.Ext.iteB_t hc h
      cases Result.ok_injective this
  have h1 := BeamcProofs.SsaSym.Ext.iteB_f hl h
  obtain ⟨ps1, hl1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold certcheck_mach.path_check.bind_params_loop at hl1
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_mach.path_check.P × Std.Usize) => NotStartRd st.1 v)
    (fun r => NotStartRd r v) ?_ ?_ (ps, 0#usize) _ h0 hl1
  · rintro ⟨p, q⟩ ⟨p', q'⟩ hns step
    unfold certcheck_mach.path_check.bind_params_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨prm, hprm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨u, hu, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨idx, hidx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have hidx_v : idx.val = u.val := by
        simpa [lift] using congrArg UScalar.val (Result.ok_injective hidx).symm
      obtain ⟨lt_a, hget_a⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hprm
      have haq_mem : prm ∈ a.val := by
        rw [hget_a]; exact List.getElem_mem lt_a
      obtain ⟨⟨_, back⟩, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      cases e
      rw [alloc.vec.Vec.index_mut_slice_index] at hm
      unfold alloc.vec.Vec.index_mut_usize at hm
      obtain ⟨_, hi_e, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
      obtain ⟨lt_e, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi_e
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
      by_cases heq : idx.val = v
      · subst heq
        refine .inr ⟨prm.val, ?_, hne_a prm haq_mem⟩
        unfold BeamcProofs.SsaSym.Ext.envOf
        rw [alloc.vec.Vec.set_val_eq, List.map_set, List.getElem?_set_self (by simpa [List.length_map] using lt_e)]
      · rcases hns with hrf | ⟨w, hw, hne⟩
        · exact .inl hrf
        · refine .inr ⟨w, ?_, hne⟩
          unfold BeamcProofs.SsaSym.Ext.envOf at hw ⊢
          rw [alloc.vec.Vec.set_val_eq, List.map_set, List.getElem?_set_ne heq]
          exact hw
    · cases Result.ok_injective step
  · rintro ⟨p, q⟩ r hns step
    unfold certcheck_mach.path_check.bind_params_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · ok_inj step; subst step; exact hns

/-- Extract `src_projs_start_ok ps1 start_rd = ok true` from an accepted `path` check
(`Edge`, `Exit`, and `Raise` arms all enforce it). -/
theorem path_valid_src_projs_start_ok
    {ar arOut : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    {bifs : Aeneas.Std.Slice (Std.U32 × Std.U32 × Std.Usize)}
    {segs : Aeneas.Std.Slice opt_verify.seg.Segment}
    {pi ci : Std.Usize} {w wOut : Std.U64}
    (h : certcheck_mach.path_check.path ar f segs cert pi ci bifs abi w =
      ok (opt_verify.VALID, arOut, wOut)) :
    ∃ (hpc : pi.val < cert.cut.paths.val.length)
      (hpx : pi.val < cert.paths.val.length)
      (hci : ci.val < cert.contracts.val.length)
      (rd start_rd : alloc.vec.Vec Bool)
      (ar7 : BeamcCore.Opt.ssa_sym.sym.Arena) (psStart : certcheck_mach.path_check.P)
      (w2 : Std.U64) (fo : certcheck_mach.path_check.SrcOut)
      (ar8 : BeamcCore.Opt.ssa_sym.sym.Arena) (ps1 : certcheck_mach.path_check.P) (w3 : Std.U64),
      (∃ v14, alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool)
          (alloc.vec.Vec.len f.val_types) false = ok v14 ∧
        certcheck_mach.path_check.mark_readable f cert.contracts.val[ci.val] v14 = ok rd) ∧
      start_rd = rd ∧
      certcheck_mach.path_check.src_walk ar7 f cert ci cert.paths.val[pi.val]
        cert.cut.paths.val[pi.val] psStart w2 = ok (fo, ar8, ps1, w3) ∧
      (fo = .Bad opt_verify.VALID ∨
        certcheck_mach.path_check.src_projs_start_ok ps1 (alloc.vec.Vec.deref start_rd) = ok true) := by
  have hpeel := h
  unfold certcheck_mach.path_check.path at hpeel
  obtain ⟨pc, hpc, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨px, hpx, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨hpcl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpc
  obtain ⟨hpxl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpx
  obtain ⟨k, hk, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨hkl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hk
  obtain ⟨seg, hseg, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨hsegl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hseg
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, code⟩, h1, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, _, _, _, e1⟩ := BeamcProofs.CertCheck.PathRank.path_loop0_k h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ := e1
  change (ite _ _ _) = _ at hpeel
  rw [ite_eq_iff] at hpeel
  rcases hpeel with ⟨hc, hbad⟩ | ⟨hcode, hpeel⟩
  · ok_inj hbad; simp [hbad.1] at hc
  have hcode' := BeamcProofs.CertCheck.PathRank.bne_false hcode
  subst hcode'
  obtain ⟨⟨_, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨v14, hv14, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨v15, hv15, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨start_rd, hstart_rd, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hstart_rd
  have hsr_eq : start_rd = v15 := (Result.ok_injective hstart_rd).symm
  obtain ⟨ci1, hci1, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hci1
  obtain ⟨⟨_, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨o, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  rcases o with _ | br
  · change ok _ = _ at hpeel; ok_inj hpeel; exact absurd hpeel.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨ar5, w2, pc1, st3, code1, ps, cur, tend⟩, hloop, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  have hpc1 := BeamcProofs.CertCheck.PathRank.path_loop1_pc hloop
  simp only at hpc1; subst hpc1
  change (ite _ _ _) = _ at hpeel
  rw [ite_eq_iff] at hpeel
  rcases hpeel with ⟨hc, hbad⟩ | ⟨hcode1, hpeel⟩
  · ok_inj hbad; simp [hbad.1] at hc
  have hcode1' := BeamcProofs.CertCheck.PathRank.bne_false hcode1
  subst hcode1'
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  rw [ite_eq_iff] at hpeel
  rcases hpeel with ⟨_, hbad⟩ | ⟨_, hpeel⟩
  · ok_inj hbad; exact absurd hbad.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨_, _⟩, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨_, -, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  obtain ⟨⟨fo, ar8, ps1, w3⟩, hsrc, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
  refine ⟨hpcl, hpxl, hkl, v15, start_rd, _, _, w2, fo, ar8, ps1, w3, ⟨v14, hv14, hv15⟩, hsr_eq, hsrc, ?_⟩
  rcases fo with ⟨t, a⟩ | ⟨t⟩ | ⟨c, r⟩ | ⟨x⟩
  · change (ite _ _ _) = _ at hpeel
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    obtain ⟨b_sr, hb_sr, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
    cases b_sr
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpeel
      ok_inj hpeel; exact absurd hpeel.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    exact .inr hb_sr
  · change (ite _ _ _) = _ at hpeel
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    obtain ⟨b_sr, hb_sr, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
    cases b_sr
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpeel
      ok_inj hpeel; exact absurd hpeel.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    exact .inr hb_sr
  · change (ite _ _ _) = _ at hpeel
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    rw [ite_eq_iff] at hpeel
    rcases hpeel with ⟨_, hb⟩ | ⟨_, hpeel⟩
    · ok_inj hb; exact absurd hb.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    obtain ⟨b_sr, hb_sr, hpeel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpeel
    cases b_sr
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpeel
      ok_inj hpeel; exact absurd hpeel.1 BeamcProofs.CertCheck.PathRank.valid_ne_sync.symm
    exact .inr hb_sr
  · have := Result.ok_injective hpeel
    exact .inl (congrArg certcheck_mach.path_check.SrcOut.Bad (congrArg Prod.fst this))

/-- `foldl` of `List.set` with non-`NONE` values preserves `NotStartRd` (provided `readable` is
unchanged and indices are in bounds). -/
theorem foldl_set_notStartRd {e : List Nat} {ps : List (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {v : Nat}
    (hres : ∀ p ∈ ps, p.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hlt : ∀ p ∈ ps, p.1.val < e.length)
    (h0 : ∃ w, e[v]? = some w ∧ w ≠ BeamcProofs.SsaSym.NONE) :
    ∃ w, (ps.foldl (fun acc p => acc.set p.1.val p.2.val) e)[v]? = some w ∧
      w ≠ BeamcProofs.SsaSym.NONE := by
  induction ps generalizing e with
  | nil => exact h0
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    refine ih (fun p hp => hres p (List.mem_cons_of_mem _ hp))
      (fun p hp => by simpa [List.length_set] using hlt p (List.mem_cons_of_mem _ hp)) ?_
    by_cases he : hd.1.val = v
    · subst he
      exact ⟨hd.2.val, List.getElem?_set_self (hlt hd (List.mem_cons_self ..)),
        hres hd (List.mem_cons_self ..)⟩
    · obtain ⟨w, hw, hne⟩ := h0
      exact ⟨w, by rw [List.getElem?_set_ne he]; exact hw, hne⟩

/-- `TailNext` preserves `NotStartRd` for every value `v`. -/
theorem tailNext_notStartRd {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : alloc.vec.Vec Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : BeamcProofs.SsaSym.Ext.TailNext f px ps w ins args s3 ar2 ar' ps' w')
    (hlt : ∀ d ∈ s3.defs.val, d.1.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hdef_ne : ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  rcases h with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, vi, i1, hd, hne1, he, hr, -⟩ |
    ⟨-, -, -, vi, i0, i2, i3, i4, hd, -, -, -, hint, he, hr, -⟩ |
    ⟨-, vi, i1, d, ps1, hd, -, -, -, he, hr, -⟩
  · exact h0
  · have hlt1 : vi.val < (BeamcProofs.SsaSym.Ext.envOf ps).length := hlt (vi, i1) (by rw [hd]; simp)
    by_cases hv : vi.val = v
    · subst hv; exact .inr ⟨i1.val, by rw [he, List.getElem?_set_self hlt1], hne1⟩
    · rcases h0 with hrf | ⟨x, hx, hne⟩
      · exact .inl (by rwa [hr])
      · exact .inr ⟨x, by rw [he, List.getElem?_set_ne hv]; exact hx, hne⟩
  · have hlt0 : vi.val < (BeamcProofs.SsaSym.Ext.envOf ps).length := hlt (vi, i0) (by rw [hd]; simp)
    by_cases hv : vi.val = v
    · subst hv; exact .inr ⟨i4.val, by rw [he, List.getElem?_set_self hlt0], hintern_ne _ i4 ar' hint⟩
    · rcases h0 with hrf | ⟨x, hx, hne⟩
      · exact .inl (by rwa [hr])
      · exact .inr ⟨x, by rw [he, List.getElem?_set_ne hv]; exact hx, hne⟩
  · have hlt1 : vi.val < (BeamcProofs.SsaSym.Ext.envOf ps).length := hlt (vi, i1) (by rw [hd]; simp)
    have hne1 : i1.val ≠ BeamcProofs.SsaSym.NONE := hdef_ne (vi, i1) (by rw [hd]; simp)
    by_cases hv : vi.val = v
    · subst hv; exact .inr ⟨i1.val, by rw [he, List.getElem?_set_self hlt1], hne1⟩
    · rcases h0 with hrf | ⟨x, hx, hne⟩
      · exact .inl (by rwa [hr])
      · exact .inr ⟨x, by rw [he, List.getElem?_set_ne hv]; exact hx, hne⟩

/-- `BarBinds` preserves `NotStartRd` for every value `v` (every result node is in bounds and
non-`NONE`). -/
theorem barBinds_notStartRd {ps1 ps' : certcheck_mach.path_check.P}
    {defs : List BeamcCore.Opt.ssa.ValId} {r : List Std.U32}
    {arp ar3 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hb : BeamcProofs.SsaSym.Ext.BarBinds ps1 ps' defs r arp ar3 ar')
    (hres : ∀ x ∈ r, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hlt : ∀ d ∈ defs, d.val < (BeamcProofs.SsaSym.Ext.envOf ps1).length)
    {v : Nat} (h0 : NotStartRd ps1 v) : NotStartRd ps' v := by
  have hrd : ps'.readable = ps1.readable := by rw [hb.binds.2]
  rcases h0 with hrf | hE
  · exact .inl (by rwa [hrd])
  · refine .inr ?_
    rw [hb.binds.1]
    exact foldl_set_notStartRd
      (fun p hp => hres p.2 (List.of_mem_zip hp).2)
      (fun p hp => hlt p.1 (List.of_mem_zip hp).1) hE

/-- `call_bif_apply_row` returning `Next` preserves `NotStartRd` for every value `v`. -/
theorem callBifApply_notStartRd {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : Std.U32}
    {bargs : Aeneas.Std.Slice BeamcCore.Opt.ssa.ValId}
    {args : Aeneas.Std.Slice Std.U32}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {w w' : Std.U64}
    (h : certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins false w = ok (.Next, ar', ps', w'))
    (hne_res : ∀ b, ps.bars.val[ps.next_bar.val]? = some b →
      ∀ r0, b.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ ar3 s ar'' (args' : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f ins args' = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hlt_dst : dst.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  obtain ⟨_, _, b0, res, s0, ar30, -, hb0, -, -, -, -, -, hres_eq, hlen_eq, -, his0, -, -,
    -, -, -, -, hset, heq⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full h
  have hrd : ps'.readable = ps.readable := congrArg (·.readable) heq
  have hsd0 := hdefs1_cb ar30 s0 ar' args his0
  have hres_len : res.val.length = 1 := by
    rw [hlen_eq]; have := congrArg List.length hsd0; simpa [List.length_map] using this
  have hne' : res.val ≠ [] := fun he => by rw [he] at hres_len; cases hres_len
  cases hr : res.val with
  | nil => exact (hne' hr).elim
  | cons r0 _ =>
    have hr0_ne : r0.val ≠ BeamcProofs.SsaSym.NONE :=
      hne_res b0 hb0 r0 (by rw [← hres_eq, hr]; rfl)
    by_cases hv : dst.val = v
    · subst hv
      refine .inr ⟨r0.val, ?_, hr0_ne⟩
      rw [hset r0 (by rw [hr]; rfl), List.getElem?_set_self hlt_dst]
    · rcases h0 with hrf | ⟨x, hx, hne⟩
      · exact .inl (by rwa [hrd])
      · refine .inr ⟨x, ?_, hne⟩
        rw [hset r0 (by rw [hr]; rfl), List.getElem?_set_ne hv]; exact hx

/-- `prim_bo_row` returning `Next` (with `takes = false`) preserves `NotStartRd` for every value
`v` whenever every result symbol in `res` is non-`NONE`. -/
theorem prim_bo_row_notStartRd {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler : Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w'))
    (hne_res : ∀ r ∈ res.val, r.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  have hloop : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
      certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      NotStartRd p0 v → NotStartRd p1 v := by
    intro p0 p1 d0 hl hns0
    unfold certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : certcheck_mach.path_check.P × Std.Usize => NotStartRd x.1 v)
      (fun y : certcheck_mach.path_check.P => NotStartRd y v)
      ?_ ?_ (p0, d0) p1 hns0 hl
    · rintro ⟨p, d⟩ x' inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have hi3v : i3.val = vi.val := by
          simpa [lift] using congrArg UScalar.val (Result.ok_injective hi3).symm
        obtain ⟨⟨_, back⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; dsimp only
        have hr_mem : i2 ∈ res.val := by
          obtain ⟨lt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi2
          rw [he]; exact List.getElem_mem lt
        by_cases hv : vi.val = v
        · subst hv
          refine .inr ⟨i2.val, ?_, hne_res i2 hr_mem⟩
          rw [BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hb,
            List.getElem?_set_self (by
              rw [alloc.vec.Vec.index_mut_slice_index] at hb
              unfold alloc.vec.Vec.index_mut_usize at hb
              obtain ⟨_, hi_e, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
              obtain ⟨lt_e, -⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi_e
              rw [hi3v] at lt_e
              simpa [BeamcProofs.SsaSym.Ext.envOf, List.length_map] using lt_e)]
        · rcases inv with hrf | ⟨w, hw, hne⟩
          · exact .inl hrf
          · exact .inr ⟨w, by
              rw [BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hb, List.getElem?_set_ne hv]; exact hw, hne⟩
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · simp at h
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have h1 : NotStartRd ps1 v := by
        simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp1] using h0
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              rw [← e.2.2.1]; exact hloop _ _ _ hl h1
            · simp at h
        · simp at h

/-- `JoinShape` preserves `NotStartRd` for every value `v` (every cleared entry also has
`readable[v] ≠ some true`). -/
theorem joinShape_notStartRd {ps0 ps : certcheck_mach.path_check.P}
    (sh : BeamcProofs.SsaSym.Ext.JoinShape ps0 ps) {v : Nat}
    (h0 : NotStartRd ps0 v) : NotStartRd ps v := by
  rcases h0 with hrf | ⟨w, hw, hne⟩
  · exact .inl fun ht => hrf (sh.1 v ht)
  · rcases sh.2 v with he | ⟨-, hrf⟩
    · exact .inr ⟨w, he.trans hw, hne⟩
    · exact .inl hrf

/-- `join_cond` (when returning a non-`NONE` condition node) preserves `NotStartRd` for every
value `v`. -/
theorem join_cond_notStartRd {ar arJ : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps psJ : certcheck_mach.path_check.P} {b : Std.Usize}
    {edges : Aeneas.Std.Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)} {c2 : Std.U32}
    (h : certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, psJ))
    (hc : c2 ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE) {v : Nat}
    (h0 : NotStartRd ps v) : NotStartRd psJ v := by
  obtain ⟨t, ar1, ps1, saved, uses, ops, hl0, -, -, -, hl1⟩ :=
    BeamcProofs.SsaSym.Ext.join_cond_some h hc
  have sh0 := BeamcProofs.SsaSym.Ext.join_loop0_shape hl0 (BeamcProofs.SsaSym.Ext.L0Shape.start ps)
  exact joinShape_notStartRd (BeamcProofs.SsaSym.Ext.join_loop1_shape sh0 hl1).1 h0

/-- `src_term` returning `Edge` preserves `NotStartRd` for every value `v`. -/
theorem src_term_edge_notStartRd {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {bu : Std.Usize} {arm : Std.U32} {w w1 : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk) (ht : BeamcProofs.RouteB.Cut.Word.EdgeTerm blk.term)
    (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1))
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps1 v := by
  rcases ht with hj | ⟨val, kind, cs, df, da, htm⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, _, -, -, -, hcase⟩ :=
      BeamcProofs.SsaSym.Ext.src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps2, hnd, -, -, _, -, hps⟩ |
      ⟨-, -, d, ps2, ar2, w2, hnd, -, -, hbj, -⟩
    · exact h0
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hps, hnd_eq] using h0
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      obtain ⟨c2, _, arJ, hjc, hc2, hps_eq⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
      have h0' : NotStartRd ps2 v := by
        simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hnd_eq] using h0
      have h1 := join_cond_notStartRd hjc hc2 h0'
      simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hps_eq] using h1
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    have hn : (f.blocks.val[bu.val]'lt).term = .Switch val kind cs df da := by rw [heq, htm]
    rw [hn] at h; dsimp only at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    obtain ⟨he, hr, -⟩ := src_switch_env_readable_eq h
    simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, he, hr] using h0

/-- Any `src_row` returning `RowOut.Next` (with `takes = false`) preserves `NotStartRd`. -/
theorem src_row_next_notStartRd {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hne_res : ∀ bar, ps.bars.val[ps.next_bar.val]? = some bar →
      ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  by_cases hpair : ps'.next_pair ≠ ps.next_pair
  · obtain ⟨blk, ins, _, args, ar1, -, -, -, -, -, -, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h hpair
    rcases hbr with ⟨-, s3, ar2, his, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, -, -, -, hcb⟩
    · rcases hbn with ⟨-, _, ps1, _, defs, r, ps2, _, -, hpb, hov3, -, hex, hb⟩ |
        ⟨-, _, ps1, _, bar, res, _, hb0, hpb, -, -, -, hbo⟩
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        obtain ⟨⟨_, hp2⟩, -⟩ := hex.shape hov3
        have h2 : NotStartRd ps2 v := by
          simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp2, hp1] using h0
        exact barBinds_notStartRd hb (hres_ne _ _ _ _ _ _ _ _ _ hpb)
          (fun d hd => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
            have := hdefs_lt p.1 (hdefs_vt ar1 s3 ar2 ins args.deref his p hp)
            simpa [BeamcProofs.SsaSym.Ext.envOf, hp2, hp1] using this) h2
      · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        have h1 : NotStartRd ps1 v := by
          simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp1] using h0
        exact prim_bo_row_notStartRd hbo (by
          simpa [BeamcProofs.Ssa.deref_val] using hres_ne _ _ _ _ _ _ _ _ _ hpb) h1
    · obtain ⟨_, _, _, _, s0, ar30, -, -, -, -, -, -, -, -, -, -, his0, -⟩ :=
        BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
      have hdst_vt : dst.val < f.val_types.val.length := by
        have hmem_d : dst ∈ s0.defs.val.map (·.1) := by
          rw [hdefs1_cb dst m fn bargs exc ar30 s0 ar' args.deref (hins_eq ▸ his0)]; simp
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem_d
        exact hdefs_vt ar30 s0 ar' _ args.deref (hins_eq ▸ his0) p hp
      exact callBifApply_notStartRd hcb hne_res
        (fun ar3 s ar'' args' his' => hdefs1_cb dst m fn bargs exc ar3 s ar'' args' (hins_eq ▸ his'))
        (hdefs_lt dst hdst_vt) h0
  · push_neg at hpair
    rcases BeamcProofs.SsaSym.Ext.src_row_tail h with ⟨ins, args, ar1, hst⟩ |
      ⟨hins_eq, dst, m, fn, bargs, exc, args, ar1, hcb⟩
    · obtain ⟨-, s3, ar2, his, -, htn⟩ := BeamcProofs.SsaSym.Ext.srcTail_next hst hpair
      exact tailNext_notStartRd htn
        (fun d hd => hdefs_lt d.1 (hdefs_vt ar1 s3 ar2 ins args.deref his d hd))
        (hdefs_ne ar1 s3 ar2 ins args.deref his) (hintern_ne ar2) h0
    · obtain ⟨_, _, _, _, s0, ar30, -, -, -, -, -, -, -, -, -, -, his0, -⟩ :=
        BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
      have hdst_vt : dst.val < f.val_types.val.length := by
        have hmem_d : dst ∈ s0.defs.val.map (·.1) := by
          rw [hdefs1_cb dst m fn bargs exc ar30 s0 ar' args.deref his0]; simp
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem_d
        exact hdefs_vt ar30 s0 ar' _ args.deref his0 p hp
      exact callBifApply_notStartRd hcb hne_res
        (fun ar3 s ar'' args' his' => hdefs1_cb dst m fn bargs exc ar3 s ar'' args' his')
        (hdefs_lt dst hdst_vt) h0

/-- Along a `blkBody` run that stays in the block (`left = none`), `NotStartRd` is preserved. -/
theorem blkRun_notStartRd {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {s0 s1 : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      Std.Usize × Option certcheck_mach.path_check.SrcOut}
    (h : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s0 s1)
    (hl0 : s0.2.2.2.2 = none) (hl1 : s1.2.2.2.2 = none)
    (hne_res : ∀ bar ∈ s0.2.1.bars.val,
      bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf s0.2.1).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd s0.2.1 v) : NotStartRd s1.2.1 v := by
  induction h with
  | refl => exact h0
  | @tail mid fin hpre hstep ih =>
    rcases mid with ⟨arM, psM, wM, kM, lM⟩
    rcases fin with ⟨arF, psF, wF, kF, lF⟩
    dsimp only at hl1 ⊢
    obtain ⟨_, hlm, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, heq⟩ :=
      blk_cont hstep
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    have hr := row_left_none (by rwa [hl1] at hleft)
    subst hr
    have hnt : takes = false := by
      cases takes
      · rfl
      · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    subst hnt
    obtain ⟨hlM, hbM⟩ := blkRun_envOf_len_bars hpre hl0 hlm (fun bar hbm => (hne_res bar hbm).1)
    exact src_row_next_notStartRd hrow
      (fun bar hbm => (hne_res bar (by rw [← hbM]; exact List.mem_of_getElem? hbm)).2)
      hdefs1_cb hres_ne (fun d hd => by rw [hlM]; exact hdefs_lt d hd) hdefs_vt
      hdefs_ne hintern_ne (ih hlm)

/-- `Cleared ps1 ps2` preserves `NotStartRd`: any lane still readable kept both its
readability and its `envOf` slot. -/
theorem notStartRd_of_cleared {ps1 ps2 : certcheck_mach.path_check.P}
    (hcl : BeamcProofs.SsaSym.Ext.Cleared ps1 ps2) {v : Nat}
    (h0 : NotStartRd ps1 v) : NotStartRd ps2 v := by
  by_cases hr : ps2.readable.val[v]? = some true
  · obtain ⟨hr1, he⟩ := hcl.2.2.1 v hr
    rcases h0 with hnr | ⟨w, hw, hne⟩
    · exact (hnr hr1).elim
    · exact .inr ⟨w, he.trans hw, hne⟩
  · exact .inl hr

/-- Any `src_row` returning a non-`Bad` `Left` outcome (with `takes = true`) preserves
`NotStartRd`. -/
theorem notStartRd_of_src_row_taken {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w'))
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  obtain ⟨blk, ins, uses, args, ar1, -, -, -, -, -, -, -, s3, ar2, -, -, tk, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  rcases tk with ⟨-, vi, i1, d, ps1, -, hnd, -, -, -, dv, -, rfl⟩ |
    ⟨-, -, key, r, ar3, ps1, w1, ps2, -, hpb, -, -, -, hex, hcl⟩ |
    ⟨-, -, key, r, ar3, ps1, w1, -, hpb, -, -, hbo⟩
  · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hnd_eq] using h0
  · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
    obtain ⟨_, hp2⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
    have h2 : NotStartRd ps2 v := by
      simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp2, hp1] using h0
    exact notStartRd_of_cleared hcl h2
  · obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
    have h1 : NotStartRd ps1 v := by
      simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp1] using h0
    unfold certcheck_mach.path_check.prim_bo_row at hbo
    obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
    split at hbo
    · simp at hbo
    · obtain ⟨⟨_, _⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      obtain ⟨⟨_, ar4⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      change (if ar4.overflow = true then _ else _) = _ at hbo
      split at hbo
      · simp at hbo
      · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        obtain ⟨_, hp2⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
        have h2 : NotStartRd ps2 v := by
          simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp2] using h1
        cases o with
        | none => simp at hbo
        | some x =>
          obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          split at hbo
          · obtain ⟨⟨_, ar5, _⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            change (if ar5.overflow = true then _ else _) = _ at hbo
            split at hbo
            · simp at hbo
            · split at hbo
              · obtain ⟨_, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                obtain ⟨b1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                rw [ite_eq_iff] at hbo
                rcases hbo with ⟨_, hbo⟩ | ⟨_, hbo⟩
                · obtain ⟨ps3, hcd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                  have e := Result.ok_injective hbo
                  simp only [Prod.mk.injEq] at e
                  rw [← e.2.2.1]; exact clear_defs_notStartRd hcd h2
                · ok_inj hbo; simp at hbo
              · simp at hbo
          · simp at hbo

/-- Any `src_block` returning a non-`Bad` result preserves `(envOf ps).length` and `ps.bars`. -/
theorem src_block_envOf_len_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut} {more : Bool}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar', ps', w'))
    (nb : ∀ x, o ≠ .Bad x)
    (hne_res : ∀ bar ∈ ps.bars.val, bar.results.val ≠ []) :
    (BeamcProofs.SsaSym.Ext.envOf ps').length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
    ps'.bars = ps.bars := by
  obtain ⟨b, ps2, body, tail⟩ := src_block_spec h nb
  obtain ⟨_, _, sb, _, _, _, ps1, _, _, _, -, -, hsb, -, -, chain, -, hmid⟩ := body
  have hps2 : (BeamcProofs.SsaSym.Ext.envOf ps2).length = (BeamcProofs.SsaSym.Ext.envOf ps).length ∧
      ps2.bars = ps.bars := by
    rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, _, ⟨i2, -, hterm⟩, -, rfl⟩
    · rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, hpre, hlast⟩
      · simp only [Prod.mk.injEq] at e
        rw [e.2.1]; exact ⟨rfl, rfl⟩
      · rcases mid with ⟨arM, psM, wM, kM, lM⟩
        obtain ⟨_, hlm, takes, r, _, _, _, _, _, _, -, hrow, hleft, -, -, heq⟩ :=
          blk_cont hlast
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        obtain ⟨hlM, hbM⟩ := blkRun_envOf_len_bars hpre rfl hlm hne_res
        have hleft' : certcheck_mach.path_check.row_left r = ok (some o) := by
          rwa [hl] at hleft
        cases takes
        · cases r with
          | Next => simp [certcheck_mach.path_check.row_left] at hleft'
          | Bad e =>
            simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
            exact absurd hleft'.symm (nb _)
          | Left t a => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
        · cases r with
          | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
          | Bad e =>
            simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
            exact absurd hleft'.symm (nb _)
          | Left t a =>
            obtain ⟨hlX, hbX⟩ := src_row_taken_envOf_len_bars hrow
            exact ⟨hlX.trans hlM, hbX.trans hbM⟩
    · obtain ⟨hl1, hb1⟩ := blkRun_envOf_len_bars chain rfl hl hne_res
      rcases tail with ⟨t, a, ho_eq, _⟩ | ⟨hxr, -, rfl⟩
      · rw [ho_eq] at hterm
        obtain ⟨hl3, hb3⟩ := src_term_edge_envOf_len_bars hsb hterm
        exact ⟨hl3.trans hl1, hb3.trans hb1⟩
      · rcases hxr with ⟨t, ho_eq⟩ | ⟨c, r, ho_eq⟩
        · rw [ho_eq] at hterm
          by_cases hlt : BeamcProofs.SsaSym.Ext.LeftTerm sb.term
          · obtain ⟨_, _, _, _, _, _, hpb, -, -, -⟩ := BeamcProofs.SsaSym.Ext.src_term_left hterm hsb hlt
            obtain ⟨_, _, hp_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            exact ⟨by rw [show ps3.env = ps1.env by rw [hp_eq]]; exact hl1,
              by rw [show ps3.bars = ps1.bars by rw [hp_eq]]; exact hb1⟩
          · obtain ⟨_, _, -, -, -, -, -, hps_eq, -⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb hlt
            exact ⟨by rw [hps_eq]; exact hl1, by rw [hps_eq]; exact hb1⟩
        · rw [ho_eq] at hterm
          obtain ⟨_, _, _, -, -, -, -, -, -, hps_eq⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb
          exact ⟨by rw [hps_eq]; exact hl1, by rw [hps_eq]; exact hb1⟩
  rcases tail with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
  · obtain ⟨_, _, -, -, -, hrest, hlen_bp, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec hbp
    exact ⟨hlen_bp.trans hps2.1, (congrArg (fun x => x.2.2.2.2.1) hrest).trans hps2.2⟩
  · exact hps2
  · exact hps2

/-- Along a `walkBody` run whose final state is not `Bad`, `(envOf ps).length` and `ps.bars` are
preserved. -/
theorem walkRun_envOf_len_bars {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {x0 xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hne_res : ∀ bar ∈ x0.2.1.bars.val, bar.results.val ≠ []) :
    (BeamcProofs.SsaSym.Ext.envOf xe.2.1).length = (BeamcProofs.SsaSym.Ext.envOf x0.2.1).length ∧
    xe.2.1.bars = x0.2.1.bars := by
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ =>
      (∀ bar ∈ a.2.1.bars.val, bar.results.val ≠ []) →
      (BeamcProofs.SsaSym.Ext.envOf xe.2.1).length = (BeamcProofs.SsaSym.Ext.envOf a.2.1).length ∧
      xe.2.1.bars = a.2.1.bars) ch ?_ ?_ hne_res
  · intro _; exact ⟨rfl, rfl⟩
  · intro a b hstep rest ih hne_a
    rcases a with ⟨arA, psA, wA, outA, biA, gA⟩
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hstep
    have hnb_o : ∀ e, o ≠ .Bad e := step_nb hstep rest nb
    obtain ⟨hl1, hb1⟩ := src_block_envOf_len_bars hblk hnb_o hne_a
    obtain ⟨hl2, hb2⟩ := ih (fun bar hbm => hne_a bar (by rw [← hb1]; exact hbm))
    exact ⟨hl2.trans hl1, hb2.trans hb1⟩

/-- Any `src_block` returning a non-`Bad` result preserves `NotStartRd` (for `o = Edge` with
`more = true` or `more = false`, `o = Exit`, and `o = Raise`). -/
theorem src_block_notStartRd {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut} {more : Bool}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar', ps', w'))
    (nb : ∀ x, o ≠ .Bad x)
    (hne_res : ∀ bar ∈ ps.bars.val,
      bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    (hbp_ne : ∀ ar1 f px ps1 bu i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 bu i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ∀ x ∈ a.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd ps v) : NotStartRd ps' v := by
  obtain ⟨b, ps2, body, tail⟩ := src_block_spec h nb
  obtain ⟨_, arm, sb, fr, nfail, ar1, ps1, w1, left, k1, -, -, hsb, hfr, -, chain, -, hmid⟩ := body
  have hps2 : NotStartRd ps2 v := by
    rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, rfl⟩
    · rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, hpre, hlast⟩
      · simp only [Prod.mk.injEq] at e
        rw [e.2.1]; exact h0
      · rcases mid with ⟨arM, psM, wM, kM, lM⟩
        obtain ⟨_, hlm, takes, r, arX, psX, wX, leftX, stX, kX, htakes, hrow, hleft, -, hkX, heq⟩ :=
          blk_cont hlast
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        have hmid0 : NotStartRd psM v :=
          blkRun_notStartRd hpre rfl hlm hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne h0
        have hleft' : certcheck_mach.path_check.row_left r = ok (some o) := by
          rwa [hl] at hleft
        cases takes
        · cases r with
          | Next => simp [certcheck_mach.path_check.row_left] at hleft'
          | Bad e =>
            simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
            exact absurd hleft'.symm (nb _)
          | Left t a =>
            exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
        · cases r with
          | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
          | Bad e =>
            simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
            exact absurd hleft'.symm (nb _)
          | Left t a =>
            simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf] using notStartRd_of_src_row_taken hrow hmid0
    · have hps1 : NotStartRd ps1 v :=
        blkRun_notStartRd chain rfl hl hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne h0
      rcases tail with ⟨t, a, ho_eq, _⟩ | ⟨hxr, -, rfl⟩
      · rw [ho_eq] at hterm
        rcases (BeamcProofs.SsaSym.Ext.src_term_edge hterm hsb).2 with hj | hs | ⟨args, htd⟩
        · simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf] using
            src_term_edge_notStartRd hsb (.inl hj) hterm hps1
        · simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf] using
            src_term_edge_notStartRd hsb (.inr hs) hterm hps1
        · -- Self tail call (`TailCallDirect f.id args`): `src_term` returns `ps3 = ps1`.
          unfold certcheck_mach.path_check.src_term at hterm
          obtain ⟨sb', hsb', hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
          obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
          have heq : f.blocks.val[b.val]'lt = sb :=
            Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hsb)
          obtain ⟨_, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
          obtain ⟨⟨_, arS⟩, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
          cases hov : arS.overflow
          case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov hterm) (fun e => by cases Result.ok_injective e)
          replace hterm := BeamcProofs.SsaSym.Ext.iteB_f hov hterm
          have hn : (f.blocks.val[b.val]'lt).term = .TailCallDirect f.id args := by rw [heq, htd]
          rw [hn] at hterm; dsimp only at hterm
          obtain ⟨b1, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
          cases hb1 : b1
          case true =>
            have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 hterm)
            simp at e
          replace hterm := BeamcProofs.SsaSym.Ext.iteB_f hb1 hterm
          obtain ⟨ts, hts, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
          simp only [ssa_sym.ssa.term_sym] at hts
          obtain ⟨vts, -, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
          ok_inj hts; subst hts; dsimp only at hterm
          split at hterm
          · have e := Result.ok_injective hterm
            simp only [Prod.mk.injEq] at e
            cases e.1
          · obtain ⟨_, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
            have e := Result.ok_injective hterm
            simp only [Prod.mk.injEq] at e
            simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, e.2.2.1] using hps1
      · rcases hxr with ⟨t, ho_eq⟩ | ⟨c, r, ho_eq⟩
        · rw [ho_eq] at hterm
          by_cases hlt : BeamcProofs.SsaSym.Ext.LeftTerm sb.term
          · obtain ⟨_, _, _, _, _, _, hpb, -, -, -⟩ := BeamcProofs.SsaSym.Ext.src_term_left hterm hsb hlt
            obtain ⟨_, _, hp_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp_eq] using hps1
          · obtain ⟨_, _, -, -, -, -, -, hps_eq, -⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb hlt
            simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hps_eq] using hps1
        · rw [ho_eq] at hterm
          obtain ⟨_, _, _, -, -, -, -, -, -, hps_eq⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb
          simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hps_eq] using hps1
  rcases tail with ⟨t, a, rfl, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
  · exact bind_params_notStartRd hbp
      (fun x hx => by
        rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨_, -, ps3, st3, ⟨i2, -, hterm⟩, -, rfl⟩
        · rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, -, hlast⟩
          · simp only [Prod.mk.injEq] at e; rw [e.2.2.2.2] at hl; simp at hl
          · rcases mid with ⟨arM, psM, wM, kM, lM⟩
            obtain ⟨_, -, takes, r, _, _, _, _, _, _, -, hrow, hleft, -, -, heq⟩ := blk_cont hlast
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
            have hleft' : certcheck_mach.path_check.row_left r = ok (some (.Edge t a)) := by
              rwa [hl] at hleft
            cases takes
            · cases r with
              | Next => simp [certcheck_mach.path_check.row_left] at hleft'
              | Bad e => simp [certcheck_mach.path_check.row_left] at hleft'
              | Left t' a' => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
            · cases r with
              | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
              | Bad e => simp [certcheck_mach.path_check.row_left] at hleft'
              | Left t' a' =>
                simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq,
                  certcheck_mach.path_check.SrcOut.Edge.injEq] at hleft'
                obtain ⟨_, rfl⟩ := hleft'
                obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, -, ha_empty⟩ :=
                  BeamcProofs.SsaSym.Ext.src_row_taken hrow
                simp [BeamcProofs.Ssa.deref_val, ha_empty] at hx
        · exact hbp_ne ar1 f px ps1 b i2 w1 t a ar' ps3 w' hterm x (by simpa [BeamcProofs.Ssa.deref_val] using hx))
      hps2
  · exact hps2
  · exact hps2

/-- Along a `walkBody` run whose final state is not `Bad`, `NotStartRd` is preserved. -/
theorem walkRun_notStartRd {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {x0 xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hne_res : ∀ bar ∈ x0.2.1.bars.val,
      bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf x0.2.1).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    (hbp_ne : ∀ ar1 f px ps1 bu i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 bu i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ∀ x ∈ a.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd x0.2.1 v) : NotStartRd xe.2.1 v := by
  revert hdefs_lt hne_res h0
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ =>
      (∀ bar ∈ a.2.1.bars.val,
        bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE) →
      (∀ d : BeamcCore.Opt.ssa.ValId,
        d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf a.2.1).length) →
      NotStartRd a.2.1 v →
      NotStartRd xe.2.1 v) ch ?_ ?_
  · intro _ _ h; exact h
  · intro a b hstep rest ih hne_a hlt_a h0a
    rcases a with ⟨arA, psA, wA, outA, biA, gA⟩
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hstep
    have hnb_o : ∀ e, o ≠ .Bad e := step_nb hstep rest nb
    have h1 := src_block_notStartRd hblk hnb_o hne_a hdefs1_cb hres_ne hlt_a hdefs_vt hdefs_ne hintern_ne hbp_ne h0a
    obtain ⟨hl1, hb1⟩ := src_block_envOf_len_bars hblk hnb_o (fun bar hbm => (hne_a bar hbm).1)
    exact ih
      (fun bar hbm => hne_a bar (by rw [← hb1]; exact hbm))
      (fun d hd => by rw [hl1]; exact hlt_a d hd)
      h1

/-- Along any deterministic `ContStep body` run, if `s0 ->* s1` and `s0 ->* s2` with `s2` unable
to take another `ContStep`, then `s1 ->* s2`. -/
private theorem contStep_subchain {α β : Type} {body : α → Result (ControlFlow α β)}
    {s0 s1 s2 : α}
    (h1 : Relation.ReflTransGen (ContStep body) s0 s1)
    (h2 : Relation.ReflTransGen (ContStep body) s0 s2)
    (hstop : ∀ x, ¬ ContStep body s2 x) :
    Relation.ReflTransGen (ContStep body) s1 s2 := by
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ => Relation.ReflTransGen (ContStep body) a s2 →
      Relation.ReflTransGen (ContStep body) s1 s2) h1 ?_ ?_ h2
  · intro h; exact h
  · intro a b hab _ ih h2a
    rcases Relation.ReflTransGen.cases_head h2a with rfl | ⟨c, hac, rest2⟩
    · exact (hstop b hab).elim
    · have : b = c := ControlFlow.cont.inj (Result.ok_injective (hab.symm.trans hac))
      subst this
      exact ih rest2

/-- From any `SrcRows` position inside a block (or at the start of a block), `NotStartRd` is
preserved to the end of `src_walk` (`xe`). -/
theorem srcRows_notStartRd_to_end {X : CutCtx World} {pi : Std.Usize} {b0 b k : Nat}
    {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {xe : WSt} {ye}
    (sy : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [])
    (chE : Relation.ReflTransGen
      (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, certcheck_mach.path_check.SrcOut.Bad certcheck.CC_END, 0#usize, true) xe)
    (last : walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] xe = ok (ControlFlow.done ye))
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hne_res : ∀ bar ∈ psS.bars.val,
      bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 X.f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 X.f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < X.f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf psS).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 X.f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < X.f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 X.f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    (hbp_ne : ∀ ar1 f px ps1 bu i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 bu i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ∀ x ∈ a.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    {v : Nat} (h0 : NotStartRd psS v) : NotStartRd xe.2.1 v := by
  obtain ⟨_, _, ⟨he, -⟩ | ⟨arB, psB, wB, out, bi, h1, hbk, h⟩⟩ := sy
  · exact absurd he hne
  have hrest := rtg_to_last h1 chE last
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, rows, rfl⟩
  · exact walkRun_notStartRd hrest nb hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne hbp_ne h0
  · rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨y, hs, rest⟩
    · exfalso
      obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp hbk
      have hlt_bi : bi.val < X.cert.cut.paths.val[pi.val].f_blocks.val.length :=
        (List.getElem?_eq_some_iff.mp ha).1
      unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at last
      dsimp only at last
      rw [if_pos rfl, if_pos (by scalar_tac)] at last
      obtain ⟨⟨⟨_, _⟩, _, _, _⟩, -, last⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
      obtain ⟨_, -, last⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
      cases Result.ok_injective last
    have hnb_o : ∀ e, y.2.2.2.1 ≠ .Bad e := step_nb hs rest nb
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    obtain ⟨b', ps2, body, tail⟩ := src_block_spec hblk hnb_o
    obtain ⟨hbi, arm', sb', fr', nfail, arR, psR, wR, left, k1, hb', harm', hsb', hfr', -, chain, hstop, hmid⟩ := body
    have hbeq : b' = bu := by
      obtain ⟨a, ha, hbv⟩ := Option.map_eq_some_iff.mp hbk
      rw [List.getElem?_eq_getElem hbi] at ha
      cases ha
      apply UScalar.eq_of_val_eq
      rw [hb', hbu, ← hbv]
    subst bu
    rw [← hbu] at hsb
    have hsb_eq : sb' = sb := Option.some.inj (hsb'.symm.trans hsb)
    subst sb
    have harm_eq : arm' = arm := Option.some.inj (harm'.symm.trans harm)
    subst arm
    have hfr_eq : fr' = fr := Result.ok_injective (hfr'.symm.trans hfr)
    subst fr
    have htail_rows := contStep_subchain rows chain (fun x hx => by
      obtain ⟨hklt, hln, -⟩ := blk_cont hx
      rcases hstop with hge | hne_l
      · exact absurd (_root_.lt_of_lt_of_le hklt hge) (lt_irrefl _)
      · exact hne_l hln)
    have hps2 : NotStartRd ps2 v := by
      rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, rfl⟩
      · rcases Relation.ReflTransGen.cases_tail htail_rows with e | ⟨mid, hpre, hlast⟩
        · simp only [Prod.mk.injEq] at e
          rw [e.2.1]; exact h0
        · rcases mid with ⟨arM, psM, wM, kM, lM⟩
          obtain ⟨_, hlm, takes, r, arX, psX, wX, leftX, stX, kX, -, hrow, hleft, -, -, heq⟩ :=
            blk_cont hlast
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
          have hmid0 : NotStartRd psM v :=
            blkRun_notStartRd hpre rfl hlm hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne h0
          have hleft' : certcheck_mach.path_check.row_left r = ok (some o) := by
            rwa [hl] at hleft
          cases takes
          · cases r with
            | Next => simp [certcheck_mach.path_check.row_left] at hleft'
            | Bad e =>
              simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
              exact absurd hleft'.symm (hnb_o _)
            | Left t a => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
          · cases r with
            | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
            | Bad e =>
              simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
              exact absurd hleft'.symm (hnb_o _)
            | Left t a =>
              simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf] using notStartRd_of_src_row_taken hrow hmid0
      · have hpsR : NotStartRd psR v :=
          blkRun_notStartRd htail_rows rfl hl hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne h0
        rcases tail with ⟨t, a, ho_eq, _⟩ | ⟨hxr, -, rfl⟩
        · rw [ho_eq] at hterm
          rcases (BeamcProofs.SsaSym.Ext.src_term_edge hterm hsb').2 with hj | hsw | ⟨args, htd⟩
          · simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf] using
              src_term_edge_notStartRd hsb' (.inl hj) hterm hpsR
          · simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf] using
              src_term_edge_notStartRd hsb' (.inr hsw) hterm hpsR
          · unfold certcheck_mach.path_check.src_term at hterm
            obtain ⟨sb'', hsb'', hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
            obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb''
            have heq : X.f.blocks.val[b'.val]'lt = sb' :=
              Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hsb')
            obtain ⟨_, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
            obtain ⟨⟨_, arS'⟩, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
            cases hov : arS'.overflow
            case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov hterm) (fun e => by cases Result.ok_injective e)
            replace hterm := BeamcProofs.SsaSym.Ext.iteB_f hov hterm
            have hn : (X.f.blocks.val[b'.val]'lt).term = .TailCallDirect X.f.id args := by rw [heq, htd]
            rw [hn] at hterm; dsimp only at hterm
            obtain ⟨b1, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
            cases hb1 : b1
            case true =>
              have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 hterm)
              simp at e
            replace hterm := BeamcProofs.SsaSym.Ext.iteB_f hb1 hterm
            obtain ⟨ts, hts, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
            simp only [ssa_sym.ssa.term_sym] at hts
            obtain ⟨vts, -, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
            ok_inj hts; subst hts; dsimp only at hterm
            split at hterm
            · have e := Result.ok_injective hterm; simp only [Prod.mk.injEq] at e; cases e.1
            · obtain ⟨_, -, hterm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hterm
              have e := Result.ok_injective hterm
              simp only [Prod.mk.injEq] at e
              simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, e.2.2.1] using hpsR
        · rcases hxr with ⟨t, ho_eq⟩ | ⟨c, r, ho_eq⟩
          · rw [ho_eq] at hterm
            by_cases hlt : BeamcProofs.SsaSym.Ext.LeftTerm sb'.term
            · obtain ⟨_, _, _, _, _, _, hpb, -, -, -⟩ := BeamcProofs.SsaSym.Ext.src_term_left hterm hsb' hlt
              obtain ⟨_, _, hp_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
              simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hp_eq] using hpsR
            · obtain ⟨_, _, -, -, -, -, -, hps_eq, -⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb' hlt
              simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hps_eq] using hpsR
          · rw [ho_eq] at hterm
            obtain ⟨_, _, _, -, -, -, -, -, -, hps_eq⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb'
            simpa [NotStartRd, BeamcProofs.SsaSym.Ext.envOf, hps_eq] using hpsR
    have hps1 : NotStartRd ps1 v := by
      rcases tail with ⟨t, a, rfl, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
      · exact bind_params_notStartRd hbp
          (fun x hx => by
            rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨_, -, ps3, st3, ⟨i2, -, hterm⟩, -, rfl⟩
            · rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, -, hlast⟩
              · simp only [Prod.mk.injEq] at e; rw [e.2.2.2.2] at hl; simp at hl
              · rcases mid with ⟨arM, psM, wM, kM, lM⟩
                obtain ⟨_, -, takes, r, _, _, _, _, _, _, -, hrow, hleft, -, -, heq⟩ := blk_cont hlast
                simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
                have hleft' : certcheck_mach.path_check.row_left r = ok (some (.Edge t a)) := by
                  rwa [hl] at hleft
                cases takes
                · cases r with
                  | Next => simp [certcheck_mach.path_check.row_left] at hleft'
                  | Bad e => simp [certcheck_mach.path_check.row_left] at hleft'
                  | Left t' a' => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
                · cases r with
                  | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
                  | Bad e => simp [certcheck_mach.path_check.row_left] at hleft'
                  | Left t' a' =>
                    simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq,
                      certcheck_mach.path_check.SrcOut.Edge.injEq] at hleft'
                    obtain ⟨_, rfl⟩ := hleft'
                    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, -, ha_empty⟩ :=
                      BeamcProofs.SsaSym.Ext.src_row_taken hrow
                    simp [BeamcProofs.Ssa.deref_val, ha_empty] at hx
            · exact hbp_ne arR X.f X.cert.paths.val[pi.val] psR b' i2 wR t a ar1 ps3 w1 hterm x
                (by simpa [BeamcProofs.Ssa.deref_val] using hx))
          hps2
      · exact hps2
      · exact hps2
    rcases Relation.ReflTransGen.cases_head rest with rfl | ⟨y2, hstep2, -⟩
    · exact hps1
    · have hmore_true : more = true := by
        obtain ⟨hg, -⟩ := walk_cont hstep2
        exact hg
      have hlb2 : (BeamcProofs.SsaSym.Ext.envOf ps2).length = (BeamcProofs.SsaSym.Ext.envOf psS).length ∧
          ps2.bars = psS.bars := by
        rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, rfl⟩
        · rcases Relation.ReflTransGen.cases_tail htail_rows with e | ⟨mid, hpre, hlast⟩
          · simp only [Prod.mk.injEq] at e
            rw [e.2.1]; exact ⟨rfl, rfl⟩
          · rcases mid with ⟨arM, psM, wM, kM, lM⟩
            obtain ⟨_, hlm, takes, r, arX, psX, wX, leftX, stX, kX, -, hrow, hleft, -, -, heq⟩ :=
              blk_cont hlast
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
            obtain ⟨hlM, hbM⟩ := blkRun_envOf_len_bars hpre rfl hlm (fun bar hbm => (hne_res bar hbm).1)
            have hleft' : certcheck_mach.path_check.row_left r = ok (some o) := by
              rwa [hl] at hleft
            cases takes
            · cases r with
              | Next => simp [certcheck_mach.path_check.row_left] at hleft'
              | Bad e =>
                simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
                exact absurd hleft'.symm (hnb_o _)
              | Left t a => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
            · cases r with
              | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
              | Bad e =>
                simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
                exact absurd hleft'.symm (hnb_o _)
              | Left t a =>
                obtain ⟨hlX, hbX⟩ := src_row_taken_envOf_len_bars hrow
                exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf] using hlX.trans hlM,
                  by simpa using hbX.trans hbM⟩
        · obtain ⟨hlR, hbR⟩ := blkRun_envOf_len_bars htail_rows rfl hl (fun bar hbm => (hne_res bar hbm).1)
          rcases tail with ⟨t, a, ho_eq, _⟩ | ⟨_, hmf, _⟩
          · rw [ho_eq] at hterm
            obtain ⟨hl3, hb3⟩ := src_term_edge_envOf_len_bars hsb' hterm
            exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf] using hl3.trans hlR,
              by simpa using hb3.trans hbR⟩
          · exact False.elim (Bool.false_ne_true (hmf.symm.trans hmore_true))
      have hlb1 : (BeamcProofs.SsaSym.Ext.envOf ps1).length = (BeamcProofs.SsaSym.Ext.envOf psS).length ∧
          ps1.bars = psS.bars := by
        rcases tail with ⟨t, a, rfl, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
        · obtain ⟨_, -, -, -, -, hkept, hl_bp, -, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec hbp
          have hba_bp : ps1.bars = ps2.bars := congrArg (fun x => x.2.2.2.2.1) hkept
          exact ⟨hl_bp.trans hlb2.1, hba_bp.trans hlb2.2⟩
        · exact hlb2
        · exact hlb2
      exact walkRun_notStartRd rest nb
        (fun bar hbm => hne_res bar (by rw [← hlb1.2]; exact hbm))
        hdefs1_cb hres_ne
        (fun d hd => by rw [hlb1.1]; exact hdefs_lt d hd)
        hdefs_vt hdefs_ne hintern_ne hbp_ne hps1

/-- `clear_defs` preserves `ps.src_projs`. -/
theorem clear_defs_src_projs {ps ps' : certcheck_mach.path_check.P}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    (h : certcheck_mach.path_check.clear_defs ps defs = ok ps') :
    ps'.src_projs = ps.src_projs := by
  unfold certcheck_mach.path_check.clear_defs certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : certcheck_mach.path_check.P × Std.Usize => x.1.src_projs = ps.src_projs)
    (fun y : certcheck_mach.path_check.P => y.src_projs = ps.src_projs)
    ?_ ?_ (ps, 0#usize) ps' rfl h
  · rintro ⟨p, d⟩ x' inv step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      rw [← e]; exact inv
    · cases Result.ok_injective step
  · rintro ⟨p, d⟩ y inv step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := ControlFlow.done.inj (Result.ok_injective step)
      rw [← e]; exact inv

/-- `bind_params` preserves `ps.src_projs`. -/
theorem bind_params_src_projs {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {t : Std.U32} {a : Aeneas.Std.Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f ps t a = ok (true, ps')) :
    ps'.src_projs = ps.src_projs := by
  unfold certcheck_mach.path_check.bind_params at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · ok_inj h; cases h.1
  · obtain ⟨ps1, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2]
    unfold certcheck_mach.path_check.bind_params_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : certcheck_mach.path_check.P × Std.Usize => x.1.src_projs = ps.src_projs)
      (fun y : certcheck_mach.path_check.P => y.src_projs = ps.src_projs)
      ?_ ?_ (ps, 0#usize) ps1 rfl hl
    · rintro ⟨p, q⟩ x' inv step
      unfold certcheck_mach.path_check.bind_params_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, q⟩ y inv step
      unfold certcheck_mach.path_check.bind_params_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv

/-- `prim_bo_row` returning `Next` (with `takes = false`) preserves `ps.src_projs`. -/
theorem prim_bo_row_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler : Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  have hloop : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
      certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      p1.src_projs = p0.src_projs := by
    intro p0 p1 d0 hl
    unfold certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : certcheck_mach.path_check.P × Std.Usize => x.1.src_projs = p0.src_projs)
      (fun y : certcheck_mach.path_check.P => y.src_projs = p0.src_projs)
      ?_ ?_ (p0, d0) p1 rfl hl
    · rintro ⟨p, d⟩ x' inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · simp at h
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have hs1 : ps1.src_projs = ps.src_projs := by rw [hp1]
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨_, ar3, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Result.ok_injective h
              simp only [Prod.mk.injEq] at e
              rw [← e.2.2.1, hloop _ _ _ hl, hs1]
            · simp at h
        · simp at h

/-- `prim_bo_row` returning `Left` (with `takes = true`) preserves `ps.src_projs`. -/
theorem prim_bo_row_taken_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler t : Std.U32} {a : alloc.vec.Vec Std.U32}
    {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler true work =
      ok (.Left t a, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · simp at h
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have hs1 : ps1.src_projs = ps.src_projs := by rw [hp1]
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨_, ar3, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · obtain ⟨ps2, hcd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h
                simp only [Prod.mk.injEq] at e
                rw [← e.2.2.1, clear_defs_src_projs hcd, hs1]
              · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
            · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
        · simp at h

/-- `join_row` returning `true` preserves `ps.src_projs`. -/
theorem join_row_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)} {res : Bool}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (res, ar', ps', saved')) :
    ps'.src_projs = ps.src_projs := by
  have ok_eq : ∀ {b1 : Bool} {a1 : BeamcCore.Opt.ssa_sym.sym.Arena},
      ok (b1, a1, ps, saved) = ok (res, ar', ps', saved') → ps'.src_projs = ps.src_projs := fun e => by
    have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.2.1]
  unfold certcheck_mach.path_check.join_row at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hov1 : ar1.overflow
  case true => exact ok_eq (BeamcProofs.SsaSym.Ext.iteB_t hov1 h)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
  obtain ⟨b0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b0
  case true => exact ok_eq (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b1
  case true => exact ok_eq (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
  obtain ⟨⟨s3, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hov2 : ar2.overflow
  case true => exact ok_eq (BeamcProofs.SsaSym.Ext.iteB_t hov2 h)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  cases hk : s3.kind <;> rw [hk] at h <;> dsimp only at h
  case Pure =>
    split at h
    · exact ok_eq h
    · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if _ = _ then _ else _) = _ at h
      split at h
      · exact ok_eq h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · exact ok_eq h
        · split at h
          · exact ok_eq h
          · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
  all_goals exact ok_eq h

/-- `join_cond` returning a non-`NONE` node preserves `ps.src_projs`. -/
theorem join_cond_src_projs {ar arJ : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps psJ : certcheck_mach.path_check.P} {b : Std.Usize}
    {edges : Aeneas.Std.Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)} {c2 : Std.U32}
    (h : certcheck_mach.path_check.join_cond ar f ps b edges = ok (c2, arJ, psJ))
    (hc : c2 ≠ ssa_sym.sym.NONE) :
    psJ.src_projs = ps.src_projs := by
  obtain ⟨t, ar1, ps1, saved, uses, ops, hl0, -, -, -, hl1⟩ :=
    BeamcProofs.SsaSym.Ext.join_cond_some h hc
  have h0 : ps1.src_projs = ps.src_projs := by
    unfold certcheck_mach.path_check.join_cond_loop0 at hl0
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.1.src_projs = ps.src_projs)
      (fun y => y.2.1.src_projs = ps.src_projs) ?_ ?_ _ _ rfl hl0
    · rintro ⟨a0, p0, sv0, j0, ok0⟩ x' inv step
      unfold certcheck_mach.path_check.join_cond_loop0.body at step; dsimp only at step
      obtain ⟨sb, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      split at step
      · split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨b1, a1, p1, sv1⟩, hjr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases b1 with
          | true =>
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have e := ControlFlow.cont.inj (Result.ok_injective step)
            rw [← e]; dsimp only
            rw [join_row_src_projs hjr]; exact inv
          | false =>
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have e := ControlFlow.cont.inj (Result.ok_injective step)
            rw [← e]; dsimp only
            rw [join_row_src_projs hjr]; exact inv
        · cases Result.ok_injective step
      · cases Result.ok_injective step
    · rintro ⟨a0, p0, sv0, j0, ok0⟩ y inv step
      unfold certcheck_mach.path_check.join_cond_loop0.body at step; dsimp only at step
      obtain ⟨sb, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      split at step
      · split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨b1, a1, p1, sv1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases b1
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
        · have e := ControlFlow.done.inj (Result.ok_injective step)
          rw [← e]; exact inv
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  have h1 : psJ.src_projs = ps1.src_projs := by
    unfold certcheck_mach.path_check.join_cond_loop1 at hl1
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.1.src_projs = ps1.src_projs)
      (fun y => y.src_projs = ps1.src_projs) ?_ ?_ _ _ rfl hl1
    · rintro ⟨p0, q0⟩ x' inv step
      unfold certcheck_mach.path_check.join_cond_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; exact inv
      · cases Result.ok_injective step
    · rintro ⟨p0, q0⟩ y inv step
      unfold certcheck_mach.path_check.join_cond_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  exact h1.trans h0

/-- `switch_is_tuple` preserves `ps.src_projs`. -/
private theorem switch_is_tuple_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ta : Bool} {b : Std.U8} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (b, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
  replace h := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  cases o with
  | none =>
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
  | some d =>
    obtain ⟨⟨jj, ar2, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases jj
    · obtain ⟨⟨jj1, ar3, w2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases jj1
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]

/-- `src_switch` returning `Edge` preserves `ps.src_projs`. -/
theorem src_switch_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {val : BeamcCore.Opt.ssa.ValId}
    {kind : BeamcCore.Opt.ssa.SwitchKind} {cs : Aeneas.Std.Slice BeamcCore.Opt.ssa.SwitchCase}
    {dflt : BeamcCore.Opt.ssa.BlockId} {dargs : Aeneas.Std.Slice BeamcCore.Opt.ssa.ValId}
    {arm : Std.U32} {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cs dflt dargs arm w =
      ok (.Edge t a, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  have hloop : ∀ (v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node) (v2 : alloc.vec.Vec Std.U32)
      (i : Std.U32) (b : Bool) (ps1 : certcheck_mach.path_check.P) (w1 : Std.U64)
      (ta : Bool) (a0 : Std.Usize) (v : Std.U32) (ok1 : Bool) (last j0 : Std.Usize)
      (v1' : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node) (v2' : alloc.vec.Vec Std.U32)
      (i' : Std.U32) (b' : Bool) (ps2 : certcheck_mach.path_check.P) (w2 : Std.U64) (ok2 : Bool),
      certcheck_mach.path_check.src_switch_loop v1 v2 i b px ps1 cs w1 ta a0 v ok1 last j0 =
        ok (v1', v2', i', b', ps2, w2, ok2) →
      ps2.src_projs = ps1.src_projs := by
    intro v1 v2 i b ps1 w1 ta a0 v ok1 last j0 v1' v2' i' b' ps2 w2 ok2 hl
    unfold certcheck_mach.path_check.src_switch_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.2.2.2.1.src_projs = ps1.src_projs)
      (fun y => y.2.2.2.2.1.src_projs = ps1.src_projs) ?_ ?_ _ _ rfl hl
    · rintro ⟨nv, tv, fv, ov, p0, ww, okk, jj⟩ x' inv step
      unfold certcheck_mach.path_check.src_switch_loop.body at step; dsimp only at step
      split at step
      · split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨cond, ar0⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨ar1, psA, wA, okA⟩, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have e := ControlFlow.cont.inj (Result.ok_injective step)
          rw [← e]; dsimp only
          have hpA : psA.src_projs = p0.src_projs := by
            split at hbr
            · have e' := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
            · obtain ⟨⟨o, psB⟩, hnd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
              obtain ⟨_, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
              cases o with
              | none =>
                have e' := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
              | some d =>
                obtain ⟨⟨b1, ar2, w2⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                change (if b1 = true then _ else _) = _ at hbr
                split at hbr
                · obtain ⟨_, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                  have e' := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
                · obtain ⟨⟨_, _, _⟩, -, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
                  have e' := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
          exact hpA.trans inv
        · cases Result.ok_injective step
      · cases Result.ok_injective step
    · rintro ⟨nv, tv, fv, ov, p0, ww, okk, jj⟩ y inv step
      unfold certcheck_mach.path_check.src_switch_loop.body at step; dsimp only at step
      split at step
      · split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · have e := ControlFlow.done.inj (Result.ok_injective step)
          rw [← e]; exact inv
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.src_switch at h
  obtain ⟨ta, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨vi, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hvi : vi ≥ alloc.vec.Vec.len f.val_types
  · have := BeamcProofs.SsaSym.Ext.iteP_t hvi h
    have e := Result.ok_injective this; simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteP_f hvi h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b0
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
  obtain ⟨a0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases ha0 : a0 > Slice.len cs
  · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_t ha0 h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteP_f ha0 h
  obtain ⟨⟨v0, ar0⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hov0 : ar0.overflow
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov0 h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov0 h
  by_cases hv0 : v0 = ssa_sym.sym.NONE
  · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_t hv0 h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteP_f hv0 h
  obtain ⟨⟨tup, ar2, ps1, w1⟩, hsw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hs1 := switch_is_tuple_src_projs hsw
  cases hov2 : ar2.overflow
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov2 h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  by_cases htup : tup = 2#u8
  · replace h := BeamcProofs.SsaSym.Ext.iteP_t htup h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    · obtain ⟨⟨_, ar3⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases hov3 : ar3.overflow
      case true =>
        have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov3 h)
        simp only [Prod.mk.injEq] at e; cases e.1
      replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
      obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1
      case true =>
        have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
        simp only [Prod.mk.injEq] at e; cases e.1
      replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      rw [← e.2.2.1, hs1]
  · replace h := BeamcProofs.SsaSym.Ext.iteP_f htup h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _, _, b1, ps2, _, ok1⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hs2 := (hloop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl).trans hs1
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    cases ok1
    case false =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, ar3⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov3 : ar3.overflow
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov3 h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b2
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1, hs2]

/-- `src_term` returning `Edge` preserves `ps.src_projs`. -/
theorem src_term_edge_src_projs {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {bu : Std.Usize} {arm : Std.U32} {w w1 : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk)
    (h : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1)) :
    ps1.src_projs = ps.src_projs := by
  rcases (BeamcProofs.SsaSym.Ext.src_term_edge h hb).2 with hj | hs | ⟨args, htd⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, _, -, -, -, hcase⟩ :=
      BeamcProofs.SsaSym.Ext.src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, _, _, hnd, -, -, _, -, hps⟩ |
      ⟨-, -, _, _, _, _, hnd, -, -, hbj, -⟩
    · rfl
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      rw [hps, hnd_eq]
    · obtain ⟨_, hnd_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      obtain ⟨c2, _, _, hjc, hc2, -⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
      rw [join_cond_src_projs hjc hc2, hnd_eq]
  · obtain ⟨val, kind, cs, df, da, htm⟩ := hs
    unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    have hn : (f.blocks.val[bu.val]'lt).term = .Switch val kind cs df da := by rw [heq, htm]
    rw [hn] at h; dsimp only at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    exact src_switch_src_projs h
  · unfold certcheck_mach.path_check.src_term at h
    obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have heq : f.blocks.val[bu.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, arS⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov : arS.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
    have hn : (f.blocks.val[bu.val]'lt).term = .TailCallDirect f.id args := by rw [heq, htd]
    rw [hn] at h; dsimp only at h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1 : b1
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb1 h)
      simp at e
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    obtain ⟨ts, hts, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    simp only [ssa_sym.ssa.term_sym] at hts
    obtain ⟨vts, -, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
    ok_inj hts; subst hts; dsimp only at h
    split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]

/-- `srcTail` returning `Next` preserves `ps.src_projs`. -/
theorem srcTail_next_src_projs {ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : alloc.vec.Vec Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  have hloop0 : ∀ (p0 p1 : certcheck_mach.path_check.P) (defs : alloc.vec.Vec (BeamcCore.Opt.ssa.ValId × Std.U32))
      (r : alloc.vec.Vec Std.U32) (j0 : Std.Usize),
      certcheck_mach.path_check.src_row_loop0 p0 defs r j0 = ok p1 → p1.src_projs = p0.src_projs := by
    intro p0 p1 defs r j0 hl
    unfold certcheck_mach.path_check.src_row_loop0 at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.1.src_projs = p0.src_projs)
      (fun y => y.src_projs = p0.src_projs) ?_ ?_ _ _ rfl hl
    · rintro ⟨p, j⟩ x' inv step
      unfold certcheck_mach.path_check.src_row_loop0.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, j⟩ y inv step
      unfold certcheck_mach.path_check.src_row_loop0.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  have hloop1 : ∀ (p0 p1 : certcheck_mach.path_check.P) (defs : alloc.vec.Vec (BeamcCore.Opt.ssa.ValId × Std.U32))
      (r : alloc.vec.Vec Std.U32) (j0 : Std.Usize),
      certcheck_mach.path_check.src_row_loop1 p0 defs r j0 = ok p1 → p1.src_projs = p0.src_projs := by
    intro p0 p1 defs r j0 hl
    unfold certcheck_mach.path_check.src_row_loop1 at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.1.src_projs = p0.src_projs)
      (fun y => y.src_projs = p0.src_projs) ?_ ?_ _ _ rfl hl
    · rintro ⟨p, j⟩ x' inv step
      unfold certcheck_mach.path_check.src_row_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, j⟩ y inv step
      unfold certcheck_mach.path_check.src_row_loop1.body at step; dsimp only at step
      split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        rw [← e]; exact inv
  unfold certcheck_mach.path_check.srcTail at h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b2
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
  obtain ⟨⟨s3, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hov : ar2.overflow
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov h
  obtain ⟨k1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases k1 with
      | Pure =>
        dsimp only at h
        split at h
        · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
        · split at h
          · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
          · obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases b3
            case true =>
              replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
              obtain ⟨b4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              cases b4
              case false =>
                have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
                simp only [Prod.mk.injEq] at e; cases e.1
              replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
              split at h
              · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
              · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                split at h
                · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
                · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  split at h
                  · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
                  · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
            case false =>
              replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
              obtain ⟨⟨vi, i1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              by_cases hi1 : i1 = ssa_sym.sym.NONE
              · replace h := BeamcProofs.SsaSym.Ext.iteP_t hi1 h
                have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
              · replace h := BeamcProofs.SsaSym.Ext.iteP_f hi1 h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
      | Fallible =>
        dsimp only at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
            cases o with
            | none => simp at h
            | some d =>
              obtain ⟨⟨_, ar3, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              change (if ar3.overflow = true then _ else _) = _ at h
              split at h
              · simp at h
              · split at h
                · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                  rw [← e.2.2.1]; dsimp only; rw [hp1]
                · simp at h
      | Raising =>
        dsimp only at h
        obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b3
        case false =>
          have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
          simp only [Prod.mk.injEq] at e; cases e.1
        replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b4
        case true =>
          have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
          simp only [Prod.mk.injEq] at e; cases e.1
        replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
        obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases o with
        | none =>
          have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
        | some x =>
          obtain ⟨⟨paired, ar3, ps1, _⟩, hpb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hov3 : ar3.overflow
          case true =>
            have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov3 h)
            simp only [Prod.mk.injEq] at e; cases e.1
          replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
          cases paired with
          | none =>
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
          | some r =>
            obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            obtain ⟨b5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases b5
            case true =>
              replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
              rw [prim_bo_row_src_projs h, hp1]
            case false =>
              replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
              split at h
              · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
              · obtain ⟨b6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                cases b6
                case false =>
                  have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
                  simp only [Prod.mk.injEq] at e; cases e.1
                replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
                obtain ⟨⟨ex, _, ps2, _⟩, hex, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                by_cases hex1 : ex = certcheck_mach.path_check.EXC_RAISED
                · replace h := BeamcProofs.SsaSym.Ext.iteP_t hex1 h
                  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
                · replace h := BeamcProofs.SsaSym.Ext.iteP_f hex1 h
                  cases hex2 : (ex != opt_verify.VALID)
                  case true =>
                    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hex2 h)
                    simp only [Prod.mk.injEq] at e; cases e.1
                  case false =>
                    replace h := BeamcProofs.SsaSym.Ext.iteB_f hex2 h
                    obtain ⟨ps3, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                    have hps2 : ps2.src_projs = ps1.src_projs := by
                      obtain ⟨_, hq⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex; rw [hq]
                    rw [← e.2.2.1, hloop0 _ _ _ _ _ hl, hps2, hp1]
      | Effect =>
        dsimp only at h
        obtain ⟨b3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b3
        case false =>
          have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
          simp only [Prod.mk.injEq] at e; cases e.1
        replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b4
        case true =>
          have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t rfl h)
          simp only [Prod.mk.injEq] at e; cases e.1
        replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
        obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases o with
        | none =>
          have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
        | some x =>
          obtain ⟨⟨paired, ar3, ps1, _⟩, hpb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hov3 : ar3.overflow
          case true =>
            have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov3 h)
            simp only [Prod.mk.injEq] at e; cases e.1
          replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
          cases paired with
          | none =>
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
          | some r =>
            obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            obtain ⟨b5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases b5
            case true =>
              replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
              rw [prim_bo_row_src_projs h, hp1]
            case false =>
              replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
              split at h
              · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
              · obtain ⟨b6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                cases b6
                case false =>
                  have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
                  simp only [Prod.mk.injEq] at e; cases e.1
                replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
                obtain ⟨⟨ex, _, ps2, _⟩, hex, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                by_cases hex1 : ex = certcheck_mach.path_check.EXC_RAISED
                · replace h := BeamcProofs.SsaSym.Ext.iteP_t hex1 h
                  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
                · replace h := BeamcProofs.SsaSym.Ext.iteP_f hex1 h
                  cases hex2 : (ex != opt_verify.VALID)
                  case true =>
                    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hex2 h)
                    simp only [Prod.mk.injEq] at e; cases e.1
                  case false =>
                    replace h := BeamcProofs.SsaSym.Ext.iteB_f hex2 h
                    obtain ⟨ps3, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
                    have hps2 : ps2.src_projs = ps1.src_projs := by
                      obtain ⟨_, hq⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex; rw [hq]
                    rw [← e.2.2.1, hloop1 _ _ _ _ _ hl, hps2, hp1]
      | Marker =>
        dsimp only at h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
      | Unsupported => simp at h

/-- `src_row` returning `Next` (with `takes = false`) preserves `ps.src_projs`. -/
theorem src_row_next_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  rcases BeamcProofs.SsaSym.Ext.src_row_tail h with ⟨_, _, _, hst⟩ |
    ⟨-, _, _, _, _, _, _, _, hcb⟩
  · exact srcTail_next_src_projs hst
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, heq⟩ :=
      BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
    exact congrArg (·.src_projs) heq

/-- `src_row` returning `Left` (with `takes = true`) preserves `ps.src_projs`. -/
theorem src_row_taken_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    ps'.src_projs = ps.src_projs := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, ht, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  cases ht with
  | inl hto =>
    obtain ⟨-, _, _, _, ps1, -, hnd, -, -, -, _, -, heq⟩ := hto
    obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    rw [heq]; dsimp only; rw [hp1]
  | inr hrest =>
    cases hrest with
    | inl hte =>
      obtain ⟨-, -, _, _, _, ps1, _, ps2, -, hpb, -, -, -, hex, hcl⟩ := hte
      obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
      obtain ⟨_, hp2⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
      obtain ⟨⟨_, _, hps_eq⟩, -, -, -⟩ := hcl
      rw [hps_eq]; dsimp only; rw [hp2, hp1]
    | inr htb =>
      obtain ⟨-, -, _, _, _, ps1, _, -, hpb, -, -, hbo⟩ := htb
      obtain ⟨_, _, hp1⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
      rw [prim_bo_row_taken_src_projs hbo, hp1]

/-- Along a `blkBody` run that stays in the block (`left = none`), `ps.src_projs` is preserved. -/
theorem blkRun_src_projs {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {s s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s')
    (hl : s'.2.2.2.2 = none) :
    s'.2.1.src_projs = s.2.1.src_projs := by
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ => a.2.2.2.2 = none → s'.2.1.src_projs = a.2.1.src_projs) ch
    (fun _ => rfl) ?_ ?_
  · intro a c hstep rest ih _
    rcases a with ⟨arA, psA, wA, kA, leftA⟩
    obtain ⟨_, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, rfl⟩ :=
      blk_cont hstep
    have hl1 : left1 = none := by
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨d, hd, -⟩
      · subst e; exact hl
      · exact (blk_cont hd).2.1
    subst hl1
    have hr := row_left_none hleft; subst hr
    have htf : takes = false := by
      cases takes
      · rfl
      · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    subst htf
    exact (ih rfl).trans (by dsimp only; exact src_row_next_src_projs hrow)
  · rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨c, hc, -⟩
    · exact hl
    · exact (blk_cont hc).2.1

/-- `src_block` (when not `Bad`) preserves `ps.src_projs`. -/
theorem src_block_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut} {more : Bool}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar', ps', w'))
    (nb : ∀ x, o ≠ .Bad x) :
    ps'.src_projs = ps.src_projs := by
  obtain ⟨b, ps2, body, tail⟩ := src_block_spec h nb
  obtain ⟨_, arm, sb, fr, nfail, ar1, ps1, w1, left, k1, -, -, hsb, -, -, chain, -, hmid⟩ := body
  have hps2 : ps2.src_projs = ps.src_projs := by
    rcases hmid with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, rfl⟩
    · rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, hpre, hlast⟩
      · simp only [Prod.mk.injEq] at e; rw [e.2.1]
      · rcases mid with ⟨arM, psM, wM, kM, lM⟩
        obtain ⟨_, hlm, takes, r, _, _, _, _, _, _, -, hrow, hleft, -, -, heq⟩ := blk_cont hlast
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        have hmid0 := blkRun_src_projs hpre hlm
        have hleft' : certcheck_mach.path_check.row_left r = ok (some o) := by rwa [hl] at hleft
        cases takes
        · cases r with
          | Next => simp [certcheck_mach.path_check.row_left] at hleft'
          | Bad e =>
            simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
            exact absurd hleft'.symm (nb _)
          | Left t a => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
        · cases r with
          | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
          | Bad e =>
            simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq] at hleft'
            exact absurd hleft'.symm (nb _)
          | Left t a => exact (src_row_taken_src_projs hrow).trans hmid0
    · have hps1 := blkRun_src_projs chain hl
      rcases tail with ⟨t, a, ho_eq, _⟩ | ⟨hxr, -, rfl⟩
      · rw [ho_eq] at hterm; exact (src_term_edge_src_projs hsb hterm).trans hps1
      · rcases hxr with ⟨t, ho_eq⟩ | ⟨c, r, ho_eq⟩
        · rw [ho_eq] at hterm
          by_cases hlt : BeamcProofs.SsaSym.Ext.LeftTerm sb.term
          · obtain ⟨_, _, _, _, _, _, hpb, -, -, -⟩ := BeamcProofs.SsaSym.Ext.src_term_left hterm hsb hlt
            obtain ⟨_, _, hp_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            dsimp only; rw [hp_eq, hps1]
          · obtain ⟨_, _, -, -, -, -, -, hps_eq, -⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb hlt
            dsimp only; rw [hps_eq, hps1]
        · rw [ho_eq] at hterm
          obtain ⟨_, _, _, -, -, -, -, -, -, hps_eq⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb
          dsimp only; rw [hps_eq, hps1]
  rcases tail with ⟨t, a, rfl, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
  · exact (bind_params_src_projs hbp).trans hps2
  · exact hps2
  · exact hps2

/-- Along a `walkBody` run whose final state is not `Bad`, `ps.src_projs` is preserved. -/
theorem walkRun_src_projs {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {x0 xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) :
    xe.2.1.src_projs = x0.2.1.src_projs := by
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ => xe.2.1.src_projs = a.2.1.src_projs) ch rfl ?_
  intro a b hstep rest ih
  rcases a with ⟨arA, psA, wA, outA, biA, gA⟩
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hstep
  have hnb_o : ∀ e, o ≠ .Bad e := step_nb hstep rest nb
  exact ih.trans (src_block_src_projs hblk hnb_o)

/-- `src_walk` (when not `Bad`) preserves `ps.src_projs`. -/
theorem src_walk_src_projs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {w w' : Std.U64} {fo : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (nb : ∀ x, fo ≠ .Bad x) :
    ps'.src_projs = ps.src_projs := by
  have hloop : ∀ x0,
      loop (fun (a, p, ww, oo, bi, g) => walkBody f px pc (a, p, ww, oo, bi, g)) x0 =
        ok (fo, ar', ps', w') →
      ps'.src_projs = x0.2.1.src_projs := by
    intro x0 hl
    obtain ⟨xe, ch, hdone⟩ := loop_trace _ x0 (fo, ar', ps', w') hl
    unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at hdone; dsimp only at hdone
    have hfo : xe.2.2.2.1 = fo ∧ xe.2.1 = ps' := by
      split at hdone
      · split at hdone
        · obtain ⟨⟨⟨_, _⟩, _, _, _⟩, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
          obtain ⟨_, -, hdone⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hdone
          cases Result.ok_injective hdone
        · have e := ControlFlow.done.inj (Result.ok_injective hdone)
          simp only [Prod.mk.injEq] at e
          exact ⟨e.1, e.2.2.1⟩
      · have e := ControlFlow.done.inj (Result.ok_injective hdone)
        simp only [Prod.mk.injEq] at e
        exact ⟨e.1, e.2.2.1⟩
    rw [← hfo.2]
    exact walkRun_src_projs ch (by rwa [hfo.1])
  unfold certcheck_mach.path_check.src_walk at h
  have bad : ∀ {c : Std.U8} {a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p1 : certcheck_mach.path_check.P}
      {w1 : Std.U64}, ok (certcheck_mach.path_check.SrcOut.Bad c, a1, p1, w1) ≠
      ok (fo, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; exact nb _ e'.1.symm
  dsimp only at h
  split at h
  · exact absurd h bad
  · split at h
    · exact absurd h bad
    · obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b
      case true =>
        replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
        replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
        cases hpce : pc.end <;> rw [hpce] at h <;> dsimp only at h
        · split at h
          · exact absurd h bad
          · obtain ⟨⟨_, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases hov1 : ar1.overflow
            case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) bad
            replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
        · exact absurd h bad
        · exact absurd h bad
        · exact absurd h bad
      case false =>
        replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · exact absurd h bad
        · replace h := BeamcProofs.SsaSym.Ext.iteB_f rfl h
          exact hloop _ (by simpa [certcheck_mach.path_check.src_walk_loop1,
            certcheck_mach.path_check.src_walk_loop1.body, walkBody] using h)

/-- **Case 1 of `TermsInEnv`**: if a value `v` was readable at the start of `path`
(`start_rd[v] = true`) and appears in a barrier-keyed `src_proj` (`q.at ≠ NONE ∧ q.obj = v`),
then at any `SrcSync` point `(b, k)` of `src_walk`, `envOf psS[v] = some NONE ∧ psS.readable[v] = some true`. -/
theorem start_val_envRd_of_srcSync {X : CutCtx World} {pi : Std.Usize} {b0 b k : Nat}
    {arS0 arS ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS ps1 : certcheck_mach.path_check.P} {wS0 w1 : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut}
    {start_rd : Aeneas.Std.Slice Bool}
    {xe : WSt} {ye}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsw : certcheck_mach.path_check.src_walk arS0 X.f X.cert (0#usize)
        X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, ar1, ps1, w1))
    (hsok : certcheck_mach.path_check.src_projs_start_ok ps1 start_rd = ok true)
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (chE : Relation.ReflTransGen
      (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, certcheck_mach.path_check.SrcOut.Bad certcheck.CC_END, 0#usize, true) xe)
    (last : walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] xe = ok (ControlFlow.done ye))
    (hxe_ps : xe.2.1 = ps1)
    (nb : ∀ e, fo ≠ .Bad e)
    (nb_xe : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hne_res : ∀ bar ∈ psS.bars.val,
      bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 X.f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 X.f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < X.f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf psS).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 X.f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < X.f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 X.f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    (hbp_ne : ∀ ar1 f px ps1 bu i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 bu i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ∀ x ∈ a.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    {v : BeamcCore.Opt.ssa.ValId}
    (hq : ∃ q ∈ psS0.src_projs.val, q.at ≠ ssa_sym.sym.NONE ∧ q.obj = v)
    (hrd0 : start_rd.val[v.val]? = some true)
    (hstart_rd_len : start_rd.val.length = X.f.val_types.val.length) :
    (BeamcProofs.SsaSym.Ext.envOf psS)[v.val]? = some BeamcProofs.SsaSym.NONE ∧
    psS.readable.val[v.val]? = some true := by
  have hsp_eq : ps1.src_projs = psS0.src_projs := src_walk_src_projs hsw nb
  obtain ⟨q, hq_mem, hq_at, hq_obj⟩ := hq
  have hq1 : q ∈ ps1.src_projs.val := by rwa [hsp_eq]
  have ⟨henv1, hrd1⟩ := src_projs_start_ok_spec hsok q hq1 hq_at (by rwa [hq_obj])
  rw [hq_obj] at henv1 hrd1
  have hnot_nsr1 : ¬ NotStartRd ps1 v.val := by
    rintro (h | ⟨w, hw, hne⟩)
    · exact h hrd1
    · rw [henv1] at hw; exact hne (Option.some.inj hw.symm)
  rcases sy with syR | syO
  · by_cases hne_fb : X.cert.cut.paths.val[pi.val].f_blocks.val = []
    · obtain ⟨_, _, ⟨-, -, -, -, hps_eq⟩ | ⟨_, _, _, _, _, _, hbk, -⟩⟩ := syR
      · subst hps_eq
        have hnot_nsr0 : ¬ NotStartRd psS v.val := fun hnsr => by
          rw [← hxe_ps] at hnot_nsr1
          exact hnot_nsr1 (walkRun_notStartRd chE nb_xe hne_res hdefs1_cb hres_ne
            hdefs_lt hdefs_vt hdefs_ne hintern_ne hbp_ne hnsr)
        exact envRd_of_not_notStartRd hnot_nsr0 (hdefs_lt v (by rw [← hstart_rd_len]; exact (List.getElem?_eq_some_iff.mp hrd0).1))
      · obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp hbk
        rw [hne_fb] at ha; simp at ha
    · have hnot_nsr : ¬ NotStartRd psS v.val := fun hnsr => by
        rw [← hxe_ps] at hnot_nsr1
        exact hnot_nsr1 (srcRows_notStartRd_to_end syR hpc hpx hne_fb chE last
          nb_xe hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne hbp_ne hnsr)
      exact envRd_of_not_notStartRd hnot_nsr (hdefs_lt v (by rw [← hstart_rd_len]; exact (List.getElem?_eq_some_iff.mp hrd0).1))
  · obtain ⟨_, _, w, t, a, bi, going, chO, lastO, -, -, -, -⟩ := syO
    have hnot_nsr : ¬ NotStartRd psS v.val := fun hnsr => by
      have hrest := rtg_to_last chO chE last
      rw [← hxe_ps] at hnot_nsr1
      exact hnot_nsr1 (walkRun_notStartRd hrest nb_xe hne_res hdefs1_cb hres_ne
        hdefs_lt hdefs_vt hdefs_ne hintern_ne hbp_ne hnsr)
    exact envRd_of_not_notStartRd hnot_nsr (hdefs_lt v (by rw [← hstart_rd_len]; exact (List.getElem?_eq_some_iff.mp hrd0).1))

/-- `BarResAt` tracks that every `.Val v` node in `bar.results` for every already-paired barrier
`j < ps.next_bar` is currently bound in `envOf ps` to itself (non-`NONE`), and records its defining
site `(bi0, b0, k0)` strictly before `(bi, k)` with a non-`Pure`/non-`Marker` `instr_sym` kind. -/
def BarResAt (f : BeamcCore.Opt.ssa.SsaFunction) (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (bi k : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ j bar, j < ps.next_bar.val → ps.bars.val[j]? = some bar →
    ∀ x v, x ∈ bar.results.val → ar.nodes.val[x.val]? = some (.Val v) →
      (BeamcProofs.SsaSym.Ext.envOf ps)[v.val]? = some x.val ∧
      x.val ≠ BeamcProofs.SsaSym.NONE ∧
      ∃ (bi0 b0 k0 : Nat) (sb0 : BeamcCore.Opt.ssa.SsaBlock) (ins0 : BeamcCore.Opt.ssa.SsaInstr),
        (bi0 < bi ∨ (bi0 = bi ∧ k0 < k)) ∧
        pc.f_blocks.val[bi0]?.map (·.val) = some b0 ∧
        f.blocks.val[b0]? = some sb0 ∧
        sb0.instrs.val[k0]? = some ins0 ∧
        v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins0 ∧
        (∃ ar1 s3 ar2 args,
          certcheck_mach.path_check.instr_sym ar1 f ins0 args = ok (s3, ar2) ∧
          (s3.kind = .Raising ∨ s3.kind = .Effect))

private theorem uniqueDefs_instr_ne {f : BeamcCore.Opt.ssa.SsaFunction}
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    {b0 b1 k0 k1 : Nat} {sb0 sb1 : BeamcCore.Opt.ssa.SsaBlock}
    {ins0 ins1 : BeamcCore.Opt.ssa.SsaInstr} {v : BeamcCore.Opt.ssa.ValId}
    (hb0 : f.blocks.val[b0]? = some sb0) (hk0 : sb0.instrs.val[k0]? = some ins0)
    (hv0 : v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins0)
    (hb1 : f.blocks.val[b1]? = some sb1) (hk1 : sb1.instrs.val[k1]? = some ins1)
    (hne : b0 ≠ b1 ∨ k0 ≠ k1) :
    ∀ d ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins1, d.val ≠ v.val := by
  intro d hd heq
  have hdv : d = v := UScalar.eq_of_val_eq heq
  subst hdv
  have hs0 : BeamcProofs.Opt.Extracted.SinkLayout.Defines f d b0 (some k0) :=
    ⟨sb0, ins0, hb0, hk0, hv0⟩
  have hs1 : BeamcProofs.Opt.Extracted.SinkLayout.Defines f d b1 (some k1) :=
    ⟨sb1, ins1, hb1, hk1, hd⟩
  have hsame := BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq hs0 hs1
  rcases hsame with ⟨rfl, hk⟩
  cases hk
  rcases hne with h | h <;> exact h rfl

private theorem uniqueDefs_param_ne {f : BeamcCore.Opt.ssa.SsaFunction}
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    {b0 t k0 : Nat} {sb0 tblk : BeamcCore.Opt.ssa.SsaBlock}
    {ins0 : BeamcCore.Opt.ssa.SsaInstr} {v : BeamcCore.Opt.ssa.ValId}
    (hb0 : f.blocks.val[b0]? = some sb0) (hk0 : sb0.instrs.val[k0]? = some ins0)
    (hv0 : v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins0)
    (ht : f.blocks.val[t]? = some tblk) :
    v ∉ tblk.params.val := by
  intro hmem
  have hs0 : BeamcProofs.Opt.Extracted.SinkLayout.Defines f v b0 (some k0) :=
    ⟨sb0, ins0, hb0, hk0, hv0⟩
  have hs1 : BeamcProofs.Opt.Extracted.SinkLayout.Defines f v t none :=
    ⟨tblk, ht, hmem⟩
  have hsame := BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq hs0 hs1
  cases hsame.2

/-- Combine `walkRun_terms_val_origin` with `start_val_envRd_of_srcSync` and `BarResAt` to
produce `TermsInEnv` directly. -/
theorem termsInEnv_of_srcSync {X : CutCtx World} {pi : Std.Usize} {b0 b k bi : Nat}
    {sp : List certcheck_mach.path_check.SrcProj}
    {s : opt_verify.seg.Segment} {choices : Aeneas.Std.Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {arS0 arS ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS ps1 : certcheck_mach.path_check.P} {wS0 w1 : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut}
    {start_rd : Aeneas.Std.Slice Bool}
    {xe : WSt} {ye}
    (R : BeamcProofs.SsaSym.W.Reads)
    (hw : WalkRun s choices x0 ps0 n y psT)
    (hstep : ∀ y1 y2, BeamcProofs.RouteB.Checker.Walk.Iter s choices y1 y2 →
      (∀ c, y2.2.2.2.1 ≠ .Bad c) ∧
      (∀ m ∈ y1.2.1.moved.val, m.1.val ≤ y1.2.1.epoch.val) ∧
      BeamcProofs.CertCheck.SegStep.BelowM (y1.1, y1.2.1) ∧
      y2.1.overflow = false ∧
      y1.1.nodes.val <+: y2.1.nodes.val ∧
      (∀ t ∈ y1.2.1.terms.val, t.val < y1.1.nodes.val.length))
    (hevent : ∀ ar st cur ev ps ar2 st2 ps1 cur2,
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      (∀ c, ev ≠ .Bad c) ∧
      (∀ bar ∈ ps.bars.val, bar ∈ ps1.bars.val) ∧
      (∀ w v, w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val v) →
        (w ∈ st.terms.val ∧ ar.nodes.val[w.val]? = some (.Val v)) ∨
        ∃ bar ∈ ps1.bars.val, w ∈ bar.results.val))
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsw : certcheck_mach.path_check.src_walk arS0 X.f X.cert (0#usize)
        X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, ar1, ps1, w1))
    (hsok : certcheck_mach.path_check.src_projs_start_ok ps1 start_rd = ok true)
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (chE : Relation.ReflTransGen
      (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, certcheck_mach.path_check.SrcOut.Bad certcheck.CC_END, 0#usize, true) xe)
    (last : walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] xe = ok (ControlFlow.done ye))
    (hxe_ps : xe.2.1 = ps1)
    (nb : ∀ e, fo ≠ .Bad e) (nb_xe : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hne_res : ∀ bar ∈ psS.bars.val,
      bar.results.val ≠ [] ∧ ∀ r0, bar.results.val[0]? = some r0 → r0.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 X.f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hres_ne : ∀ ar1 px ps1 key w1 r ar2 ps2 w2,
      certcheck_mach.path_check.pair_barrier ar1 X.f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ∀ x ∈ r.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < X.f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf psS).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 X.f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < X.f.val_types.val.length)
    (hdefs_ne : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 X.f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.2.val ≠ BeamcProofs.SsaSym.NONE)
    (hintern_ne : ∀ ar2 n i4 a',
      ssa_sym.sym.Arena.intern ar2 n = ok (i4, a') → i4.val ≠ BeamcProofs.SsaSym.NONE)
    (hbp_ne : ∀ ar1 f px ps1 bu i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 bu i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ∀ x ∈ a.val, x.val ≠ BeamcProofs.SsaSym.NONE)
    (hsp_eq0 : sp = psS0.src_projs.val)
    (hpre_y_S : y.1.nodes.val <+: arS.nodes.val)
    (hstart_rd : ∀ w v, w ∈ x0.2.1.terms.val → x0.1.nodes.val[w.val]? = some (.Val v) →
      start_rd.val[v.val]? = some true)
    (hstart_rd_len : start_rd.val.length = X.f.val_types.val.length)
    (hbars_eq : psT.bars.val = psS.bars.val)
    (hnp : psS.next_bar.val = psT.bars.val.length)
    (hbra : BarResAt X.f X.cert.cut.paths.val[pi.val] bi k arS psS) :
    TermsInEnv X pi sp y.1 y.2.1 psS := by
  intro _ _ w v hwm hwv hq
  have horig := walkRun_terms_val_origin R hw
    (fun w' v' hw' hv' => .inl (hstart_rd w' v' hw' hv'))
    hstep hevent w v hwm hwv
  rcases horig with hrd0 | ⟨bar, hbm, hwr⟩
  · refine .inr ?_
    obtain ⟨q, hqm, hqat, hqobj⟩ := hq
    rw [hsp_eq0] at hqm
    exact start_val_envRd_of_srcSync hpc hpx hsw hsok sy chE last hxe_ps nb nb_xe
      hne_res hdefs1_cb hres_ne hdefs_lt hdefs_vt hdefs_ne hintern_ne hbp_ne ⟨q, hqm, hqat, hqobj⟩ hrd0 hstart_rd_len
  · refine .inl ?_
    rw [hbars_eq] at hbm hnp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hbm
    have hj_lt : j < psS.next_bar.val := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    have hwS : arS.nodes.val[w.val]? = some (.Val v) :=
      BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_y_S hwv
    have ⟨henv, hne, _⟩ := hbra j bar hj_lt hj w v hwr hwS
    exact ⟨henv, hne⟩

/-- On a `prim_bo_row` returning `Next`, every `.Val v` node in `res[1..]` is bound in `envOf ps'`
to itself (non-`NONE`). -/
theorem prim_bo_row_val_in_env {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Aeneas.Std.Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Aeneas.Std.Slice Std.U32} {handler : Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w'))
    (hnd : (defs.val.map (fun p => p.1.val)).Nodup)
    (hbd : ∀ d ∈ defs.val, d.1.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hnone : ar'.nodes.val.length < BeamcProofs.SsaSym.NONE)
    (hres0 : ∀ r0, res.val[0]? = some r0 → ∀ v, ar'.nodes.val[r0.val]? ≠ some (.Val v))
    (hleaf : ∀ j d x, defs.val[j]? = some d → res.val[j + 1]? = some x →
      ∀ v, ar'.nodes.val[x.val]? = some (.Val v) → d.1 = v) :
    ∀ x v, x ∈ res.val → ar'.nodes.val[x.val]? = some (.Val v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v.val]? = some x.val ∧
      x.val ≠ BeamcProofs.SsaSym.NONE ∧
      ∃ d ∈ defs.val, d.1 = v := by
  have hloop : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
      (∀ d ∈ defs.val, d.1.val < (BeamcProofs.SsaSym.Ext.envOf p0).length) →
      certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1 →
      ∀ j, d0.val ≤ j → ∀ d x, defs.val[j]? = some d → res.val[j + 1]? = some x →
        (BeamcProofs.SsaSym.Ext.envOf p1)[d.1.val]? = some x.val := by
    intro p0 p1 d0 hbd0 hl
    unfold certcheck_mach.path_check.prim_bo_row_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s : certcheck_mach.path_check.P × Std.Usize =>
        (BeamcProofs.SsaSym.Ext.envOf s.1).length = (BeamcProofs.SsaSym.Ext.envOf p0).length ∧
        ∀ j, d0.val ≤ j → j < s.2.val → ∀ d x, defs.val[j]? = some d → res.val[j + 1]? = some x →
          (BeamcProofs.SsaSym.Ext.envOf s.1)[d.1.val]? = some x.val)
      (fun y : certcheck_mach.path_check.P =>
        ∀ j, d0.val ≤ j → ∀ d x, defs.val[j]? = some d → res.val[j + 1]? = some x →
          (BeamcProofs.SsaSym.Ext.envOf y)[d.1.val]? = some x.val)
      ?_ ?_ (p0, d0) p1 ⟨rfl, fun j h1 h2 => by dsimp only at h2; omega⟩ hl
    · rintro ⟨p, i⟩ s' ⟨hlen_p, inv⟩ step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step inv hlen_p
      split at step
      · obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, ci⟩, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        rw [← e]; dsimp only
        have hi1_val : i1.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi1] at this; simp at this; omega
        obtain ⟨hlt_r, hr_eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi2
        obtain ⟨hlt_d, hd_eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hvi
        refine ⟨by rw [BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hb, List.length_set, hlen_p], ?_⟩
        intro j hlo hhi d x hdj hxj
        rw [BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hb]
        by_cases hji : j = i.val
        · subst hji
          have hd_eq' : d = (vi, ci) := Option.some.inj (by rw [← hdj, List.getElem?_eq_getElem hlt_d]; exact congrArg some hd_eq.symm)
          have hx_eq' : x = i2 := Option.some.inj (by
            have h1 : res.val[i.val + 1]? = some i2 := by
              rw [← hi1_val, List.getElem?_eq_getElem hlt_r]
              exact congrArg some hr_eq.symm
            rw [← hxj, h1])
          rw [hd_eq', hx_eq', List.getElem?_set_self (by
            rw [hlen_p]
            exact hbd0 (vi, ci) (by rw [hd_eq]; exact List.getElem_mem hlt_d))]
        · have hjlt : j < i.val := by
            have := UScalar.add_equiv i 1#usize
            omega
          have hne_v : vi.val ≠ d.1.val := by
            intro heq
            have hlt_j : j < defs.val.length := (List.getElem?_eq_some_iff.mp hdj).1
            have h1 : (defs.val.map (fun p => p.1.val))[i.val]'(by rw [List.length_map]; exact hlt_d) = vi.val := by
              rw [List.getElem_map, ← hd_eq]
            have h2 : (defs.val.map (fun p => p.1.val))[j]'(by rw [List.length_map]; exact hlt_j) = d.1.val := by
              have := (List.getElem?_eq_some_iff.mp hdj).2
              rw [List.getElem_map, this]
            have hinj := (List.nodup_iff_injective_getElem.mp hnd)
            have : (⟨i.val, by rw [List.length_map]; exact hlt_d⟩ : Fin (defs.val.map (fun p => p.1.val)).length) =
                ⟨j, by rw [List.length_map]; exact hlt_j⟩ :=
              hinj (by dsimp only; rw [h1, h2, heq])
            exact hji (congrArg Fin.val this).symm
          rw [List.getElem?_set_ne hne_v]
          exact inv j hlo hjlt d x hdj hxj
      · cases Result.ok_injective step
    · rintro ⟨p, i⟩ y ⟨_, inv⟩ step
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at step; dsimp only at step inv
      split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i hge
        have e := ControlFlow.done.inj (Result.ok_injective step)
        subst e
        intro j hlo d x hdj hxj
        have hlt_d := (List.getElem?_eq_some_iff.mp hdj).1
        have hlt_i : j < i.val := by
          have : ¬ i.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hge
          omega
        exact inv j hlo hlt_i d x hdj hxj
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi2_val : i2.val = defs.val.length + 1 := by
    have := UScalar.add_equiv (Slice.len defs) 1#usize; rw [hi2] at this; simp [Slice.len] at this; omega
  cases hb_len : (Slice.len res != i2)
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hb_len h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb_len h
  obtain ⟨⟨_, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hov2 : ar2.overflow
  case true =>
    have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov2 h)
    simp only [Prod.mk.injEq] at e; cases e.1
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  obtain ⟨⟨o, ps1⟩, hnd1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, hp1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd1
  cases o with
  | none => have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
  | some x0 =>
    obtain ⟨b0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b0
    case false =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
    obtain ⟨⟨j0, ar3, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov3 : ar3.overflow
    case true =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t hov3 h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    cases j0
    case false =>
      have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl h)
      simp only [Prod.mk.injEq] at e; cases e.1
    replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
    obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨-, har_eq, hps_eq, -⟩ := e
    intro x v hx hval
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hx
    cases idx with
    | zero => exact (hres0 x hidx v hval).elim
    | succ j =>
      have hj_lt : j < defs.val.length := by
        have hlen_eq : res.val.length = defs.val.length + 1 := by
          simp only [bne_eq_false_iff_eq] at hb_len
          have := congrArg UScalar.val hb_len
          rw [hi2_val] at this
          simpa [Slice.len] using this
        have := (List.getElem?_eq_some_iff.mp hidx).1; omega
      let d := defs.val[j]
      have hd : defs.val[j]? = some d := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
      have hdv : d.1 = v := hleaf j d x hd hidx v hval
      have hlt_x : x.val < ar'.nodes.val.length := (List.getElem?_eq_some_iff.mp hval).1
      refine ⟨?_, by omega, d, List.mem_of_getElem? hd, hdv⟩
      rw [← hdv, ← hps_eq]
      have hbd1 : ∀ d ∈ defs.val, d.1.val < (BeamcProofs.SsaSym.Ext.envOf ps1).length := by
        intro d hd; rw [show BeamcProofs.SsaSym.Ext.envOf ps1 = BeamcProofs.SsaSym.Ext.envOf ps by
          unfold BeamcProofs.SsaSym.Ext.envOf; rw [hp1]]
        exact hbd d hd
      exact hloop ps1 ps2 0#usize hbd1 hl j (Nat.zero_le j) d x hd hidx

/-- One `Next` row step of `src_row` preserves `BarResAt` (advancing `k` to `k + 1`). -/
theorem barResAt_src_row_next {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {bi : Nat} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hbi : pc.f_blocks.val[bi]?.map (·.val) = some b.val)
    (hnd_fb : pc.f_blocks.val.Nodup)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (hres_lt : ∀ j bar, j < ps.next_bar.val → ps.bars.val[j]? = some bar →
      ∀ x ∈ bar.results.val, x.val < ar.nodes.val.length)
    (hne_res : ∀ bar, ps.bars.val[ps.next_bar.val]? = some bar → bar.results.val ≠ [])
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    (hdefs_nd : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      (s3.defs.val.map (fun p => p.1.val)).Nodup)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hcall_kind : ∀ dst m fn bargs exc ar1 (args : Aeneas.Std.Slice Std.U32),
      ∃ s3 ar2,
        certcheck_mach.path_check.instr_sym ar1 f (.CallBif dst m fn bargs exc) args = ok (s3, ar2) ∧
        (s3.kind = .Raising ∨ s3.kind = .Effect))
    (hnone : ar'.nodes.val.length < BeamcProofs.SsaSym.NONE)
    (hpb_bar : ∀ ar1 px ps1 key w1 r ar2 ps2 w2 bar,
      certcheck_mach.path_check.pair_barrier ar1 f px ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ps1.bars.val[ps1.next_bar.val]? = some bar →
      bar.results.val = r.val ∧ ar2.nodes.val <+: ar'.nodes.val ∧
      (∀ x ∈ r.val, x.val < ar2.nodes.val.length))
    (hbo_res0 : ∀ ar1 px ps1 defs res hdl w1 ar2 ps2 w2 bar r0,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      res.val[0]? = some r0 → ∀ v, ar2.nodes.val[r0.val]? ≠ some (.Val v))
    (hbo_leaf : ∀ ar1 px ps1 defs res hdl w1 ar2 ps2 w2 bar j d x,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      defs.val[j]? = some d → res.val[j + 1]? = some x →
      ∀ v, ar2.nodes.val[x.val]? = some (.Val v) → d.1 = v)
    (hbra : BarResAt f pc bi k.val ar ps) :
    BarResAt f pc bi (k.val + 1) ar' ps' := by
  have hcur := BeamcProofs.SsaSym.Ext.src_row_pair h
  have hbars_eq : ps'.bars = ps.bars := by
    have := congrArg (fun x => x.1.1.1) hcur.1; exact this
  have hne_old : ∀ j bar, j < ps.next_bar.val → ps.bars.val[j]? = some bar →
      ∀ x v, x ∈ bar.results.val → ar'.nodes.val[x.val]? = some (.Val v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v.val]? = some x.val ∧
      x.val ≠ BeamcProofs.SsaSym.NONE ∧
      ∃ (bi0 b0 k0 : Nat) (sb0 : BeamcCore.Opt.ssa.SsaBlock) (ins0 : BeamcCore.Opt.ssa.SsaInstr),
        (bi0 < bi ∨ (bi0 = bi ∧ k0 < k.val + 1)) ∧
        pc.f_blocks.val[bi0]?.map (·.val) = some b0 ∧
        f.blocks.val[b0]? = some sb0 ∧
        sb0.instrs.val[k0]? = some ins0 ∧
        v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins0 ∧
        (∃ ar1 s3 ar2 args,
          certcheck_mach.path_check.instr_sym ar1 f ins0 args = ok (s3, ar2) ∧
          (s3.kind = .Raising ∨ s3.kind = .Effect)) := by
    intro j bar hj hbar x v hxm hval'
    have hlt := hres_lt j bar hj hbar x hxm
    have hval : ar.nodes.val[x.val]? = some (.Val v) := by
      cases hg : ar.nodes.val[x.val]? with
      | none => rw [List.getElem?_eq_none_iff] at hg; omega
      | some n =>
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
        rw [hval'] at this; cases this; rfl
    obtain ⟨henv, hne, bi0, b0, k0, sb0, ins0, hord, hbi0, hb0, hk0, hv0, hkind0⟩ :=
      hbra j bar hj hbar x v hxm hval
    have hne_site : b0 ≠ b.val ∨ k0 ≠ k.val := by
      rcases hord with hlt_bi | ⟨rfl, hlt_k⟩
      · left
        intro heq
        obtain ⟨u0, hu0, hval0⟩ := Option.map_eq_some_iff.mp hbi0
        obtain ⟨u1, hu1, hval1⟩ := Option.map_eq_some_iff.mp hbi
        have hueq : u0 = u1 := UScalar.eq_of_val_eq (by rw [hval0, hval1, heq])
        have hlt0 := (List.getElem?_eq_some_iff.mp hu0).1
        have hlt1 := (List.getElem?_eq_some_iff.mp hu1).1
        have h0' : pc.f_blocks.val[bi0]'hlt0 = u0 := (List.getElem?_eq_some_iff.mp hu0).2
        have h1' : pc.f_blocks.val[bi]'hlt1 = u1 := (List.getElem?_eq_some_iff.mp hu1).2
        have hinj := List.nodup_iff_injective_getElem.mp hnd_fb
        have : (⟨bi0, hlt0⟩ : Fin pc.f_blocks.val.length) = ⟨bi, hlt1⟩ :=
          hinj (by dsimp only; rw [h0', h1', hueq])
        have : bi0 = bi := congrArg Fin.val this
        omega
      · right; omega
    have hframe := src_row_next_env_frame h hne_res hdefs_sub (v := v.val)
      (fun blk ins hblk hins => uniqueDefs_instr_ne uniq hb0 hk0 hv0 hblk hins hne_site)
    refine ⟨hframe.trans henv, hne, bi0, b0, k0, sb0, ins0, ?_, hbi0, hb0, hk0, hv0, hkind0⟩
    rcases hord with h | ⟨rfl, h⟩
    · exact .inl h
    · exact .inr ⟨rfl, by omega⟩
  intro j bar hj hbar x v hxm hval'
  rw [hbars_eq] at hbar
  rcases hcur.2 with ⟨hpeq, hbeq⟩ | ⟨hpeq, hbeq⟩
  · rw [hbeq] at hj; exact hne_old j bar hj hbar x v hxm hval'
  · by_cases hlt_old : j < ps.next_bar.val
    · exact hne_old j bar hlt_old hbar x v hxm hval'
    · have hj_eq : j = ps.next_bar.val := by omega
      subst hj_eq
      have hpair_ne : ps'.next_pair ≠ ps.next_pair := by
        intro e; rw [e] at hpeq; omega
      obtain ⟨blk, ins, _, args, ar1, hblk, hins, -, -, -, -, hbr⟩ :=
        BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h hpair_ne
      rcases hbr with ⟨-, s3, ar2, his, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, hb2, -, -, hcb⟩
      · rcases hbn with ⟨hkind3, _, ps1, ar3_pb, r_pb, _, ps2, _, -, hpb, hov3, hlen3, hex, hb⟩ |
          ⟨hkind3, _, ps1, _, _, _, _, -, hpb, -, -, -, hbo⟩
        · obtain ⟨hres_eq, hpre_pb, hr_lt⟩ := hpb_bar _ _ _ _ _ _ _ _ _ bar hpb hbar
          rw [hres_eq] at hxm
          have hdefs_bd : ∀ d ∈ s3.defs.val.map (·.1), d.val < (BeamcProofs.SsaSym.Ext.envOf ps2).length := by
            intro d hd
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
            obtain ⟨_, _, hps1_eq'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            obtain ⟨_, -, hex_dec⟩ := hex
            obtain ⟨_, hps2_eq'⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex_dec
            simpa [BeamcProofs.SsaSym.Ext.envOf, hps2_eq', hps1_eq'] using
              hdefs_lt p.1 (hdefs_vt ar1 s3 ar2 ins args.deref his p hp)
          have hdefs_nd' : ((s3.defs.val.map (·.1)).map (·.val)).Nodup := by
            rw [List.map_map]; exact hdefs_nd ar1 s3 ar2 ins args.deref his
          have hnone_pb : ar3_pb.nodes.val.length < BeamcProofs.SsaSym.NONE :=
            Nat.lt_of_le_of_lt hpre_pb.length_le hnone
          have hval_pb : ar3_pb.nodes.val[x.val]? = some (.Val v) := by
            have hlt_x := hr_lt x hxm
            cases hg : ar3_pb.nodes.val[x.val]? with
            | none => rw [List.getElem?_eq_none_iff] at hg; omega
            | some n =>
              have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_pb hg
              rw [hval'] at this; cases this; rfl
          have hlen_map : (s3.defs.val.map (·.1)).length = r_pb.val.length := by
            rw [List.length_map, hlen3]
          obtain ⟨-, hbv⟩ := barBinds_val_in_env hb hlen_map hdefs_nd' hdefs_bd hnone_pb
          obtain ⟨henv, hne⟩ := hbv x v hxm hval_pb
          obtain ⟨d_idx, hd_idx⟩ := List.mem_iff_getElem?.mp hxm
          have hd_lt : d_idx < s3.defs.val.length := by
            have := (List.getElem?_eq_some_iff.mp hd_idx).1; omega
          have hleaf := hb.leaf d_idx s3.defs.val[d_idx].1 x (by
            rw [List.getElem?_map, List.getElem?_eq_getElem hd_lt]; rfl) hd_idx
          rw [hval_pb] at hleaf; cases hleaf
          exact ⟨henv, hne, bi, b.val, k.val, blk, ins, .inr ⟨rfl, by omega⟩, hbi, hblk, hins,
            hdefs_sub ar1 s3 ar2 ins args.deref his _ (List.getElem_mem hd_lt),
            ⟨ar1, s3, ar2, args.deref, his, hkind3⟩⟩
        · obtain ⟨hres_eq, _, _⟩ := hpb_bar _ _ _ _ _ _ _ _ _ bar hpb hbar
          rw [hres_eq] at hxm
          have hdefs_nd' : ((s3.defs.deref).val.map (fun p => p.1.val)).Nodup := by
            simpa [BeamcProofs.Ssa.deref_val] using hdefs_nd ar1 s3 ar2 ins args.deref his
          have hbd_bo : ∀ d ∈ (s3.defs.deref).val, d.1.val < (BeamcProofs.SsaSym.Ext.envOf ps1).length := by
            intro d hd
            obtain ⟨_, _, hps1_eq'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            rw [hps1_eq']
            exact hdefs_lt d.1 (hdefs_vt ar1 s3 ar2 ins args.deref his d (by simpa [BeamcProofs.Ssa.deref_val] using hd))
          have hbar1 : bar ∈ ps1.bars.val := by
            obtain ⟨_, _, hps1_eq'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
            have hb1 : ps1.bars = ps.bars := congrArg (·.bars) hps1_eq'
            rw [hb1]; exact List.mem_of_getElem? hbar
          obtain ⟨henv, hne, d, hd, hdv⟩ := prim_bo_row_val_in_env hbo hdefs_nd' hbd_bo hnone
            (fun r0 hr0 => hbo_res0 _ _ _ _ _ _ _ _ _ _ bar r0 hbo hbar1
              (by simpa [BeamcProofs.Ssa.deref_val] using hres_eq) hr0)
            (fun j' d' x' hd' hx' => hbo_leaf _ _ _ _ _ _ _ _ _ _ bar j' d' x' hbo hbar1
              (by simpa [BeamcProofs.Ssa.deref_val] using hres_eq) hd' hx')
            x v (by simpa [BeamcProofs.Ssa.deref_val] using hxm) hval'
          have hd' : d ∈ s3.defs.val := by simpa [BeamcProofs.Ssa.deref_val] using hd
          exact ⟨henv, hne, bi, b.val, k.val, blk, ins, .inr ⟨rfl, by omega⟩, hbi, hblk, hins,
            by rw [← hdv]; exact hdefs_sub ar1 s3 ar2 ins args.deref his d hd',
            ⟨ar1, s3, ar2, args.deref, his, hkind3⟩⟩
      · subst hins_eq
        obtain ⟨_, _, b0, res0, s0, ar30, -, hb0, -, -, -, -, -, hres_eq0, hlen_eq0, -, his0, -, hnamed0, -⟩ :=
          BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
        have hsd0 := hdefs1_cb dst m fn bargs exc ar30 s0 ar' args.deref his0
        have hdst_vt : dst.val < f.val_types.val.length := by
          have hmem_d : dst ∈ s0.defs.val.map (·.1) := by rw [hsd0]; simp
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem_d
          exact hdefs_vt ar30 s0 ar' _ args.deref his0 p hp
        obtain ⟨henv, hne⟩ := (callBifApply_val_in_env hcb (fun ar3 s ar'' his => hdefs1_cb dst m fn bargs exc ar3 s ar'' args.deref his) (hdefs_lt dst hdst_vt) hnone).2 bar x v hbar hxm hval'
        rw [hb0] at hbar; cases hbar
        rw [← hres_eq0] at hxm
        obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.mp hxm
        have hslen0 : s0.defs.val.length = 1 := by
          have := congrArg List.length hsd0; simpa [List.length_map] using this
        have hj0_eq : j0 = 0 := by
          have := (List.getElem?_eq_some_iff.mp hj0).1; omega
        subst hj0_eq
        unfold certcheck_mach.path_check.results_named at hnamed0
        simp only [Bool.false_eq_true, ↓reduceIte] at hnamed0
        have hd0 : ((alloc.vec.Vec.deref s0.defs).val.map (·.1))[0]? = some dst := by
          rw [BeamcProofs.Ssa.deref_val, hsd0]; rfl
        have hleaf0 := BeamcProofs.SsaSym.Ext.results_are_dsts_at hnamed0 0 hd0 (by simpa [BeamcProofs.Ssa.deref_val] using hj0)
        rw [hval'] at hleaf0; cases hleaf0
        obtain ⟨s3c, ar2c, hisc, hkc⟩ := hcall_kind v m fn bargs exc ar1 args.deref
        exact ⟨henv, hne, bi, b.val, k.val, blk, .CallBif v m fn bargs exc, .inr ⟨rfl, by omega⟩, hbi, hblk, hins,
          by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations],
          ⟨ar1, s3c, ar2c, args.deref, hisc, hkc⟩⟩

/-- `BarResAt` is preserved along any `blkBody` run that stays in the block (`left = none`). -/
theorem barResAt_blkRun {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {bi : Nat} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {s0 s1 : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      Std.Usize × Option certcheck_mach.path_check.SrcOut}
    (h : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s0 s1)
    (hl0 : s0.2.2.2.2 = none) (hl1 : s1.2.2.2.2 = none)
    (hfr : ∀ k, s0.2.2.2.1.val ≤ k → k < s1.2.2.2.1.val → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = k))
    (hbi : pc.f_blocks.val[bi]?.map (·.val) = some b.val)
    (hnd_fb : pc.f_blocks.val.Nodup)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (hpre_all : ∀ a c, ContStep (blkBody f px b fr n) a c → a.1.nodes.val <+: c.1.nodes.val)
    (hres_lt_all : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) j bar,
      j < ps.next_bar.val → ps.bars.val[j]? = some bar →
      ∀ x ∈ bar.results.val, x.val < ar.nodes.val.length)
    (hne_res : ∀ bar ∈ s0.2.1.bars.val, bar.results.val ≠ [])
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    (hdefs_nd : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      (s3.defs.val.map (fun p => p.1.val)).Nodup)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf s0.2.1).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hcall_kind : ∀ dst m fn bargs exc ar1 (args : Aeneas.Std.Slice Std.U32),
      ∃ s3 ar2,
        certcheck_mach.path_check.instr_sym ar1 f (.CallBif dst m fn bargs exc) args = ok (s3, ar2) ∧
        (s3.kind = .Raising ∨ s3.kind = .Effect))
    (hnone_all : s1.1.nodes.val.length < BeamcProofs.SsaSym.NONE)
    (hpb_bar : ∀ (arA arB : BeamcCore.Opt.ssa_sym.sym.Arena) (psA psB : certcheck_mach.path_check.P)
        (kA : Std.Usize) (wA wB : Std.U64),
      certcheck_mach.path_check.src_row arA f px psA b kA false wA = ok (.Next, arB, psB, wB) →
      ∀ ar1 px1 ps1 key w1 r ar2 ps2 w2 bar,
      certcheck_mach.path_check.pair_barrier ar1 f px1 ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ps1.bars.val[ps1.next_bar.val]? = some bar →
      bar.results.val = r.val ∧ ar2.nodes.val <+: arB.nodes.val ∧
      (∀ x ∈ r.val, x.val < ar2.nodes.val.length))
    (hbo_res0 : ∀ ar1 px ps1 defs res hdl w1 ar2 ps2 w2 bar r0,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      res.val[0]? = some r0 → ∀ v, ar2.nodes.val[r0.val]? ≠ some (.Val v))
    (hbo_leaf : ∀ ar1 px ps1 defs res hdl w1 ar2 ps2 w2 bar j d x,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      defs.val[j]? = some d → res.val[j + 1]? = some x →
      ∀ v, ar2.nodes.val[x.val]? = some (.Val v) → d.1 = v)
    (hbra : BarResAt f pc bi s0.2.2.2.1.val s0.1 s0.2.1) :
    BarResAt f pc bi s1.2.2.2.1.val s1.1 s1.2.1 := by
  have hmono : ∀ x0 x1, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x0 x1 →
      x0.2.2.2.1.val ≤ x1.2.2.2.1.val := by
    intro x0 x1 hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @tail x y _ hxy ihy =>
      rcases x with ⟨ax, px', wx, kx, lx⟩
      rcases y with ⟨ay, py', wy, ky, ly⟩
      obtain ⟨_, -, _, _, _, _, _, _, _, ky1, -, -, -, -, hky, hye⟩ := blk_cont hxy
      simp only [Prod.mk.injEq] at hye
      obtain ⟨-, -, -, rfl, -⟩ := hye
      have hadd := UScalar.add_equiv kx 1#usize
      rw [hky] at hadd; simp at hadd; dsimp only at ihy ⊢; omega
  induction h with
  | refl => exact hbra
  | @tail mid fin hpre hstep ih =>
    rcases mid with ⟨arM, psM, wM, kM, lM⟩
    rcases fin with ⟨arF, psF, wF, kF, lF⟩
    dsimp only at hl1 hfr hnone_all ⊢
    obtain ⟨_, hlm, takes, r, ar1, ps1, w1, left1, st1, k1, htakes, hrow, hleft, -, hk1, heq⟩ :=
      blk_cont hstep
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    have hr := row_left_none (by rwa [hl1] at hleft)
    have hadd := UScalar.add_equiv kM 1#usize
    rw [hk1] at hadd; simp at hadd
    have hk_eq : kF.val = kM.val + 1 := by omega
    have hle0 := hmono _ _ hpre
    have hnt : takes = false := by
      cases takes
      · rfl
      · exact (hfr kM.val hle0 (by rw [hk_eq]; omega) (htakes.mp rfl)).elim
    subst hnt; subst hr
    have hpre_step := hpre_all _ _ hstep
    have hnone_M : arM.nodes.val.length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt hpre_step.length_le hnone_all
    have ih' := ih hlm (fun k hk1' hk2' => hfr k hk1' (by rw [hk_eq]; exact Nat.lt_succ_of_lt hk2')) hnone_M
    dsimp only at ih' ⊢
    rw [hk_eq]
    obtain ⟨hlM, hbM⟩ := blkRun_envOf_len_bars hpre hl0 hlm hne_res
    have hstep_res := barResAt_src_row_next hrow hbi hnd_fb uniq hpre_step
      (hres_lt_all arM psM)
      (fun bar hbm => hne_res bar (by rw [← hbM]; exact List.mem_of_getElem? hbm))
      hdefs_sub hdefs_nd
      (fun d hd => by rw [hlM]; exact hdefs_lt d hd)
      hdefs_vt hdefs1_cb hcall_kind
      hnone_all (hpb_bar arM arF psM ps1 kM wM wF hrow) hbo_res0 hbo_leaf ih'
    intro j bar hj hbar x v hxm hval
    exact hstep_res j bar hj hbar x v hxm hval

/-- `BarResAt` is preserved across `src_term` returning `Edge` and `bind_params` returning `true`. -/
theorem barResAt_edge_bind {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps ps1 ps2 : certcheck_mach.path_check.P} {bi k : Nat} {bu : Std.Usize} {arm : Std.U32}
    {w w1 : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[bu.val]? = some blk) (ht : BeamcProofs.RouteB.Cut.Word.EdgeTerm blk.term)
    (hterm : certcheck_mach.path_check.src_term ar f px ps bu arm w = ok (.Edge t a, ar1, ps1, w1))
    (hbind : certcheck_mach.path_check.bind_params f ps1 t a.deref = ok (true, ps2))
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (hpre : ar.nodes.val <+: ar1.nodes.val)
    (hres_lt : ∀ j bar, j < ps.next_bar.val → ps.bars.val[j]? = some bar →
      ∀ x ∈ bar.results.val, x.val < ar.nodes.val.length)
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    (hkind_disj : ∀ ins0 ar1 s3 ar2 args ar1' s3' ar2' args',
      certcheck_mach.path_check.instr_sym ar1 f ins0 args = ok (s3, ar2) →
      certcheck_mach.path_check.instr_sym ar1' f ins0 args' = ok (s3', ar2') →
      (s3.kind = .Raising ∨ s3.kind = .Effect) →
      (s3'.kind = .Marker ∨ s3'.kind = .Pure) → False)
    (hbra : BarResAt f pc bi k ar ps) :
    BarResAt f pc (bi + 1) 0 ar1 ps2 := by
  have hkept := (BeamcProofs.SsaSym.Ext.src_term_edge hterm hb).1
  have hbars1 : ps1.bars = ps.bars := congrArg (fun x => x.2.2.1.1.1) hkept
  have hnb1 : ps1.next_bar = ps.next_bar := congrArg (fun x => x.2.1) hkept
  obtain ⟨tblk, htblk, -, -, -, hkept2, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec hbind
  have hbars2 : ps2.bars = ps1.bars := congrArg (fun x => x.2.2.2.2.1) hkept2
  have hnb2 : ps2.next_bar = ps1.next_bar := congrArg (fun x => x.2.2.2.2.2.1) hkept2
  intro j bar hj hbar x v hxm hval1
  rw [hbars2, hbars1] at hbar
  rw [hnb2, hnb1] at hj
  have hlt := hres_lt j bar hj hbar x hxm
  have hval : ar.nodes.val[x.val]? = some (.Val v) := by
    cases hg : ar.nodes.val[x.val]? with
    | none => rw [List.getElem?_eq_none_iff] at hg; omega
    | some n =>
      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
      rw [hval1] at this; cases this; rfl
  obtain ⟨henv, hne, bi0, b0, k0, sb0, ins0, hord, hbi0, hb0, hk0, hv0, hkind0⟩ :=
    hbra j bar hj hbar x v hxm hval
  have he_bind := (bind_params_env_readable_frame hbind (w := v)
    (fun tblk' htblk' => uniqueDefs_param_ne uniq hb0 hk0 hv0 htblk')).1
  have he_term := (src_term_edge_env_readable_frame hb hterm hdefs_sub (v := v.val)
    (fun t0 sb ins hsb hins d hd hpure => by
      obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.mp hins
      by_cases hne : b0 ≠ t0 ∨ k0 ≠ k1
      · exact uniqueDefs_instr_ne uniq hb0 hk0 hv0 hsb hk1 hne d hd
      · push_neg at hne
        obtain ⟨rfl, rfl⟩ := hne
        rw [hb0] at hsb; cases hsb
        rw [hk0] at hk1; cases hk1
        obtain ⟨a1, s1, a2, ag1, hi1, hk_re⟩ := hkind0
        obtain ⟨a1', s1', a2', ag1', hi1', hk_mp⟩ := hpure
        exact (hkind_disj ins0 a1 s1 a2 ag1 a1' s1' a2' ag1' hi1 hi1' hk_re hk_mp).elim)).1
  refine ⟨he_bind.trans (he_term.trans henv), hne, bi0, b0, k0, sb0, ins0, ?_, hbi0, hb0, hk0, hv0, hkind0⟩
  rcases hord with h | ⟨rfl, -⟩
  · exact .inl (by omega)
  · exact .inl (by omega)

/-- `BarResAt` is preserved across a taken `src_row` returning `RowOut.Left t a`. -/
theorem barResAt_src_row_taken {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {bi : Nat} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w'))
    (hbi : pc.f_blocks.val[bi]?.map (·.val) = some b.val)
    (hnd_fb : pc.f_blocks.val.Nodup)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (hres_lt : ∀ j bar, j < ps.next_bar.val → ps.bars.val[j]? = some bar →
      ∀ x ∈ bar.results.val, x.val < ar.nodes.val.length)
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    (hpb_bar : ∀ ar1 px1 ps1 key w1 r ar2 ps2 w2 bar,
      certcheck_mach.path_check.pair_barrier ar1 f px1 ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ps1.bars.val[ps1.next_bar.val]? = some bar →
      bar.results.val = r.val ∧ ar2.nodes.val <+: ar'.nodes.val ∧
      (∀ x ∈ r.val, x.val < ar2.nodes.val.length))
    (hrn_taken_no_val : ∀ ar3 defs r,
      certcheck_mach.path_check.results_named ar3 defs r true = ok true →
      ∀ x ∈ r.val, ∀ v, ar3.nodes.val[x.val]? ≠ some (.Val v))
    (hbo_taken_no_val : ∀ ar3 ps1 px1 defs r t1 w1 ar4 ps2 w2 bar,
      certcheck_mach.path_check.prim_bo_row ar3 ps1 px1 defs r t1 true w1 =
        ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar4, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = r.val →
      ∀ x ∈ r.val, ∀ v, ar4.nodes.val[x.val]? ≠ some (.Val v))
    (hcleared_frame : ∀ ar3 ps1 px1 defs r t1 w1 ar4 ps2 w2 (v : Nat),
      certcheck_mach.path_check.prim_bo_row ar3 ps1 px1 defs r t1 true w1 =
          ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar4, ps2, w2) →
        ((∀ d ∈ defs.val, d.1.val ≠ v) → (BeamcProofs.SsaSym.Ext.envOf ps2)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v]?) ∧
        ps2.bars = ps1.bars ∧ ps2.next_bar = ps1.next_bar)
    (hexc_frame : ∀ ar0 px1 ps0 b0 k0 w0 t0 a0 ar'0 ps'0 w'0
        (ins0 : BeamcCore.Opt.ssa.SsaInstr) (s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym) ar2 (v : Nat),
      certcheck_mach.path_check.src_row ar0 f px1 ps0 b0 k0 true w0 = ok (.Left t0 a0, ar'0, ps'0, w'0) →
      BeamcProofs.SsaSym.Ext.TakenExc f px1 ps0 w0 ins0 s3 ar2 ar'0 ps'0 w'0 t0 →
      ((∀ d ∈ s3.defs.val, d.1.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf ps'0)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps0)[v]?) ∧
      ps'0.bars = ps0.bars ∧ ps'0.next_bar.val = ps0.next_bar.val + 1)
    (hbra : BarResAt f pc bi k.val ar ps) :
    BarResAt f pc bi (k.val + 1) ar' ps' := by
  obtain ⟨blk, ins, uses, args, ar1, hblk, hins, -, -, -, -, -, s3, ar2, hsym, -, hcases, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  rcases hcases with hto | hte | htp
  · rcases hto with ⟨-, _, _, _, ps1, -, hndec, -, -, -, dv, hpush, rfl⟩
    have hbars_eq : ({ ps1 with decided := dv } : certcheck_mach.path_check.P).bars = ps.bars := by
      obtain ⟨_, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hndec; rfl
    have hnb_eq : ({ ps1 with decided := dv } : certcheck_mach.path_check.P).next_bar = ps.next_bar := by
      obtain ⟨_, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hndec; rfl
    have henv_eq : BeamcProofs.SsaSym.Ext.envOf { ps1 with decided := dv } =
        BeamcProofs.SsaSym.Ext.envOf ps := by
      obtain ⟨_, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hndec; rfl
    intro j bar hj hbar x v hxm hval1
    rw [hbars_eq] at hbar; rw [hnb_eq] at hj
    have hlt := hres_lt j bar hj hbar x hxm
    have hval : ar.nodes.val[x.val]? = some (.Val v) := by
      cases hg : ar.nodes.val[x.val]? with
      | none => rw [List.getElem?_eq_none_iff] at hg; omega
      | some n =>
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
        rw [hval1] at this; cases this; rfl
    obtain ⟨henv, hne, bi0, b0, k0, sb0, ins0, hord, hbi0, hb0, hk0, hv0, hkind0⟩ :=
      hbra j bar hj hbar x v hxm hval
    refine ⟨?_, hne, bi0, b0, k0, sb0, ins0, ?_, hbi0, hb0, hk0, hv0, hkind0⟩
    · rw [henv_eq]; exact henv
    · rcases hord with h1 | ⟨rfl, h2⟩
      · exact .inl h1
      · exact .inr ⟨rfl, by omega⟩
  · have hte_keep := hte
    rcases hte with ⟨-, -, key, r, ar3, ps1, w1, ps2, -, hpb, -, -, hrn, hexc, hclr⟩
    have hnb1 := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨_, _, hps1_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
    have hbars1 : ps1.bars = ps.bars := by rw [hps1_eq]
    have hbars_eq : ps'.bars = ps.bars :=
      (hexc_frame ar px ps b k w t a ar' ps' w' ins s3 ar2 0 h hte_keep).2.1
    have hcur_eq : ps'.next_bar.val = ps.next_bar.val + 1 :=
      (hexc_frame ar px ps b k w t a ar' ps' w' ins s3 ar2 0 h hte_keep).2.2
    intro j bar hj hbar x v hxm hval1
    rw [hbars_eq] at hbar
    by_cases hjm : j < ps.next_bar.val
    · have hlt := hres_lt j bar hjm hbar x hxm
      have hval : ar.nodes.val[x.val]? = some (.Val v) := by
        cases hg : ar.nodes.val[x.val]? with
        | none => rw [List.getElem?_eq_none_iff] at hg; omega
        | some n =>
          have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
          rw [hval1] at this; cases this; rfl
      obtain ⟨henv, hne, bi0, b0, k0, sb0, ins0, hord, hbi0, hb0, hk0, hv0, hkind0⟩ :=
        hbra j bar hjm hbar x v hxm hval
      have hne_blk_k : b0 ≠ b.val ∨ k0 ≠ k.val := by
        rcases hord with hlt_bi | ⟨hbi_eq, hlt_k⟩
        · left; intro heq
          subst heq
          obtain ⟨u0, hu0, hv0⟩ := Option.map_eq_some_iff.mp hbi0
          obtain ⟨u1, hu1, hv1⟩ := Option.map_eq_some_iff.mp hbi
          have hlt0 := (List.getElem?_eq_some_iff.mp hu0).1
          have hlt1 := (List.getElem?_eq_some_iff.mp hu1).1
          have hge0 := (List.getElem?_eq_some_iff.mp hu0).2
          have hge1 := (List.getElem?_eq_some_iff.mp hu1).2
          have hfin := (List.nodup_iff_injective_getElem.mp hnd_fb) (a₁ := ⟨bi0, hlt0⟩) (a₂ := ⟨bi, hlt1⟩) (by
            apply UScalar.eq_of_val_eq
            dsimp only
            rw [hge0, hge1, hv0, hv1])
          have : bi0 = bi := congrArg Fin.val hfin
          omega
        · right; omega
      have hdisj : ∀ d ∈ s3.defs.val, d.1.val ≠ v.val := fun d hd =>
        uniqueDefs_instr_ne uniq hb0 hk0 hv0 hblk hins hne_blk_k d.1 (hdefs_sub _ _ _ _ _ hsym d hd)
      obtain ⟨henv_step, -, -⟩ := hexc_frame ar px ps b k w t a ar' ps' w' ins s3 ar2 v.val h hte_keep
      have henv_eq_v := henv_step hdisj
      refine ⟨?_, hne, bi0, b0, k0, sb0, ins0, ?_, hbi0, hb0, hk0, hv0, hkind0⟩
      · rw [henv_eq_v]; exact henv
      · rcases hord with h1 | ⟨rfl, h2⟩
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
    · have hj_eq : j = ps.next_bar.val := by omega
      subst hj_eq
      obtain ⟨hbr_eq, hpre_pb, hlt_r⟩ := hpb_bar ar2 px ps key w r ar3 ps1 w1 bar hpb hbar
      rw [hbr_eq] at hxm
      have hlt_x := hlt_r x hxm
      have hval3 : ar3.nodes.val[x.val]? = some (.Val v) := by
        cases hg : ar3.nodes.val[x.val]? with
        | none => rw [List.getElem?_eq_none_iff] at hg; omega
        | some n =>
          have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_pb hg
          rw [hval1] at this; cases this; rfl
      exact (hrn_taken_no_val ar3 s3.defs.deref r.deref hrn x (by simpa [BeamcProofs.Ssa.deref_val] using hxm) v hval3).elim
  · rcases htp with ⟨-, -, key, r, ar3, ps1, w1, -, hpb, -, -, hbo⟩
    have hnb1 := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨_, _, hps1_eq⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
    have hbars1 : ps1.bars = ps.bars := by rw [hps1_eq]
    have hbo_kept := hcleared_frame ar3 ps1 px s3.defs.deref r.deref t w1 ar' ps' w'
    have hbars_eq : ps'.bars = ps.bars := by
      rw [(hbo_kept 0 hbo).2.1, hbars1]
    have hnb_eq : ps'.next_bar.val = ps.next_bar.val + 1 := by
      rw [(hbo_kept 0 hbo).2.2]; exact hnb1.1
    intro j bar hj hbar x v hxm hval1
    rw [hbars_eq] at hbar
    by_cases hjm : j < ps.next_bar.val
    · have hlt := hres_lt j bar hjm hbar x hxm
      have hval : ar.nodes.val[x.val]? = some (.Val v) := by
        cases hg : ar.nodes.val[x.val]? with
        | none => rw [List.getElem?_eq_none_iff] at hg; omega
        | some n =>
          have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hg
          rw [hval1] at this; cases this; rfl
      obtain ⟨henv, hne, bi0, b0, k0, sb0, ins0, hord, hbi0, hb0, hk0, hv0, hkind0⟩ :=
        hbra j bar hjm hbar x v hxm hval
      have hne_blk_k : b0 ≠ b.val ∨ k0 ≠ k.val := by
        rcases hord with hlt_bi | ⟨hbi_eq, hlt_k⟩
        · left; intro heq
          subst heq
          obtain ⟨u0, hu0, hv0⟩ := Option.map_eq_some_iff.mp hbi0
          obtain ⟨u1, hu1, hv1⟩ := Option.map_eq_some_iff.mp hbi
          have hlt0 := (List.getElem?_eq_some_iff.mp hu0).1
          have hlt1 := (List.getElem?_eq_some_iff.mp hu1).1
          have hge0 := (List.getElem?_eq_some_iff.mp hu0).2
          have hge1 := (List.getElem?_eq_some_iff.mp hu1).2
          have hfin := (List.nodup_iff_injective_getElem.mp hnd_fb) (a₁ := ⟨bi0, hlt0⟩) (a₂ := ⟨bi, hlt1⟩) (by
            apply UScalar.eq_of_val_eq
            dsimp only
            rw [hge0, hge1, hv0, hv1])
          have : bi0 = bi := congrArg Fin.val hfin
          omega
        · right; omega
      have hdisj : ∀ d ∈ s3.defs.val, d.1.val ≠ v.val := fun d hd =>
        uniqueDefs_instr_ne uniq hb0 hk0 hv0 hblk hins hne_blk_k d.1 (hdefs_sub _ _ _ _ _ hsym d hd)
      obtain ⟨henv_step, -, -⟩ := hbo_kept v.val hbo
      have henv_eq_v := henv_step (by simpa [BeamcProofs.Ssa.deref_val] using hdisj)
      have henv_pb : (BeamcProofs.SsaSym.Ext.envOf ps1)[v.val]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v.val]? := by
        obtain ⟨_, _, hps1_eq'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        simp [BeamcProofs.SsaSym.Ext.envOf, hps1_eq']
      refine ⟨?_, hne, bi0, b0, k0, sb0, ins0, ?_, hbi0, hb0, hk0, hv0, hkind0⟩
      · rw [henv_eq_v, henv_pb]; exact henv
      · rcases hord with h1 | ⟨rfl, h2⟩
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
    · have hj_eq : j = ps.next_bar.val := by omega
      subst hj_eq
      obtain ⟨hbr_eq, -, -⟩ := hpb_bar ar2 px ps key w r ar3 ps1 w1 bar hpb hbar
      have hbar1 : bar ∈ ps1.bars.val := by
        obtain ⟨_, _, hps1_eq'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hpb
        have hb1 : ps1.bars = ps.bars := congrArg (·.bars) hps1_eq'
        rw [hb1]; exact List.mem_of_getElem? hbar
      have hbr_eq' : bar.results.val = (r.deref).val := by
        simpa [BeamcProofs.Ssa.deref_val] using hbr_eq
      rw [hbr_eq] at hxm
      exact (hbo_taken_no_val ar3 ps1 px s3.defs.deref r.deref t w1 ar' ps' w' bar hbo hbar1 hbr_eq' x
        (by simpa [BeamcProofs.Ssa.deref_val] using hxm) v hval1).elim

/-- `BarResAt` is preserved across `src_block` returning `more = true` (not `Bad`). -/
theorem barResAt_src_block_more {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w'))
    (nb : ∀ x, o ≠ .Bad x)
    (hnd_fb : pc.f_blocks.val.Nodup)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (hpre_blk : ∀ (b : Std.Usize) (fr : Std.U32) (n : Std.Usize) a c,
      ContStep (blkBody f px b fr n) a c → a.1.nodes.val <+: c.1.nodes.val)
    (hpre_term : ∀ ar1 ps1 b i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 b i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ar1.nodes.val <+: ar2.nodes.val)
    (hres_lt_all : ∀ (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (ps0 : certcheck_mach.path_check.P) j bar,
      j < ps0.next_bar.val → ps0.bars.val[j]? = some bar →
      ∀ x ∈ bar.results.val, x.val < ar0.nodes.val.length)
    (hne_res : ∀ bar ∈ ps.bars.val, bar.results.val ≠ [])
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    (hdefs_nd : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      (s3.defs.val.map (fun p => p.1.val)).Nodup)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf ps).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hcall_kind : ∀ dst m fn bargs exc ar1 (args : Aeneas.Std.Slice Std.U32),
      ∃ s3 ar2,
        certcheck_mach.path_check.instr_sym ar1 f (.CallBif dst m fn bargs exc) args = ok (s3, ar2) ∧
        (s3.kind = .Raising ∨ s3.kind = .Effect))
    (hnone_all : ar'.nodes.val.length < BeamcProofs.SsaSym.NONE)
    (hpb_bar : ∀ (arA arB : BeamcCore.Opt.ssa_sym.sym.Arena) (psA psB : certcheck_mach.path_check.P)
        (b : Std.Usize) (kA : Std.Usize) (tk : Bool) (wA wB : Std.U64) (ro : certcheck_mach.path_check.RowOut),
      certcheck_mach.path_check.src_row arA f px psA b kA tk wA = ok (ro, arB, psB, wB) →
      ∀ ar1 px1 ps1 key w1 r ar2 ps2 w2 bar,
      certcheck_mach.path_check.pair_barrier ar1 f px1 ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ps1.bars.val[ps1.next_bar.val]? = some bar →
      bar.results.val = r.val ∧ ar2.nodes.val <+: arB.nodes.val ∧
      (∀ x ∈ r.val, x.val < ar2.nodes.val.length))
    (hbo_res0 : ∀ ar1 px1 ps1 defs res hdl w1 ar2 ps2 w2 bar r0,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px1 defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      res.val[0]? = some r0 → ∀ v, ar2.nodes.val[r0.val]? ≠ some (.Val v))
    (hbo_leaf : ∀ ar1 px1 ps1 defs res hdl w1 ar2 ps2 w2 bar j d x,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px1 defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      defs.val[j]? = some d → res.val[j + 1]? = some x →
      ∀ v, ar2.nodes.val[x.val]? = some (.Val v) → d.1 = v)
    (hrn_taken_no_val : ∀ ar3 defs r,
      certcheck_mach.path_check.results_named ar3 defs r true = ok true →
      ∀ x ∈ r.val, ∀ v, ar3.nodes.val[x.val]? ≠ some (.Val v))
    (hbo_taken_no_val : ∀ ar3 ps1 px1 defs r t1 w1 ar4 ps2 w2 bar,
      certcheck_mach.path_check.prim_bo_row ar3 ps1 px1 defs r t1 true w1 =
        ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar4, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = r.val →
      ∀ x ∈ r.val, ∀ v, ar4.nodes.val[x.val]? ≠ some (.Val v))
    (hcleared_frame : ∀ ar3 ps1 px1 defs r t1 w1 ar4 ps2 w2 (v : Nat),
      certcheck_mach.path_check.prim_bo_row ar3 ps1 px1 defs r t1 true w1 =
          ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar4, ps2, w2) →
        ((∀ d ∈ defs.val, d.1.val ≠ v) → (BeamcProofs.SsaSym.Ext.envOf ps2)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v]?) ∧
        ps2.bars = ps1.bars ∧ ps2.next_bar = ps1.next_bar)
    (hexc_frame : ∀ ar0 px1 ps0 b0 k0 w0 t0 a0 ar'0 ps'0 w'0
        (ins0 : BeamcCore.Opt.ssa.SsaInstr) (s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym) ar2 (v : Nat),
      certcheck_mach.path_check.src_row ar0 f px1 ps0 b0 k0 true w0 = ok (.Left t0 a0, ar'0, ps'0, w'0) →
      BeamcProofs.SsaSym.Ext.TakenExc f px1 ps0 w0 ins0 s3 ar2 ar'0 ps'0 w'0 t0 →
      ((∀ d ∈ s3.defs.val, d.1.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf ps'0)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps0)[v]?) ∧
      ps'0.bars = ps0.bars ∧ ps'0.next_bar.val = ps0.next_bar.val + 1)
    (hkind_disj : ∀ ins0 ar1 s3 ar2 args ar1' s3' ar2' args',
      certcheck_mach.path_check.instr_sym ar1 f ins0 args = ok (s3, ar2) →
      certcheck_mach.path_check.instr_sym ar1' f ins0 args' = ok (s3', ar2') →
      (s3.kind = .Raising ∨ s3.kind = .Effect) →
      (s3'.kind = .Marker ∨ s3'.kind = .Pure) → False)
    (hbra : BarResAt f pc bi.val 0 ar ps) :
    BarResAt f pc (bi.val + 1) 0 ar' ps' := by
  obtain ⟨b, ps2, body, tail⟩ := src_block_spec h nb
  rcases tail with ⟨t, a, ho_eq, ⟨-, -, -, hbind⟩ | ⟨hfalse, -⟩⟩ | ⟨-, hfalse, -⟩
  swap
  · cases hfalse
  swap
  · cases hfalse
  obtain ⟨hbi_lt, arm, sb, fr, nfail, ar1, ps1, w1, left, k1, hbv, -, hsb, hfr_eq, -, chain, -, hmid⟩ := body
  have hbi_map : pc.f_blocks.val[bi.val]?.map (·.val) = some b.val := by
    rw [List.getElem?_eq_getElem hbi_lt]; simp [hbv]
  have hpre_chain : ∀ a c, Relation.ReflTransGen (ContStep (blkBody f px b fr (alloc.vec.Vec.len sb.instrs))) a c →
      a.1.nodes.val <+: c.1.nodes.val := by
    intro a c hcc
    induction hcc with
    | refl => exact List.prefix_refl _
    | @tail m f' _ hs ih => exact ih.trans (hpre_blk b fr _ m f' hs)
  have hfr_none : ∀ (s0 : BState),
      Relation.ReflTransGen (ContStep (blkBody f px b fr (alloc.vec.Vec.len sb.instrs)))
        (ar, ps, w, 0#usize, none) s0 →
      s0.2.2.2.2 = none →
      ∀ kk, 0 ≤ kk → kk < s0.2.2.2.1.val → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = kk) := by
    intro s0 hch hl0 kk _ hk
    induction hch with
    | refl => simp at hk
    | @tail m fin hpre_m hstep ih =>
      rcases m with ⟨arM, psM, wM, kM, lM⟩
      rcases fin with ⟨arF, psF, wF, kF, lF⟩
      dsimp only at hl0 hk
      obtain ⟨_, hlm, takes, r, _, _, _, _, _, k2, htakes, hrow, hleft, -, hk2, heq⟩ := blk_cont hstep
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      have hadd := UScalar.add_equiv kM 1#usize
      rw [hk2] at hadd; simp at hadd
      have hr := row_left_none (by rwa [hl0] at hleft)
      have hnt : takes = false := by
        cases takes
        · rfl
        · exact absurd (hr ▸ hrow) BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
      intro hfr_kk
      by_cases hlt : kk < kM.val
      · exact ih hlm hlt hfr_kk
      · have hk_eq : kk = kM.val := by omega
        subst hk_eq
        have : takes = true := htakes.mpr hfr_kk
        simp [hnt] at this
  have hpre_bind : ar1.nodes.val <+: ar'.nodes.val := by
    rcases hmid with ⟨-, har_eq, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, hterm⟩, -, -⟩
    · subst har_eq; exact List.prefix_refl _
    · exact hpre_term ar1 ps1 b i2 w1 t a ar' ps3 w' (by rwa [ho_eq] at hterm)
  have hbind_step : ∀ (k0 : Nat) (arX : BeamcCore.Opt.ssa_sym.sym.Arena) (psX : certcheck_mach.path_check.P),
      arX.nodes.val = ar'.nodes.val → psX.bars = ps2.bars → psX.next_bar = ps2.next_bar →
      (BeamcProofs.SsaSym.Ext.envOf psX) = (BeamcProofs.SsaSym.Ext.envOf ps2) →
      BarResAt f pc bi.val k0 arX psX → BarResAt f pc (bi.val + 1) 0 ar' ps' := by
    intro k0 arX psX harX hbarsX hnbX henvX hbraX
    obtain ⟨tblk, htblk, -, -, -, hkept2, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec hbind
    have hbars2 : ps'.bars = ps2.bars := congrArg (fun x => x.2.2.2.2.1) hkept2
    have hnb2 : ps'.next_bar = ps2.next_bar := congrArg (fun x => x.2.2.2.2.2.1) hkept2
    intro j bar hj hbar x v hxm hval1
    rw [hbars2, ← hbarsX] at hbar
    rw [hnb2, ← hnbX] at hj
    have hvalX : arX.nodes.val[x.val]? = some (.Val v) := by rwa [harX]
    obtain ⟨henv, hne, bi0, b0, k0', sb0, ins0, hord, hbi0, hb0, hk0', hv0, hkind0⟩ :=
      hbraX j bar hj hbar x v hxm hvalX
    have he_bind := (bind_params_env_readable_frame hbind (w := v)
      (fun tblk' htblk' => uniqueDefs_param_ne uniq hb0 hk0' hv0 htblk')).1
    refine ⟨?_, hne, bi0, b0, k0', sb0, ins0, ?_, hbi0, hb0, hk0', hv0, hkind0⟩
    · rw [he_bind, ← henvX]; exact henv
    · rcases hord with h1 | ⟨rfl, -⟩ <;> exact .inl (by omega)
  rcases hmid with ⟨hl, har_eq, hps_eq, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, hps_eq⟩
  · rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, hpre_m, hlast⟩
    · simp only [Prod.mk.injEq] at e
      cases e.2.2.2.2.symm.trans hl
    · rcases mid with ⟨arM, psM, wM, kM, lM⟩
      obtain ⟨_, hlm, takes, r, arR, psR, wR, leftR, stR, kR, htakes, hrow, hleft, -, hkR, heq⟩ :=
        blk_cont hlast
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      have hnone_M : arM.nodes.val.length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt ((hpre_blk b fr _ _ _ hlast).length_le) (by rw [← har_eq]; exact hnone_all)
      have hbraM := barResAt_blkRun hpre_m rfl hlm (hfr_none _ hpre_m hlm)
        hbi_map hnd_fb uniq (hpre_blk b fr _) hres_lt_all hne_res
        hdefs_sub hdefs_nd hdefs_lt hdefs_vt hdefs1_cb hcall_kind hnone_M
        (fun arA arB psA psB kA wA wB hrw => hpb_bar arA arB psA psB b kA false wA wB .Next hrw)
        hbo_res0 hbo_leaf hbra
      have hleft' : certcheck_mach.path_check.row_left r = ok (some o) := by rwa [hl] at hleft
      rw [ho_eq] at hleft'
      cases takes
      · cases r with
        | Next => simp [certcheck_mach.path_check.row_left] at hleft'
        | Bad e => simp [certcheck_mach.path_check.row_left] at hleft'
        | Left t' a' => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
      · cases r with
        | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
        | Bad e => simp [certcheck_mach.path_check.row_left] at hleft'
        | Left t' a' =>
          have hbraR := barResAt_src_row_taken hrow hbi_map hnd_fb uniq (hpre_blk b fr _ _ _ hlast)
            (hres_lt_all arM psM) hdefs_sub
            (hpb_bar arM ar1 psM psR b kM true wM w1 (.Left t' a') hrow)
            hrn_taken_no_val hbo_taken_no_val hcleared_frame hexc_frame hbraM
          exact hbind_step (kM.val + 1) ar1 { psR with step := stR } (congrArg (fun a => a.nodes.val) har_eq.symm)
            (by rw [hps_eq]) (by rw [hps_eq]) (by rw [hps_eq])
            (fun j bar hj hbar x v hxm hval => hbraR j bar hj hbar x v hxm hval)
  · have hnone_1 : ar1.nodes.val.length < BeamcProofs.SsaSym.NONE :=
      Nat.lt_of_le_of_lt hpre_bind.length_le hnone_all
    have hbra1 := barResAt_blkRun chain rfl hl (hfr_none _ chain hl)
      hbi_map hnd_fb uniq (hpre_blk b fr _) hres_lt_all hne_res
      hdefs_sub hdefs_nd hdefs_lt hdefs_vt hdefs1_cb hcall_kind hnone_1
      (fun arA arB psA psB kA wA wB hrw => hpb_bar arA arB psA psB b kA false wA wB .Next hrw)
      hbo_res0 hbo_leaf hbra
    have hterm_edge : certcheck_mach.path_check.src_term ar1 f px ps1 b i2 w1 = ok (.Edge t a, ar', ps3, w') := by
      rwa [ho_eq] at hterm
    have hkept_term := (BeamcProofs.SsaSym.Ext.src_term_edge hterm_edge hsb).1
    have hbars3 : ps3.bars = ps1.bars := congrArg (fun x => x.2.2.1.1.1) hkept_term
    have hnb3 : ps3.next_bar = ps1.next_bar := congrArg (fun x => x.2.1) hkept_term
    obtain ⟨tblk, htblk, -, -, -, hkept2, -, -, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec (by rw [hps_eq] at hbind; exact hbind)
    have hbars2 : ps'.bars = ps3.bars := by
      simpa [hps_eq] using congrArg (fun x => x.2.2.2.2.1) hkept2
    have hnb2 : ps'.next_bar = ps3.next_bar := by
      simpa [hps_eq] using congrArg (fun x => x.2.2.2.2.2.1) hkept2
    intro j bar hj hbar x v hxm hval1
    rw [hbars2, hbars3] at hbar
    rw [hnb2, hnb3] at hj
    have hlt := hres_lt_all ar1 ps1 j bar hj hbar x hxm
    have hval : ar1.nodes.val[x.val]? = some (.Val v) := by
      cases hg : ar1.nodes.val[x.val]? with
      | none => rw [List.getElem?_eq_none_iff] at hg; omega
      | some n =>
        have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre_bind hg
        rw [hval1] at this; cases this; rfl
    obtain ⟨henv, hne, bi0, b0, k0, sb0, ins0, hord, hbi0, hb0, hk0, hv0, hkind0⟩ :=
      hbra1 j bar hj hbar x v hxm hval
    have he_bind := (bind_params_env_readable_frame (by rw [hps_eq] at hbind; exact hbind) (w := v)
      (fun tblk' htblk' => uniqueDefs_param_ne uniq hb0 hk0 hv0 htblk')).1
    have he_term := (src_term_edge_env_readable_frame hsb hterm_edge hdefs_sub (v := v.val)
      (fun t0 sb' ins hsb' hins d hd hpure => by
        obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hins
        by_cases hne : b0 ≠ t0 ∨ k0 ≠ k'
        · exact uniqueDefs_instr_ne uniq hb0 hk0 hv0 hsb' hk' hne d hd
        · push_neg at hne
          obtain ⟨rfl, rfl⟩ := hne
          rw [hb0] at hsb'; cases hsb'
          rw [hk0] at hk'; cases hk'
          obtain ⟨a1, s1, a2, ag1, hi1, hk_re⟩ := hkind0
          obtain ⟨a1', s1', a2', ag1', hi1', hk_mp⟩ := hpure
          exact (hkind_disj ins0 a1 s1 a2 ag1 a1' s1' a2' ag1' hi1 hi1' hk_re hk_mp).elim)).1
    refine ⟨?_, hne, bi0, b0, k0, sb0, ins0, ?_, hbi0, hb0, hk0, hv0, hkind0⟩
    · rw [he_bind]
      change (BeamcProofs.SsaSym.Ext.envOf ps3)[v.val]? = some x.val
      rw [he_term]; exact henv
    · rcases hord with h1 | ⟨rfl, -⟩ <;> exact .inl (by omega)

/-- Along a `walkBody` run whose final state is not `Bad`, `BarResAt` is preserved. -/
theorem barResAt_walkRun {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {x0 xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hnd_fb : pc.f_blocks.val.Nodup)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (hpre_blk : ∀ (b : Std.Usize) (fr : Std.U32) (n : Std.Usize) a c,
      ContStep (blkBody f px b fr n) a c → a.1.nodes.val <+: c.1.nodes.val)
    (hpre_term : ∀ ar1 ps1 b i2 w1 t a ar2 ps3 w2,
      certcheck_mach.path_check.src_term ar1 f px ps1 b i2 w1 = ok (.Edge t a, ar2, ps3, w2) →
      ar1.nodes.val <+: ar2.nodes.val)
    (hres_lt_all : ∀ (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (ps0 : certcheck_mach.path_check.P) j bar,
      j < ps0.next_bar.val → ps0.bars.val[j]? = some bar →
      ∀ x ∈ bar.results.val, x.val < ar0.nodes.val.length)
    (hne_res : ∀ bar ∈ x0.2.1.bars.val, bar.results.val ≠ [])
    (hdefs_sub : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1 ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins)
    (hdefs_nd : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      (s3.defs.val.map (fun p => p.1.val)).Nodup)
    (hdefs_lt : ∀ d : BeamcCore.Opt.ssa.ValId,
      d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf x0.2.1).length)
    (hdefs_vt : ∀ ar1 s3 ar2 ins args,
      certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2) →
      ∀ d ∈ s3.defs.val, d.1.val < f.val_types.val.length)
    (hdefs1_cb : ∀ dst m fn bargs exc ar3 s ar'' (args : Aeneas.Std.Slice Std.U32),
      certcheck_mach.path_check.instr_sym ar3 f (.CallBif dst m fn bargs exc) args = ok (s, ar'') →
      s.defs.val.map (·.1) = [dst])
    (hcall_kind : ∀ dst m fn bargs exc ar1 (args : Aeneas.Std.Slice Std.U32),
      ∃ s3 ar2,
        certcheck_mach.path_check.instr_sym ar1 f (.CallBif dst m fn bargs exc) args = ok (s3, ar2) ∧
        (s3.kind = .Raising ∨ s3.kind = .Effect))
    (hnone_all : ∀ a, Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 a →
      a.1.nodes.val.length < BeamcProofs.SsaSym.NONE)
    (hpb_bar : ∀ (arA arB : BeamcCore.Opt.ssa_sym.sym.Arena) (psA psB : certcheck_mach.path_check.P)
        (b : Std.Usize) (kA : Std.Usize) (tk : Bool) (wA wB : Std.U64) (ro : certcheck_mach.path_check.RowOut),
      certcheck_mach.path_check.src_row arA f px psA b kA tk wA = ok (ro, arB, psB, wB) →
      ∀ ar1 px1 ps1 key w1 r ar2 ps2 w2 bar,
      certcheck_mach.path_check.pair_barrier ar1 f px1 ps1 key w1 = ok (some r, ar2, ps2, w2) →
      ps1.bars.val[ps1.next_bar.val]? = some bar →
      bar.results.val = r.val ∧ ar2.nodes.val <+: arB.nodes.val ∧
      (∀ x ∈ r.val, x.val < ar2.nodes.val.length))
    (hbo_res0 : ∀ ar1 px1 ps1 defs res hdl w1 ar2 ps2 w2 bar r0,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px1 defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      res.val[0]? = some r0 → ∀ v, ar2.nodes.val[r0.val]? ≠ some (.Val v))
    (hbo_leaf : ∀ ar1 px1 ps1 defs res hdl w1 ar2 ps2 w2 bar j d x,
      certcheck_mach.path_check.prim_bo_row ar1 ps1 px1 defs res hdl false w1 = ok (.Next, ar2, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = res.val →
      defs.val[j]? = some d → res.val[j + 1]? = some x →
      ∀ v, ar2.nodes.val[x.val]? = some (.Val v) → d.1 = v)
    (hrn_taken_no_val : ∀ ar3 defs r,
      certcheck_mach.path_check.results_named ar3 defs r true = ok true →
      ∀ x ∈ r.val, ∀ v, ar3.nodes.val[x.val]? ≠ some (.Val v))
    (hbo_taken_no_val : ∀ ar3 ps1 px1 defs r t1 w1 ar4 ps2 w2 bar,
      certcheck_mach.path_check.prim_bo_row ar3 ps1 px1 defs r t1 true w1 =
        ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar4, ps2, w2) →
      bar ∈ ps1.bars.val → bar.results.val = r.val →
      ∀ x ∈ r.val, ∀ v, ar4.nodes.val[x.val]? ≠ some (.Val v))
    (hcleared_frame : ∀ ar3 ps1 px1 defs r t1 w1 ar4 ps2 w2 (v : Nat),
      certcheck_mach.path_check.prim_bo_row ar3 ps1 px1 defs r t1 true w1 =
          ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar4, ps2, w2) →
        ((∀ d ∈ defs.val, d.1.val ≠ v) → (BeamcProofs.SsaSym.Ext.envOf ps2)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps1)[v]?) ∧
        ps2.bars = ps1.bars ∧ ps2.next_bar = ps1.next_bar)
    (hexc_frame : ∀ ar0 px1 ps0 b0 k0 w0 t0 a0 ar'0 ps'0 w'0
        (ins0 : BeamcCore.Opt.ssa.SsaInstr) (s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym) ar2 (v : Nat),
      certcheck_mach.path_check.src_row ar0 f px1 ps0 b0 k0 true w0 = ok (.Left t0 a0, ar'0, ps'0, w'0) →
      BeamcProofs.SsaSym.Ext.TakenExc f px1 ps0 w0 ins0 s3 ar2 ar'0 ps'0 w'0 t0 →
      ((∀ d ∈ s3.defs.val, d.1.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf ps'0)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps0)[v]?) ∧
      ps'0.bars = ps0.bars ∧ ps'0.next_bar.val = ps0.next_bar.val + 1)
    (hkind_disj : ∀ ins0 ar1 s3 ar2 args ar1' s3' ar2' args',
      certcheck_mach.path_check.instr_sym ar1 f ins0 args = ok (s3, ar2) →
      certcheck_mach.path_check.instr_sym ar1' f ins0 args' = ok (s3', ar2') →
      (s3.kind = .Raising ∨ s3.kind = .Effect) →
      (s3'.kind = .Marker ∨ s3'.kind = .Pure) → False)
    (hgoing : xe.2.2.2.2.2 = true)
    (h0 : BarResAt f pc x0.2.2.2.2.1.val 0 x0.1 x0.2.1) :
    BarResAt f pc xe.2.2.2.2.1.val 0 xe.1 xe.2.1 := by
  revert h0 hdefs_lt hne_res hnone_all
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ =>
      (∀ bar ∈ a.2.1.bars.val, bar.results.val ≠ []) →
      (∀ d : BeamcCore.Opt.ssa.ValId,
        d.val < f.val_types.val.length → d.val < (BeamcProofs.SsaSym.Ext.envOf a.2.1).length) →
      (∀ c, Relation.ReflTransGen (ContStep (walkBody f px pc)) a c →
        c.1.nodes.val.length < BeamcProofs.SsaSym.NONE) →
      BarResAt f pc a.2.2.2.2.1.val 0 a.1 a.2.1 →
      BarResAt f pc xe.2.2.2.2.1.val 0 xe.1 xe.2.1) ch ?_ ?_
  · intro _ _ _ h; exact h
  · intro a b hstep rest ih hne_a hlt_a hnone_a h0a
    rcases a with ⟨arA, psA, wA, outA, biA, gA⟩
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hstep
    have hnb_o : ∀ e, o ≠ .Bad e := step_nb hstep rest nb
    have hmore : more = true := by
      cases more
      · rcases Relation.ReflTransGen.cases_head rest with e | ⟨c, h2, -⟩
        · subst e; exact False.elim (Bool.false_ne_true hgoing)
        · exact absurd (walk_cont h2).1 (by decide)
      · rfl
    have hnone_1 := hnone_a _ (Relation.ReflTransGen.single hstep)
    have h1 := barResAt_src_block_more (hmore ▸ hblk) hnb_o hnd_fb uniq hpre_blk hpre_term
      hres_lt_all hne_a hdefs_sub hdefs_nd hlt_a hdefs_vt hdefs1_cb hcall_kind hnone_1
      hpb_bar hbo_res0 hbo_leaf hrn_taken_no_val hbo_taken_no_val hcleared_frame hexc_frame
      hkind_disj h0a
    obtain ⟨hl1, hb1⟩ := src_block_envOf_len_bars hblk hnb_o hne_a
    have hbi_eq : bi1.val = biA.val + 1 := by
      have hadd := UScalar.add_equiv biA 1#usize
      rw [hbi1] at hadd; simp at hadd; omega
    exact ih
      (fun bar hbm => hne_a bar (by rw [← hb1]; exact hbm))
      (fun d hd => by rw [hl1]; exact hlt_a d hd)
      (fun c hc => hnone_a c (hc.head hstep))
      (by simpa [hbi_eq] using h1)

end BeamcProofs.CertCheck.CutWalk
