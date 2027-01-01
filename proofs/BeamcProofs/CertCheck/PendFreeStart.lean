import BeamcProofs.CertCheck.StartVals
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.ResVal
import BeamcProofs.CertCheck.AddReach
import BeamcProofs.CertCheck.WalkRecord

/-! # `PendFree` at the path start (`pendFree_start`, `inv0`'s `pf0`; LV, PEND-FREE)

At index 0 the walk state is the preamble's `(ar4, st)` and `psT.bar_res` is `paired_results`'
answer. Every paired result is a `Val k` leaf with `k` a value the start contract does not name
(`PairedVal.paired_results_fresh`, from CUT-PAIR-STALE's `start_named` seed). The start state and
literals reach only old nodes whose `Val` leaves are values the start contract names
(`StartReads`, the piece of START-NODES used here). So nothing they reach is a pending result.
When `paired_results` overflowed the arena, `PendFree` holds vacuously (`RL` asks only about
non-overflowed growths). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.PendFreeStart

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.AddSound (Grows)

variable {World : Type}

/-- **`ResVal` at the path start**: every paired result is a `Val` leaf of the start arena
(`ResVal.resVal_run`'s `h0`). -/
theorem resVal_start {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {ps : certcheck_mach.path_check.P} (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) : BeamcProofs.CertCheck.ResVal.ResVal ps ar4 := by
  intro e he v hv
  rw [hbr] at he
  rcases (PairedVal.paired_results_fresh hpr).2 e he v hv with ho | ⟨k, hk, -⟩ | ⟨j, hj, -⟩
  · rw [nov] at ho; cases ho
  · exact .inl ⟨k, hk⟩
  · exact .inr ⟨j, hj⟩

/-- `apply_src_projs` preserves `Cov L` whenever every word already in `ps.src_proj_words` satisfies `RL L`. -/
theorem apply_src_projs_cov {L : Nat → Prop} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps'))
    (hc : BeamcProofs.CertCheck.LiveWalk.Cov L ar st)
    (hpw : ∀ p ∈ ps.src_proj_words.val, BeamcProofs.CertCheck.LiveWalk.RL L ar p.2.val) :
    BeamcProofs.CertCheck.LiveWalk.Cov L ar' st' ∧
      ∀ p ∈ ps'.src_proj_words.val, BeamcProofs.CertCheck.LiveWalk.RL L ar' p.2.val := by
  have hrl_pw : ∀ {ws : Slice (Std.U32 × Std.U32)} {v w : Std.U32},
      certcheck_mach.path_check.proj_word_lookup ws v = ok w →
      w = ssa_sym.sym.NONE ∨ ∃ p ∈ ws.val, p.2 = w := by
    intro ws v w hw
    unfold certcheck_mach.path_check.proj_word_lookup certcheck_mach.path_check.proj_word_lookup_loop at hw
    simp only [bind_ok] at hw
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun r => r = ssa_sym.sym.NONE ∨ ∃ p ∈ ws.val, p.2 = r) (fun _ _ _ _ => trivial) ?_ _ _ trivial hw
    intro i r _ step
    unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
    split at step
    · obtain ⟨i1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨p1, p2⟩, hp, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hlt, hpe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
      change (if p1 = v then _ else _) = ok (ControlFlow.done r) at step
      split at step
      · exact .inr ⟨(p1, p2), by rw [hpe]; exact List.getElem_mem hlt,
          ControlFlow.done.inj (Result.ok_injective step)⟩
      · simp at step
    · exact .inl (ControlFlow.done.inj (Result.ok_injective step)).symm
  have hrl_tv : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena} {ts : Slice Std.U32} {v w : Std.U32},
      certcheck_mach.path_check.term_val_lookup a ts v = ok w →
      w = ssa_sym.sym.NONE ∨ w ∈ ts.val := by
    intro a ts v w hw
    unfold certcheck_mach.path_check.term_val_lookup certcheck_mach.path_check.term_val_lookup_loop at hw
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun r => r = ssa_sym.sym.NONE ∨ r ∈ ts.val) (fun _ _ _ _ => trivial) ?_ _ _ trivial hw
    intro i r _ step
    unfold certcheck_mach.path_check.term_val_lookup_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hlt, hxe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      change (if b then _ else _) = ok (ControlFlow.done r) at step
      split at step
      · exact .inr (by rw [← ControlFlow.done.inj (Result.ok_injective step), hxe]; exact List.getElem_mem hlt)
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step; simp at step
    · exact .inl (ControlFlow.done.inj (Result.ok_injective step)).symm
  have hrl_bin : ∀ {a a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node} {r : Std.U32},
      ssa_sym.sym.Arena.intern a n = ok (r, a1) →
      BeamcProofs.RouteB.Checker.MachInv.decodeLeaf n = none →
      (∀ k, k ∈ BeamcProofs.CertCheck.EvalStable.kidsW (BeamcProofs.SsaSym.W.ofExtracted n) →
        BeamcProofs.CertCheck.LiveWalk.RL L a1 k.val) →
      (BeamcProofs.SsaSym.W.isValueNode (BeamcProofs.SsaSym.W.ofExtracted n)) = false →
      BeamcProofs.CertCheck.LiveWalk.RL L a1 r.val := by
    intro a a1 n r hi hd hkids hnv T gT noT smT wfT y hy hv
    by_cases hof : a1.overflow = true
    · rw [gT.2 hof] at noT; cases noT
    · have ⟨hn, _, _⟩ := BeamcProofs.CertCheck.AddSound.intern_node hi gT.1 (Bool.eq_false_iff.mpr hof)
      rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, s, rest⟩
      · rw [BeamcProofs.CertCheck.SegStep.wArena_plain hn hd] at hv
        simp [hnv] at hv
      · obtain ⟨w', hw', -, kk, hk', rfl⟩ := s
        rw [BeamcProofs.CertCheck.SegStep.wArena_plain hn hd] at hw'
        cases hw'
        exact hkids kk hk' T gT noT smT wfT y rest hv
  have hrl_imm : ∀ {a a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {k : Std.U64} {r : Std.U32},
      ssa_sym.sym.Arena.imm a k = ok (r, a1) →
      BeamcProofs.CertCheck.LiveWalk.RL L a1 r.val := by
    intro a a1 k r hi
    unfold ssa_sym.sym.Arena.imm at hi
    exact hrl_bin hi (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])
      (by simp [BeamcProofs.CertCheck.EvalStable.kidsW, BeamcProofs.SsaSym.W.ofExtracted])
      (by simp [BeamcProofs.SsaSym.W.isValueNode, BeamcProofs.SsaSym.W.ofExtracted])
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1 ∧
      ∀ p ∈ y.2.2.1.val, BeamcProofs.CertCheck.LiveWalk.RL L y.1 p.2.val)
    (fun y => BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1 ∧
      ∀ p ∈ y.2.2.1.val, BeamcProofs.CertCheck.LiveWalk.RL L y.1 p.2.val)
    ?_ ?_ _ _ ⟨hc, hpw⟩ hl
  · rintro ⟨a, s, ws, kl, j⟩ x' ⟨hcv, hws⟩ step
    dsimp only at hcv hws
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as j1
      ok_inj step; subst step
      split at hbr
      · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩ with hw1
        have hw1_rl : w1 = ssa_sym.sym.NONE ∨ BeamcProofs.CertCheck.LiveWalk.RL L a w1.val := by
          split at hw1
          · have e' := Result.ok_injective hw1; simp only [Prod.mk.injEq] at e'
            rw [← e'.2]; exact .inl rfl
          · peel_bind hw1 as w with hw0
            split at hw1
            · peel_bind hw1 as w2 with htw
              have e' := Result.ok_injective hw1; simp only [Prod.mk.injEq] at e'
              rw [← e'.2]
              rcases hrl_tv htw with rfl | hmem
              · exact .inl rfl
              · exact .inr (hcv _ (.inl (.inr (.inr (.inr (.inr ⟨w2, by simpa [BeamcProofs.Ssa.deref_val] using hmem, rfl⟩))))))
            · have e' := Result.ok_injective hw1; simp only [Prod.mk.injEq] at e'
              rw [← e'.2]
              rcases hrl_pw hw0 with rfl | ⟨p, hp, rfl⟩
              · exact .inl rfl
              · exact .inr (hws p (by simpa [BeamcProofs.Ssa.deref_val] using hp))
        have es2 : s2 = s := by
          split at hw1
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · peel_bind hw1 as w_p
            split at hw1
            · peel_bind hw1 as w'; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · rename_i hne
          have hrl_w1 : BeamcProofs.CertCheck.LiveWalk.RL L a w1.val :=
            hw1_rl.resolve_left (fun he => by rw [he, bne_self_eq_false] at hne; cases hne)
          peel_bind hbr as b'; peel_bind hbr as v3 with hv3
          peel_bind hbr as b1'; peel_bind hbr as v4 with hv4
          peel_bind hbr as v5 with hv5; peel_bind hbr as i1'
          obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
          peel_bind hbr as v6 with hv6
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
          have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          have g13 : Grows a a4 := ⟨g1.1.trans (g2.1.trans g3.1), fun h => g3.2 (g2.2.1 (g1.2 h))⟩
          have g23 : Grows a2 a4 := ⟨g2.1.trans g3.1, fun h => g3.2 (g2.2.1 h)⟩
          have hrl_k : BeamcProofs.CertCheck.LiveWalk.RL L a4 k.val :=
            (hrl_imm himm).mono g23
          have hrl_w1' : BeamcProofs.CertCheck.LiveWalk.RL L a4 w1.val := hrl_w1.mono g13
          have hrl_ad : BeamcProofs.CertCheck.LiveWalk.RL L a4 ad.val := by
            intro T gT noT smT wfT
            have no3 : a3.overflow = false := by
              cases hof : a3.overflow
              · rfl
              · have := gT.2 (g3.2 hof); rw [noT] at this; cases this
            have h1 := BeamcProofs.CertCheck.AddReach.add_reach
              (BeamcProofs.CertCheck.AddReach.rl_closed L (BeamcProofs.CertCheck.AddReach.At T))
              (BeamcProofs.CertCheck.AddReach.reach_at L (a := w1) (b := k)
                (hrl_w1.mono g1 T (BeamcProofs.CertCheck.LiveWalk.grows_trans g23 gT) noT smT wfT)
                ((hrl_imm himm) T (BeamcProofs.CertCheck.LiveWalk.grows_trans g23 gT) noT smT wfT))
              hadd
            exact h1.2 T rfl (g3.1.trans gT.1) no3
          have hrl_l : BeamcProofs.CertCheck.LiveWalk.RL L a4 l.val :=
            hrl_bin hint (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf]) (fun kk hk => by
              simp [BeamcProofs.CertCheck.EvalStable.kidsW, BeamcProofs.SsaSym.W.ofExtracted] at hk
              subst hk; exact hrl_ad) (by simp [BeamcProofs.SsaSym.W.isValueNode,
                BeamcProofs.SsaSym.W.ofExtracted])
          refine ⟨fun x hx => ?_, fun p hp => ?_⟩
          · dsimp only at hx
            rw [es2] at hx
            rcases hx with hx | hx
            · rcases hx with hx | hx | hx | hx | hx
              · exact (hcv x (.inl (.inl hx))).mono g13
              · exact (hcv x (.inl (.inr (.inl hx)))).mono g13
              · rcases hx with ⟨e, he, rfl⟩
                split at hv4
                · rw [← Result.ok_injective hv4] at he
                  exact (hcv _ (.inl (.inr (.inr (.inl ⟨e, by dsimp only at he; rwa [es2] at he, rfl⟩))))).mono g13
                · rw [BeamcProofs.CertCheck.WalkRecord.push_val hv4] at he
                  rcases List.mem_append.mp he with he | he
                  · exact (hcv _ (.inl (.inr (.inr (.inl ⟨e, by rwa [es2] at he, rfl⟩))))).mono g13
                  · rw [List.mem_singleton] at he; subst he; exact hrl_w1'
              · exact (hcv x (.inl (.inr (.inr (.inr (.inl hx)))))).mono g13
              · rcases hx with ⟨t, ht, rfl⟩
                split at hv3
                · rw [← Result.ok_injective hv3] at ht
                  exact (hcv _ (.inl (.inr (.inr (.inr (.inr ⟨t, by dsimp only at ht; rwa [es2] at ht, rfl⟩)))))).mono g13
                · rw [BeamcProofs.CertCheck.WalkRecord.push_val hv3] at ht
                  rcases List.mem_append.mp ht with ht | ht
                  · exact (hcv _ (.inl (.inr (.inr (.inr (.inr ⟨t, by rwa [es2] at ht, rfl⟩)))))).mono g13
                  · rw [List.mem_singleton] at ht; subst ht; exact hrl_w1'
            · exact (hcv x (.inr hx)).mono g13
          · rw [BeamcProofs.CertCheck.WalkRecord.push_val hv6] at hp
            rcases List.mem_append.mp hp with hp | hp
            · exact (hws p hp).mono g13
            · rw [List.mem_singleton] at hp; subst hp; exact hrl_l
        · peel_bind hbr as kl2
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, rfl, rfl, -⟩ := e3; rw [es2]; exact ⟨hcv, hws⟩
      · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3
        obtain ⟨rfl, rfl, rfl, -⟩ := e3; exact ⟨hcv, hws⟩
    · simp at step
  · rintro ⟨a, s, ws, kl, j⟩ y hI step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
    · ok_inj step; subst step; exact hI

/-- **`pendFree_start`** (`inv0`'s `pf0`): no node of the walk's start state nor literal reaches a
pending paired result. -/
theorem pendFree_start {X : CutCtx World} {c : Nat} (hs : StartReads X c) :
    ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits →
      BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1) := by
  intro pi ci ar0 w0 y psT lits hci _ ht
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := ht
  obtain ⟨rfl, rfl, -⟩ := WalkRun.zero hw.2 rfl
  subst hci
  have g := paired_results_grow hpr
  obtain ⟨p4s, o4s, -, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
  have g4s : Grows ar4 ar4s := ⟨p4s, o4s⟩
  unfold BeamcProofs.CertCheck.PendPin.PendFree
  dsimp only
  cases hov : ar4s.overflow
  · have hov4 : ar4.overflow = false := by
      cases h4 : ar4.overflow
      · rfl
      · rw [g4s.2 h4] at hov; cases hov
    obtain ⟨cov, lrl⟩ := hs ar0 w0 w1 ar3 st env rd lits hsr
    have hL := startRead_notPend (ps := { startP env rd lits bf br tr al with src_projs := sp }) rfl hpr hov4
    have hcovM : BeamcProofs.CertCheck.LiveWalk.Cov
        (StartRead (alloc.vec.Vec.deref rd) ar3) ar4 stM := by
      have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      have hbt := (BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm).2.1
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
      intro x hx
      refine cov.mono g x ?_
      rcases hx with (⟨e, he, ex⟩ | ⟨e, he, ex⟩ | ⟨e, he, ex⟩ | ⟨e, he, ex⟩ | ⟨t, ht, tx⟩) | ⟨hf, hx⟩
      · exact .inl (.inl ⟨e, by rwa [hmf] at he, ex⟩)
      · exact .inl (.inr (.inl ⟨e, by rwa [hmf] at he, ex⟩))
      · rcases hbt e he with h0 | ⟨hm, _⟩
        · exact .inl (.inr (.inr (.inl ⟨e, h0, ex⟩)))
        · exact .inl (.inr (.inr (.inr (.inr ⟨e.1, hm, ex⟩))))
      · exact .inl (.inr (.inr (.inr (.inl ⟨e, by rwa [hmf] at he, ex⟩))))
      · exact .inl (.inr (.inr (.inr (.inr ⟨t, by rwa [hmf] at ht, tx⟩))))
      · exact .inr ⟨by rwa [hmf] at hf, by rwa [hmf] at hx⟩
    have hc4 := hcovM.monoL hL
    have hc4s := apply_src_projs_cov hasp hc4 (by intro p hp; simp [startP] at hp)
    exact ⟨hc4s.1.monoL (fun _ h hp => h (by rw [hps0] at hp; exact hp)),
      fun p hp => ((lrl p hp).mono (BeamcProofs.CertCheck.LiveWalk.grows_trans g g4s)).monoL (fun i hi hp' => hL i hi (by rw [hps0] at hp'; exact hp')),
      fun q hq => (hc4s.2 q hq).monoL (fun i hi hp' => hi (by rw [hps0] at hp'; exact hp'))⟩
  · refine ⟨fun x _ T gT no _ _ => ?_, fun p _ T gT no _ _ => ?_, fun q _ T gT no _ _ => ?_⟩ <;>
      (have := gT.2 hov; simp_all)

/-- **BAR-TERMS-FRESH** (`EventBarrier.CPrem`'s `valsVal`) at a walk state of the run: a barrier's
paired values (its `bar_res` entry, or none) are `Val` leaves of the walk's arena (`ResVal` from the
start, `resVal_start`, kept along the walk, `resVal_run`). -/
theorem valsVal_at (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) (no : y.1.overflow = false)
    {step : Std.U32} {vals : alloc.vec.Vec Std.U32}
    (hv : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals) :
    ∀ t ∈ vals.val, (∃ k, y.1.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ j, y.1.nodes.val[t.val]? = some (.Fresh j) := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, -, hw⟩ := ht
  have g := walkRun_grow R gcG (barGrows gcG) hw (.inr hy)
  obtain ⟨p4s, o4s, -, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
  have g4s : Grows ar4 ar4s := ⟨p4s, o4s⟩
  have nov : ar4.overflow = false := by
    cases h4 : ar4.overflow
    · rfl
    · have := g.2 (g4s.2 h4)
      rw [no] at this
      cases this
  have h0 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4s := by
    intro e he v hv'
    rw [hps0] at he
    rcases resVal_start (ps := { startP env rd lits bf br tr al with src_projs := sp }) rfl hpr nov e he v hv' with
      ⟨k, hk⟩ | ⟨j, hk⟩
    · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? g4s.1 hk⟩
    · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? g4s.1 hk⟩
  exact BeamcProofs.CertCheck.ResVal.valsVal_of hv
    (BeamcProofs.CertCheck.ResVal.resVal_run R gcG hw (.inr hy) h0)

end BeamcProofs.CertCheck.PendFreeStart
