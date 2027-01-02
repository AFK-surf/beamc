import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.WalkRecord

/-!
# Transferring `SmfForEs` across non-`Branch` events

A `RecStep` never decreases `measureP ps = ps.lit_at.val.length + ps.bars.val.length + ps.alive.val.length`,
and a `Branch` event strictly increases it. Therefore, across any non-`Branch` event that strictly increases
`measureP` (such as `Gc` or `Barrier`), `SmfForEs` transfers directly via `WalkRun` determinism and
`SmfDenoteAt.mono_prefix`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.RouteB.Checker.Walk (Iter WState iter_running)
open BeamcProofs.CertCheck.RetWord (iter_det walkRun_det)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.W (Reads)

/-- Monotone record size used to pin an event boundary in `WalkRun`. -/
def measureP (ps : certcheck_mach.path_check.P) : Nat :=
  ps.lit_at.val.length + ps.bars.val.length + ps.alive.val.length

theorem recStep_measureP_le {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {ev : certcheck_mach.Ev}
    (h : RecStep st st2 ps ps1 ev) : measureP ps ≤ measureP ps1 := by
  cases h <;> (simp [measureP, *]; try omega)

theorem tgt_event_branch_lt {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step cc : Std.U32} {taken : Bool}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Branch step cc taken) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    measureP ps < measureP ps1 := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as l with hl
  peel_bind h as v with hv
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨-, rfl, rfl, -⟩ := e
  have hlen : v.val = ps.lit_at.val ++ [(step, cc, taken, st.epoch)] := push_val hv
  simp [measureP, hlen]

theorem recStep_barrier_lt {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {step op imm args}
    (h : RecStep st st2 ps ps1 (.Barrier step op imm args)) : measureP ps < measureP ps1 := by
  cases h with
  | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
  | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
  | barrier _ _ _ _ _ _ _ hlit hbar _ _ ha => simp [measureP, hlit, hbar, ha]; omega

private theorem iter_grow_pre (R : Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {y z : WState} (hi : Iter s ch y z)
    (hnb : z.2.2.2.2 = false → ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    y.1.nodes.val <+: z.1.nodes.val := by
  rcases y with ⟨arY, stY, curY, evY, runY⟩
  have hr := iter_running hi
  simp only at hr; subst hr
  unfold Iter at hi
  rcases hstp : s.steps.val[curY.step.val]? with _ | stp
  · obtain ⟨rfl, -⟩ := iter_nostep hi hstp
    exact List.prefix_refl _
  · exact (BeamcProofs.CertCheck.Walk.iter_grows_v R s ch stp hi hstp hnb
      (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)).1

private theorem walkRun_stopped_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {q0 : SmfState}
    (h0 : x0.2.2.2.2 = true) {m : Nat} {z : WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 m z ps q) (hz : z.2.2.2.2 = false) :
    ∃ n y, m = n + 1 ∧ WalkRun s choices cfg x0 ps0 q0 n y ps q ∧ Iter s choices y z := by
  cases h with
  | refl => rw [h0] at hz; cases hz
  | iter hw hi => exact ⟨_, _, rfl, hw, hi⟩
  | event _ _ _ => cases hz

private theorem walkRun_succ_inv {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {q0 : SmfState}
    (h0 : x0.2.2.2.2 = true) {n : Nat} {y' : WState}
    {ps' : certcheck_mach.path_check.P} {q' : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 (n + 1) y' ps' q') :
    (∃ y, WalkRun s choices cfg x0 ps0 q0 n y ps' q' ∧ Iter s choices y y') ∨
    (∃ y ar st cur ev ps q, WalkRun s choices cfg x0 ps0 q0 n y ps q ∧
      Iter s choices y (ar, st, cur, ev, false) ∧
      ∃ ar2 st2 st3 cur2, certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧
        smfStep cfg ar2 ps' st2 ev q st3 q' ∧
        y' = (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) := by
  cases h with
  | iter hw hi => exact .inl ⟨_, hw, hi⟩
  | @event _ ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 hw ht hs =>
    obtain ⟨k, y, hk, hwy, hi⟩ := walkRun_stopped_inv h0 hw rfl
    obtain rfl : k = n := by omega
    exact .inr ⟨y, ar, st, cur, ev, ps, q, hwy, hi, ar2, st2, st3, cur2, ht, hs, rfl⟩

/-- Any index `m ≤ n` along a running `WalkRun` has a running state with `measureP` ≤ the end's. -/
theorem walkRun_measureP_mono (R : Reads) {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {q0 : SmfState} (h0 : x0.2.2.2.2 = true) :
    ∀ {n1 n2 : Nat} {y1 y2 : WState} {ps1 ps2 : certcheck_mach.path_check.P} {q1 q2 : SmfState},
      WalkRun s ch cfg x0 ps0 q0 n1 y1 ps1 q1 → y1.2.2.2.2 = true →
      WalkRun s ch cfg x0 ps0 q0 n2 y2 ps2 q2 → y2.2.2.2.2 = true →
      n1 ≤ n2 → measureP ps1 ≤ measureP ps2 := by
  intro n1 n2
  induction n2 with
  | zero =>
    intro y1 y2 ps1 ps2 q1 q2 hw1 hy1 hw2 hy2 hle
    obtain rfl : n1 = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := walkRun_det h0 0 y1 y2 ps1 ps2 q1 q2 hw1 hw2 hy1 hy2
    exact Nat.le_refl _
  | succ k ih =>
    intro y1 y2 ps1 ps2 q1 q2 hw1 hy1 hw2 hy2 hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · obtain ⟨rfl, rfl, rfl⟩ := walkRun_det h0 (k + 1) y1 y2 ps1 ps2 q1 q2 hw1 hw2 hy1 hy2
      exact Nat.le_refl _
    · rcases walkRun_succ_inv h0 hw2 with ⟨z, hz, hi⟩ |
          ⟨z, ar, st, cur, ev, pz, qz, hz, hi, ar2, st2, st3, cur2, hte, _, rfl⟩
      · exact ih hw1 hy1 hz (iter_running hi) (by omega)
      · exact Nat.le_trans (ih hw1 hy1 hz (iter_running hi) (by omega))
          (recStep_measureP_le (tgt_event_rec R hte))

/-- Along a `WalkRun`, if `measureP` does not increase from `n1` to `n2`, then the arena only grows
and `SmfCur` is unchanged (no `Branch` event can occur). -/
theorem walkRun_smf_same_of_measureP_eq (R : Reads) (gcG : GcGrows)
    {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx}
    {x0 : WState} {ps0 : certcheck_mach.path_check.P} {q0 : SmfState} (h0 : x0.2.2.2.2 = true) :
    ∀ {n1 n2 : Nat} {y1 y2 : WState} {ps1 ps2 : certcheck_mach.path_check.P} {q1 q2 : SmfState},
      WalkRun s ch cfg x0 ps0 q0 n1 y1 ps1 q1 → y1.2.2.2.2 = true →
      WalkRun s ch cfg x0 ps0 q0 n2 y2 ps2 q2 → y2.2.2.2.2 = true →
      n1 ≤ n2 → measureP ps2 ≤ measureP ps1 →
      y1.1.nodes.val <+: y2.1.nodes.val ∧ q2.1 = q1.1 := by
  intro n1 n2
  induction n2 with
  | zero =>
    intro y1 y2 ps1 ps2 q1 q2 hw1 hy1 hw2 hy2 hle _
    obtain rfl : n1 = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := walkRun_det h0 0 y1 y2 ps1 ps2 q1 q2 hw1 hw2 hy1 hy2
    exact ⟨List.prefix_refl _, rfl⟩
  | succ k ih =>
    intro y1 y2 ps1 ps2 q1 q2 hw1 hy1 hw2 hy2 hle hmp
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · obtain ⟨rfl, rfl, rfl⟩ := walkRun_det h0 (k + 1) y1 y2 ps1 ps2 q1 q2 hw1 hw2 hy1 hy2
      exact ⟨List.prefix_refl _, rfl⟩
    · rcases walkRun_succ_inv h0 hw2 with ⟨z, hz, hi⟩ |
          ⟨z, ar, st, cur, ev, pz, qz, hz, hi, ar2, st2, st3, cur2, hte, hsmf, rfl⟩
      · obtain ⟨hpre, hq⟩ := ih hw1 hy1 hz (iter_running hi) (by omega) hmp
        have hg := iter_grow_pre R gcG hi (fun hf _ _ => by rw [hy2] at hf; cases hf)
        exact ⟨hpre.trans hg, hq⟩
      · have hrz := tgt_event_rec R hte
        have hm1 : measureP ps1 ≤ measureP pz :=
          walkRun_measureP_mono R h0 hw1 hy1 hz (iter_running hi) (by omega)
        have hstep_le : measureP pz ≤ measureP ps2 := recStep_measureP_le hrz
        have hnb : ∀ a cc t, ev ≠ .Branch a cc t := by
          intro a cc t heq
          subst heq
          have := tgt_event_branch_lt hte
          omega
        have hbar : ∀ a b c d, ev ≠ .Barrier a b c d := by
          intro a b c d heq
          subst heq
          have := recStep_barrier_lt hrz
          omega
        obtain ⟨hpre, hq⟩ := ih hw1 hy1 hz (iter_running hi) (by omega) (by omega)
        have hg1 := iter_grow_pre R gcG hi (fun _ k hk => by
          dsimp only at hk
          subst hk
          unfold certcheck_mach.path_check.tgt_event at hte
          have e := Result.ok_injective hte
          simp only [Prod.mk.injEq] at e
          exact e.1.1)
        have hg2 := (tgt_event_grow (barGrows gcG) hte).1
        obtain ⟨_, hq1⟩ := hsmf.nonbranch hnb hbar
        exact ⟨hpre.trans (hg1.trans hg2), hq1.trans hq⟩

/-- **Transfer `SmfForEs` across any non-`Branch` event that strictly increases `measureP`**
(`Gc` or `Barrier`). -/
theorem smfForEs_of_nonbranch (R : Reads) (gcG : GcGrows)
    {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {i : Nat} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hnb : ∀ a cc t, ev ≠ .Branch a cc t)
    (hbar : ∀ a b c d, ev ≠ .Barrier a b c d)
    (hpre_ev : y.1.nodes.val <+: ar.nodes.val)
    (hinc : measureP psT < measureP ps')
    {Es : Env} (h : SmfForEs X pi ci ar0 w0 psT Es) :
    SmfForEs X pi ci ar0 w0 ps' Es := by
  have hy := iter_running hi
  obtain ⟨_, hpx, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0,
    hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  intro hpc' hpx' hsg' lits' y' q' ⟨w1', ar3', st0', stM', env', rd', ar4', br', bf', trs', sp', ar4s', st2s', ps0', al', smf0', n',
    hsr', hal', hpr', htrs', hsm', hbf', hsp', hasp', hsmf0', hw'⟩ hy'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  have eal := AliveRun.det hal' hal; subst eal
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htrs] at htrs'; obtain rfl := Result.ok_injective htrs'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hasp] at hasp'
  have easp := Result.ok_injective hasp'
  simp only [Prod.mk.injEq] at easp
  obtain ⟨rfl, rfl, rfl⟩ := easp
  rw [hsmf0] at hsmf0'; obtain rfl := Result.ok_injective hsmf0'
  have hden0 : SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
      X.cert.cut.paths.val[pi.val] Es y.1 q0.1 :=
    h hpc' hpx' hsg' lits y q0
      ⟨w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, i,
        hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hw⟩ hy
  have hge : i + 1 ≤ n' := by
    by_contra hlt
    have hle : n' ≤ i := by omega
    have hm := walkRun_measureP_mono R rfl hw' hy' hw hy hle
    omega
  -- Extract step `i + 1` from `hw'`
  have extract_succ : ∀ {m : Nat} {zm : WState} {psm : certcheck_mach.path_check.P} {qm : SmfState},
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
          certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
        ps0 (smf0, w1) m zm psm qm →
      zm.2.2.2.2 = true → i + 1 ≤ m →
      ∃ z1 q1,
        WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
          (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
            certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
          ps0 (smf0, w1) (i + 1) z1 ps' q1 ∧
        z1.2.2.2.2 = true ∧ z1.1 = ar2 ∧ q1.1 = q0.1 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ hle; omega
    | succ k ih =>
      intro zm psm qm hwm hzm hle
      rcases walkRun_succ_inv rfl hwm with ⟨z, hz, hi'⟩ |
          ⟨z, ar_, st_, cur_, ev_, pz, qz, hz, hi', ar2_, st2_, st3_, cur2_, hte_, hsmf_, rfl⟩
      · rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · have hk : k = i := by omega
          subst hk
          obtain ⟨rfl, rfl, rfl⟩ := walkRun_det rfl _ y z psT psm q0 qm hw hz hy (iter_running hi')
          have ed := iter_det hi hi'
          rw [ed] at hzm; cases hzm
        · exact ih hz (iter_running hi') (by omega)
      · rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · have hk : k = i := by omega
          subst hk
          obtain ⟨rfl, rfl, rfl⟩ := walkRun_det rfl _ y z psT pz q0 qz hw hz hy (iter_running hi')
          have ed := iter_det hi hi'
          simp only [Prod.mk.injEq] at ed
          obtain ⟨rfl, rfl, rfl, rfl, -⟩ := ed
          rw [hte] at hte_
          simp only [Result.ok.injEq, Prod.mk.injEq] at hte_
          obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hte_
          obtain ⟨_, hq1⟩ := hsmf_.nonbranch hnb hbar
          exact ⟨_, _, hwm, rfl, rfl, hq1⟩
        · exact ih hz (iter_running hi') (by omega)
  obtain ⟨z1, q1, hw1, hz1, haz1, hqz1⟩ := extract_succ hw' hy' hge
  obtain ⟨hpre, hqeq⟩ := walkRun_smf_same_of_measureP_eq R gcG rfl hw1 hz1 hw' hy' hge (Nat.le_refl _)
  have hg2 := (tgt_event_grow (barGrows gcG) hte).1
  rw [hqeq, hqz1]
  exact hden0.mono_prefix (hpre_ev.trans (hg2.trans (haz1 ▸ hpre)))

end BeamcProofs.CertCheck.CutWalk
