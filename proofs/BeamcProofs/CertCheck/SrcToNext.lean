import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.SrcNextPair
import BeamcProofs.CertCheck.PathGrows
import BeamcProofs.RouteB.Checker.FinPre
import BeamcProofs.SsaSym.SrcReject
import BeamcProofs.RouteB.Checker.CutPathsOf

/-!
# From a sync point to the next pairing (EVENT-STEP's src side; LV)

`src_walk_of`: an accepted path's src walk, from the start `SrcStart` names, ends without a failure and
has consumed every barrier (`next_bar = bars.len`, `next_pair = pairs.len`). `src_to_next`: from a sync
point (`SrcSync`) whose pair counter is below the number of tgt barriers, the walk runs silently
(`Sil`) to the row, or `TailCallBif`, that consumes the next pair (`walk_to_pair`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Cut.Word (ArOK Sil)
open BeamcProofs.Ssa (vidx_ok)
open BeamcProofs.CertCheck.PathRank (path_loop0_k bne_false)

variable {World : Type}

/-- Case on an `if` at the head of an `= ok` hypothesis without `split` (which runs `simp` over
the whole continuation). -/
local macro "isplit " h:ident : tactic =>
  `(tactic| (rw [ite_eq_iff] at $h:ident; rcases $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))

/-- `peel_bind` whose continuation is exposed by `change` (an `if` or a bind) rather than by
`dsimp`, which does not reduce `path`'s tuple `match`es. -/
local syntax "pb " ident (" as " rcasesPat)? (" with " ident)? : tactic

macro_rules
  | `(tactic| pb $h:ident as $p:rcasesPat with $e:ident) =>
    `(tactic| (obtain ⟨$p, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident as $p:rcasesPat) =>
    `(tactic| (obtain ⟨$p, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident with $e:ident) =>
    `(tactic| (obtain ⟨_, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident) =>
    `(tactic| (obtain ⟨_, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))


/-- `SrcStart` is a function of the path's start. -/
theorem SrcStart.det {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {arS0 arS0' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS0' : certcheck_mach.path_check.P} {wS0 wS0' : Std.U64}
    (h : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (h' : SrcStart X pi ci ar0 w0 arS0' psS0' wS0') :
    arS0' = arS0 ∧ psS0' = psS0 ∧ wS0' = wS0 := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0, ar5, st3, ps, cur,
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hloop, hmem, hh1,
    hst0, hh2, hrm, rfl, rfl⟩ := h
  obtain ⟨hpc', hpx', hsg', w1', ar3', st', stM', env', rd', lits', ar4', br', bf', tr', sp', ar4s', st2s', ps0', ar5', st3', ps', cur',
    tend', mem', ar6', st4', heap', st5', heap0', st0', st6', room', al', hsr', hal', hpr', htr', hsm', hbf', hsp', hasp',
    hloop', hmem', hh1', hst0', hh2', hrm', rfl, rfl⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr hsr'
  obtain rfl := AliveRun.det hal hal'
  have e1 := Result.ok_injective (hpr.symm.trans hpr')
  simp only [Prod.mk.injEq, Option.some.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain rfl := Result.ok_injective (htr.symm.trans htr')
  obtain rfl := Result.ok_injective (hsm.symm.trans hsm')
  obtain rfl := Result.ok_injective (hbf.symm.trans hbf')
  obtain rfl := Result.ok_injective (hsp.symm.trans hsp')
  have e1b := Result.ok_injective (hasp.symm.trans hasp')
  simp only [Prod.mk.injEq] at e1b
  obtain ⟨rfl, rfl, rfl⟩ := e1b
  obtain ⟨smf, hsmf, hloop⟩ := hloop
  obtain ⟨smf', hsmf', hloop'⟩ := hloop'
  obtain rfl := Result.ok_injective (hsmf.symm.trans hsmf')
  have e2 := Result.ok_injective (hloop.symm.trans hloop')
  simp only [Prod.mk.injEq, true_and] at e2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e2
  obtain rfl := Result.ok_injective (hmem.symm.trans hmem')
  have e3 := Result.ok_injective (hh1.symm.trans hh1')
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl⟩ := e3
  have e4 := Result.ok_injective (hh2.symm.trans hh2')
  simp only [Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have e5 := Result.ok_injective (hrm.symm.trans hrm')
  simp only [Prod.mk.injEq] at e5
  obtain ⟨rfl, rfl⟩ := e5
  exact ⟨rfl, rfl, rfl⟩

theorem valid_ne_sync' : opt_verify.VALID ≠ certcheck.CC_SYNC :=
  fun e => BeamcProofs.SsaSym.Ext.nv_sync e.symm

-- `kcrawl` resolves its lemmas where it is used
open BeamcProofs.RouteB.Checker.ArenaFrame BeamcProofs.RouteB.Checker.JustifiesFrame
  BeamcProofs.RouteB.Checker.SrcFrame in
set_option maxHeartbeats 3000000 in
/-- **A valid path's src walk**: from its start it returns `fo`, unless `fo` is a failure it consumed every barrier
and every pair, and the end checks only grow the arena it ends in, into the path's `a`. -/
theorem src_walk_of_path {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {w : Std.U64}
    (h : certcheck_mach.path_check.path ar0 X.f X.segs X.cert pi ci X.bifs X.abi w0 = ok (opt_verify.VALID, a, w)) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64)
      (fo : certcheck_mach.path_check.SrcOut) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psE : certcheck_mach.path_check.P) (wE : Std.U64),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) ∧
      (∀ e, fo = .Bad e → e = opt_verify.VALID) ∧
      ((∀ e, fo ≠ .Bad e) → psE.next_bar = alloc.vec.Vec.len psE.bars ∧
        psE.next_pair = alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs) ∧
      BeamcProofs.RouteB.Checker.ArenaFrame.Fr arE a := by
  have h0 := h
  obtain ⟨hpcl, hpxl, hsegl, hkl, ar4, w1, st, stM, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, -, -, -, -, -, -, -, -, trs, al, hsr, hal, hsm, hloop, -, -, -, hbf, hpr, htr, hmem, -⟩ :=
    path_valid_start h0
  unfold certcheck_mach.path_check.path at h
  pb h as pc with hpc
  pb h as px with hpx
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hpc
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hpx
  pb h as k with hk
  obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hk
  pb h as seg with hseg
  obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hseg
  pb h as st0 with hst0
  pb h as vub with hvub
  pb h as vraw with hvraw
  pb h as ⟨homes, ar1⟩ with hhomes
  pb h as ⟨alive0, ar1a⟩ with hal0
  pb h as ⟨ar2, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩ with h1
  obtain ⟨_, _, _, _, e1⟩ := path_loop0_k h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ := e1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode
  have hcode' := bne_false hcode
  subst hcode'
  pb h as ⟨ar3', st2⟩ with hheap
  pb h as v11 with hv11
  pb h as l with hl
  pb h as v12 with hv12
  pb h as lt with hlt
  rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hlt
  have hlt_eq := (Result.ok_injective hlt).symm
  subst hlt_eq
  pb h as al' with hal'
  pb h as v13 with hv13
  pb h as v14 with hv14
  pb h as v15 with hv15
  pb h as ci1 with hci1
  obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hci1
  pb h as ⟨ar40, l1⟩ with hsf
  pb h as ⟨o, ar4'⟩ with hpr'
  rcases o with _ | br'
  · change ok _ = _ at h; ok_inj h; exact absurd h.1 valid_ne_sync'.symm
  pb h as tr' with htr'
  pb h as stM' with hsm'
  pb h as sp' with hsp'
  pb h as ⟨ar4s, st2s, ps0⟩ with hasp
  pb h as startBlk' with hsb'
  have hsb_eq' : startBlk' = startBlkOf X.cert ci := by
    unfold startBlkOf
    by_cases hci : ci.val < X.cert.cut.cuts.val.length
    · rw [dif_pos hci]
      rw [if_pos (by simpa [alloc.vec.Vec.len] using hci)] at hsb'
      pb hsb' as ⟨_, i6⟩ with hidx
      obtain ⟨_, heq⟩ := vidx_ok _ _ _ hidx
      rw [← heq]; exact (Result.ok_injective hsb').symm
    · rw [dif_neg hci]
      rw [if_neg (by simpa [alloc.vec.Vec.len] using hci)] at hsb'
      exact (Result.ok_injective hsb').symm
  subst hsb_eq'
  pb h as smf' with hsmf'
  pb h as ⟨ar5', work2, pc1, st3', code1, ps', cur', tend'⟩ with hloop'
  have hpc1 := BeamcProofs.CertCheck.PathRank.path_loop1_pc hloop'
  simp only at hpc1
  subst hpc1
  change (ite _ _ _) = _ at h
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode1
  have hcode1' := bne_false hcode1
  subst hcode1'
  pb h as i5 with hi5
  isplit h
  · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
  pb h as v16 with hv16
  pb h as ⟨ar7, stH, hpv⟩ with hh1
  pb h as ⟨stH2, hp0⟩ with hh2
  pb h as ⟨stH3, rm⟩ with hh3
  pb h as mv with hmv
  pb h as pst with hpst
  obtain ⟨rfl, rfl⟩ := handed_moved hh1 hh2 hh3 hmv hpst
  pb h as ⟨fo, ar8, ps1, work3⟩ with hsrc
  have hstart : StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 work1 ar40
      { st2 with epoch_regs := v11 } v13 v15 l1 :=
    ⟨hkl, hil, st0, st1, st2, ar1, ar2, ar3', vub, homes, v11, v14, l, v12, hst0, hvub, hhomes,
      ⟨alive0, ar1a, hal0, vraw, hvraw, h1⟩, hheap, hv11, rfl, hl, hv12, hv13, hv14, hv15, hsf⟩
  refine ⟨hpcl, hpxl, ar7, _, work2, fo, ar8, ps1, work3,
    ⟨hpcl, hpxl, hsegl, work1, ar40, _, stM', v13, v15, l1, ar4', br', v12, tr', sp', ar4s, st2s, ps0, ar5', st3', ps', cur', tend',
      v16, ar7, stH, hpv, stH2, hp0, st0, stH3, rm, al', hstart,
      ⟨hkl, homes, ar1, alive0, ar1a, hhomes, hal0, hal'⟩, hpr', htr', hsm', hv12, hsp', hasp, ⟨smf', hsmf', hloop'⟩, hv16, hh1, hst0, hh2, hh3,
      rfl, rfl⟩, hsrc, ?_, ?_, ?_⟩
  · intro e he
    subst he
    change ok _ = _ at h
    ok_inj h
    exact h.1
  · intro nb
    have key : ∀ {c1 : Std.U8} {k1 : Result (Std.U8 × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)},
        c1 = certcheck.CC_SYNC →
        (if (ps1.next_bar != alloc.vec.Vec.len ps1.bars) = true then ok (c1, ar8, work3) else
          if (ps1.next_dec != alloc.vec.Vec.len (X.cert.paths.val[pi.val]).decisions) = true then
            ok (c1, ar8, work3) else
          if (ps1.next_pair != alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs) = true then
            ok (c1, ar8, work3) else k1) = ok (opt_verify.VALID, a, w) →
        ps1.next_bar = alloc.vec.Vec.len ps1.bars ∧
          ps1.next_pair = alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs := by
      intro c1 k1 hc h
      subst hc
      isplit h
      · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
      rename_i g1
      isplit h
      · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
      isplit h
      · ok_inj h; exact absurd h.1 valid_ne_sync'.symm
      rename_i g3
      exact ⟨bne_false g1, bne_false g3⟩
    cases fo with
    | Bad e => exact absurd rfl (nb e)
    | Edge t a' => exact key rfl h
    | Exit t => exact key rfl h
    | Raise c r => exact key rfl h
  · have j1 := @PathGrows.gt_exit_ok
    have j2 := @PathGrows.gt_csr_exit_ok
    have j3 := @PathGrows.gt_raise_ok
    have j4 := @PathGrows.gt_path_loop3
    have j5 := @PathGrows.gt_path_loop5
    generalize X.cert.paths.val[pi.val] = px at h
    generalize X.cert.cut.paths.val[pi.val] = pc at h
    refine PathGrows.gt_apply (f := fun x => x.2.1) h ?_
    clear * - j1 j2 j3 j4 j5
    kcrawl

/-- **An accepted path's src walk**: from its start it returns `fo`, unless `fo` is a failure it consumed every
barrier and every pair, and the arena it ends in, which the end checks only grow, is in bounds (`EndFacts`) and has
register read leaves at role registers only. -/
theorem src_walk_of_acceptedL {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64)
      (fo : certcheck_mach.path_check.SrcOut) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psE : certcheck_mach.path_check.P) (wE : Std.U64),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) ∧
      (∀ e, fo = .Bad e → e = opt_verify.VALID) ∧
      ((∀ e, fo ≠ .Bad e) → psE.next_bar = alloc.vec.Vec.len psE.bars ∧
        psE.next_pair = alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs) ∧
      EndFacts X.f X.linked arE ∧ BeamcProofs.CertCheck.RegsIn.LeavesIn
        (fun r => ∃ q ∈ (alloc.vec.Vec.deref X.abi.reg_roles).val, q.val = r) arE := by
  obtain ⟨a, w, h, hE, -, -, hL⟩ := hA
  obtain ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, h1, h2, h3, h4, g⟩ := src_walk_of_path h
  exact ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, h1, h2, h3, h4, PathGrows.endFacts_down g hE,
    hL.of_prefix (PathGrows.prefix_down g hE)⟩

/-- `src_walk_of_acceptedL` without the end arena's leaves. -/
theorem src_walk_of_acceptedE {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64)
      (fo : certcheck_mach.path_check.SrcOut) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psE : certcheck_mach.path_check.P) (wE : Std.U64),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) ∧
      (∀ e, fo = .Bad e → e = opt_verify.VALID) ∧
      ((∀ e, fo ≠ .Bad e) → psE.next_bar = alloc.vec.Vec.len psE.bars ∧
        psE.next_pair = alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs) ∧
      EndFacts X.f X.linked arE := by
  obtain ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, h1, h2, h3, h4, h5, -⟩ := src_walk_of_acceptedL hA
  exact ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, h1, h2, h3, h4, h5⟩

/-- `src_walk_of_acceptedE` without the end arena's facts. -/
theorem src_walk_of_accepted {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64)
      (fo : certcheck_mach.path_check.SrcOut) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psE : certcheck_mach.path_check.P) (wE : Std.U64),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) ∧
      (∀ e, fo = .Bad e → e = opt_verify.VALID) ∧
      ((∀ e, fo ≠ .Bad e) → psE.next_bar = alloc.vec.Vec.len psE.bars ∧
        psE.next_pair = alloc.vec.Vec.len (X.cert.paths.val[pi.val]).pairs) := by
  obtain ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, h1, h2, h3, h4, -⟩ := src_walk_of_acceptedE hA
  exact ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, h1, h2, h3, h4⟩

/-- The arena an accepted path's src walk ends in is well formed, in bounds and typed. -/
theorem end_of_accepted {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → EndFacts X.f X.linked arE := by
  intro arS0 psS0 wS0 hs hpc hpx fo arE psE wE hw
  obtain ⟨_, _, _, _, _, _, _, _, _, hs', hw', -, -, hE⟩ := src_walk_of_acceptedE hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have e := Result.ok_injective (hw'.symm.trans hw)
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact hE

/-- **SRC-FIN**: the arena an accepted path's src walk ends in is in bounds and well formed, with linked literals only. -/
theorem fin_of_accepted {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → ArOK X.linked arE := by
  intro arS0 psS0 wS0 hs hpc hpx fo arE psE wE hw
  obtain ⟨fa, bd, -, -, lin, -⟩ := end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hw
  refine ⟨fa.2.2.1, ?_, fun a pre =>
    have h := BeamcProofs.RouteB.Cut.Word.finPre_of_facts fa a pre
    ⟨h.1, h.2, lin.of_prefix pre⟩⟩
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
  omega

/-! ## The walk's trace -/

/-- `src_walk` with src blocks: its blocks as a trace of `walkBody` from the first one. -/
theorem src_walk_trace {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64} {fo : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (nb : ∀ e, fo ≠ .Bad e) (hne : pc.f_blocks.val ≠ []) :
    ∃ bi going, Relation.ReflTransGen (ContStep (walkBody f px pc))
        (ar, ps, w, .Bad certcheck.CC_END, 0#usize, true) (ar', ps', w', fo, bi, going) ∧
      walkBody f px pc (ar', ps', w', fo, bi, going) = ok (done (fo, ar', ps', w')) := by
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  isplit h
  · ok_inj h; exact absurd h.1.symm (nb _)
  isplit h
  · ok_inj h; exact absurd h.1.symm (nb _)
  peel_bind h as ⟨_, start⟩
  peel_bind h as b with hemp
  have hb : b = false := by
    unfold alloc.vec.Vec.is_empty at hemp
    have := Result.ok_injective hemp
    rw [← this]; simp [hne]
  subst hb
  rw [if_neg (by simp)] at h
  peel_bind h as i3
  isplit h
  · ok_inj h; exact absurd h.1.symm (nb _)
  rw [if_neg (by simp)] at h
  unfold certcheck_mach.path_check.src_walk_loop1 at h
  obtain ⟨xn, chain, last⟩ := loop_trace (walkBody f px pc) _ _ h
  obtain ⟨a1, p1, w1, o1, bi1, g1⟩ := xn
  have hl := last
  unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at hl
  dsimp only at hl
  have e : (o1, a1, p1, w1) = (fo, ar', ps', w') := by
    split at hl
    · split at hl
      · peel_bind hl as ⟨⟨o, m⟩, a, p, w2⟩
        peel_bind hl
        simp at hl
      · exact ControlFlow.done.inj (Result.ok_injective hl)
    · exact ControlFlow.done.inj (Result.ok_injective hl)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  exact ⟨bi1, g1, chain, last⟩

/-- **A src walk that is over** (`SrcOver`) is at the accepted walk's own end, an edge that passes nothing. -/
theorem src_over_end {X : CutCtx World} {pi ci : Std.Usize} {arS0 arS arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64} {b k : Nat}
    (h : SrcOver X pi arS0 psS0 wS0 b k arS psS) {hpc : pi.val < X.cert.cut.paths.val.length}
    {hpx : pi.val < X.cert.paths.val.length} {fo : certcheck_mach.path_check.SrcOut}
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE)) (nb : ∀ e, fo ≠ .Bad e) :
    ∃ t a, fo = .Edge t a ∧ a.val = [] ∧ RaiseEnd X.f X.cert.cut.paths.val[pi.val] ∧ arS = arE ∧ psS = psE ∧
      b = t.val ∧ k = 0 := by
  obtain ⟨_, _, w, t, a, bi, going, ch, last, ha, hr, hb, hk⟩ := h
  obtain ⟨biE, gE, chE, lastE⟩ := src_walk_trace hwalk nb hr.ne
  rcases Relation.ReflTransGen.cases_head (rtg_to_last ch chE lastE) with e | ⟨d, hd, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, -, e3, -⟩ := e
    exact ⟨t, a, e3.symm, ha, hr, e1, e2, hb, hk⟩
  · have e := (show walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] _ = _ from hd).symm.trans last
    simp at e

/-- Every block of the src walk is no failure with `VALID`. -/
theorem block_nv {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {bi : Std.Usize} {w w' : Std.U64}
    {o : certcheck_mach.path_check.SrcOut} {more : Bool}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar', ps', w')) :
    o ≠ .Bad opt_verify.VALID := by
  have nf : (certcheck_mach.path_check.SrcOut.Bad certcheck.CC_FORMAT) ≠ .Bad opt_verify.VALID := by
    intro e; injection e with e; exact BeamcProofs.SsaSym.Ext.nv_format e
  unfold certcheck_mach.path_check.src_block at h
  peel_bind h as i with hi
  peel_bind h as b with hb
  isplit h
  · ok_inj h; rw [← h.1.1]; exact nf
  peel_bind h as arm with harm
  peel_bind h as sb with hsb
  peel_bind h as fr with hfr
  peel_bind h as nfail with hnf
  peel_bind h as ⟨ar1, ps1, w1, left⟩ with hloop
  obtain ⟨k1, chain, -⟩ := src_block_loop_trace hloop
  have hleft : left ≠ some (.Bad opt_verify.VALID) := by
    rcases Relation.ReflTransGen.cases_tail chain with e | ⟨z, -, hs⟩
    · have := congrArg (fun x : BState => x.2.2.2.2) e
      simp only at this
      rw [this]; simp
    · obtain ⟨a0, p0, w0, k0, l0⟩ := z
      obtain ⟨-, -, takes, r, a1, p1, w2, left1, st1, k2, -, hrow, hl, -, -, e⟩ := blk_cont hs
      have e5 := congrArg (fun x : BState => x.2.2.2.2) e
      simp only at e5
      rw [e5]
      have nr := BeamcProofs.SsaSym.Ext.src_row_nv hrow
      cases r <;> simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hl <;> subst hl
      · simp
      · simp
      · intro hc
        injection hc with hc
        injection hc with hc
        exact nr (by rw [hc])
  change (Std.bind _ _) = _ at h
  peel_bind h as byt with hbyt
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar2, ps2, w2, res⟩ with hmid
  change (Std.bind _ _) = _ at h
  peel_bind h as lastOnly with hlo
  have hres : res ≠ .Bad opt_verify.VALID := by
    cases left with
    | some x =>
      ok_inj hmid
      intro hc
      exact hleft (by rw [hmid.2.2.2, hc])
    | none =>
      change (ite _ _ _) = _ at hmid
      isplit hmid
      · ok_inj hmid; rw [← hmid.2.2.2]; exact nf
      · peel_bind hmid as i2 with hi2
        peel_bind hmid as ⟨r, ar4, ps4, w4⟩ with hterm
        peel_bind hmid as st3 with hst
        ok_inj hmid
        rw [← hmid.2.2.2]
        exact BeamcProofs.SsaSym.Ext.src_term_nv hterm
  cases res with
  | Bad x => change ok _ = _ at h; ok_inj h; rw [← h.1.1]; exact hres
  | Exit t => change ok _ = _ at h; ok_inj h; rw [← h.1.1]; simp
  | Raise c r => change ok _ = _ at h; ok_inj h; rw [← h.1.1]; simp
  | Edge t a =>
    change (Std.bind _ _) = _ at h
    peel_bind h as i2 with hi2
    isplit h
    · isplit h
      · ok_inj h; rw [← h.1.1]; exact nf
      peel_bind h as i4 with hi4
      isplit h
      · ok_inj h; rw [← h.1.1]; exact nf
      peel_bind h as ⟨b1, ps3⟩ with hbp
      change (ite _ _ _) = _ at h
      isplit h
      · ok_inj h; rw [← h.1.1]; simp
      · ok_inj h; rw [← h.1.1]; exact nf
    · ok_inj h; rw [← h.1.1]; simp

theorem nv_bad {c : Std.U8} (h : c ≠ opt_verify.VALID) :
    (certcheck_mach.path_check.SrcOut.Bad c) ≠ .Bad opt_verify.VALID := by
  intro e; injection e with e; exact h e

/-- **`src_walk` never fails with `VALID`**, so an accepted path's src walk does not fail. -/
theorem src_walk_nv {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64} {fo : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w')) :
    fo ≠ .Bad opt_verify.VALID := by
  have nf := nv_bad BeamcProofs.SsaSym.Ext.nv_format
  by_cases he : pc.f_blocks.val = []
  · rcases BeamcProofs.RouteB.Checker.CutPathsOf.src_walk_empty h he with ⟨t, a, rfl, -⟩ | ⟨c, rfl, hc⟩
    · simp
    · exact nv_bad hc
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  isplit h
  · ok_inj h; rw [← h.1]; exact nf
  isplit h
  · ok_inj h; rw [← h.1]; exact nf
  peel_bind h as ⟨_, start⟩
  peel_bind h as b with hemp
  have hb : b = false := by
    unfold alloc.vec.Vec.is_empty at hemp
    have := Result.ok_injective hemp
    rw [← this]; simp [he]
  subst hb
  rw [if_neg (by simp)] at h
  peel_bind h as i3
  isplit h
  · ok_inj h; rw [← h.1]; exact nf
  rw [if_neg (by simp)] at h
  unfold certcheck_mach.path_check.src_walk_loop1 at h
  obtain ⟨xn, chain, last⟩ := loop_trace (walkBody f px pc) _ _ h
  have ho : xn.2.2.2.1 ≠ .Bad opt_verify.VALID := by
    rcases Relation.ReflTransGen.cases_tail chain with e | ⟨z, -, hs⟩
    · rw [e]; exact nv_bad BeamcProofs.SsaSym.Ext.nv_end
    · obtain ⟨a0, p0, w0, o0, b0, g0⟩ := z
      obtain ⟨-, -, o, more, a1, p1, w1, bi1, hblk, -, e⟩ := walk_cont hs
      rw [e]; exact block_nv hblk
  obtain ⟨a1, p1, w1, o1, bi1, g1⟩ := xn
  have hl := last
  unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at hl
  dsimp only at hl
  have e : (o1, a1, p1, w1) = (fo, ar', ps', w') := by
    split at hl
    · split at hl
      · peel_bind hl as ⟨⟨o, m⟩, a, p, w2⟩
        peel_bind hl
        simp at hl
      · exact ControlFlow.done.inj (Result.ok_injective hl)
    · exact ControlFlow.done.inj (Result.ok_injective hl)
  simp only [Prod.mk.injEq] at e
  rw [← e.1]; exact ho

/-- An empty path's src walk consumes nothing. -/
theorem src_walk_empty_ps {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (he : pc.f_blocks.val = []) : ps' = ps := by
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  isplit h
  · ok_inj h; exact h.2.2.1.symm
  isplit h
  · ok_inj h; exact h.2.2.1.symm
  peel_bind h as ⟨_, start⟩
  peel_bind h as b with hemp
  have hb : b = true := by
    unfold alloc.vec.Vec.is_empty at hemp
    have := Result.ok_injective hemp
    rw [← this]; simp [he]
  subst hb
  rw [if_pos rfl, if_pos rfl] at h
  split at h
  · isplit h
    · ok_inj h; exact h.2.2.1.symm
    peel_bind h as ⟨params, ar1⟩
    change (ite _ _ _) = _ at h
    isplit h
    · ok_inj h; exact h.2.2.1.symm
    · ok_inj h; exact h.2.2.1.symm
  all_goals (ok_inj h; exact h.2.2.1.symm)

/-- **From a sync point to the next pairing** (EVENT-STEP's src side): the src walk's sync point has
fewer pairs than the path has tgt barriers, so the accepted walk goes on, silently, to the row or the
`TailCallBif` that consumes the next pair. -/
theorem src_to_next {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b0 b k : Nat} (hA : Accepted X pi ci ar0 w0)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (h0 : psS0.next_bar.val = psS0.next_pair.val)
    (more : psS.next_pair.val < psS0.bars.val.length) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      (wS : Std.U64) (x' : WSt) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (bu : Std.Usize)
      (fr : Std.U32) (z : BState),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' ∧
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z ∧
      Sil X.linked X.f X.cert.paths.val[pi.val] b k (arS, psS, wS) b' z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) ∧
      z.2.1.next_pair = psS.next_pair ∧ PairsAt X.f X.cert.paths.val[pi.val] sb bu fr z := by
  obtain ⟨hpc, hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨hbar, -⟩ := hall nb
  have finE := fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  refine ⟨hpc, hpx, ?_⟩
  obtain ⟨_, _, ⟨he, -, -, -, rfl⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ | ov := sy
  rotate_right
  · -- the walk is over: it consumed every barrier
    exfalso
    obtain ⟨_, _, -, -, hr, -, hps, -⟩ := src_over_end ov hwalk nb
    obtain ⟨biE, gE, chE, -⟩ := src_walk_trace hwalk nb hr.ne
    have hsyn : Sync2 psS0' psE := walk_cursors chE nb
    have h1 := hsyn.2 h0
    have h2 : psE.bars = psS0'.bars := congrArg (·.1) hsyn.log
    have h3 : psE.next_bar.val = psS0'.bars.val.length := by rw [hbar, h2]; rfl
    rw [hps] at more
    omega
  · -- no src block: every barrier was consumed at the start
    exfalso
    have hp := src_walk_empty_ps hwalk he
    subst hp
    have : psE.next_bar.val = psE.bars.val.length := by rw [hbar]; rfl
    omega
  · have hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [] := by
      intro he
      rw [he] at hbk; simp at hbk
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    have rest := rtg_to_last chB chE last
    have hsyn := walk_cursors chE nb
    have hlt : ∀ q : certcheck_mach.path_check.P, q.next_pair = psS.next_pair →
        q.next_pair.val < psE.next_pair.val := by
      intro q hq
      have h1 := hsyn.2 h0
      have h2 : psE.bars = psS0'.bars := congrArg (·.1) hsyn.log
      have h3 : psE.next_bar.val = psS0'.bars.val.length := by rw [hbar, h2]; rfl
      simp only at h1
      rw [hq]; omega
    rcases hpos with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, chR, rfl⟩
    · obtain ⟨x', b', sb, bu, fr, z', c1, c2, c3, c4, c5⟩ :=
        walk_to_pair (rowFr _ _) (termFr _ _) rest last finE nb (arS, psS, wB, 0#usize, none) b rfl hbk
          (.inl rfl) (hlt psS rfl)
      exact ⟨wB, x', b', sb, bu, fr, z', chB.trans c1, c2, c3, c4, c5⟩
    · obtain ⟨x', b', sb', bu', fr', z', c1, c2, c3, c4, c5⟩ :=
        walk_to_pair (rowFr _ _) (termFr _ _) rest last finE nb (arS, psS, wS, kk, none) b rfl hbk
          (.inr ⟨sb, bu, fr, ⟨rfl, hbk, hbu, hsb, ⟨arm, harm, hfr⟩, chR, rfl⟩⟩) (hlt psS rfl)
      exact ⟨wS, x', b', sb', bu', fr', z', chB.trans c1, c2, c3, c4, c5⟩

end BeamcProofs.CertCheck.CutWalk
