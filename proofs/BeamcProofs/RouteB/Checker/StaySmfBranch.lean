import BeamcProofs.CertCheck.SmfForEs
import BeamcProofs.CertCheck.SmfStayWire
import BeamcProofs.CertCheck.SmfStepDenote
import BeamcProofs.Opt.Extracted.SinkReads

/-!
# Branch-step helpers for `StayRunsOf`

Provides the three small leaf helpers needed to wire `.Branch` events in `StayRunsOf.lean`
without touching any already-green upstream module:
1. `hterm_branch_of_rowsAt`: mirror of `SmfRowsBridge.hterm_jump_of_rowsAt` for `.Branch`.
2. `smfForEs_of_branch`: mirror of `CutWalk.smfForEs_of_nonbranch` taking a single-step
   `smfStep` preservation callback on `.Branch`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.StaySmfBranch

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock ValId BlockId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (blockPc edge operand term termExt termBlockExt blockExt_rows ExtCtx Link)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.Ext (RowsAt)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWord (iter_det walkRun_det)
open BeamcProofs.RouteB.Checker.Walk (Iter WState)

/-- Mirror of `SmfRowsBridge.hterm_jump_of_rowsAt` for `.Branch` terminators. -/
theorem hterm_branch_of_rowsAt
    {names : ExtCtx} {code : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    (hrows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) :
    ∀ (blk0 : Nat) (b0 : SsaBlock) (cond : ValId)
      (then_bb : BlockId) (then_args : alloc.vec.Vec ValId)
      (else_bb : BlockId) (else_args : alloc.vec.Vec ValId),
      f.blocks.val[blk0]? = some b0 →
      b0.term = .Branch cond then_bb then_args else_bb else_args →
      ∃ ye ne,
        edge f base entry then_bb then_args.val = some ye ∧
        edge f base entry else_bb else_args.val = some ne ∧
        (code.blocks m)[blockPc f base blk0 + b0.instrs.val.length]? =
          some (.control (.condBr (operand entry cond) ye ne)) := by
  intro blk0 b0 cond then_bb then_args else_bb else_args hb0 hterm
  have hlt : blk0 < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := hrows blk0 hlt
  obtain rfl : b0 = blk := Option.some.inj (hb0.symm.trans hb')
  obtain ⟨hrl, -, back⟩ := blockExt_rows hbe
  obtain ⟨row, hrw⟩ : ∃ row, rws[b0.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : termBlockExt f base entry b0.term link
      (blockPc f base blk0 + b0.instrs.val.length) = some row := by
    rcases back b0.instrs.val.length row hrw with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  rw [hterm] at htb
  simp only [termBlockExt, termExt, term, Option.bind_eq_bind] at htb
  cases hye : edge f base entry then_bb then_args.val with
  | none => simp [hye] at htb
  | some ye =>
    cases hne : edge f base entry else_bb else_args.val with
    | none => simp [hye, hne] at htb
    | some ne =>
      simp [hye, hne] at htb
      subst htb
      exact ⟨ye, ne, rfl, rfl, hcode b0.instrs.val.length _ hrw⟩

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

/-- Mirror of `CutWalk.smfForEs_of_nonbranch` for `.Branch` events: transfers `SmfForEs`
from `psT` to `ps'` given a single-step `smfStep` preservation proof. -/
theorem smfForEs_of_branch {World : Type} {X : CutCtx World} (R : Reads) (gcG : GcGrows)
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {i : Nat} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {a cc : Std.U32} {t : Bool}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      y (ar, st, cur, .Branch a cc t, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Branch a cc t) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {Es : Env} (h : SmfForEs X pi ci ar0 w0 psT Es)
    (hidx_fn : ∀ {ar4s st2s ps0 w1 smf0 m zm psm qm},
      certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
        X.cert.cut.paths.val[pi.val] = ok smf0 →
      WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
          certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
        ps0 (smf0, w1) m zm psm qm →
      BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock X.f X.cert.cut.paths.val[pi.val] qm.1 ∧
        qm.1.env.val.length = X.f.val_types.val.length)
    (hstep : ∀ q0 st3 q1,
      BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock X.f X.cert.cut.paths.val[pi.val] q0.1 →
      q0.1.env.val.length = X.f.val_types.val.length →
      SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
        X.cert.cut.paths.val[pi.val] Es ar2 q0.1 →
      smfStep { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
        ar2 ps' st2 (.Branch a cc t) q0 st3 q1 →
      SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
        X.cert.cut.paths.val[pi.val] Es ar2 q1.1) :
    SmfForEs X pi ci ar0 w0 ps' Es := by
  have hy := iter_running hi
  obtain ⟨_, hpx, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0,
    hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  have hinc : measureP psT < measureP ps' := tgt_event_branch_lt hte
  have hpre_ev : y.1.nodes.val <+: ar.nodes.val :=
    (BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
      (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)).1
  have hg2 := (tgt_event_grow (barGrows gcG) hte).1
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
        z1.2.2.2.2 = true ∧ z1.1 = ar2 ∧
        SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
          X.cert.cut.paths.val[pi.val] Es ar2 q1.1 := by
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
          exact ⟨_, _, hwm, rfl, rfl,
            hstep qz st3_ qm (hidx_fn hsmf0 hz).1 (hidx_fn hsmf0 hz).2
              (hden0.mono_prefix (hpre_ev.trans hg2)) hsmf_⟩
        · exact ih hz (iter_running hi') (by omega)
  obtain ⟨z1, q1, hw1, hz1, haz1, hden1⟩ := extract_succ hw' hy' hge
  obtain ⟨hpre, hqeq⟩ := walkRun_smf_same_of_measureP_eq R gcG rfl hw1 hz1 hw' hy' hge (Nat.le_refl _)
  rw [hqeq]
  exact hden1.mono_prefix (haz1 ▸ hpre)

/-- Mirror of `SmfJumpLeaf.condBr_true_step` for a general boolean condition value `fl`. -/
theorem condBr_bool_step
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {cond : Operand} {ye ne : Edge} {fl : Bool} {pc0 : Nat}
    {σ : BeamcProofs.Spec.FullMachine.State World}
    {writes : List (Nat × FullVal)}
    (hrow : (p.blocks m)[pc0]? = some (.control (.condBr cond ye ne)))
    (hm : σ.currentModule = m)
    (hpc : σ.frame.point.pc = pc0)
    (hcond : cond.read σ.frame.regs = some (.bool fl))
    (hargs : (if fl then ye else ne).arguments.mapM
      (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) = some writes) :
    ∃ tr σ',
      FullSsa.step runtime p σ = .next tr σ' ∧
      σ'.currentModule = m ∧
      σ'.frame.point.pc = (if fl then ye else ne).target ∧
      σ'.frame.regs = writes.foldl (fun r (dst, v) => r.write dst v) σ.frame.regs := by
  have hst := BeamcProofs.SsaSym.Ext.step_at (runtime := runtime) (code := p) (s := σ)
    (by rw [hm, hpc]; exact hrow)
  have hce : BeamcProofs.Spec.FullSsa.exec runtime p σ (.control (.condBr cond ye ne)) =
      BeamcProofs.Spec.FullSsa.execEdge runtime σ (if fl then ye else ne) := by
    cases fl <;> simp [BeamcProofs.Spec.FullSsa.exec, BeamcProofs.Spec.FullSsa.execTerm, hcond]
  let s1 := σ.withRegs (writes.foldl (fun r (dst, v) => r.write dst v) σ.frame.regs)
  let tgt := (if fl then ye else ne).target
  have hjump : FullSsa.step runtime p σ = FullMachine.jump runtime s1 tgt := by
    rw [hst, hce, BeamcProofs.Spec.FullSsa.execEdge, hargs]
  by_cases hle : tgt ≤ s1.frame.point.pc
  · refine ⟨(s1.charge runtime 1).1, (s1.charge runtime 1).2.atPc tgt, ?_, ?_, rfl, ?_⟩
    · rw [hjump, FullMachine.jump, if_pos hle]
    · simp [FullMachine.State.atPc, FullMachine.State.charge, FullMachine.State.currentModule,
        FullMachine.State.withRegs, s1, ← hm]
    · simp [FullMachine.State.atPc, FullMachine.State.charge, FullMachine.State.withRegs, s1]
  · refine ⟨[], s1.atPc tgt, ?_, ?_, rfl, rfl⟩
    · rw [hjump, FullMachine.jump, if_neg hle]
    · simp [FullMachine.State.atPc, FullMachine.State.currentModule,
        FullMachine.State.withRegs, s1, ← hm]

/-- Mirror of `SmfValLinkBridge.condBr_true_writes_of_safe` for a general boolean condition. -/
theorem condBr_bool_writes_of_safe
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {cond : Operand} {ye ne : Edge} {fl : Bool} {pc0 : Nat}
    {σ : BeamcProofs.Spec.FullMachine.State World}
    (hrow : (p.blocks m)[pc0]? = some (.control (.condBr cond ye ne)))
    (hm : σ.currentModule = m)
    (hpc : σ.frame.point.pc = pc0)
    (hcond : cond.read σ.frame.regs = some (.bool fl))
    (hsafe : BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step runtime p) σ) :
    ∃ writes,
      (if fl then ye else ne).arguments.mapM
        (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) = some writes := by
  cases h : (if fl then ye else ne).arguments.mapM
      (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
  | some writes => exact ⟨writes, rfl⟩
  | none =>
    exfalso
    have hst : BeamcProofs.Spec.FullSsa.step runtime p σ = .stuck := by
      have h1 := BeamcProofs.SsaSym.Ext.step_at (runtime := runtime) (code := p) (s := σ)
        (by rw [hm, hpc]; exact hrow)
      have hce : BeamcProofs.Spec.FullSsa.exec runtime p σ (.control (.condBr cond ye ne)) =
          BeamcProofs.Spec.FullSsa.execEdge runtime σ (if fl then ye else ne) := by
        cases fl <;> simp [BeamcProofs.Spec.FullSsa.exec, BeamcProofs.Spec.FullSsa.execTerm, hcond]
      rw [h1, hce, BeamcProofs.Spec.FullSsa.execEdge, h]
    exact hsafe 0 [] σ (.nil σ) hst

/-- Combines `hterm_branch_of_rowsAt`, `condBr_bool_writes_of_safe`, `condBr_bool_step`, and
`safeFrom_next` to step a `.Branch` terminator to its target block entry `σ'`. -/
theorem branch_step_of_rowsAt
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {names : ExtCtx} {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {blk : Std.U32} {b : SsaBlock}
    {cond : ValId} {then_bb : BlockId} {then_args : alloc.vec.Vec ValId}
    {else_bb : BlockId} {else_args : alloc.vec.Vec ValId}
    {fl : Bool} {σ : BeamcProofs.Spec.FullMachine.State World}
    (hrows : ∀ b0, b0 < f.blocks.val.length → RowsAt names p m f base entry link b0)
    (hb : f.blocks.val[blk.val]? = some b)
    (hterm : b.term = .Branch cond then_bb then_args else_bb else_args)
    (hm : σ.currentModule = m)
    (hpc : σ.frame.point.pc = blockPc f base blk.val + b.instrs.val.length)
    (hsafe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime p) σ)
    (hcond : (operand entry cond).read σ.frame.regs = some (.bool fl)) :
    ∃ (ye ne : Edge) (writes : List (Nat × FullVal)) (tr : BeamcProofs.Spec.Trace)
      (σ' : BeamcProofs.Spec.FullMachine.State World),
      edge f base entry then_bb then_args.val = some ye ∧
      edge f base entry else_bb else_args.val = some ne ∧
      FullSsa.step runtime p σ = .next tr σ' ∧
      σ'.currentModule = m ∧
      σ'.frame.point.pc = (if fl then ye else ne).target ∧
      σ'.frame.regs = writes.foldl (fun r (dst, v) => r.write dst v) σ.frame.regs ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step runtime p) σ' := by
  obtain ⟨ye, ne, hye, hne, hrow⟩ :=
    hterm_branch_of_rowsAt hrows blk.val b cond then_bb then_args else_bb else_args hb hterm
  obtain ⟨writes, hargs⟩ := condBr_bool_writes_of_safe hrow hm hpc hcond hsafe
  obtain ⟨tr, σ', hst, hm', hpc', hregs'⟩ := condBr_bool_step hrow hm hpc hcond hargs
  exact ⟨ye, ne, writes, tr, σ', hye, hne, hst, hm', hpc', hregs',
    BeamcProofs.CertCheck.SmfDenoteOps.safeFrom_next hsafe hst⟩

/-- `smf_cur_init` initializes `smf.env` to length `f.val_types.val.length`. -/
theorem smf_cur_init_env_len
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction} {st : certcheck_mach.MState}
    {start_blk : Std.Usize} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {smf : certcheck_mach.path_check.SmfCur}
    (h : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf) :
    smf.env.val.length = f.val_types.val.length := by
  unfold certcheck_mach.path_check.smf_cur_init at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨env0, henv0, h⟩ := h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨env1, henv1, h⟩ := h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  have hlen0 : env0.val.length = f.val_types.val.length := by
    have hrep := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len f.val_types) ssa_sym.sym.NONE rfl
    rw [henv0] at hrep
    have hlen : env0.val = List.replicate (alloc.vec.Vec.len f.val_types).val ssa_sym.sym.NONE := by
      simpa [alloc.vec.Vec.new, List.resize] using hrep
    rw [hlen, List.length_replicate, alloc.vec.Vec.len]
    rfl
  have hlen1 : env1.val.length = env0.val.length := by
    unfold certcheck_mach.path_check.smf_cur_init_loop at henv1
    refine BeamcProofs.Opt.Escape.loop_success
      (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
        certcheck_mach.path_check.smf_cur_init_loop.body ar st x.1 x.2)
      (fun x => x.1.val.length = env0.val.length)
      (fun r => r.val.length = env0.val.length)
      ?_ ?_ (env0, 0#usize) env1 rfl henv1
    · rintro ⟨e1, i1⟩ ⟨e2, i2⟩ he step
      unfold certcheck_mach.path_check.smf_cur_init_loop.body at step
      dsimp only at he step ⊢
      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨n, -, step⟩ := step
        rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
        rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        have hr := ControlFlow.cont.inj (Result.ok_injective step)
        obtain ⟨rfl, -⟩ := Prod.mk.inj hr
        cases n
        case Val ov =>
          dsimp only at he1'
          rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
          rw [ite_eq_iff] at he1'; rcases he1' with ⟨_, he1'⟩ | ⟨_, he1'⟩
          · rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
            rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hmut, he1'⟩ := he1'
            have := Result.ok_injective he1'; subst this
            have hset := (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2
            simp [hset, he]
          · have := Result.ok_injective he1'; subst this; exact he
        all_goals
          dsimp only at he1'
          have := Result.ok_injective he1'; subst this; exact he
      · nomatch Result.ok_injective step
    · rintro ⟨e1, i1⟩ r hinv step
      unfold certcheck_mach.path_check.smf_cur_init_loop.body at step
      dsimp only at hinv step ⊢
      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
      · have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr; exact hinv
  split at h
  · have hr := Result.ok_injective h; subst hr; exact hlen1.trans hlen0
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h; subst hr; exact hlen1.trans hlen0
    · dsimp only at h
      split at h
      · have hr := Result.ok_injective h; subst hr; exact hlen1.trans hlen0
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        have hr := Result.ok_injective h; subst hr; exact hlen1.trans hlen0

/-- `smf_cur_init` initializes `smf.idx` to `0`. -/
theorem smf_cur_init_idx_zero
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction} {st : certcheck_mach.MState}
    {start_blk : Std.Usize} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {smf : certcheck_mach.path_check.SmfCur}
    (h : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf) :
    smf.idx = 0#usize := by
  unfold certcheck_mach.path_check.smf_cur_init at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  · have hr := Result.ok_injective h; subst hr; rfl
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h; subst hr; rfl
    · dsimp only at h
      split at h
      · have hr := Result.ok_injective h; subst hr; rfl
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        have hr := Result.ok_injective h; subst hr; rfl

/-- Connects `EnvDenoteSmf` + `env_get` + `denote = some (.bool fl)` to `Operand.read`. -/
theorem cond_read_of_denote
    {entry : List ValId} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : BeamcProofs.SsaSym.Env} {sm : certcheck_mach.path_check.SmfCur}
    {regs : BeamcProofs.Spec.FullMachine.RegFile}
    {cond : ValId} {i6 : Std.Usize} {cond_node : Std.U32} {fl : Bool}
    (hagree : BeamcProofs.CertCheck.SmfExecAdvance.EnvDenoteSmf f entry ar E sm.env.val regs)
    (hi6 : i6.val = cond.val)
    (hget : certcheck_mach.path_check.env_get (alloc.vec.Vec.deref sm.env) i6 = ok cond_node)
    (hcne : cond_node ≠ ssa_sym.sym.NONE)
    (hnr : ¬ BeamcProofs.SsaSym.Ext.RawId f cond)
    (hden : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar) E cond_node.val =
      some (.bool fl)) :
    (operand entry cond).read regs = some (.bool fl) := by
  have hreg := BeamcProofs.CertCheck.SmfExecAdvance.env_get_denote
    (List.prefix_refl _) hagree hi6 hget hcne hnr
  rw [hden] at hreg
  have hslot : (operand entry cond).read regs =
      regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry cond) := by
    simp [operand, BeamcProofs.Spec.FullSsa.Operand.read]
  rw [hslot]
  exact hreg.symm

/-- `smf_take_branch` preserves `sm.env.val.length` (both early `took = false` exits and
the `took = true` path through `smf_take_branch_loop2`). -/
theorem smf_take_branch_env_len
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {s s' : certcheck_mach.MState}
    {sm sm' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    (hlen : sm.env.val.length ≤ ssa_sym.sym.NONE.val)
    (h : certcheck_mach.path_check.smf_take_branch ar f pc s sm next_blk next_args =
      ok (took, ar', s', sm')) :
    sm'.env.val.length = sm.env.val.length := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; rfl
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; rfl
    · split at h
      · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; rfl
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr; rfl
        · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨ia0, hia0, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, hia1, h⟩ := h
          change (do
            let i7 ← sm.dec + 1#usize
            let i8 ← sm.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f s next_blk ia1
            ok (true, ar, st1, { sm with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
          have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr
          have hia0_res := BeamcProofs.CertCheck.SmfCurSound.smf_take_branch_loop1_resolve
            (fun u hu => absurd hu (by simp)) (fun u _ => rfl) hlen hia0
          exact (BeamcProofs.CertCheck.SmfCurSound.smf_take_branch_loop2_resolve
            (fun u w hw => hia0_res u (List.getElem?_eq_some_iff.mp hw).1 w hw) hia1).1

/-- Block parameters are duplicate-free under `UniqueDefs`. -/
theorem params_nodup_of_uniqueDefs
    {f : SsaFunction} (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    {k : Nat} {sb : SsaBlock} (hsb : f.blocks.val[k]? = some sb) :
    sb.params.val.Nodup := by
  have hlt : k < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb).1
  have hget : f.blocks.val[k]'hlt = sb := (List.getElem?_eq_some_iff.mp hsb).2
  have hsplit : f.blocks.val = f.blocks.val.take k ++ sb :: f.blocks.val.drop (k + 1) := by
    have h1 := (List.take_append_drop k f.blocks.val).symm
    rw [List.drop_eq_getElem_cons hlt, hget] at h1
    exact h1
  unfold BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs at uniq
  rw [hsplit, List.flatMap_append, List.flatMap_cons] at uniq
  have h1 := (List.nodup_append.mp uniq).2.1
  have h2 := (List.nodup_append.mp h1).1
  unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at h2
  exact (List.nodup_append.mp h2).1

/-- Length preservation for `gather_args` (`advance_smf_after_branch_loop0_loop0`). -/
theorem gather_args_len
    {v : alloc.vec.Vec Std.U32} {args : alloc.vec.Vec ValId} {vals : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
      v args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals) :
    vals.val.length = args.val.length :=
  (BeamcProofs.CertCheck.SmfLoopSpecs.gather_args_spec
    rfl (Nat.zero_le _)
    (fun _ _ hj => by simp [alloc.vec.Vec.new] at hj) h).1

/-- Convert `CutWalk.SmfDenoteAt` to the identical `SmfExecAdvance.SmfDenoteAt`. -/
def smfDenote_toAdv {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sm : certcheck_mach.path_check.SmfCur}
    (h : BeamcProofs.CertCheck.CutWalk.SmfDenoteAt runtime p m f base entry pc E ar sm) :
    BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar sm :=
  ⟨h.envIn, h.atDone⟩

/-- Convert `SmfExecAdvance.SmfDenoteAt` to the identical `CutWalk.SmfDenoteAt`. -/
def smfDenote_fromAdv {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {f : SsaFunction} {base : Nat} {entry : List ValId}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sm : certcheck_mach.path_check.SmfCur}
    (h : BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar sm) :
    BeamcProofs.CertCheck.CutWalk.SmfDenoteAt runtime p m f base entry pc E ar sm :=
  ⟨h.envIn, h.atDone⟩

/-- Wrapper around `SmfValLinkBridge.jump_leaf_of_rowsAt` discharging `Nodup` and `vals.length`. -/
theorem smf_jump_leaf
    {World : Type} {runtime : Runtime World} {p : Program} {m : Nat}
    {names : ExtCtx} {f : SsaFunction} {base : Nat} {entry : List ValId} {link : Link}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {E : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {sm : certcheck_mach.path_check.SmfCur}
    {blk next_blk : Std.U32} {b sb : SsaBlock}
    {target : BlockId} {args : alloc.vec.Vec ValId}
    {vals env' : alloc.vec.Vec Std.U32} {bi' : Std.Usize}
    (hrows : ∀ b0, b0 < f.blocks.val.length → RowsAt names p m f base entry link b0)
    (uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs f)
    (h : BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar sm)
    (hdn : sm.done = false)
    (hblk : pc.f_blocks.val[sm.bi.val]? = some blk)
    (hb : f.blocks.val[blk.val]? = some b)
    (hterm : b.term = .Jump target args)
    (hidx_end : sm.idx.val = b.instrs.val.length)
    (hnb : pc.f_blocks.val[bi'.val]? = some next_blk)
    (hsb : f.blocks.val[next_blk.val]? = some sb)
    (hnbeq : next_blk.val = target.val)
    (hlen_pa : sb.params.val.length = args.val.length)
    (hraw_edge : ∀ (k : Nat) (d a : ValId),
      sb.params.val[k]? = some d → args.val[k]? = some a →
      (BeamcProofs.SsaSym.Ext.RawId f a ↔ BeamcProofs.SsaSym.Ext.RawId f d))
    (hgather : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop0
      sm.env args (alloc.vec.Vec.new Std.U32) 0#usize = ok vals)
    (hwrite : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1
      sm.env sb.params vals 0#usize = ok env') :
    BeamcProofs.CertCheck.SmfExecAdvance.SmfDenoteAt runtime p m f base entry pc E ar
      { sm with bi := bi', idx := 0#usize, env := env' } :=
  BeamcProofs.CertCheck.SmfValLinkBridge.jump_leaf_of_rowsAt
    hrows h hdn hblk hb hterm hidx_end hnb hsb hnbeq
    (params_nodup_of_uniqueDefs uniq hsb)
    ((gather_args_len hgather).trans hlen_pa.symm)
    hraw_edge hgather hwrite

/-- `smf_cur_init` always establishes `SmfExecLoop.IdxInBlock` (`idx = 0`). -/
theorem smf_cur_init_idxInBlock
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction} {st : certcheck_mach.MState}
    {start_blk : Std.Usize} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {smf : certcheck_mach.path_check.SmfCur}
    (h : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf) :
    BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc smf := by
  intro _ _ _ _ _
  rw [smf_cur_init_idx_zero h]
  exact Nat.zero_le _

private theorem bind_ok_2 {α β γ} {x : Result (α × β)}
    {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

private theorem bind_ok_3 {α β γ δ} {x : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨⟨a, b, c⟩, hx, h⟩ := h; exact ⟨a, b, c, hx, h⟩

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

private theorem smf_step_pure_loop1_preserves
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {defs : alloc.vec.Vec (BeamcCore.Opt.ssa.ValId × Std.U32)} {di : Std.Usize}
    (h : certcheck_mach.path_check.smf_step_pure_loop1 smf defs di = ok smf') :
    smf'.bi = smf.bi ∧ smf'.idx = smf.idx ∧ smf'.done = smf.done ∧
      smf'.env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.smf_step_pure_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.path_check.SmfCur × Std.Usize) =>
      certcheck_mach.path_check.smf_step_pure_loop1.body defs x.1 x.2)
    (fun x => x.1.bi = smf.bi ∧ x.1.idx = smf.idx ∧ x.1.done = smf.done ∧
      x.1.env.val.length = smf.env.val.length)
    (fun r => r.bi = smf.bi ∧ r.idx = smf.idx ∧ r.done = smf.done ∧
      r.env.val.length = smf.env.val.length)
    ?_ ?_ (smf, di) smf' ⟨rfl, rfl, rfl, rfl⟩ h
  · rintro ⟨s1, i1⟩ ⟨s2, i2⟩ ⟨hbi, hidx, hdn, hlen⟩ step
    unfold certcheck_mach.path_check.smf_step_pure_loop1.body at step
    dsimp only at hbi hidx hdn hlen step ⊢
    split at step
    · obtain ⟨d, node, -, step⟩ := bind_ok_2 step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      refine ⟨hbi, hidx, hdn, ?_⟩
      rw [ite_eq_iff] at he1'; rcases he1' with ⟨_, he1'⟩ | ⟨_, he1'⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
        rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hb, he1'⟩ := he1'
        have := Result.ok_injective he1'; subst this
        obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
        dsimp only at hback
        rw [hback, List.length_set, hlen]
      · have := Result.ok_injective he1'; subst this; exact hlen
    · nomatch Result.ok_injective step
  · rintro ⟨s1, i1⟩ r ⟨hbi, hidx, hdn, hlen⟩ step
    unfold certcheck_mach.path_check.smf_step_pure_loop1.body at step
    dsimp only at hbi hidx hdn hlen step ⊢
    split at step
    · obtain ⟨_, _, -, step⟩ := bind_ok_2 step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact ⟨hbi, hidx, hdn, hlen⟩

private theorem smf_bind_barrier_many_loop0_preserves
    {ps : certcheck_mach.path_check.P} {smf : certcheck_mach.path_check.SmfCur}
    {v : alloc.vec.Vec certcheck_mach.path_check.Bar}
    {i1 i2 i3 i4 : Std.Usize} {b : Bool} {env : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.smf_bind_barrier_many_loop0 ps smf =
      ok (v, i1, i2, i3, i4, b, env)) :
    i1 = smf.bi ∧ i2 = smf.idx ∧ b = smf.done ∧ env = smf.env := by
  unfold certcheck_mach.path_check.smf_bind_barrier_many_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun s1 => certcheck_mach.path_check.smf_bind_barrier_many_loop0.body ps s1)
    (fun s1 => s1.bi = smf.bi ∧ s1.idx = smf.idx ∧ s1.done = smf.done ∧ s1.env = smf.env)
    (fun r => r.2.1 = smf.bi ∧ r.2.2.1 = smf.idx ∧ r.2.2.2.2.2.1 = smf.done ∧ r.2.2.2.2.2.2 = smf.env)
    ?_ ?_ smf (v, i1, i2, i3, i4, b, env) ⟨rfl, rfl, rfl, rfl⟩ h
  · intro s1 s2 ⟨hbi, hidx, hdn, henv⟩ step
    unfold certcheck_mach.path_check.smf_bind_barrier_many_loop0.body at step
    dsimp only at hbi hidx hdn henv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        have hr := ControlFlow.cont.inj (Result.ok_injective step)
        subst hr; exact ⟨hbi, hidx, hdn, henv⟩
      · nomatch Result.ok_injective step
    · nomatch Result.ok_injective step
  · intro s1 r ⟨hbi, hidx, hdn, henv⟩ step
    unfold certcheck_mach.path_check.smf_bind_barrier_many_loop0.body at step
    dsimp only at hbi hidx hdn henv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
      · have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr; exact ⟨hbi, hidx, hdn, henv⟩
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact ⟨hbi, hidx, hdn, henv⟩

private theorem smf_bind_barrier_one_loop_preserves
    {ps : certcheck_mach.path_check.P} {smf : certcheck_mach.path_check.SmfCur}
    {v : alloc.vec.Vec certcheck_mach.path_check.Bar}
    {i1 i2 i3 i4 : Std.Usize} {b : Bool} {env : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.smf_bind_barrier_one_loop ps smf =
      ok (v, i1, i2, i3, i4, b, env)) :
    i1 = smf.bi ∧ i2 = smf.idx ∧ b = smf.done ∧ env = smf.env := by
  unfold certcheck_mach.path_check.smf_bind_barrier_one_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun s1 => certcheck_mach.path_check.smf_bind_barrier_one_loop.body ps s1)
    (fun s1 => s1.bi = smf.bi ∧ s1.idx = smf.idx ∧ s1.done = smf.done ∧ s1.env = smf.env)
    (fun r => r.2.1 = smf.bi ∧ r.2.2.1 = smf.idx ∧ r.2.2.2.2.2.1 = smf.done ∧ r.2.2.2.2.2.2 = smf.env)
    ?_ ?_ smf (v, i1, i2, i3, i4, b, env) ⟨rfl, rfl, rfl, rfl⟩ h
  · intro s1 s2 ⟨hbi, hidx, hdn, henv⟩ step
    unfold certcheck_mach.path_check.smf_bind_barrier_one_loop.body at step
    dsimp only at hbi hidx hdn henv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        have hr := ControlFlow.cont.inj (Result.ok_injective step)
        subst hr; exact ⟨hbi, hidx, hdn, henv⟩
      · nomatch Result.ok_injective step
    · nomatch Result.ok_injective step
  · intro s1 r ⟨hbi, hidx, hdn, henv⟩ step
    unfold certcheck_mach.path_check.smf_bind_barrier_one_loop.body at step
    dsimp only at hbi hidx hdn henv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
      · have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr; exact ⟨hbi, hidx, hdn, henv⟩
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact ⟨hbi, hidx, hdn, henv⟩

private theorem smf_bind_barrier_many_loop1_env_len
    {v : alloc.vec.Vec certcheck_mach.path_check.Bar} {i : Std.Usize}
    {v1 v2 : alloc.vec.Vec Std.U32} {dsts : Slice BeamcCore.Opt.ssa.ValId} {i1 : Std.Usize}
    (h : certcheck_mach.path_check.smf_bind_barrier_many_loop1 v i v1 dsts i1 = ok v2) :
    v2.val.length = v1.val.length := by
  unfold certcheck_mach.path_check.smf_bind_barrier_many_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.smf_bind_barrier_many_loop1.body v i dsts x.1 x.2)
    (fun x => x.1.val.length = v1.val.length)
    (fun r => r.val.length = v1.val.length)
    ?_ ?_ (v1, i1) v2 rfl h
  · rintro ⟨e1, j1⟩ ⟨e2, j2⟩ he step
    unfold certcheck_mach.path_check.smf_bind_barrier_many_loop1.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at he1'; rcases he1' with ⟨_, he1'⟩ | ⟨_, he1'⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hb, he1'⟩ := he1'
        have := Result.ok_injective he1'; subst this
        obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
        dsimp only at hback
        rw [hback, List.length_set, he]
      · have := Result.ok_injective he1'; subst this; exact he
    · nomatch Result.ok_injective step
  · rintro ⟨e1, j1⟩ r he step
    unfold certcheck_mach.path_check.smf_bind_barrier_many_loop1.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he

private theorem smf_bind_barrier_many_preserves
    {ps : certcheck_mach.path_check.P} {smf smf1 : certcheck_mach.path_check.SmfCur}
    {want_op : Std.U32} {dsts : Slice BeamcCore.Opt.ssa.ValId} {r : Std.U8}
    (h : certcheck_mach.path_check.smf_bind_barrier_many ps smf want_op dsts = ok (r, smf1)) :
    smf1.bi = smf.bi ∧ smf1.idx = smf.idx ∧ smf1.done = smf.done ∧
      smf1.env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.smf_bind_barrier_many at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h
  obtain ⟨⟨v, i, i1, i2, i3, b, v1⟩, hlp, h⟩ := h
  obtain ⟨hbi, hidx, hdn, henv⟩ := smf_bind_barrier_many_loop0_preserves hlp
  subst hbi; subst hidx; subst hdn; subst henv
  have h1 : (if i3 ≥ v.len then ok ((1#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i3, done := smf.done, env := smf.env }) : Std.U8 × certcheck_mach.path_check.SmfCur)
    else do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice certcheck_mach.path_check.Bar) v i3
      if b1.op != want_op then ok (2#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i3, done := smf.done, env := smf.env })
      else if b1.results.len != dsts.len then ok (2#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i3, done := smf.done, env := smf.env })
      else do
        let v2 ← certcheck_mach.path_check.smf_bind_barrier_many_loop1 v i3 smf.env dsts 0#usize
        let i7 ← i3 + 1#usize
        ok (0#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i7, done := smf.done, env := v2 })) = ok (r, smf1) := h
  rw [ite_eq_iff] at h1; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1
    rw [ite_eq_iff] at h1; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
    · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_iff] at h1; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨v2, hv2, h1⟩ := h1
        rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1
        have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr
        exact ⟨rfl, rfl, rfl, smf_bind_barrier_many_loop1_env_len hv2⟩

private theorem smf_bind_barrier_one_preserves
    {ps : certcheck_mach.path_check.P} {smf smf1 : certcheck_mach.path_check.SmfCur}
    {want_op : Std.U32} {dst : BeamcCore.Opt.ssa.ValId} {r : Std.U8}
    (h : certcheck_mach.path_check.smf_bind_barrier_one ps smf want_op dst = ok (r, smf1)) :
    smf1.bi = smf.bi ∧ smf1.idx = smf.idx ∧ smf1.done = smf.done ∧
      smf1.env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.smf_bind_barrier_one at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h
  obtain ⟨⟨v, i, i1, i2, i3, b, v1⟩, hlp, h⟩ := h
  obtain ⟨hbi, hidx, hdn, henv⟩ := smf_bind_barrier_one_loop_preserves hlp
  subst hbi; subst hidx; subst hdn; subst henv
  have h1 : (if i3 ≥ v.len then ok ((1#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i3, done := smf.done, env := smf.env }) : Std.U8 × certcheck_mach.path_check.SmfCur)
    else do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice certcheck_mach.path_check.Bar) v i3
      if b1.op != want_op then ok (2#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i3, done := smf.done, env := smf.env })
      else if b1.results.len != 1#usize then ok (2#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i3, done := smf.done, env := smf.env })
      else do
        let res ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) b1.results 0#usize
        let i6 ← lift (UScalar.cast .Usize dst)
        let v2 ← if i6 < smf.env.len then do
            let i8 ← lift (UScalar.cast .Usize dst)
            let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) smf.env i8
            ok (index_mut_back res)
          else ok smf.env
        let i8 ← i3 + 1#usize
        ok (0#u8, { bi := smf.bi, idx := smf.idx, dec := i2, bar := i8, done := smf.done, env := v2 })) = ok (r, smf1) := h
  rw [ite_eq_iff] at h1; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
  · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1
    rw [ite_eq_iff] at h1; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
    · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_iff] at h1; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1
        rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1
        rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨v2, hv2, h1⟩ := h1
        rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨_, -, h1⟩ := h1
        have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr
        refine ⟨rfl, rfl, rfl, ?_⟩
        rw [ite_eq_iff] at hv2; rcases hv2 with ⟨_, hv2⟩ | ⟨_, hv2⟩
        · rw [BeamcProofs.Ssa.bind_eq_ok] at hv2; obtain ⟨_, -, hv2⟩ := hv2
          rw [BeamcProofs.Ssa.bind_eq_ok] at hv2; obtain ⟨⟨_, back⟩, hb, hv2⟩ := hv2
          have := Result.ok_injective hv2; subst this
          obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
          dsimp only at hback
          rw [hback, List.length_set]
        · have := Result.ok_injective hv2; subst this; rfl

private theorem smf_step_instr_preserves
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {ps : certcheck_mach.path_check.P} {st st1 : certcheck_mach.MState}
    {smf smf1 : certcheck_mach.path_check.SmfCur} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {r : Std.U8}
    (h : certcheck_mach.path_check.smf_step_instr ar f ps st smf ins = ok (r, ar1, st1, smf1)) :
    smf1.bi = smf.bi ∧ smf1.done = smf.done ∧ smf1.env.val.length = smf.env.val.length ∧
      (smf1.idx = smf.idx ∨ smf1.idx.val = smf.idx.val + 1) := by
  have htry : ∀ {r0 : Std.U8} {sm0 : certcheck_mach.path_check.SmfCur},
      certcheck_mach.path_check.smf_try_call ps smf ins = ok (r0, sm0) →
      sm0.bi = smf.bi ∧ sm0.done = smf.done ∧ sm0.env.val.length = smf.env.val.length ∧
        (sm0.idx = smf.idx ∨ sm0.idx.val = smf.idx.val + 1) ∧
        (r0 = 3#u8 → sm0.idx = smf.idx) := by
    intro r0 sm0 ht
    unfold certcheck_mach.path_check.smf_try_call at ht
    have hcall : ∀ {r2 : Std.U8} {sm2 : certcheck_mach.path_check.SmfCur},
        (sm2.bi = smf.bi ∧ sm2.idx = smf.idx ∧ sm2.done = smf.done ∧
          sm2.env.val.length = smf.env.val.length) →
        (if r2 = 0#u8 then do let i ← sm2.idx + 1#usize; ok (r2, { sm2 with idx := i })
         else ok (r2, sm2)) = ok (r0, sm0) →
        sm0.bi = smf.bi ∧ sm0.done = smf.done ∧ sm0.env.val.length = smf.env.val.length ∧
          (sm0.idx = smf.idx ∨ sm0.idx.val = smf.idx.val + 1) ∧
          (r0 = 3#u8 → sm0.idx = smf.idx) := by
      intro r2 sm2 ⟨hbi, hidx, hdn, hlen⟩ h1
      rw [ite_eq_iff] at h1; rcases h1 with ⟨hr2, h1⟩ | ⟨_, h1⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h1; obtain ⟨i, hi, h1⟩ := h1
        have hr := Result.ok_injective h1; obtain ⟨hr0, rfl⟩ := Prod.mk.inj hr
        have e := UScalar.add_equiv sm2.idx 1#usize; rw [hi] at e
        have hival : i.val = smf.idx.val + 1 := by
          have := e.2.1; rw [hidx] at this; simpa using this
        exact ⟨hbi, hdn, hlen, Or.inr hival, fun h3 => by
          have : (0#u8 : Std.U8) = 3#u8 := hr2.symm.trans (hr0.trans h3)
          exact absurd this (by decide)⟩
      · have hr := Result.ok_injective h1; obtain ⟨-, rfl⟩ := Prod.mk.inj hr
        exact ⟨hbi, hdn, hlen, Or.inl hidx, fun _ => hidx⟩
    cases ins <;>
      first
      | (have hr := Result.ok_injective ht; obtain ⟨-, rfl⟩ := Prod.mk.inj hr;
         exact ⟨rfl, rfl, rfl, Or.inl rfl, fun _ => rfl⟩)
      | (rw [BeamcProofs.Ssa.bind_eq_ok] at ht; obtain ⟨i, hi, ht⟩ := ht;
         have hr := Result.ok_injective ht; obtain ⟨hr0, rfl⟩ := Prod.mk.inj hr;
         have e := UScalar.add_equiv smf.idx 1#usize; rw [hi] at e;
         exact ⟨rfl, rfl, rfl, Or.inr (by simpa using e.2.1), fun h3 =>
           absurd (hr0.trans h3) (by decide)⟩)
      | (rw [ite_eq_iff] at ht; rcases ht with ⟨_, ht⟩ | ⟨_, ht⟩
         · have hr := Result.ok_injective ht; obtain ⟨-, rfl⟩ := Prod.mk.inj hr;
           exact ⟨rfl, rfl, rfl, Or.inl rfl, fun _ => rfl⟩
         · first
           | (dsimp at ht; obtain ⟨r2, sm2, hbind, ht⟩ := bind_ok_2 ht
              exact hcall (smf_bind_barrier_many_preserves hbind) ht)
           | (obtain ⟨r2, sm2, hbind, ht⟩ := bind_ok_2 ht
              exact hcall (smf_bind_barrier_one_preserves hbind) ht))
  unfold certcheck_mach.path_check.smf_step_instr at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
  obtain ⟨r0, sm0, ht, h⟩ := bind_ok_2 h
  have ⟨hbi0, hdn0, hlen0, hidx0, hr3⟩ := htry ht
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨hne3, h⟩
  · have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr
    exact ⟨hbi0, hdn0, hlen0, hidx0⟩
  · have hr0_eq : r0 = 3#u8 := UScalar.eq_of_val_eq (by simpa using hne3)
    have hidx0_eq : sm0.idx = smf.idx := hr3 hr0_eq
    obtain ⟨r2, ar2, sm2, hp, h⟩ := bind_ok_3 h
    have hr := Result.ok_injective h; obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj hr
    unfold certcheck_mach.path_check.smf_step_pure at hp
    rw [BeamcProofs.Ssa.bind_eq_ok] at hp; obtain ⟨uses, -, hp⟩ := hp
    rw [BeamcProofs.Ssa.bind_eq_ok] at hp; obtain ⟨⟨sm_a, args, missing⟩, hlp0, hp⟩ := hp
    have hsm_a : sm_a = sm0 := by
      unfold certcheck_mach.path_check.smf_step_pure_loop0 at hlp0
      refine BeamcProofs.Opt.Escape.loop_success
        (fun (x : alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
          certcheck_mach.path_check.smf_step_pure_loop0.body sm0 uses x.1 x.2.1 x.2.2)
        (fun _ => True) (fun r => r.1 = sm0) ?_ ?_ (alloc.vec.Vec.new Std.U32, false, 0#usize)
        (sm_a, args, missing) trivial hlp0
      · intro _ _ _ _; trivial
      · rintro ⟨a1, m1, i1⟩ r _ step
        unfold certcheck_mach.path_check.smf_step_pure_loop0.body at step
        dsimp only at step ⊢
        split at step
        · split at step
          · have := ControlFlow.done.inj (Result.ok_injective step); subst this; rfl
          · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
            rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
            rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
            split at step
            · nomatch Result.ok_injective step
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              nomatch Result.ok_injective step
        · have := ControlFlow.done.inj (Result.ok_injective step); subst this; rfl
    subst hsm_a
    have hp1 : (if missing = true then ok ((2#u8, ar, sm0) : Std.U8 × BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.SmfCur)
      else do
        let (isym, ar1) ← certcheck_mach.path_check.instr_sym ar f ins (alloc.vec.Vec.deref args)
        if ar1.overflow = true then ok (2#u8, ar1, sm0)
        else do
          let b ← ssa_sym.ssa.Kind.Insts.CoreCmpPartialEqKind.eq isym.kind BeamcCore.Opt.ssa_sym.ssa.Kind.Pure
          if b = true then
            if isym.fails = ssa_sym.sym.NONE then
              if core.option.Option.is_none isym.exit = true then do
                let smf2 ← certcheck_mach.path_check.smf_step_pure_loop1 sm0 isym.defs 0#usize
                let i ← smf2.idx + 1#usize
                ok (0#u8, ar1, { smf2 with idx := i })
              else ok (2#u8, ar1, sm0)
            else ok (2#u8, ar1, sm0)
          else ok (2#u8, ar1, sm0)) = ok (r2, ar2, sm2) := hp
    rw [ite_eq_iff] at hp1; rcases hp1 with ⟨_, hp1⟩ | ⟨_, hp1⟩
    · have hr := Result.ok_injective hp1; obtain ⟨-, -, rfl⟩ := Prod.mk.inj hr
      exact ⟨hbi0, hdn0, hlen0, hidx0⟩
    · obtain ⟨isym, ar3, -, hp1⟩ := bind_ok_2 hp1
      rw [ite_eq_iff] at hp1; rcases hp1 with ⟨_, hp1⟩ | ⟨_, hp1⟩
      · have hr := Result.ok_injective hp1; obtain ⟨-, -, rfl⟩ := Prod.mk.inj hr
        exact ⟨hbi0, hdn0, hlen0, hidx0⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at hp1; obtain ⟨_, -, hp1⟩ := hp1
        rw [ite_eq_iff] at hp1; rcases hp1 with ⟨_, hp1⟩ | ⟨_, hp1⟩
        · rw [ite_eq_iff] at hp1; rcases hp1 with ⟨_, hp1⟩ | ⟨_, hp1⟩
          · rw [ite_eq_iff] at hp1; rcases hp1 with ⟨_, hp1⟩ | ⟨_, hp1⟩
            · rw [BeamcProofs.Ssa.bind_eq_ok] at hp1; obtain ⟨sm_b, hlp1, hp1⟩ := hp1
              obtain ⟨hbi_b, hidx_b, hdn_b, hlen_b⟩ := smf_step_pure_loop1_preserves hlp1
              rw [BeamcProofs.Ssa.bind_eq_ok] at hp1; obtain ⟨i, hi, hp1⟩ := hp1
              have hr := Result.ok_injective hp1; obtain ⟨-, -, rfl⟩ := Prod.mk.inj hr
              have e := UScalar.add_equiv sm_b.idx 1#usize; rw [hi] at e
              exact ⟨hbi_b.trans hbi0, hdn_b.trans hdn0, hlen_b.trans hlen0,
                Or.inr (by have := e.2.1; rw [hidx_b, hidx0_eq] at this; simpa using this)⟩
            · have hr := Result.ok_injective hp1; obtain ⟨-, -, rfl⟩ := Prod.mk.inj hr
              exact ⟨hbi0, hdn0, hlen0, hidx0⟩
          · have hr := Result.ok_injective hp1; obtain ⟨-, -, rfl⟩ := Prod.mk.inj hr
            exact ⟨hbi0, hdn0, hlen0, hidx0⟩
        · have hr := Result.ok_injective hp1; obtain ⟨-, -, rfl⟩ := Prod.mk.inj hr
          exact ⟨hbi0, hdn0, hlen0, hidx0⟩

/-- `advance_smf_after_branch_loop0` preserves `SmfExecLoop.IdxInBlock`. -/
theorem advance_smf_after_branch_loop0_idxInBlock
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st1 : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work work1 : Std.U64}
    {n0 hops steps : Std.Usize} {pause : Bool}
    {bi idx dec bar : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32}
    (hidx0 : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc smf)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar1, st1, bi, idx, dec, bar, done1, env, work1)) :
    BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc
      { bi := bi, idx := idx, dec := dec, bar := bar, done := done1, env := env } := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc x.2.2.1)
    (fun r => BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc
      { bi := r.2.2.1, idx := r.2.2.2.1, dec := r.2.2.2.2.1, bar := r.2.2.2.2.2.1,
        done := r.2.2.2.2.2.2.1, env := r.2.2.2.2.2.2.2.1 })
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar1, st1, bi, idx, dec, bar, done1, env, work1)
    hidx0 h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ hidx step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hidx step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨i1, hi1, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨blk, hblk, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
              · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨b, hb, step⟩ := step
                have hi1_get : pc.f_blocks.val[sm1.bi.val]? = some i1 := by
                  have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
                  rw [List.getElem?_eq_getElem hlt, heq]
                have hblk_val : blk.val = i1.val := by
                  simp [lift] at hblk; subst hblk; simp
                have hb_get : f.blocks.val[i1.val]? = some b := by
                  have ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
                  rw [← hblk_val, List.getElem?_eq_getElem hlt, heq]
                rw [ite_eq_iff] at step; rcases step with ⟨hlt_idx, step⟩ | ⟨_, step⟩
                · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨ins, _, step⟩ := step
                  have hlt_b : sm1.idx.val < b.instrs.val.length := by
                    simpa [alloc.vec.Vec.len] using hlt_idx
                  obtain ⟨r0, ar1', st1', smf1', hsi, step⟩ := bind_ok_4 step
                  have ⟨hbi1, hdn1, _, hidx1⟩ := smf_step_instr_preserves hsi
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
                    intro _ blk' b' hbi' hb'
                    rw [hbi1] at hbi'
                    simp only [hi1_get, Option.some.injEq] at hbi'; subst blk'
                    simp only [hb_get, Option.some.injEq] at hb'; subst b'
                    rcases hidx1 with h0 | h0
                    · rw [h0]; omega
                    · omega
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
                      intro _ blk' b' hbi' hb'
                      rw [hbi1] at hbi'
                      simp only [hi1_get, Option.some.injEq] at hbi'; subst blk'
                      simp only [hb_get, Option.some.injEq] at hb'; subst b'
                      rcases hidx1 with h0 | h0
                      · rw [h0]; omega
                      · omega
                · generalize b.term = tm at step
                  cases tm
                  case Jump target args =>
                    repeat' first
                      | (have hr := ControlFlow.cont.inj (Result.ok_injective step);
                         obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr;
                         simp [BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock])
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step)
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                        · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                          rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                          · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                            obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step
                            rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                              · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨_, _, sm1', _, hbr, step⟩ := bind_ok_4 step
                                  have hsm1' : BeamcProofs.CertCheck.SmfExecLoop.IdxInBlock f pc sm1' := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [BeamcProofs.Ssa.bind_eq_ok] at hbr; obtain ⟨_, -, hbr⟩ := hbr;
                                       obtain ⟨_, _, _, _, htb, hbr⟩ := bind_ok_4 hbr;
                                       have hr := Result.ok_injective hbr;
                                       obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr;
                                       exact BeamcProofs.CertCheck.SmfExecLoop.smf_take_branch_idxInBlock htb)
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hsm1'
                                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hsm1'
                                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                  obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
                            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                              obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hidx
                  all_goals
                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; intro hd; cases hd
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r hidx step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hidx step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · cases Result.ok_injective step
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · cases Result.ok_injective step
              · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · cases Result.ok_injective step
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · cases Result.ok_injective step
                    · cases Result.ok_injective step
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
            cases sm1; simp only at hdn; subst hdn; exact hidx
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
          cases sm1; simp only at hdn; subst hdn; exact hidx
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
        cases sm1; simp only at hdn; subst hdn; exact hidx
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr
      cases sm1; simp only at hdn; subst hdn; exact hidx

/-- `advance_smf_after_branch_loop0_loop1` (writing jump params into `sm.env`) preserves length. -/
theorem advance_smf_after_branch_loop0_loop1_env_len
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {vals : alloc.vec.Vec Std.U32} {pi : Std.Usize}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 v prm vals pi = ok v') :
    v'.val.length = v.val.length := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body prm vals x.1 x.2)
    (fun x => x.1.val.length = v.val.length)
    (fun r => r.val.length = v.val.length)
    ?_ ?_ (v, pi) v' rfl h
  · rintro ⟨e1, i1⟩ ⟨e2, i2⟩ he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨e1', he1', step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at he1'; rcases he1' with ⟨_, he1'⟩ | ⟨_, he1'⟩
      · rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
        rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨_, -, he1'⟩ := he1'
        rw [BeamcProofs.Ssa.bind_eq_ok] at he1'; obtain ⟨⟨_, back⟩, hb, he1'⟩ := he1'
        have := Result.ok_injective he1'; subst this
        obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
        dsimp only at hback
        rw [hback, List.length_set, he]
      · have := Result.ok_injective he1'; subst this; exact he
    · nomatch Result.ok_injective step
  · rintro ⟨e1, i1⟩ r he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0_loop1.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he

/-- `advance_smf_after_branch_loop0` preserves `sm.env.val.length` whenever `sm.env.val.length ≤ NONE`. -/
theorem advance_smf_after_branch_loop0_env_len
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st1 : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work work1 : Std.U64}
    {n0 hops steps : Std.Usize} {pause : Bool}
    {bi idx dec bar : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32}
    (hlen : smf.env.val.length ≤ ssa_sym.sym.NONE.val)
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar1, st1, bi, idx, dec, bar, done1, env, work1)) :
    env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.2.2.1.env.val.length = smf.env.val.length)
    (fun r => r.2.2.2.2.2.2.2.1.val.length = smf.env.val.length)
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar1, st1, bi, idx, dec, bar, done1, env, work1) rfl h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at he step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · cases Result.ok_injective step; exact he
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
              · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨_, _, _, smf1', hsi, step⟩ := bind_ok_4 step
                  obtain ⟨-, -, hlen1, -⟩ := smf_step_instr_preserves hsi
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hlen1.trans he
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hlen1.trans he
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hlen1.trans he
                · generalize b.term = tm at step
                  cases tm
                  case Jump target args =>
                    dsimp only at step
                    rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                      rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                      · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                        · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                          · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                            rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨env', henv', step⟩ := step
                            rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                            rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                            have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
                            exact (advance_smf_after_branch_loop0_loop1_env_len henv').trans he
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                        obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                      · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                        · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                          rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                            obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                          · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                            obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step
                            rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                              · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨_, _, sm1', _, hbr, step⟩ := bind_ok_4 step
                                  have hsm1' : sm1'.env.val.length = sm1.env.val.length := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [BeamcProofs.Ssa.bind_eq_ok] at hbr; obtain ⟨_, -, hbr⟩ := hbr;
                                       obtain ⟨_, _, _, _, htb, hbr⟩ := bind_ok_4 hbr;
                                       have hr := Result.ok_injective hbr;
                                       obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr;
                                       exact smf_take_branch_env_len (by omega) htb)
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hsm1'.trans he
                                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact hsm1'.trans he
                                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                                  obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                              obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
                  all_goals
                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr; exact he
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r he step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at he step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · cases Result.ok_injective step
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · cases Result.ok_injective step
              · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · cases Result.ok_injective step
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · cases Result.ok_injective step
                    · cases Result.ok_injective step
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact he

/-- `advance_smf_after_branch` preserves `smf.env.val.length` when `smf.env.val.length ≤ NONE`. -/
theorem advance_smf_after_branch_env_len
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st1 : certcheck_mach.MState}
    {smf smf1 : certcheck_mach.path_check.SmfCur} {work work1 : Std.U64}
    (hlen : smf.env.val.length ≤ ssa_sym.sym.NONE.val)
    (h : certcheck_mach.path_check.advance_smf_after_branch ar f pc px ps st smf work =
      ok (ar1, st1, smf1, work1)) :
    smf1.env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.advance_smf_after_branch at h
  rw [BeamcProofs.Ssa.bind_eq_ok] at h
  obtain ⟨⟨a', s', bi, idx, dec, bar, dn, env, w'⟩, hloop, h⟩ := h
  have hr := Result.ok_injective h
  obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
  exact advance_smf_after_branch_loop0_env_len hlen hloop

/-- `maybe_advance_smf_loop` preserves `smf.env.val.length`. -/
theorem maybe_advance_smf_loop_env_len
    {smf : certcheck_mach.path_check.SmfCur} {n i : Std.Usize}
    {bi idx dec bar : Std.Usize} {dn : Bool} {env : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.maybe_advance_smf_loop smf n i = ok (bi, idx, dec, bar, dn, env)) :
    env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.maybe_advance_smf_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.path_check.SmfCur × Std.Usize) =>
      certcheck_mach.path_check.maybe_advance_smf_loop.body n x.1 x.2)
    (fun x => x.1.env.val.length = smf.env.val.length)
    (fun r => r.2.2.2.2.2.val.length = smf.env.val.length)
    ?_ ?_ (smf, i) (bi, idx, dec, bar, dn, env) rfl h
  · rintro ⟨sm1, i1⟩ ⟨sm2, i2⟩ he step
    unfold certcheck_mach.path_check.maybe_advance_smf_loop.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨w, -, step⟩ := step
      have hne : ∀ v, (if w != ssa_sym.sym.NONE then do
            let i2 ← lift (UScalar.cast .Usize w)
            if i2 ≥ n then
              let (_, b) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) sm1.env i1
              ok (b ssa_sym.sym.NONE)
            else ok sm1.env
          else ok sm1.env) = ok v → v.val.length = sm1.env.val.length := by
        intro v hv
        split at hv
        · rw [BeamcProofs.Ssa.bind_eq_ok] at hv; obtain ⟨_, -, hv⟩ := hv
          split at hv
          · obtain ⟨_, b, hb, hv⟩ := bind_ok_2 hv
            have hr := Result.ok_injective hv
            subst hr
            obtain ⟨_, -, hback⟩ := BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hb
            dsimp only at hback
            rw [hback, List.length_set]
          · exact congrArg (fun x : alloc.vec.Vec Std.U32 => x.val.length) (Result.ok_injective hv).symm
        · exact congrArg (fun x : alloc.vec.Vec Std.U32 => x.val.length) (Result.ok_injective hv).symm
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨v, hv, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr
      exact (hne v hv).trans he
    · nomatch Result.ok_injective step
  · rintro ⟨sm1, i1⟩ r he step
    unfold certcheck_mach.path_check.maybe_advance_smf_loop.body at step
    dsimp only at he step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact he

/-- `maybe_advance_smf` preserves `smf.env.val.length` when `smf.env.val.length ≤ NONE`. -/
theorem maybe_advance_smf_env_len
    {code : Std.U8} {is_br : Bool} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : certcheck_mach.path_check.P}
    {st st1 : certcheck_mach.MState} {smf smf1 : certcheck_mach.path_check.SmfCur}
    {work work1 : Std.U64}
    (hlen : smf.env.val.length ≤ ssa_sym.sym.NONE.val)
    (h : certcheck_mach.path_check.maybe_advance_smf code is_br ar f pc px ps st smf work =
      ok (st1, smf1, work1)) :
    smf1.env.val.length = smf.env.val.length := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  split at h
  · split at h
    · split at h
      · have hr := Result.ok_injective h
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; rfl
      · rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h
        obtain ⟨_, _, smf_a, _, hadv, h⟩ := bind_ok_4 h
        rw [BeamcProofs.Ssa.bind_eq_ok] at h
        obtain ⟨⟨bi, idx, dec, bar, dn, env⟩, hloop, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr
        exact (maybe_advance_smf_loop_env_len hloop).trans (advance_smf_after_branch_env_len hlen hadv)
    · have hr := Result.ok_injective h
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; rfl
  · have hr := Result.ok_injective h
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; rfl

/-- `WalkRun` preserves `q.1.env.val.length` when `q0.1.env.val.length ≤ NONE`. -/
theorem walkRun_env_len
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (hlen : q0.1.env.val.length ≤ ssa_sym.sym.NONE.val)
    (hw : WalkRun s choices cfg x0 ps0 q0 n y ps q) :
    q.1.env.val.length = q0.1.env.val.length := by
  induction hw with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ _ hsmf ih =>
    obtain ⟨_, _, -, -, hmay⟩ := hsmf
    exact (maybe_advance_smf_env_len (by rw [ih]; exact hlen) hmay).trans ih

end BeamcProofs.RouteB.Checker.StaySmfBranch
