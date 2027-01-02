import BeamcProofs.CertCheck.ExcDecide
import BeamcProofs.CertCheck.RaisedRow
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.RouteB.Checker.CutStepGlue

/-!
# A path that claims the other outcome of its last call has lost its source (`SRC-OFF`, U1; P2)

* `barrier_lits`: at a barrier of an accepted path the finished log is the log there, whose literals are of epochs up
  to the barrier's, and more; both logs have the barrier.
* `srcOff_of_exc`: an accepted exception check whose claim (`tk`) is not the word the result is pinned to.
* `raisedOff`: its instance for a row that raised at a call that returned (`RaisedOff`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.Ext (Log TakenExc ext_prefix)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)

variable {World : Type}

/-- A saturating successor that is in range. -/
theorem epoch_succ_val {a b : Std.U32} (h : b.val = a.val + 1) :
    (core.num.U32.saturating_add a 1#u32).val = b.val := by
  have hb : b.val ≤ U32.max := by scalar_tac
  have hm : UScalar.max UScalarTy.U32 = U32.max := by
    first | exact UScalar.max_UScalarTy_U32_eq | rfl | simp [U32.max]
  have h1 : (1#u32 : Std.U32).val = 1 := rfl
  have bound : min U32.max (a.val + (1#u32 : Std.U32).val) < 2 ^ 32 := by rw [U32.max_eq]; omega
  have e : (core.num.U32.saturating_add a 1#u32).val = min U32.max (a.val + (1#u32 : Std.U32).val) := by
    simp only [core.num.U32.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, hm]
    rw [Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using bound)]
  rw [e, h1]
  omega

/-- **The log at a barrier and at the walk's end.** -/
theorem barrier_lits (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    st2.epoch.val = st.epoch.val + 1 ∧ (∃ l, psS0.lit_at.val = ps'.lit_at.val ++ l) ∧
      (∀ x ∈ ps'.lit_at.val, x.2.2.2.val ≤ st.epoch.val) ∧
      ∃ bar, psS0.bars.val[psT.bars.val.length]? = some bar ∧ ps'.bars.val[psT.bars.val.length]? = some bar ∧
        bar.epoch = st.epoch := by
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, -, rk, -⟩ := tgt_rest R ht hy hs
  have hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  have rest := rtg_rest hz run end_stuck
  have evz := iter_evEp R hi (.inr (fun k hk => by cases hk)) (.inr ⟨.inl hy, rfl⟩)
  have hep : st.epoch.val = y.2.1.epoch.val := by
    rcases evz with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact h
  obtain ⟨e1, -, ev1, rk1, -⟩ := run_rec R hz (.inl rfl) (.inr ⟨.inl hy, rfl⟩) rk
  cases tgt_event_rec R hte with
  | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
  | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
  | barrier res L prev nw h1 h2 h3 h4 h5 _ _ h6 =>
    obtain ⟨-, -, -, -, later⟩ := run_rec R rest (.inr (fun k hk => by cases hk)) ev1 rk1
    simp only [Prod.mk.injEq] at hlog
    refine ⟨h1, ?_, fun x hx => ?_, { step := step, op := op, imm := imm, args := args, results := res, epoch := st.epoch },
      ?_, ?_, rfl⟩
    · obtain ⟨⟨A, hA, -⟩, -⟩ := later
      exact ⟨A, by rw [hlog.2.2.1]; exact hA⟩
    · rw [h4] at hx
      rw [hep]
      exact (rk.1 x hx).1
    · rw [hlog.1]
      exact bar_final h5 later
    · rw [h5, List.getElem?_append_right le_rfl]
      simp

/-- **An accepted exception check that claims the other outcome** (`SrcOff`'s record facts): `tk`, what the path takes
the call to have done, is not what the pinned result word says. -/
theorem srcOff_of_exc (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {npin : Nat → Option (BitVec 64)}
    -- the source row's exception check, after its pair
    {arP arF : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 ps2 : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {rr : alloc.vec.Vec Std.U32} {handler : Std.U32} {tk : Bool}
    {w w' : Std.U64} {ex : Std.U8}
    (hex : certcheck_mach.path_check.exc_decide arP ps1 px rr.deref handler tk w = ok (ex, arF, ps2, w'))
    (hv : ex = certcheck_mach.path_check.EXC_RAISED ∨ ex = opt_verify.VALID ∧ handler ≠ ssa_sym.sym.NONE)
    (hlog : Log ps1 = Log psS0) (hnb : ps1.next_bar.val = psT.bars.val.length + 1)
    (hrr : ∀ bar, psS0.bars.val[psT.bars.val.length]? = some bar → rr = bar.results)
    (pre : arS0.nodes.val <+: arF.nodes.val)
    (pin : ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      ∃ w, npin r.val = some w ∧ tk ≠ decide (w = BeamcProofs.Sim.MachEv.theNonValue)) :
    SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin := by
  intro arS0' psS0' wS0' hs'
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  obtain ⟨he2, ⟨l, hl⟩, hle, bar, hb1, hb2, hbe⟩ := barrier_lits R ht hy hs hpc hsg hi hte
  obtain ⟨r, nv, lit, ep, stp, ic, A, B, n, bar', hres, hic, hc, hnv, hn, hbar, hep, hA, hAn⟩ :=
    ExcDecide.exc_decide_lit hex hv
  simp only [Prod.mk.injEq] at hlog
  obtain rfl : n = psT.bars.val.length := by omega
  rw [hlog.1, hb1] at hbar
  obtain rfl := Option.some.inj hbar
  have epv : ep.val = st2.epoch.val := by rw [hep, hbe]; exact epoch_succ_val he2
  have hres' : bar.results.val = [r] := by rw [← hrr bar hb1]; simpa [alloc.vec.Vec.deref] using hres
  obtain ⟨wr, hw, hne⟩ := pin bar r hb2 hres'
  rw [hlog.2.2.1, hl] at hA
  -- the check's literal is past the barrier: those before are of earlier epochs
  obtain ⟨A', hA', hl'⟩ : ∃ A', A = ps'.lit_at.val ++ A' ∧ l = A' ++ (stp, lit, tk, ep) :: B := by
    rcases List.append_eq_append_iff.mp hA with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
    · exact ⟨a, h1, h2⟩
    · cases c with
      | nil => exact ⟨[], by rw [h1]; simp, by simpa using h2.symm⟩
      | cons x c =>
        exfalso
        rw [List.cons_append] at h2
        have hx := (List.cons.inj h2).1
        have := hle x (by rw [h1]; simp)
        rw [← hx] at this
        simp only at this
        omega
  refine ⟨A', B, stp, lit, r, nv, ep, ic, tk, abi.TERM_THE_NON_VALUE, wr, arF, by rw [hl, hl'],
    fun x hx hh => ?_, epv, pre, hc, hic, hnv, hw, by
      have heq : BitVec.ofNat 64 abi.TERM_THE_NON_VALUE.val = BeamcProofs.Sim.MachEv.theNonValue := by
        unfold abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
        decide
      rw [heq]; exact hne⟩
  exact hAn x (by rw [hA']; exact List.mem_append_right _ hx) (UScalar.eq_of_val_eq (hh.trans epv.symm))

/-- **An accepted branch-only `MapGetElements` check that claims the other outcome** (`SrcOff`'s record facts):
`tk`, whether the source path took the miss edge, disagrees with `flag = 0`. -/
theorem srcOff_of_prim_branch (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {npin : Nat → Option (BitVec 64)}
    {arP arF : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 ps2 : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Slice Std.U32} {handler flag : Std.U32} {tk : Bool}
    {w w' : Std.U64} {out : certcheck_mach.path_check.RowOut}
    (hpd : certcheck_mach.path_check.prim_bo_row arP ps1 px defs res handler tk w = ok (out, arF, ps2, w'))
    (hr0 : res.val[0]? = some flag)
    (hv : out = .Left handler (alloc.vec.Vec.new Std.U32) ∨ out = .Next)
    (hlog : Log ps1 = Log psS0) (hnb : ps1.next_bar.val = psT.bars.val.length + 1)
    (hfl : ∀ bar, psS0.bars.val[psT.bars.val.length]? = some bar → bar.results.val[0]? = some flag)
    (pre : arS0.nodes.val <+: arF.nodes.val)
    (pin : ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val[0]? = some r →
      ∃ w, npin r.val = some w ∧ tk ≠ decide (w = BitVec.ofNat 64 0)) :
    SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin := by
  intro arS0' psS0' wS0' hs'
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  obtain ⟨he2, ⟨l, hl⟩, hle, bar, hb1, hb2, hbe⟩ := barrier_lits R ht hy hs hpc hsg hi hte
  obtain ⟨nv, lit, ep, stp, ic, A, B, n, bar', hic, hc, hnv, hn, hbar, hep, hA, hAn⟩ :=
    ExcDecide.prim_bo_row_lit hpd hr0 hv
  simp only [Prod.mk.injEq] at hlog
  obtain rfl : n = psT.bars.val.length := by omega
  rw [hlog.1, hb1] at hbar
  obtain rfl := Option.some.inj hbar
  have epv : ep.val = st2.epoch.val := by rw [hep, hbe]; exact epoch_succ_val he2
  obtain ⟨wr, hw, hne⟩ := pin bar flag hb2 (hfl bar hb1)
  rw [hlog.2.2.1, hl] at hA
  obtain ⟨A', hA', hl'⟩ : ∃ A', A = ps'.lit_at.val ++ A' ∧ l = A' ++ (stp, lit, tk, ep) :: B := by
    rcases List.append_eq_append_iff.mp hA with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
    · exact ⟨a, h1, h2⟩
    · cases c with
      | nil => exact ⟨[], by rw [h1]; simp, by simpa using h2.symm⟩
      | cons x c =>
        exfalso
        rw [List.cons_append] at h2
        have hx := (List.cons.inj h2).1
        have := hle x (by rw [h1]; simp)
        rw [← hx] at this
        simp only at this
        omega
  refine ⟨A', B, stp, lit, flag, nv, ep, ic, tk, 0#u64, wr, arF, by rw [hl, hl'],
    fun x hx hh => ?_, epv, pre, hc, hic, hnv, hw, hne⟩
  exact hAn x (by rw [hA']; exact List.mem_append_right _ hx) (UScalar.eq_of_val_eq (hh.trans epv.symm))

private def reads0 : Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-- **`RaisedOff` holds**: the raised row's check claims a raise. -/
theorem raisedOff (X : CutCtx World) : RaisedOff X := by
  intro pi ci ar0 w0 hA i y psT lits ht hpc hsg ar ar2 st st2 cur cur2 ps' step op imm args hi hte npin pin
    arS0 psS0 wS0 hs hpx x' b' sb bu fr z h1 h2 h hn notPrim
  have hy := iter_running hi
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, -, -, hnb0, -, -⟩ :=
    barrier_epochs reads0 BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows ht hy hs hpc hsg hi hte
  obtain ⟨-, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs
    (srcSync_row (b0 := 0) (hpc := hpc) (hpx := hpx) h1 h2) hnb0 (fun _ he => absurd he hne)
  obtain ⟨t, a, ar', psr, w', ins, uses, argsv, ar1, ⟨z', hstep, rfl⟩, -, hins, -, -, -, -, htk,
    -⟩ := raisedAt_exc h2 h
  rcases htk with ⟨-, arb, s3, -, -, tk⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, hb2, hb2op, hexc, htne, hcb⟩
  swap
  · -- `CallBif` paired with `B_CALL_APPLY` handler barrier (`call_bif_apply_row`)
    have hcb' := hcb
    unfold certcheck_mach.path_check.call_bif_apply_row at hcb'
    by_cases h1c : z.2.1.next_pair ≥ (X.cert.paths.val[pi.val]).pairs.len
    · rw [if_pos h1c] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h1c] at hcb'
    by_cases h2c : z.2.1.next_bar ≥ z.2.1.bars.len
    · rw [if_pos h2c] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h2c] at hcb'
    obtain ⟨⟨ts_c, ss_c⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨b_c, hb_c, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨imm_ok, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    by_cases h3 : (ts_c != b_c.step) = true
    · rw [if_pos h3] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h3] at hcb'
    by_cases h4 : (ss_c != z.2.1.step) = true
    · rw [if_pos h4] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h4] at hcb'
    by_cases h5 : (b_c.op != certcheck_mach.path_check.B_CALL_APPLY) = true
    · rw [if_pos h5] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h5] at hcb'
    by_cases h6 : imm_ok = true
    swap
    · rw [if_neg h6] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_pos h6] at hcb'
    obtain ⟨i1, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    by_cases h7 : (b_c.args.len != i1) = true
    · rw [if_pos h7] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h7] at hcb'
    obtain ⟨i4, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨⟨m_want, _⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨i5, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨⟨f_want, ar2'⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    change (if ar2'.overflow = true then _ else _) = _ at hcb'
    by_cases hov2 : ar2'.overflow = true
    · rw [if_pos hov2] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hov2] at hcb'
    obtain ⟨m_got, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨f_got, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    by_cases hm : (m_got != m_want) = true
    · rw [if_pos hm] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hm] at hcb'
    by_cases hf : (f_got != f_want) = true
    · rw [if_pos hf] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hf] at hcb'
    obtain ⟨⟨ar3', _, ok1⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    change (if ok1 = true then _ else _) = _ at hcb'
    by_cases hok1 : ok1 = true
    swap
    · rw [if_neg hok1] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_pos hok1] at hcb'
    obtain ⟨b1_c, hb1_c, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨res_b, hres_b, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨i6, hi6, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨i7, hi7, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    obtain ⟨⟨s_i, ar4'⟩, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    change (if ar4'.overflow = true then _ else _) = _ at hcb'
    by_cases hov4 : ar4'.overflow = true
    · rw [if_pos hov4] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hov4] at hcb'
    change (if (s_i.defs.len != res_b.len) = true then _ else _) = _ at hcb'
    by_cases hlen' : (s_i.defs.len != res_b.len) = true
    · rw [if_pos hlen'] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hlen'] at hcb'
    obtain ⟨b_rn, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    by_cases hbrn : b_rn = true
    swap
    · rw [if_neg hbrn] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_pos hbrn] at hcb'
    have hh : (t != ssa_sym.sym.NONE) = true := by simpa [bne_iff_ne] using htne
    rw [if_pos hh] at hcb'
    obtain ⟨⟨ex, ar5, ps_e, w_e⟩, hex, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    change (if ex = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb'
    by_cases hexr : ex = certcheck_mach.path_check.EXC_RAISED
    swap
    · rw [if_neg hexr] at hcb'
      by_cases hnv : (ex != BeamcCore.CertCheck.opt_verify.VALID) = true
      · rw [if_pos hnv] at hcb'; exact absurd (Result.ok_injective hcb') (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hnv] at hcb'
      obtain ⟨i10, -, hcb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
      obtain ⟨i11, -, hcb2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb1
      obtain ⟨⟨_, back⟩, -, hcb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb2
      exact absurd (Result.ok_injective hcb3) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_pos hexr] at hcb'
    obtain ⟨_, -, hcb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb'
    have hcb_eq := Result.ok_injective hcb'
    simp only [Prod.mk.injEq] at hcb_eq
    obtain ⟨-, har5, -, -⟩ := hcb_eq
    rw [har5] at hex
    have h6v : i6.val = z.2.1.next_bar.val + 1 := by
      have := UScalar.add_equiv z.2.1.next_bar 1#usize; rw [hi6] at this; simp at this; simpa using this.2.1
    obtain ⟨hlt_b1, hg_b1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb1_c
    have hbar_c : z.2.1.bars.val[z.2.1.next_bar.val]? = some b1_c :=
      (List.getElem?_eq_getElem hlt_b1).trans (congrArg some hg_b1.symm)
    have hres_b_eq : res_b = b1_c.results := by
      unfold alloc.vec.CloneVec.clone at hres_b
      obtain ⟨sv, hsv, hres_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres_b
      have sp := Slice.clone_spec (clone := liftFun1 core.clone.impls.CloneU32.clone) (s := b1_c.results.slice) (fun _ _ => rfl)
      rw [hsv] at sp
      have hs' := (Aeneas.Std.WP.spec_ok _).mp sp
      subst hs'; have := Result.ok_injective hres_b; subst this; rfl
    obtain ⟨hpc', hpx', arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
    obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
    have nb : ∀ e, fo ≠ .Bad e := by
      intro e he
      have := hbad e he
      subst this
      exact src_walk_nv hwalk he
    have finE := fin_of_accepted hA _ _ _ hs hpc' hpx' _ _ _ _ hwalk
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    obtain ⟨nov, bd, -⟩ := arOK_down (raised_fr (rtg_to_last h1 chE last) last nb h2 hstep) finE
    have g : Fr z.1 z'.1 := rows_fr (rowFr _ _) (.single hstep)
    have pz : z.1.nodes.val <+: z'.1.nodes.val := ext_prefix (g.2 nov (by omega))
    refine srcOff_of_exc reads0 ht hy hs hpc hsg hi hte hex (.inl hexr) logZ (by simp only; omega) ?_
      (preZ.trans pz) ?_
    · intro bar' hb'
      rw [show z.2.1.bars = psS0'.bars from congrArg (·.1) logZ, curZ, hn, hb'] at hbar_c
      rw [hres_b_eq, Option.some.inj hbar_c]
    · intro bar' r' hb' hr'
      obtain ⟨w, hw, hne'⟩ := pin bar' r' hb' hr'
      exact ⟨w, hw, by simpa using hne'⟩
  rcases tk with ⟨-, -, key, r, ar3, ps1, w1, ps2, -, hp, -, -, -, hex, -⟩ | htpb
  swap
  · exfalso
    rcases raised_call_exc hA hs h1 h2 h with ⟨d, m, fn, xs, t', hcb⟩ | ⟨ds, fn, xs, t', hcd, -⟩ | ⟨ds, pa, t', hpr⟩
    · rw [hins] at hcb; cases hcb
      obtain ⟨_, -, _, _, _, _, _, hkey, -, -, his, -⟩ := htpb
      unfold certcheck_mach.path_check.is_prim_branch_only at his
      split at his
      · rename_i hk1
        unfold certcheck_mach.path_check.barrier_key certcheck_mach.path_check.B_CALL_BIF
          certcheck_mach.path_check.B_PRIM at hkey
        obtain ⟨_, -, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hb2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        obtain ⟨_, -, hb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2
        have := Option.some.inj (Result.ok_injective hb3)
        rw [← this] at hk1
        simp only [certcheck_mach.path_check.B_PRIM] at hk1
        exact absurd hk1 (by decide)
      · exact absurd (Result.ok_injective his) (by decide)
    · rw [hins] at hcd; cases hcd
      obtain ⟨_, -, _, _, _, _, _, hkey, -, -, his, -⟩ := htpb
      unfold certcheck_mach.path_check.is_prim_branch_only at his
      split at his
      · rename_i hk1
        unfold certcheck_mach.path_check.barrier_key at hkey
        obtain ⟨_, -, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        obtain ⟨_, -, hb2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
        obtain ⟨_, -, hb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2
        have := Option.some.inj (Result.ok_injective hb3)
        rw [← this] at hk1
        simp only [certcheck_mach.path_check.B_CALL_DIRECT, certcheck_mach.path_check.B_PRIM] at hk1
        exact absurd hk1 (by decide)
      · exact absurd (Result.ok_injective his) (by decide)
    · exact notPrim ds pa t' hpr
  obtain ⟨nb1, held⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hp
  obtain ⟨bar, hbar, hrr, -, -⟩ := pair_barrier_shape hp
  have logP : Log ps1 = Log z.2.1 := congrArg (·.1.1) held
  -- the arena the row leaves is in the walk's last one
  obtain ⟨hpc', hpx', arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  have finE := fin_of_accepted hA _ _ _ hs hpc' hpx' _ _ _ _ hwalk
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  obtain ⟨nov, bd, -⟩ := arOK_down (raised_fr (rtg_to_last h1 chE last) last nb h2 hstep) finE
  have g : Fr z.1 z'.1 := rows_fr (rowFr _ _) (.single hstep)
  have pz : z.1.nodes.val <+: z'.1.nodes.val := ext_prefix (g.2 nov (by omega))
  refine srcOff_of_exc reads0 ht hy hs hpc hsg hi hte hex (.inl rfl) (logP.trans logZ) (by omega) ?_
    (preZ.trans pz) ?_
  · intro bar' hb'
    rw [show z.2.1.bars = psS0'.bars from congrArg (·.1) logZ, curZ, hn, hb'] at hbar
    rw [hrr, Option.some.inj hbar]
  · intro bar' r' hb' hr'
    obtain ⟨w, hw, hne⟩ := pin bar' r' hb' hr'
    exact ⟨w, hw, by simpa using hne⟩

end BeamcProofs.CertCheck.CutWalk
