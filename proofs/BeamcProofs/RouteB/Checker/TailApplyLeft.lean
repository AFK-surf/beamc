import BeamcProofs.RouteB.Checker.LeftEnd

/-!
# A tail apply's exit is a waiting source's (TAIL-MFA)

`tail_lastBar`: in a tail resolver's exit the last barrier the walk passed is the resolver's own. A `CallRt ApplyMfa`'s
is a `B_TAIL_APPLY`, which no row of the source pairs, so the source waits at its `TailCallApply` (`tailApply_left`):
`StepW`'s `.ret` clause, whose source is in the function, meets the packed resolver's exit only.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.TailApplyLeft

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AliveStep (barrier_alive)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (tgtAt_prev)
open BeamcProofs.CertCheck.CutShape (barrierAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.PendPin (Rets)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.RouteB.Checker.EmptyInner (armRun_succ next_step)
open BeamcProofs.RouteB.Checker.EmptyMoved (armRun_head)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- A tail resolver's barrier is a paired one. -/
theorem tailBar_ne {barOp : Std.U32}
    (ho : barOp = mach_verify.segprod.B_CALL_BIF ∨ barOp = mach_verify.segprod.B_TAIL_APPLY ∨
      barOp = mach_verify.segprod.B_TAIL_FUN) :
    barOp ≠ mach_verify.segprod.B_BIFCMP := by
  rcases ho with rfl | rfl | rfl
  · unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_BIFCMP; decide
  · unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_BIFCMP; decide
  · unfold mach_verify.segprod.B_TAIL_FUN mach_verify.segprod.B_BIFCMP; decide

/-- A `Barrier` event has the operation and immediates of the step the walk is at. -/
theorem barrierEv_is (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : WState} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor}
    {step op : Std.U32} {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32}
    (h : Iter s choices y (ar', st', cur', .Barrier step op imm a, false)) {stp : opt_verify.seg.SymStep}
    (hs : s.steps.val[y.2.2.1.step.val]? = some stp) {op' imm' args' roots'}
    (hk : stp.kind = .Barrier op' imm' args' roots') :
    op = op' ∧ imm.val = imm'.val ∧ a.val.length = args'.val.length := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running h
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hs hy ⊢
  subst hy
  unfold Iter at h
  obtain ⟨ho, hres, -⟩ := BeamcProofs.CertCheck.SameArgs.stop_args h hs hk
  exact ⟨ho.1, ho.2, by simpa [alloc.vec.Vec.deref] using (BeamcProofs.CertCheck.SameArgs.resolveAll_good R hres).1⟩

private theorem bind_ok_iff {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y → ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

private theorem xreg_words_loop_len {n : U32} :
    ∀ {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {out out' : alloc.vec.Vec U32} {i : Usize},
      i.val ≤ n.val →
      mach_verify.segprod.xreg_words_loop ar n out i = ok (ar', out') →
      out'.val.length = out.val.length + (n.val - i.val) := by
  intro ar ar' out out' i hi h
  unfold mach_verify.segprod.xreg_words_loop at h
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize) =>
      mach_verify.segprod.xreg_words_loop.body n x.1 x.2.1 x.2.2)
    (fun s => s.2.2.val ≤ n.val ∧ s.2.1.val.length + (n.val - s.2.2.val) = out.val.length + (n.val - i.val))
    (fun r => r.2.val.length = out.val.length + (n.val - i.val))
    (by
      rintro ⟨ar1, out1, i1⟩ ⟨ar2, out2, i2⟩ ⟨hle, hsum⟩ hbody
      dsimp only at hle hsum
      unfold mach_verify.segprod.xreg_words_loop.body at hbody
      simp only [lift, bind_ok] at hbody
      by_cases hlt : i1 < UScalar.cast .Usize n
      · rw [ite_eq_left hlt] at hbody
        obtain ⟨⟨i2v, ar2v⟩, -, hbody⟩ := bind_ok_iff _ _ _ hbody
        obtain ⟨outp, hp, hbody⟩ := bind_ok_iff _ _ _ hbody
        obtain ⟨i3, hi3, hbody⟩ := bind_ok_iff _ _ _ hbody
        have hbody' := Result.ok_injective hbody
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at hbody'
        obtain ⟨-, rfl, rfl⟩ := hbody'
        have hlen : outp.val.length = out1.val.length + 1 := by
          unfold alloc.vec.Vec.push at hp
          dsimp only at hp
          split at hp
          · have hp' := Result.ok_injective hp
            cases hp'
            simp
          · simp at hp
        have hv1 : (UScalar.cast .Usize n : Usize).val = n.val := by scalar_tac
        have hv3 : i3.val = i1.val + 1 := by
          have hs := UScalar.add_equiv i1 1#usize
          rw [hi3] at hs; simp at hs; omega
        have hlt' : i1.val < n.val := by scalar_tac
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · rw [ite_eq_right hlt] at hbody
        have hbody' := Result.ok_injective hbody
        simp at hbody')
    (by
      rintro ⟨ar1, out1, i1⟩ ⟨ar2, out2⟩ ⟨hle, hsum⟩ hbody
      dsimp only at hle hsum
      unfold mach_verify.segprod.xreg_words_loop.body at hbody
      simp only [lift, bind_ok] at hbody
      by_cases hlt : i1 < UScalar.cast .Usize n
      · rw [ite_eq_left hlt] at hbody
        obtain ⟨⟨i2v, ar2v⟩, -, hbody⟩ := bind_ok_iff _ _ _ hbody
        obtain ⟨outp, hp, hbody⟩ := bind_ok_iff _ _ _ hbody
        obtain ⟨i3, hi3, hbody⟩ := bind_ok_iff _ _ _ hbody
        have hbody' := Result.ok_injective hbody
        simp at hbody'
      · rw [ite_eq_right hlt] at hbody
        have hbody' := Result.ok_injective hbody
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at hbody'
        obtain ⟨-, rfl⟩ := hbody'
        have hv1 : (UScalar.cast .Usize n : Usize).val = n.val := by scalar_tac
        have hge : n.val ≤ i1.val := by scalar_tac
        dsimp only
        omega)
    (ar, out, i) (ar', out') ⟨hi, rfl⟩ h

private theorem xreg_words_len {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {args : alloc.vec.Vec U32}
    (h : mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar')) :
    args.val.length = n.val := by
  unfold mach_verify.segprod.xreg_words at h
  simp only [lift, bind_ok] at h
  by_cases hgt : UScalar.cast .Usize n > abi.CTX_X_REG_COUNT
  · rw [ite_eq_left hgt] at h
    have h' := Result.ok_injective h
    simp at h'
  · rw [ite_eq_right hgt] at h
    obtain ⟨⟨ar1, out⟩, hl, h⟩ := bind_ok_iff _ _ _ h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simpa [alloc.vec.Vec.new] using xreg_words_loop_len (Nat.zero_le _) hl

variable {X : CutCtx World} {W : SegCalls} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {t : List (Nat × Nat)}

/-- **In a tail resolver's exit the last barrier passed is the resolver's.** -/
theorem tail_lastBar (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) :
    ∀ (i : Nat) (y : WState) (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (ch : Nat),
      TgtAt X pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true → t[i]? = some (y.2.2.1.step.val, ch) →
      W.C ci y.2.2.1.step.val = some cl → cl.pB.steps.val.length < y.2.2.1.step.val →
      ∃ bar, psT.bars.val[psT.bars.val.length - 1]? = some bar ∧
        (bar.op = mach_verify.segprod.B_CALL_BIF ∨ bar.op = mach_verify.segprod.B_TAIL_APPLY ∨
          bar.op = mach_verify.segprod.B_TAIL_FUN) ∧
        ((∃ n, cl.op = .CallRt .ApplyMfa n) → bar.op = mach_verify.segprod.B_TAIL_APPLY) ∧
        ∃ stp args' roots', X.segs.val[ci.val].steps.val[cl.pB.steps.val.length]? = some stp ∧
          W.C ci cl.pB.steps.val.length = some cl ∧
          ∃ imm', stp.kind = .Barrier bar.op imm' args' roots' ∧ bar.imm.val = imm'.val ∧
          bar.args.val.length = args'.val.length := by
  obtain ⟨_, _, harm⟩ := id ct
  have tc := tailCall_of_tailRes tl
  intro i
  induction i with
  | zero =>
    intro y psT lits ch _ _ hn _ hl
    obtain ⟨ch0, h0⟩ := armRun_head harm
    rw [h0] at hn
    have := congrArg Prod.fst (Option.some.inj hn)
    simp only at this
    omega
  | succ i ih =>
    intro y psT lits ch ht hy hn hc hl
    have hlt : i + 1 < t.length := (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨y0, ps0, lits0, ht0, hy0, -, -, stepM⟩ := tgtAt_prev hA ct hlt hpc hsg ht hy
    obtain ⟨⟨n, ch0⟩, hn0⟩ : ∃ x, t[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨a, ha, -⟩ := armRun_succ harm hn0 hn
    obtain ⟨c0, hc0, -⟩ := I.get n a ha
    obtain ⟨-, -, -, _, -, h1⟩ := tail_steps I hc tc
    obtain ⟨_, -, hlt', h2⟩ := next_step I ne sf harm hn0 hn hc0 hc
    rcases h2 with ⟨-, h⟩ | ⟨rfl, -⟩
    · omega
    obtain ⟨-, -, -, b, hb, h3⟩ := tail_steps I hc0 tc
    cases ha.symm.trans hb
    have cur0 : ∀ {z : WState}, Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y0 z →
        (z.2.2.2.2 = false → ∀ k, z.2.2.2.1 ≠ .Bad k) → y0.2.2.1.step.val = n := fun hi nb => by
      have h := cursor_at ct ht0 hy0 hsg hi nb
      rw [hn0] at h
      exact (Option.some.inj h).symm
    have run : y.2.2.2.2 = false → ∀ k, y.2.2.2.1 ≠ .Bad k := fun h => by rw [hy] at h; cases h
    rcases h3 with ⟨e, barOp, imm, args, roots, hbar, hrt, hk⟩ | ⟨e, hk⟩ | ⟨e, -⟩
    · -- from the `Barrier` itself
      have hba : barrierAt X.segs.val[ci.val] n = true := by
        rw [barrierAt_of ha]
        simp only [hk]
        simpa [bne_iff_ne] using tailBar_ne hbar
      rcases stepM with ⟨hi, -⟩ | ⟨ar, st, cur, ev, ar2, st2, cur2, hi, hte, -⟩
      · exfalso
        have h := ((iter_barrier_iff hi run).mp (by rw [cur0 hi run]; exact hba)).1
        rw [hy] at h
        cases h
      · have nb := nobad_of_event ct ht0 hpc hsg hi hte
        have e0 := cur0 hi fun _ => nb
        obtain ⟨-, _, _, _, _, rfl⟩ := (iter_barrier_iff hi fun _ => nb).mp (by rw [e0]; exact hba)
        obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hb1⟩ := barrier_alive gcG.2 hte
        have hg : ∀ (l : List certcheck_mach.path_check.Bar) x, (l ++ [x])[(l ++ [x]).length - 1]? = some x :=
          fun l x => by simp
        rw [hb1]
        obtain ⟨ho, hi', hlen⟩ := barrierEv_is R hi (by rw [e0]; exact ha) hk
        have hnB : n = cl.pB.steps.val.length := by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        refine ⟨_, hg _ _, by simpa [ho] using hbar, fun hx => by simpa [ho] using hrt hx, a, args, roots, ?_, ?_, imm, ?_, hi', hlen⟩
        · rw [← hnB]; exact ha
        · rw [← hnB]; exact hc0
        · rw [ho]; exact hk
    · -- from the `Float`: no barrier between
      have hba : barrierAt X.segs.val[ci.val] n = false := by
        rw [barrierAt_of ha]
        simp only [hk]
      rcases stepM with ⟨hi, rfl⟩ | ⟨ar, st, cur, ev, ar2, st2, cur2, hi, hte, -⟩
      · have e0 := cur0 hi run
        exact ih y0 _ lits0 ch0 ht0 hy0 (by rw [e0]; exact hn0) (by rw [e0]; exact hc0) (by rw [e0]; omega)
      · have nb := nobad_of_event ct ht0 hpc hsg hi hte
        have e0 := cur0 hi fun _ => nb
        have hnB : ¬ ∃ a b c d, ev = .Barrier a b c d := fun h => by
          have h1 := (iter_barrier_iff hi fun _ => nb).mpr ⟨rfl, h⟩
          rw [e0, hba] at h1
          cases h1
        have eb : psT.bars = ps0.bars := by
          cases tgt_event_rec R hte with
          | same _ _ _ e => rw [e]
          | lit _ _ _ _ _ _ _ _ _ e _ => exact e
          | gc _ _ _ _ _ _ _ _ e _ _ => exact e
          | barrier => exact absurd ⟨_, _, _, _, rfl⟩ hnB
        rw [eb]
        exact ih y0 _ lits0 ch0 ht0 hy0 (by rw [e0]; exact hn0) (by rw [e0]; exact hc0) (by rw [e0]; omega)
    · exfalso
      rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- In a `CallRt ApplyMfa`'s exit the last barrier passed is a `B_TAIL_APPLY` with `imm = []`. -/
theorem tailApply_bar (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) {n : U32}
    (hop : cl.op = .CallRt .ApplyMfa n) {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ch : Nat} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hn : t[i]? = some (y.2.2.1.step.val, ch)) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hl : cl.pB.steps.val.length < y.2.2.1.step.val) :
    ∃ bar, psT.bars.val[psT.bars.val.length - 1]? = some bar ∧
      bar.op = certcheck_mach.path_check.B_TAIL_APPLY ∧ bar.imm.val = [] := by
  obtain ⟨bar, hb, -, hrt, stp, args', roots', hstp, hcB, imm', hk, hi'⟩ :=
    tail_lastBar R gcG hA ct hpc hsg I ne sf tl i y psT lits ch ht hy hn hc hl
  have e := cl.eq
  have hr := (tailCall_of_tailRes tl).1
  rw [hr, hop] at e
  have hat : mach_verify.segprod.apply_tail cl.pB W.mf cl.arB cl.pos cl.sp cl.first cl.prev
      mach_verify.segprod.B_TAIL_APPLY 2#usize =
      ok (.Ok .Done, cl.pA, cl.arA, cl.first', cl.prev') := by
    rcases (one_op_applyMfa e).1 with ⟨-, h⟩ | ⟨hrT, -⟩ | ⟨hrH, -⟩
    · exact h.2
    · obtain ⟨_, _, -, -, o3⟩ := BeamcProofs.RouteB.Checker.MacroWindow.resolver_ops hrT
      obtain ⟨_, _, -, -, o3', -⟩ := tl.2.2
      rw [o3] at o3'; cases o3'
    · obtain ⟨-, _, _, _, -, -, -, -, ⟨_, o3⟩, -⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hrH
      obtain ⟨_, _, -, -, o3', -⟩ := tl.2.2
      rw [o3] at o3'; cases o3'
  obtain ⟨a1, a2, a3, k, h1, h2, h3, hk0, k2, k3, kx, -, w1, w2, xs, args, roots, ws, _, _, r8, _, _, _, _, _,
    ara, arb, ar1, ar2, ar3, ar4, hw1, hw2, hx, hargs, hr8, hcc, hcr, hfw, -, hi, -, -, -, -, -, s0, -⟩ :=
    BeamcProofs.RouteB.E2.apply_mfa_tail_ok hat
  obtain ⟨c1, hc1, o, -⟩ := I.get _ stp hstp
  rw [hcB] at hc1
  cases hc1
  have hbop : bar.op = mach_verify.segprod.B_TAIL_APPLY := hrt ⟨n, hop⟩
  have himm0 : imm'.val = [] := by
    cases o with
    | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
    | inCall lo hb' same pre =>
      rw [s0] at hb'
      cases hb'
      have k0 := kind_of_skel same.1 (fun _ _ _ h => by cases h)
      rw [hk, hbop] at k0
      cases k0
      simp [alloc.vec.Vec.new]
  refine ⟨bar, hb, ?_, hi'.1.trans himm0⟩
  rw [hbop]
  unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_APPLY
  rfl

/-- In a `CallRt ApplyFun`'s exit the last barrier passed is a `B_TAIL_FUN` with `imm = []`. -/
theorem tailFun_bar (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) {n : U32}
    (hop : cl.op = .CallRt .ApplyFun n) {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ch : Nat} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hn : t[i]? = some (y.2.2.1.step.val, ch)) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hl : cl.pB.steps.val.length < y.2.2.1.step.val) :
    ∃ bar, psT.bars.val[psT.bars.val.length - 1]? = some bar ∧
      bar.op = certcheck_mach.path_check.B_TAIL_FUN ∧ bar.imm.val = [] := by
  obtain ⟨bar, hb, -, -, stp, args', roots', hstp, hcB, imm', hk, hi'⟩ :=
    tail_lastBar R gcG hA ct hpc hsg I ne sf tl i y psT lits ch ht hy hn hc hl
  have e := cl.eq
  have hr := (tailCall_of_tailRes tl).1
  rw [hr, hop] at e
  obtain ⟨_, _, _, -, -, -, -, -, -, -,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _,
    -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, s0, -⟩ :=
    BeamcProofs.RouteB.E2.apply_fun_tail_ok (one_op_applyFun_done e).1
  obtain ⟨c1, hc1, o, -⟩ := I.get _ stp hstp
  rw [hcB] at hc1
  cases hc1
  cases o with
  | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
  | inCall lo hb' same pre =>
    rw [s0] at hb'
    cases hb'
    have k0 := kind_of_skel same.1 (fun _ _ _ h => by cases h)
    rw [hk] at k0
    injection k0 with hbop himm
    refine ⟨bar, hb, ?_, hi'.1.trans (by rw [himm]; simp [alloc.vec.Vec.new])⟩
    rw [hbop]
    unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_TAIL_FUN
    rfl

/-- **In a `CallRt ApplyMfa`'s exit the source waits at its `TailCallApply`.** -/
theorem tailApply_left (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) {n : U32}
    (hop : cl.op = .CallRt .ApplyMfa n) {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ch : Nat} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hn : t[i]? = some (y.2.2.1.step.val, ch)) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hl : cl.pB.steps.val.length < y.2.2.1.step.val) {c : Nat} {σs : State World}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) : LeftAt X c pi ci ar0 w0 psT.bars.val.length := by
  obtain ⟨bar, hb, ho, hi⟩ := tailApply_bar R gcG hA ct hpc hsg I ne sf tl hop ht hy hn hc hl
  exact tailBar_left R hA ht hy hb (.inl ho) hi src

/-- **There the source is at a `TailCallApply`.** -/
theorem tailApply_at (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) {n : U32}
    (hop : cl.op = .CallRt .ApplyMfa n) {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ch : Nat} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hn : t[i]? = some (y.2.2.1.step.val, ch)) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hl : cl.pB.steps.val.length < y.2.2.1.step.val) {c : Nat} {σs : State World}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) : AtApply X σs := by
  obtain ⟨bar, hb, ho, hi⟩ := tailApply_bar R gcG hA ct hpc hsg I ne sf tl hop ht hy hn hc hl
  exact tailBar_apply R hA ht hy hb (.inl ho) hi src

/-- **At a static packed `CallFunc` tail call**: either the resolver's barrier is `B_CALL_BIF` (with an admitted
builtin key for `const_before` + `MfaDecode`), or it is `B_TAIL_APPLY` and the source waits (`LeftAt`). -/
theorem callFunc_tail_split (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) {f n : U32}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) (hop : cl.op = .CallFunc f n)
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ch : Nat} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hn : t[i]? = some (y.2.2.1.step.val, ch)) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hl : cl.pB.steps.val.length < y.2.2.1.step.val) {c : Nat} {σs : State World}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    (∃ (a1 : U8) (k : U64) (m fn na : U32),
      cl.pB.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before W.mf cl.pos a1 = ok (some k) ∧
      BeamcProofs.RouteB.E2.MfaDecode k m fn na ∧
      ∃ sm sf dm df,
        Slice.index_usize W.atoms (UScalar.cast .Usize m) = ok sm ∧
        Slice.index_usize W.atoms (UScalar.cast .Usize fn) = ok sf ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
        mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize na) = ok true) ∨
      (LeftAt X c pi ci ar0 w0 psT.bars.val.length ∧
        ∃ bar m fn na,
          psT.bars.val[psT.bars.val.length - 1]? = some bar ∧
          bar.op = certcheck_mach.path_check.B_TAIL_APPLY ∧
          bar.imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ∧
          bar.args.val.length = na.val ∧
          mach_verify.segprod.admitted_builtin W.atoms m fn na = ok false) := by
  obtain ⟨bar, hb, hbo, -, stp, args', roots', hstp, hcB, imm', hk, hi', hlenB⟩ :=
    tail_lastBar R gcG hA ct hpc hsg I ne sf tl i y psT lits ch ht hy hn hc hl
  have e := cl.eq
  have hr := (tailCall_of_tailRes tl).1
  rw [hr, hop] at e
  obtain ⟨a1, k, m, fn, na, barOp, h1, h2, _, h3, _, hsplit,
    _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hxreg, himm,
    _, _, _, _, _, _, _, _,
    hs0, _, _, _, _, _, _⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf e
  obtain ⟨c1, hc1, o, -⟩ := I.get _ stp hstp
  rw [hcB] at hc1
  cases hc1
  rcases hsplit with ⟨hbop, hadm⟩ | ⟨hbop, hnotadm, _⟩
  · exact .inl ⟨a1, k, m, fn, na, h1, h2, h3, hadm⟩
  · right
    cases o with
    | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
    | inCall lo hb' same pre =>
      rw [hs0] at hb'
      cases hb'
      have k0 := kind_of_skel same.1 (fun _ _ _ h => by cases h)
      rw [hk, hbop] at k0
      injection k0 with h_op h_imm h_args _
      have hopE : bar.op = certcheck_mach.path_check.B_TAIL_APPLY := by
        rw [h_op]
        unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_APPLY
        rfl
      have hlenNa : bar.args.val.length = na.val := by
        rw [hlenB, h_args]
        exact xreg_words_len hxreg
      exact ⟨tailBar_left_any R hA ht hy hb (.inl hopE) src, bar, m, fn, na, hb, hopE,
        hi'.trans (by rw [h_imm]; exact himm), hlenNa, hnotadm⟩

end BeamcProofs.RouteB.Checker.TailApplyLeft
