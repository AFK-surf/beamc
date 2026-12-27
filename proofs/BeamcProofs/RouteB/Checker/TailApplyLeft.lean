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
theorem tailBar_ne {op : beamc_core.mach.MachOp} (ho : BeamcProofs.RouteB.E2.ResOp op) :
    BeamcProofs.RouteB.E2.tailBar op ≠ mach_verify.segprod.B_BIFCMP := by
  rcases ho with ⟨_, _, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · show mach_verify.segprod.B_CALL_BIF ≠ _
    unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_BIFCMP; decide
  · show mach_verify.segprod.B_TAIL_APPLY ≠ _
    unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_BIFCMP; decide
  · show mach_verify.segprod.B_TAIL_FUN ≠ _
    unfold mach_verify.segprod.B_TAIL_FUN mach_verify.segprod.B_BIFCMP; decide

/-- A `Barrier` event has the operation of the step the walk is at. -/
theorem barrierEv_is {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor}
    {step op : Std.U32} {imm : alloc.vec.Vec Std.U64} {a : alloc.vec.Vec Std.U32}
    (h : Iter s choices y (ar', st', cur', .Barrier step op imm a, false)) {stp : opt_verify.seg.SymStep}
    (hs : s.steps.val[y.2.2.1.step.val]? = some stp) {op' imm' args' roots'}
    (hk : stp.kind = .Barrier op' imm' args' roots') : op = op' := by
  obtain ⟨ar, st, cur, ev, run⟩ := y
  have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  subst hr
  obtain ⟨⟨rfl, -⟩, -, h2⟩ := BeamcProofs.CertCheck.CutEndLabel.body_barrier' h rfl
  exact (h2 stp hs _ _ _ _ hk).2.symm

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
        bar.op = BeamcProofs.RouteB.E2.tailBar cl.op := by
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
    rcases h3 with ⟨e, imm, args, roots, hk⟩ | ⟨e, hk⟩ | ⟨e, -⟩
    · -- from the `Barrier` itself
      have hba : barrierAt X.segs.val[ci.val] n = true := by
        rw [barrierAt_of ha]
        simp only [hk]
        simpa [bne_iff_ne] using tailBar_ne tl.2.1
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
        exact ⟨_, hg _ _, barrierEv_is hi (by rw [e0]; exact ha) hk⟩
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

/-- In a `CallRt ApplyMfa`'s exit the last barrier passed is a `B_TAIL_APPLY`. -/
theorem tailApply_bar (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ct : PathTrace X pi ci t) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (sf : SegFwd X.segs.val[ci.val]) {cl : Call W.mf W.sigs W.atoms} (tl : TailRes W cl) {n : U32}
    (hop : cl.op = .CallRt .ApplyMfa n) {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ch : Nat} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hn : t[i]? = some (y.2.2.1.step.val, ch)) (hc : W.C ci y.2.2.1.step.val = some cl)
    (hl : cl.pB.steps.val.length < y.2.2.1.step.val) :
    ∃ bar, psT.bars.val[psT.bars.val.length - 1]? = some bar ∧
      bar.op = certcheck_mach.path_check.B_TAIL_APPLY := by
  obtain ⟨bar, hb, ho⟩ := tail_lastBar R gcG hA ct hpc hsg I ne sf tl i y psT lits ch ht hy hn hc hl
  refine ⟨bar, hb, ?_⟩
  rw [ho, hop]
  show mach_verify.segprod.B_TAIL_APPLY = _
  unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_APPLY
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
  obtain ⟨bar, hb, ho⟩ := tailApply_bar R gcG hA ct hpc hsg I ne sf tl hop ht hy hn hc hl
  exact tailBar_left R hA ht hy hb (.inl ho) src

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
  obtain ⟨bar, hb, ho⟩ := tailApply_bar R gcG hA ct hpc hsg I ne sf tl hop ht hy hn hc hl
  exact tailBar_apply R hA ht hy hb (.inl ho) src

end BeamcProofs.RouteB.Checker.TailApplyLeft
