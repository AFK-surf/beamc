import BeamcProofs.CertCheck.LeftVals
import BeamcProofs.RouteB.Checker.EnterArm
import BeamcProofs.RouteB.Checker.LeftArm
import BeamcProofs.RouteB.Checker.RetClause

/-!
# `StepL`'s `.ret` clause, assembled (TAIL-BIF-LAST, WHOLE-STEP; LV)

The source waits at a tail BIF's row and the path is at its `End` (`RetClause.end_here`), pushed by a `Ret` or a tail
resolver's call (`EndKind.op_ret`; no accepted run comes to a `Trap`). The word the machine hands back represents the
builtin's answer (`LeftVals.left_ret_vals`, `left_xret_vals`), and the machine's return is the one of `StepW`'s clause
(`RetMach.ret_into`, `ret_out`; `XretMach.xret_into`, `xret_out`). So the source makes its owed step: both sides are
back in the caller, or the run ends (`LeftArm.left_return`, `left_stop`). Where a `CallRt ApplyMfa` found an export the
owed step enters it, and so does the machine's `TailJmpInd` (`EnterArm.enter_left`); where it ran a builtin, it answered
`beamc_xret` (`TailW`) and returns as the packed one.

Named premises: `RetClause.ret_clause`'s; `enter`, `XA`, `keep`, `slots`, `hrg`, `heap`, `sep` of `enter_left`; and `rt`
of `left_return` (a function that ends in a tail BIF returns one
`Term`, `CutRetTypes.wprog_ret`).
-/

namespace BeamcProofs.RouteB.Checker.LeftClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers SlotsStay StaysAt)
open BeamcProofs.RouteB.Checker.BranchHopOf (BranchRun CutLabels)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EndKind
open BeamcProofs.RouteB.Checker.EnterArm (Enterable XEntryAbi enter_left)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RetClause
open BeamcProofs.RouteB.Checker.RetMach
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.TailClause (TailAbi ctx_at)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.XretMach
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **What `StepL` asks of a `.ret` step.** -/
def LeftGoal (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (σs : State World) (k : Nat × Nat)
    (ev : List (semM P mabi).Ev) (k' : Nat × Nat) : Prop :=
  ∃ σs' evs, ((semW P mabi R).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
    (((wholeChecked P mabi R Stack).Exit σs' k' ∧
        eraseInternalEvents (List.append (oweL P σs) ev) =
          eraseInternalEvents (List.append evs (preOf P σs'))) ∨
      ∃ w ∈ lands P, (wholeChecked P mabi R Stack).Contract (wc w) σs' k' ∧
        eraseInternalEvents (List.append (oweL P σs) ev) = eraseInternalEvents (evs : Trace))

/-- The outermost function's return: `LeftArm.left_stop` as the clause's exit. -/
theorem goal_stop (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} {k k' : Nat × Nat}
    {σs : State World} {v : FullVal} {w : BitVec 64} {ev : List (semM P mabi).Ev} (hev : ev = [])
    (hs : StackL P mabi (StackR P mabi R row) [] σs (R.T.st k.1)) (gone : SrcGone (P.X g) σs v)
    (out : (R.T.st k'.1).outcome = .returned w) (fr : (R.T.st k'.1).frames = (R.T.st k.1).frames)
    (view : MachEv.heapView P.arch P.prog (R.T.st k'.1) = MachEv.heapView P.arch P.prog (R.T.st k.1))
    (hw : FullRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) w v) :
    LeftGoal P mabi R (StackR P mabi R row) σs k ev k' := by
  obtain ⟨hd, hx, he⟩ := LeftArm.left_stop (ev := ev) Sh hg (by subst hev; rfl) hs gone out fr (by rw [view]; exact hw)
  exact ⟨σs, [], .inr ⟨rfl, rfl, hd⟩, .inl ⟨hx, he⟩⟩

/-- The return into the caller: `LeftArm.left_return` from what the machine's return leaves (`RetInto`). -/
theorem goal_return (Sh : P.Shared) {g : Nat} (hg : g < P.nfun) {row : MachEv.AbiRow} (A : RetAbi P row)
    (tr : P.TraceOk) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) {K : Kont World} (segs : SegsOk P K.g) (T : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length), SegFwd (P.X K.g).segs.val[ci.val])
    (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc) {k : Nat × Nat} {kr : Nat}
    (ret : R.Returns K.kc kr) (np : ¬ Raising P R.T.st kr) {eC : Nat → BitVec 64} {ks : List (Kont World)}
    {σs : State World} {v : FullVal} {w : BitVec 64} {ev : List (semM P mabi).Ev} (hev : ev = [])
    (hs : Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC (K :: ks) σs k) (pend : Pend P R ks kr)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σs) (gone : SrcGone (P.X g) σs v)
    (hv : FullRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) w v) (hf : (R.T.st k.1).func = g)
    (rt : (P.X g).f.ret_types.val = [.Term]) (m : RetInto P mabi row K (R.T.st k.1) (R.T.st kr) w) :
    LeftGoal P mabi R (StackR P mabi R row) σs k ev (kr, 0) := by
  obtain ⟨hs, ⟨-, ent⟩, -⟩ := hs
  obtain ⟨σs', evs, h1, h2⟩ := LeftArm.left_return (ev := ev) Sh hg A.nr tr hC hU segs T sf trav ret np
    (by subst hev; rfl) hs ent pend safe gone (by rw [m.view, m.ret]; exact hv) hf rt m.lims m.exit m.call
    (by rw [m.proc]; obtain ⟨_, h, -⟩ := hs; exact h.1.2) (by rw [m.proc]) (by rw [m.proc]) (by rw [m.proc])
    (by rw [m.view]; exact viewLe_refl _)
  exact ⟨σs', evs, .inl h1, .inr (h2.imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩)⟩

/-- **`StepL`'s `.ret` clause** at `StackR`. -/
theorem left_clause (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hRB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (Sh : P.Shared) (tr : P.TraceOk) {row : MachEv.AbiRow} (A : RetAbi P row) (hP : ProducerOf P)
    (UA : CutUnwind.UnwArch P.arch P.prog) (TA : TailAbi P mabi) (XA : XEntryAbi P mabi)
    (prog : ∀ g, g < P.nfun → TableOf P g ∧ SegsOk P g ∧
      ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {g : Nat} (hg : g < P.nfun) (CL : CutLabels P g) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    {sigs : BeamcProofs.SsaSym.Sigs} (S : EdgeStat (P.X g) sigs) (no : (P.W g).arF.overflow = false)
    (rets0 : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = P.arch.retReg ∧ r ≠ cl.pB.ri.ctx ∧ r ≠ cl.pB.ri.sp)
    (args : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (ri : (P.W g).p0.ri.sp.val = P.arch.spReg ∧ (P.W g).p0.ri.ctx.val = P.arch.ctxReg)
    (enter : ∀ f, f < P.nfun → Enterable P mabi sigs f)
    (keep : ∀ m, InLen R.T.len (m + 1) → StaysAt P (R.T.st m) (R.T.st (m + 1)) →
      KeepsCallers P mabi (R.T.st m) (R.T.st (m + 1))) (slots : SlotsStay R)
    (mb : (P.X g).mabi = mabi) (noEntry : P.prog.funcAt P.prog.xret = none)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (la : LeftAll (P.X g) c π i)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .ret) (al8 : ((R.T.st k.1).m.regs P.arch.heapReg).toNat % 8 = 0)
    (one : ∀ f, f < P.nfun → (P.X f).f.ret_types.val = [.Term]) {ks : List (Kont World)}
    (hs : Stacked P mabi R (StackL P mabi (StackR P mabi R row)) eC ks σs k)
    (xr : (R.T.st k.1).func = g → ∀ cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms, CallOk (P.W g).p0 cl →
      TailRes (P.W g) cl → ∀ {f n : U32}, cl.op = .CallFunc f n → (R.T.st k.1).m.pc = cl.pos.val + 4 →
      (∃ (ci : Usize) (j : Nat), ci.val < (P.X g).segs.val.length ∧ (P.W g).C ci j = some cl ∧
        RunBounds.TailBif P g cl) →
        (R.T.st k.1).m.regs cl.pB.ri.cret.val = P.prog.xret)
    (vsafe : RetSafe P R) (ctx : pin.ctx = (R.T.st k.1).proc.ctxAddr)
    (sep : MachEv.Separated P.arch mabi (R.T.st k.1))
    (hrg : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 → (R.T.st k'.1).outcome = .running →
      CutBoot.EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    LeftGoal P mabi R (StackR P mabi R row) σs k ev k' := by
  have F := fn g hg
  have rt := one g hg
  obtain ⟨T, segs, sf⟩ := prog g hg
  obtain ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, st, stp, e, a, cl, H⟩ := end_here F T tr segs hI hp hx (.inl hk)
  rw [hk] at H
  have en := F.ends ci H.hs
  obtain ⟨e1, e2, -, e4, e5, e6⟩ := Sh g hg
  have hfn : (R.T.st k.1).func = g := H.pos.1.trans e6
  rcases op_ret (T.inv ci H.hs) en H.step H.isEnd H.call H.kind with hret | hf | ht
  rotate_left
  · obtain ⟨tl, last⟩ := tailRes_end (T.inv ci H.hs) (T.noErr ci H.hs) H.step H.isEnd H.call hf
    have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → (∀ f n, o ≠ .CallFunc f n) →
        (∀ n, o ≠ .CallRt .ApplyMfa n) → (∀ n, o ≠ .CallRt .ApplyFun n) → False := fun h h1 h2 h3 => by
      rcases hf with ⟨f, n, hf⟩ | ⟨n, hf⟩ | ⟨n, hf⟩
      · exact h1 f n (h.symm.trans hf)
      · exact h2 n (h.symm.trans hf)
      · exact h3 n (h.symm.trans hf)
    have he : k.2 = R.E k.1 := StepArm.macro_at fn hP.ops hRB hC hE abs (EmptyMoved.hnd_of hP (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of hP h0 hz (τ := EmptyWire.trajOf R)) hg CL stubB sf trav hop hI ep H.path H.here H.call
      (fun _ h => nop h nofun nofun nofun) (fun _ _ h => nop h nofun nofun nofun) (fun h => EmptySel.lead_notTail h tl)
      (fun h => (h tl).elim)
    obtain ⟨safe, leaves, hcsr⟩ := BeamcProofs.CertCheck.LeftVals.left_xret_vals R0 gcG H.path.2.1 H.tgt H.hpc
      H.hs H.iter H.body (H.left la) H.facts H.run lk lf S.heap S.ret (by rw [e1]; exact al8)
      (by rw [e1]; exact fun a h1 h2 y hy1 hy2 => sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) sep.1)) (T.inv ci H.hs) en no
      (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call tl last (by rw [e1]; exact rets0 _ _ _ H.call)
      (by rw [e1]; exact A.csrs)
    rw [e1, e2] at leaves
    rw [e1] at hcsr
    rw [e4, e5] at safe
    have hpc4 := (BeamcProofs.CertCheck.XretVals.xret_at H.pos H.call tl last).1
    have cret : cl.pB.ri.cret.val = P.arch.retReg := by
      rw [((T.inv ci H.hs).lp _ _ H.call).2.ri]
      exact hP.cret g
    rcases leaves with ⟨v, gone, hv⟩ | ⟨m, pc, vs, evs, src⟩
    swap
    · -- the resolver found an export
      obtain ⟨opk, nd⟩ := jump_of T hfn tl hpc4
      have src := RetArm.low_next Sh hg src
      rw [e4] at src
      obtain ⟨σs', evs', h1, h2⟩ := enter_left Sh hRB hC hU hP TA XA A.nr enter one keep slots noEntry hop he (br he)
        (by rw [hfn]; exact hg) opk cret nd (args _ _ _ H.call) hs ((ctx_at H.pos H.call ri).trans ctx) safe src hcsr
        sep
        hrg heap
      exact ⟨σs', evs', .inl h1, .inr h2⟩
    have hx : (R.T.st k.1).m.regs cl.pB.ri.cret.val = P.prog.xret := by
      rcases hf with ⟨f, n, hf⟩ | ⟨n, hf⟩ | ⟨n, hf⟩
      · obtain ⟨_, _, _, -, -, -, -, -, src, -⟩ := H.body
        replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 H.tgt H.hpc H.hs H.iter (.inl ⟨_, _, rfl⟩) src
        have htf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
          rcases tl.2.1 with ⟨f0, k0, ht, h⟩ | ⟨k0, h⟩ | ⟨k0, h⟩
          · rw [hf] at h; cases h; exact ht
          · rw [hf] at h; cases h
          · rw [hf] at h; cases h
        rcases TailApplyLeft.callFunc_tail_split R0 gcG H.path.2.1 H.path.2.2.1 H.hpc H.hs (T.inv ci H.hs)
            (T.noErr ci H.hs) (sf ci H.hs) tl htf hf H.tgt H.run H.here H.call (by omega) src with hbif | ⟨hleft, bar, m, fn, na, hbar, hopB, himmB, hlenB, hnotadm⟩
        · exact xr hfn cl ((T.inv ci H.hs).ok _ _ H.call) tl hf hpc4 ⟨ci, _, H.hs, H.call, hbif⟩
        · obtain ⟨_, -, -, tw⟩ := hs.1
          obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hst0, -⟩ := src_walk_of_accepted H.path.2.1
          obtain ⟨_, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, hsb, ⟨sy, hbif, hne⟩, hst, -, hn, -, pos,
            -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpcB, -⟩ := srcPart_left H.path.2.1 hleft hst0 src
          have htw : BeamcProofs.CertCheck.CutWalk.AtApply (P.X (R.T.st k.1).func) σs ∨
              AtStaticTail P σs (R.T.st k.1) := by
            rcases hbif with ⟨m', fn', a', eB⟩ | ⟨m', fn', a', eA⟩ | ⟨fn', a', eF⟩
            · right
              obtain ⟨_, op1, imm1, _, _, hpb, -, -, hsrcb⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb eB
              obtain ⟨b1, hb1, -, hop1, himm1⟩ := pair_barrier_imm hpb
              have hnp := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
              obtain ⟨-, p0, q0⟩ := srcStart_zero hst0
              obtain ⟨_, p⟩ := sync_paired H.path.2.1 hst0 (.inl sy)
              have hlB := (List.getElem?_eq_some_iff.mp hbar).1
              obtain ⟨-, -, logZ, -, -⟩ := src_sync_facts_of H.path.2.1 hst0 (.inl sy) (by rw [q0, p0])
                (fun hpc he => absurd he (hne hpc))
              rw [show psZ.bars = psS0.bars from congrArg (·.1) logZ, p.1,
                show psZ.next_pair.val = psT.bars.val.length - 1 by omega,
                bars_before R0 H.tgt H.run hst0 _ hlB, hbar] at hb1
              cases hb1
              have himm1' : imm1.val = [UScalar.cast .U64 m', UScalar.cast .U64 fn'] := by
                rcases hsrcb with ⟨ho1, -⟩ | ⟨_, hi1, -⟩
                · rw [show op1 = certcheck_mach.path_check.B_TAIL_APPLY from hop1.symm.trans hopB] at ho1
                  unfold certcheck_mach.path_check.B_TAIL_APPLY certcheck_mach.path_check.B_CALL_BIF at ho1
                  cases ho1
                · exact hi1
              have heq_imm : ([UScalar.cast .U64 m', UScalar.cast .U64 fn'] : List U64) =
                  [UScalar.cast .U64 m, UScalar.cast .U64 fn] :=
                himm1'.symm.trans (himm1.symm.trans himmB)
              simp only [List.cons.injEq, and_true] at heq_imm
              have cast64_inj : ∀ {a b : U32}, (UScalar.cast .U64 a : U64) = UScalar.cast .U64 b → a = b :=
                fun {a b} h => by
                  have ev : ∀ x : U32, (UScalar.cast .U64 x : U64).val = x.val := fun x =>
                    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
                  exact UScalar.eq_of_val_eq ((ev a).symm.trans ((congrArg UScalar.val h).trans (ev b)))
              have heqm : m' = m := cast64_inj heq_imm.1
              have heqf : fn' = fn := cast64_inj heq_imm.2
              have hsp0 : certcheck_mach.sp_args op1 = ok 0#usize := by
                have ho : op1 = certcheck_mach.path_check.B_TAIL_APPLY := hop1.symm.trans hopB
                rw [ho]
                simp [certcheck_mach.sp_args, certcheck_mach.path_check.B_TAIL_APPLY,
                  mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]
              have hlen_pb : bar.args.val.length = a'.val.length := by
                unfold certcheck_mach.path_check.pair_barrier at hpb
                dsimp only at hpb
                have bad : ∀ {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {q0 q1 : certcheck_mach.path_check.P}
                    {d0 d1 : U64} {r0 : alloc.vec.Vec U32},
                    ok (none, a0, q0, d0) ≠ ok (some r0, a1, q1, d1) := fun e => by
                      have e' := Result.ok_injective e; simp at e'
                by_cases c1 : psZ.next_pair >= alloc.vec.Vec.len ((P.X g).cert.paths.val)[pi.val].pairs
                · simp only [c1, ↓reduceIte] at hpb; exact absurd hpb bad
                simp only [c1, ↓reduceIte] at hpb
                by_cases c2 : psZ.next_bar >= alloc.vec.Vec.len psZ.bars
                · simp only [c2, ↓reduceIte] at hpb; exact absurd hpb bad
                simp only [c2, ↓reduceIte] at hpb
                obtain ⟨⟨ts, ss⟩, -, hpb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpb
                obtain ⟨b2, hb2, hpb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpb
                by_cases c3 : (ts != b2.step) = true
                · simp only [c3] at hpb; exact absurd hpb bad
                simp only [c3] at hpb
                by_cases c4 : (ss != psZ.step) = true
                · simp only [c4] at hpb; exact absurd hpb bad
                simp only [c4] at hpb
                cases c5 : (b2.op != op1)
                case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c5 hpb) bad
                replace hpb := BeamcProofs.SsaSym.Ext.iteB_f c5 hpb
                obtain ⟨beq, -, hpb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpb
                cases c6 : beq
                case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c6 hpb) bad
                replace hpb := BeamcProofs.SsaSym.Ext.iteB_f c6 hpb
                obtain ⟨i5, hi5, hpb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpb
                rw [hsp0] at hi5
                have hi5' : i5 = 0#usize := Result.ok_injective hi5.symm
                subst hi5'
                obtain ⟨i6, hi6, hpb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpb
                cases c7 : (alloc.vec.Vec.len b2.args != i6)
                case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 hpb) bad
                have hlen_eq : alloc.vec.Vec.len b2.args = i6 := by simpa using c7
                obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb2
                have hb2_eq : psZ.bars.val[psZ.next_bar.val]? = some b2 :=
                  List.getElem?_eq_some_iff.mpr ⟨l2, e2.symm⟩
                have hbar_eq : psZ.bars.val[psZ.next_bar.val]? = some bar := by
                  rw [show psZ.bars = psS0.bars from congrArg (·.1) logZ, p.1,
                    show psZ.next_pair.val = psT.bars.val.length - 1 by omega,
                    bars_before R0 H.tgt H.run hst0 _ hlB, hbar]
                have heqb2 : b2 = bar := Option.some.inj (hb2_eq.symm.trans hbar_eq)
                rw [heqb2] at hlen_eq
                have hs := UScalar.add_equiv (alloc.vec.Vec.len a') 0#usize
                rw [hi6] at hs
                have hi6v : i6.val = (alloc.vec.Vec.len a').val := by simpa using hs.2.1
                have hval : (alloc.vec.Vec.len bar.args).val = i6.val := congrArg UScalar.val hlen_eq
                have h3 : (alloc.vec.Vec.len bar.args).val = bar.args.val.length := rfl
                have h4 : (alloc.vec.Vec.len a').val = a'.val.length := rfl
                omega
              have hna : na.val = a'.val.length := hlenB.symm.trans hlen_pb
              refine ⟨bu.val, sb, m', fn', na, a', ?_, by rw [hfn]; exact hpcB, eB, hna, ?_⟩
              · rw [hfn]; exact hsb
              · rw [hfn, heqm, heqf]; exact hnotadm
            · left
              rw [hfn]
              exact ⟨bu.val, sb, hsb, hpcB, .inl ⟨m', fn', a', eA⟩⟩
            · left
              rw [hfn]
              exact ⟨bu.val, sb, hsb, hpcB, .inr ⟨fn', a', eF⟩⟩
          rcases (tw.2 htw).2 with ⟨_, _, _, _, h⟩ | h
          · exact absurd h (LeftArm.gone_low Sh hg gone)
          · rw [cret]
            exact h
      · -- the resolver ran a builtin
        obtain ⟨_, _, _, -, -, -, -, -, src, -⟩ := H.body
        replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 H.tgt H.hpc H.hs H.iter (.inl ⟨_, _, rfl⟩) src
        have ap := TailApplyLeft.tailApply_at R0 gcG H.path.2.1 H.path.2.2.1 H.hpc H.hs (T.inv ci H.hs)
          (T.noErr ci H.hs) (sf ci H.hs) tl hf H.tgt H.run H.here H.call (by omega) src
        obtain ⟨_, -, -, tw⟩ := hs.1
        rcases (tw.2 (Or.inl (by rw [hfn]; exact ap))).2 with ⟨_, _, _, _, h⟩ | h
        · exact absurd h (LeftArm.gone_low Sh hg gone)
        · rw [cret]
          exact h
      · -- the closure call's resolver ran a builtin
        obtain ⟨_, _, _, -, -, -, -, -, src, -⟩ := H.body
        replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 H.tgt H.hpc H.hs H.iter (.inl ⟨_, _, rfl⟩) src
        obtain ⟨bar, hb, ho', himm⟩ := TailApplyLeft.tailFun_bar R0 gcG H.path.2.1 H.path.2.2.1 H.hpc H.hs (T.inv ci H.hs)
          (T.noErr ci H.hs) (sf ci H.hs) tl hf H.tgt H.run H.here H.call (by omega)
        have ap := BeamcProofs.CertCheck.CutWalk.tailBar_apply R0 H.path.2.1 H.tgt H.run hb (.inr ho') himm src
        obtain ⟨_, -, -, tw⟩ := hs.1
        rcases (tw.2 (Or.inl (by rw [hfn]; exact ap))).2 with ⟨_, _, _, _, h⟩ | h
        · exact absurd h (LeftArm.gone_low Sh hg gone)
        · rw [cret]
          exact h
    rw [BeamcProofs.CertCheck.CutWalk.tailResult_xret (X := P.X g) (σ := R.T.st k.1)
      (by rw [e1, e2, ← cret]; exact hx), mb] at hv
    have at_ := atXret_of T hfn noEntry (fun _ _ _ => hx) ((T.inv ci H.hs).ok _ _ H.call) tl hpc4
    obtain ⟨rfl, rfl, hst⟩ := xret_hop hRB hop he at_.op
    cases ks with
    | nil =>
      obtain ⟨_, hs0, -⟩ := hs.1
      obtain ⟨hev, out, fr, view⟩ := xret_out at_ hst hs0
      exact goal_stop Sh hg hev hs.1 gone out fr view hv
    | cons K ks =>
      have hKg : K.g < P.nfun := hs.2.2.1.1
      obtain ⟨TK, segsK, sfK⟩ := prog K.g hKg
      obtain ⟨_, hs0, -⟩ := hs.1
      obtain ⟨hev, m⟩ := xret_into A.row A.lay A.fc A.rk A.rs A.rh at_ hst hs0 hs.2.1.1 hcsr
      obtain ⟨-, hKt, ret, pend⟩ := pend_ret A.nr hRB hop he (congrArg List.length m.frames) hs.2.2
      have np := raising_ret hRB hop he (br he).prop (xret_off at_.op) (fun l h => by cases at_.op.symm.trans h)
        (fun l h => by cases at_.op.symm.trans h) (fun _ _ h => by cases at_.op.symm.trans h)
        (vsafe.lands (WTrace.hop_in hop).2 (.inr ⟨_, at_.op⟩) m.ret hv)
      exact goal_return Sh hg A tr hC hU segsK TK sfK hKt ret np hev hs pend safe gone hv hfn rt m
  · exact (BeamcProofs.CertCheck.CutWalk.no_trap_call R0 gcG H.path.2.1 H.tgt H.run H.body H.facts (F.ends ci) lk lf
      S.stat cl H.call ht).elim
  have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .Ret → False := fun h hn => hn (h.symm.trans hret)
  have he : k.2 = R.E k.1 := StepArm.macro_at fn hP.ops hRB hC hE abs (EmptyMoved.hnd_of hP (τ := EmptyWire.trajOf R)) (EmptyMoved.htr_of hP h0 hz (τ := EmptyWire.trajOf R)) hg CL stubB sf trav hop hI ep H.path H.here H.call
    (fun _ h => nop h nofun) (fun _ _ h => nop h nofun)
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> exact nop h nofun)
    (fun _ => by
      obtain ⟨c1, hc1, o, -⟩ := (T.inv ci H.hs).get _ _ H.step
      rw [H.call] at hc1; cases hc1
      have hlen : cl.pA.steps.val.length ≤ cl.pB.steps.val.length + 1 ∧
          ∀ k ws, cl.r ≠ .Ok (.Step k ws) := by
        have e := cl.eq; rw [hret] at e
        unfold mach_verify.segprod.one_op at e
        obtain ⟨⟨r0, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        obtain ⟨cf, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        cases cf with
        | Continue val =>
          obtain ⟨⟨r1, p1⟩, hpe, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          have h1 : p1.steps.val.length ≤ cl.pB.steps.val.length + 1 := by
            rcases BeamcProofs.CertCheck.SegprodTrace.push_end_ok hpe with ⟨-, rfl⟩ | ⟨_, -, -, hs, -, -⟩
            · exact Nat.le_succ _
            · simp [hs]
          obtain ⟨cf1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          cases cf1 with
          | Continue val1 =>
            obtain ⟨⟨p2, f1⟩, hl, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have h2 := (BeamcProofs.CertCheck.SegprodTrace.link_mono hl).2.1
            have e' := Result.ok_injective e
            simp only [Prod.mk.injEq] at e'
            refine ⟨by rw [← e'.2.1, h2]; exact h1, fun _ _ hk => by rw [← e'.1] at hk; cases hk⟩
          | Break res =>
            obtain ⟨r2, hr2, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have e' := Result.ok_injective e
            simp only [Prod.mk.injEq] at e'
            refine ⟨by rw [← e'.2.1]; exact h1, fun _ _ hk => ?_⟩
            rw [← e'.1] at hk
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr2
            cases res with
            | Ok x => cases x
            | Err e0 =>
              obtain ⟨_, -, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr2
              have hr2' := Result.ok_injective hr2
              rw [← hr2'] at hk; cases hk
        | Break res =>
          obtain ⟨r1, hr1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          have e' := Result.ok_injective e
          simp only [Prod.mk.injEq] at e'
          refine ⟨by rw [← e'.2.1]; exact Nat.le_succ _, fun _ _ hk => ?_⟩
          rw [← e'.1] at hk
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
          cases res with
          | Ok x => cases x
          | Err e0 =>
            obtain ⟨_, -, hr1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hr1
            have hr1' := Result.ok_injective hr1
            rw [← hr1'] at hk; cases hk
      cases o with
      | stepped h _ _ _ => exact absurd h (hlen.2 _ _)
      | inCall _ hb _ _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hb).1
        omega)
  obtain ⟨d, ab⟩ := absorb_here H.pos H.call
    (fun h => by rcases h with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact nop h nofun) fun _ _ h => nop h nofun
  obtain ⟨safe, leaves, hcsr⟩ := BeamcProofs.CertCheck.LeftVals.left_ret_vals R0 gcG H.path.2.1 H.tgt H.hpc H.hs
    H.iter H.body (H.left la) H.facts H.run lk lf S.heap S.ret (by rw [e1]; exact al8)
    (by rw [e1]; exact fun a h1 h2 y hy1 hy2 => sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) sep.1)) (T.inv ci H.hs) en no
    (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call hret
    (by rw [e1]; exact (rets0 _ _ _ H.call).imp fun _ h => ⟨h.1, h.2.1⟩) (by rw [e1]; exact A.csrs)
  rw [e1, e2] at leaves
  rw [e1] at hcsr
  rw [e4, e5] at safe
  obtain ⟨j, rfl, rfl, hsj, hopj, hst⟩ := ret_hop hRB h0 hz thunk T CL hop he (br he) hfn ab hret
  rcases leaves with ⟨v, gone, hv⟩ | ⟨m, pc, vs, evs, src⟩
  swap
  · -- a source that enters a function waits at a tail resolver's exit, not at a `Ret`
    have src := RetArm.low_next Sh hg src
    rw [e4] at src
    obtain ⟨_, -, -, tw⟩ := hs.1
    exact (EnterStay.exit_noRet hRB hP UA hop he (tw.1 _ _ _ _ src).1 hopj).elim
  cases ks with
  | nil =>
    obtain ⟨_, hs0, -⟩ := hs.1
    obtain ⟨hev, out, fr, view⟩ := ret_out hsj hopj hst hs0
    exact goal_stop Sh hg hev hs.1 gone out fr view hv
  | cons K ks =>
    have hKg : K.g < P.nfun := hs.2.2.1.1
    obtain ⟨TK, segsK, sfK⟩ := prog K.g hKg
    obtain ⟨_, hs0, -⟩ := hs.1
    obtain ⟨hev, m⟩ := ret_into A.row A.lay A.fc A.rk A.rs A.rh hsj hopj hst hs0 hs.2.1.1 hcsr
    obtain ⟨-, hKt, ret, pend⟩ := pend_ret A.nr hRB hop he (congrArg List.length m.frames) hs.2.2
    have np := raising_ret hRB hop he (br he).prop (ret_off hopj) (fun l h => by cases hopj.symm.trans h)
      (fun l h => by cases hopj.symm.trans h) (fun _ _ h => by cases hopj.symm.trans h)
      (vsafe.lands (WTrace.hop_in hop).2 (.inl hopj) m.ret hv)
    exact goal_return Sh hg A tr hC hU segsK TK sfK hKt ret np hev hs pend safe gone hv hfn rt m

end BeamcProofs.RouteB.Checker.LeftClause
