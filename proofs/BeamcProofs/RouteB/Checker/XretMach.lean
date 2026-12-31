import BeamcProofs.CertCheck.OpEnds
import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.RetMach

/-!
# The machine at a tail resolver's exit in `StepW`'s `.ret` clause (CUT-P-ENDS, WHOLE-STACK; LV)

A tail resolver's call ends its segment at `End Return` with the machine at its `TailJmpInd` to `beamc_xret`, which
returns `x_regs[0]`. As `RetMach` for a `Ret`:

* `tailRes_end`: a `CallFunc` whose step is an `End` is a tail resolver's, and the `End` its third step;
* `step_xret`: the jump, with the return register's word `x_regs[0]`'s;
* `xret_hop`: the macro step there is the jump alone (an op that ends the activation is followed by a boundary);
* `xret_into`, `xret_out`: what the jump leaves; `xret_caller`, `xret_last`: the clause over these.

Named premises: `hx`, the register holds `beamc_xret` (`ResolverKey.xret_at`: the packed resolver ran a builtin);
`noEntry`, `beamc_xret` is no function entry (`StepStatic.xret`); and `RetMach`'s `back`.
-/

namespace BeamcProofs.RouteB.Checker.XretMach

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.Callee (FrameCert RetKeeps SaveLayout)
open BeamcProofs.RouteB.Checker.CalleeRun (CalleeRow)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps (CutAt)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.BranchHopOf (BranchRun)
open BeamcProofs.RouteB.Checker.Pending
open BeamcProofs.RouteB.Checker.RetMach
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- **A `CallFunc` or `CallRt ApplyMfa` whose step is an `End` is a tail resolver's**, and that step the third it
pushed. -/
theorem tailRes_end {W : SegCalls} {ci : Usize} {steps : List SymStep}
    (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci)) {j : Nat} {a : SymStep}
    (ha : steps[j]? = some a) (hE : a.kind = .End) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c)
    (hop : (∃ f n, c.op = .CallFunc f n) ∨ (∃ n, c.op = .CallRt .ApplyMfa n) ∨
      ∃ n, c.op = .CallRt .ApplyFun n) :
    TailRes W c ∧ j = c.pB.steps.val.length + 2 := by
  have tl : TailRes W c := by
    rcases hop with ⟨f, n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩
    · rcases EventTgt.rt_answer hc ne (.inr (.inr ⟨f, n, hop⟩)) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
      · exfalso
        have e := c.eq
        rw [hop] at e
        have same := one_op_len_CallFunc e _ hr (fun h => by cases h)
        obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
        rw [hc] at hc1
        cases hc1
        cases o with
        | @stepped kind' ws' hr' hj sm pre =>
          have s := sm.1
          rw [hE] at s
          have h1 : kind' = .End := kind_of_skel s.symm fun _ _ _ h => by cases h
          subst h1
          exact (op_ends (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
            (fun _ _ h => by rw [hop] at h; cases h) c.eq).2 _ ws' hr'
        | inCall lo hb _ _ =>
          have := (List.getElem?_eq_some_iff.mp hb).1
          rw [same] at this
          omega
      · exact EventTgt.tailRes_of hr ho
    · rcases EventTgt.rt_answer hc ne (.inl ⟨_, n, hop, nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
      · exfalso
        have e := c.eq
        rw [hr, hop] at e
        obtain ⟨-, -, hp, -, args, roots, ho⟩ := one_op_applyMfa_step e
        cases ho
        have same : c.pA.steps = c.pB.steps := by rw [hp]
        obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
        rw [hc] at hc1
        cases hc1
        cases o with
        | @stepped kind' ws' hr' hj sm pre =>
          have s := sm.1
          rw [hE] at s
          have h1 : kind' = .End := kind_of_skel s.symm fun _ _ _ h => by cases h
          subst h1
          cases hr.symm.trans hr'
        | @inCall lo b hb _ _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hb).1
          rw [same] at hlt
          omega
      · exact EventTgt.tailRes_of hr ho
    · rcases EventTgt.rt_answer hc ne (.inl ⟨_, n, hop, nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
      · exfalso
        have e := c.eq
        rw [hr, hop] at e
        obtain ⟨-, -, hp, -, args, roots, ho⟩ := one_op_applyFun_step e
        cases ho
        have same : c.pA.steps = c.pB.steps := by rw [hp]
        obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
        rw [hc] at hc1
        cases hc1
        cases o with
        | @stepped kind' ws' hr' hj sm pre =>
          have s := sm.1
          rw [hE] at s
          have h1 : kind' = .End := kind_of_skel s.symm fun _ _ _ h => by cases h
          subst h1
          cases hr.symm.trans hr'
        | @inCall lo b hb _ _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hb).1
          rw [same] at hlt
          omega
      · exact EventTgt.tailRes_of hr ho
  refine ⟨tl, ?_⟩
  obtain ⟨-, -, -, a0, ha0, hj⟩ := tail_steps I hc (tailCall_of_tailRes tl)
  rw [ha] at ha0
  cases ha0
  rcases hj with ⟨-, _, _, _, _, -, -, heq⟩ | ⟨-, e⟩ | ⟨h, -⟩
  · rw [hE] at heq; cases heq
  · rw [hE] at e; cases e
  · exact h

/-- **A tail jump to `beamc_xret`**: no event; back in the caller with the word of `x_regs[0]` in the return register,
or from the entry function the outcome that word. -/
theorem step_xret {s s' : MachEv.State World} {tr : Trace} {r : U8}
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : P.prog.opAt s.func s.m.pc = some (.TailJmpInd r)) (hx : s.m.regs r.val = P.prog.xret)
    (noEntry : P.prog.funcAt P.prog.xret = none) (nd : P.prog.denseAt s.func s.m.pc = none) :
    tr = [] ∧ ((∃ fr rest, s.frames = fr :: rest ∧ s'.frames = rest ∧
        MachEv.RetPost P.arch (s.m.set P.arch.retReg (MachEv.ctxWord mabi s (.xReg 0))) (P.prog.consts fr.func)
          fr.retOp s'.m) ∨
      (s.frames = [] ∧ s'.outcome = .returned (MachEv.ctxWord mabi s (.xReg 0)) ∧ s'.frames = s.frames ∧
        MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog s)) := by
  cases e
  case localOp ops m' _ hf ms _ =>
    have h := PProp.ops_of_opAt hf hop
    cases ms <;> simp_all
  case rtCall c _ hc _ _ =>
    rw [PProp.calleeAt_none hop (by simp) (by simp) (by simp)] at hc; cases hc
  case tailInd r' f m₁ m' _ h hf _ _ _ =>
    cases Option.some.inj (hop.symm.trans h)
    rw [hx, noEntry] at hf
    cases hf
  case xret r' fr rest m' _ _ _ hfr _ _ post => exact ⟨rfl, .inl ⟨fr, rest, hfr, rfl, post⟩⟩
  case xretTop r' _ _ _ h0 _ => exact ⟨rfl, .inr ⟨h0, rfl, rfl, rfl⟩⟩
  case jumpTable r' ts l k ops m' _ _ hd _ _ _ _ _ =>
    rw [nd] at hd
    cases hd
  all_goals refute_op hop

/-- A `TailJmpInd` calls nothing. -/
theorem xret_off {g pc : Nat} {r : U8} (hop : P.prog.opAt g pc = some (.TailJmpInd r)) :
    P.tbl.calleeAt P.prog g pc = none :=
  PProp.calleeAt_none hop (by simp) (by simp) (by simp)

/-- **The macro step at a `TailJmpInd`** is that op alone. -/
theorem xret_hop (hRB : R.B = B P R.T.st) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) {r : U8}
    (hopk : P.prog.opAt (R.T.st k.1).func (R.T.st k.1).m.pc = some (.TailJmpInd r)) :
    k' = (k.1 + 1, 0) ∧ ev = R.T.ev k.1 ∧
      MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st k.1) (R.T.ev k.1) (R.T.st (k.1 + 1)) := by
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, -, nB, hlen, hev⟩
  · exact absurd he (Nat.ne_of_lt h)
  obtain rfl : e' = 0 := h2
  have hlt : k < k' := hlt
  rw [hRB] at nB
  have hB1 : B P R.T.st (k + 1) := b_of_end ⟨_, hopk, trivial⟩
  obtain rfl : k' = k + 1 := by
    rcases Nat.lt_or_ge (k + 1) k' with h | h
    · exact absurd hB1 (nB _ (Nat.lt_succ_self k) h)
    · omega
  refine ⟨rfl, ?_, R.T.step k (hlen k (Nat.lt_succ_self k))⟩
  have hev : ev = R.T.evs k (k + 1 - k) := hev
  rw [hev, show k + 1 - k = 0 + 1 by omega]
  exact evs_last R.T 0 k fun m h1 h2 => by omega

/-! ## The clause -/

section Clause

/-- **What the clause asks of the machine at the `TailJmpInd`**: the op, the word its register holds, and that it is no
jump table's dispatch. -/
structure AtXret (P : WProg World) (s : MachEv.State World) (r : U8) : Prop where
  op : P.prog.opAt s.func s.m.pc = some (.TailJmpInd r)
  xret : s.m.regs r.val = P.prog.xret
  noEntry : P.prog.funcAt P.prog.xret = none
  noDense : P.prog.denseAt s.func s.m.pc = none

/-- **A tail jump to `beamc_xret` into the caller** (`RetMach.ret_into`): it hands back `x_regs[0]`'s word. -/
theorem xret_into {row : MachEv.AbiRow} (hr : CalleeRow row) (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog)
    (rk : RetKeeps P.arch) (rs : P.arch.spReg ≠ P.arch.retReg) (rh : P.arch.retReg ∉ P.arch.havoc)
    {σt s' : MachEv.State World} {tr : Trace} {r : U8} (A : AtXret P σt r)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime σt tr s') {K : Kont World} {ks : List (Kont World)}
    {σs : State World} (h : StackR P mabi R row (K :: ks) σs σt)
    {eC : Nat → BitVec 64} (ent : EntryHalf P.arch mabi P.prog eC K.call σt)
    (back : ∀ r ∈ P.arch.csrs, σt.m.regs r = eC r) :
    tr = [] ∧ RetInto P mabi row K σt s' (MachEv.ctxWord mabi σt (.xReg 0)) := by
  obtain ⟨rfl, h1⟩ := step_xret e A.op A.xret A.noEntry A.noDense
  rcases h1 with ⟨f, rest, hfr, hfr', post⟩ | ⟨h0, -⟩
  swap
  · rw [top_frame h] at h0
    cases h0
  have hh := rk P.arch.heapReg (.inr (.inr rfl))
  refine ⟨rfl, into_of (q := σt.m.pc) hr lay fc rk rs rfl (xret_off A.op) e h hfr hfr' post.2.2.2.1 post.2.2.1
    ?_ ?_ ent back⟩
  · exact (post.2.1 _ hh.1 hh.2.1).trans (Function.update_of_ne hh.2.2 _ _)
  · exact (post.2.1 _ rh rs.symm).trans (Function.update_self _ _ _)

/-- **A tail jump to `beamc_xret` of the outermost function** (`RetMach.ret_out`) ends the run with `x_regs[0]`'s
word. -/
theorem xret_out {row : MachEv.AbiRow} {σt s' : MachEv.State World} {tr : Trace} {r : U8} (A : AtXret P σt r)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime σt tr s') {σs : State World}
    (h : StackR P mabi R row [] σs σt) :
    tr = [] ∧ s'.outcome = .returned (MachEv.ctxWord mabi σt (.xReg 0)) ∧ s'.frames = σt.frames ∧
      MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog σt := by
  obtain ⟨hev, h1⟩ := step_xret e A.op A.xret A.noEntry A.noDense
  rcases h1 with ⟨f, rest, hfr, -⟩ | ⟨-, out⟩
  · rw [no_frames h] at hfr
    cases hfr
  · exact ⟨hev, out⟩

/-- **`StepW`'s `.ret` clause at a tail resolver's exit, where the function has a caller** (`RetMach.ret_caller`). -/
theorem xret_caller (Sh : P.Shared) (hRB : R.B = B P R.T.st) {row : MachEv.AbiRow} (hr : CalleeRow row)
    (lay : SaveLayout P.arch) (fc : FrameCert P.arch P.prog) (rk : RetKeeps P.arch)
    (rs : P.arch.spReg ≠ P.arch.retReg) (rh : P.arch.retReg ∉ P.arch.havoc)
    (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (tro : P.TraceOk) (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st)
    {g : Nat} (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
    (he : k.2 = R.E k.1) (br : BranchRun P R.T.st k.1) (hf : (R.T.st k.1).func = g) {r : U8}
    (A : AtXret P (R.T.st k.1) r) {K : Kont World}
    (segs : EmptyCall.SegsOk P K.g) (TK : TableOf P K.g)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X K.g).segs.val.length),
      BeamcProofs.CertCheck.BarStepOnce.SegFwd (P.X K.g).segs.val[ci.val])
    {eC : Nat → BitVec 64} {ks : List (Kont World)} {σs σ1 : State World} {vs : List FullVal}
    (hs : Stacked P mabi R (StackR P mabi R row) eC (K :: ks) σs k) {Q : State World → Prop} {tr1 : Trace}
    (run : BeamcProofs.SsaSym.Ext.ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1)
    (er : BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [])
    (pk : BeamcProofs.SsaSym.Ext.ProcKeep σs σ1)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = returnValues σ1 vs)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1)
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) (MachEv.ctxWord mabi (R.T.st k.1) (.xReg 0))
      (P.X g).f.ret_types.val vs)
    (csrs : ∀ r ∈ P.arch.csrs, (R.T.st k.1).m.regs r = eC r) (vsafe : RetSafe P R)
    (one : (P.X g).f.ret_types.val = [.Term]) :
    ∃ σs' evs, (semW P mabi R).SrcPlus σs evs σs' ∧
      ∃ w ∈ resumes P, (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc w) σs' k' ∧
        (semW P mabi R).erase evs = (semW P mabi R).erase ev := by
  obtain ⟨hs, ⟨hcsr, ent⟩, pend⟩ := hs
  obtain ⟨rfl, rfl, e⟩ := xret_hop hRB hop he A.op
  obtain ⟨hev, m⟩ := xret_into hr lay fc rk rs rh A e hs hcsr csrs
  obtain ⟨-, trav, ret, pend'⟩ := pend_ret nr hRB hop he (congrArg List.length m.frames) pend
  obtain ⟨_, hw⟩ := fullRepr_of_ret one hv
  have np := raising_ret hRB hop he br.prop (xret_off A.op) (fun l h => by cases A.op.symm.trans h)
    (fun l h => by cases A.op.symm.trans h) (fun _ _ h => by cases A.op.symm.trans h)
    (vsafe.lands (WTrace.hop_in hop).2 (.inr ⟨_, A.op⟩) m.ret hw)
  exact RetArm.ret_return Sh hg nr tro hC hU segs TK sf trav ret np
    (by rw [hev]; rfl) hs ent pend' hf run er pk step safe
    (by rw [m.view, m.ret]; exact hv) m.lims m.exit m.call (by rw [m.proc]; exact hs.1.2) (by rw [m.proc])
    (by rw [m.proc]) (by rw [m.proc]) (by rw [m.view]; exact viewLe_refl _)

/-- **`StepW`'s `.ret` clause at a tail resolver's exit in the run's outermost function** (`RetMach.ret_last`). -/
theorem xret_last (Sh : P.Shared) (hRB : R.B = B P R.T.st) {row : MachEv.AbiRow} {g : Nat} (hg : g < P.nfun)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1)
    (hf : (R.T.st k.1).func = g) {r : U8} (A : AtXret P (R.T.st k.1) r) {eC : Nat → BitVec 64}
    {σs σ1 : State World} {vs : List FullVal} (hs : Stacked P mabi R (StackR P mabi R row) eC [] σs k)
    {Q : State World → Prop} {tr1 : Trace}
    (run : BeamcProofs.SsaSym.Ext.ResVia Q (P.X g).runtime (P.X g).code σs tr1 σ1)
    (er : BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [])
    (pk : BeamcProofs.SsaSym.Ext.ProcKeep σs σ1)
    (step : FullSsa.step (P.X g).runtime (P.X g).code σ1 = returnValues σ1 vs)
    (hv : RetRepr (MachEv.heapView P.arch P.prog (R.T.st k.1)) (MachEv.ctxWord mabi (R.T.st k.1) (.xReg 0))
      (P.X g).f.ret_types.val vs) :
    ∃ σs' evs, ((semW P mabi R).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Exit σs' k' ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents (ev : Trace) =
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (List.append evs (preOf P σs')) := by
  obtain ⟨rfl, rfl, e⟩ := xret_hop hRB hop he A.op
  obtain ⟨hev, out, fr, view⟩ := xret_out A e hs.1
  exact RetArm.ret_stop Sh hg (by rw [hev]; rfl) hs.1 hf run er pk step (by rw [view]; exact hv) out fr

end Clause

end BeamcProofs.RouteB.Checker.XretMach
