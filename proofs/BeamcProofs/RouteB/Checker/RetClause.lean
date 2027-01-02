import BeamcProofs.CertCheck.NoTrap
import BeamcProofs.CertCheck.RetVals
import BeamcProofs.CertCheck.XretVals
import BeamcProofs.RouteB.Checker.EdgeArm
import BeamcProofs.RouteB.Checker.EmptySel
import BeamcProofs.RouteB.Checker.EndKind
import BeamcProofs.RouteB.Checker.RetMach
import BeamcProofs.RouteB.Checker.RunBounds
import BeamcProofs.RouteB.Checker.StepArm
import BeamcProofs.RouteB.Checker.TailApplyLeft
import BeamcProofs.RouteB.Checker.XretMach

/-!
# `StepW`'s `.ret` clause, assembled (WHOLE-STEP; LV)

`end_here`: at a listed path's `.ret`, `.tail` or `.raise` step the walk of an accepted run is at its `End`, pushed by a
call of the producer, with the machine at that call (`EmptyEnd.path_last`, `LastIter.last_iter`, the invariant).
`ret_clause`: at a `.ret` step the call's op is a `Ret`, a tail resolver's call or a `Trap` (`EndKind.op_ret`). No
accepted run comes to a `Trap` (`NoTrap.no_trap_call`). At a `Ret` the source runs silently to its `Return` and gives
back what the return register represents (`RetVals.ret_vals`), so both sides are back in the caller, or the run ends
(`RetMach.ret_caller`, `ret_last`). At the packed resolver's `End` the machine is at the `TailJmpInd` to `beamc_xret`,
and the word it hands back is `x_regs[0]`'s (`XretVals.xret_vals`, `XretMach.xret_caller`, `xret_last`). At a
`CallRt ApplyMfa`'s the source waits at its row (`TailApplyLeft.tailApply_left`), which is `StepL`'s clause.

Named premises: `EdgeStat` (the certificate's shape, the ABI table); `al8` (HEAP-BUMP-8); `pre` (ON-ARM); `br`
(`BranchRun`); `rets0`, `csrs` (the producer's registers are the architecture's); `mb` (one ABI); `RetAbi` (the frame
certificate and the architecture's register roles); `xr` (`RunBounds.xret_tail`), `noEntry` (`StepStatic.xret`):
`beamc_xret` is what a tail resolver's `TailJmpInd` holds here, and no function's entry; `back`: the caller's
continuation is the pending call's, and no propagation code follows the return.
-/

namespace BeamcProofs.RouteB.Checker.RetClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.Callee (FrameCert RetKeeps SaveLayout)
open BeamcProofs.RouteB.Checker.CalleeRun (CalleeRow)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptyMoved (LeadCall)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EndKind
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-! ## The walk at the path's end -/

/-- **The walk at the `End` of an accepted run**, and the machine at the call that pushed it. -/
structure EndHere (P : WProg World) (g c k0 : Nat) (π : Nat → Nat) (i : Nat) (eC : Nat → BitVec 64) (pin : EntryPin)
    (σs : State World) (σt : MachEv.State World) (kd : CutWhole.StepKind) (pi ci : Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (t : List (Nat × Nat)) (y : WState)
    (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (stp : U32) (e : opt_verify.seg.SegEnd) (a : SymStep)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) : Prop where
  path : InvPath (P.X g) c π i pi ci ar0 w0 t
  hpc : pi.val < (P.X g).cert.cut.paths.val.length
  hs : ci.val < (P.X g).segs.val.length
  tgt : TgtAt (P.X g) pi ci ar0 w0 i y psT lits
  run : y.2.2.2.2 = true
  facts : Facts y.1
  iter : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
    (ar, st, y.2.2.1, .End stp e, false)
  here : t[i]? = some (y.2.2.1.step.val, 0)
  step : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a
  isEnd : a.kind = .End
  call : (P.W g).C ci y.2.2.1.step.val = some cl
  kind : kindOfStep (P.X g).segs.val[ci.val] y.2.2.1.step.val = kd
  body : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt pi ci ar0 w0 y psT

/-- **At a `.ret`, `.tail` or `.raise` step the walk is at its path's `End`.** -/
theorem end_here {g c k0 i : Nat} (F : FnFacts P g) (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g)
    {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .ret ∨ P.kind g p i = .tail ∨ P.kind g p i = .raise) :
    ∃ pi ci ar0 w0 t y psT lits ar st stp e a cl,
      EndHere P g c k0 π i eC pin σs σt (P.kind g p i) pi ci ar0 w0 t y psT lits ar st stp e a cl := by
  obtain ⟨pi, ci, ar0, w0, t, hs, hpx, n, ch, a, cl, ip, -, hlen, hn, ha, hE, hc, hkd⟩ :=
    EmptyEnd.path_last F T tr segs hp hx (last_of_kind tr hp hk)
  obtain ⟨hci, hA, ht, hit, hch⟩ := id ip
  obtain ⟨hpc, hsg, y, psT, lits, ar, st, cur, stp, e, hT, hy, fa, vu, hi, rfl, hcy, -⟩ := LastIter.last_iter hA ht hlen
  obtain ⟨rfl, rfl⟩ : n = y.2.2.1.step.val ∧ ch = 0 := by
    rw [hn] at hcy
    exact Prod.mk.inj (Option.some.inj hcy)
  exact ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, st, stp, e, a, cl, ip, hpc, hsg, hT, hy, fa, hi, hn, ha, hE, hc, hkd,
    (hI pi ci ar0 w0 t hci hA ht hit hch y psT lits hT fa vu hy).1⟩

section Here
variable {g c k0 i : Nat} {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
  {σt : MachEv.State World} {kd : CutWhole.StepKind} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {t : List (Nat × Nat)} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
  {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {stp : U32} {e : opt_verify.seg.SegEnd}
  {a : SymStep} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- Its source is in the function, or waits at a tail BIF, as every accepted path of the choices. -/
theorem EndHere.none (H : EndHere P g c k0 π i eC pin σs σt kd pi ci ar0 w0 t y psT lits ar st stp e a cl)
    (hno : LeftNone (P.X g) c π i) : ¬ LeftAt (P.X g) c pi ci ar0 w0 psT.bars.val.length := by
  obtain ⟨hci, hA, ht, hit, hch⟩ := H.path
  exact hno pi ci ar0 w0 t hci hA ht hit hch y psT lits H.tgt H.run

theorem EndHere.left (H : EndHere P g c k0 π i eC pin σs σt kd pi ci ar0 w0 t y psT lits ar st stp e a cl)
    (la : LeftAll (P.X g) c π i) : LeftAt (P.X g) c pi ci ar0 w0 psT.bars.val.length := by
  obtain ⟨hci, hA, ht, hit, hch⟩ := H.path
  exact la pi ci ar0 w0 t hci hA ht hit hch y psT lits H.tgt H.run

/-- The machine side of the position. -/
theorem EndHere.pos (H : EndHere P g c k0 π i eC pin σs σt kd pi ci ar0 w0 t y psT lits ar st stp e a cl) :
    TgtPc (P.X g) (P.W g) pin ci σt y := by
  obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := H.body
  exact h

/-- **At an op that is no resolver's call and no branch the machine is on the absorbed ops before it.** -/
theorem absorb_here {X : CutCtx World} {W : SegCalls} {y : WState} (hT : TgtPc X W pin ci σt y)
    {cl : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some cl) (nf : ¬ BeamcProofs.RouteB.E2.ResOp cl.op)
    (nj : ∀ cond l, cl.op ≠ .Jcc cond l) :
    ∃ d, Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) cl.entry := by
  obtain ⟨-, _, c0, d, -, -, hc0, ha, -⟩ := hT
  rw [hc] at hc0
  cases hc0
  rcases ha with ⟨h, -⟩ | ⟨⟨-, ho, -⟩, -⟩ | ⟨hE | hCl, -⟩
  · exact ⟨d, h⟩
  · exact (nf ho).elim
  · exact (nj _ _ hE.2.1.choose_spec.choose_spec).elim
  · exact (nj _ _ hCl.2.1.choose_spec.choose_spec).elim

end Here

/-! ## The clause -/

/-- **What `StepW` asks of a `.ret` step.** -/
def RetGoal (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (σs : State World) (k : Nat × Nat)
    (ev : List (semM P mabi).Ev) (k' : Nat × Nat) : Prop :=
  ∃ σs' evs, ((semW P mabi R).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
    (((wholeChecked P mabi R Stack).Exit σs' k' ∧
        eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs'))) ∨
      (∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs' k' ∧
        eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs'))) ∨
      ∃ w ∈ resumes P, (wholeChecked P mabi R Stack).Contract (wc w) σs' k' ∧
        (semW P mabi R).erase evs = (semW P mabi R).erase ev)

/-- **The rows, the frame certificate and the register roles a return uses.** -/
structure RetAbi (P : WProg World) (row : MachEv.AbiRow) : Prop where
  row : CalleeRow row
  lay : SaveLayout P.arch
  fc : FrameCert P.arch P.prog
  rk : RetKeeps P.arch
  rs : P.arch.spReg ≠ P.arch.retReg
  rh : P.arch.retReg ∉ P.arch.havoc
  nr : ∀ c, (P.tbl.row c).resumes ≠ .restart
  csrs : ∀ r ∈ P.arch.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ P.arch.retReg

/-- **The op at a tail resolver's `End`**: its `TailJmpInd`, no jump table's dispatch. -/
theorem jump_of {g : Nat} (T : TableOf P g) {σt : MachEv.State World} (hf : σt.func = g)
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (tl : TailRes (P.W g) cl) (hpc : σt.m.pc = cl.pos.val + 4) :
    P.prog.opAt σt.func σt.m.pc = some (.TailJmpInd cl.pB.ri.cret) ∧ P.prog.denseAt σt.func σt.m.pc = none := by
  obtain ⟨-, -, _, n, -, -, h3, h4⟩ := tl
  have o3 : P.prog.opAt σt.func (cl.pos.val + 3) = some (.FrameExit n) := by
    simp only [MachEv.Prog.opAt, hf, T.code]
    exact h3
  refine ⟨?_, ?_⟩
  · simp only [MachEv.Prog.opAt, hf, T.code, hpc]
    exact h4
  · rw [hpc]
    simp only [MachEv.Prog.denseAt, o3]

/-- **A tail resolver's call at its `End`**: the machine is at the `TailJmpInd` after its `FrameExit`. -/
theorem atXret_of {g : Nat} (T : TableOf P g) {σt : MachEv.State World} (hf : σt.func = g)
    (noEntry : P.prog.funcAt P.prog.xret = none) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (xr : CallOk (P.W g).p0 cl → TailRes (P.W g) cl → σt.m.pc = cl.pos.val + 4 →
      σt.m.regs cl.pB.ri.cret.val = P.prog.xret)
    (ok' : CallOk (P.W g).p0 cl) (tl : TailRes (P.W g) cl) (hpc : σt.m.pc = cl.pos.val + 4) :
    XretMach.AtXret P σt cl.pB.ri.cret := by
  exact ⟨(jump_of T hf tl hpc).1, xr ok' tl hpc, noEntry, (jump_of T hf tl hpc).2⟩

/-- A function's result types, by its caller's: at most one. -/
theorem rets_le {ks : List (Kont World)} {g : Nat} (h : RetChain P ks g) : (P.X g).f.ret_types.val.length ≤ 1 := by
  cases ks with
  | nil => rw [show (P.X g).f.ret_types.val = [.Term] from h]; exact Nat.le_refl 1
  | cons K ks =>
    obtain ⟨⟨ds, hl, -, h2⟩, -⟩ := h
    rw [← h2.length_eq]
    exact hl

/-- **`StepW`'s `.ret` clause** at `StackR`. -/
theorem ret_clause (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hRB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st)
    (hU : R.U = Raising P R.T.st) (hE : R.E = E P R.T.st R.T.len) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    (Sh : P.Shared) (tr : P.TraceOk) {row : MachEv.AbiRow} (A : RetAbi P row)
    (prog : ∀ g, g < P.nfun → TableOf P g ∧ SegsOk P g ∧
      ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    {g : Nat} (hg : g < P.nfun) (CL : CutLabels P g) (lk : (P.X g).LinkOk) (lf : (P.X g).LitFacts)
    {sigs : BeamcProofs.SsaSym.Sigs} (S : EdgeStat (P.X g) sigs) (no : (P.W g).arF.overflow = false)
    (rets0 : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = P.arch.retReg ∧ r ≠ cl.pB.ri.ctx ∧ r ≠ cl.pB.ri.sp)
    (cret : (P.W g).p0.ri.cret.val = P.arch.retReg) (mb : (P.X g).mabi = mabi)
    (noEntry : P.prog.funcAt P.prog.xret = none)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) (hno : LeftNone (P.X g) c π i)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .ret) (al8 : ((R.T.st k.1).m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false) {ks : List (Kont World)}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k)
    (xr : (R.T.st k.1).func = g → ∀ cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms, CallOk (P.W g).p0 cl →
      TailRes (P.W g) cl → ∀ {f n : U32}, cl.op = .CallFunc f n → (R.T.st k.1).m.pc = cl.pos.val + 4 →
      (∃ (ci : Usize) (j : Nat), ci.val < (P.X g).segs.val.length ∧ (P.W g).C ci j = some cl ∧
        RunBounds.TailBif P g cl) →
        (R.T.st k.1).m.regs cl.pB.ri.cret.val = P.prog.xret)
    (vsafe : RetSafe P R) (one : (P.X g).f.ret_types.val = [.Term]) :
    RetGoal P mabi R (StackR P mabi R row) σs k ev k' := by
  have F := fn g hg
  obtain ⟨T, segs, sf⟩ := prog g hg
  obtain ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, st, stp, e, a, cl, H⟩ := end_here F T tr segs hI hp hx (.inl hk)
  rw [hk] at H
  have en := F.ends ci H.hs
  rcases op_ret (T.inv ci H.hs) en H.step H.isEnd H.call H.kind with hret | hf | ht
  rotate_left
  · obtain ⟨tl, last⟩ := XretMach.tailRes_end (T.inv ci H.hs) (T.noErr ci H.hs) H.step H.isEnd H.call hf
    obtain ⟨f, n, hf⟩ : ∃ f n, cl.op = .CallFunc f n := by
      rcases hf with hf | ⟨n, hf⟩ | ⟨n, hf⟩
      · exact hf
      · obtain ⟨_, _, _, -, -, -, -, -, src, -⟩ := H.body
        replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 H.tgt H.hpc H.hs H.iter (.inl ⟨_, _, rfl⟩) src
        exact (H.none hno (TailApplyLeft.tailApply_left R0 gcG H.path.2.1 H.path.2.2.1 H.hpc H.hs (T.inv ci H.hs)
          (T.noErr ci H.hs) (sf ci H.hs) tl hf H.tgt H.run H.here H.call (by omega) src)).elim
      · obtain ⟨_, _, _, -, -, -, -, -, src, -⟩ := H.body
        replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 H.tgt H.hpc H.hs H.iter (.inl ⟨_, _, rfl⟩) src
        obtain ⟨bar, hb, ho', himm⟩ := TailApplyLeft.tailFun_bar R0 gcG H.path.2.1 H.path.2.2.1 H.hpc H.hs (T.inv ci H.hs)
          (T.noErr ci H.hs) (sf ci H.hs) tl hf H.tgt H.run H.here H.call (by omega)
        exact (H.none hno (BeamcProofs.CertCheck.CutWalk.tailBar_left R0 H.path.2.1 H.tgt H.run hb (Or.inr ho') himm src)).elim
    have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .CallFunc f n → False :=
      fun h hn => hn (h.symm.trans hf)
    have he : k.2 = R.E k.1 := StepArm.macro_at fn hops hRB hC hE abs hnd htr hg CL stubB sf trav hop hI ep H.path H.here H.call
      (fun _ h => nop h nofun) (fun _ _ h => nop h nofun) (fun h => EmptySel.lead_notTail h tl)
      (fun h => (h tl).elim)
    obtain ⟨e1, e2, -, -, -, e6⟩ := Sh g hg
    have hfn : (R.T.st k.1).func = g := H.pos.1.trans e6
    have rc := hs.1.2.2.2.1
    rw [hfn] at rc
    obtain ⟨σ1, tr1, vs, run, er, pk, step, safe, hv, hcsr⟩ := BeamcProofs.CertCheck.XretVals.xret_vals R0 gcG
      H.path.2.1 H.tgt H.hpc H.hs H.iter H.body (H.none hno) H.facts H.run lk lf S.stat S.heap S.ret
      (by rw [e1]; exact al8) (by rw [e1]; exact hnc) (T.inv ci H.hs) en no (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call tl last
      (by rw [e1]; exact rets0 _ _ _ H.call) S.wf (rets_le rc) (by rw [e1]; exact A.csrs)
    have hpc4 := (BeamcProofs.CertCheck.XretVals.xret_at H.pos H.call tl last).1
    have hsplit : RunBounds.TailBif P g cl := by
      obtain ⟨_, _, _, -, -, -, -, -, src, -⟩ := H.body
      replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R0 H.tgt H.hpc H.hs H.iter (.inl ⟨_, _, rfl⟩) src
      have htf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
        rcases tl.2.1 with ⟨f0, k0, ht, h⟩ | ⟨k0, h⟩ | ⟨k0, h⟩
        · rw [hf] at h; cases h; exact ht
        · rw [hf] at h; cases h
        · rw [hf] at h; cases h
      rcases TailApplyLeft.callFunc_tail_split R0 gcG H.path.2.1 H.path.2.2.1 H.hpc H.hs (T.inv ci H.hs)
          (T.noErr ci H.hs) (sf ci H.hs) tl htf hf H.tgt H.run H.here H.call (by omega) src with hbif | ⟨hleft, -⟩
      · exact hbif
      · exact (H.none hno hleft).elim
    have hx := xr hfn cl ((T.inv ci H.hs).ok _ _ H.call) tl hf hpc4 ⟨ci, _, H.hs, H.call, hsplit⟩
    rw [BeamcProofs.CertCheck.CutWalk.tailResult_xret (X := P.X g) (σ := R.T.st k.1) (by
      rw [e1, e2, ← cret, ← ((T.inv ci H.hs).lp _ _ H.call).2.ri]
      exact hx), e1, e2, mb] at hv
    rw [e1] at hcsr
    have at_ := atXret_of T hfn noEntry (fun _ _ _ => hx) ((T.inv ci H.hs).ok _ _ H.call) tl hpc4
    cases ks with
    | nil =>
      obtain ⟨σs', evs, h1, h2⟩ := XretMach.xret_last Sh hRB hg hop he hfn at_ hs run er pk step hv
      exact ⟨σs', evs, h1, .inl h2⟩
    | cons K ks =>
      have hKg : K.g < P.nfun := hs.2.2.1.1
      obtain ⟨TK, segsK, sfK⟩ := prog K.g hKg
      obtain ⟨σs', evs, h1, h2⟩ := XretMach.xret_caller Sh hRB A.row A.lay A.fc A.rk A.rs A.rh A.nr tr hC hU hg hop he
        (br he) hfn at_ segsK TK sfK hs run er pk step safe hv hcsr vsafe one
      exact ⟨σs', evs, .inl h1, .inr (.inr h2)⟩
  · exact (BeamcProofs.CertCheck.CutWalk.no_trap_call R0 gcG H.path.2.1 H.tgt H.run H.body H.facts (F.ends ci) lk lf
      S.stat cl H.call ht).elim
  have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .Ret → False := fun h hn => hn (h.symm.trans hret)
  have he : k.2 = R.E k.1 := StepArm.macro_at fn hops hRB hC hE abs hnd htr hg CL stubB sf trav hop hI ep H.path H.here H.call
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
  obtain ⟨e1, e2, -, -, -, e6⟩ := Sh g hg
  have hfn : (R.T.st k.1).func = g := H.pos.1.trans e6
  have rc := hs.1.2.2.2.1
  rw [hfn] at rc
  obtain ⟨σ1, tr1, vs, run, er, pk, step, safe, hv, hcsr⟩ := BeamcProofs.CertCheck.RetVals.ret_vals R0 gcG H.path.2.1
    H.tgt H.hpc H.hs H.iter H.body (H.none hno) H.facts H.run lk lf S.stat S.heap S.ret (by rw [e1]; exact al8)
    (by rw [e1]; exact hnc)
    (T.inv ci H.hs) en no (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.pos H.call hret
    (by rw [e1]; exact (rets0 _ _ _ H.call).imp fun _ h => ⟨h.1, h.2.1⟩)
    S.wf (rets_le rc) (by rw [e1]; exact A.csrs)
  rw [e1, e2] at hv
  rw [e1] at hcsr
  cases ks with
  | nil =>
    obtain ⟨σs', evs, h1, h2⟩ := RetMach.ret_last Sh hRB h0 hz thunk hg T CL hop he (br he) hfn ab hret hs run er pk
      step hv
    exact ⟨σs', evs, h1, .inl h2⟩
  | cons K ks =>
    have hKg : K.g < P.nfun := hs.2.2.1.1
    obtain ⟨TK, segsK, sfK⟩ := prog K.g hKg
    obtain ⟨σs', evs, h1, h2⟩ :=
      RetMach.ret_caller Sh hRB h0 hz thunk A.row A.lay A.fc A.rk A.rs A.rh A.nr tr hC hU hg T
      CL hop he (br he) hfn ab hret segsK TK sfK hs run er pk step safe hv hcsr vsafe one
    exact ⟨σs', evs, .inl h1, .inr (.inr h2)⟩

end BeamcProofs.RouteB.Checker.RetClause
