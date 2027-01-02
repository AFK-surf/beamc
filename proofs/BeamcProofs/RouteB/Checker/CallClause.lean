import BeamcProofs.CertCheck.DirectFrom
import BeamcProofs.RouteB.Checker.CallArm
import BeamcProofs.RouteB.Checker.CallCaught
import BeamcProofs.RouteB.Checker.TailClause

/-!
# `StepW`'s `.call` clause, assembled (WHOLE-STEP; LV)

`call_here`: at a listed path's `.call` step the walk of an accepted run stops at a direct call's barrier, made by the
producer's call of a `CallFunc` of a compiled function (`DirectFrom.direct_from`). `call_clause`: the source runs
silently to its `CallDirect` of the same function (`CallVals.call_vals`) and enters it (`call_run`), its arguments
represented by the machine's argument locations; the machine is at the callee's entry, and the caller resumes with
`CallResume.resume_ok` (`CallArm.call_arm`).

Named premises: `TailClause.tail_clause`'s; `CallAbi`: the register roles; `tie`: the producer's signature table has as
many results as the program's signatures; `rets0`; and at the machine's `CallFunc` (`AtDirect`): `rs` (the frames,
CALLEE-FRAME-GEO), `sep` (HEAP-RUN) `tgt`, the target's half at each return (BAR-TGT),
and `opens`, the prophecy `cm` after a step of the traversal (`RunProph.slotOpens_run`).
-/

namespace BeamcProofs.RouteB.Checker.CallClause

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CallVals (callCont packed_ne)
open BeamcProofs.CertCheck.CutArgLoc (ctxOffXRegs)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts Grow)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallArm
open BeamcProofs.RouteB.Checker.CalleeRun (CallKeeps RunSite)
open BeamcProofs.RouteB.Checker.CallResume
open BeamcProofs.RouteB.Checker.Callee (FrameCert SaveLayout)
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeArm (EdgeStat)
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EntryCsrOf
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.TailClause (Callees ctx_at)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-! ## The walk at the call -/

/-- **A `.call` step is a direct call's barrier.** -/
theorem direct_kind {s : opt_verify.seg.Segment} {n : Nat} (h : kindOfStep s n = .call) :
    ∃ a imm args roots, s.steps.val[n]? = some a ∧
      a.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots := by
  unfold kindOfStep at h
  cases hs : s.steps.val[n]? with
  | none => rw [hs] at h; cases h
  | some stp =>
    rw [hs] at h
    simp only at h
    cases hk : stp.kind with
    | Barrier b r1 r2 v =>
      simp only [hk] at h
      split at h
      · next h1 =>
        have e : certcheck_mach.path_check.B_CALL_DIRECT = mach_verify.segprod.B_CALL_DIRECT := by
          unfold certcheck_mach.path_check.B_CALL_DIRECT mach_verify.segprod.B_CALL_DIRECT
          rfl
        exact ⟨stp, r1, r2, v, rfl, by rw [hk, h1, e]⟩
      · split at h <;> cases h
    | End =>
      simp only [hk] at h
      split at h <;> cases h
    | _ => simp only [hk] at h; cases h

/-- **The machine is on the absorbed ops before a `CallFunc f n` of a compiled function at op `q`.** -/
def AtDirect (P : WProg World) (g : Nat) (σt : MachEv.State World) (q : Nat) (f n : U32) : Prop :=
  ∃ ci j, ∃ cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms, ∃ d, (P.W g).C ci j = some cl ∧ cl.pos.val = q ∧
    cl.op = .CallFunc f n ∧ f.val < 4294967040 ∧
    Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (σt.m.pc, d) cl.entry

/-- **The walk at a paired call's barrier of an accepted run**, and the producer's call `cl` that made it. -/
structure BarHere (P : WProg World) (g c k0 : Nat) (π : Nat → Nat) (i : Nat) (p : CPath) (eC : Nat → BitVec 64)
    (pin : EntryPin) (σs : State World) (σt : MachEv.State World) (pi ci : Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (t : List (Nat × Nat)) (y : WState)
    (psT ps' : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st st2 : certcheck_mach.MState) (cur cur2 : certcheck_mach.Cursor) (step op : U32) (imm : alloc.vec.Vec U64)
    (args : alloc.vec.Vec U32) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) : Prop where
  run : RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t
  path : InvPath (P.X g) c π i pi ci ar0 w0 t
  hpc : pi.val < (P.X g).cert.cut.paths.val.length
  hs : ci.val < (P.X g).segs.val.length
  tgt : TgtAt (P.X g) pi ci ar0 w0 i y psT lits
  body : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt pi ci ar0 w0 y psT
  iter : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
    (ar, st, cur, .Barrier step op imm args, false)
  event : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
    ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)
  facts : Facts ar
  noNew : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)
  facts2 : Facts ar2
  noNew2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2)
  here : ∃ ch, t[i]? = some (y.2.2.1.step.val, ch)
  call : (P.W g).C ci y.2.2.1.step.val = some cl

/-- **The walk at the direct call's barrier of an accepted run**, and the producer's call that made it. -/
structure CallHere (P : WProg World) (g c k0 : Nat) (π : Nat → Nat) (i : Nat) (p : CPath) (eC : Nat → BitVec 64)
    (pin : EntryPin) (σs : State World) (σt : MachEv.State World) (pi ci : Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (t : List (Nat × Nat)) (y : WState)
    (psT ps' : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st st2 : certcheck_mach.MState) (cur cur2 : certcheck_mach.Cursor) (step op : U32) (imm : alloc.vec.Vec U64)
    (args : alloc.vec.Vec U32) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (f n : U32) : Prop extends
    BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl where
  isCall : cl.op = .CallFunc f n
  direct : f.val < 4294967040

/-- **At a `.call` step the walk is at a direct call's barrier.** -/
theorem call_here (R0 : Reads) (gcG : GcGrows) {g c k0 i : Nat} (F : FnFacts P g) (T : TableOf P g) (tr : P.TraceOk)
    (segs : SegsOk P g) {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    {σt : MachEv.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .call) :
    ∃ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n,
      CallHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl
        f n := by
  have hsrc := src_call F tr segs hp (by omega) hk
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = choiceAt t j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  obtain ⟨hc0, -, hch⟩ := hx
  have ct : PathTrace (P.X g) pi ci t := ⟨hxp, hsg, harm⟩
  have hr : RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t := by
    refine ⟨cst.symm.trans hc0, hA, ct, by omega, fun j hj => ?_⟩
    rw [← chp]
    unfold push
    split
    · next h => rw [h]
    · exact hch j (by omega)
  have ip : InvPath (P.X g) c π i pi ci ar0 w0 t :=
    ⟨cst.symm.trans hc0, hA, ct, by omega, fun j hj => by rw [← chp]; exact hch j hj⟩
  have e : p.shape.src i = BeamcProofs.CertCheck.CutShape.srcAt (P.X g).segs.val[ci.val] t
      (CutPathsOf.movesOf (P.X g).f (P.X g).segs.val[ci.val] t (P.X g).cert.cut.paths.val[pi.val]) i := by rw [hpe]; rfl
  obtain ⟨y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht, hy, fa, vu, hi, hte, fa2⟩ :=
    barrier_of_src hA ct (by omega) hxp hsg (e.symm.trans hsrc)
  obtain ⟨hci, -, -, hit, hch'⟩ := id ip
  have hb := (hI pi ci ar0 w0 t hci hA ct hit hch' y psT lits ht fa vu hy).1
  have I := T.inv ci hsg
  obtain ⟨ch, hn⟩ := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht ct hy).resolve_right (by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := id hb
    have := I.lt hc1
    have := I.cap
    omega)
  have hk1 : kindOfStep (P.X g).segs.val[ci.val] y.2.2.1.step.val = .call := by
    have h := LeftEnd.kind_at tr segs hp hsg cst harm chp (m := i) (by omega) (by omega)
    have h2 : (t[i]'(by omega)).1 = y.2.2.1.step.val := by
      rw [List.getElem?_eq_getElem (by omega)] at hn
      exact congrArg Prod.fst (Option.some.inj hn)
    rw [h2, hk] at h
    exact h.symm
  obtain ⟨a, imm1, args1, roots, ha, hka⟩ := direct_kind hk1
  obtain ⟨cl, hc, -⟩ := I.get _ a ha
  obtain ⟨f, n, hop, direct⟩ := direct_from I ha hka hc fun cond l h =>
    EmptyArrive.jcc_notBarrier (W := P.W g) I h ha hc _ _ _ _ hka
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have nn := BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA ct (by omega) ht hxp hsg hi hte
  exact ⟨pi, ci, ar0, w0, t, y, psT, ps', lits, ar, ar2, st, st2, cur, cur2, step, op, imm, args, cl, f, n, ⟨hr, ip,
    hxp, hsg, ht, hb, hi, hte,
    BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2, nn.1, fa2, nn.2, ⟨ch, hn⟩, hc⟩,
    hop, direct⟩

/-- **At a call of a compiled function the machine is on the absorbed ops before it.** -/
theorem absorb_direct {X : CutCtx World} {W : SegCalls} {y : WState} {pin : EntryPin} {ci : Usize}
    {σt : MachEv.State World} (hT : TgtPc X W pin ci σt y) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (direct : f.val < 4294967040) : ∃ d, Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) cl.entry := by
  obtain ⟨-, _, c0, d, -, -, hc0, ha, -⟩ := hT
  rw [hc] at hc0
  cases hc0
  rcases ha with ⟨h, -⟩ | ⟨⟨-, ho, -⟩, -⟩ | ⟨hE | hCl, -⟩
  · exact ⟨d, h⟩
  · rcases ho with ⟨f', k, hf, hop'⟩ | ⟨k, hop'⟩ | ⟨k, hop'⟩ <;> cases hop.symm.trans hop'
    exact (packed_ne direct hf).elim
  · exact absurd (hop.symm.trans hE.2.1.choose_spec.choose_spec) nofun
  · exact absurd (hop.symm.trans hCl.2.1.choose_spec.choose_spec) nofun

/-- A value has one type. -/
theorem tyIs_uniq {f : BeamcCore.Opt.ssa.SsaFunction} : ∀ {ds : List BeamcCore.Opt.ssa.ValId}
    {ts ts' : List BeamcCore.Opt.ssa.ValType}, List.Forall₂ (BeamcProofs.SsaSym.TyIs f) ds ts →
    List.Forall₂ (BeamcProofs.SsaSym.TyIs f) ds ts' → ts = ts'
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _, _, .cons h t, .cons h' t' => by
    rw [tyIs_uniq t t', Option.some.inj (Eq.trans (Eq.symm h) h')]

/-! ## The clause -/

/-- **The register roles a call uses.** -/
structure CallAbi (P : WProg World) (mabi : MachEv.Abi) : Prop where
  lay : SaveLayout P.arch
  fc : FrameCert P.arch P.prog
  ck : CallKeeps P.arch
  push : P.arch.raReg = none → P.arch.raPush = 8
  ah : ∀ r ∈ P.arch.cArgs, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r
  hoff : ∀ i, i < 16 → mabi.ctxOff (.xReg i) = ctxOffXRegs + 8 * i
  xr : 16 ≤ mabi.xRegs

/-- **`StepW`'s `.call` clause** at `StackR`. -/
theorem call_clause (R0 : Reads) (gcG : GcGrows) (fn : ∀ g, g < P.nfun → FnFacts P g) (hRB : R.B = B P R.T.st)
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
    (Sh : P.Shared) (tr : P.TraceOk) (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart)
    {row : MachEv.AbiRow} (A : CallAbi P mabi) {g : Nat} (hg : g < P.nfun)
    (T : TableOf P g) (segs : SegsOk P g) (CL : CutLabels P g) (CS : CallStat (P.X g)) {sigs : Sigs}
    (S : EdgeStat (P.X g) sigs)
    (hri : (P.W g).p0.ri.sp.val = P.arch.spReg ∧ (P.W g).p0.ri.ctx.val = P.arch.ctxReg)
    (L : Callees P mabi sigs g) (no : (P.W g).arF.overflow = false)
    (args0 : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (rets0 : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      ∃ r, cl.pB.ri.rets.val[0]? = some r ∧ r.val = P.arch.retReg)
    (tie : ∀ (f np nr : U32) rs, (P.W g).sigs.val[f.val]? = some (np, nr) → sigs.rets f = some rs →
      nr.val = rs.length)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') {k0 c i : Nat}
    (stubB : AtCut P (R.T.st k.1) → ¬ InStub P R.T.st k.1) (trav : R.Trav g c k0 i k) {π : Nat → Nat}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted (P.X g) pi ci ar0 w0 → TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      (P.W g).arF.nodes.val <+: y.1.nodes.val)
    (br : k.2 = R.E k.1 → BranchRun P R.T.st k.1) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hk : P.kind g p i = .call) (al8 : ((R.T.st k.1).m.regs P.arch.heapReg).toNat % 8 = 0) {ks : List (Kont World)}
    (hs : Stacked P mabi R (StackR P mabi R row) eC ks σs k)
    (hctx : pin.ctx = (R.T.st k.1).proc.ctxAddr)
    (hnlc : ∀ q f n, AtDirect P g (R.T.st k.1) q f n → ¬ MacroBounds.LocalCheckOrLabel P g q)
    (rs : ∀ q f n, AtDirect P g (R.T.st k.1) q f n → RunSite P.arch P.prog (movePc (R.T.st k.1) q))
    (sep : ∀ q f n, AtDirect P g (R.T.st k.1) q f n → MachEv.Separated P.arch mabi (movePc (R.T.st k.1) q))
    (tgt : ∀ {pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl f n},
      CallHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
        args cl f n → ∀ ct kr, R.Returns k kr → R.Trav g c k0 (i + 1) (kr, 0) →
      TgtBack P mabi row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ (R.T.st kr) →
      ∀ ts vs, ResTys P ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ ts →
      ts = [.Term] →
      (RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs ∨
        ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧ LocalCheck P g cl.pos.val)) →
      TgtRuns (P.X g) eC (Callee.homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
        (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr))
    (rets : ∀ f, f < P.nfun → (P.X f).f.ret_types.val = [.Term])
    (homes : ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog (R.T.st k.1) r = eC r)
    (opens : ∀ k', R.ATrav k0 (i + 1) k' →
      SlotOpens (P.X g) c (P.cm g k0) (push π i (p.choice i)) i (R.T.st k'.1))
    (hrg : ∀ f, f < P.nfun → (R.T.st k'.1).func = f → (R.T.st k'.1).m.pc = 0 → (R.T.st k'.1).outcome = .running →
      EntryRegions (P.X f) (R.T.st k'.1) ((R.T.st k'.1).m.regs P.arch.spReg) (R.T.st k'.1).proc.ctxAddr)
    (heap : MachEv.Separated P.arch mabi (R.T.st k'.1) ∧ MachEv.OffSeparated mabi P.prog (R.T.st k'.1) ∧
      MachEv.OffInMem P.prog (R.T.st k'.1)) :
    ∃ h σs' evs, h < P.nfun ∧ (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
      (semW P mabi R).SrcPlus σs evs σs' ∧
      (wholeChecked P mabi R (StackR P mabi R row)).Contract (wc (.cut h (P.entry h))) σs' k' := by
  have F := fn g hg
  have hl : i + 1 < p.shape.len := by
    have h1 := hx.2.1
    by_contra h
    exact (lastNoCall_of tr g p hp).1 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
  obtain ⟨pi, ci, ar0, w0, t, y, psT, ps', lits, ar, ar2, st, st2, cur, cur2, step, op, imm, args, cl, f, n, H⟩ :=
    call_here R0 gcG F T tr segs hI hp hx hl hk
  have hf := H.isCall
  obtain ⟨ch, hn⟩ := H.here
  have hpos : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := H.body
    exact h
  have nop : ∀ {o : beamc_core.mach.MachOp}, cl.op = o → o ≠ .CallFunc f n → False := fun h hn =>
    hn (h.symm.trans hf)
  have he : k.2 = R.E k.1 := StepArm.macro_at fn hops hRB hC hE abs hnd htr hg CL stubB
    (fun ci h => CS.fwd ci.val h) trav hop hI ep H.path hn H.call
    (fun _ h => nop h nofun) (fun _ _ h => nop h nofun)
    (fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> exact nop h nofun)
    (fun _ => by
      have I := T.inv ci H.hs
      obtain ⟨c1, hc1, o, -⟩ := I.get _ _ (List.getElem?_eq_getElem (I.lt H.call))
      rw [H.call] at hc1; cases hc1
      have hlen : cl.pA.steps.val = cl.pB.steps.val := by
        have e := cl.eq; rw [hf] at e
        unfold mach_verify.segprod.one_op at e
        dsimp only at e
        obtain ⟨t1, ht1, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        have h1 : f ≠ t1 := by
          intro heq; subst heq
          have hd := H.direct
          have hval : f.val = 4294967291 := by
            unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at ht1
            have : core.num.U32.MAX - 4#u32 = ok 4294967291#u32 := by unfold core.num.U32.MAX; rfl
            exact congrArg UScalar.val (Result.ok_injective (ht1.symm.trans this))
          omega
        rw [ite_eq_right h1] at e
        obtain ⟨t2, ht2, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        have h2 : f ≠ t2 := by
          intro heq; subst heq
          have hd := H.direct
          have hval : f.val = 4294967292 := by
            unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at ht2
            have : core.num.U32.MAX - 3#u32 = ok 4294967292#u32 := by unfold core.num.U32.MAX; rfl
            exact congrArg UScalar.val (Result.ok_injective (ht2.symm.trans this))
          omega
        rw [ite_eq_right h2] at e
        have hbt : ¬ (f >= 4294967040#u32) := by
          intro hge; have := H.direct; change f.val ≥ 4294967040 at hge; omega
        rw [ite_eq_right hbt] at e
        obtain ⟨i2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
        by_cases hge : i2 >= Slice.len (P.W g).sigs
        · rw [ite_eq_left hge] at e
          have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
        · rw [ite_eq_right hge] at e
          obtain ⟨i4, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨np, nr⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨⟨r0, ar1⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          obtain ⟨cf, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
          cases cf with
          | Continue val =>
            obtain ⟨r1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            obtain ⟨cf1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            cases cf1 with
            | Continue val1 =>
              obtain ⟨⟨ws, ar2⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              obtain ⟨⟨roots, ar3⟩, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              obtain ⟨i5, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              obtain ⟨v, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
            | Break res =>
              obtain ⟨r2, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
              have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
          | Break res =>
            obtain ⟨r1, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
            have e' := Result.ok_injective e; simp only [Prod.mk.injEq] at e'; rw [← e'.2.1]
      cases o with
      | stepped _ _ _ _ => rw [hlen] at *; omega
      | inCall lo hb _ _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hb).1
        rw [hlen] at hlt
        omega)
  obtain ⟨d, ab⟩ := absorb_direct hpos H.call hf H.direct
  have at_ : AtDirect P g (R.T.st k.1) cl.pos.val f n := ⟨ci, _, cl, d, H.call, rfl, hf, H.direct, ab⟩
  obtain ⟨e1, e2, -, e4, e5, e6⟩ := Sh g hg
  have hfn : (R.T.st k.1).func = g := hpos.1.trans e6
  -- the source at its call
  obtain ⟨σ1, tr1, b, j, sb, ds, us, tm, t, ps, rts, run, er, pk, md, stop, hpcs, hsb, hins, low, hstep, hcaught,
    safe, hps, hrets, tyd, one, -, reads⟩ := BeamcProofs.CertCheck.CallVals.call_vals R0 gcG H.path.2.1 H.tgt H.hpc H.hs H.iter H.event
      H.body H.facts H.noNew CS.lk CS.lf S.stat (T.inv ci H.hs) (T.noErr ci H.hs) no
      (pre _ _ _ _ _ _ _ H.path.2.1 H.tgt) H.call hf H.direct CS.small S.wf S.heap (by rw [e1]; exact al8)
      (by
        have hs0 := sep _ _ _ at_
        rw [e1]
        exact fun a h1 h2 y hy1 hy2 => hs0.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hs0.1))
  -- the machine is in the callee after the call
  have hfunc : (R.T.st k'.1).func = f.val ∧ (R.T.st k'.1).m.pc = 0 ∧ (R.T.st k'.1).outcome = .running := by
    obtain ⟨cf, pc, hcal, -, -, -⟩ := BeamcProofs.CertCheck.CallVals.call_lower low
    obtain ⟨hf', nt, -, rfl, ec, -, -, -, -⟩ := L.fn f cf pc hcal
    obtain ⟨-, -, ⟨m, -, hk', hin, hsi⟩, -⟩ :=
      StepArm.enter_arm (Stack := StackR P mabi R row) hRB hC hU h0 hz thunk T CL
      hop he (br he) hfn ab (.inl ⟨n, hf⟩) nt hf' ⟨ec.lt, ec.pc0⟩
    have hopi : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some (.CallFunc f n) := by
      have h : opOf P (R.T.st m) = some cl.op := call_opAt cl (by rw [hsi]; exact hfn ▸ T.code) (by rw [hsi]; rfl)
      rw [hf] at h
      exact h
    have e := R.T.step m hin
    rw [← hk'] at e
    have run0 := RowStep.running_of_step e
    obtain ⟨-, m', post, hs'⟩ := call_edge hopi nt e
    rw [hs']
    exact ⟨rfl, post.2.2.2.1, run0⟩
  cases tm with
  | none =>
    obtain ⟨hownF, hstepN⟩ := hstep rfl
    have crest : BeamcProofs.CertCheck.SegprodTrace.Rest (P.W g).p0 cl.pB := ((T.inv ci H.hs).ok _ cl H.call).pb.2
    have hnlc : ¬ LocalCheck P (R.T.st k.1).func cl.pos.val := by
      rw [hfn]; exact OwnCheck.not_localCheck_of_own crest hownF
        (fun _ _ he => by rw [((T.inv ci H.hs).ok _ cl H.call).op, hop] at he; cases he)
    obtain ⟨cf, pc, vs, hcal, -, hread, hex⟩ := BeamcProofs.CertCheck.CallVals.call_run (runtime := (P.X g).runtime)
        (code := (P.X g).code) low (md.trans L.self)
      (fun m n a id cf pc h1 h2 => by rw [e4, e5]; exact L.export_ m n a id cf pc h1 h2)
      (by rw [← hstepN]; exact BeamcProofs.SsaSym.Ext.safeFrom_now safe)
    obtain ⟨hlen, hle, repr⟩ := reads vs hread
    rw [e1, e2] at repr
    obtain ⟨hf', nt, hm, rfl, ec, ea, wf, sig, sigr⟩ := L.fn f cf pc hcal
    rw [hm] at hex
    have res : ResumeOk P mabi R row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val,
        callCont σ1 (ds.val.map (slot (P.X g).entry))⟩ :=
      resume_ok R0 gcG Sh hg F T CS hp hx hl hk (src_call F tr segs hp (by omega) hk) hI run stop hsb hpcs hins H.run hn
        H.call hf H.direct (fun np nr h => by
          rw [tie f np nr rts h hrets, ← tyd.length_eq]
          exact one) (rets0 _ _ _ H.call) homes
        (fun ts h => by
          have e : rts = [.Term] := (Option.some.inj (hrets.symm.trans sigr)).trans (rets f.val hf')
          exact (tyIs_uniq h tyd).trans e)
        (tgt H _) opens
    obtain ⟨σs', evs, h1, h2, h3⟩ :=
      call_arm Sh hRB hC hU h0 hz thunk A.lay A.fc A.ck A.push A.ah A.hoff A.xr hg T CL hop he
      (br he) hfn ab hf nt hf' ec ea wf sig sigr (args0 _ _ _ H.call) hs nr (rs _ f n at_) (sep _ f n at_) hctx
      (ctx_at hpos H.call hri) run er
      (BeamcProofs.CertCheck.TailVals.charge_erase σ1 1) pk
      (fun h => pos_quiet Sh hg S.rows h run pk) hnlc (hstepN.trans hex) safe hps hrets tyd one hlen hle repr
      (by rw [chOf_length]; exact trav) res (hrg _ hf' hfunc.1 hfunc.2.1 hfunc.2.2) heap
    exact ⟨f.val, σs', evs, hf', h1, h2, h3⟩
  | some edge =>
    obtain ⟨hown, -, xt, het⟩ := hcaught edge rfl
    have clean : σ1.frame.handlers = [] := pk.handlers hs.1.2.2.2.2.1.frame
    have hns : FullSsa.execTerm (P.X g).runtime (P.X g).code
        { σ1 with frame := { σ1.frame with handlers := [xt.handler] }, stack := [] } t ≠ .stuck := by
      have hst := BeamcProofs.RouteB.Checker.CallCaught.step_callDirect_caught
        (S.rows b (List.getElem?_eq_some_iff.mp hsb).1) hsb md hpcs hins het low clean
      have hs1 := BeamcProofs.SsaSym.Ext.safeFrom_now safe
      rw [hst] at hs1
      intro h
      rw [h] at hs1
      exact hs1 (by simp [FullSsa.finishCaughtCall])
    obtain ⟨cf, pc, vs, hcal, -, hread, hex⟩ :=
      BeamcProofs.RouteB.Checker.CallCaught.call_run_caught
        (S.rows b (List.getElem?_eq_some_iff.mp hsb).1) hsb md hpcs hins het low clean (md.trans L.self)
        (fun m n a id cf pc h1 h2 => by rw [e4, e5]; exact L.export_ m n a id cf pc h1 h2) hns
    obtain ⟨hlen, hle, repr⟩ := reads vs hread
    rw [e1, e2] at repr
    obtain ⟨hf', nt, hm, rfl, ec, ea, wf, sig, sigr⟩ := L.fn f cf pc hcal
    rw [hm] at hex
    have hsame : ∀ m < i + 1, push π i (p.choice i) m = shiftCh (chOf p (i + 1)) (fun _ => 0) m := by
      intro m hm'
      rw [BeamcProofs.RouteB.Checker.EmptyCall.shiftCh_chOf hm']
      unfold push
      split
      · next h => rw [h]
      · exact (hx.2.2 m (by omega)).symm
    have hln : BeamcProofs.CertCheck.CutWalk.LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) := by
      have nt1 : ¬ AtTail (P.X g) σ1 := by
        rintro ⟨b', sb', hb', pc', -⟩
        have hlt := (List.getElem?_eq_some_iff.mp hins).1
        obtain ⟨rfl, h⟩ := pos_uniq hsb hb' (Nat.le_of_lt hlt) (Nat.le_refl _) (hpcs.symm.trans pc')
        omega
      obtain ⟨σ2, tr2, run2, -, stop2, -, -, h⟩ :=
        call_stops R0 gcG CS F.paths F.acc hp hx hl (src_call F tr segs hp (by omega) hk) hI
          (noArithAt_of T H.run hn H.call (notArith_func hf) (notFunArity_func hf))
      obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
      exact h nt1
    have hres_mem : WCut.resume g c (chOf p (i + 1)) ∈ resumes P := by
      have := BeamcProofs.RouteB.Checker.EmptyCall.mem_resumes hg hp (by omega : i < p.shape.len) (.inl hk)
      rwa [hx.1] at this
    have res : ResumeOk P mabi R row ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val,
        { callCont σ1 (ds.val.map (slot (P.X g).entry)) with callHandler := some xt.handler }⟩ :=
      BeamcProofs.RouteB.Checker.CallCaught.resume_ok_with_exc R0 gcG F CS hp hx hl
        (src_call F tr segs hp (by omega) hk) rfl rfl rfl (by simp [chOf_length]) (fun m hm => (hsame m hm).symm) hres_mem
        (leftNone_congr (by simpa only [chOf_length] using hln) (by simpa only [chOf_length] using fun m hm => (hsame m hm).symm)) homes
        (by
          intro kr hret trav' rest ts vs σs' back safe' tb rt repr'
          have tT : ts = [.Term] := by
            obtain ⟨ds', -, hds, tys⟩ := rt
            obtain rfl : ds.val = ds' := BeamcProofs.CertCheck.CallRet.dests_uniq hds
            have e : rts = [.Term] := (Option.some.inj (hrets.symm.trans sigr)).trans (rets f.val hf')
            exact (tyIs_uniq tys tyd).trans e
          have TG := tgt H _ kr hret (by simpa only [chOf_length] using trav') tb ts vs rt tT (.inl repr')
          obtain ⟨regs, hw, hframe, -⟩ := back
          obtain ⟨ds', one', hds, tys⟩ := rt
          obtain rfl : ds.val = ds' := BeamcProofs.CertCheck.CallRet.dests_uniq hds
          have runsN : BeamcProofs.CertCheck.CallMove.CallRuns (P.X g) eC (Callee.homeCsr P.arch P.prog (R.T.st kr))
              pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr)
              (fun _ σ' => σ' = σs') := by
            refine ⟨noArithAt_of T H.run hn H.call (notArith_func hf) (notFunArity_func hf), TG, fun σ2 tr2 run2 stop2 _ => ⟨σs', rfl, ?_⟩⟩
            obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
            intro pi' ci' ar0' w0' tr' hr' hpc' hs' y' psT' lits' ar' st' cur' step' op' imm' args' ps'' ar2' st2' cur2'
              ht' hi' hte' bar' hbar'
            obtain ⟨fa', vu', fa2'⟩ := facts_next hr' hpc' hs' ht' hi' hte'
            have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running hi'
            have ib' := (hI pi' ci' ar0' w0' tr' hr'.1 hr'.2.1 hr'.2.2.1 (by have := hr'.2.2.2.1; omega)
              (fun j hj => (hr'.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y' psT' lits' ht'
              fa' vu' hy').1
            have I' := T.inv ci' hs'
            have hc' : (P.W g).C ci' y'.2.2.1.step.val = some cl := by
              have hstep' := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht' hr'.2.2.1 hy').resolve_right (by
                obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := ib'
                have := I'.lt hc1
                have := I'.cap
                omega)
              obtain ⟨ch', hn'⟩ := hstep'
              obtain ⟨rfl, e'⟩ := same_step hr' H.run hn' hn
              rw [e']
              exact H.call
            have ct' := (TG pi' ci' ar0' w0' tr' hr' hpc' hs' y' psT' lits' ar' st' cur' step' op' imm' args' ps'' ar2'
              st2' cur2' ht' ib' hi' hte' fa2').1
            have hseen := seen_call hs' I' (T.noErr ci' hs') (CS.fwd _ hs') hi' hte' hc' hf H.direct ct'.pc
            obtain ⟨cret, hcr, onlyR⟩ := call_onlyR I' (T.noErr ci' hs') hc' hf H.direct
              (fun np nr h => by rw [tie f np nr rts h hrets, ← tyd.length_eq]; exact one) (rets0 _ _ _ H.call)
            obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨pf, al⟩, src, -⟩ := ib'
            have gEv : Grow (ar', st') (ar2', st2') := tgt_event_grow (barGrows gcG) hte'
            have faR : Facts ar' := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar', st')) (b := (ar2', st2')) gEv fa2'
            have ba' := (stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi' faR
              (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr'.2.1 hr'.2.2.1 hr'.2.2.2.1 ht' hpc' hs' hi' hte').1
              coh).1
            have hst' : step' = y'.2.2.1.step := by
              obtain ⟨ary, sty, cury, evy, ry⟩ := y'
              simp only at hy'
              subst hy'
              unfold Iter at hi'
              exact (BeamcProofs.CertCheck.CutEndLabel.body_barrier hi' rfl).1
            rw [hseen]
            refine .inl ⟨.inl (BeamcProofs.CertCheck.CallRet.callBack_callDirect (ret := (R.T.st kr).m.regs P.arch.retReg)
              hsb hpcs hins one' tys hw hframe (by rw [e4, e5]; exact safe') (by rw [e1, e2]; exact repr') ?_ (.inr tT)),
              fun r hr => BeamcProofs.CertCheck.RetWord.result_held hs' hpc' ht' hi' hte' fa2' ba'
                (fun stp h => (onlyR stp (by rwa [hst'] at h)).noMem) hbar' (by rw [hr]; simp)⟩
            refine BeamcProofs.CertCheck.CallRet.call_held R0 gcG hr'.2.2.1 ht' hpc' hs' (CS.fwd _ hs') hi' hte' fa2' ba'
              (pendFree_stop R0 hi' coh.1 pf) (cret := cret) (fun stp h => onlyR stp (by rwa [hst'] at h)) (by rw [hcr]; rfl) hbar' (by
                refine BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 gcG hr'.2.2.1 hr'.2.1 ht' hpc' hs' (CS.fwd _ hs')
                  hi' hte' fa2' ?_
                intro ⟨hopB, _⟩
                have hlt_stp := I'.lt hc'
                have ha : (P.X g).segs.val[ci'.val].steps.val[y'.2.2.1.step.val]? =
                    some ((P.X g).segs.val[ci'.val].steps.val[y'.2.2.1.step.val]'hlt_stp) :=
                  List.getElem?_eq_getElem hlt_stp
                obtain ⟨imm', args', ro', hk'⟩ := BeamcProofs.RouteB.Checker.CallResume.call_op_ne_prim I' (T.noErr ci' hs') hc' hf H.direct ha
                have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi' (by rwa [hst']) hk'
                rw [← eop] at hopB
                have : mach_verify.segprod.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_PRIM := by
                  unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM
                  decide
                exact this hopB)
          obtain ⟨_, _, _, -, -, -, rfl, -, -, inv⟩ :=
            BeamcProofs.CertCheck.CallMove.inv_call R0 gcG gcG.2 CS F.link F.lits F.paths F.acc hp hx hl
              (src_call F tr segs hp (by omega) hk) hI runsN (opens (kr, 0) (by simpa only [chOf_length] using trav'.1))
          exact BeamcProofs.CertCheck.CutChecked.inv_congr (by simpa only [chOf_length] using inv)
            (fun j hj => (hsame j (by simpa only [chOf_length] using hj)).symm))
        hI (fun kr hret trav' => opens (kr, 0) trav'.1)
        (by
          intro xh hxh kr hret trav' rest e pr hback safe' hpc' hnv hexc hnil
          have hrt' : ResTys P ⟨g, c, chOf p (i + 1), eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val,
              { callCont σ1 (ds.val.map (slot (P.X g).entry)) with callHandler := some xt.handler }⟩ rts :=
            ⟨ds.val, one, rfl, tyd⟩
          have eT : rts = [.Term] := (Option.some.inj (hrets.symm.trans sigr)).trans (rets f.val hf')
          have TG := tgt H _ kr hret trav' hback rts [] hrt' eT (.inr ⟨hnv,
            OwnCheck.localCheck_of_own (((T.inv ci H.hs).ok _ cl H.call).pb.2) hown⟩)
          refine ⟨noArithAt_of T H.run hn H.call (notArith_func hf) (notFunArity_func hf), TG, fun σ2 tr2 run2 stop2 _ => ⟨_, rfl, ?_⟩⟩
          obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
          intro pi' ci' ar0' w0' tr' hr' hpc'' hs' y' psT' lits' ar' st' cur' step' op' imm' args' ps'' ar2' st2' cur2'
            ht' hi' hte' bar' hbar'
          obtain ⟨fa', vu', fa2'⟩ := facts_next hr' hpc'' hs' ht' hi' hte'
          have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running hi'
          have ib' := (hI pi' ci' ar0' w0' tr' hr'.1 hr'.2.1 hr'.2.2.1 (by have := hr'.2.2.2.1; omega)
            (fun j hj => (hr'.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y' psT' lits' ht'
            fa' vu' hy').1
          have I' := T.inv ci' hs'
          have hc' : (P.W g).C ci' y'.2.2.1.step.val = some cl := by
            have hstep' := (BeamcProofs.RouteB.Checker.EmptyMoved.step_of_trace ht' hr'.2.2.1 hy').resolve_right (by
              obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := ib'
              have := I'.lt hc1
              have := I'.cap
              omega)
            obtain ⟨ch', hn'⟩ := hstep'
            obtain ⟨rfl, e'⟩ := same_step hr' H.run hn' hn
            rw [e']
            exact H.call
          have ct' := (TG pi' ci' ar0' w0' tr' hr' hpc'' hs' y' psT' lits' ar' st' cur' step' op' imm' args' ps'' ar2'
            st2' cur2' ht' ib' hi' hte' fa2').1
          have hseen := seen_call hs' I' (T.noErr ci' hs') (CS.fwd _ hs') hi' hte' hc' hf H.direct ct'.pc
          obtain ⟨cret, hcr, onlyR⟩ := call_onlyR I' (T.noErr ci' hs') hc' hf H.direct
            (fun np nr h => by rw [tie f np nr rts h hrets, ← tyd.length_eq]; exact one) (rets0 _ _ _ H.call)
          obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨pf, al⟩, src, -⟩ := ib'
          have gEv : Grow (ar', st') (ar2', st2') := tgt_event_grow (barGrows gcG) hte'
          have faR : Facts ar' := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar', st')) (b := (ar2', st2')) gEv fa2'
          have ba' := (stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi' faR
            (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr'.2.1 hr'.2.2.1 hr'.2.2.2.1 ht' hpc'' hs' hi' hte').1
            coh).1
          have hst' : step' = y'.2.2.1.step := by
            obtain ⟨ary, sty, cury, evy, ry⟩ := y'
            simp only at hy'
            subst hy'
            unfold Iter at hi'
            exact (BeamcProofs.CertCheck.CutEndLabel.body_barrier hi' rfl).1
          rw [hseen]
          refine .inl ⟨.inr ⟨.inr ⟨b, j, sb, ds, f, us, edge, xt, hsb, hins, hpcs, het, md, ?_, rfl, by rw [e4, e5]; exact safe'⟩, ?_⟩,
            fun r hr => BeamcProofs.CertCheck.RetWord.result_held hs' hpc'' ht' hi' hte' fa2' ba'
              (fun stp h => (onlyR stp (by rwa [hst'] at h)).noMem) hbar' (by rw [hr]; simp)⟩
          · obtain ⟨_, _, hxt_pc⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget_in_func het
            have hx_eq : xh = xt.handler := by simp at hxh; exact hxh.symm
            rw [hx_eq]
            exact hxt_pc
          · refine fun r hr q hq => (BeamcProofs.CertCheck.CallRet.call_held R0 gcG hr'.2.2.1 ht' hpc'' hs' (CS.fwd _ hs') hi' hte' fa2' ba'
              (pendFree_stop R0 hi' coh.1 pf) (cret := cret) (fun stp h => onlyR stp (by rwa [hst'] at h))
              (by rw [hcr]; rfl) hbar' (by
                refine BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 gcG hr'.2.2.1 hr'.2.1 ht' hpc'' hs' (CS.fwd _ hs')
                  hi' hte' fa2' ?_
                intro ⟨hopB, _⟩
                have hlt_stp := I'.lt hc'
                have ha : (P.X g).segs.val[ci'.val].steps.val[y'.2.2.1.step.val]? =
                    some ((P.X g).segs.val[ci'.val].steps.val[y'.2.2.1.step.val]'hlt_stp) :=
                  List.getElem?_eq_getElem hlt_stp
                obtain ⟨imm', args', ro', hk'⟩ := BeamcProofs.RouteB.Checker.CallResume.call_op_ne_prim I' (T.noErr ci' hs') hc' hf H.direct ha
                have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi' (by rwa [hst']) hk'
                rw [← eop] at hopB
                have : mach_verify.segprod.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_PRIM := by
                  unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM
                  decide
                exact this hopB) r hr q hq).trans hnv)
    have crest : BeamcProofs.CertCheck.SegprodTrace.Rest (P.W g).p0 cl.pB := ((T.inv ci H.hs).ok _ cl H.call).pb.2
    obtain ⟨σs', evs, h1, h2, h3⟩ :=
      call_arm_handler Sh hRB hC hU h0 hz thunk A.lay A.fc A.ck A.push A.ah A.hoff A.xr hg T CL hop he
      (br he) hfn ab hf nt hf' ec ea wf sig sigr (args0 _ _ _ H.call) hs nr (rs _ f n at_) (sep _ f n at_) hctx
      (ctx_at hpos H.call hri) run er
      (BeamcProofs.CertCheck.TailVals.charge_erase σ1 1) pk
      (fun h => pos_quiet Sh hg S.rows h run pk) crest hown S.rows het (show σ1.frame.point.modAtom = _ from md) hex safe
      hps hrets tyd one hlen hle repr
      (by rw [chOf_length]; exact trav) res (hrg _ hf' hfunc.1 hfunc.2.1 hfunc.2.2) heap
    exact ⟨f.val, σs', evs, hf', h1, h2, h3⟩

end BeamcProofs.RouteB.Checker.CallClause
