import BeamcProofs.CertCheck.CmpOperands
import BeamcProofs.CertCheck.EventZones
import BeamcProofs.CertCheck.PairedStep
import BeamcProofs.RouteB.Checker.GuardPreRun

/-!
# A runtime comparison's row has its domain (GUARD-PRE's `termCmp`, TERMCMP-OPERAND-WORDS; P1)

`GuardPreRun.RtPre` at `CallRt BifCmp`: where a followed run calls the comparison, C arguments 1 and 2 represent terms.

* the machine is at the walk's current call (`current_rt`), whose step is a `B_BIFCMP` barrier;
* the walk accepted that step (`cmp_next`), so `cmp_operands_ok` holds of its resolved arguments;
* `CmpOperands.operands_repr` reads the machine's words from them.
-/

namespace BeamcProofs.RouteB.Checker.CmpOperandsRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (armRun_next kind_of_step)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBody here_followed)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.StoreRun (opAt_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (heapView)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

section Walk
variable {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize} {σt : MachEv.State World} {y : WState}

/-- **At a `CallRt` the machine is at the walk's current call**, and is read as it is (`GuardPreRun.current_call` for
the runtime symbols). A tail resolver's call (`ApplyMfa`'s) is at its first step. -/
theorem current_rt (h : TgtPc X W pin ci σt y) {sym : beamc_core.mach.RtSym} {k : U32}
    (hop : X.prog.opAt σt.func σt.m.pc = some (.CallRt sym k)) :
    ∃ (hs : ci.val < X.segs.val.length) (c : Call W.mf W.sigs W.atoms),
      BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci) ∧
      W.C ci y.2.2.1.step.val = some c ∧ c.op = .CallRt sym k ∧ σt.m.pc = c.pos.val ∧
      (TailRes W c → y.2.2.1.step.val = c.pB.steps.val.length) ∧ seen X W ci σt y = σt ∧
      σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧ σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
  obtain ⟨hf, hs, c, d, hfn, hI, hc, ha, hctx, hsp, -⟩ := h
  have hfn' : X.prog.funcs[σt.func]? = some W.mf.ops.val := by rw [hf]; exact hfn
  have hop' : W.mf.ops.val[σt.m.pc]? = some (.CallRt sym k) := by rw [← opAt_of hfn']; exact hop
  have at_op : ∀ c' : Call W.mf W.sigs W.atoms, σt.m.pc = c'.pos.val → c'.op = .CallRt sym k := fun c' hp => by
    have e := c'.atOp
    rw [← hp, hop'] at e
    exact (Option.some.inj e).symm
  rcases ha with ⟨ha, tl, -⟩ | tl | ed
  · generalize hx : (σt.m.pc, d) = x at ha
    cases ha with
    | refl =>
      have hcop := at_op c (congrArg Prod.fst hx)
      have hd : d = c.sp := congrArg Prod.snd hx
      subst hd
      refine ⟨hs, c, hI, hc, hcop, congrArg Prod.fst hx, tl, if_neg ?_, hctx, hsp⟩
      rintro ⟨c2, hc2, t, lt⟩
      rw [hc] at hc2
      cases hc2
      have := tl t
      omega
    | goto ca hx' hr np lp rest =>
      exfalso
      have e := at_op ca (congrArg Prod.fst (hx.trans hx'.symm))
      rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases e.symm.trans h
  · exfalso
    rcases MidState.tailAt_op hfn' tl with ⟨n, h⟩ | ⟨r, h⟩ <;> cases hop.symm.trans h
  · exfalso
    obtain ⟨-, -, cond, l, l', -, -, hpc⟩ := ed
    rcases (hI.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
    · have lt := (List.getElem?_eq_some_iff.mp hop').1
      have le : W.mf.ops.val.length ≤ Usize.max := W.mf.ops.property
      rw [hpc, h, HeapStepRun.nopos_val] at lt
      omega
    · rw [← hpc, hop'] at h
      cases h

variable {pi : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {tr : List (Nat × Nat)} {i : Nat}

/-- **At a `B_BIFCMP` step the walk of an accepted path accepts the comparison**: it resolves the barrier's arguments
into `A0`, the operand check passes, and the walk stops there with a `Gc` event. -/
theorem cmp_next (R0 : Reads) (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (hsg : ci.val < X.segs.val.length)
    (small : y.2.2.1.step.val ≠ opt_verify.seg.NONE.val) {a : SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {imm : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm xs ro) :
    ∃ out A0 S0, certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (out, A0, S0) ∧
      certcheck_mach.cmp_operands_ok A0 S0 (alloc.vec.Vec.deref out) = ok true ∧ Facts A0 ∧
      BeamcProofs.RouteB.Cut.Word.LitsIn X.linked A0 ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena A0) ∧
      ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
        (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (k : U32),
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, .Gc k, false) := by
  obtain ⟨hpc, hsg', r⟩ := id ct
  obtain ⟨ch, hn⟩ := (step_of_trace ht ct hr).resolve_right small
  have hlt : i + 1 < tr.length := armRun_next r i _ ch a hn ha ⟨_, _, _, _, hk⟩
  obtain ⟨y', ps1, lits1, ht', hr', fa', -, -, li⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_factsL hA ct (i + 1) hlt
  obtain ⟨x0, ps0, q0, q1, q2, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc ht.2.1 hsg ht ht'
  have inv : ∀ {z : WState}, Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y z →
      (z.2.2.2.2 = false → ∀ k, z.2.2.2.1 ≠ certcheck_mach.Ev.Bad k) →
      ∃ out A0 S0 S, certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (out, A0, S0) ∧
        certcheck_mach.cmp_operands_ok A0 S0 (alloc.vec.Vec.deref out) = ok true ∧
        certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref a.writes) = ok (true, z.1, S) ∧
        z.2.2.2.2 = false ∧ ∃ k, z.2.2.2.1 = .Gc k := by
    intro z hi nb
    obtain ⟨ary, sty, cury, evy, ry⟩ := y
    obtain ⟨arz, stz, curz, evz, rz⟩ := z
    simp only at hr ha nb ⊢
    subst hr
    unfold Iter at hi
    obtain ⟨out, A0, S0, S, h1, h2, h3, h4⟩ := BeamcProofs.CertCheck.BifCmpEff.bifcmp_inv_ops hi ha hk nb
    obtain ⟨_, _, _, _, _, -, -, -, -, h5⟩ := BeamcProofs.CertCheck.EventZones.bifcmp_shape _ _ a hi ha hk nb
    exact ⟨out, A0, S0, S, h1, h2, h3, h4, _, h5.2⟩
  rcases WalkRun.succ_inv h0 w' with
      ⟨z, hz, hit⟩ | ⟨z, ar, st, cur, ev, q, qz, hz, hit, ar2, st2, st3, cur2, hte, -, rfl⟩
  · obtain ⟨rfl, -, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hr
      (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
    obtain ⟨_, _, _, _, -, -, -, hf, -⟩ := inv hit (fun e => by rw [hr'] at e; cases e)
    rw [hr'] at hf
    cases hf
  · obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w hz hr
      (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
    obtain ⟨out, A0, S0, S, hres, hok, hw, -, k, hk'⟩ := inv hit
      (fun _ => nobad_of_event ct ht hpc hsg hit hte)
    obtain rfl : ev = .Gc k := hk'
    have gEv : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
      tgt_event_grow (barGrows CutStepGlue.gcGrows) hte
    have fz : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa'
    have gw := BeamcProofs.CertCheck.Walk.applyWrites_grows R0 hw
    have fa : Facts A0 := BeamcProofs.CertCheck.Walk.facts_back' (a := (A0, S0)) (b := (ar, S)) gw fz
    have ss := BeamcProofs.CertCheck.CovIter.sstep_resolveAll R0 hres
    have nn := (BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hA ct hlt ht hpc hsg hit hte).1
    have lin : BeamcProofs.RouteB.Cut.Word.LitsIn X.linked A0 := .of_prefix gw.1 (.of_prefix (T' := ar2) gEv.1 li)
    exact ⟨out, A0, S0, hres, hok, fa, lin,
      (nn.split (BeamcProofs.CertCheck.Coh.wArena_prefix ss.1.1.1) (BeamcProofs.CertCheck.Coh.wArena_prefix gw.1)).1,
      hpc, ar, st, cur, k, hit⟩

end Walk

section Machine
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **At a runtime comparison C arguments 1 and 2 represent values**, where the walk's invariant holds. -/
theorem cmp_vals (F : FnFacts P g) (S : FnStat P mabi sigs g) (arch : (P.X g).arch = P.arch) (h : AtBody P g s)
    {k : U32} (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .BifCmp k)) :
    ∀ j, j < 2 → ∃ v, FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m (1 + j)) v := by
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, -, -, hseen, rc, rs⟩ :=
    current_rt (sym := .BifCmp) (k := k) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨o, hro⟩ : ∃ o, c.r = .Ok o := by
    rcases EventTgt.rt_answer hc (S.table.noErr ci hs) (.inl ⟨.BifCmp, k, hcop, by nofun⟩) with ⟨kind, ws, h⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have e := c.eq
  rw [hro, hcop] at e
  obtain ⟨v, args, ro, ws, rfl, hp, regs⟩ := BeamcProofs.CertCheck.CmpOperands.bifcmp_args e
  obtain ⟨hk, gF, -⟩ := kind_of_step I hc ha hro (by rw [hp])
  obtain ⟨out, A0, S0, hres, hok, fa, lin, nnv, hpc, _, _, _, _, hi⟩ :=
    cmp_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha hk
  have hri := S.args ci _ c hc
  intro j hj
  obtain ⟨_, r, _, _, hrj, -⟩ := regs j hj
  have key := BeamcProofs.CertCheck.CmpOperands.operands_repr (Reads.ofState s.m) CutStepGlue.gcGrows S.call.lk
    S.call.lf hA ht hr hpc hs hi hb hseen hres hok fa lin nnv S.room (S.grow i pi ci ar0 w0 y psT lits hA ht) rc rs
    (r := fun j => (c.pB.ri.args.val[1 + j]?).getD 0#u8)
    (fun j hj => by
      obtain ⟨hl, r, a, b, h1, h2, h3⟩ := regs j hj
      exact ⟨hl, a, b, by rw [h1]; exact h2, BeamcProofs.CertCheck.LiveWalk.grows_trans h3 gF⟩) j hj
  rw [arch, F.prog, hrj] at key
  have hr' : P.arch.cArgs[1 + j]? = some r.val := by rw [← hri, List.getElem?_map, hrj]; rfl
  unfold MachEv.Arch.arg
  rw [hr']
  exact key

end Machine

/-- **GUARD-PRE at `CallRt BifCmp`** (`GuardPreRun.RtPre` for that symbol): at every runtime
comparison of a followed run the row's domain holds: both operands are terms. Used by `RtOps.rtPre_of`. -/
theorem rtPre_bifCmp {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
    {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .BifCmp)) :
    (P.tbl.row (.rt .BifCmp)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .BifCmp k) := by
    have h := hc
    unfold MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym k e
      cases h
      exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = n := by omega
      exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  have nH : ¬ InHandler P τ.st n := fun ⟨j, h1, h2, hres, z⟩ => by
    rw [(MacroWindow.handler_state S.prod hin h1 (by omega : n < j + 9) hres z).2.1] at hc
    cases hc
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW nH with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  have key := cmp_vals (S.facts g body.1) (S.fn g body.1) (S.shared g body.1).1 body hop
  rw [x86] at key
  obtain ⟨va, ha⟩ := key 0 (by decide)
  obtain ⟨vb, hb⟩ := key 1 (by decide)
  obtain ⟨_, _, _, tbl⟩ := S.tbl
  rw [tbl]
  exact ⟨va, vb, ha, hb⟩

end BeamcProofs.RouteB.Checker.CmpOperandsRun
