import BeamcProofs.CertCheck.BifRaise
import BeamcProofs.CertCheck.CallStops
import BeamcProofs.CertCheck.NoFresh
import BeamcProofs.CertCheck.SameRequest
import BeamcProofs.CertCheck.WorldAheadRow
import BeamcProofs.RouteB.Checker.BarTgtRun
import BeamcProofs.RouteB.Checker.BifRaise
import BeamcProofs.RouteB.Checker.CallChecks
import BeamcProofs.RouteB.Checker.GuardPreRun
import BeamcProofs.RouteB.Checker.OwnCheck
import BeamcProofs.RouteB.Checker.Pending
import BeamcProofs.RouteB.Checker.RunSites
import BeamcProofs.RouteB.Checker.StackRun
import BeamcProofs.RouteB.Checker.StayRunsOf

/-!
# What a direct builtin call did, on the run (`StepFacts.out`; WHOLE-STEP, SAME-REQUEST, SRC-RET; LV)

At a `.rtcall` step whose call is the direct builtin thunk the machine's row makes one builtin call, and the source,
some signal fetches behind, makes the same one at its row (`direct_pair`: the paired barrier's key and argument words).

* The builtin returned: the source lands at its next row or, at a tail BIF, owes its return
  (`BifReturn.callBif_both_any` / `tailBif_both`); the target's half is `BarTgtRun.barTgt_run`, the stack relation
  `stack_after`.
* It raised and the code checks the call itself (`own_check`, U1): the source leaves by the row's exception edge
  (`callBif_both_threw`), the machine goes on at the next op; the rest as for a call that returned (`runs_raised`).
* It raised and the exception leaves the frame: `BifSite`, the source's raise by `BifRaise.raised_from`, and what the
  unwinding carries from there (`UnwStacked`) by `unwStacked_here`.

`out_direct` is `RtcallClause.RtOut` there; `StepsOwed.steps_owed` takes it as `StepFacts.out`. `thunk_of_call`: a
`CallFunc` at a `.rtcall` step calls the direct builtin thunk or the packed resolver.

Named premises: `BifLink` (the link's builtin table and the runtime's clauses), `GuardPreRun.BifKeys` (BIF-KEY) and
`callers` (EXC-UNWIND-MULTI, `CallersRun.callers_run`).
-/

namespace BeamcProofs.RouteB.Checker.RtOutRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifReturn (BifBack BifThrew callBif_both_any callBif_both_any_sync callBif_both_threw
  callBif_both_threw_sync callRaised_callBif tailBif_both tailBif_both_sync)
open BeamcProofs.CertCheck.BifVals (BifRow bif_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CallVals (funcOp_at)
open BeamcProofs.CertCheck.CaughtPos (CaughtPos Gains Held)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called)
open BeamcProofs.CertCheck.Walk (Facts Grow)
open BeamcProofs.CertCheck.WorldAhead (Ahead MboxRepr argsRepr_functional callerMod_eq effect_of_call sync_state_of_ahead)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barHere_of_run barTgt_run barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (NotArith facts_next noArithAt_of notArith_func same_step seen_func)
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr)
open BeamcProofs.RouteB.Checker.CalleeRun (SiteOk)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.RaiseLand (StackLand)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.GuardPreRun (BifKeys arg1_run iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OwnCheck
open BeamcProofs.RouteB.Checker.RaiseFrom (RaisesFrom)
open BeamcProofs.RouteB.Checker.RtcallArm (Answered AnsweredSync CallRunsSync src_rtcall)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter iter_running)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr heapView)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **The admitted builtins of the linked program** (named premises, of the link and the runtime): the program's atom
names are the link's (`atoms`); an admitted builtin is no module of the image (`exports`, `Top/LiftBifTable`) and none
the interpreter applies (`notApply`); its answer does not depend on the messages the machine has fetched and the source has not
(`apart`, FETCH-APART, of the process `pid` that makes the calls only: the registered clause
R-RT-FETCH-APART of TCB-ORACLE, neither more nor less); and after its call, unless the
code checks the exception itself (`LocalCheck`), the code has a propagation block whose
check is against the non-value (`code`, RAISE-PROP-CODE, `CutPropCode.bif_code`); after a packed resolver's one whose
check is against `0`, folded, and which loads the non-value (`res`, `CutPropCode.resolver_code`); and `beamc_xret` is no
null address (`xret0`), which a resolver whose builtin raised returns. -/
structure BifLink (P : WProg World) (names : List String) (pid : EntityId) : Prop where
  atoms : ∀ n, P.prog.atomName n = names.getD n ""
  exports : ∀ m f a, F0Builtin (P.prog.atomName m) (P.prog.atomName f) a → P.code.exports m f a = .builtin
  notApply : ∀ m f a, F0Builtin (P.prog.atomName m) (P.prog.atomName f) a → P.runtime.isApply m f a = false
  apart : P.runtime.F0FetchApart pid names
  code : ∀ g pc (f n : U32), P.prog.opAt g pc = some (.CallFunc f n) → P.tbl.thunkOf f.val = some .bifDirect →
    ¬ LocalCheck P g pc → ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧
      P.prog.funcs[g]? = some ops ∧
      PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (pc + 1) ∧ (∀ l, ops[pc + 1]? ≠ some (.Jcc .Eq l)) ∧
      ∀ a imm, ops[pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue
  res : ∀ g pc (f n : U32), P.prog.opAt g pc = some (.CallFunc f n) → P.tbl.thunkOf f.val = some .applyMfaPacked →
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧ P.prog.funcs[g]? = some ops ∧
      PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (pc + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0
  xret0 : P.prog.xret ≠ 0

/-- **Explicit `Runtime.Sync` clause for `f0SyncOnly` calls** (`Wall 1 A2`), parameterized by
an explicit `drainPrefix` relation (never wrapped in `∃ drainPrefix`). -/
structure BifSync (P : WProg World) (names : List String) (pid : EntityId)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) : Prop where
  sync : P.runtime.Sync pid (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a) drainPrefix

/-- Widening a `u32` loses nothing. -/
theorem cast64_inj {a b : U32} (h : (UScalar.cast .U64 a : U64) = UScalar.cast .U64 b) : a = b := by
  have e : ∀ x : U32, (UScalar.cast .U64 x : U64).val = x.val := fun x =>
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  exact UScalar.eq_of_val_eq ((e a).symm.trans ((congrArg UScalar.val h).trans (e b)))

/-! ## The walk at the call -/

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}

/-- **A `CallFunc` at a `.rtcall` step calls the direct builtin thunk or the packed resolver.** -/
theorem thunk_of_call (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin σt ci y cl) {f n : U32}
    (hcop : cl.op = .CallFunc f n) :
    mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f ∨ mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
  have T := (S.fn g hg).table
  obtain ⟨hs, a, b, imm, args, roots, ha, hk, hb, -⟩ := A.bar
  have I := T.inv ci hs
  have ne := T.noErr ci hs
  rcases Nat.lt_or_ge f.val 4294967040 with lt | big
  · exfalso
    obtain ⟨_, _, _, _, _, _, hk', -⟩ := BarTgtRun.direct_step I ne A.call hcop lt ha (G.chk ci hs)
    rw [hk] at hk'
    cases hk'
    exact hb rfl
  rcases EventTgt.rt_answer A.call ne (.inr (.inr ⟨f, n, hcop⟩)) with ⟨kind, ws, hr⟩ | ⟨-, ho⟩
  swap
  · rw [hcop] at ho
    exact .inr ho.callFunc
  have e := cl.eq
  rw [hr, hcop] at e
  obtain ⟨t1, ht1⟩ : ∃ t, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok t := by
    have h := e
    unfold mach_verify.segprod.one_op at h
    dsimp only at h
    obtain ⟨t, ht, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact ⟨t, ht⟩
  by_cases n1 : f = t1
  · exact .inl (n1 ▸ ht1)
  obtain ⟨t2, ht2⟩ : ∃ t, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t := by
    have h := e
    unfold mach_verify.segprod.one_op at h
    dsimp only at h
    obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [ht1] at ht
    cases Result.ok_injective ht
    rw [if_neg n1] at h
    obtain ⟨t, ht, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact ⟨t, ht⟩
  by_cases n2 : f = t2
  · exact .inr (n2 ▸ ht2)
  · exact (OpenTgtOf.one_op_native_absurd ht1 ht2 n1 n2 big e).elim

/-- **The walk at a runtime call**, with the event the checker accepted there. -/
theorem bar_here (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (hp : p ∈ P.paths g) (hx : Extends p c π i)
    (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    {ci : Usize} {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin σt ci y cl)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch)) :
    ∃ pi ci' ar0 w0 t y' psT ps' lits ar ar2 st st2 cur cur2 step op imm args,
      BarHere P g c k0 π i p eC pin σs σt pi ci' ar0 w0 t y' psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl := by
  have F := S.facts g hg
  have T := (S.fn g hg).table
  obtain ⟨pi0, ar00, w00, t0, ch0, ra, hn0⟩ := ra
  have hsrc := src_rtcall F S.trace (S.fn g hg).segs hp (Nat.lt_of_succ_lt hl) hk
  obtain ⟨pi, ci', ar0, w0, t, hr, hpc, hs, y', psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht,
    hb, hi, hte, fa2⟩ := listed_barrier F.paths F.acc hp hx hl hsrc hI
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have I := T.inv ci' hs
  obtain ⟨ch, hn⟩ := (step_of_trace ht hr.2.2.1 hy).resolve_right (by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := id hb
    have := I.lt hc1
    have := I.cap
    omega)
  obtain ⟨e1, e2⟩ := same_step hr ra hn hn0
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows CutStepGlue.gcGrows) hte
  have nn := BeamcProofs.CertCheck.NoNewValue.event_noNew (Reads.ofState σt.m) hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi
    hte
  exact ⟨pi, ci', ar0, w0, t, y', psT, ps', lits, ar, ar2, st, st2, cur, cur2, step, op, imm, args,
    hr, ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega,
      fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])⟩,
    hpc, hs, ht, hb, hi, hte, BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2, nn.1,
    fa2, nn.2, ⟨ch, hn⟩, by rw [e1, e2]; exact A.call⟩

variable {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **Both sides at a direct builtin call** (SAME-REQUEST): the barrier's step, the source's row, that its result is a
term, and that the machine's row makes the source's request on words that represent its arguments. `key1`: argument 1 is
the constant the producer read (`GuardPreRun.arg1_run`). `own`: the producer's flag, that the code checks the call
itself, is the row's exception edge. -/
theorem direct_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g) (BK : BifKeys P)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {f n : U32} (hop : cl.op = .CallFunc f n) (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f)
    (np : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (key1 : ∀ (a1 : U8) (k : U64), cl.pB.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some k) → P.arch.arg σt.m 1 = k.bv) :
    ∃ (a : SymStep) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (m fn : U32) (nr : U8) (vs : List FullVal) (own : Bool),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a mach_verify.segprod.B_CALL_BIF imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      mach_verify.segprod.own_check cl.pB (P.W g).mf cl.pos = ok own ∧ BifRow (P.X g) σ1 m fn vs own ∧
      (own = true → ResNamed ar psT ps' step) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      P.prog.bifOfKey (P.arch.arg σt.m 1).toNat = some (m.val, fn.val, nr.val) ∧
      F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range nr.val).map fun j => P.arch.arg σt.m (2 + j)) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id H.body
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨o, a1, k, m, fn, nr, imm0, xs, ro, ar1, h1, h2, h3, h4, -, hl, bargs, gr, hk, ⟨own, hown, himm⟩, gA, arc,
    hcc, hcr⟩ :=
    GuardPreRun.direct_step I ne H.call hf hop ha
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args H.iter ha hk
  obtain ⟨seenA, rc, rs⟩ := funcOp_at tpc H.call hop np
  have hlen : args.val.length = nr.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hl
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  obtain ⟨hctx, -⟩ : pin.ctx = σt.proc.ctxAddr ∧ True := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    exact ⟨h, trivial⟩
  obtain ⟨σ1, tr1, m', fn', vs, own', run, -, -, md, stop, safe, him, bifRow, named, resTy, repr⟩ :=
    bif_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event hopE H.body seenA H.facts H.noNew
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn (argWord := fun j => P.arch.arg σt.m (2 + j))
      (fun coh e1 e2 => BeamcProofs.CertCheck.SameArgs.bifDirect_words (by rw [deref_val]; exact bargs)
        (F.args ci _ cl H.call) hres nn H.facts.1 (gr.1.trans pre)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  -- the site's builtin is admitted by name: the producer's check
  have adm : F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := by
    obtain ⟨a1', k', m1, f1, n1, h1', h2', h3', hadm⟩ := BeamcProofs.RouteB.E2.call_bif_direct_admitted h1
    obtain rfl : a1' = a1 := Option.some.inj (h1'.symm.trans h2)
    obtain rfl : k' = k := Option.some.inj (Result.ok_injective (h2'.symm.trans h3))
    have e := Result.ok_injective (h3'.symm.trans h4)
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at e
    obtain ⟨em, ef, en⟩ := e
    rw [em, ef, en] at hadm
    have h := BeamcProofs.RouteB.E2.AdmittedF0.f0Builtin_of_check (BK.atoms _ hg)
      (BeamcProofs.RouteB.E2.admitted_builtin_ok hadm)
    rwa [show (UScalar.cast .U32 nr : U32).val = nr.val from
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at h
  have e := him.symm.trans (hii.trans himm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  have em : m' = m := cast64_inj e.1
  have ef : fn' = fn := cast64_inj e.2.1
  have eo : own' = own := by
    have h := e.2.2
    revert h
    clear * -
    cases own' <;> cases own <;> simp
  rw [em, ef, eo] at bifRow
  rw [eo] at named
  rw [hlen, eA, eP] at repr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  refine ⟨a, imm0, xs, ro, σ1, tr1, m, fn, nr, vs, own, ha, ⟨hk, BeamcProofs.CertCheck.BarrierRow.collects_bif,
    .inl (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_PRIM; decide),
    ⟨cl.pB, _, ar1, arc, cl.arA, rfl, hcc, hcr, gA⟩,
    noNone, UScalar.cast .U32 cl.pB.ri.cret, ?_, BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc⟩, run, stop,
    md, safe, hown, bifRow, named, resTy (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1, ?_, adm, repr⟩
  · refine (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans ?_
    rw [(I.lp _ _ H.call).2.ri]
    exact S.prod.cret g
  · rw [key1 a1 k h2 h3]
    exact BK.key g hg h1 h2 h3 h4

/-- **After the call a register that holds its result holds the returned word** `ret`: `R'`, what the walk reads after
the call. -/
theorem held_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {a : SymStep} (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32}
    {imm0 : alloc.vec.Vec U64} {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro) {R' : Reads} {ret : BitVec 64}
    (hret : R'.reg P.arch.retReg = ret) {bar : certcheck_mach.path_check.Bar}
    (hbar : ps'.bars.val[psT.bars.val.length]? = some bar)
    (notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) :
    ∀ r, bar.results.val = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret := by
  have F := S.fn g hg
  have hs := H.hs
  obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨pf, al⟩, -⟩ := id H.body
  have ba := (stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew
    coh).1
  obtain ⟨cret, hcr, onlyR⟩ := BS.onlyRets
  obtain ⟨hst, -⟩ := barrier_at H.iter
  refine BeamcProofs.CertCheck.CallRet.call_held R0 CutStepGlue.gcGrows H.path.2.2.1 H.tgt H.hpc hs (F.fwd ci hs) H.iter
    H.event H.facts2 ba (pendFree_stop R0 H.iter coh.1 pf) (cret := cret) (fun stp h => ?_) ?_ hbar
    (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 CutStepGlue.gcGrows H.path.2.2.1 H.path.2.1 H.tgt
      H.hpc hs (F.fwd ci hs) H.iter H.event H.facts2 notMap)
  · rw [hst] at h
    cases Option.some.inj (ha.symm.trans h)
    exact onlyR
  · rw [hcr]
    exact hret

/-- `held_core` after a direct builtin call, which the walk reads as it is. -/
theorem held_here (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {f n : U32} (hop : cl.op = .CallFunc f n) (np : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro) {σt' : MachEv.State World}
    (pc : TgtPc (P.X g) (P.W g) pin ci σt' (restart ar2 st2 cur2)) {bar : certcheck_mach.path_check.Bar}
    (hbar : ps'.bars.val[psT.bars.val.length]? = some bar)
    (notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) :
    ∀ r, bar.results.val = [r] → ∀ q, RegHolds st2 q r.val →
      (Reads.ofState (seen (P.X g) (P.W g) ci σt' (restart ar2 st2 cur2)).m).reg q = σt'.m.regs P.arch.retReg := by
  have F := S.fn g hg
  have hseen := seen_func H.hs (F.table.inv ci H.hs) (F.table.noErr ci H.hs) (F.fwd ci H.hs) H.iter H.event H.call hop
    np pc
  rw [hseen]
  exact held_core R0 S hg H ha BS rfl hbar notMap

/-- **The same call read in the function's own context** (common half for any admitted `F0Builtin`,
both `F0Commutes` and `f0SyncOnly`). -/
theorem own_ctx_base (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {names : List String} {pid : EntityId}
    (BL : BifLink P names pid)
    {σ1 : State World} {s : MachEv.State World} (hpid : s.proc.pid = pid) (md : σ1.currentModule = (P.X g).m)
    (ft : s.func = (P.X g).func) (ah : Ahead P.runtime P.arch P.prog σ1 s) {m fn nr : Nat}
    (adm : F0Builtin (P.prog.atomName m) (P.prog.atomName fn) nr) {vs : List FullVal} (vlen : vs.length = nr)
    {ws : List (BitVec 64)} (same : ArgsRepr (heapView P.arch P.prog s) ws vs) :
    (P.X g).runtime.isApply m fn vs.length = false ∧ (P.X g).code.exports m fn vs.length = .builtin ∧
      (P.X g).runtime.FetchApart s.proc.pid (P.X g).prog.f0Adm ∧
      Ahead (P.X g).runtime (P.X g).arch (P.X g).prog σ1 s ∧
      (P.X g).prog.modAtom s.func = (P.X g).m ∧ P.prog.modAtom s.func = σ1.currentModule ∧
      ArgsRepr (heapView (P.X g).arch (P.X g).prog s) ws vs := by
  obtain ⟨eA, eP, -, e4, e5, -⟩ := S.shared g hg
  have modX : (P.X g).prog.modAtom s.func = (P.X g).m := by
    rw [ft]
    exact (S.fn g hg).call.lk.modm
  refine ⟨?_, ?_, ?_, ?_, modX, ?_, ?_⟩
  · rw [e4]
    exact BL.notApply _ _ _ (by rw [vlen]; exact adm)
  · rw [e5]
    exact BL.exports _ _ _ (by rw [vlen]; exact adm)
  · rw [e4, eP, hpid]
    rw [MachEv.Prog.f0Adm_eq_link BL.atoms]
    exact BL.apart
  · rw [e4, eA, eP]
    exact ah
  · rw [← eP]
    exact modX.trans md.symm
  · rw [eA, eP]
    exact same

/-- **The same call read in the function's own context** (`F0Commutes` fast path). -/
theorem own_ctx (S : ProgStat P mabi row sigs) (hg : g < P.nfun) {names : List String} {pid : EntityId}
    (BL : BifLink P names pid)
    {σ1 : State World} {s : MachEv.State World} (hpid : s.proc.pid = pid) (md : σ1.currentModule = (P.X g).m)
    (ft : s.func = (P.X g).func) (ah : Ahead P.runtime P.arch P.prog σ1 s) {m fn nr : Nat}
    (adm : F0Commutes (P.prog.atomName m) (P.prog.atomName fn) nr) {vs : List FullVal} (vlen : vs.length = nr)
    {ws : List (BitVec 64)} (same : ArgsRepr (heapView P.arch P.prog s) ws vs) :
    (P.X g).runtime.isApply m fn vs.length = false ∧ (P.X g).code.exports m fn vs.length = .builtin ∧
      ((P.X g).runtime.FetchApart s.proc.pid (P.X g).prog.f0Adm ∧ (P.X g).prog.f0Adm m fn nr) ∧
      Ahead (P.X g).runtime (P.X g).arch (P.X g).prog σ1 s ∧
      (P.X g).prog.modAtom s.func = (P.X g).m ∧ P.prog.modAtom s.func = σ1.currentModule ∧
      ArgsRepr (heapView (P.X g).arch (P.X g).prog s) ws vs := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := own_ctx_base S hg BL hpid md ft ah adm.1 vlen same
  obtain ⟨-, eP, -, -, -, -⟩ := S.shared g hg
  exact ⟨e1, e2, ⟨e3, by rw [eP]; exact adm⟩, e4, e5, e6, e7⟩

/-- A state at a row of a block is not at a `TailCallBif`. -/
theorem not_atTail {X : CutCtx World} {σ : State World} {b j : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ins : BeamcCore.Opt.ssa.SsaInstr} (hb : X.f.blocks.val[b]? = some sb) (hins : sb.instrs.val[j]? = some ins)
    (pcs : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + j) : ¬ AtTail X σ := by
  rintro ⟨b', sb', hb', pc', -⟩
  have lt := (List.getElem?_eq_some_iff.mp hins).1
  obtain ⟨es, h⟩ := pos_uniq hb hb' (Nat.le_of_lt lt) (Nat.le_refl _) (pcs.symm.trans pc')
  rw [es] at h
  omega

/-- **Both sides after a builtin's call the source went on from** (`RtOut.returned`): the source from its row `σ1` to
`σ'` (`hQ`), the machine to `σb`. `ret`: the word the call hands back; `ends`: how the call ended, where a register that
holds its result holds `ret`; `tgt`: the target's half at every accepted run of the step. -/
theorem runs_core (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 σ' : State World} {tr1 : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {eC' : Nat → BitVec 64} {Q : State World → State World → Prop}
    {σb : MachEv.State World} {ret : BitVec 64} (hQ : Q σ1 σ')
    (ends : ∀ (R' : Reads) (st2 : certcheck_mach.MState) (res : List U32),
      (∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret) →
      (∀ r, res = [r] → ∃ q, RegHolds st2 q r.val) →
        ∀ {A : BeamcProofs.SsaSym.W.WArena}, CallEnd (P.X g) A (heapView (P.X g).arch (P.X g).prog σb) R' st2 res σ1 σ')
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs σt σb Q := by
  have F := S.fn g hg
  have bars : ∀ {pi ci ar0 w0 t}, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t →
      ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y psT lits ar st
        cur step op imm args ps' ar2 st2 cur2}, TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
        args cl := by
    intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte
    obtain ⟨fa, vu, fa2⟩ := facts_next hr hpc hs ht hi hte
    have ib := hI pi ci ar0 w0 t hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
      (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi)
    exact barHere_of_run R0 CutStepGlue.gcGrows F.table H hr hpc hs ht ib hi hte fa2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, hn⟩ := H.here
    exact noArithAt_of F.table H.run hn H.call nar
  · intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht _ hi hte _
    have hT := tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bars hr hpc hs ht hi hte)
    exact ⟨hT.1.1, hT.1.2.1⟩
  · intro σ2 tr2 run2 stop2 _
    obtain ⟨e2, -⟩ := sil_det run2 run stop2 stop
    rw [e2]
    refine ⟨σ', hQ, ?_⟩
    intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte bar hbar
    have hT := tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bars hr hpc hs ht hi hte)
    exact ends _ _ _ (hT.2 bar hbar) (hT.1.2.2 bar hbar)

/-- **Both sides after a builtin that returned** (`RtOut.returned`): the source from its row `σ1`, the machine from `s`
at the call to `σb`. `ret`: the word it hands back; `tgt`: the target's half at every accepted run of the step. -/
theorem runs_back (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 : State World} {tr1 : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {m fn : U32} {vs : List FullVal} {own : Bool}
    (bifRow : BifRow (P.X g) σ1 m fn vs own) (md : σ1.currentModule = (P.X g).m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {s σb : MachEv.State World} {tr ev : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {nr : Nat}
    {us : List FullVal} {v : FullVal} (naX : (P.X g).runtime.isApply m.val fn.val vs.length = false)
    (buX : (P.X g).code.exports m.val fn.val vs.length = .builtin)
    (backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime s σb tr w₁ argWord ret m.val fn.val nr us v)
    (faX : (P.X g).runtime.FetchApart s.proc.pid (P.X g).prog.f0Adm) (adm : (P.X g).prog.f0Adm m.val fn.val nr)
    (ahX : Ahead (P.X g).runtime (P.X g).arch (P.X g).prog σ1 s) (modX : (P.X g).prog.modAtom s.func = (P.X g).m)
    (sameX : ArgsRepr (heapView (P.X g).arch (P.X g).prog s) ((List.range nr).map argWord) vs) (hev : ev = tr)
    (hfb : σb.func = g)
    (after : ∀ σ', σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
      Called P.runtime σ1 σ' m.val fn.val vs → Gains P.code none σ1 σ' → Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs σt σb
      (Answered P mabi (P.X g) Stack ks σb ev) := by
  obtain ⟨-, -, -, e4, -, -⟩ := S.shared g hg
  cases bifRow with
  | row flag edge code hb hins pcs reads ty =>
    obtain ⟨tr', σ', hs1, land1, called, lane, er1, st1, hd1, ct1⟩ :=
      callBif_both_any code hb md pcs safe edge hins reads naX buX backX faX adm ahX modX sameX
    rw [e4] at called
    have hQ : Answered P mabi (P.X g) Stack ks σb ev σ1 σ' :=
      Or.inl ⟨not_atTail hb hins pcs, ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩,
        after σ' st1 hd1 called (.of_eq ct1)⟩
    exact runs_core (Q := Answered P mabi (P.X g) Stack ks σb ev) R0 S hg hI H nar run stop hQ
      (fun R' st2 res held one => .inl ⟨.inl (callBack_callBif hb pcs hins ty held land1 lane), one⟩) tgt
  | tail flag code hb hbif pcs reads =>
    obtain ⟨pr, gone, called, ts⟩ :=
      tailBif_both code hb md pcs safe hbif reads naX buX backX faX adm ahX modX sameX
    rw [e4] at called
    have na : ¬ AtApply (P.X g) σ1 := by
      rintro ⟨b', sb', hb', pc', ⟨_, _, _, ht⟩ | ⟨_, _, ht⟩⟩ <;>
        (obtain ⟨rfl, -⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_refl _) (pcs.symm.trans pc')
         cases hbif.symm.trans ht)
    obtain ⟨_, hgone, -⟩ := id gone
    have hQ : Answered P mabi (P.X g) Stack ks σb ev σ1 σ1 :=
      Or.inr ⟨⟨_, _, hb, pcs, .inl ⟨_, _, _, hbif⟩⟩, rfl, pr, tr, ts, congrArg eraseInternalEvents hev,
        after _ rfl id called (.of_eq rfl), LeftArm.tailW_gone S.shared hg hgone hfb na⟩
    exact runs_core (Q := Answered P mabi (P.X g) Stack ks σb ev) R0 S hg hI H nar run stop hQ
      (fun R' st2 res held one => .inl ⟨.inl (callBack_tailBif hb pcs held gone), one⟩) tgt

/-- **Both sides after a builtin that raised where the code checks the call itself** (U1; `RtOut.returned`): the source
leaves its row by the exception edge, the machine goes on after the call with the non-value. -/
theorem runs_raised (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 : State World} {tr1 : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {m fn : U32} {vs : List FullVal}
    (bifRow : BifRow (P.X g) σ1 m fn vs true) (md : σ1.currentModule = (P.X g).m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1) {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {s σb : MachEv.State World} {tr ev : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {nr : Nat}
    {us : List FullVal} {e : Exception} (naX : (P.X g).runtime.isApply m.val fn.val vs.length = false)
    (buX : (P.X g).code.exports m.val fn.val vs.length = .builtin)
    (threwX : BifThrew (P.X g).arch (P.X g).prog (P.X g).runtime s tr w₁ argWord m.val fn.val nr us e)
    (nv : ret = MachEv.theNonValue)
    (faX : (P.X g).runtime.FetchApart s.proc.pid (P.X g).prog.f0Adm) (adm : (P.X g).prog.f0Adm m.val fn.val nr)
    (ahX : Ahead (P.X g).runtime (P.X g).arch (P.X g).prog σ1 s) (modX : (P.X g).prog.modAtom s.func = (P.X g).m)
    (sameX : ArgsRepr (heapView (P.X g).arch (P.X g).prog s) ((List.range nr).map argWord) vs) (hev : ev = tr)
    (after : ∀ σ', σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
      Called P.runtime σ1 σ' m.val fn.val vs → Gains P.code (some e) σ1 σ' → Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs σt σb
      (Answered P mabi (P.X g) Stack ks σb ev) := by
  obtain ⟨-, -, -, e4, e5, -⟩ := S.shared g hg
  cases bifRow with
  | tail flag code hb hbif pcs reads => exact absurd flag (by simp)
  | row flag edge code hb hins pcs reads ty =>
    rename_i fail
    cases fail with
    | none => exact absurd flag (by simp)
    | some t =>
      obtain ⟨tb, ht, nop⟩ := edge t rfl
      obtain ⟨tr', σ', hs1, er1, rs, called, st1, hd1, ga⟩ :=
        callBif_both_threw (S.fn g hg).edge.rows code hb md pcs safe hins ht nop reads naX buX threwX faX adm ahX modX sameX
      rw [e4] at called
      rw [e5] at ga
      have hQ : Answered P mabi (P.X g) Stack ks σb ev σ1 σ' :=
        Or.inl ⟨not_atTail hb hins pcs, ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩,
          after σ' st1 hd1 called ga⟩
      exact runs_core (Q := Answered P mabi (P.X g) Stack ks σb ev) R0 S hg hI H nar run stop hQ
        (fun R' st2 res held one => .inl ⟨.inr (callRaised_callBif rs nv held), one⟩) tgt

/-- A `BifRow` is always at an `isSyncCallSite` (never a `receive` setup block). -/
theorem isSyncCallSite_of_bifRow {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {σ : State World} {m fn : U32} {vs : List FullVal} {own : Bool}
    (md : σ.currentModule = X.m) (br : BifRow X σ m fn vs own) :
    isSyncCallSite X.code σ := by
  unfold isSyncCallSite
  cases br with
  | @row b k sb dst us fail _ _ code hb hk pc _ _ =>
    obtain ⟨blk', rws, hb', hbe, hcode⟩ := code
    rw [hb] at hb'; cases hb'
    obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
    have hat := hcode k rw' hrw
    rw [md, pc, hat]
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
    cases fail with
    | none =>
      simp only [Option.bind_eq_bind, Option.some.injEq] at lowered
      rw [← lowered]; trivial
    | some t =>
      cases hT : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base t with
      | none =>
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, hT,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at lowered
        obtain ⟨_, _, rfl⟩ := lowered; trivial
      | some edge =>
        simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, hT, Option.some.injEq] at lowered
        rw [← lowered]; trivial
  | @tail b sb us _ code hb hbif pc _ =>
    obtain ⟨blk', rws, hb', hbe, hcode⟩ := code
    rw [hb] at hb'; cases hb'
    obtain ⟨hlen, -, hback⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
    have hlt : sb.instrs.val.length < rws.length := by omega
    have hrw : rws[sb.instrs.val.length]? = some (rws[sb.instrs.val.length]'hlt) := List.getElem?_eq_getElem hlt
    rcases hback _ _ hrw with ⟨i, hi, _⟩ | ⟨_, lowered⟩
    · exact absurd hi (by rw [List.getElem?_eq_none (Nat.le_refl _)]; simp)
    · rw [hbif] at lowered
      have hat := hcode sb.instrs.val.length _ hrw
      rw [md, pc, hat]
      unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at lowered
      simp only [Option.some.injEq] at lowered
      rw [← lowered]; trivial

/-- **`runs_core` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): produces `CallRunsSync`. -/
theorem runs_core_sync (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 σ' : State World} {tr1 : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1)
    (hsync : SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending w')
    {eC' : Nat → BitVec 64} {Q : State World → State World → Prop}
    {σb : MachEv.State World} {ret : BitVec 64} (hQ : Q σ1 σ')
    (ends : ∀ (R' : Reads) (st2 : certcheck_mach.MState) (res : List U32),
      (∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret) →
      (∀ r, res = [r] → ∃ q, RegHolds st2 q r.val) →
        ∀ {A : BeamcProofs.SsaSym.W.WArena}, CallEnd (P.X g) A (heapView (P.X g).arch (P.X g).prog σb) R' st2 res
          σ1 σ')
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRunsSync (P.X g) eC eC' pin c drainPrefix (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i
      σs σt σb Q := by
  have F := S.fn g hg
  have bars : ∀ {pi ci ar0 w0 t}, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t →
      ∀ (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y psT lits ar st
        cur step op imm args ps' ar2 st2 cur2}, TgtAt (P.X g) pi ci ar0 w0 i y psT lits →
      Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
      BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
        args cl := by
    intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte
    obtain ⟨fa, vu, fa2⟩ := facts_next hr hpc hs ht hi hte
    have ib := hI pi ci ar0 w0 t hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
      (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])) y psT lits ht fa vu
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi)
    exact barHere_of_run R0 CutStepGlue.gcGrows F.table H hr hpc hs ht ib hi hte fa2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, hn⟩ := H.here
    exact noArithAt_of F.table H.run hn H.call nar
  · intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht _ hi hte _
    have hT := tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bars hr hpc hs ht hi hte)
    exact ⟨hT.1.1, hT.1.2.1⟩
  · intro σ2 tr2 run2 stop2 _
    obtain ⟨e2, -⟩ := sil_det run2 run stop2 stop
    rw [e2]
    refine ⟨pending, w', σ', hsync, hQ, ?_⟩
    intro pi ci ar0 w0 t hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte bar hbar
    have hT := tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bars hr hpc hs ht hi hte)
    exact ends _ _ _ (hT.2 bar hbar) (hT.1.2.2 bar hbar)

/-- **`runs_back` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): runs from `σsync`
standing at `s.proc.world` (`pending = []`), proving `AnsweredSync`. -/
theorem runs_back_sync (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 : State World} {tr1 : Trace} {pending : List (Bool × FullVal)} {s σb : MachEv.State World}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1)
    (hsync : SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending s.proc.world)
    {m fn : U32} {vs : List FullVal} {own : Bool}
    (bifRow : BifRow (P.X g)
      { σ1 with process := { σ1.process with
          world := s.proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      m fn vs own)
    (md : σ1.currentModule = (P.X g).m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
      { σ1 with process := { σ1.process with
          world := s.proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } })
    {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {tr ev : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {nr : Nat}
    {us : List FullVal} {v : FullVal} (naX : (P.X g).runtime.isApply m.val fn.val vs.length = false)
    (buX : (P.X g).code.exports m.val fn.val vs.length = .builtin)
    (backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime s σb tr w₁ argWord ret m.val fn.val nr us v)
    (modX : (P.X g).prog.modAtom s.func = (P.X g).m)
    (sameX : ArgsRepr (heapView (P.X g).arch (P.X g).prog s) ((List.range nr).map argWord) vs) (hev : ev = tr)
    (hfb : σb.func = g)
    (after : ∀ σ',
      σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
      Called P.runtime
        { σ1 with process := { σ1.process with
            world := s.proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
        σ' m.val fn.val vs →
      Gains P.code none
        { σ1 with process := { σ1.process with
            world := s.proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
        σ' →
      Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRunsSync (P.X g) eC eC' pin c drainPrefix (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i
      σs σt σb (AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev) := by
  obtain ⟨-, -, -, e4, -, -⟩ := S.shared g hg
  set σsync : State World :=
    { σ1 with process := { σ1.process with
        world := s.proc.world
        mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
  have atSync1 : isSyncCallSite (P.X g).code σ1 := isSyncCallSite_of_bifRow (σ := σsync) md bifRow
  cases bifRow with
  | row flag edge code hb hins pcs reads ty =>
    obtain ⟨tr', σ', hs1, land1, called, lane, er1, st1, hd1, ct1⟩ :=
      callBif_both_any_sync (σsync := σsync) code hb md pcs safe edge hins reads naX buX backX rfl modX sameX
    rw [e4] at called
    have hQ : AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev σ1 σ' :=
      ⟨atSync1, pending, s.proc.world, hsync,
        Or.inl ⟨not_atTail hb hins pcs, ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩,
          after σ' st1 hd1 called (.of_eq ct1)⟩⟩
    exact runs_core_sync (Q := AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev) R0 S hg hI H nar run stop hsync hQ
      (fun R' st2 res held one => .inl ⟨.inl (CallBack.of_sync (σsync := σsync) rfl rfl (callBack_callBif hb pcs hins ty held land1 lane)), one⟩) tgt
  | tail flag code hb hbif pcs reads =>
    obtain ⟨pr, gone, called, ts⟩ :=
      tailBif_both_sync (σsync := σsync) code hb md pcs safe hbif reads naX buX backX rfl modX sameX
    rw [e4] at called
    have na : ¬ AtApply (P.X g) σsync := by
      rintro ⟨b', sb', hb', pc', ⟨_, _, _, ht⟩ | ⟨_, _, ht⟩⟩ <;>
        (obtain ⟨rfl, -⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_refl _) (pcs.symm.trans pc')
         cases hbif.symm.trans ht)
    obtain ⟨_, hgone, -⟩ := id gone
    have hQ : AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev σ1 σsync :=
      ⟨atSync1, pending, s.proc.world, hsync,
        Or.inr ⟨⟨_, _, hb, pcs, .inl ⟨_, _, _, hbif⟩⟩, rfl, pr, tr, ts, congrArg eraseInternalEvents hev,
          after _ rfl id called (.of_eq rfl), LeftArm.tailW_gone S.shared hg hgone hfb na⟩⟩
    exact runs_core_sync (Q := AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev) R0 S hg hI H nar run stop hsync hQ
      (fun R' st2 res held one => .inl ⟨.inl (CallBack.of_sync (σsync := σsync) rfl rfl (callBack_tailBif hb pcs held gone)), one⟩) tgt

/-- **`runs_raised` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): runs from `σsync`
standing at `s.proc.world` (`pending = []`), proving `AnsweredSync`. -/
theorem runs_raised_sync (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl)
    {σ1 : State World} {tr1 : Trace} {pending : List (Bool × FullVal)} {s σb : MachEv.State World}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1)
    (hsync : SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending s.proc.world)
    {m fn : U32} {vs : List FullVal}
    (bifRow : BifRow (P.X g)
      { σ1 with process := { σ1.process with
          world := s.proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      m fn vs true)
    (md : σ1.currentModule = (P.X g).m)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
      { σ1 with process := { σ1.process with
          world := s.proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } })
    {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {tr ev : Trace} {w₁ : World} {argWord : Nat → BitVec 64} {ret : BitVec 64} {nr : Nat}
    {us : List FullVal} {e : Exception} (naX : (P.X g).runtime.isApply m.val fn.val vs.length = false)
    (buX : (P.X g).code.exports m.val fn.val vs.length = .builtin)
    (threwX : BifThrew (P.X g).arch (P.X g).prog (P.X g).runtime s tr w₁ argWord m.val fn.val nr us e)
    (nv : ret = MachEv.theNonValue)
    (modX : (P.X g).prog.modAtom s.func = (P.X g).m)
    (sameX : ArgsRepr (heapView (P.X g).arch (P.X g).prog s) ((List.range nr).map argWord) vs) (hev : ev = tr)
    (after : ∀ σ',
      σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
      Called P.runtime
        { σ1 with process := { σ1.process with
            world := s.proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
        σ' m.val fn.val vs →
      Gains P.code (some e)
        { σ1 with process := { σ1.process with
            world := s.proc.world
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
        σ' →
      Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRunsSync (P.X g) eC eC' pin c drainPrefix (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i
      σs σt σb (AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev) := by
  obtain ⟨-, -, -, e4, e5, -⟩ := S.shared g hg
  set σsync : State World :=
    { σ1 with process := { σ1.process with
        world := s.proc.world
        mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
  have atSync1 : isSyncCallSite (P.X g).code σ1 := isSyncCallSite_of_bifRow (σ := σsync) md bifRow
  cases bifRow with
  | tail flag code hb hbif pcs reads => exact absurd flag (by simp)
  | row flag edge code hb hins pcs reads ty =>
    rename_i fail
    cases fail with
    | none => exact absurd flag (by simp)
    | some t =>
      obtain ⟨tb, ht, nop⟩ := edge t rfl
      obtain ⟨tr', σ', hs1, er1, rs, called, st1, hd1, ga⟩ :=
        callBif_both_threw_sync (σsync := σsync) (S.fn g hg).edge.rows code hb md pcs safe hins ht nop reads naX buX
          threwX rfl modX sameX
      rw [e4] at called
      rw [e5] at ga
      have hQ : AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev σ1 σ' :=
        ⟨atSync1, pending, s.proc.world, hsync,
          Or.inl ⟨not_atTail hb hins pcs, ⟨tr', hs1, er1.trans (congrArg eraseInternalEvents hev.symm)⟩,
            after σ' st1 hd1 called ga⟩⟩
      have rs1 : RaisedStep (P.X g) σ1 σ' := by
        rcases rs with ⟨b1, k1, sb1, d, m1, fn1, xs1, t1, vs1, exc1, pr1, trc1, e1, hb1, hi1, hpc1, hrd1, hcb1, hna1, hbi1, hres1⟩ |
          ⟨b1, k1, sb1, ds1, fn1, xs1, t1, xt, hb1, hi1, hpc1, het, md1, pc1, regs1, safe1⟩ |
          ⟨b1, k1, sb1, d, m1, fn1, xs1, t1, hb1, hi1, hpc1, md1, pc1, regs1, safe1⟩
        · obtain ⟨hsb_e, hk_e⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hb1 hb
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1).1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans pcs)
          have hi1' := hk_e ▸ hsb_e ▸ hi1
          cases Option.some.inj (hi1'.symm.trans hins)
          obtain ⟨_, _, hs_e, -, hpc_e, hrg_e, hmd_e, -, -, -, -, -⟩ :=
            BeamcProofs.SsaSym.Ext.callBif_edge_raises (s := σsync) (P.X g).runtime
              ((S.fn g hg).edge.rows _ (List.getElem?_eq_some_iff.mp hb).1) hb hins ht nop
              ⟨md, pcs⟩ safe hrd1 hna1 hbi1 hcb1
          have hσ'_eq := (BeamcProofs.Spec.TracedStep.next.inj
            (hres1.symm.trans (BeamcProofs.Top.resumeStep_next hs_e))).2
          rw [hσ'_eq]
          exact .inr (.inr ⟨b1, k1, sb1, _, _, _, _, _, hb1, hi1, hpc1, hmd_e.trans md, hpc_e, hrg_e,
            BeamcProofs.SsaSym.Ext.safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs_e)⟩)
        · exact .inr (.inl ⟨b1, k1, sb1, ds1, fn1, xs1, t1, xt, hb1, hi1, hpc1, het, md1, pc1, regs1, safe1⟩)
        · exact .inr (.inr ⟨b1, k1, sb1, d, m1, fn1, xs1, t1, hb1, hi1, hpc1, md1, pc1, regs1, safe1⟩)
      exact runs_core_sync (Q := AnsweredSync P mabi (P.X g) drainPrefix Stack ks σb ev) R0 S hg hI H nar run stop hsync hQ
        (fun R' st2 res held one => .inl ⟨.inr (callRaised_callBif rs1 nv held), one⟩) tgt

end Here

/-! ## The stack relation after the call -/

/-- **At a builtin's row the frame holds no exception**: the row is a call, neither a check nor a landing. -/
theorem free_bif {X : CutCtx World} {σ : State World} {m fn : U32} {vs : List FullVal} {own : Bool}
    (row : BifRow X σ m fn vs own) (md : σ.currentModule = X.m) (pos : CaughtPos X.code σ) :
    σ.frame.caught = none := by
  cases row with
  | row flag edge code hb hk pc reads ty =>
    rename_i dst us fail
    obtain ⟨row, r, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.row_at code hb hk
    have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
    have shape : (∃ a c, row = .control (.callImport m.val fn.val a c)) ∨
        (∃ a w e, row = .prim ⟨.callBif m.val fn.val, a, w, e⟩) ∨ ∃ c e, row = .ext (.caughtCall c e) := by
      cases fail with
      | none =>
        refine .inl ⟨us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry),
          .keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst), ?_⟩
        simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using h2.symm
      | some t =>
        unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at h2
        cases hT : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base t with
        | none =>
          simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, hT] at h2
          unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure at h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
          obtain ⟨failure, -, h2⟩ := h2
          exact .inr (.inl ⟨_, _, _, h2.symm⟩)
        | some edge =>
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge, hT,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] at h2
          exact .inr (.inr ⟨_, _, h2.symm⟩)
    refine pos.none_at_row at_ ?_ ?_ ?_ <;> rcases shape with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;>
      first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)
  | tail flag code hb hbif pc reads =>
    rename_i us
    obtain ⟨row, q, h1, h2⟩ := BeamcProofs.CertCheck.CaughtPos.term_at code hb
    have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
    obtain ⟨t, rfl⟩ : ∃ t, row = .control (.callImport m.val fn.val t .tail) := by
      rw [hbif] at h2
      refine ⟨us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry), ?_⟩
      simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.term] using h2.symm
    refine pos.none_at_row at_ ?_ ?_ ?_ <;> intro h <;>
      first | (cases h; done) | (intro _ h; cases h; done) | (intro h; cases h; done)

/-- **The stack relation after a direct builtin call the source went on from**, by a value or by an exception edge, the
source from `σs` silently at its row `σ1` and,
the call made, at `σ'`. `t`: the machine at the call's op; `adm`: the site's builtin is admitted by name (`direct_pair`;
the row alone runs an argument row's call too, `F0BifCall`); `free`, `gains`: what the frame holds of an exception,
before and after; `exc`: the machine has the same one pending. -/
theorem stack_after {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {names : List String}
    {pid : EntityId} (BL : BifLink P names pid) {t0 t t' : MachEv.State World} (own : t0.proc.pid = pid) {q : Nat}
    (ht : t = movePc t0 q) (here : RunHere P dep t)
    (here' : RunHere P dep t') {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next) (sem : (P.tbl.row cal).sem = .bifDirect) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t') {ks : List (Kont World)}
    {σs σ1 σ' : State World} (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ1)
    (sstack : σ'.stack = σ1.stack) (shand : σ1.frame.handlers = [] → σ'.frame.handlers = []) {m fn nr : Nat}
    {vs : List FullVal} (called : Called P.runtime σ1 σ' m fn vs) (free : σ1.frame.caught = none)
    {o : Option Exception} (gains : Gains P.code o σ1 σ')
    (exc : ∀ e, o = some e → MachEv.ExcOf P.arch abiReal P.prog t' e ∧ e.stacktrace = .nil)
    (adm : F0Commutes (P.prog.atomName m) (P.prog.atomName fn) nr)
    (hmod : P.prog.modAtom t.func = σ1.currentModule)
    (key : P.prog.bifOfKey (P.arch.arg t.m 1).toNat = some (m, fn, nr))
    (same : ArgsRepr (heapView P.arch P.prog t) ((List.range nr).map fun j => P.arch.arg t.m (2 + j)) vs) :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh, hd⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_, Held.gains free (hd.clear.of_eq (sstack.trans pk.stack)) gains exc⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine CalleeRun.stackK_keep sk (sstack.trans pk.stack) fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h) ahead1 sat (by rw [sem]; rfl) (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    obtain ⟨m', f', a', us, outcome, key', -, call, repr, step, -⟩ := hh
    rw [key] at key'
    cases key'
    exact effect_of_call pk called
      ⟨us, outcome, by simpa using (List.Forall₂.length_eq repr).symm, call, repr, step⟩ adm hmod same
  · rw [fn']
    exact rc
  · exact (nh.keep pk.handlers pk.stack).keep shand sstack

/-- **`stack_after` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): uses
`Ahead.row_sync` starting from `σsync` standing at `t.proc.world` (`pending = []`). -/
theorem stack_after_sync {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t)
    (here' : RunHere P dep t') {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next) (sem : (P.tbl.row cal).sem = .bifDirect) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t') {ks : List (Kont World)}
    {σs σsync σ' : State World} (stack : StackR P abiReal R row ks σs t0)
    (pstack : σsync.stack = σs.stack) (phand : σs.frame.handlers = [] → σsync.frame.handlers = [])
    (sstack : σ'.stack = σsync.stack) (shand : σsync.frame.handlers = [] → σ'.frame.handlers = [])
    (samePid : σsync.process.pid = t.proc.pid) (sameWorld : σsync.process.world = t.proc.world)
    (mbox : MboxRepr (heapView P.arch P.prog t) t.proc.mbox σsync.process.mailbox)
    {m fn nr : Nat} {vs : List FullVal} (called : Called P.runtime σsync σ' m fn vs)
    (free : σsync.frame.caught = none) {o : Option Exception} (gains : Gains P.code o σsync σ')
    (exc : ∀ e, o = some e → MachEv.ExcOf P.arch abiReal P.prog t' e ∧ e.stacktrace = .nil)
    (hmod : P.prog.modAtom t.func = σsync.currentModule)
    (key : P.prog.bifOfKey (P.arch.arg t.m 1).toNat = some (m, fn, nr))
    (same : ArgsRepr (heapView P.arch P.prog t) ((List.range nr).map fun j => P.arch.arg t.m (2 + j)) vs) :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, -, rc, nh, hd⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_, Held.gains free (hd.clear.of_eq (sstack.trans pstack)) gains exc⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine CalleeRun.stackK_keep sk (sstack.trans pstack) fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row_sync (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h)
      samePid sameWorld mbox sat (by rw [sem]; rfl) (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    obtain ⟨m', f', a', us, outcome, key', -, call, repr, step, -⟩ := hh
    rw [key] at key'
    cases key'
    have hus : us = vs := argsRepr_functional repr same
    refine ⟨called.pid, called.mailbox, ?_⟩
    rw [called.world, sameWorld, ← hmod, ← hus, step]
  · rw [fn']
    exact rc
  · exact (nh.keep phand pstack).keep shand sstack

/-- **What the unwinding starts with** (`CutWhole.UnwStacked`), the machine at `n` with the frame that raised still up or
with none to take down, the source at its raise: `g` is the source there, at the process the raise leads to. -/
theorem unwStacked_here {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) {n : Nat}
    (here : RunHere P dep (R.T.st n))
    (up : dep (R.T.st n).func (R.T.st n).m.pc = true ∨ P.prog.frameSize (R.T.st n).func = 0) {σ1 g : State World}
    {pre : Trace} {e : Exception} (rf : RaisesFrom P.runtime P.code σ1 pre e g) (tn : e.stacktrace = .nil)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step P.runtime P.code) σ1)
    {ks : List (Kont World)} (stack : StackR P abiReal R row ks g (R.T.st n))
    (ent : EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st n)) ks (R.T.st n)) (pend : Pend P R ks n) :
    UnwStacked P abiReal R (StackR P abiReal R row) σ1 n := by
  refine ⟨pre, e, g, ks, homeCsr P.arch P.prog (R.T.st n), rf, tn, ⟨stack, ent, pend⟩,
    fun K hK => .inl ⟨?_, fun _ _ => rfl⟩, safe⟩
  cases ks with
  | nil => simp at hK
  | cons K1 ks =>
    obtain rfl : K1 = K := by simpa using hK
    have kc : CalleeRun.KeptChain P.arch abiReal P.prog (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog)
      (K1.call :: ks.map Kont.call) (R.T.st n) := stack.2.1.2.1
    cases kc with
    | cons top _ _ _ =>
      have fc := S.ret.fc
      have fr := top.frames
      have tp := top.lims.1
      rw [x86] at fc fr ⊢
      exact RunSites.atCall_of_frame cs.run fc here.frames up fr tp

/-! ## The call -/

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a direct builtin call did** (`StepFacts.out` there): it returned, the source past its row or owing its
return; or it raised where the code checks the call itself, the source past its row by the exception edge; or it raised
out of the frame, the source raising the same. -/
theorem out_direct (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (BL : BifLink P names pid) (BSync : BifSync P names pid drainPrefix)
    (own : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) (BK : BifKeys P) {f0 : Nat}
    (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k) {eC : Nat → BitVec 64}
    {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) (entC : EntryCsr P abiReal eC ks (R.T.st k.1))
    (pend : Pend P R ks k.1) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1)
    (safeSync : ∀ pending w',
      isSyncCallSite (P.X g).code σ1 →
      SyncStep (P.X g).runtime σ1.process.pid (P.X g).prog.f0Adm drainPrefix σ1.process.world pending w' →
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code)
        { σ1 with process := { σ1.process with
            world := w'
            mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } })
    {f n : U32} (hcop : cl.op = .CallFunc f n)
    (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f) :
    RtOutCut P abiReal R drainPrefix (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have hth := BK.direct f hf
  have np : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f := fun h => by
    have h1 := S.thunk f h
    rw [hth] at h1
    cases h1
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.thunk .bifDirect)).collects = true ∧
      (P.tbl.row (.thunk .bifDirect)).resumes = .next ∧ (P.tbl.row (.thunk .bifDirect)).sem = .bifDirect := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.thunk .bifDirect) := by
    simp [MachEv.AbiTable.calleeAt, hopP, hth]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- both sides at the call
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have key1 : ∀ (a1 : U8) (kk : U64), cl.pB.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some kk) →
      P.arch.arg (R.T.st k.1).m 1 = kk.bv := by
    intro a1 kk h1 h2
    have h := arg1_run (σ := R.T.st) (ev := R.T.ev) (n := j) (g := g) (fun q hq => R.T.step q (hinj.le (by omega))) init
      (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call) (fun cal h => cs.run.noPoll _ _ _ h) h1 h2
    rw [hsj] at h
    exact h
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨a, immB, xs, ro, σ1', tr1', m, fn, nr, vs, oc, ha, BS, run', stop', md, safe, hown, bifRow, -, -, key,
    adm, same⟩ :=
    direct_pair R0 S hg G BK H hcop hf np al8 hnc key1
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe bifRow
  have key : P.prog.bifOfKey (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1).toNat = some (m.val, fn.val, nr.val) :=
    key
  have same : ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      ((List.range nr.val).map fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) vs := same
  -- the machine's call
  obtain ⟨w₁, holds⟩ : ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime .bifDirect
      (movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    exact ⟨w₁, h⟩
  obtain ⟨m', f', a', us, outcome, key', -, call, repr, hstep, ans⟩ := holds
  have e := key.symm.trans key'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst e1 e2 e3
  have vlen : vs.length = nr.val := by
    have h := List.Forall₂.length_eq same
    simpa using h.symm
  have ah1 : Ahead P.runtime P.arch P.prog σ1 (movePc (R.T.st k.1) cl.pos.val) :=
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (viewLe_refl _)
  obtain ⟨naX, buX, flX, ahX, modX, hmod, sameX⟩ :=
    own_ctx_base S hg BL (own k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 ah1 adm vlen same
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  -- the producer's flag decides whether the code checks the call itself
  have rest : Rest (P.W g).p0 cl.pB := by
    obtain ⟨hs, -⟩ := A.bar
    exact ((F.table.inv ci hs).lp _ _ A.call).2
  have nfl : AtFail P (R.T.st k'.1) → ¬ LocalCheck P g cl.pos.val := by
    rintro ⟨-, q, l, im, K, hq, -, -⟩
    rw [fE] at K
    have e : q.val = cl.pos.val := by
      have h := pE.symm.trans hq
      omega
    rw [← e]
    exact not_localCheck_of_checkAt K
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨f', n', h, hn⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
  -- a call the code goes on from: where it lands, and the target's half at every accepted run
  have goes : (∀ i, k'.1 = i + 1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → ¬ BifRaised P R.T.st i) →
      ¬ AtFail P (R.T.st k'.1) →
      ((∃ v, LaneRepr (heapView P.arch P.prog (R.T.st k'.1)) .Term ((R.T.st k'.1).m.regs P.arch.retReg) v) ∨
        ((R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue ∧ oc = true)) →
      Landed R g k k' ∧ ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op
          imm args cl),
        (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
          (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2
          cur2 ∧
        (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
          HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
          RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
          ∃ q, RegHolds st2 q r.val)) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
          RegHolds st2 q r.val →
            (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg q =
              (R.T.st k'.1).m.regs P.arch.retReg := by
    intro nb nf hv
    have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
      (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal
      (by rintro (h | h | h) <;> cases h) next nb
      (fun sp h => by rw [hcop] at h; cases h) nf
    have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
      rw [← hk0]
      exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
    refine ⟨land, ?_⟩
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a, immB, xs, ro, _, _, _, _, _, _, oc2, ha, BS, -, -, -, -, hown2, -, resN, resTy, -, -, -⟩ :=
      direct_pair R0 S hg G BK H hcop hf np al8 hnc key1
    have eo : oc2 = oc := Result.ok_injective (hown2.symm.trans hown)
    have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
      intro ⟨hopB, _⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkind, _⟩ :=
        GuardPreRun.direct_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hf hcop ha
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
        rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
        exact ha
      have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hkind
      rw [← eop] at hopB
      have : mach_verify.segprod.B_CALL_BIF ≠ certcheck_mach.path_check.B_PRIM := by
        unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_PRIM
        decide
      exact this hopB
    have T := barTgt_run R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H hcop np named ha BS
      (Nat.le_of_lt hlt) hin' trav' cb (cb.rootsMove coll) (hv.imp id fun h => ⟨h.1, resN (eo.trans h.2)⟩) resTy notMap
    exact ⟨T, fun bar hbar => held_here R0 S hg H hcop np ha BS T.1.pc hbar notMap⟩
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  have ent : EntryCsr P abiReal eC ks (R.T.st k.1) →
      EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) := fun ent =>
    entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
      (fun h => by rw [coll] at h; cases h) stack.2.1 ent
  have free : σ1.frame.caught = none := free_bif bifRow md (by
    rw [e5]
    exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  by_cases hsync : (P.prog.atomName m.val, P.prog.atomName fn.val, nr.val) ∈ f0SyncOnly
  · -- sync path (`f0SyncOnly`): emit explicit silent `SyncStep` to catch up `σ1` to `s.proc.world`
    have hsyncX : (P.X g).runtime.Sync (movePc (R.T.st k.1) cl.pos.val).proc.pid (P.X g).prog.f0Adm drainPrefix := by
      rw [e4, eP, own k.1 hin, MachEv.Prog.f0Adm_eq_link BL.atoms]
      exact BSync.sync
    obtain ⟨pending, hsyncStep, -, -, -, mboxSync, samePid, sameWorld⟩ := sync_state_of_ahead hsyncX ahX
    set σsync : State World :=
      { σ1 with process := { σ1.process with
          world := (movePc (R.T.st k.1) cl.pos.val).proc.world
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
    have bifRowS : BifRow (P.X g) σsync m fn vs oc := by
      cases bifRow with
      | row flag edge code hb hins pcs reads ty => exact .row flag edge code hb hins pcs reads ty
      | tail flag code hb hbif pcs reads => exact .tail flag code hb hbif pcs reads
    have hpid1 : σ1.process.pid = (movePc (R.T.st k.1) cl.pos.val).proc.pid := ah1.pid
    have safeS : BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σsync :=
      safeSync pending (movePc (R.T.st k.1) cl.pos.val).proc.world
        (isSyncCallSite_of_bifRow md bifRow) (hpid1 ▸ hsyncStep)
    have afterS : ∀ o : Option Exception,
        (∀ e, o = some e → MachEv.ExcOf P.arch abiReal P.prog (R.T.st k'.1) e ∧ e.stacktrace = .nil) →
        ∀ σ', σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
        Called P.runtime σsync σ' m.val fn.val vs → Gains P.code o σsync σ' → StackR P abiReal R row ks σ' (R.T.st k'.1) :=
      fun o hx σ' h1 h2 h3 h4 => stack_after_sync (σsync := σsync) S x86 cs rfl hereS hereE hcal' next sem sat stack
        pk.stack pk.handlers h1 h2 samePid sameWorld (by rw [← eA, ← eP]; exact mboxSync) h3 free h4 hx hmod key same
    have hsyncP : SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending
        (movePc (R.T.st k.1) cl.pos.val).proc.world := by
      rw [e4, eP] at hsyncStep
      rw [hpid1]
      exact hsyncStep
    cases outcome with
    | raised e =>
      have nv : (R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue := ans.1
      cases oc with
      | true =>
        have lc : LocalCheck P g cl.pos.val := localCheck_of_own rest hown
        obtain ⟨land, tgt⟩ := goes
          (fun i _ hsi h => by
            obtain ⟨_, _, _, _, _, h⟩ := h
            rw [hsi] at h
            refine h ?_
            show LocalCheck P (R.T.st k.1).func cl.pos.val
            rw [fk]
            exact lc)
          (fun h => nfl h lc) (.inr ⟨nv, rfl⟩)
        have threwX : BifThrew (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) tr w₁
            (fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) m.val fn.val nr.val us e := by
          rw [eA, eP, e4]
          exact ⟨by simpa using (List.Forall₂.length_eq repr).symm, adm, repr, hstep⟩
        exact .returned_sync land (homeCsr P.arch P.prog (R.T.st k'.1))
          (runs_raised_sync R0 S hg hI H (notArith_func hcop) run stop (hpid1 ▸ hsyncStep) bifRowS md safeS naX buX
            threwX nv modX sameX hev (afterS (some e) fun x h => by cases h; exact ⟨ans.2, ans.2.2.2⟩) tgt) ent
      | false =>
        have nl : ¬ LocalCheck P g cl.pos.val := not_localCheck_of_own rest hown
        have reprX : ArgsRepr (heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
            ((List.range nr.val).map fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) us := by
          rw [eA, eP]
          exact repr
        have stepX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world
            ((P.X g).prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func) m.val fn.val us = (.raised e, w₁, tr) := by
          rw [e4, eP]
          exact hstep
        have nh1 : StackLand P.code σsync := stack.2.2.2.2.1.keep pk.handlers pk.stack
        obtain ⟨trs, pr, t1, called, rf⟩ := BifRaise.raised_from_sync bifRowS md naX buX nh1.frame
          rfl modX sameX reprX stepX
        rw [e4] at called
        rw [e4, e5] at rf
        have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true := by
          rw [fE, pE]
          exact (cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.depth.callFunc _ _ _ _ hopP)
        have land : UnwStacked P abiReal R (StackR P abiReal R row) σsync k'.1 :=
          unwStacked_here S x86 cs hereE (.inl up) rf ans.2.2.2 (by rw [← e4, ← e5]; exact safeS)
            (afterS none nofun { σsync with process := pr } rfl id called (.of_eq rfl)) (ent entC)
            (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)
        have atSyncP : isSyncCallSite P.code σ1 := by
          rw [← e5]; exact isSyncCallSite_of_bifRow md bifRow
        refine .bif_sync atSyncP pending (movePc (R.T.st k.1) cl.pos.val).proc.world hsyncP
          ⟨⟨_, hcal', (by rintro (h | h | h) <;> cases h), next, sem⟩, ?_, ?_, ?_⟩ land
        · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := BL.code g cl.pos.val f n hopP hth nl
          refine ⟨ops, pcs, ⟨h1, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
          · show P.prog.funcs[(R.T.st k.1).func]? = some ops
            rw [fk]
            exact h2
          · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs
            rw [fk]
            exact h3
          · exact callers k.1 cl.pos.val (.thunk .bifDirect) hin (by rw [fk]; exact hcal) (fun h => h)
        · show ¬ LocalCheck P (R.T.st k.1).func cl.pos.val
          rw [fk]
          exact nl
        · intro modAtom funAtom arity vals outcome w₂ hkey hrepr hst
          have e := key.symm.trans hkey
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨e1, e2, e3⟩ := e
          subst e1 e2 e3
          rw [argsRepr_functional hrepr repr] at hst
          have ho := congrArg Prod.fst (hstep.symm.trans hst)
          exact ⟨e, trs, _, ho.symm, t1.trans (congrArg eraseInternalEvents hev.symm), rf⟩
    | returned v =>
      have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) ((R.T.st k'.1).m.regs P.arch.retReg) v := ans
      have nf : ¬ AtFail P (R.T.st k'.1) := by
        intro hF
        have nl := nfl hF
        obtain ⟨-, q, l, im, -, -, ho, hreg⟩ := hF
        obtain ⟨ops, _, -, h2, -, -, -, h6⟩ := BL.code g cl.pos.val f n hopP hth nl
        unfold opOf MachEv.Prog.opAt at ho
        rw [fE, pE, h2] at ho
        have hv' := hv
        rw [hreg, h6 _ _ ho] at hv'
        exact FullRepr.not_theNonValue hv'
      obtain ⟨land, tgt⟩ := goes
        (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) (by rw [← h]; exact hv))
        nf (.inl ⟨v, hv⟩)
      have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) tr w₁
          (fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) ((R.T.st k'.1).m.regs P.arch.retReg) m.val
          fn.val nr.val us v :=
        ⟨by simpa using (List.Forall₂.length_eq repr).symm, call, repr, hstep, hv⟩
      have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) tr w₁
          (fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) ((R.T.st k'.1).m.regs P.arch.retReg) m.val
          fn.val nr.val us v := by
        rw [eA, eP, e4]
        exact back
      exact .returned_sync land (homeCsr P.arch P.prog (R.T.st k'.1))
        (runs_back_sync R0 S hg hI H (notArith_func hcop) run stop (hpid1 ▸ hsyncStep) bifRowS md safeS naX buX backX
          modX sameX hev fE (afterS none nofun) tgt) ent
  · -- fast path (`F0Commutes`): no `SyncStep`
    have admC : F0Commutes (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val := ⟨adm, hsync⟩
    have admX : (P.X g).prog.f0Adm m.val fn.val nr.val := by rw [eP]; exact admC
    have after : ∀ o : Option Exception,
        (∀ e, o = some e → MachEv.ExcOf P.arch abiReal P.prog (R.T.st k'.1) e ∧ e.stacktrace = .nil) →
        ∀ σ', σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
        Called P.runtime σ1 σ' m.val fn.val vs → Gains P.code o σ1 σ' → StackR P abiReal R row ks σ' (R.T.st k'.1) :=
      fun o hx σ' h1 h2 h3 h4 => stack_after S x86 cs BL (own k.1 hin) rfl hereS hereE hcal' next sem sat stack pk h1 h2 h3
        free h4 hx admC hmod key same
    cases outcome with
    | raised e =>
      have nv : (R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue := ans.1
      cases oc with
      | true =>
        have lc : LocalCheck P g cl.pos.val := localCheck_of_own rest hown
        obtain ⟨land, tgt⟩ := goes
          (fun i _ hsi h => by
            obtain ⟨_, _, _, _, _, h⟩ := h
            rw [hsi] at h
            refine h ?_
            show LocalCheck P (R.T.st k.1).func cl.pos.val
            rw [fk]
            exact lc)
          (fun h => nfl h lc) (.inr ⟨nv, rfl⟩)
        have threwX : BifThrew (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) tr w₁
            (fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) m.val fn.val nr.val us e := by
          rw [eA, eP, e4]
          exact ⟨by simpa using (List.Forall₂.length_eq repr).symm, adm, repr, hstep⟩
        exact .base (.returned land (homeCsr P.arch P.prog (R.T.st k'.1))
          (runs_raised R0 S hg hI H (notArith_func hcop) run stop bifRow md safe naX buX threwX nv flX admX ahX modX sameX hev
            (after (some e) fun x h => by cases h; exact ⟨ans.2, ans.2.2.2⟩) tgt) ent)
      | false =>
        have nl : ¬ LocalCheck P g cl.pos.val := not_localCheck_of_own rest hown
        have reprX : ArgsRepr (heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
            ((List.range nr.val).map fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) us := by
          rw [eA, eP]
          exact repr
        have stepX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world
            ((P.X g).prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func) m.val fn.val us = (.raised e, w₁, tr) := by
          rw [e4, eP]
          exact hstep
        have nh1 : StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
        obtain ⟨trs, pr, t1, called, rf⟩ := BifRaise.raised_from bifRow md naX buX nh1.frame flX
          (by rw [vlen]; exact admX) ahX modX sameX reprX stepX
        rw [e4] at called
        rw [e4, e5] at rf
        have up : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true := by
          rw [fE, pE]
          exact (cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.depth.callFunc _ _ _ _ hopP)
        have land : UnwStacked P abiReal R (StackR P abiReal R row) σ1 k'.1 :=
          unwStacked_here S x86 cs hereE (.inl up) rf ans.2.2.2 (by rw [← e4, ← e5]; exact safe)
            (after none nofun { σ1 with process := pr } rfl id called (.of_eq rfl)) (ent entC)
            (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend)
        refine .base (.bif ⟨⟨_, hcal', (by rintro (h | h | h) <;> cases h), next, sem⟩, ?_, ?_, ?_⟩ land)
        · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := BL.code g cl.pos.val f n hopP hth nl
          refine ⟨ops, pcs, ⟨h1, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
          · show P.prog.funcs[(R.T.st k.1).func]? = some ops
            rw [fk]
            exact h2
          · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs
            rw [fk]
            exact h3
          · exact callers k.1 cl.pos.val (.thunk .bifDirect) hin (by rw [fk]; exact hcal) (fun h => h)
        · show ¬ LocalCheck P (R.T.st k.1).func cl.pos.val
          rw [fk]
          exact nl
        · intro modAtom funAtom arity vals outcome w₂ hkey hrepr hst
          have e := key.symm.trans hkey
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨e1, e2, e3⟩ := e
          subst e1 e2 e3
          rw [argsRepr_functional hrepr repr] at hst
          have ho := congrArg Prod.fst (hstep.symm.trans hst)
          exact ⟨e, trs, _, ho.symm, t1.trans (congrArg eraseInternalEvents hev.symm), rf⟩
    | returned v =>
      have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) ((R.T.st k'.1).m.regs P.arch.retReg) v := ans
      have nf : ¬ AtFail P (R.T.st k'.1) := by
        intro hF
        have nl := nfl hF
        obtain ⟨-, q, l, im, -, -, ho, hreg⟩ := hF
        obtain ⟨ops, _, -, h2, -, -, -, h6⟩ := BL.code g cl.pos.val f n hopP hth nl
        unfold opOf MachEv.Prog.opAt at ho
        rw [fE, pE, h2] at ho
        have hv' := hv
        rw [hreg, h6 _ _ ho] at hv'
        exact FullRepr.not_theNonValue hv'
      obtain ⟨land, tgt⟩ := goes
        (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) (by rw [← h]; exact hv))
        nf (.inl ⟨v, hv⟩)
      have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) tr w₁
          (fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) ((R.T.st k'.1).m.regs P.arch.retReg) m.val
          fn.val nr.val us v :=
        ⟨by simpa using (List.Forall₂.length_eq repr).symm, call, repr, hstep, hv⟩
      have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) tr w₁
          (fun j => P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m (2 + j)) ((R.T.st k'.1).m.regs P.arch.retReg) m.val
          fn.val nr.val us v := by
        rw [eA, eP, e4]
        exact back
      exact .base (.returned land (homeCsr P.arch P.prog (R.T.st k'.1))
        (runs_back R0 S hg hI H (notArith_func hcop) run stop bifRow md safe naX buX backX flX admX ahX modX sameX hev fE
          (after none nofun) tgt) ent)

end Run

end BeamcProofs.RouteB.Checker.RtOutRun
