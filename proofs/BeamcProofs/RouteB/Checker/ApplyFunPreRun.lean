import BeamcProofs.RouteB.Checker.ApplyFunRow
import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.E2.T14MakeFunCall

/-!
# A closure call's row has its domain (GUARD-PRE's `applyFun`; `APPLY-VIA-CALLFUN-MACH`)

`GuardPreRun.RtPre` at `CallRt ApplyFun` (`rtPre_applyFun`): where a followed run calls it, `RowSem.pre` of
`.applyFun` holds.

* **the fun and the arguments** (`applyFun_vals`): the machine is at the walk's current call
  (`CmpOperandsRun.current_rt`), whose first step is a barrier on C argument 1 and the first x registers
  (`applyFun_step`): `B_TAIL_FUN` at a tail call, `B_CALL_FUN` elsewhere. The target walk takes it
  (`GuardPreRun.barrier_next`); the source runs to the paired `TailCallFun` or `CallFun` and is not stuck there, so
  it reads its operands, and the words represent them (`BifVals.bar_pair`);
* **the arity** (`funArity_at`): C argument 2 is the count the producer read before the call.

The consumer is `StepsOwed`'s `RtOps.rtPre_of`, at an `ApplyFun` call.
-/

namespace BeamcProofs.RouteB.Checker.ApplyFunPreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (bar_pair)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodSound (PinInv WFC reg_writes xreg_words_writes)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CallClause (CallAbi)
open BeamcProofs.RouteB.Checker.CmpOperandsRun (current_rt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (barrier_next iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBody here_followed)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState)
open BeamcProofs.RouteB.Checker.MachStepEffect (Writes)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView xWord xWord_lt ctxWord)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The producer's step -/

/-- The checker's tail-fun barrier is the producer's. -/
theorem tailFun_code : mach_verify.segprod.B_TAIL_FUN = certcheck_mach.path_check.B_TAIL_FUN := by
  unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_TAIL_FUN
  rfl

/-- The checker's barrier of a closure call that is no tail call is the producer's. -/
theorem callFun_code : mach_verify.segprod.B_CALL_FUN = certcheck_mach.path_check.B_CALL_FUN := by
  unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_CALL_FUN
  rfl

/-- The barrier of a closure call, tail or not. -/
def IsFun (op : U32) : Prop := op = mach_verify.segprod.B_TAIL_FUN ∨ op = mach_verify.segprod.B_CALL_FUN

theorem IsFun.ne_bifCmp {op : U32} (h : IsFun op) : op ≠ mach_verify.segprod.B_BIFCMP := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_FUN mach_verify.segprod.B_BIFCMP
    decide
  · unfold mach_verify.segprod.B_CALL_FUN mach_verify.segprod.B_BIFCMP
    decide

theorem IsFun.ne_send {op : U32} (h : IsFun op) : op ≠ certcheck_mach.path_check.B_SEND := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_SEND
    decide
  · unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_SEND
    decide

theorem IsFun.ne_bif {op : U32} (h : IsFun op) : op ≠ certcheck_mach.path_check.B_CALL_BIF := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_CALL_BIF
    decide
  · unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_CALL_BIF
    decide

theorem IsFun.ne_tailApply {op : U32} (h : IsFun op) : op ≠ certcheck_mach.path_check.B_TAIL_APPLY := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_FUN certcheck_mach.path_check.B_TAIL_APPLY
    decide
  · unfold mach_verify.segprod.B_CALL_FUN certcheck_mach.path_check.B_TAIL_APPLY
    decide

/-- **The argument nodes of a closure call's barrier**, as the producer `p` read them at the stack offset `sp`:
argument register 1, then the first `k` x registers. `ar`, `ar'`: its arena before and after. -/
structure FunArgs (p : mach_verify.segprod.Prod) (sp : I64) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (k : U64)
    (args : List U32) : Prop where
  read : ∃ a1 w1 ara xs, p.ri.args.val[1]? = some a1 ∧
    mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧
    mach_verify.segprod.xreg_words ara (UScalar.cast .U32 k) = ok (.Ok xs, ar') ∧ args = w1 :: xs.val
  le : k.val ≤ 16

namespace FunArgs
variable {p : mach_verify.segprod.Prod} {sp : I64} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {k : U64}
  {args : List U32}

theorem count (h : FunArgs p sp ar ar' k args) : args.length = k.val + 1 := by
  obtain ⟨⟨_, _, _, xs, -, -, hx, rfl⟩, le⟩ := h
  have l := (xreg_words_writes hx).1
  have e : (UScalar.cast .U32 k).val = k.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  simp only [List.length_cons]
  omega

end FunArgs

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- **A `CallRt ApplyFun` is a tail resolver's call**, or it hands its barrier back and the ops after it are a
resolver's. -/
theorem applyFun_cases (hc : W.C ci j = some c) (ne : NoErr (W.C ci)) {k0 : U32} (hop : c.op = .CallRt .ApplyFun k0) :
    TailRes W c ∨ ((∃ imm args roots ws,
        c.r = .Ok (.Step (.Barrier mach_verify.segprod.B_CALL_FUN imm args roots) ws)) ∧
      mach_verify.segprod.resolver_call_at c.pB W.mf c.pos = ok true) := by
  rcases EventTgt.rt_answer hc ne (.inl ⟨.ApplyFun, k0, hop, by nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩
  · have e := c.eq
    rw [hr, hop] at e
    obtain ⟨hs, -, -, -, args, roots, eq⟩ := one_op_applyFun_step e
    exact .inr ⟨⟨_, _, _, _, hr.trans (congrArg core.result.Result.Ok eq)⟩, hs⟩
  · exact .inl (EventTgt.tailRes_of hr (.inr (.inr ⟨_, hop⟩)))

/-- **The first step of a `CallRt ApplyFun`**: the count it read before the call, and its barrier on the fun and the
first x registers; the locations it writes and its roots, `q` the producer as they were read. The barrier says whether
the call is a tail call's. -/
theorem applyFun_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {k0 : U32} (hop : c.op = .CallRt .ApplyFun k0) (ha : steps[j]? = some a)
    (tl : TailRes W c → j = c.pB.steps.val.length) :
    ∃ op0 a2 k imm xs roots ar1, ((op0 = mach_verify.segprod.B_TAIL_FUN ∧ TailRes W c) ∨
        (op0 = mach_verify.segprod.B_CALL_FUN ∧ ∃ ws, c.r = .Ok (.Step (.Barrier op0 imm xs roots) ws))) ∧
      c.pB.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.count_before W.mf c.pos a2 = ok (some k) ∧
      FunArgs c.pB c.sp c.arB ar1 k xs.val ∧ Grows ar1 W.arF ∧
      a.kind = .Barrier op0 imm xs roots ∧ imm.val = [] ∧
      ∃ (q : mach_verify.segprod.Prod) (r0 : U8) (rets : Slice U32) (ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena),
        q.ri = c.pB.ri ∧ c.pB.ri.rets.val[0]? = some r0 ∧ rets.val = [UScalar.cast .U32 r0] ∧
        mach_verify.segprod.call_clobbers q ar1 rets = ok (a.writes, ar2) ∧
        mach_verify.segprod.call_roots q W.mf ar2 c.pos c.sp = ok (roots, ar3) ∧ Grows ar3 W.arF := by
  have count16 : ∀ {k : U64}, ¬ k > UScalar.cast .U64 abi.CTX_X_REG_COUNT → k.val ≤ 16 := by
    intro k kx
    have bank : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
    have c16 : (UScalar.cast .U64 abi.CTX_X_REG_COUNT).val = 16 := by rw [UScalar.cast_val_eq, bank]; rfl
    have : ¬ k.val > (UScalar.cast .U64 abi.CTX_X_REG_COUNT).val := kx
    omega
  have e := c.eq
  rcases applyFun_cases hc ne hop with hT | ⟨⟨imm0, args0, roots0, ws0, hr⟩, -⟩
  swap
  · -- no tail call
    rw [hr, hop] at e
    obtain ⟨-, hcall, hpA, -, -⟩ := one_op_applyFun_step e
    obtain ⟨a1, a2, k, h1, h2, hk, kx, -, -, w1, xs, args, roots, r8, ara, ar1, ar2, hw1, hx, hargs, hr8, hcc,
      hcr, eq⟩ := BeamcProofs.RouteB.E2.apply_fun_call_ok hcall
    obtain ⟨hk', g, hw⟩ := GuardPreRun.kind_of_step I hc ha hr (by rw [hpA])
    simp only [opt_verify.seg.StepKind.Barrier.injEq, true_and] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨_, a2, k, _, _, _, ar1, .inr ⟨rfl, _, hr⟩, h2, hk,
      ⟨⟨a1, w1, ara, xs, h1, hw1, hx, hargs⟩, count16 kx⟩,
      ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g, hk', by simp [alloc.vec.Vec.new],
      c.pA, r8, _, ar2, c.arA, by rw [hpA], hr8, rfl, by rw [← hw]; exact hcc, hcr, g⟩
  have hr := hT.1
  have hj := tl hT
  rw [hr, hop] at e
  obtain ⟨a1, a2, k, h1, h2, hk, kx, -, -, -, w1, xs, args, roots, ws, _, _, r8, _, _, _, _, _,
    ara, ar1, ar2, ar3, ar4, hw1, hx, hargs, hr8, hcc, hcr, hfw, -, hi, -, -, -, -, -, s0, -⟩ :=
    BeamcProofs.RouteB.E2.apply_fun_tail_ok (one_op_applyFun_done e).1
  have k16 : k.val ≤ 16 := count16 kx
  obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
  | inCall lo hb same pre =>
    rw [hj, s0] at hb
    cases hb
    have hw : ws = a.writes := same.2.1
    have g3 : Grows ar3 W.arF := ((frame_exit_writes_grows hfw).trans (intern_grows' hi)).trans pre
    exact ⟨_, a2, k, _, args, roots, ar1, .inl ⟨rfl, hT⟩, h2, hk,
      ⟨⟨a1, w1, ara, xs, h1, hw1, hx, hargs⟩, k16⟩,
      ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g3,
      kind_of_skel same.1 (fun _ _ _ h => by cases h), by simp [alloc.vec.Vec.new],
      c.pB, r8, _, ar2, ar3, rfl, hr8, rfl,
      by rw [← hw]; exact hcc, hcr, g3⟩

end Producer

/-! ## The words -/

/-- **The words of a closure call's operands**: the fun in C argument 1, the arguments in the x registers. -/
def funWord (arch : MachEv.Arch) (mabi : MachEv.Abi) (s : MachEv.State World) : Nat → BitVec 64
  | 0 => arch.arg s.m 1
  | j + 1 => xWord mabi s j

/-- **`words` at a closure call** (`ApplyMfaPreRun.apply_words`): argument node `j` of the barrier holds `funWord j`. -/
theorem fun_words {arch : MachEv.Arch} {mabi : MachEv.Abi} {s : MachEv.State World} (xr : 16 ≤ mabi.xRegs)
    (off : ∀ i < 16, mabi.ctxOff (.xReg i) = BeamcProofs.CertCheck.CutArgLoc.ctxOffXRegs + 8 * i)
    {p : mach_verify.segprod.Prod} {sp : I64} {arP arP' : BeamcCore.Opt.ssa_sym.sym.Arena} {k : U64}
    {xs : alloc.vec.Vec U32} (hx : FunArgs p sp arP arP' k xs.val)
    (hri : p.ri.args.val.map (fun x : U8 => x.val) = arch.cArgs)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {args : alloc.vec.Vec U32}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) (wf : WFC ar')
    (pre : arP'.nodes.val <+: ar'.nodes.val) (no : arP'.overflow = false)
    (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState s.m) ar' st' E ρ φ) (hctx : E.ctx = s.proc.ctxAddr)
    (pin : PinInv p E s.m sp) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = funWord arch mabi s j := by
  obtain ⟨⟨a1, w1, ara, ws, h1, hw1, hxw, e⟩, -⟩ := hx
  obtain ⟨-, r1⟩ := reg_writes hw1
  have g2 := xreg_words_grows hxw
  obtain ⟨hlen, hn, wr⟩ := xreg_words_writes hxw
  have arg : ∀ {i : Nat} {r : U8}, p.ri.args.val[i]? = some r → arch.arg s.m i = s.m.regs r.val := by
    intro i r hr
    have h : arch.cArgs[i]? = some r.val := by rw [← hri, List.getElem?_map, hr]; rfl
    unfold MachEv.Arch.arg
    rw [h]
  have all : ∀ j w, xs.val[j]? = some w →
      Writes (wArena ar') E (Reads.ofState s.m) w (funWord arch mabi s j) := by
    intro j w hj
    rw [e] at hj
    rcases j with _ | j
    · obtain rfl : w1 = w := by simpa using hj
      show Writes _ _ _ _ (arch.arg s.m 1)
      rw [arg h1]
      exact r1 ar' wf (g2.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g2 no) sm E ρ s.m hc.pv pin
    · have hj : ws.val[j]? = some w := by simpa using hj
      obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
      have j16 : j < 16 := by omega
      have w := wr E ρ ar' ⟨wf, sm, hc.pv⟩ pre no s.m j hj'
      have e : xWord mabi s j =
          s.m.mem.readSized (E.ctx + BitVec.ofNat 64 (BeamcProofs.CertCheck.CutArgLoc.ctxOffXRegs + 8 * j)) 8 := by
        rw [xWord_lt (Nat.lt_of_lt_of_le j16 xr), hctx, ← off j j16]
        rfl
      show Writes _ _ _ _ (xWord mabi s j)
      rw [e]
      exact w
  refine BeamcProofs.CertCheck.SameArgs.words_of (Reads.ofState s.m) h ne hc
    (argWord := funWord arch mabi s) fun j hj => all j _ ?_
  rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hj)]
  simp [BeamcProofs.Ssa.deref_val]

/-- The words represent the fun and the arguments, each. -/
theorem funWord_split {arch : MachEv.Arch} {mabi : MachEv.Abi} {s : MachEv.State World} {h : HeapView} {k : Nat}
    {vf : FullVal} {vs : List FullVal}
    (r : ArgsRepr h ((List.range (k + 1)).map (funWord arch mabi s)) (vf :: vs)) :
    FullRepr h (arch.arg s.m 1) vf ∧ ArgsRepr h ((List.range k).map fun i => xWord mabi s i) vs := by
  have e : (List.range (k + 1)).map (funWord arch mabi s) =
      arch.arg s.m 1 :: (List.range k).map fun i => xWord mabi s i := by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    rfl
  rw [e] at r
  unfold ArgsRepr at r ⊢
  simp only [List.forall₂_cons] at r
  exact r

/-! ## The machine at the call -/

section Machine
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **At a `CallRt ApplyFun` C argument 1 and the first `k` x registers represent values**, `k` the count the producer
read before the call, where the walk's invariant holds. -/
theorem applyFun_vals (A : CallAbi P mabi) (F : FnFacts P g) (S : FnStat P mabi sigs g)
    (arch : (P.X g).arch = P.arch) (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .ApplyFun k0)) :
    ∃ (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a2 : U8) (k : U64) (vf : FullVal) (vs : List FullVal),
      s.func = g ∧ c.op = .CallRt .ApplyFun k0 ∧ s.m.pc = c.pos.val ∧ c.pB.ri.args.val.map (·.val) = P.arch.cArgs ∧
      c.pB.ri.args.val[2]? = some a2 ∧ mach_verify.segprod.count_before (P.W g).mf c.pos a2 = ok (some k) ∧
      k.val ≤ 16 ∧
      FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) vf ∧
      ArgsRepr (heapView P.arch P.prog s) ((List.range k.val).map fun i => xWord mabi s i) vs := by
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, hp, tl, hseen, rc, rs⟩ :=
    current_rt (sym := .ApplyFun) (k := k0) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨op0, a2, k, imm0, xs, ro, ar1, which, h2, hk2, hx, gr, hk, -⟩ :=
    applyFun_step I (S.table.noErr ci hs) hc hcop ha tl
  have isF : IsFun op0 := which.imp And.left And.left
  have hri := S.args ci _ c hc
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha hk isF.ne_bifCmp
  obtain ⟨hopE, -, hres, nn⟩ := iter_args hi ha hk
  have hlen : args.val.length = k.val + 1 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good (Reads.ofState s.m) hres).1
    rw [BeamcProofs.Ssa.deref_val] at h
    exact h.trans hx.count
  have grown := (S.grow i pi ci ar0 w0 y psT lits hA ht).trans pre
  obtain ⟨σ1, tr1, -, -, -, md, -, safe, arms⟩ :=
    bar_pair (Reads.ofState s.m) CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [BeamcProofs.CertCheck.BarrierRow.IsArith,
             mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]
           decide))
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_MUL]
           decide))
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_CALL_DIRECT]
           decide))
      (by
        rintro ⟨ho, -⟩
        rw [hopE] at ho
        rcases isF with rfl | rfl <;>
          (simp only [certcheck_mach.path_check.B_PRIM, mach_verify.segprod.B_TAIL_FUN,
             mach_verify.segprod.B_CALL_FUN] at ho
           exact absurd ho (by decide)))
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_BS_START]
           decide))
      (by
        rw [hopE]
        rcases isF with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
             mach_verify.segprod.B_BS_MATCH]
           decide))
      (fun h => absurd (hopE.symm.trans h) isF.ne_tailApply) hb hseen fa nnv
      S.call.lk S.call.lf S.call.stat S.call.small S.edge.wf S.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc) hres nn
      (argWord := funWord P.arch mabi s)
      (fun coh e1 e2 => fun_words A.xr A.hoff hx hri hres nn fa.1 (gr.1.trans grown)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh (e1.trans hctx)
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  obtain ⟨vf, vs, repr⟩ : ∃ vf vs, ArgsRepr (heapView (P.X g).arch (P.X g).prog s)
      ((List.range args.val.length).map (funWord P.arch mabi s)) (vf :: vs) := by
    rcases arms with ⟨b, n, sb, ins, key, r, hbop, -, -, -, -, reads⟩ | ⟨e, -⟩ | ⟨e, -⟩ |
      ⟨-, -, -, b, sb, fn, us, vf, vs, -, repr⟩ | ⟨e, -⟩
    · rcases isF with e | e
      · exact absurd (hbop.symm.trans (hopE.trans (e.trans tailFun_code))) (barrier_key_ne_tailFun r.hkey)
      · obtain ⟨_, _, _, _, hins, -, -⟩ :=
          BeamcProofs.CertCheck.BifVals.key_callFun r.hkey (hbop.symm.trans (hopE.trans (e.trans callFun_code)))
        obtain ⟨_, _, _, vf, vs, -, -, -, mem, ty, rd⟩ :=
          r.callFun (hbop.symm.trans (hopE.trans (e.trans callFun_code))) S.edge.wf md
            (BeamcProofs.SsaSym.Ext.safeFrom_now safe)
        exact ⟨vf, vs, reads.2.1 _ (by intro _ _ _ h; cases hins.symm.trans h) mem ty rd⟩
    · exact absurd (hopE.symm.trans e) isF.ne_bif
    · exact absurd (hopE.symm.trans e) isF.ne_tailApply
    · exact ⟨vf, vs, repr⟩
    · exfalso
      rcases isF with h | h <;> rw [hopE, h] at e <;>
        exact absurd e (by
          simp only [mach_verify.segprod.B_TAIL_FUN, mach_verify.segprod.B_CALL_FUN,
            certcheck_mach.path_check.B_CALL_APPLY]
          decide)
  rw [hlen, arch, F.prog] at repr
  obtain ⟨rf, rv⟩ := funWord_split repr
  exact ⟨c, a2, k, vf, vs, tp.1.trans F.func, hcop, hp, hri, h2, hk2, hx.le, rf, rv⟩

end Machine

/-! ## The guard's `pre` -/

/-- **On every run from the boot state C argument 2 at a `CallRt ApplyFun` is the count the producer read before it**
(`ApplyMfaPreRun.arity_at` for C argument 2). -/
theorem funArity_at {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {f0 : Nat}
    (init : MachEv.Init P.arch mabi P.prog f0 s0) {τ : Traj (edgeW P mabi) s0} {n g : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (hg : (τ.st n).func = g)
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hp : (τ.st n).m.pc = c.pos.val) {k0 : U32} (hcop : c.op = .CallRt .ApplyFun k0)
    (args : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (np : ∀ cal, P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some cal → (P.tbl.row cal).resumes ≠ .poll)
    {a2 : U8} {k : U64} (h1 : c.pB.ri.args.val[2]? = some a2)
    (h2 : mach_verify.segprod.count_before (P.W g).mf c.pos a2 = ok (some k)) :
    P.arch.arg (τ.st n).m 2 = k.bv := by
  obtain ⟨j0, hj0, st, v⟩ := BeamcProofs.RouteB.E2.count_before_value_straight h2
  obtain ⟨mm, lr, hm, -⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
    (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hg code hp hj0.le st
    (fun l h => by
      rw [c.atOp, hcop] at h
      cases h)
    (fun cal h => np cal (by rw [hg, hp]; exact h))
  have e : P.arch.cArgs[2]? = some a2.val := by
    rw [← args, List.getElem?_map, h1]
    rfl
  unfold MachEv.Arch.arg
  rw [e, hm]
  exact v mm lr

/-- **GUARD-PRE at `CallRt ApplyFun`** (`GuardPreRun.RtPre` for that symbol): at every closure call of a followed run
the row's domain holds. Used by `RtOps.rtPre_of`. -/
theorem rtPre_applyFun {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow}
    {sigs : Sigs} {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .ApplyFun)) :
    (P.tbl.row (.rt .ApplyFun)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k0, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .ApplyFun k) := by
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
  rcases here_followed b S hin (Nat.le_refl n) runs H nS nW with ⟨g, body⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  obtain ⟨exportOf, sem, next⟩ : ∃ ex, (P.tbl.row (.rt .ApplyFun)).sem = .applyFun ex ∧
      (P.tbl.row (.rt .ApplyFun)).resumes = .next := by
    obtain ⟨_, _, ex, tbl⟩ := S.tbl
    rw [tbl]
    exact ⟨ex, rfl, rfl⟩
  have F := S.facts g body.1
  have hm := memHere_run b n hin (so.mem n hin)
  obtain ⟨c, a2, k, vf, vs, hf, hcop, hp, hri, h2, hk2, k16, rf, rv⟩ :=
    applyFun_vals S.call F (S.fn g body.1) (S.shared g body.1).1 body hm.al8
      (fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) hop
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  have ar := funArity_at init hin run hf F.code hp hcop hri
    (fun cal h => by
      obtain rfl := Option.some.inj (hc.symm.trans h)
      rw [next]
      exact fun e => by cases e) h2 hk2
  rw [x86] at rf rv ar
  have ar : (MachEv.Arch.x86.arg (τ.st n).m 2).toNat = k.val := by rw [ar]; rfl
  have len : vs.length = k.val := by
    have h := List.Forall₂.length_eq rv
    simpa using h.symm
  have hmax : vs.length ≤ abiReal.xMax := by
    have e : abiReal.xMax = 256 := by simp [abiReal]
    omega
  rw [sem]
  exact ⟨vf, vs, rf, by rw [ar, len], hmax, by rw [len]; exact rv⟩

end BeamcProofs.RouteB.Checker.ApplyFunPreRun
