import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.E2.T14MakeFunCall

/-!
# A dynamic apply's row has its domain (GUARD-PRE's `applyMfa .terms`; TAIL-APPLY-RUN)

`GuardPreRun.RtPre` at `CallRt ApplyMfa` (`rtPre_applyMfa`): where a followed run calls it, `RowSem.pre` of
`.applyMfa .terms` holds.

* **the module, the function and the arguments** (`applyMfa_vals`): the machine is at the walk's current call
  (`CmpOperandsRun.current_rt`), whose first step is a barrier on C arguments 1 and 2 and the first x registers
  (`applyMfa_step`): `B_TAIL_APPLY` at a tail call, `B_CALL_APPLY` elsewhere. The target walk takes it
  (`GuardPreRun.barrier_next`); the source runs to the paired `TailCallApply` or `CallApply` and is not stuck there, so
  it reads its operands, and the words represent them (`BifVals.bar_pair`);
* **the arity** (`arity_at`): C argument 3 is the count the producer read before the call. The row's domain asks for the
  argument values of `erlang:apply/2,3` and of a builtin (`RowSem.pre`); they are there at any count.

The consumer is `StepsOwed`'s `RtOps.rtPre_of`, at an `ApplyMfa` call.
-/

namespace BeamcProofs.RouteB.Checker.ApplyMfaPreRun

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

/-- The checker's tail-apply barrier is the producer's. -/
theorem tailApply_code : mach_verify.segprod.B_TAIL_APPLY = certcheck_mach.path_check.B_TAIL_APPLY := by
  unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_APPLY
  rfl

/-- The checker's barrier of a dynamic apply that is no tail call is the producer's. -/
theorem callApply_code : mach_verify.segprod.B_CALL_APPLY = certcheck_mach.path_check.B_CALL_APPLY := by
  unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_APPLY
  rfl

/-- The barrier of a dynamic apply, tail or not. -/
def IsApply (op : U32) : Prop := op = mach_verify.segprod.B_TAIL_APPLY ∨ op = mach_verify.segprod.B_CALL_APPLY

theorem IsApply.ne_bifCmp {op : U32} (h : IsApply op) : op ≠ mach_verify.segprod.B_BIFCMP := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_BIFCMP
    decide
  · unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_BIFCMP
    decide

theorem IsApply.ne_send {op : U32} (h : IsApply op) : op ≠ certcheck_mach.path_check.B_SEND := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_SEND
    decide
  · unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_SEND
    decide

theorem IsApply.ne_bif {op : U32} (h : IsApply op) : op ≠ certcheck_mach.path_check.B_CALL_BIF := by
  rcases h with rfl | rfl
  · unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_CALL_BIF
    decide
  · unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_CALL_BIF
    decide

/-- **The argument nodes of a dynamic apply's barrier**, as the producer `p` read them at the stack offset `sp`:
argument registers 1 and 2, then the first `k` x registers. `ar`, `ar'`: its arena before and after. -/
structure ApplyArgs (p : mach_verify.segprod.Prod) (sp : I64) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (k : U64)
    (args : List U32) : Prop where
  read : ∃ a1 a2 w1 w2 ara arb xs, p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧
    mach_verify.segprod.reg p ar a1 sp = ok (w1, ara) ∧ mach_verify.segprod.reg p ara a2 sp = ok (w2, arb) ∧
    mach_verify.segprod.xreg_words arb (UScalar.cast .U32 k) = ok (.Ok xs, ar') ∧ args = w1 :: w2 :: xs.val
  le : k.val ≤ 16

namespace ApplyArgs
variable {p : mach_verify.segprod.Prod} {sp : I64} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {k : U64}
  {args : List U32}

theorem count (h : ApplyArgs p sp ar ar' k args) : args.length = k.val + 2 := by
  obtain ⟨⟨_, _, _, _, _, _, xs, -, -, -, -, hx, rfl⟩, le⟩ := h
  have l := (xreg_words_writes hx).1
  have e : (UScalar.cast .U32 k).val = k.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  simp only [List.length_cons]
  omega

end ApplyArgs

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- **A `CallRt ApplyMfa` is a tail resolver's call**, or it hands its barrier back and the ops after it are a
resolver's. -/
theorem applyMfa_cases (hc : W.C ci j = some c) (ne : NoErr (W.C ci)) {k0 : U32} (hop : c.op = .CallRt .ApplyMfa k0) :
    TailRes W c ∨ ((∃ imm args roots ws,
        c.r = .Ok (.Step (.Barrier mach_verify.segprod.B_CALL_APPLY imm args roots) ws)) ∧
      (mach_verify.segprod.resolver_call_at c.pB W.mf c.pos = ok true ∨
        mach_verify.segprod.resolver_handler_call_at c.pB W.mf c.pos = ok true)) := by
  rcases EventTgt.rt_answer hc ne (.inl ⟨.ApplyMfa, k0, hop, by nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩
  · have e := c.eq
    rw [hr, hop] at e
    obtain ⟨hs, -, -, imm, args, roots, eq⟩ := one_op_applyMfa_step e
    exact .inr ⟨⟨_, _, _, _, hr.trans (congrArg core.result.Result.Ok eq)⟩, hs⟩
  · exact .inl (EventTgt.tailRes_of hr (.inr (.inl ⟨_, hop⟩)))

/-- **The first step of a `CallRt ApplyMfa`**: the count it read before the call, and its barrier on
the module, the function and the first x registers; the locations it writes and its roots, `q` the producer as they were
read. The barrier says whether the call is a tail call's. -/
theorem applyMfa_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {k0 : U32} (hop : c.op = .CallRt .ApplyMfa k0) (ha : steps[j]? = some a)
    (tl : TailRes W c → j = c.pB.steps.val.length) :
    ∃ op0 a3 k imm xs roots ar1, ((op0 = mach_verify.segprod.B_TAIL_APPLY ∧ TailRes W c) ∨
        (op0 = mach_verify.segprod.B_CALL_APPLY ∧ ∃ ws, c.r = .Ok (.Step (.Barrier op0 imm xs roots) ws))) ∧
      c.pB.ri.args.val[3]? = some a3 ∧
      mach_verify.segprod.count_before W.mf c.pos a3 = ok (some k) ∧
      ApplyArgs c.pB c.sp c.arB ar1 k xs.val ∧ Grows ar1 W.arF ∧
      a.kind = .Barrier op0 imm xs roots ∧ (imm.val = [] ∨ imm.val = [1#u64]) ∧
      ∃ (q : mach_verify.segprod.Prod) (r0 : U8) (rets : Slice U32) (ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena),
        q.ri = c.pB.ri ∧ c.pB.ri.rets.val[0]? = some r0 ∧ rets.val = [UScalar.cast .U32 r0] ∧
        mach_verify.segprod.call_clobbers q ar1 rets = ok (a.writes, ar2) ∧
        mach_verify.segprod.call_roots q W.mf ar2 c.pos c.sp = ok (roots, ar3) ∧ Grows ar3 W.arF := by
  have count16 : ∀ {k : U64}, ¬ k > UScalar.cast .U64 abi.CTX_X_REG_COUNT → k.val ≤ 16 := by
    intro k kx
    have bank : abi.CTX_X_REG_COUNT.val = 16 := by unfold abi.CTX_X_REG_COUNT; rfl
    have c16 : (UScalar.cast .U64 abi.CTX_X_REG_COUNT).val = 16 := by rw [UScalar.cast_val_eq, bank] <;> rfl
    have : ¬ k.val > (UScalar.cast .U64 abi.CTX_X_REG_COUNT).val := kx
    omega
  have e := c.eq
  rcases applyMfa_cases hc ne hop with hT | ⟨⟨imm0, args0, roots0, ws0, hr⟩, -⟩
  swap
  · -- no tail call
    rw [hr, hop] at e
    obtain ⟨hbr, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_applyMfa e
    rcases hbr with ⟨-, -, h1⟩ | ⟨-, -, hcall, -, -⟩ | ⟨-, hcall, -, -⟩
    · exact absurd rfl (apply_mfa_tail_nst h1 _ _)
    · -- handler call (`apply_handler_call`)
      unfold mach_verify.segprod.apply_handler_call at hcall
      obtain ⟨ia, hia, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
      obtain ⟨a3, ha3, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
      obtain ⟨ok, hk, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
      cases ok with
      | none => cases Result.ok_injective hcall
      | some k =>
        dsimp only at hcall
        obtain ⟨i2, hi2, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        split at hcall
        · cases Result.ok_injective hcall
        rename_i kx
        have hi2e : i2 = UScalar.cast .U64 abi.CTX_X_REG_COUNT := by simpa [lift] using hi2.symm
        subst hi2e
        obtain ⟨sp1, hsp1, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨q3, hq3, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨sp2, hsp2, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨sb, hsb, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        split at hcall
        swap
        · cases Result.ok_injective hcall
        obtain ⟨i6, hi6, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨⟨raw, ar1⟩, haw, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨cf, hcf, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        have hi6e : i6 = UScalar.cast .U32 k := by simpa [lift] using hi6.symm
        subst hi6e
        rcases BeamcProofs.RouteB.E2.branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨e', rfl, rfl⟩
        swap
        · exfalso
          try dsimp only at hcall
          obtain ⟨_, hr', hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
          have e' := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at e'
          rw [e'.1] at hr'
          exact BeamcProofs.RouteB.E2.from_residual_not_ok hr'
        have hia3 : ia.val = 3 := by
          have := BeamcProofs.RouteB.E2.uadd_val' hia
          simpa [show (2#usize : Usize).val = 2 from rfl, show (1#usize : Usize).val = 1 from rfl] using this
        have ha3' := BeamcProofs.RouteB.E2.vidx_some ha3
        rw [hia3] at ha3'
        obtain ⟨a1, a2, w1, w2, xs, ara, arb, ha1, ha2, hw1, hw2, hx, hav⟩ :=
          (BeamcProofs.RouteB.E2.apply_words_ok haw).1 rfl
        obtain ⟨r8, hr8, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨r32, hr32, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨rets, hrets, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨⟨ws, ar2⟩, hcc, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨⟨roots, ar3⟩, hcr, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        obtain ⟨imm1, himm1, hcall⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcall
        have hres_e := Result.ok_injective hcall
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq,
          opt_verify.seg.StepKind.Barrier.injEq, true_and] at hres_e
        obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, hpA, harA⟩ := hres_e
        have r32e : r32 = UScalar.cast .U32 r8 := by simpa [lift] using hr32.symm
        subst r32e
        have hretse : rets = Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r8]) := by
          simpa [lift] using hrets.symm
        subst hretse
        obtain ⟨hk', g, hw⟩ := GuardPreRun.kind_of_step I hc ha hr (by rw [← hpA])
        have himmv : imm1.val = [1#u64] := by
          unfold mach_verify.segprod.one at himm1
          have h1 : 1 ≤ Std.U32.max ∨ 1 ≤ Std.Usize.max := .inl (by scalar_tac)
          simp [alloc.vec.Vec.new, alloc.vec.Vec.push, h1] at himm1
          rw [← himm1]; rfl
        exact ⟨_, a3, k, _, _, _, ar1, .inr ⟨rfl, _, hr⟩, ha3', hk,
          ⟨⟨a1, a2, w1, w2, ara, arb, xs, ha1, ha2, hw1, hw2, hx, hav⟩, count16 kx⟩,
          ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans (harA ▸ g), hk', .inr himmv,
          c.pA, r8, _, ar2, c.arA, by rw [← hpA], BeamcProofs.RouteB.E2.vidx_some hr8, rfl,
          by rw [← hpA, ← hw]; exact hcc, by rw [← hpA, ← harA]; exact hcr, harA ▸ g⟩
    · -- normal call (`apply_call`)
      obtain ⟨a1, a2, a3, k, h1, h2, h3, hk, kx, hpA, -, w1, w2, xs, args, roots, r8, ara, arb, ar1, ar2, hw1, hw2,
        hx, hargs, hr8, hcc, hcr, eq⟩ := BeamcProofs.RouteB.E2.apply_mfa_call_ok hcall
      obtain ⟨hk', g, hw⟩ := GuardPreRun.kind_of_step I hc ha hr (by rw [hpA])
      simp only [opt_verify.seg.StepKind.Barrier.injEq, true_and] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨_, a3, k, _, _, _, ar1, .inr ⟨rfl, _, hr⟩, h3, hk,
        ⟨⟨a1, a2, w1, w2, ara, arb, xs, h1, h2, hw1, hw2, hx, hargs⟩, count16 kx⟩,
        ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g, hk', .inl (by simp [alloc.vec.Vec.new]),
        c.pA, r8, _, ar2, c.arA, by rw [hpA], hr8, rfl, by rw [← hw]; exact hcc, hcr, g⟩
  have hr := hT.1
  have hj := tl hT
  rw [hr, hop] at e
  obtain ⟨a1, a2, a3, k, h1, h2, h3, hk, kx, -, -, -, w1, w2, xs, args, roots, ws, _, _, r8, _, _, _, _, _,
    ara, arb, ar1, ar2, ar3, ar4, hw1, hw2, hx, hargs, hr8, hcc, hcr, hfw, -, hi, -, -, -, -, -, s0, -⟩ :=
    BeamcProofs.RouteB.E2.apply_mfa_tail_ok (one_op_applyMfa_done e).1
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
    exact ⟨_, a3, k, _, args, roots, ar1, .inl ⟨rfl, hT⟩, h3, hk,
      ⟨⟨a1, a2, w1, w2, ara, arb, xs, h1, h2, hw1, hw2, hx, hargs⟩, k16⟩,
      ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g3,
      kind_of_skel same.1 (fun _ _ _ h => by cases h), by simp [alloc.vec.Vec.new],
      c.pB, r8, _, ar2, ar3, rfl, hr8, rfl,
      by rw [← hw]; exact hcc, hcr, g3⟩

end Producer

/-! ## The words -/

/-- **The words of a dynamic apply's operands**: the module and the function in C arguments 1 and 2, the arguments in
the x registers. -/
def applyWord (arch : MachEv.Arch) (mabi : MachEv.Abi) (s : MachEv.State World) : Nat → BitVec 64
  | 0 => arch.arg s.m 1
  | 1 => arch.arg s.m 2
  | j + 2 => xWord mabi s j

/-- **`words` at a dynamic tail apply** (`SameArgs.bifDirect_words`, `SameArgs.resolver_words`): argument node `j` of
the barrier holds `applyWord j`. -/
theorem apply_words {arch : MachEv.Arch} {mabi : MachEv.Abi} {s : MachEv.State World} (xr : 16 ≤ mabi.xRegs)
    (off : ∀ i < 16, mabi.ctxOff (.xReg i) = BeamcProofs.CertCheck.CutArgLoc.ctxOffXRegs + 8 * i)
    {p : mach_verify.segprod.Prod} {sp : I64} {arP arP' : BeamcCore.Opt.ssa_sym.sym.Arena} {k : U64}
    {xs : alloc.vec.Vec U32} (hx : ApplyArgs p sp arP arP' k xs.val)
    (hri : p.ri.args.val.map (fun x : U8 => x.val) = arch.cArgs)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {args : alloc.vec.Vec U32}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) (wf : WFC ar')
    (pre : arP'.nodes.val <+: ar'.nodes.val) (no : arP'.overflow = false)
    (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState s.m) ar' st' E ρ φ) (hctx : E.ctx = s.proc.ctxAddr)
    (pin : PinInv p E s.m sp) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = applyWord arch mabi s j := by
  obtain ⟨⟨a1, a2, w1, w2, ara, arb, ws, h1, h2, hw1, hw2, hxw, e⟩, -⟩ := hx
  obtain ⟨-, r1⟩ := reg_writes hw1
  obtain ⟨g2, r2⟩ := reg_writes hw2
  have g3 := xreg_words_grows hxw
  have g23 := BeamcProofs.CertCheck.LiveWalk.grows_trans g2 g3
  obtain ⟨hlen, hn, wr⟩ := xreg_words_writes hxw
  -- an argument register's word
  have arg : ∀ {i : Nat} {r : U8}, p.ri.args.val[i]? = some r → arch.arg s.m i = s.m.regs r.val := by
    intro i r hr
    have h : arch.cArgs[i]? = some r.val := by rw [← hri, List.getElem?_map, hr]; rfl
    unfold MachEv.Arch.arg
    rw [h]
  have all : ∀ j w, xs.val[j]? = some w →
      Writes (wArena ar') E (Reads.ofState s.m) w (applyWord arch mabi s j) := by
    intro j w hj
    rw [e] at hj
    rcases j with _ | _ | j
    · obtain rfl : w1 = w := by simpa using hj
      show Writes _ _ _ _ (arch.arg s.m 1)
      rw [arg h1]
      exact r1 ar' wf (g23.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g23 no) sm E ρ s.m hc.pv pin
    · obtain rfl : w2 = w := by simpa using hj
      show Writes _ _ _ _ (arch.arg s.m 2)
      rw [arg h2]
      exact r2 ar' wf (g3.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3 no) sm E ρ s.m hc.pv pin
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
    (argWord := applyWord arch mabi s) fun j hj => all j _ ?_
  rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.deref_val] using hj)]
  simp [BeamcProofs.Ssa.deref_val]

/-- The words represent the module, the function and the arguments, each. -/
theorem applyWord_split {arch : MachEv.Arch} {mabi : MachEv.Abi} {s : MachEv.State World} {h : HeapView} {k : Nat}
    {vm vf : FullVal} {vs : List FullVal}
    (r : ArgsRepr h ((List.range (k + 2)).map (applyWord arch mabi s)) (vm :: vf :: vs)) :
    FullRepr h (arch.arg s.m 1) vm ∧ FullRepr h (arch.arg s.m 2) vf ∧
      ArgsRepr h ((List.range k).map fun i => xWord mabi s i) vs := by
  have e : (List.range (k + 2)).map (applyWord arch mabi s) =
      arch.arg s.m 1 :: arch.arg s.m 2 :: (List.range k).map fun i => xWord mabi s i := by
    rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    rfl
  rw [e] at r
  unfold ArgsRepr at r ⊢
  simp only [List.forall₂_cons] at r
  exact r

/-! ## The machine at the call -/

section Machine
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **At a `CallRt ApplyMfa` C arguments 1 and 2 and the first `k` x registers represent values**, `k` the count the
producer read before the call, where the walk's invariant holds. -/
theorem applyMfa_vals (A : CallAbi P mabi) (F : FnFacts P g) (S : FnStat P mabi sigs g)
    (arch : (P.X g).arch = P.arch) (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .ApplyMfa k0)) :
    ∃ (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a3 : U8) (k : U64) (vm vf : FullVal) (vs : List FullVal),
      s.func = g ∧ c.op = .CallRt .ApplyMfa k0 ∧ s.m.pc = c.pos.val ∧ c.pB.ri.args.val.map (·.val) = P.arch.cArgs ∧
      c.pB.ri.args.val[3]? = some a3 ∧ mach_verify.segprod.count_before (P.W g).mf c.pos a3 = ok (some k) ∧
      FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) vm ∧
      FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 2) vf ∧
      ArgsRepr (heapView P.arch P.prog s) ((List.range k.val).map fun i => xWord mabi s i) vs := by
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, hp, tl, hseen, rc, rs⟩ :=
    current_rt (sym := .ApplyMfa) (k := k0) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨op0, a3, k, imm0, xs, ro, ar1, which, h3, hk3, hx, gr, hk, himm0, -⟩ :=
    applyMfa_step I (S.table.noErr ci hs) hc hcop ha tl
  have isA : IsApply op0 := which.imp And.left And.left
  have hri := S.args ci _ c hc
  -- the walk takes the barrier
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha hk isA.ne_bifCmp
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha hk
  have hlen : args.val.length = k.val + 2 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good (Reads.ofState s.m) hres).1
    rw [BeamcProofs.Ssa.deref_val] at h
    exact h.trans hx.count
  have grown := (S.grow i pi ci ar0 w0 y psT lits hA ht).trans pre
  -- the source is at its `TailCallApply` or `CallApply`
  obtain ⟨σ1, tr1, -, -, -, md, -, safe, arms⟩ :=
    bar_pair (Reads.ofState s.m) CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE]
        rcases isA with rfl | rfl <;>
          (simp only [BeamcProofs.CertCheck.BarrierRow.IsArith,
             mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_CALL_APPLY,
             mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB]
           decide))
      (by
        rw [hopE]
        rcases isA with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_CALL_APPLY,
             mach_verify.segprod.B_MUL]
           decide))
      (by
        rw [hopE]
        rcases isA with rfl | rfl <;>
          (simp only [mach_verify.segprod.B_TAIL_APPLY, mach_verify.segprod.B_CALL_APPLY,
             mach_verify.segprod.B_CALL_DIRECT]
           decide))
      (by
        rintro ⟨ho, -⟩
        rw [hopE] at ho
        rcases isA with rfl | rfl <;>
          (simp only [certcheck_mach.path_check.B_PRIM, mach_verify.segprod.B_TAIL_APPLY,
             mach_verify.segprod.B_CALL_APPLY] at ho
           exact absurd ho (by decide)))
      (fun _ => hii.trans himm0) hb hseen fa nnv
      S.call.lk S.call.lf S.call.stat S.call.small S.edge.wf S.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc) hres nn
      (argWord := applyWord P.arch mabi s)
      (fun coh e1 e2 => apply_words A.xr A.hoff hx hri hres nn fa.1 (gr.1.trans grown)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh (e1.trans hctx)
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  obtain ⟨vm, vf, vs, repr⟩ : ∃ vm vf vs, ArgsRepr (heapView (P.X g).arch (P.X g).prog s)
      ((List.range args.val.length).map (applyWord P.arch mabi s)) (vm :: vf :: vs) := by
    rcases arms with ⟨b, n, sb, ins, key, r, hbop, -, -, -, -, reads⟩ | ⟨e, -⟩ |
      ⟨-, -, -, b, sb, m, fn, us, vm, vf, vs, -, repr⟩ | ⟨e, -⟩ |
      ⟨-, -, b, k, sb, dst, m, fn, bargs, vs, hlen_b, -, -, repr, rm0, rf0⟩
    · rcases isA with e | e
      · exact absurd (hbop.symm.trans (hopE.trans (e.trans tailApply_code))) (barrier_key_ne_tail r.hkey)
      · obtain ⟨dst, m, fn, us, fail, hins, -, hus⟩ :=
          BeamcProofs.CertCheck.BifVals.key_callApply r.hkey (hbop.symm.trans (hopE.trans (e.trans callApply_code)))
        have ns := BeamcProofs.SsaSym.Ext.safeFrom_now safe
        have hstep : ∃ vm vf vs,
            (BeamcProofs.Spec.FullSsa.Operand.read σ1.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m) = some vm) ∧
            (BeamcProofs.Spec.FullSsa.Operand.read σ1.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn) = some vf) ∧
            ((us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM (BeamcProofs.Spec.FullSsa.Operand.read σ1.frame.regs) = some vs) ∧
            (∀ u ∈ m :: fn :: us.val, u ∈ BeamcProofs.SsaSym.Ext.symOperands ins) ∧
            BeamcProofs.SsaSym.AllTy (P.X g).f (m :: fn :: us.val) .Term := by
          cases fail with
          | none =>
            obtain ⟨_, _, _, _, vm, vf, vs, cr, hins', -, mem, ty, rd⟩ :=
              r.callApply (hbop.symm.trans (hopE.trans (e.trans callApply_code))) (by rw [hins]; nofun) S.edge.wf md ns
            rw [hins] at hins'
            cases hins'
            exact ⟨vm, vf, vs, cr.mod, cr.func, cr.args, by rw [hus] at mem; exact mem, by rw [hus] at ty; exact ty⟩
          | some eg =>
            obtain ⟨blk, rws, hb', hbe, hcode⟩ := r.code
            obtain rfl : sb = blk := Option.some.inj (r.hb.symm.trans hb')
            obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
            obtain ⟨rw', hrw, lowered⟩ := fwd _ _ (hins ▸ r.hk)
            have hst := BeamcProofs.SsaSym.Ext.step_at (runtime := (P.X g).runtime) (by rw [md, r.pc]; exact hcode _ rw' hrw)
            rw [hst] at ns
            unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt at lowered
            rw [show BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge (.CallApply dst m fn us (some eg)) =
              some (.CallApply dst m fn us none, eg) from rfl] at lowered
            dsimp only at lowered
            cases het : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget (P.X g).f (P.X g).base eg with
            | none =>
              rw [het] at lowered
              simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.bifFailure] at lowered
            | some hnd =>
              rw [het] at lowered
              have hrw_eq : rw' = .ext (.caughtCall
                (.callApply (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m)
                  (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn)
                  (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry))
                  (.keep (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X g).entry dst))) hnd) := by
                simpa [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] using lowered.symm
              rw [hrw_eq] at ns
              unfold BeamcProofs.Spec.FullSsa.exec at ns
              dsimp only [BeamcProofs.Spec.FullSsa.execExt] at ns
              split at ns
              · exact absurd rfl ns
              · cases hm : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry m).read σ1.frame.regs with
                | none => simp [BeamcProofs.Spec.FullSsa.execTerm, hm, BeamcProofs.Spec.FullSsa.finishCaughtCall] at ns
                | some vm =>
                  cases hf : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry fn).read σ1.frame.regs with
                  | none => simp [BeamcProofs.Spec.FullSsa.execTerm, hm, hf, BeamcProofs.Spec.FullSsa.finishCaughtCall] at ns
                  | some vf =>
                    cases hr : (us.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand (P.X g).entry)).mapM
                        (BeamcProofs.Spec.FullSsa.Operand.read σ1.frame.regs) with
                    | none => simp [BeamcProofs.Spec.FullSsa.execTerm, hm, hf, hr, BeamcProofs.Spec.FullSsa.finishCaughtCall] at ns
                    | some vs =>
                      have ty := BeamcProofs.CertCheck.SameArgs.callApply_types S.edge.wf r.hb (hins ▸ r.hk)
                      exact ⟨vm, vf, vs, rfl, rfl, rfl,
                        fun u hu => by
                          rw [hins]
                          simp only [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands,
                            List.mem_cons] at hu ⊢
                          rcases hu with rfl | rfl | hu
                          · simp
                          · simp
                          · simp [hu],
                        ty.2⟩
        obtain ⟨vm, vf, vs, rm, rf, rd, mem, ty⟩ := hstep
        exact ⟨vm, vf, vs, reads.2.1 _ (by rw [hins]; intro _ _ _; nofun)
          (by rw [hus]; exact mem) (by rw [hus]; exact ty) (by rw [hus]; simp [List.mapM_cons, rm, rf, rd])⟩
    · exact absurd (hopE.symm.trans e) isA.ne_bif
    · exact ⟨vm, vf, vs, repr⟩
    · exfalso
      rcases isA with h | h <;> rw [hopE, h] at e <;>
        first
        | exact absurd e (by unfold mach_verify.segprod.B_TAIL_APPLY certcheck_mach.path_check.B_TAIL_FUN; decide)
        | exact absurd e (by unfold mach_verify.segprod.B_CALL_APPLY certcheck_mach.path_check.B_TAIL_FUN; decide)
    · refine ⟨.atom m.val, .atom fn.val, vs, ?_⟩
      rw [hlen_b]
      have hrange : (List.range (bargs.val.length + 2)).map (applyWord P.arch mabi s) =
          applyWord P.arch mabi s 0 :: applyWord P.arch mabi s 1 ::
            (List.range bargs.val.length).map (fun j => applyWord P.arch mabi s (2 + j)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map,
            List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Function.comp_def, Nat.zero_add, Nat.reduceAdd, List.map_map]
        congr 2; apply List.map_congr_left; intro j _; congr 1; omega
      rw [hrange]
      exact .cons rm0 (.cons rf0 repr)
  rw [hlen, arch, F.prog] at repr
  obtain ⟨rm, rf, rv⟩ := applyWord_split repr
  exact ⟨c, a3, k, vm, vf, vs, tp.1.trans F.func, hcop, hp, hri, h3, hk3, rm, rf, rv⟩

end Machine

/-! ## The guard's `pre` -/

/-- **On every run from the boot state C argument 3 at a `CallRt ApplyMfa` is the count the producer read before it**
(`GuardPreRun.arg1_at` for that argument). -/
theorem arity_at {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {f0 : Nat}
    (init : MachEv.Init P.arch mabi P.prog f0 s0) {τ : Traj (edgeW P mabi) s0} {n g : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (hg : (τ.st n).func = g)
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hp : (τ.st n).m.pc = c.pos.val) {k0 : U32} (hcop : c.op = .CallRt .ApplyMfa k0)
    (args : c.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (np : ∀ cal, P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some cal → (P.tbl.row cal).resumes ≠ .poll)
    {a3 : U8} {k : U64} (h1 : c.pB.ri.args.val[3]? = some a3)
    (h2 : mach_verify.segprod.count_before (P.W g).mf c.pos a3 = ok (some k)) :
    P.arch.arg (τ.st n).m 3 = k.bv := by
  obtain ⟨j0, hj0, st, v⟩ := BeamcProofs.RouteB.E2.count_before_value_straight h2
  obtain ⟨mm, lr, hm, -⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
    (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hg code hp hj0.le st
    (fun l h => by
      rw [c.atOp, hcop] at h
      cases h)
    (fun cal h => np cal (by rw [hg, hp]; exact h))
  have e : P.arch.cArgs[3]? = some a3.val := by
    rw [← args, List.getElem?_map, h1]
    rfl
  unfold MachEv.Arch.arg
  rw [e, hm]
  exact v mm lr

/-- **GUARD-PRE at `CallRt ApplyMfa`** (`GuardPreRun.RtPre` for that symbol): at every dynamic apply of a followed run
the row's domain holds: the module and the function are terms, and the x registers of the arguments represent values, as
`erlang:apply/2,3` and a builtin ask. Used by `RtOps.rtPre_of`. -/
theorem rtPre_applyMfa {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow}
    {sigs : Sigs} {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .ApplyMfa)) :
    (P.tbl.row (.rt .ApplyMfa)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k0, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .ApplyMfa k) := by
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
  obtain ⟨exportOf, sem, next⟩ : ∃ ex, (P.tbl.row (.rt .ApplyMfa)).sem = .applyMfa .terms ex ∧
      (P.tbl.row (.rt .ApplyMfa)).resumes = .next := by
    obtain ⟨_, _, ex, tbl⟩ := S.tbl
    rw [tbl]
    exact ⟨ex, rfl, rfl⟩
  have F := S.facts g body.1
  have hm := memHere_run b n hin (so.mem n hin)
  obtain ⟨c, a3, k, vm, vf, vs, hf, hcop, hp, hri, h3, hk3, rm, rf, rv⟩ :=
    applyMfa_vals S.call F (S.fn g body.1) (S.shared g body.1).1 body hm.al8
      (fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) hop
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  have ar := arity_at init hin run hf F.code hp hcop hri
    (fun cal h => by
      obtain rfl := Option.some.inj (hc.symm.trans h)
      rw [next]
      exact fun e => by cases e) h3 hk3
  rw [x86] at rm rf rv ar
  have ar : (MachEv.Arch.x86.arg (τ.st n).m 3).toNat = k.val := by rw [ar]; rfl
  rw [sem]
  refine ⟨vm, vf, rm, rf, fun modAtom funAtom _ _ _ => ?_⟩
  rw [ar]
  by_cases unwraps : P.prog.isApply modAtom funAtom k.val = true
  · rw [if_pos unwraps]
    exact ⟨vs, rv⟩
  · rw [if_neg unwraps]
    exact ⟨fun h => unwraps (MachEv.Prog.isApply_iff.mpr h), fun _ => ⟨vs, rv⟩⟩

end BeamcProofs.RouteB.Checker.ApplyMfaPreRun
