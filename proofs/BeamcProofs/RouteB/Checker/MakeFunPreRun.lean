import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.RtOutMakeFun

/-!
# A `MakeFun` call's row has its domain (GUARD-PRE's `makeFun`; LV)

`GuardPreRun.RtPre` at `CallRt MakeFun` (`rtPre_makeFun`): where a followed run calls it, `RowSem.pre .makeFun` holds.

* **the captures** (`makeFun_vals`): the machine is at the walk's current call (`CmpOperandsRun.current_rt`), whose
  barrier the target walk takes (`GuardPreRun.barrier_next`); the source runs to the paired `MakeFun` row and is not
  stuck there, so it reads its captures, and the first x registers represent them (`BifVals.bar_pair`);
* **the registers and the image** (`MakeFunLinked`, a named premise of the program, like `RtOutMakeFun.MakeFunOk`): on
  every straight run into the call the argument registers name a function of the image, its FunT index and its lambda
  row, over as many captures as the barrier has operands. `Top.CutMakeFun.makeFunLinked_wprog` proves it at a certified
  run's program. That the run into the call is such a run is `CallRun.lineRun_of_init`.

The consumer is `StepsOwed`'s `RtOps.rtPre_of`, at a `MakeFun` call.
-/

namespace BeamcProofs.RouteB.Checker.MakeFunPreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (bar_pair key_makeFun key_ne_makeFun)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open BeamcProofs.RouteB.Checker.CallClause (CallAbi)
open BeamcProofs.RouteB.Checker.CmpOperandsRun (current_rt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (barrier_next iter_args)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBody here_followed)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (MakeFunOk MakeFunSite makeFun_step step_makeFun)
open BeamcProofs.RouteB.Checker.RtOutRun (cast64_inj)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.E2 (LineRun Straight)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView xWord)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The premise -/

/-- **The argument registers `m` name a closure of the image** over `n` captures: argument 1 is the x-entry of a
function with a FunT index, whose lambda row has the arity in argument 2; argument 3 is `n`. -/
def MakeFunArgs (P : WProg World) (m : MState) (n : Nat) : Prop :=
  ∃ f index, P.prog.funcAt (P.arch.arg m 1) = some f ∧ P.prog.funIndexAt f = some index ∧
    (P.arch.arg m 3).toNat = n ∧ (P.arch.arg m 2).toNat < 2 ^ 32 ∧
    P.prog.literals.lambda (P.prog.modAtom f) index (P.arch.arg m 2).toNat n = some (wordU (P.arch.arg m 1))

/-- **The closures the producer accepted are the image's** (named premise, of the program): at every `MakeFun` call `cl`
it accepted, over the barrier's `n` x registers, the argument registers are `MakeFunArgs` on every straight run of the
function's own code into the call. Proved by `Top.CutMakeFun.makeFunLinked_wprog`. -/
def MakeFunLinked (P : WProg World) : Prop :=
  ∀ g, g < P.nfun → ∀ ci m (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci m = some cl →
    ∀ n0 o, cl.op = .CallRt .MakeFun n0 → cl.r = .Ok o → ∃ n : U32,
      (∃ words ar1 ws roots imm, mach_verify.segprod.xreg_words cl.arB n = ok (.Ok words, ar1) ∧
        o = .Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm words roots) ws) ∧
      ∃ j : Nat, j < cl.pos.val ∧ Straight (P.W g).mf.ops.val j cl.pos.val ∧
        ∀ ms : Nat → MState, LineRun (P.W g).mf.ops.val ms j cl.pos.val →
          (ms cl.pos.val).env = P.prog.consts g → MakeFunArgs P (ms cl.pos.val) n.val

/-! ## The captures -/

theorem bar_makeFun_ne : mach_verify.linear.table.BAR_MAKE_FUN ≠ mach_verify.segprod.B_BIFCMP := by
  unfold mach_verify.linear.table.BAR_MAKE_FUN mach_verify.segprod.B_BIFCMP
  decide

section Machine
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **At a `MakeFun` call the first x registers represent values**, as many as the barrier has operands, where the
walk's invariant holds: the walk's current call `cl`, and the values the paired source row reads. -/
theorem makeFun_vals (A : CallAbi P mabi) (F : FnFacts P g) (S : FnStat P mabi sigs g)
    (arch : (P.X g).arch = P.arch) (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .MakeFun k0)) :
    ∃ (ci : Usize) (m : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (o : mach_verify.segprod.Op),
      s.func = g ∧ (P.W g).C ci m = some cl ∧ cl.op = .CallRt .MakeFun k0 ∧ s.m.pc = cl.pos.val ∧ cl.r = .Ok o ∧
      ∀ {f n : U32} {target : FunRef}, MakeFunSite P mabi g cl o f n target →
        ∃ vs, ArgsRepr (heapView P.arch P.prog s) ((List.range n.val).map fun i => xWord mabi s i) vs := by
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, hp, -, hseen, -, -⟩ :=
    current_rt (sym := .MakeFun) (k := k0) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨n', imm0, xs, ro, ws, ar1, arc, hr0, hxw, gr, hk, -⟩ := makeFun_step I (S.table.noErr ci hs) hc hcop ha
  refine ⟨ci, _, c, _, tp.1.trans F.func, hc, hcop, hp, hr0, ?_⟩
  intro f n target M
  -- the premise's barrier is the step's
  obtain ⟨xs', ar1', ws', ro', imm', hxw', himm, ho⟩ := M.bar
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨-, rfl, rfl, rfl⟩, rfl⟩ := ho
  -- the walk takes it
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha hk bar_makeFun_ne
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args hi ha hk
  have hlen : args.val.length = n.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good (Reads.ofState s.m) hres).1
    rw [BeamcProofs.Ssa.deref_val] at h
    exact h.trans (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw').1
  have grown := (S.grow i pi ci ar0 w0 y psT lits hA ht).trans pre
  have six : mach_verify.linear.table.BAR_MAKE_FUN = 6#u32 := by
    unfold mach_verify.linear.table.BAR_MAKE_FUN
    rfl
  -- the source is at its row
  obtain ⟨σ1, tr1, -, -, -, md, -, safe, arms⟩ :=
    bar_pair (Reads.ofState s.m) CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE.trans six]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)
      (by
        rw [hopE.trans six]
        unfold mach_verify.segprod.B_MUL
        decide)
      (by
        rw [hopE.trans six]
        unfold mach_verify.segprod.B_CALL_DIRECT
        decide)
      (by
        rintro ⟨ho, -⟩
        rw [hopE.trans six] at ho
        unfold certcheck_mach.path_check.B_PRIM at ho
        exact absurd ho (by decide))
      (fun e => absurd (e.symm.trans (hopE.trans six)) (by unfold mach_verify.segprod.B_BS_START; decide))
      (fun e => absurd (e.symm.trans (hopE.trans six)) (by unfold mach_verify.segprod.B_BS_MATCH; decide))
      (fun e => absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)) hb hseen fa nnv
      S.call.lk S.call.lf S.call.stat S.call.small S.edge.wf S.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc) hres nn
      (argWord := fun j => xWord mabi s j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words A.xr A.hoff hxw hres nn fa.1
        (gr.1.trans grown) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh (e1.trans hctx))
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, -, -, fin⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  rotate_left
  · exact absurd (e.symm.trans (hopE.trans six)) key_ne_makeFun.2.1
  · exact absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exact absurd (e.symm.trans (hopE.trans six)) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨dst, id0, free, rfl, hkimm, hkus⟩ := key_makeFun r.hkey (hbop.symm.trans hopE)
  have e := hkimm.symm.trans (hbimm.symm.trans (hii.trans himm))
  simp only [List.cons.injEq, and_true] at e
  obtain rfl : id0 = f := cast64_inj e
  subst hkus
  have ty : BeamcProofs.SsaSym.AllTy (P.X g).f key.2.2.val .Term :=
    ((S.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)).2
  -- where it is not stuck, so it reads its captures
  have hstep := step_makeFun r.code r.hb md r.pc r.hk rfl (M.src dst key.2.2 (klen.symm.trans hlen))
  obtain ⟨vs, reads⟩ : ∃ vs, (key.2.2.val.map (operand (P.X g).entry)).mapM
      (FullSsa.Operand.read σ1.frame.regs) = some vs := by
    cases h : (key.2.2.val.map (operand (P.X g).entry)).mapM (FullSsa.Operand.read σ1.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      refine absurd ?_ (safeFrom_now safe)
      rw [hstep]
      simp only [FullSsa.execPrim, h]
  have repr := fin.1 vs (by intros; simp) (fun _ h => h) ty reads
  rw [hlen, arch, F.prog] at repr
  exact ⟨vs, repr⟩

end Machine

/-! ## The guard's `pre` -/

/-- **GUARD-PRE at `CallRt MakeFun`** (`GuardPreRun.RtPre` for that symbol): at every `MakeFun` call of a followed run
the row's domain holds: the argument registers name a closure of the image, and the first x registers represent its
captures. Used by `RtOps.rtPre_of`. -/
theorem rtPre_makeFun {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
    {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) (MF : MakeFunOk P abiReal) (ML : MakeFunLinked P)
    {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .MakeFun)) :
    (P.tbl.row (.rt .MakeFun)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .MakeFun k) := by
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
  obtain ⟨sem, next⟩ : (P.tbl.row (.rt .MakeFun)).sem = .makeFun ∧ (P.tbl.row (.rt .MakeFun)).resumes = .next := by
    obtain ⟨_, _, _, tbl⟩ := S.tbl
    rw [tbl]
    exact ⟨rfl, rfl⟩
  have F := S.facts g body.1
  -- the captures
  obtain ⟨ci, m, cl, o, hf, hC, hcop, hp, hr, vals⟩ :=
    makeFun_vals S.call F (S.fn g body.1) (S.shared g body.1).1 body
      (memHere_run b n hin (so.mem n hin)).al8
      (by
        have hm := memHere_run b n hin (so.mem n hin)
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) hop
  obtain ⟨f, n1, target, M⟩ := MF g body.1 ci m cl hC k o hcop hr
  obtain ⟨vs, hv⟩ := vals M
  -- the registers
  obtain ⟨n2, ⟨words, ar1, ws, roots, imm, hx, ho⟩, j, hj, str, main⟩ := ML g body.1 ci m cl hC k o hcop hr
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  obtain ⟨ms, lr, hm, henv⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
    (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hf F.code hp hj.le str
    (fun l h => by
      rw [cl.atOp, hcop] at h
      cases h)
    (fun cal h => by
      rw [hf, hp] at hc
      obtain rfl := Option.some.inj (hc.symm.trans h)
      rw [next]
      exact fun e => by cases e)
  have args := main ms lr (by rw [← hm]; exact henv)
  rw [← hm] at args
  -- over the same captures
  obtain ⟨words', _, _, _, _, hx', -, ho'⟩ := M.bar
  have ho := ho'.symm.trans ho
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨-, -, rfl, -⟩, -⟩ := ho
  obtain ⟨l1, le16, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx'
  have l2 := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1
  have len : vs.length = n1.val := by
    have h := List.Forall₂.length_eq hv
    simpa using h.symm
  have e2 : n2.val = vs.length := by omega
  obtain ⟨f', index, a1, a2, a3, a4, a5⟩ := args
  rw [e2] at a3 a5
  rw [← len] at hv
  rw [x86] at a1 a3 a4 a5 hv
  rw [sem]
  have big : 16 ≤ abiReal.xMax := by simp [abiReal]
  exact ⟨f', index, vs, a1, a2, a3, by omega, hv, a4, a5⟩

end BeamcProofs.RouteB.Checker.MakeFunPreRun
