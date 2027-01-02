import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.RtOutSend

/-!
# A `send`'s row has its domain (GUARD-PRE's `send`; SEND-CALL-RUN; LV)

`GuardPreRun.RtPre` at `CallRt Send` (`rtPre_send`): where a followed run calls it, `RowSem.pre .send` holds: the
destination and the message are values. The machine is at the walk's current call (`CmpOperandsRun.current_rt`), whose
barrier on C arguments 1 and 2 (`RtOutSend.send_step`) the target walk takes (`GuardPreRun.barrier_next`); the source
runs to the paired `Send` row and is not stuck there, so it reads both, and the two words represent them
(`BifVals.bar_pair`).

The consumer is `StepsOwed`'s `RtOps.rtPre_of`, at a `Send` call.
-/

namespace BeamcProofs.RouteB.Checker.SendPreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (bar_pair key_ne_send key_send)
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
open BeamcProofs.RouteB.Checker.RtOutSend (send_step send_words step_send)
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (safeFrom_now)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

section Machine
variable {P : WProg World} {mabi : MachEv.Abi} {sigs : Sigs} {g : Nat} {s : MachEv.State World}

/-- **At a `CallRt Send` C arguments 1 and 2 represent values**, where the walk's invariant holds. -/
theorem send_vals (F : FnFacts P g) (S : FnStat P mabi sigs g)
    (arch : (P.X g).arch = P.arch) (h : AtBody P g s) (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .Send k0)) :
    ∃ vd vm, FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 1) vd ∧
      FullRepr (heapView P.arch P.prog s) (P.arch.arg s.m 2) vm := by
  obtain ⟨-, eC, pin, c0, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  obtain ⟨_, _, _, -, -, ⟨hctx, -⟩, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, -, -, hseen, rc, rs⟩ :=
    current_rt (sym := .Send) (k := k0) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have ha := List.getElem?_eq_getElem hlt
  obtain ⟨a1, a2, npid, nmsg, xs, ro, ar1, arM, arc, h1, h2, r1, r2, hxs, gr, hk, -⟩ :=
    send_step I (S.table.noErr ci hs) hc hcop ha
  have hri := S.args ci _ c hc
  have four : mach_verify.segprod.B_SEND = 4#u32 := by
    unfold mach_verify.segprod.B_SEND
    rfl
  -- the walk takes the barrier
  have cap := I.cap
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, pre⟩ :=
    barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha hk (by
      unfold mach_verify.segprod.B_SEND mach_verify.segprod.B_BIFCMP; decide)
  obtain ⟨hopE, -, hres, nn⟩ := iter_args hi ha hk
  have hlen : args.val.length = 2 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good (Reads.ofState s.m) hres).1
    rw [BeamcProofs.Ssa.deref_val, hxs] at h
    exact h
  have grown := (S.grow i pi ci ar0 w0 y psT lits hA ht).trans pre
  -- the source is at its row
  obtain ⟨σ1, tr1, -, -, -, md, -, safe, arms⟩ :=
    bar_pair (Reads.ofState s.m) CutStepGlue.gcGrows hA ht hpc hs hi hte
      (by
        rw [hopE.trans four]
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)
      (by
        rw [hopE.trans four]
        unfold mach_verify.segprod.B_MUL
        decide)
      (by
        rw [hopE.trans four]
        unfold mach_verify.segprod.B_CALL_DIRECT
        decide)
      (by
        rintro ⟨ho, -⟩
        rw [hopE.trans four] at ho
        unfold certcheck_mach.path_check.B_PRIM at ho
        exact absurd ho (by decide))
      (fun e => absurd (e.symm.trans (hopE.trans four)) (by unfold mach_verify.segprod.B_BS_START; decide))
      (fun e => absurd (e.symm.trans (hopE.trans four)) (by unfold mach_verify.segprod.B_BS_MATCH; decide))
      (fun e => absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)) hb hseen fa nnv
      S.call.lk S.call.lf S.call.stat S.call.small S.edge.wf S.edge.heap (by rw [arch]; exact al8) (by rw [arch]; exact hnc) hres nn
      (argWord := fun j => P.arch.arg s.m (1 + j))
      (fun coh e1 e2 => send_words h1 h2 r1 r2 hxs hri hres nn fa.1 (gr.1.trans grown)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr S.room) fa.2.2.2.1 coh
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, -, -, -, -, -, fin⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  rotate_left
  · exact absurd (e.symm.trans (hopE.trans four)) key_ne_send.2.1
  · exact absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exact absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨dst, pid, msg, reds, rfl, -, hkus⟩ := key_send r.hkey (hbop.symm.trans hopE)
  have ty : BeamcProofs.SsaSym.TyIs (P.X g).f dst .Term ∧ BeamcProofs.SsaSym.TyIs (P.X g).f pid .Term ∧
      BeamcProofs.SsaSym.TyIs (P.X g).f msg .Term := (S.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
  -- where it is not stuck, so it reads its operands
  have hstep := step_send r.code r.hb md r.pc r.hk
  obtain ⟨vs, reads⟩ : ∃ vs, [operand (P.X g).entry pid, operand (P.X g).entry msg].mapM
      (FullSsa.Operand.read σ1.frame.regs) = some vs := by
    cases h : [operand (P.X g).entry pid, operand (P.X g).entry msg].mapM
        (FullSsa.Operand.read σ1.frame.regs) with
    | some vs => exact ⟨vs, rfl⟩
    | none =>
      refine absurd ?_ (safeFrom_now safe)
      rw [hstep]
      simp only [FullSsa.execPrim, h]
  have repr := fin.1 vs (by intros; simp) (by rw [hkus]; exact fun _ h => h)
    (by
      rw [hkus]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ty.2.1
      · obtain rfl := List.mem_singleton.mp hv
        exact ty.2.2)
    (by rw [hkus]; exact reads)
  rw [hlen, arch, F.prog] at repr
  have repr : ArgsRepr (heapView P.arch P.prog s) [P.arch.arg s.m 1, P.arch.arg s.m 2] vs := repr
  cases repr with
  | cons hd rest => cases rest with
    | cons hm _ => exact ⟨_, _, hd, hm⟩

end Machine

/-! ## The guard's `pre` -/

/-- **GUARD-PRE at `CallRt Send`** (`GuardPreRun.RtPre` for that symbol): at every `send` of a followed run the
destination and the message are values. Used by `RtOps.rtPre_of`. -/
theorem rtPre_send {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
    {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .Send)) :
    (P.tbl.row (.rt .Send)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .Send k) := by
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
  have sem : (P.tbl.row (.rt .Send)).sem = .send := by
    obtain ⟨_, _, _, tbl⟩ := S.tbl
    rw [tbl]
    rfl
  obtain ⟨vd, vm, hd, hm⟩ := send_vals (S.facts g body.1) (S.fn g body.1) (S.shared g body.1).1 body
    (memHere_run b n hin (so.mem n hin)).al8
    (by
      have hm := memHere_run b n hin (so.mem n hin)
      exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)) hop
  rw [x86] at hd hm
  rw [sem]
  exact ⟨vd, vm, hd, hm⟩

end BeamcProofs.RouteB.Checker.SendPreRun
