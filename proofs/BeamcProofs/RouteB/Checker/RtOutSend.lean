import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.RtOutResolver

/-!
# What a `send` did, on the run (`StepFacts.out` at `Send`; WHOLE-STEP, SEND-CALL-RUN; LV)

At a `.rtcall` step whose call is `CallRt Send` the machine sends its third C argument to its second, and the source,
some signal fetches behind, sends the same message to the same destination at its `Send` row (`send_pair`).

`out_send` is what the call did: it returned, the message in the return register (`RtcallClause.RtOut.returned`), or it
failed and the exception leaves the frame (`RtOut.send`, `ArithSite`). A send has one outcome on both sides (`BifLink.apart`,
FETCH-APART's `send`), and both have sent, so the machine is as many fetches ahead as before (`effect_of_send`). The row
does not collect: the caller's roots, homes and entry words stay (`CalleeRun.rootsMove_nc`, `GcRun.homeCsr_row`), while
the barrier is one that does.

Named premise: `SendCode`, the check after each `send` and the block it goes to.
-/

namespace BeamcProofs.RouteB.Checker.RtOutSend

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BifVals (bar_pair key_ne_send key_send)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.WorldAhead (Ahead argsRepr_functional effect_of_send)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barHere_of_run barTgt_back barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.CallResume (NotArith facts_next seen_back)
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr saveLayout_x86)
open BeamcProofs.RouteB.Checker.CalleeRun (SiteOk)
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers RowThrows unwind_noHandler)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens entry_inline row_run)
open BeamcProofs.RouteB.Checker.GuardPreRun (iter_args kind_of_step)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp hands_barrier)
open BeamcProofs.RouteB.Checker.RtcallArm (Answered)
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink bar_here held_core not_atTail runs_core)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr heapView xWord)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep RowsAt step_at safeFrom_next safeFrom_now)
open BeamcProofs.SsaSym.W (Reads WEnv)
open BeamcProofs.Top (InLen stepEnds)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The producer's step -/

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {j : Nat} {c : Call W.mf W.sigs W.atoms} {a : SymStep}

/-- **The step of a `CallRt Send`**: its barrier on the second and third C arguments, the locations it writes and its
roots. -/
theorem send_step (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some c) {n0 : U32} (hop : c.op = .CallRt .Send n0) (ha : steps[j]? = some a) :
    ∃ (a1 a2 : U8) (pid msg : U32) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (ar1 ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena),
      c.pB.ri.args.val[1]? = some a1 ∧ c.pB.ri.args.val[2]? = some a2 ∧
      mach_verify.segprod.reg c.pB c.arB a1 c.sp = ok (pid, ar1) ∧
      mach_verify.segprod.reg c.pB ar1 a2 c.sp = ok (msg, ar2) ∧ xs.val = [pid, msg] ∧ Grows ar2 W.arF ∧
      a.kind = .Barrier mach_verify.segprod.B_SEND (alloc.vec.Vec.new U64) xs ro ∧
      mach_verify.segprod.call_clobbers c.pB ar2
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 c.pB.ri.cret])) = ok (a.writes, ar3) ∧
      mach_verify.segprod.call_roots c.pB W.mf ar3 c.pos c.sp = ok (ro, c.arA) ∧ Grows c.arA W.arF := by
  obtain ⟨hp, op, imm, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inl ⟨.Send, n0, hop, .inl rfl⟩)
  have e := c.eq
  rw [hr, hop] at e
  obtain ⟨-, -, a1, a2, pid, msg, ar1, ar2, xs', ws', ar3, ro', h1, h2, r1, r2, hcc, hcr, hxs, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_send e
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨hk, g, hw⟩ := kind_of_step I hc ha hr (by rw [hp])
  exact ⟨a1, a2, pid, msg, xs, roots, ar1, ar2, ar3, h1, h2, r1, r2, hxs,
    ((call_clobbers_grows hcc).trans (call_roots_grows hcr)).trans g, hk, by rw [← hw]; exact hcc, hcr, g⟩

/-- **`words` at a `send`**: the barrier's argument nodes hold the second and the third C argument. `hri`: the producer's
argument registers are the machine's (`CutArgLoc.reg_info_args`). -/
theorem send_words {arch : Arch} {p : mach_verify.segprod.Prod} {s : I64} {a1 a2 : U8} {pid msg : U32}
    {xs : alloc.vec.Vec U32} {arB ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} (h1 : p.ri.args.val[1]? = some a1)
    (h2 : p.ri.args.val[2]? = some a2) (r1 : mach_verify.segprod.reg p arB a1 s = ok (pid, ar1))
    (r2 : mach_verify.segprod.reg p ar1 a2 s = ok (msg, ar2)) (hxs : xs.val = [pid, msg])
    (hri : p.ri.args.val.map (fun x : U8 => x.val) = arch.cArgs)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {args : alloc.vec.Vec U32}
    (h : certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref xs) = ok (args, ar', st'))
    (ne : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE)
    (wf : BeamcProofs.CertCheck.SegprodSound.WFC ar') (pre : ar2.nodes.val <+: ar'.nodes.val)
    (no : ar2.overflow = false) (sm : ar'.nodes.val.length ≤ 4294967295) {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState} {m : BeamcProofs.Sim.MState}
    (hc : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState m) ar' st' E ρ φ)
    (pin : BeamcProofs.CertCheck.SegprodSound.PinInv p E m s) :
    ∀ j (hj : j < args.val.length), ρ args.val[j].val = arch.arg m (1 + j) := by
  obtain ⟨g1, w1⟩ := BeamcProofs.CertCheck.SegprodSound.reg_writes r1
  obtain ⟨g2, w2⟩ := BeamcProofs.CertCheck.SegprodSound.reg_writes r2
  have arg : ∀ {i : Nat} {ra : U8}, p.ri.args.val[i]? = some ra → arch.arg m i = m.regs ra.val := by
    intro i ra hra
    have hr : arch.cArgs[i]? = some ra.val := by rw [← hri, List.getElem?_map, hra]; rfl
    unfold BeamcProofs.Sim.MachEv.Arch.arg
    rw [hr]
  refine BeamcProofs.CertCheck.SameArgs.words_of (Reads.ofState m) h ne hc (argWord := fun j => arch.arg m (1 + j))
    fun j hj => ?_
  have hd : (alloc.vec.Vec.deref xs).val = [pid, msg] := (deref_val xs).trans hxs
  show BeamcProofs.RouteB.Checker.MachStepEffect.Writes _ _ _ _ (arch.arg m (1 + j))
  have hj2 : j < 2 := by rw [hd] at hj; exact hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simp only [hd, List.getElem_cons_zero]
    rw [arg h1]
    exact w1 ar' wf (g2.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g2 no) sm E ρ m hc.pv pin
  · simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [arg h2]
    exact w2 ar' wf pre no sm E ρ m hc.pv pin

end Producer

/-! ## The premise -/

/-- **After every `send` the code checks its answer** (named premise, of the program; RAISE-PROP-CODE): against the
non-value, and a failing check goes to a block that takes the frame down and returns. No handler of the function's own
takes the exception. -/
def SendCode (P : WProg World) : Prop :=
  ∀ g pc (n : U32), P.prog.opAt g pc = some (.CallRt .Send n) →
    ¬ LocalCheck P g pc ∧ ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ∈ P.ulens ∧
      P.prog.funcs[g]? = some ops ∧ PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (pc + 1) ∧
      (∀ l, ops[pc + 1]? ≠ some (.Jcc .Eq l)) ∧
      ∀ a imm, ops[pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue

/-! ## The source's row -/

section Source
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World}
  {dst pid msg : BeamcCore.Opt.ssa.ValId} {reds : Bool}

/-- The source's code at a `Send` row. -/
theorem step_send (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b) (hb : X.f.blocks.val[b]? = some sb)
    (md : σ.currentModule = X.m) (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (hk : sb.instrs.val[k]? = some (.Send dst pid msg reds)) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.send, [operand X.entry pid, operand X.entry msg], [slot X.entry dst], none⟩ := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have hi : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry (.Send dst pid msg reds) X.link =
      some (.prim ⟨.send, [operand X.entry pid, operand X.entry msg], [slot X.entry dst], none⟩) := rfl
  have nc : BeamcProofs.SsaSym.Ext.NoCaughtEdge X.f X.base (.Send dst pid msg reds) := rfl
  have e : rw' = .prim ⟨.send, [operand X.entry pid, operand X.entry msg], [slot X.entry dst], none⟩ :=
    Option.some.inj ((BeamcProofs.SsaSym.Ext.instr_of_instrExt nc rfl rfl lowered).symm.trans hi)
  rw [step_at (by rw [md, pc]; exact hcode k rw' hrw), e]
  rfl

/-- **At a `Send` row the frame holds no exception.** -/
theorem free_send (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (hk : sb.instrs.val[k]? = some (.Send dst pid msg reds))
    (md : σ.currentModule = X.m) (pc : σ.frame.point.pc = blockPc X.f X.base b + k)
    (pos : BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σ) : σ.frame.caught = none := by
  obtain ⟨row, r, h1, h2⟩ :=
    BeamcProofs.CertCheck.CaughtPos.row_at (rows b (List.getElem?_eq_some_iff.mp hb).1) hb hk
  have at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? = some row := by rw [md, pc]; exact h1
  have h3 := BeamcProofs.SsaSym.Ext.instr_of_instrExt (ins := .Send dst pid msg reds) rfl rfl rfl h2
  have hi : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry (.Send dst pid msg reds) X.link =
      some (.prim ⟨.send, [operand X.entry pid, operand X.entry msg], [slot X.entry dst], none⟩) := rfl
  obtain rfl := Option.some.inj (hi.symm.trans h3)
  refine pos.none_at_row at_ ?_ ?_ ?_
  · intro h
    cases h
  · intro _ _ h
    cases h
  · intro _ h
    cases h

/-- **A `Send` that went through lands** at the next row, the message in its destination, with the send's event. -/
theorem send_lands
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.send, [operand X.entry pid, operand X.entry msg], [slot X.entry dst], none⟩)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {d m : FullVal}
    (reads : [operand X.entry pid, operand X.entry msg].mapM (FullSsa.Operand.read σ.frame.regs) = some [d, m])
    {r : FullVal} {w : World} (sent : X.runtime.send σ.process.world σ.process.pid d m = (.returned r, w)) :
    ∃ σ', FullSsa.step X.runtime X.code σ = .next [.evSend σ.process.pid d m] σ' ∧
      SrcRet X.runtime X.code X.entry (.Send dst pid msg reds) σ σ' ∧ σ'.process = { σ.process with world := w } ∧
      σ'.frame.regs (slot X.entry dst) = some m ∧ σ'.stack = σ.stack ∧
      σ'.frame.handlers = σ.frame.handlers ∧ σ'.frame.caught = σ.frame.caught := by
  have hs' : FullSsa.step X.runtime X.code σ = .next [.evSend σ.process.pid d m]
      (({ σ with process := { σ.process with world := w } } : State World).advance.withRegs
        (σ.frame.regs.write (slot X.entry dst) m)) := by
    rw [hs]
    simp only [FullSsa.execPrim, reads, show Prim.eval X.runtime σ.currentModule σ.process .send [d, m] =
      .values [m] { σ.process with world := w } [.evSend σ.process.pid d m] by simp [Prim.eval, sent]]
    rfl
  refine ⟨_, hs', ⟨rfl, rfl, fun h => ?_, fun d' hd => ?_, safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs'),
    (by intros; simp), (by intro _ _ _; nofun)⟩, rfl, ?_, rfl, rfl, rfl⟩
  · simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] at h
  · obtain rfl : dst = d' := by simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hd
    exact ⟨_, rfl⟩
  · simp [State.withRegs, RegFile.write]

/-- **A `Send` that failed ends the source's run**, with no event but the exit, where nothing handles the exception. -/
theorem send_ends
    (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨.send, [operand X.entry pid, operand X.entry msg], [slot X.entry dst], none⟩) {d m : FullVal}
    (reads : [operand X.entry pid, operand X.entry msg].mapM (FullSsa.Operand.read σ.frame.regs) = some [d, m])
    {e : Exception} {w : World} (sent : X.runtime.send σ.process.world σ.process.pid d m = (.raised e, w))
    (hn : NoHandlers σ) : FullSsa.step X.runtime X.code σ = .done [.evExit e] (.exited e) := by
  rw [hs]
  simp only [FullSsa.execPrim, reads, show Prim.eval X.runtime σ.currentModule σ.process .send [d, m] =
    .failed e { σ.process with world := w } by simp [Prim.eval, sent]]
  show (unwind { σ.process with world := w } e σ.frame σ.stack).prepend [] = _
  rw [unwind_noHandler _ _ hn.1 hn.2]
  rfl

end Source

/-- **The runtime's `send` that fails** (`RowSem.send`): it throws what the source's `send` raises, with no event. -/
theorem rowThrows_send {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {σs : State World}
    {σt : MachEv.State World} (hsem : row.sem = .send) {d m : FullVal} {e : Exception} {w : World}
    (hd : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) d)
    (hm : FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) m)
    (sent : P.runtime.send σt.proc.world σt.proc.pid d m = (.raised e, w))
    (hsrc : ∃ g, BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom P.runtime P.code σs [] e g) :
    RowThrows P mabi row σs σt := by
  refine ⟨by rw [hsem]; nofun, fun tr σt' hrs => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hS, -⟩ := hrs
  rw [hsem] at hS
  unfold MachEv.RowSem.holds at hS
  obtain ⟨d', m', oc, hd', hm', hc, hout⟩ := hS
  obtain rfl := FullRepr.functional hd' hd
  obtain rfl := FullRepr.functional hm' hm
  rw [sent] at hc
  cases hc
  obtain ⟨rfl, h1, h2⟩ := hout
  exact ⟨h1, e, [], rfl, hsrc, h2.1⟩

/-! ## The walk at the call -/

section Here
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat} {π : Nat → Nat}
  {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World} {pi ci : Usize}
  {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- **Both sides at a `send`** (SAME-REQUEST): the barrier's step, the source at its `Send`, that its result is a term,
and that the second and third C arguments represent the destination and the message it reads. -/
theorem send_pair (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun) (G : MoveStat P g)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {n0 : U32} (hop : cl.op = .CallRt .Send n0) (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (a : SymStep) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (dst pid msg : BeamcCore.Opt.ssa.ValId) (reds : Bool) (vd vm : FullVal),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a mach_verify.segprod.B_SEND imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      (P.X g).f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some (.Send dst pid msg reds) ∧
      σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k ∧ (P.X g).f.val_types.val[dst.val]? = some .Term ∧
      FullSsa.step (P.X g).runtime (P.X g).code σ1 = FullSsa.execPrim (P.X g).runtime σ1
        ⟨.send, [operand (P.X g).entry pid, operand (P.X g).entry msg], [slot (P.X g).entry dst], none⟩ ∧
      [operand (P.X g).entry pid, operand (P.X g).entry msg].mapM (FullSsa.Operand.read σ1.frame.regs) =
        some [vd, vm] ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vd ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vm := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨-, seenA, rc, rs, -⟩ := bar_at H
  obtain ⟨a1, a2, npid, nmsg, xs, ro, ar1, arM, arc, h1, h2, r1, r2, hxs, gr, hk, hcc, hcr, gA⟩ :=
    send_step I ne H.call hop ha
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args H.iter ha hk
  have hlen : args.val.length = 2 := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val, hxs] at h
    exact h
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  have four : mach_verify.segprod.B_SEND = 4#u32 := by
    unfold mach_verify.segprod.B_SEND
    rfl
  obtain ⟨σ1, tr1, run, -, -, md, stop, safe, arms⟩ :=
    bar_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event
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
      (fun e => absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)) H.body seenA H.facts H.noNew
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => P.arch.arg σt.m (1 + j))
      (fun coh e1 e2 => send_words h1 h2 r1 r2 hxs (F.args ci _ cl H.call) hres nn H.facts.1 (gr.1.trans pre)
        (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh
        ⟨rc.trans e1.symm, by rw [rs, e2]⟩)
  rcases arms with ⟨b, k, sb, ins, key, r, hbop, hbimm, klen, -, resTy, -, fin⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  rotate_left
  · exact absurd (e.symm.trans (hopE.trans four)) key_ne_send.2.1
  · exact absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_TAIL_APPLY; decide)
  · exact absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_TAIL_FUN; decide)
  · exact absurd (e.symm.trans (hopE.trans four)) (by unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨dst, pid, msg, reds, rfl, -, hkus⟩ := key_send r.hkey (hbop.symm.trans hopE)
  have ty : BeamcProofs.SsaSym.TyIs (P.X g).f dst .Term ∧ BeamcProofs.SsaSym.TyIs (P.X g).f pid .Term ∧
      BeamcProofs.SsaSym.TyIs (P.X g).f msg .Term := (F.edge.wf.2 b sb r.hb).1 _ (List.mem_of_getElem? r.hk)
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
  rw [hlen, eA, eP] at repr
  have repr : ArgsRepr (heapView P.arch P.prog σt) [P.arch.arg σt.m 1, P.arch.arg σt.m 2] vs := repr
  obtain ⟨vd, vm, rfl, hd, hm⟩ : ∃ vd vm, vs = [vd, vm] ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 1) vd ∧
      FullRepr (heapView P.arch P.prog σt) (P.arch.arg σt.m 2) vm := by
    cases repr with
    | cons hd rest => cases rest with
      | cons hm rest => cases rest with
        | nil => exact ⟨_, _, rfl, hd, hm⟩
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  refine ⟨a, _, xs, ro, σ1, tr1, b, k, sb, dst, pid, msg, reds, vd, vm, ha,
    ⟨hk, BeamcProofs.CertCheck.BarrierRow.collects_send,
      .inl (by unfold mach_verify.segprod.B_SEND certcheck_mach.path_check.B_PRIM; decide),
      ⟨cl.pB, _, arM, arc, cl.arA, rfl, hcc, hcr, gA⟩, noNone,
      UScalar.cast .U32 cl.pB.ri.cret, ?_,
      BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc⟩, run, stop, md, safe, r.hb, r.hk, r.pc, ty.1, hstep, reads,
    resTy (by intro _ _ _ h; cases h) (T := .Term) (fun d hd => by
      obtain rfl : d = dst := List.mem_singleton.mp hd
      exact ty.1) (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1, hd, hm⟩
  refine (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans ?_
  rw [(I.lp _ _ H.call).2.ri]
  exact S.prod.cret g

/-- **Both sides after the call** (`RtOut.returned`): the source from its `Send` row `σ1` to `σ'`, the machine back at
`σb` with the message in the return register. `tgt`: the target's half at every accepted run of the step. -/
theorem runs_send (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    (nar : NotArith cl) (nfa : BeamcProofs.RouteB.Checker.CallResume.NotFunArity cl)
    (nbs : ∀ n, cl.op ≠ .CallRt .BsStartMatch n := by first | (intro _ h; simp [*] at h) | exact fun _ _ => nomatch ‹_›)
    {σ1 σ' : State World} {tr1 : Trace}
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (hb : (P.X g).f.blocks.val[b]? = some sb) {dst pid msg : BeamcCore.Opt.ssa.ValId} {reds : Bool}
    (hins : sb.instrs.val[k]? = some (.Send dst pid msg reds))
    (pcs : σ1.frame.point.pc = blockPc (P.X g).f (P.X g).base b + k)
    (ty : (P.X g).f.val_types.val[dst.val]? = some .Term)
    {ev : Trace} (hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next ev σ')
    (land : SrcRet (P.X g).runtime (P.X g).code (P.X g).entry (.Send dst pid msg reds) σ1 σ') {v : FullVal}
    (val : σ'.frame.regs (slot (P.X g).entry dst) = some v) {eC' : Nat → BitVec 64}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop} {ks : List (Kont World)}
    {σb : MachEv.State World} {ret : BitVec 64}
    (hv : LaneRepr (heapView (P.X g).arch (P.X g).prog σb) .Term ret v) (after : Stack ks σ' σb)
    (tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
        cl),
      (CallTgt (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt σb pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog σb ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∃ q, RegHolds st2 q r.val) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci σb (restart ar2 st2 cur2)).m).reg q = ret) :
    CallRuns (P.X g) eC eC' pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) (push π i (p.choice i)) i σs σt σb
      (Answered P mabi (P.X g) Stack ks σb ev) := by
  have hQ : Answered P mabi (P.X g) Stack ks σb ev σ1 σ' :=
    Or.inl ⟨not_atTail hb hins pcs, ⟨ev, hs1, rfl⟩, after⟩
  exact runs_core (Q := Answered P mabi (P.X g) Stack ks σb ev) R0 S hg hI H nar nfa nbs run stop hQ
    (fun R' st2 res held hreg => .inl ⟨.inl (callBack_row hb pcs hins rfl ty held land ⟨v, val, hv⟩), hreg⟩) tgt

end Here

/-! ## The stack relation after the call -/

/-- **The stack relation after a `send` that went through**: the source from `σs` silently at its row `σ1` and, the same
message sent to the same destination, at `σ'`. `t`: the machine at the call's op. -/
theorem stack_send {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}
    (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl)
    {t0 t t' : MachEv.State World} {q : Nat} (ht : t = movePc t0 q) (here : RunHere P dep t) (here' : RunHere P dep t')
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog t.func t.m.pc = some cal)
    (next : (P.tbl.row cal).resumes = .next) (sem : (P.tbl.row cal).sem = .send) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr t') {ks : List (Kont World)}
    {σs σ1 σ' : State World} (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ1)
    (free : σ'.frame.caught = none)
    (sstack : σ'.stack = σ1.stack) (shand : σ'.frame.handlers = σ1.frame.handlers) {d m : FullVal}
    (hd : FullRepr (heapView P.arch P.prog t) (P.arch.arg t.m 1) d)
    (hm : FullRepr (heapView P.arch P.prog t) (P.arch.arg t.m 2) m)
    (src : σ'.process = { σ1.process with
      world := (P.runtime.send σ1.process.world σ1.process.pid d m).2 }) :
    StackR P abiReal R row ks σ' t' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh, held⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : t'.frames = t0.frames := cb.frames.trans (congrArg (fun s => s.frames) ht)
  have fn' : t'.func = t0.func := cb.func.trans (congrArg (fun s => s.func) ht)
  refine ⟨⟨cb.running, ?_⟩, ?_, ?_, ?_, ?_, .of_none free (held.clear.of_eq (sstack.trans pk.stack))⟩
  · exact S.keep _ _ _ _ sat (by rw [sem]; nofun) np1
  · refine CalleeRun.stackK_keep sk (sstack.trans pk.stack) fr fun a site ka => ?_
    have ka' : CalleeRun.Kept P.arch abiReal P.prog a t := by
      rw [ht]
      exact AheadStay.kept_move ka
    have fc := S.ret.fc
    rw [x86] at fc site ka' sat ⊢
    exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc here.frames here.probe here'.probe
      here.heap.sep here.extra hcal next (by rw [sem]; rfl) sat site ka'
  · obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h) ahead1 sat (by rw [sem]; rfl)
      (fun _ => here.extra) np1 fun w₁ hh => ?_
    rw [sem] at hh
    obtain ⟨d', m', oc, hd', hm', hc, -⟩ := hh
    obtain rfl := FullRepr.functional hd' hd
    obtain rfl := FullRepr.functional hm' hm
    exact effect_of_send pk (pk.pid.trans ahead1.pid) src (congrArg Prod.snd hc).symm
  · rw [fn']
    exact rc
  · exact (nh.keep pk.handlers pk.stack).keep (fun h => shand.trans h) sstack

/-! ## The call -/

section Run
variable {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **What a `send` did** (`StepFacts.out` there): it returned, the source past its row with the message; or it failed on both
sides, and the exception leaves the frame. -/
theorem out_send (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid) (SC : SendCode P)
    (own : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid)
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
    (stack : StackR P abiReal R row ks σs (R.T.st k.1))
    (ent : EntryCsr P abiReal eC ks (R.T.st k.1)) (pend : Pend P R ks k.1)
    {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {σ1 : State World} {tr1 : Trace}
    (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (run : ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1)
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {n0 : U32} (hcop : cl.op = .CallRt .Send n0) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have hm := r.mem k.1 hin
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have ops : CallOp cl.op := .inl ⟨.Send, n0, hcop, .inl rfl⟩
  -- the row
  obtain ⟨coll, next, sem⟩ : (P.tbl.row (.rt .Send)).collects = false ∧
      (P.tbl.row (.rt .Send)).resumes = .next ∧ (P.tbl.row (.rt .Send)).sem = .send := by
    obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
    rw [htbl]
    exact ⟨rfl, rfl, rfl⟩
  have hopP : P.prog.opAt g cl.pos.val = some (.CallRt .Send n0) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.rt .Send) := by
    simp [MachEv.AbiTable.calleeAt, hopP]
  obtain ⟨j, tr, hkj, hk', hinj, hsj, hcal', sat, hev⟩ := row_run S r hg hop he br A.pos A.call hcal
    (by rintro (h | h | h) <;> cases h)
  have hk0 : k' = (k'.1, 0) := by rw [hk']
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j (hinj.le (Nat.le_succ j)) (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  have cb := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' cb.running
  -- both sides at the call
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  obtain ⟨a, immB, xs, ro, σ1', tr1', b, kb, sb, dst, opid, omsg, reds, vd, vm, ha, BS, run', stop', md, safe, hb, hins, pcs,
    ty, hstep, reads, -, hd, hm⟩ := send_pair R0 S hg G H hcop al8 hnc
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe pcs hstep reads
  have hd : FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1) vd := hd
  have hm : FullRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 2) vm := hm
  -- the machine's call
  obtain ⟨w₁, holds⟩ : ∃ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime .send
      (movePc (R.T.st k.1) cl.pos.val) tr w₁ (R.T.st k'.1) := by
    have h := sat
    unfold MachEv.RowSat at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := h
    rw [sem] at h
    exact ⟨w₁, h⟩
  obtain ⟨d', m', outcome, hd', hm', sent, ans⟩ := holds
  obtain rfl := FullRepr.functional hd' hd
  obtain rfl := FullRepr.functional hm' hm
  -- the source's send has the same outcome
  have ah1 : Ahead P.runtime P.arch P.prog σ1 (movePc (R.T.st k.1) cl.pos.val) :=
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (viewLe_refl _)
  have same : (P.runtime.send σ1.process.world σ1.process.pid d' m').1 = outcome := by
    obtain ⟨epid, pending, apart, -⟩ := ah1
    have hpid : (movePc (R.T.st k.1) cl.pos.val).proc.pid = pid := own k.1 hin
    rw [epid, hpid]
    rw [hpid, MachEv.Prog.f0Adm_eq_link BL.atoms] at apart
    rw [hpid] at sent
    exact (BL.apart.send d' m' apart).symm.trans (congrArg Prod.fst sent)
  have fE : (R.T.st k'.1).func = g := cb.func.trans fk
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 1 := cb.pc
  obtain ⟨nl, opsC, pcsC, len, code, block, first, noJcc, nvC⟩ := SC g cl.pos.val n0 hopP
  cases outcome with
  | raised e =>
    -- the exception leaves the frame
    obtain ⟨htr, hret, hexc, htn⟩ := ans
    have hup : dep (R.T.st k'.1).func (R.T.st k'.1).m.pc = true ∨
        P.prog.frameSize (R.T.st k'.1).func = 0 := by
      rw [fE, pE]
      by_cases h0 : P.prog.frameSize g = 0
      · exact .inr h0
      · exact .inl ((cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
          (cs.run.callRt _ _ _ _ hopP h0))
    have free1 : σ1.frame.caught = none := free_send F.edge.rows hb hins md pcs (by
      rw [e5]
      exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
    let wS := (P.runtime.send σ1.process.world σ1.process.pid d' m').2
    have hsrc : (P.X g).runtime.send σ1.process.world σ1.process.pid d' m' = (.raised e, wS) := by
      rw [e4]
      exact Prod.ext same rfl
    have nh1 : RaiseLand.StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
    have hevS : Prim.eval (P.X g).runtime σ1.currentModule σ1.process .send [d', m'] =
        .failed e { σ1.process with world := wS } := by
      have shape : Prim.eval (P.X g).runtime σ1.currentModule σ1.process .send [d', m'] =
          (let (result, world) := (P.X g).runtime.send σ1.process.world σ1.process.pid d' m'
           match result with
           | .returned _ => .values [m'] { σ1.process with world } [.evSend σ1.process.pid d' m']
           | .raised exception => .failed exception { σ1.process with world }) := rfl
      rw [shape, hsrc]
    have hstep1 : FullSsa.step P.runtime P.code σ1 =
        unwind { σ1.process with world := wS } e σ1.frame σ1.stack := by
      rw [← e4, ← e5, hstep]
      simp only [FullSsa.execPrim, reads, hevS, BeamcProofs.Spec.FullSsa.Frame.tprepend_nil, State.raise]
    have hrf : BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom P.runtime P.code σ1 [] e
        { σ1 with process := { σ1.process with world := wS } } :=
      BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind
        (by rw [BeamcProofs.Spec.FullSsa.Frame.tprepend_nil]; exact hstep1) nh1.frame
    have stack' : StackR P abiReal R row ks { σ1 with process := { σ1.process with world := wS } } (R.T.st k'.1) :=
      stack_send S x86 cs rfl hereS hereE hcal' next sem sat stack pk free1 rfl rfl hd hm rfl
    have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
      obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
      have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
        fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
      rw [x86] at fr
      exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
    have ent' : EntryCsr P abiReal (homeCsr P.arch P.prog (R.T.st k'.1)) ks (R.T.st k'.1) :=
      entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
        (fun _ r hr => GcRun.homeCsr_row cs.run (tblFacts_of S x86) (by have h := S.ret.fc; rwa [x86] at h)
          hereS.frames hereS.extra hcal' (by nofun) next coll (by rw [← x86]; exact sat) hr)
        stack.2.1 ent
    refine .send ⟨⟨.Send, n0, ?_, .inr (.inr (.inr rfl))⟩, ⟨_, hcal', (by rintro (h | h | h) <;> cases h), next, ?_⟩,
      ⟨opsC, pcsC, len, ?_, ?_, first, noJcc, fun r v hc => ?_⟩, stack.1.2, ?_, ?_⟩
      (RtOutRun.unwStacked_here S x86 cs hereE hup hrf htn (by rw [← e4, ← e5]; exact safe) stack' ent'
        (Pending.pend_hop S.ret.nr r.B hop (Nat.le_of_eq (congrArg List.length cb.frames).symm) pend))
    · show P.prog.opAt (R.T.st k.1).func cl.pos.val = _
      rw [fk]
      exact hopP
    · exact rowThrows_send sem hd hm sent ⟨_, hrf⟩
    · show P.prog.funcs[(R.T.st k.1).func]? = some opsC
      rw [fk]
      exact code
    · show RunCode P.arch P.prog (R.T.st k.1).func opsC pcsC
      rw [fk]
      exact block.run
    · obtain ⟨rfl, a, imm, h, rfl⟩ := block.carries_zero first hc
      exact ⟨rfl, nvC a imm h⟩
    · exact callers k.1 cl.pos.val (.rt .Send) hin (by rw [fk]; exact hcal) (fun h => h)
    · show ¬ LocalCheck P (R.T.st k.1).func cl.pos.val
      rw [fk]
      exact nl
  | returned res =>
  obtain ⟨htr, hret⟩ := ans
  have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) ((R.T.st k'.1).m.regs P.arch.retReg) m' := by
    have hh := cb.heap
    simp only [coll, Bool.false_eq_true, ↓reduceIte] at hh
    rw [hret]
    exact hh.2.2.1 _ _ hm
  -- where it lands
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    rintro ⟨-, q, l, im, -, -, ho, hreg⟩
    unfold opOf MachEv.Prog.opAt at ho
    rw [fE, pE, code] at ho
    have hv' := hv
    rw [hreg, nvC _ _ ho] at hv'
    exact FullRepr.not_theNonValue hv'
  have land : Landed R g k k' := landed_next r.B r.frames r.pc S.thunk F.table S.shared
    (cutLabels_of (S.facts g hg) F.entry) hg hop he br A hcal (by rintro (h | h | h) <;> cases h) next
    (fun j' h _ => not_bifRaised (h := heapView P.arch P.prog (R.T.st k'.1)) (v := m')
      (by rw [← h]; exact hv))
    (fun sp h => by rw [hcop] at h; cases h) nf
  have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
    rw [← hk0]
    exact atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk cb.frames
  have named : n0 ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inr rfl)).1 with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨s', n', h, hn⟩
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
  -- the row does not collect: the roots and the homes stay
  have tf := tblFacts_of S x86
  have fc : Callee.FrameCert Arch.x86 P.prog := by
    have h := S.ret.fc
    rwa [x86] at h
  have mv : CallContract.RootsMove P.arch abiReal P.prog (P.tbl.row (.rt .Send)) (movePc (R.T.st k.1) cl.pos.val)
      (R.T.st k'.1) := by
    have cb' := cb
    rw [x86] at cb' ⊢
    exact CalleeRun.rootsMove_nc coll
      (fun _ _ ⟨_, _, hw, _⟩ => by rw [tf.noSlots (.rt .Send) _ (by nofun) (by nofun)] at hw; cases hw)
      saveLayout_x86 fc
      (RunSites.chainUp_flat cs.run hereS.frames (RunFrames.body_of_callee cs.run hcal' (by nofun)).2) cb'
  -- the target's half, at every accepted run
  have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op
        imm args cl),
      (CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st k'.1)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
        (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2
        cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∃ q, RegHolds st2 q r.val) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg q =
            (R.T.st k'.1).m.regs P.arch.retReg := by
    intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
    obtain ⟨a, immB, xs, ro, _, _, _, _, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -, -, -, -, resTy, -⟩ :=
      send_pair R0 S hg G H hcop al8 hnc
    have eop : mach_verify.segprod.B_SEND = op := by
      obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hkind, -⟩ :=
        send_step (F.table.inv ci H.hs) (F.table.noErr ci H.hs) H.call hcop ha
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
        rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
        exact ha
      exact BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hkind
    have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
      intro ⟨hopB, _⟩
      rw [← eop] at hopB
      exact absurd hopB (by unfold mach_verify.segprod.B_SEND certcheck_mach.path_check.B_PRIM; decide)
    have notBs : op ≠ certcheck_mach.path_check.B_BS_START := by
      intro hopB
      rw [← eop] at hopB
      exact absurd hopB (by unfold mach_verify.segprod.B_SEND certcheck_mach.path_check.B_BS_START; decide)
    have T := barTgt_back R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H ops (.inr ⟨_, hcop⟩) named ha BS
      (Nat.le_of_lt hlt) hin' trav' cb mv (.inl ⟨_, hv⟩) resTy notMap notBs
      (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_rt S cs hereS fk hopP)
    refine ⟨T, fun bar hbar => ?_⟩
    rw [seen_back H.hs (F.table.inv ci H.hs) (F.table.noErr ci H.hs) (F.fwd ci H.hs) H.iter H.event H.call ops T.1.pc]
    exact held_core R0 S hg H ha BS rfl hbar notMap
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  -- the source's half
  have hsrc : (P.X g).runtime.send σ1.process.world σ1.process.pid d' m' =
      (.returned res, (P.runtime.send σ1.process.world σ1.process.pid d' m').2) := by
    rw [e4]
    exact Prod.ext same rfl
  obtain ⟨σ', hs1, land1, src, val, sstack, shand, scaught⟩ := send_lands (dst := dst) (reds := reds) hstep safe reads hsrc
  have free1 : σ1.frame.caught = none := free_send F.edge.rows hb hins md pcs (by
    rw [e5]
    exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  have hev' : ev = [.evSend σ1.process.pid d' m'] := by
    rw [ah1.pid]
    exact hev.trans htr
  have hs1 : FullSsa.step (P.X g).runtime (P.X g).code σ1 = .next ev σ' := by
    rw [hev']
    exact hs1
  refine .returned land (homeCsr P.arch P.prog (R.T.st k'.1)) ?_ fun ent =>
    entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcal' next sat homes
      (fun _ r hr => GcRun.homeCsr_row cs.run tf fc hereS.frames hereS.extra hcal' (by nofun) next coll
        (by rw [← x86]; exact sat) hr) stack.2.1 ent
  have nar : NotArith cl := fun s n h => by
    rw [hcop] at h
    cases h
    exact ⟨nofun, nofun, nofun⟩
  exact runs_send R0 S hg hI H nar (BeamcProofs.RouteB.Checker.CallResume.notFunArity_of_ne_prim hcop nofun) run stop hb hins pcs ty hs1 land1 val (by rw [eA, eP]; exact hv)
    (stack_send S x86 cs rfl hereS hereE hcal' next sem sat stack pk (scaught.trans free1) sstack shand hd hm src) tgt

end Run

end BeamcProofs.RouteB.Checker.RtOutSend
