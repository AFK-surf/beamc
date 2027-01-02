import BeamcProofs.RouteB.Checker.ResolverBack
import BeamcProofs.RouteB.Checker.ResolverKey
import BeamcProofs.RouteB.Checker.ResolverTgt
import BeamcProofs.RouteB.Checker.RtOutRun

/-!
# What a packed resolver's call did, on the run (`StepFacts.out`; WHOLE-STEP, SAME-REQUEST, RAISE-RESOLVER; LV)

`RtOutRun` with the packed resolver's thunk in place of the direct builtin's. The resolver runs the builtin itself, on
the words of the x registers, leaves the answer in `x_regs[0]` and hands back `beamc_xret`, or `0` when it raised.

* It raised: `ResolverSite`, the source's raise by `BifRaise.raised_from`, and what the unwinding carries from
  there (`UnwStacked`) by `RtOutRun.unwStacked_here`.
* It returned: the macro step goes on (`ResolverTgt.span_resolver`, `span_tail`) over the untaken check and the
  `CallInd` through `beamc_xret`, or, in a tail call, stops at the `FrameExit`. Those ops emit nothing and leave the
  live stack, the heap and the process as the row left them (`Past`), so the machine is back as from a compiled callee
  (`ResolverBack.callBack_silent`), at `asBack`: the return register holding the answer, which is what the walk reads at
  its next step in both cases (`seen`). The rest is `RtOutRun.runs_back`.

Named premises: `RtOutRun.BifLink`, `ResolverKey.Keys` and `callers`, as there.
-/

namespace BeamcProofs.RouteB.Checker.RtOutResolver

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.BifReturn (BifBack BifThrew resolve_back)
open BeamcProofs.CertCheck.BifVals (BifRow bif_pair)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CaughtPos (Gains Held)
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SrcBif (Called)
open BeamcProofs.CertCheck.WorldAhead (Ahead EffectAhead argsRepr_functional effect_of_call)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BarTgtRun (BarStep RetsOpen barTgt_core bar_lt barrier_at)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallClause (BarHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at homes_bar)
open BeamcProofs.RouteB.Checker.Callee (AtCall homeCsr saveLayout_x86)
open BeamcProofs.RouteB.Checker.CalleeRun (EntryBack Kept SiteOk)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.RaiseLand (StackLand)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens top_of_stack)
open BeamcProofs.RouteB.Checker.GuardPreRun (arg1_run iter_args resolver_step)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf (StepTo lastOf_of stepTo_of)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.RtOutRun
open BeamcProofs.RouteB.Checker.RtcallClause
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.RunProbe (lim lim_congr lim_stack stack_word)
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StayRunsOf (atrav_next macro_at)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere limFacts_of tblFacts_of)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.Cut.Word (sil_det)
open BeamcProofs.RouteB.E2.AdmittedF0 (mfaDecode_vals f0Builtin_of_check)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.Sim.MachEv (Arch ArgsRepr InStack ctxWord heapView heapView_congr heapView_write_outside xWord)
open BeamcProofs.Ssa (deref_val)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The silent ops after the resolver's row (x86-64) -/

section Machine
variable {W : Type} {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-- **What the ops between the resolver's row, which ended at `s1`, and the macro step's end leave as it was**: all but
the pc, the flags, the return register and words below SP. -/
structure Past (prog : MachEv.Prog) (s1 s : MachEv.State W) : Prop where
  func : s.func = s1.func
  frames : s.frames = s1.frames
  outcome : s.outcome = s1.outcome
  entered : s.entered = s1.entered
  proc : s.proc = s1.proc
  regs : ∀ r, r ≠ 0 → s.m.regs r = s1.m.regs r
  mem : ∀ a : BitVec 64, InStack Arch.x86 s1 a.toNat → s.m.mem.read64 a = s1.m.mem.read64 a
  view : heapView Arch.x86 prog s = heapView Arch.x86 prog s1
  lim : lim s = lim s1

/-- **The compare and the untaken `Jcc`** write the pc and the flags. -/
theorem check_steps {arch : Arch} {abi : MachEv.Abi} {s1 s2 s3 : MachEv.State W} {tr1 tr2 : Trace} {c : U8} {l : U32}
    (hcmp : prog.opAt s1.func s1.m.pc = some (.CmpRI c 0#i32))
    (hjcc : prog.opAt s1.func (s1.m.pc + 1) = some (.Jcc .Eq l)) (ne : s1.m.regs c.val ≠ 0)
    (e1 : MachEvStep arch abi prog tbl runtime s1 tr1 s2) (e2 : MachEvStep arch abi prog tbl runtime s2 tr2 s3) :
    ∃ m : MState, s3 = { s1 with m := m } ∧ m.regs = s1.m.regs ∧ m.mem = s1.m.mem ∧ m.pc = s1.m.pc + 2 := by
  obtain ⟨-, rfl⟩ := BeamcProofs.RouteB.E2.step_cmpRI hcmp e1
  have hcond : ((s1.m.setFlags (some (s1.m.regs c.val, (0#i32).bv.signExtend 64))).adv).condition .Eq =
      some false := by
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    simpa using ne
  obtain ⟨-, rfl⟩ := BeamcProofs.RouteB.E2.step_jccNot (s := { s1 with m := _ }) hjcc hcond e2
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem past_check {s1 : MachEv.State W} {m : MState} (regs : m.regs = s1.m.regs) (mem : m.mem = s1.m.mem) :
    Past prog s1 { s1 with m := m } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun r _ => congrFun regs r, fun a _ => congrArg (fun x => x.read64 a) mem,
    heapView_congr mem rfl (congrFun regs _), lim_congr rfl fun _ _ => congrFun mem _⟩

/-- `E2.step_callXret` with the room the call has below SP. -/
theorem callXret_room {arch : Arch} {abi : MachEv.Abi} {s s' : MachEv.State W} {tr : Trace} {r : U8} {n : U32}
    (hop : prog.opAt s.func s.m.pc = some (.CallInd r n)) (hx : s.m.regs r.val = prog.xret)
    (hnone : prog.funcAt prog.xret = none) (e : MachEvStep arch abi prog tbl runtime s tr s') :
    s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat ∧ ∃ m₁ m',
      MachEv.CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts s.func) m₁ ∧
      MachEv.RetPost arch (m₁.set arch.retReg (ctxWord abi s (.xReg 0))) (prog.consts s.func) (s.m.pc + 1) m' ∧
      s' = { s with m := m' } := by
  cases e with
  | localOp _ hops h _ => exact (BeamcProofs.Sim.F0.opAt_nonLocal hops h hop trivial).elim
  | rtCall _ hc => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callInd _ hop' hf =>
    rw [hop] at hop'; cases hop'
    rw [hx, hnone] at hf; cases hf
  | callXret _ hop' _ _ room post rpost =>
    rw [hop] at hop'; cases hop'
    exact ⟨room, _, _, post, rpost, rfl⟩
  | _ => simp_all

/-- **The `CallInd` through `beamc_xret`**, from the checked state `{ s1 with m := m }`: back at the next op with
`x_regs[0]` in the return register; the return address it pushed lies below SP. -/
theorem past_callXret {s1 s4 : MachEv.State W} {m : MState} {tr : Trace} (regs : m.regs = s1.m.regs)
    (mem : m.mem = s1.m.mem) (sep : MachEv.Separated Arch.x86 abiReal s1) (ap : MachEv.CtxApart abiReal s1)
    (top : (s1.m.regs 4).toNat ≤ s1.stackTop.toNat) {r : U8} {n : U32}
    (hop : prog.opAt s1.func m.pc = some (.CallInd r n)) (hx : m.regs r.val = prog.xret)
    (hnone : prog.funcAt prog.xret = none)
    (e : MachEvStep Arch.x86 abiReal prog tbl runtime { s1 with m := m } tr s4) :
    Past prog s1 s4 ∧ s4.m.pc = m.pc + 1 ∧ s4.m.regs 0 = ctxWord abiReal s1 (.xReg 0) := by
  obtain ⟨room, m₁, m', post, rpost, rfl⟩ := callXret_room (s := { s1 with m := m }) hop hx hnone e
  obtain ⟨hsp1, hmem1, hkeep1, -⟩ := post
  obtain ⟨hsp2, hkeep2, hmem2, hpc2, -⟩ := rpost
  have emem : m'.mem = m.mem.write64 (m.regs 4 - BitVec.ofNat 64 8) (prog.retAddr s1.func (m.pc + 1)) :=
    hmem2.trans hmem1
  rw [mem, regs] at emem
  have room' : s1.stackLo.toNat + 8 ≤ (m.regs 4).toNat := room
  rw [regs] at room'
  have hs := (s1.m.regs 4).isLt
  have ht := s1.stackTop.isLt
  have sub8 : (s1.m.regs 4 - BitVec.ofNat 64 8).toNat = (s1.m.regs 4).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hregs : ∀ q, q ≠ 0 → m'.regs q = s1.m.regs q := by
    intro q hq
    have up : ∀ q, q ≠ 0 → (m₁.set Arch.x86.retReg (ctxWord abiReal { s1 with m := m } (.xReg 0))).regs q =
        m₁.regs q := fun q hq => Function.update_of_ne hq _ _
    by_cases h4 : q = 4
    · subst h4
      have h1 : m'.regs 4 = (m₁.set Arch.x86.retReg (ctxWord abiReal { s1 with m := m } (.xReg 0))).regs 4 +
        BitVec.ofNat 64 8 := hsp2
      have h2 : m₁.regs 4 = m.regs 4 - BitVec.ofNat 64 8 := hsp1
      rw [h1, up 4 hq, h2, regs]
      exact BitVec.sub_add_cancel _ _
    · refine (hkeep2 q (by simp [MachEv.Arch.x86]) h4).trans ((up q hq).trans ?_)
      exact (hkeep1 q (by simp [MachEv.Arch.x86]) h4 (by simp [MachEv.Arch.x86])).trans (congrFun regs q)
  obtain ⟨h1, h2, -⟩ := sep
  have h1 : (s1.m.regs 13).toNat ≤ (ctxWord abiReal s1 .heapLimit).toNat := h1
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, hregs, fun a ha => ?_, ?_, ?_⟩, hpc2, ?_⟩
  · have ha1 : (s1.m.regs 4).toNat ≤ a.toNat := ha.1
    have ha2 := ha.2
    show m'.mem.read64 a = _
    rw [emem]
    exact BeamcProofs.Sim.F0.read64_write64_apart _ _ _ _
      (BeamcProofs.Sim.F0.apart_of_sep (.inr (by omega)) (by omega) (by omega))
  · refine heapView_write_outside (a := s1.m.regs 4 - BitVec.ofNat 64 8) emem rfl (hregs _ (by decide)) (by omega) ?_
    rcases h2 with h2 | h2
    · exact .inl (by omega)
    · exact .inr (show (s1.m.regs 13).toNat ≤ _ by omega)
  · exact lim_stack ap rfl (stack_word (b := s1.m.regs 4 - BitVec.ofNat 64 8) (by omega) (by omega) emem)
  · refine (hkeep2 0 (by simp [MachEv.Arch.x86]) (by decide)).trans ?_
    show Function.update m₁.regs Arch.x86.retReg (ctxWord abiReal { s1 with m := m } (.xReg 0)) Arch.x86.retReg = _
    rw [Function.update_self]
    show m.mem.read64 _ = s1.m.mem.read64 _
    rw [mem]

/-- **The machine as the walk reads it after the resolver**: `w` in the return register, at the op after the call. -/
def asBack (s : MachEv.State W) (w : BitVec 64) (q : Nat) : MachEv.State W := { s with m := (s.m.set 0 w).goto q }

theorem asBack_reg {s : MachEv.State W} {w : BitVec 64} {q r : Nat} (h : r ≠ 0) :
    (asBack s w q).m.regs r = s.m.regs r :=
  Function.update_of_ne h _ _

theorem asBack_ret {s : MachEv.State W} {w : BitVec 64} {q : Nat} : (asBack s w q).m.regs 0 = w := by
  show Function.update s.m.regs 0 w 0 = w
  rw [Function.update_self]

theorem asBack_view {s : MachEv.State W} {w : BitVec 64} {q : Nat} :
    heapView Arch.x86 prog (asBack s w q) = heapView Arch.x86 prog s :=
  heapView_congr rfl rfl (asBack_reg (by decide))

/-- What the walk reads of a state whose return register holds `w` already. -/
theorem reads_asBack {s : MachEv.State W} {w : BitVec 64} {q : Nat} (h : s.m.regs 0 = w) :
    Reads.ofState s.m = Reads.ofState (asBack s w q).m := by
  have e : Function.update s.m.regs 0 w = s.m.regs := by
    rw [← h]
    exact Function.update_eq_self 0 s.m.regs
  exact (congrArg (fun f => Reads.ofState { s.m with regs := f }) e).symm

/-- **Back from the resolver as from a compiled callee.** -/
theorem back_past {row rowC : MachEv.AbiRow} (cr : CalleeRun.CalleeRow row) (fc : Callee.FrameCert Arch.x86 prog)
    {t s1 s' : MachEv.State W} (site : SiteOk Arch.x86 abiReal prog t) (coll : rowC.collects = true)
    (noS : rowC.writtenSlots t.m = []) (cb : CallContract.CallBack Arch.x86 abiReal prog rowC t s1)
    (top : s1.stackTop = t.stackTop) (PP : Past prog s1 s') (w : BitVec 64) :
    CallContract.CallBack Arch.x86 abiReal prog row t (asBack s' w (t.m.pc + 1)) := by
  refine ResolverBack.callBack_silent cr fc site coll noS cb rfl PP.func PP.frames PP.outcome PP.entered PP.proc
    (fun r h => (asBack_reg h).trans (PP.regs r h)) (fun a ha => PP.mem a ⟨?_, ?_⟩) (asBack_view.trans PP.view)
  · rw [cb.sp]
    exact ha.1
  · rw [top]
    exact ha.2

/-- What a caller asks of the machine does not read the return register nor the pc. -/
theorem kept_asBack {a s : MachEv.State W} {w : BitVec 64} {q : Nat}
    (h : Kept Arch.x86 abiReal prog a (asBack s w q)) : Kept Arch.x86 abiReal prog a s := by
  have h1 := h.roots
  have h2 := h.procs
  rw [asBack_view] at h1 h2
  exact ⟨h.frames, (asBack_reg (s := s) (w := w) (q := q) (r := Arch.x86.ctxReg) (by decide)).symm.trans h.ctx,
    h.ctxAddr, h.stack, h1, h2, h.slim, h.lims⟩

/-- **What the resolver's row did with an admitted builtin's key.** -/
theorem resolver_holds {arch : Arch} {t s1 : MachEv.State W} {tr : Trace} {sig} {row : MachEv.AbiRow}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (sat : MachEv.RowSat arch abiReal prog runtime sig row t tr s1)
    (sem : row.sem = .applyMfa (.packed unpack) exportOf) {m fn nr : Nat}
    (key : unpack (arch.arg t.m 1) = some (m, fn, nr)) (small : nr < abiReal.xMax) :
    ∃ w₁, MachEv.resolveMfa arch abiReal prog runtime exportOf t tr w₁ s1 m fn nr := by
  unfold MachEv.RowSat at sat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, h, -⟩ := sat
  rw [sem] at h
  obtain ⟨m', f', a', key', hh⟩ := h
  have e := key.symm.trans key'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rw [if_pos small] at hh
  exact ⟨w₁, hh⟩

end Machine

/-! ## The macro step -/

section Span
variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- The events of a macro step whose ops but one are no runtime call. -/
theorem evs_at (T : WTrace P mabi) {k i k' : Nat} (hki : k ≤ i) (hik : i < k') (hin : InLen T.len k')
    (a : ∀ m, k ≤ m → m < i → P.tbl.calleeAt P.prog (T.st m).func (T.st m).m.pc = none)
    (b : ∀ m, i < m → m < k' → P.tbl.calleeAt P.prog (T.st m).func (T.st m).m.pc = none) :
    T.evs k (k' - k) = T.ev i := by
  obtain ⟨n, rfl⟩ : ∃ n, k' = i + 1 + n := ⟨k' - (i + 1), by omega⟩
  rw [show i + 1 + n - k = (i - k) + (n + 1) by omega, AheadStay.evs_skip T (i - k) k (n + 1) fun m h1 h2 =>
    silent_off (T.step m (hin.le (by omega))) (a m h1 (by omega)), show k + (i - k) = i by omega]
  show T.ev i ++ T.evs (i + 1) n = _
  rw [EmptyEnd.evs_silent T n (i + 1) hin fun m h1 h2 => b m (by omega) (by omega)]
  exact List.append_nil _

/-- A state at another op than a compare is at no check that fails. -/
theorem noFail_op {s : MachEv.State World} {op : beamc_core.mach.MachOp} (h : opOf P s = some op)
    (n : ∀ r im, op ≠ .CmpRI r im) : ¬ AtFail P s := by
  rintro ⟨-, _, _, _, -, -, h', -⟩
  exact n _ _ (Option.some.inj (h.symm.trans h'))

/-- **Back from the `CallInd` with a value the machine is at no check that fails**: a check after an indirect call is
against the non-value. -/
theorem noFail_ind {g q0 : Nat} (T : TableOf P g) {s : MachEv.State World} (hf : s.func = g) (hp : s.m.pc = q0 + 1)
    {r : U8} {n : U32} (o3 : (P.W g).mf.ops.val[q0]? = some (.CallInd r n)) {h : HeapView} {v : FullVal}
    (hv : FullRepr h (s.m.regs P.arch.retReg) v) : ¬ AtFail P s := by
  subst hf
  rintro ⟨-, q, l, im, (K | ⟨-, -, htr⟩), hpc, hopc, hreg⟩
  · obtain ⟨im', k, o1, conv, exc⟩ := K.cmp
    have hopc : P.prog.opAt s.func s.m.pc = some (.CmpRI (P.W s.func).p0.ri.cret im) := hopc
    have at_ : ∀ j, P.prog.opAt s.func j = (P.W s.func).mf.ops.val[j]? := by
      intro j
      simp [MachEv.Prog.opAt, T.code]
    obtain rfl : im = im' := by
      rw [at_, hpc, o1] at hopc
      cases hopc
      rfl
    obtain ⟨op, ho, alt⟩ := BeamcProofs.CertCheck.SegprodSound.call_exc_value_spec
      (exc { (P.W s.func).p0 with last_callind := q } rfl fun _ _ _ => rfl)
    rw [show q.val = q0 by omega, o3] at ho
    have hk : k = abi.TERM_THE_NON_VALUE := by
      cases ho
      rcases alt with ⟨_, _, h, -⟩ | ⟨_, _, -, hk, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩
      · cases h
      · exact hk
      · cases h
      · cases h
    obtain ⟨i1, c1, c2⟩ := conv
    have e : k.bv = im.bv.signExtend 64 := BeamcProofs.CertCheck.SegprodSound.imm_cast_bv c1 c2
    have e2 : s.m.regs P.arch.retReg = MachEv.theNonValue :=
      hreg.trans (e.symm.trans (by rw [hk]; exact RaisingRun.nonValue_bv))
    rw [e2] at hv
    exact FullRepr.not_theNonValue hv
  · unfold mach_verify.segprod.resolver_tramp_at at htr
    obtain ⟨i6, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    dsimp only at htr
    by_cases hge6 : i6 ≥ (P.W s.func).mf.ops.len
    · rw [if_pos hge6] at htr; cases Result.ok_injective htr
    rw [if_neg hge6] at htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo, hmo, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have hmo_eq : mo = .CallInd r n := by
      have hat : (P.W s.func).mf.ops.val[q.val]? = some (.CallInd r n) := by rw [show q.val = q0 by omega]; exact o3
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hat] at hmo
      exact (Result.ok_injective hmo).symm
    subst hmo_eq
    obtain ⟨packed, hpk, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have hpk' : packed = false := (Result.ok_injective hpk).symm
    subst hpk'
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    cases mo2 <;> try (dsimp only at htr; cases Result.ok_injective htr)
    rename_i c _
    cases c <;> try (dsimp only at htr; cases Result.ok_injective htr)
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨mo4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    cases mo4 <;> try (dsimp only at htr; cases Result.ok_injective htr)
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    rw [if_neg Bool.false_ne_true] at htr
    cases Result.ok_injective htr

/-- **The macro step of a resolver that returned lands** outside every cold stub, resolver's window and propagation
code: `i` the resolver, `j` the step's end, past its check. -/
theorem land_of {st : Nat → MachEv.State World} {k i j : Nat} (br : BranchRun P st k) (hki : k ≤ i) (hij : i + 3 ≤ j)
    (out : ¬ InRes P st i) (pass : ∀ m, k ≤ m → m < i → Passed P st m) (atR : AtResolver P (st i))
    (nz : (st (i + 1)).m.regs P.arch.retReg ≠ 0)
    {op : beamc_core.mach.MachOp} (hop : opOf P (st i) = some op) (ho : BeamcProofs.RouteB.E2.ResOp op)
    (mid : ∀ m, i < m → m < j → Mid P (st m))
    (last : ∀ r im, opOf P (st (j - 1)) ≠ some (.CmpRI r im)) (win : j = i + 3 → AtTailResolver P (st i))
    (nf : ¬ AtFail P (st j)) : ¬ InStub P st j ∧ ¬ Raising P st j ∧ ¬ InWindow P st j := by
  have quiet : ∀ m, i < m → m < j → P.tbl.calleeAt P.prog (st m).func (st m).m.pc = none :=
    fun m h1 h2 => (mid m h1 h2).quiet
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i0, sb, hi0, hat, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact br.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    rcases Nat.lt_trichotomy i0 i with h' | rfl | h'
    · exact onGoto_noStub (pass i0 h h').goto sb hat
    · obtain ⟨_, _, h1, -⟩ := hat
      rw [hop] at h1
      cases h1
      exact ho.ne_jcc _ _ rfl
    · exact (mid i0 h' hi0).noStub sb hat
  · have np : ¬ InProp P st j := by
      rintro (⟨i0, hi0, hu, hall⟩ | ⟨i0, hi0, hi2, rs0, -⟩)
      · rcases Nat.lt_trichotomy i0 i with h | rfl | h
        · obtain ⟨os, hos, -, p⟩ := hall i h (by omega)
          have hop' : os[(st i).m.pc]? = some op := by
            have h3 := hop
            unfold opOf MachEv.Prog.opAt at h3
            rw [hos] at h3
            exact h3
          rcases ho with ⟨_, _, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (propOp_notCall p hop').2.2 _ _ rfl
          · exact (propOp_notCall p hop').1 _ _ rfl
          · exact (propOp_notCall p hop').1 _ _ rfl
        · rcases hu with (⟨_, h3, -⟩ | ⟨_, _, _, h3, -⟩) | ⟨_, hc, ne, -⟩
          · rw [hop] at h3
            cases h3
            rcases ho with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · rw [hop] at h3
            cases h3
            rcases ho with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · obtain ⟨_, hc', hr'⟩ := atR.1
            cases hc'.symm.trans hc
            exact ne hr'
        · rcases hu with hu | ⟨_, hc, -⟩
          · exact (mid i0 h hi0).noUnwind hu.1
          · rw [quiet i0 h hi0] at hc
            cases hc
      · obtain ⟨_, hc', -⟩ := rs0.1
        cases hc'.symm.trans (quiet i0 (by omega) hi0)
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact raising_land np last (noRaise_of (quiet m (by omega) (by omega))) nf
  · rintro (⟨i0, h1, h2, rs, wt⟩ | ⟨i0, h1, h2, htr⟩)
    · rcases Nat.lt_trichotomy i0 i with h | rfl | h
      · omega
      · have := wt (win (by omega))
        omega
      · obtain ⟨_, hc', -⟩ := rs.1.1
        cases hc'.symm.trans (quiet i0 h h1)
    · rcases Nat.lt_trichotomy i0 i with h | rfl | h
      · exact out ⟨i0, h, .inr ⟨by omega, htr⟩⟩
      · exact nz htr.2.2
      · obtain ⟨_, hc', -⟩ := htr.1.1
        cases hc'.symm.trans (quiet i0 h h1)

end Span

section Run
variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

/-- **The macro step at a resolver that returned**, from the boundary `k` to `k'`: the resolver at `i`, its row to
`i + 1`, and silent ops. In a tail call it ends at the `FrameExit`, the answer still in `x_regs[0]`; else past the
`CallInd`, the answer in the return register. -/
structure Went (R : WRun P abiReal) (g k k' : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (i : Nat) :
    Prop where
  lo : k ≤ i
  hi : i + 3 ≤ k'
  out : ¬ InRes P R.T.st i
  pass : ∀ m, k ≤ m → m < i → Passed P R.T.st m
  res : Resolved P R.T.st i
  op : ∃ op, opOf P (R.T.st i) = some op ∧ BeamcProofs.RouteB.E2.ResOp op
  here : R.T.st i = movePc (R.T.st k) cl.pos.val
  mid : ∀ m, i < m → m < k' → Mid P (R.T.st m)
  last : ∀ r im, opOf P (R.T.st (k' - 1)) ≠ some (.CmpRI r im)
  win : k' = i + 3 → AtTailResolver P (R.T.st i)
  past : Past P.prog (R.T.st (i + 1)) (R.T.st k')
  shape : (TailRes (P.W g) cl ∧ (R.T.st k').m.mem = (R.T.st (i + 1)).m.mem ∧
      (R.T.st k').m.regs 0 = (R.T.st (i + 1)).m.regs 0 ∧ (R.T.st k').m.pc = cl.pos.val + 3 ∧
      ∃ n, opOf P (R.T.st k') = some (.FrameExit n)) ∨
    (∃ op imm args roots ws, cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) ∧
      k' = i + 4 ∧ (R.T.st k').m.regs 0 = ctxWord abiReal (R.T.st (i + 1)) (.xReg 0) ∧
      (R.T.st k').func = g ∧ (R.T.st k').m.pc = cl.pos.val + 3 + 1 ∧
      ∃ r n, (P.W g).mf.ops.val[cl.pos.val + 3]? = some (.CallInd r n)

/-- **The check of a resolver that returned** at `i`: a pc and flags later the run is past its `Jcc`. -/
theorem check_run (S : ProgStat P abiReal row sigs) {g : Nat} (hg : g < P.nfun) {k k' : Nat}
    (fk : (R.T.st k).func = g) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {i : Nat} {l : U32}
    (h3 : InLen R.T.len (i + 3)) (K : AtCheck P g R.T.st k i k' cl.sp cl.pos.val)
    (o1 : (P.W g).mf.ops.val[cl.pos.val + 1]? = some (.CmpRI (P.W g).p0.ri.cret 0#i32))
    (o2 : (P.W g).mf.ops.val[cl.pos.val + 2]? = some (.Jcc .Eq l)) :
    ∃ m : MState, R.T.st (i + 3) = { R.T.st (i + 1) with m := m } ∧ m.regs = (R.T.st (i + 1)).m.regs ∧
      m.mem = (R.T.st (i + 1)).m.mem ∧ m.pc = cl.pos.val + 3 := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, (S.fn g hg).table.code]
  have f1 : (R.T.st (i + 1)).func = g := K.back.func.trans fk
  have p1 := K.back.pc
  have e1 : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (R.T.st (i + 1)) (R.T.ev (i + 1)) (R.T.st (i + 2)) :=
    R.T.step (i + 1) (h3.le (by omega))
  have e2 : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (R.T.st (i + 2)) (R.T.ev (i + 2)) (R.T.st (i + 3)) :=
    R.T.step (i + 2) h3
  obtain ⟨m, h1, h2, h3, h4⟩ := check_steps (by rw [f1, p1, at_]; exact o1) (by rw [f1, p1, at_]; exact o2)
    (by rw [S.prod.cret]; exact K.res.2) e1 e2
  exact ⟨m, h1, h2, h3, by rw [h4, p1]⟩

/-- **`Went` at a tail call's resolver**, packed or of terms. -/
theorem went_tail (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun)
    {k k' : Nat} (hlt : k < k') (hin : InLen R.T.len k') (hB : MacroBounds.B P R.T.st k')
    (nB : ∀ j, k < j → j < k' → ¬ MacroBounds.B P R.T.st j) (br : BranchRun P R.T.st k) {pin : EntryPin} {ci : Usize}
    {y : WState} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin (R.T.st k) ci y cl)
    (hT : TailRes (P.W g) cl) (ret : ∀ i, k ≤ i → i < k' → R.T.st i = movePc (R.T.st k) cl.pos.val →
      AtResolver P (R.T.st i) → (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0) : ∃ i, Went R g k k' cl i := by
  have F := S.fn g hg
  have T := F.table
  have CL := cutLabels_of (S.facts g hg) F.entry
  have fk : (R.T.st k).func = g := A.pos.1.trans (S.shared g hg).2.2.2.2.2
  obtain ⟨hs, -⟩ := id A.bar
  have ok' := (T.inv ci hs).ok _ _ A.call
  obtain ⟨d, ab⟩ := A.absorb T
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  have htl0 : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
    (MacroPred.tail_mfa_at_congr ok'.pb.2 _ _).symm.trans (tailRes_mfa hT)
  obtain ⟨l, n1, o1, o2, o3, -⟩ := tail_ops htl0
  obtain ⟨i, K, rfl⟩ := span_tail (τ := trajOf R) r.frames r.pc S.prod T S.shared hg S.thunk CL hlt hin hB nB br
    fk ab hT.2.1 htl0 ret
  have K : AtCheck P g R.T.st k i (i + 3) cl.sp cl.pos.val := K
  obtain ⟨m, e3, mr, mm, mp⟩ := check_run S hg fk hin K o1 o2
  refine ⟨i, K.lo, by omega, K.out, K.pass, K.res, K.op, K.here, K.mid, K.jcc, fun _ => ⟨cl.pos, K.pos.1, ?_⟩, ?_,
    .inl ⟨hT, ?_, ?_, K.pc3, n1, ?_⟩⟩
  · rw [K.pos.2]
    exact htl0
  · rw [e3]
    exact past_check mr mm
  · rw [e3]
    exact mm
  · rw [e3]
    exact congrFun mr 0
  · show P.prog.opAt _ _ = _
    rw [K.func3, K.pc3, at_, o3]

/-- **A resolver's call hands a barrier back**, or it is a tail call's. -/
theorem resOp_answer {W : SegCalls} {ci : Usize} {j : Nat} {c : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c)
    (ne : NoErr (W.C ci)) (ho : BeamcProofs.RouteB.E2.ResOp c.op) :
    (∃ op imm args roots ws, c.r = .Ok (.Step (.Barrier op imm args roots) ws)) ∨ TailRes W c := by
  have ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n := by
    rcases ho with ⟨f, n, -, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
    · exact .inr (.inr ⟨f, n, h⟩)
    · exact .inl ⟨.ApplyMfa, n, h, by nofun⟩
    · exact .inl ⟨.ApplyFun, n, h, by nofun⟩
  rcases EventTgt.rt_answer hc ne ops with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
  · have e := c.eq
    rcases ho with ⟨f, n, -, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
    · rw [hr, h] at e
      obtain ⟨op, imm, args, roots, rfl⟩ := callFunc_bar e kind ws rfl
      exact .inl ⟨_, _, _, _, _, hr⟩
    · rw [hr, h] at e
      obtain ⟨-, -, -, -, args, roots, eq⟩ := one_op_applyMfa_step e
      exact .inl ⟨_, _, _, _, _, hr.trans (congrArg core.result.Result.Ok eq)⟩
    · rw [hr, h] at e
      obtain ⟨-, -, -, -, args, roots, eq⟩ := one_op_applyFun_step e
      exact .inl ⟨_, _, _, _, _, hr.trans (congrArg core.result.Result.Ok eq)⟩
  · exact .inr (EventTgt.tailRes_of hr ho)

/-- **The macro step of a resolver that returned** (`Went`), tail call or not. `xr`: where the call is no tail call the
resolver answered `beamc_xret`, so its `CallInd` comes straight back. -/
theorem went (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun)
    {dep : Nat → Nat → Bool} (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {k k' : Nat} (hlt : k < k') (hin : InLen R.T.len k') (hB : MacroBounds.B P R.T.st k')
    (nB : ∀ j, k < j → j < k' → ¬ MacroBounds.B P R.T.st j) (br : BranchRun P R.T.st k)
    (run : (R.T.st k).outcome = .running) {pin : EntryPin} {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin (R.T.st k) ci y cl)
    (ho : BeamcProofs.RouteB.E2.ResOp cl.op)
    (ret : ∀ i, k ≤ i → i < k' → R.T.st i = movePc (R.T.st k) cl.pos.val → AtResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0)
    (xr : ∀ i, k' = i + 4 → Resolved P R.T.st i → R.T.st i = movePc (R.T.st k) cl.pos.val →
      ¬ BeamcProofs.RouteB.Checker.MacroBounds.AtTailResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = P.prog.xret) : ∃ i, Went R g k k' cl i := by
  have F := S.fn g hg
  have T := F.table
  have CL := cutLabels_of (S.facts g hg) F.entry
  have fk : (R.T.st k).func = g := A.pos.1.trans (S.shared g hg).2.2.2.2.2
  obtain ⟨hs, -⟩ := id A.bar
  have I := T.inv ci hs
  have ne := T.noErr ci hs
  have ok' := I.ok _ _ A.call
  obtain ⟨d, ab⟩ := A.absorb T
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  have e := cl.eq
  rcases resOp_answer A.call ne ho with ⟨op, imm, args, roots, ws, hr⟩ | hT
  · -- no tail call
    rw [hr] at e
    obtain ⟨-, -, hrA⟩ := barrier_of_resOp ho e
    have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
      resolver_call_at_congr (ok'.pb.2.trans (one_op_ext cl.eq).rest) hrA
    obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres
    obtain ⟨i, K, rfl⟩ := span_resolver (τ := trajOf R) r.frames r.pc S.prod T S.shared hg S.thunk CL hlt hin hB nB br
      fk ab ho hres ret
    have K : AtCheck P g R.T.st k i (i + 4) cl.sp cl.pos.val := K
    obtain ⟨m, e3, mr, mm, mp⟩ := check_run S hg fk (hin.le (by omega)) K o1 o2
    have f1 : (R.T.st (i + 1)).func = g := K.back.func.trans fk
    have f3 := K.func3
    have p3 := K.pc3
    -- the row's end
    obtain ⟨cal, hcal, hres'⟩ := K.res.1.1
    have next := S.prod.next _ hres'
    have sat := (BeamcProofs.Sim.F0.step_call' hcal (R.T.step i (hin.le (by omega)))).2
    have hereI := here i (hin.le (by omega)) (by rw [K.here]; exact run)
    have run1 := (CallContract.rowSat_callBack sat next hereI.extra).running
    have here1 := here (i + 1) (hin.le (by omega)) run1
    have top : ((R.T.st (i + 1)).m.regs 4).toNat ≤ (R.T.st (i + 1)).stackTop.toNat := by
      have h1 := here1.frames.chain.top
      have h2 : ((R.T.st (i + 1)).m.regs 4).toNat ≤ RunFrames.entrySlot P.prog dep (R.T.st (i + 1)) := by
        unfold RunFrames.entrySlot
        exact Nat.le_add_right _ _
      omega
    have e4 : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (R.T.st (i + 3)) (R.T.ev (i + 3)) (R.T.st (i + 4)) :=
      R.T.step (i + 3) hin
    rw [x86, e3] at e4
    have ntail : ¬ BeamcProofs.RouteB.Checker.MacroBounds.AtTailResolver P (R.T.st i) := by
      rintro ⟨q', hq', ht'⟩
      rw [K.pos.2] at ht'
      obtain ⟨_, _, -, -, hfe, -⟩ := MacroWindow.tail_ops ht'
      have hq : q'.val = cl.pos.val := by rw [← hq', K.pos.1]
      rw [hq, o3] at hfe
      cases hfe
    have hx : m.regs (P.W g).p0.ri.cret.val = P.prog.xret := by
      rw [mr, S.prod.cret]
      exact xr i rfl K.res K.here ntail
    obtain ⟨PP, p4, r4⟩ := past_callXret mr mm here1.heap.sep here1.frames.ctxOut top
      (by rw [f1, mp, at_]; exact o3) hx S.xret e4
    have hop3 : opOf P (R.T.st (i + 3)) = some (.CallInd (P.W g).p0.ri.cret n1) := by
      show P.prog.opAt _ _ = _
      rw [f3, p3, at_, o3]
    refine ⟨i, K.lo, by omega, K.out, K.pass, K.res, K.op, K.here, fun q h1 h2 => ?_, fun _ _ h => ?_, fun h => ?_, PP,
      .inr ⟨⟨_, _, _, _, _, hr⟩, rfl, r4, PP.func.trans f1, by rw [p4, mp], _, _, o3⟩⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2 | rfl
      · exact K.mid q h1 h2
      · exact ⟨_, hop3, .inr (.inl ⟨_, _, rfl⟩)⟩
    · cases hop3.symm.trans h
    · omega
  · -- a tail call
    exact went_tail S r x86 hg hlt hin hB nB br A hT ret

/-! ## The stack relation after the call -/

/-- **The stack relation after a resolver that returned**, `RtOutRun.stack_after` over the silent ops from the row's
end `s1` to `s'`, with an optional raised exception `o`. -/
theorem stack_past_exc (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {names : List String} {pid : EntityId} (BL : BifLink P names pid) {t0 t s1 s' : MachEv.State World}
    (hpid : t0.proc.pid = pid) {q : Nat} (ht : t = movePc t0 q)
    (here : RunHere P dep t) {cal : MachEv.Callee} (next : (P.tbl.row cal).resumes = .next)
    (noPeek : (P.tbl.row cal).sem ≠ .recvPeek) (plain : (P.tbl.row cal).sem.ownsMailbox = false) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr s1)
    (PP : Past P.prog s1 s') (own : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a t →
      Kept P.arch abiReal P.prog a s') {ks : List (Kont World)} {σs σ1 σ' : State World}
    (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ1) (sstack : σ'.stack = σ1.stack)
    (shand : σ1.frame.handlers = [] → σ'.frame.handlers = []) (free : σ1.frame.caught = none)
    {o : Option Exception} (gains : Gains P.code o σ1 σ')
    (exc : ∀ e, o = some e → MachEv.ExcOf P.arch abiReal P.prog s' e ∧ e.stacktrace = .nil)
    (effect : ∀ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (P.tbl.row cal).sem t tr w₁ s1 →
      EffectAhead P.runtime P.prog.f0Adm t.proc.pid σs σ' t.proc.world w₁) :
    StackR P abiReal R row ks σ' s' := by
  obtain ⟨⟨run, npend⟩, sk, ahead, rc, nh, hd⟩ := stack
  have cb := CallContract.rowSat_callBack sat next here.extra
  have ahead1 : Ahead P.runtime P.arch P.prog σs t := AheadStay.ahead_move ht ahead
  have np1 : t.proc.pendingExit = none := (congrArg (fun s => s.proc.pendingExit) ht).trans npend
  have fr : s'.frames = t0.frames := PP.frames.trans (cb.frames.trans (congrArg (fun s => s.frames) ht))
  have fn' : s'.func = t0.func := PP.func.trans (cb.func.trans (congrArg (fun s => s.func) ht))
  have view : heapView P.arch P.prog s' = heapView P.arch P.prog s1 := by
    rw [x86]
    exact PP.view
  refine ⟨⟨PP.outcome.trans cb.running, ?_⟩, ?_, ?_, ?_, ?_,
    Held.gains free (hd.clear.of_eq (sstack.trans pk.stack)) gains exc⟩
  · rw [PP.proc]
    exact S.keep _ _ _ _ sat noPeek np1
  · exact CalleeRun.stackK_keep sk (sstack.trans pk.stack) fr fun a site ka =>
      own a site (by rw [ht]; exact AheadStay.kept_move ka)
  · have a1 : Ahead P.runtime P.arch P.prog σ' s1 := by
      obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
      refine Ahead.row (signals := P.tbl.signals) (fun h => by rw [htbl] at h; exact h) ahead1 sat plain (fun _ => here.extra) np1 effect
    exact a1.keep rfl rfl rfl (by rw [PP.proc]) (by rw [PP.proc]) (by rw [PP.proc])
      (by rw [view]; exact BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
  · rw [fn']
    exact rc
  · exact (nh.keep pk.handlers pk.stack).keep shand sstack

/-- **The stack relation after a resolver that returned**, `RtOutRun.stack_after` over the silent ops from the row's
end `s1` to `s'`. `own`: what the running activation keeps of its caller; `effect`: what the row and the source's step
did to the two worlds. -/
theorem stack_past (S : ProgStat P abiReal row sigs) (x86 : P.arch = Arch.x86) {dep : Nat → Nat → Bool}
    {names : List String} {pid : EntityId} (BL : BifLink P names pid) {t0 t s1 s' : MachEv.State World}
    (hpid : t0.proc.pid = pid) {q : Nat} (ht : t = movePc t0 q)
    (here : RunHere P dep t) {cal : MachEv.Callee} (next : (P.tbl.row cal).resumes = .next)
    (noPeek : (P.tbl.row cal).sem ≠ .recvPeek) (plain : (P.tbl.row cal).sem.ownsMailbox = false) {tr : Trace}
    (sat : MachEv.RowSat P.arch abiReal P.prog P.runtime P.tbl.signals (P.tbl.row cal) t tr s1)
    (PP : Past P.prog s1 s') (own : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a t →
      Kept P.arch abiReal P.prog a s') {ks : List (Kont World)} {σs σ1 σ' : State World}
    (stack : StackR P abiReal R row ks σs t0) (pk : ProcKeep σs σ1) (sstack : σ'.stack = σ1.stack)
    (shand : σ1.frame.handlers = [] → σ'.frame.handlers = []) (free : σ1.frame.caught = none)
    (gains : Gains P.code none σ1 σ')
    (effect : ∀ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (P.tbl.row cal).sem t tr w₁ s1 →
      EffectAhead P.runtime P.prog.f0Adm t.proc.pid σs σ' t.proc.world w₁) :
    StackR P abiReal R row ks σ' s' :=
  stack_past_exc S x86 BL hpid ht here next noPeek plain sat PP own stack pk sstack shand free gains nofun effect

/-- **The entry words after a resolver that returned** (`GcRun.entry_inline`), at `s'`, which the walk reads as
`asBack`. -/
theorem entry_past (x86 : P.arch = Arch.x86) {t0 t s' : MachEv.State World} {q q' : Nat} {w : BitVec 64}
    (ht : t = movePc t0 q) (own : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a t →
      EntryBack P.arch abiReal P.prog a t (asBack s' w q')) {eC : Nat → BitVec 64}
    (homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog t r = eC r) {ks : List (Kont World)} {σs : State World}
    (stack : CalleeRun.StackK P abiReal R row (SiteOk P.arch abiReal P.prog) (AtCall P.arch P.prog) ks σs t0)
    (ent : EntryCsr P abiReal eC ks t0) : EntryCsr P abiReal (homeCsr P.arch P.prog (asBack s' w q')) ks s' := by
  cases ks with
  | nil => trivial
  | cons K ks =>
    obtain ⟨site, top⟩ := top_of_stack stack K (by simp)
    have top : Kept P.arch abiReal P.prog K.call t := by
      rw [ht]
      exact AheadStay.kept_move top
    obtain ⟨h1, h2⟩ := ent
    have h1' : EntryHalf P.arch abiReal P.prog eC K.call t := by
      rw [ht]
      exact ⟨h1.keep, h1.root, h1.move.congr fun _ _ _ _ => rfl⟩
    have b := own K.call site top eC h1' homes
    have view : heapView P.arch P.prog (asBack s' w q') = heapView P.arch P.prog s' := by
      rw [x86]
      exact asBack_view
    have hr := b.root
    rw [view] at hr
    exact ⟨⟨b.keep, hr, b.move.congr fun _ _ _ _ => rfl⟩, h2⟩

end Run

/-! ## The walk at the call -/

section Here
variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g c k0 i : Nat}
  {π : Nat → Nat} {p : CPath} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}
  {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {t : List (Nat × Nat)} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
  {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}

/-- A cold trampoline has a `CallInd` at `pos + 3` followed by a `Label` at `pos + 4`. -/
theorem tramp_callInd_at {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    (htr : mach_verify.segprod.resolver_tramp_at p mf pos = ok true) :
    ∃ r n l_chk, mf.ops.val[pos.val + 3]? = some (.CallInd r n) ∧
      mf.ops.val[pos.val + 4]? = some (.Label l_chk) := by
  unfold mach_verify.segprod.resolver_tramp_at at htr
  obtain ⟨i6, hi6, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  dsimp only at htr
  by_cases hge6 : i6 ≥ mf.ops.len
  · rw [ite_eq_left hge6] at htr; cases Result.ok_injective htr
  rw [ite_eq_right hge6] at htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨mo2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  cases mo2 <;> try (dsimp only at htr; cases Result.ok_injective htr)
  rename_i c _
  cases c <;> try (dsimp only at htr; cases Result.ok_injective htr)
  obtain ⟨i3, hi3, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨mo3, hmo3, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨call_ok, hcok, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨i4, hi4, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  obtain ⟨mo4, hmo4, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
  cases mo4 <;> try (dsimp only at htr; cases Result.ok_injective htr)
  rename_i l_chk
  have add_ok_val : ∀ {a b c : Usize}, a + b = ok c → c.val = a.val + b.val := by
    intro a b c hab
    have e := UScalar.add_equiv a b
    rw [hab] at e
    exact e.2.1
  have hi3v : i3.val = pos.val + 3 := add_ok_val hi3
  have hi4v : i4.val = pos.val + 4 := add_ok_val hi4
  have ho4 : mf.ops.val[pos.val + 4]? = some (.Label l_chk) := by
    obtain ⟨lt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo4
    have h4 : mf.ops.val[i4.val]? = some (.Label l_chk) := by
      rw [List.getElem?_eq_getElem lt, eq]
    rwa [hi4v] at h4
  cases hck : call_ok with
  | false =>
    rw [hck] at htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
    have ite_ne : ∀ (b1 b2 : Bool),
        (if b1 = true then if b2 = true then (ok false : Result Bool) else ok false else ok false) ≠ ok true := by
      intro b1 b2; cases b1 <;> cases b2 <;> intro h <;> cases Result.ok_injective h
    exact False.elim (ite_ne _ _ htr)
  | true =>
    rw [hck] at hcok
    cases mo3 <;> try (dsimp only at hcok; cases Result.ok_injective hcok)
    rename_i r n
    have ho3 : mf.ops.val[pos.val + 3]? = some (.CallInd r n) := by
      obtain ⟨lt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo3
      have h3 : mf.ops.val[i3.val]? = some (.CallInd r n) := by
        rw [List.getElem?_eq_getElem lt, eq]
      rwa [hi3v] at h3
    exact ⟨r, n, l_chk, ho3, ho4⟩

/-- A `CallInd` whose successor is not a `Label` cannot sit inside a cold trampoline. -/
theorem not_tramp_of_ind {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize}
    (hno : ∀ (pc : Nat) r n l, mf.ops.val[pc]? = some (.CallInd r n) →
      mf.ops.val[pc + 1]? ≠ some (.Label l)) :
    mach_verify.segprod.resolver_tramp_at p mf pos ≠ ok true := by
  intro htr
  obtain ⟨r, n, l_chk, ho3, ho4⟩ := tramp_callInd_at htr
  exact hno (pos.val + 3) r n l_chk ho3 ho4

/-- **Both sides at a packed resolver's call** (SAME-REQUEST), `RtOutRun.direct_pair` with the resolver's key and the
x registers' words. -/

theorem resolver_pair {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (R0 : Reads) (S : ProgStat P mabi row sigs) (hg : g < P.nfun)
    (G : MoveStat P g) (K : Keys P unpack exportOf)
    (H : BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args cl)
    {f n : U32} (hop : cl.op = .CallFunc f n) (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (al8 : (σt.m.regs P.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (hcb : op = mach_verify.segprod.B_CALL_BIF)
    (key1 : ∀ (a1 : U8) (k : U64), cl.pB.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some k) → P.arch.arg σt.m 1 = k.bv)
    (hbif : ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
      op = mach_verify.segprod.B_CALL_BIF) :
    ∃ (a : SymStep) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc)
      (σ1 : State World) (tr1 : Trace) (m fn nr : U32) (vs : List FullVal) (own : Bool),
      ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
      BarStep P g ci y.2.2.1.step.val cl a mach_verify.segprod.B_CALL_BIF imm0 xs ro ∧
      ResVia (Quiet (P.X g).f (P.X g).base (P.X g).m) (P.X g).runtime (P.X g).code σs tr1 σ1 ∧
      AtBarrier (P.X g).f (P.X g).base σ1 ∧ σ1.currentModule = (P.X g).m ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧ BifRow (P.X g) σ1 m fn vs own ∧
      (own = true → mach_verify.segprod.resolver_tramp_at cl.pA (P.W g).mf cl.pos = ok true) ∧
      (own = false → mach_verify.segprod.resolver_tramp_at cl.pA (P.W g).mf cl.pos ≠ ok true) ∧
      (own = true → ResNamed ar psT ps' step) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
        ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∧
      unpack (P.arch.arg σt.m 1) = some (m.val, fn.val, nr.val) ∧
      F0Builtin (P.prog.atomName m.val) (P.prog.atomName fn.val) nr.val ∧
      mach_verify.segprod.admitted_builtin (P.W g).atoms m fn nr = ok true ∧
      nr.val ≤ 16 ∧
      ArgsRepr (heapView P.arch P.prog σt) ((List.range nr.val).map fun j => xWord mabi σt j) vs := by
  have F := S.fn g hg
  have hs := H.hs
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  obtain ⟨eA, eP, -⟩ := S.shared g hg
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨first, seenA, -⟩ := bar_at H
  obtain ⟨a1, k, m, fn, nr, barOp, imm0, xs, ro, arX, ar1, h1, h2, h3, hxw, gr, hk, himm, admDisj, q, r0, rets,
    arC, arc, ard, hq, hr0, hrets, hcc, hcr, gA⟩ := resolver_step I ne H.call hf hop ha first hbif
  obtain ⟨hopE, hii, hres, nn⟩ := iter_args H.iter ha hk
  obtain ⟨rfl, adm⟩ : barOp = mach_verify.segprod.B_CALL_BIF ∧
      BeamcProofs.RouteB.Checker.ResolverKey.Admitted (P.W g).atoms m fn nr := by
    rcases admDisj with h | ⟨h, -⟩
    · exact h
    · exfalso
      have : mach_verify.segprod.B_CALL_BIF = mach_verify.segprod.B_TAIL_APPLY := hcb.symm.trans (hopE.trans h)
      unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_TAIL_APPLY at this
      cases this
  obtain ⟨hxl, h16, -⟩ := BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hxw
  have hlen : args.val.length = nr.val := by
    have h := (BeamcProofs.CertCheck.SameArgs.resolveAll_good R0 hres).1
    rw [deref_val] at h
    exact h.trans hxl
  have pre := (F.grow i pi ci ar0 w0 y psT lits H.path.2.1 H.tgt).trans (iter_grow H.iter (good_of_event H.event)).1
  have hctx : pin.ctx = σt.proc.ctxAddr := by
    obtain ⟨_, _, _, -, -, ⟨h, -⟩, -⟩ := id H.body
    exact h
  obtain ⟨σ1, tr1, m', fn', vs, own, run, -, -, md, stop, safe, him, bifRow, nmd, resTy, repr⟩ :=
    bif_pair R0 CutStepGlue.gcGrows H.path.2.1 H.tgt H.hpc hs H.iter H.event hopE H.body seenA H.facts H.noNew
      F.call.lk F.call.lf F.call.stat F.call.small F.edge.wf F.edge.heap (by rw [eA]; exact al8) (by rw [eA]; exact hnc) hres nn
      (argWord := fun j => xWord mabi σt j)
      (fun coh e1 _ => BeamcProofs.CertCheck.SameArgs.resolver_words S.call.xr S.call.hoff hxw hres nn H.facts.1
        (gr.1.trans pre) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr F.room) H.facts.2.2.2.1 coh (e1.trans hctx))
  obtain ⟨own', htrT, htrF, himm_val⟩ :
      ∃ own' : Bool,
        (own' = true → mach_verify.segprod.resolver_tramp_at cl.pA (P.W g).mf cl.pos = ok true) ∧
        (own' = false → mach_verify.segprod.resolver_tramp_at cl.pA (P.W g).mf cl.pos ≠ ok true) ∧
        imm0.val = [UScalar.cast .U64 m, UScalar.cast .U64 fn] ++ (if own' then [1#u64] else []) := by
    rcases himm with ⟨hT, h⟩ | ⟨-, own', htr', h⟩
    · refine ⟨false, (by simp), ?_, by simpa using h⟩
      intro _ ht
      obtain ⟨_, n, -, -, h3⟩ := MacroWindow.resolver_ops (by
        unfold mach_verify.segprod.resolver_call_at
        rw [ht]; simp)
      obtain ⟨-, _, _, -, -, hfe, -⟩ := hT.2
      rw [h3] at hfe
      cases hfe
    · cases own' with
      | false => exact ⟨false, (by simp), (fun _ h_eq => by rw [htr'] at h_eq; cases Result.ok_injective h_eq), by simpa using h⟩
      | true => exact ⟨true, (fun _ => htr'), (by simp), by simpa using h⟩
  have e := him.symm.trans (hii.trans himm_val)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  have em : m' = m := cast64_inj e.1
  have ef : fn' = fn := cast64_inj e.2.1
  have eo : own = own' := by
    have h := e.2.2
    revert h
    clear * -
    cases own <;> cases own' <;> simp
  rw [em, ef, eo] at bifRow
  rw [eo] at nmd
  rw [hlen, eA, eP] at repr
  have noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps (G.chk ci hs) _ a ha).2 hk)
    rwa [deref_val] at h
  obtain ⟨r1, hr1, er1, -⟩ := F.rets ci _ cl H.call
  obtain rfl : r0 = r1 := Option.some.inj (hr0.symm.trans hr1)
  refine ⟨a, imm0, xs, ro, σ1, tr1, m, fn, nr, vs, own', ha, ⟨hk,
    BeamcProofs.CertCheck.BarrierRow.collects_bif,
    .inl (by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_PRIM; decide),
    ⟨q, rets, arC, arc, ard, hq, hcc, hcr, gA⟩, noNone,
    UScalar.cast .U32 r0, ?_, ?_⟩, run, stop, md, safe, bifRow, htrT, htrF, nmd,
    resTy (F.fwd ci hs) _ H.path.2.2.1 H.facts2.2.2.1, ?_,
    f0Builtin_of_check (K.atoms _ hg) adm, ?_, h16, repr⟩
  · exact (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans er1
  · have h := BeamcProofs.CertCheck.BarRetReg.callClobbers_onlyRets hcc
    rwa [hrets] at h
  · rw [key1 a1 k h1 h2, K.unpack, mfaDecode_vals h3]
  · obtain ⟨sm, sf, dm, df, hsm, hsf, hdm, hdf, hfb⟩ := adm
    have hm_lt : (UScalar.cast .Usize m : Usize).val < (Slice.len (P.W g).atoms).val := by
      rw [Slice.len_val]
      simp only [Slice.index_usize] at hsm
      split at hsm
      · simp at hsm
      · rename_i x hx
        simpa [UScalar.cast_val_eq] using (List.getElem?_eq_some_iff.mp hx).1
    have hf_lt : (UScalar.cast .Usize fn : Usize).val < (Slice.len (P.W g).atoms).val := by
      rw [Slice.len_val]
      simp only [Slice.index_usize] at hsf
      split at hsf
      · simp at hsf
      · rename_i x hx
        simpa [UScalar.cast_val_eq] using (List.getElem?_eq_some_iff.mp hx).1
    unfold mach_verify.segprod.admitted_builtin
    simp only [bind_ok, lift, ite_eq_right (show ¬ (UScalar.cast .Usize m : Usize) ≥ Slice.len (P.W g).atoms by
      scalar_tac), ite_eq_right (show ¬ (UScalar.cast .Usize fn : Usize) ≥ Slice.len (P.W g).atoms by
      scalar_tac), hsm, hsf]
    change (do
      let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm
      let s3 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf
      mach_verify.linear.table.f0_builtin s1 s3 (UScalar.cast .Usize nr)) = ok true
    simp only [hdm, hdf, bind_ok, hfb]

/-- **After a resolver that is no tail call the walk reads the machine as it is.** -/
theorem seen_step (T : TableOf P g) (hs : ci.val < (P.X g).segs.val.length) (sf : SegFwd (P.X g).segs.val[ci.val])
    {y' : WState} {a : SymStep} (ST : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a cl)
    (ho : BeamcProofs.RouteB.E2.ResOp cl.op) {op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : cl.r = .Ok (.Step (.Barrier op imm args roots) ws)) :
    seen (P.X g) (P.W g) ci σt y' = σt := by
  have I := T.inv ci hs
  have e := cl.eq
  rw [hr] at e
  obtain ⟨hpA, -, -⟩ := barrier_of_resOp ho e
  obtain ⟨c', hc', -, -, first⟩ := ST.follows sf I (lastOf_of ST I (.inl (by rw [hpA])))
  unfold seen
  refine if_neg ?_
  rintro ⟨c1, h1, -, lt⟩
  rw [hc'] at h1
  cases h1
  omega

/-- **After a tail call's resolver it reads the answer in `x_regs[0]`.** -/
theorem seen_tail (T : TableOf P g) (hs : ci.val < (P.X g).segs.val.length) {y' : WState} {a : SymStep}
    (ST : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a cl) (hT : TailRes (P.W g) cl) :
    seen (P.X g) (P.W g) ci σt y' = resultIn (P.X g) σt := by
  obtain ⟨hc', -, atF⟩ := tail_stays T hs ST hT
  unfold seen
  exact if_pos ⟨cl, hc', hT, by omega⟩

end Here

/-! ## The call -/

section Call
variable {World : Type} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P abiReal}

set_option maxHeartbeats 1000000 in
/-- **The machine's half after a resolver that returned** (`Went`), whichever it is (`cal`): it is back as from a
compiled callee with the word `w` in the return register, which is what the walk reads next (`walk`). It lands in the
same frame, keeps what each caller asks of it and the entry words, and carries the target's half of every accepted run
of the step. `bar`: what the step is there. -/
theorem back_resolver (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R)
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1))
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .rtcall)
    (arm : OnArm (P.X g) eC pin c π i p (R.T.st k.1)) {ks : List (Kont World)}
    (stack : StackR P abiReal R row ks σs (R.T.st k.1)) {ci : Usize} {y : WState}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (A : RtAt P g pin (R.T.st k.1) ci y cl) (he : k.2 = R.E k.1)
    (ra : ∃ pi ar0 w0 t ch, RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 t ∧
      t[i]? = some (y.2.2.1.step.val, ch))
    (hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val)) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g cl.pos.val = some cal) (next : (P.tbl.row cal).resumes = .next)
    (coll : (P.tbl.row cal).collects = true)
    (noBs : cal ≠ .rt .BsStartMatch ∧ cal ≠ .rt .BsMatch) {n : U32} (sc : BarTgtRun.SafeCall cl.op n)
    (named : n ≠ opt_verify.seg.NONE) (up : dep g cl.pos.val = true) {j1 : Nat} (V : Went R g k.1 k'.1 cl j1)
    (nf : ¬ AtFail P (R.T.st k'.1)) {w : BitVec 64}
    (hv : ∃ v, FullRepr (heapView P.arch P.prog (R.T.st k'.1)) w v)
    (bar : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op
        imm args cl),
      ∃ (a : SymStep) (op0 : U32) (imm0 : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32)
        (ro : alloc.vec.Vec opt_verify.seg.Loc),
        ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a ∧
        BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro ∧
        op0 ≠ certcheck_mach.path_check.B_PRIM ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
          ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term)
    (walk : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length) (y y' : WState) (a : SymStep),
      TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y → StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a cl →
      cl.pB.ri.sp.val = (P.X g).arch.spReg → cl.pB.ri.ctx.val = (P.X g).arch.ctxReg →
      TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) y' ∧
        Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) y').m =
          Reads.ofState (asBack (R.T.st k'.1) w (cl.pos.val + 1)).m) :
    Landed R g k k' ∧
    (∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
      Kept P.arch abiReal P.prog a (R.T.st k'.1)) ∧
    (EntryCsr P abiReal eC ks (R.T.st k.1) →
      EntryCsr P abiReal (homeCsr P.arch P.prog (asBack (R.T.st k'.1) w (cl.pos.val + 1))) ks (R.T.st k'.1)) ∧
    ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op
        imm args cl),
      (CallTgt (P.X g) eC (homeCsr P.arch P.prog (asBack (R.T.st k'.1) w (cl.pos.val + 1))) pin c (P.cm g k0)
        (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0
        ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
      (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
        HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
      (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
        ∃ q, RegHolds st2 q r.val)) ∧
      ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
        RegHolds st2 q r.val →
          (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg q = w := by
  have F := S.fn g hg
  obtain ⟨eA, -, -, -, -, eF⟩ := S.shared g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', -, -⟩ := macro_at r hop he
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have hk2 : k'.2 = 0 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd he (Nat.ne_of_lt h)
    · exact h
  have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by have := V.hi; omega)
  have sat := (BeamcProofs.Sim.F0.step_call' (c := cal) (by rw [V.here, ft]; exact hcal) (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  have cb0 := CallContract.rowSat_callBack sat next hereS.extra
  have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' (PP.outcome.trans cb0.running)
  have fE : (R.T.st k'.1).func = g := PP.func.trans (cb0.func.trans fk)
  have frE : (R.T.st k'.1).frames = (R.T.st k.1).frames := PP.frames.trans cb0.frames
  -- where it lands
  obtain ⟨_, hopj, resj⟩ := V.op
  obtain ⟨l1, l2, l3⟩ := land_of br V.lo V.hi V.out V.pass V.res.1 V.res.2 hopj resj V.mid V.last V.win nf
  have land : Landed R g k k' := ⟨l1, fE, by rw [frE], l2, l3⟩
  have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
    have h := atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk frE
    rwa [show k' = (k'.1, 0) from Prod.ext rfl hk2] at h
  -- the machine back from the call, as from a compiled callee
  have up : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true := by
    rw [ft]
    exact up
  have site : SiteOk P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) := by
    have h1 := hereS.probe.window cs.probe
    have h2 := RunFrames.entrySlot_up (prog := P.prog) up
    rw [x86]
    exact ⟨RunSites.chainUp_of_run cs.run hereS.frames up, RunSites.frameUp_of_run hereS.frames up, hereS.heap.sep,
      by omega⟩
  have lims1 := BarTgtRun.stack_between (R := R) (Nat.le_succ j1) hi1
  rw [V.here] at lims1
  have limsE := BarTgtRun.stack_between (R := R) (show j1 ≤ k'.1 by have := V.hi; omega) hin'
  rw [V.here] at limsE
  have cbV : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
      (asBack (R.T.st k'.1) w (cl.pos.val + 1)) := by
    have fc := S.ret.fc
    rw [x86] at fc site cb0 ⊢
    exact back_past S.ret.row fc site coll ((tblFacts_of S x86).noSlots _ _ noBs.1 noBs.2) cb0 lims1.1 PP _
  have own : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
      Kept P.arch abiReal P.prog a (asBack (R.T.st k'.1) w (cl.pos.val + 1)) ∧
      EntryBack P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val)
        (asBack (R.T.st k'.1) w (cl.pos.val + 1)) := by
    have fc := S.ret.fc
    have sat' := sat
    rw [x86] at fc site cbV sat' ⊢
    have le : (lim (R.T.st k'.1)).toNat ≤ (lim (movePc (R.T.st k.1) cl.pos.val)).toNat := by
      rw [PP.lim]
      exact KeptStep.lim_row (limFacts_of S) sat'
    have sl : CallContract.StackLim abiReal (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) :=
      KeptStep.stackLim_of limsE.2 hereE.probe le
    exact fun a sa ka => CalleeRun.kept_call_site S.ret.row.collects S.ret.row.noSlots saveLayout_x86 fc sa ka
      (RunSites.atCall_of_run hereS.frames up ka.frames ka.lims.1) site cbV sl limsE
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ := bar_here S hg hp hx hl hk hI A ra
    obtain ⟨a, _, _, _, _, ha, BS, -⟩ := bar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  refine ⟨land, fun a sa ka => ?_, fun ent =>
    entry_past x86 (t0 := R.T.st k.1) rfl (fun a sa ka => (own a sa ka).2) homes stack.2.1 ent, ?_⟩
  · have h := (own a sa ka).1
    rw [x86] at h ⊢
    exact kept_asBack h
  -- the target's half, at every accepted run
  intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H
  obtain ⟨a, _, _, _, _, ha, BS, hopN, resTy⟩ := bar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H
  have hs := H.hs
  have I := F.table.inv ci hs
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id H.body
  obtain ⟨hka, -⟩ := id BS
  obtain ⟨a', ha', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H.iter H.event (.inl ⟨_, _, _, _, rfl⟩)
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  obtain ⟨a2, sT⟩ := stepTo_of H.iter H.event (.inl ⟨_, _, _, _, rfl⟩)
    (by rw [hn']; exact bar_lt H.run hs H.tgt hy ha hka I.cap) H.call
  have ri := (I.lp _ _ H.call).2.ri
  obtain ⟨pc, seenV⟩ := walk ci hs y _ a2 tpc sT (by rw [ri, eA]; exact F.ri.1) (by rw [ri, eA]; exact F.ri.2)
  have vV : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog
      (asBack (R.T.st k'.1) w (cl.pos.val + 1)) := by
    rw [x86]
    exact asBack_view.symm
  have hr0 : (asBack (R.T.st k'.1) w (cl.pos.val + 1)).m.regs P.arch.retReg = w := by
    rw [e0, asBack_ret]
  have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
    intro ⟨hopB, _⟩
    obtain ⟨est, -⟩ := barrier_at H.iter
    have ha' : ((P.X g).segs.val[ci.val]'H.hs).steps.val[step.val]? = some a := by
      rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]
      exact ha
    have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' BS.kind
    rw [← eop] at hopB
    exact absurd hopB hopN
  refine ⟨barTgt_core R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H sc named ha BS (Nat.le_of_lt hlt) hin'
    trav' pc cbV (cbV.rootsMove S.ret.row.collects) seenV vV rfl (.inl ?_) resTy notMap
    (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_of_here S cs hereS fk
      (fun hfz => by
        rcases sc with ⟨f, h⟩ | ⟨sym, h⟩
        · exact cs.run.depth.callFunc g cl.pos.val f n (by
            simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
            exact cl.atOp.trans (congrArg some h))
        · exact cs.run.callRt g cl.pos.val sym n (by
            simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
            exact cl.atOp.trans (congrArg some h)) hfz)), fun bar hbar => ?_⟩
  · obtain ⟨v, hv⟩ := hv
    exact ⟨v, by rw [hr0]; exact hv⟩
  · rw [seenV]
    exact held_core R0 S hg H ha BS (R' := Reads.ofState (asBack (R.T.st k'.1) w (cl.pos.val + 1)).m) hr0 hbar notMap

set_option maxHeartbeats 1000000 in
/-- **What a packed resolver's call did** (`StepFacts.out` there): its builtin returned, the source past its row or
owing its return, or it raised, the source raising the same. -/
theorem out_resolver (R0 : Reads) (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86) {g : Nat}
    (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g) (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : CodeStatic P.prog P.tbl dep fl) (epo : EpochOpens R)
    (pwo : RetsOpen R) {names : List String} {pid : EntityId} (BL : BifLink P names pid)
    (hpid : ∀ m, InLen R.T.len m → (R.T.st m).proc.pid = pid) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) {f0 : Nat}
    (init : MachEv.Init P.arch abiReal P.prog f0 (R.T.st 0))
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    (callers : ∀ m pc cal, InLen R.T.len m → P.tbl.calleeAt P.prog (R.T.st m).func pc = some cal →
      ¬ CallChecks.Quiet cal → ∀ fr ∈ (R.T.st m).frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧
        RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1))
    {c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev} (hop : R.T.hop R.B R.E k ev k')
    (trav : R.Trav g c k0 i k) {π : Nat → Nat} (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World}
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
    (stop : AtBarrier (P.X g).f (P.X g).base σ1) (pk : ProcKeep σs σ1) {f n : U32} (hcop : cl.op = .CallFunc f n)
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (hbif : ∀ op imm xs roots ws, cl.r = .Ok (.Step (.Barrier op imm xs roots) ws) →
      op = mach_verify.segprod.B_CALL_BIF)
    (hcb : ∀ a' barOp' imm' xs' ro',
      ((P.X g).segs.val[ci.val]?.bind fun s => s.steps.val[y.2.2.1.step.val]?) = some a' →
      a'.kind = .Barrier barOp' imm' xs' ro' → barOp' = mach_verify.segprod.B_CALL_BIF) :
    RtOut P abiReal R (StackR P abiReal R row) g c k0 (push π i (p.choice i)) i eC pin ks σs σ1 k ev k'
      (movePc (R.T.st k.1) cl.pos.val) := by
  have F := S.fn g hg
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have fk : (R.T.st k.1).func = g := A.pos.1.trans eF
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  have hth := S.thunk f hf
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have hin : InLen R.T.len k.1 := hin'.le (Nat.le_of_lt hlt)
  have br := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  -- the row
  have next := S.prod.next _ (.inl rfl)
  have coll : (P.tbl.row (.thunk .applyMfaPacked)).collects = true := by
    obtain ⟨thunkOf, unpack', exportOf', htbl⟩ := S.tbl
    rw [htbl]
    rfl
  have hopP : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some hcop)
  have hcal : P.tbl.calleeAt P.prog g cl.pos.val = some (.thunk .applyMfaPacked) := by
    simp [MachEv.AbiTable.calleeAt, hopP, hth]
  -- the machine at the call: it gets there whatever the resolver does
  obtain ⟨d, ab⟩ := A.absorb F.table
  obtain ⟨j, hkj, hjk, hsj, -⟩ := OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
    (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab (fun _ h => by rw [hcop] at h; cases h)
    (fun _ h => by rw [hcop] at h; cases h)
  have hsj : R.T.st j = movePc (R.T.st k.1) cl.pos.val := hsj
  have hinj : InLen R.T.len j := hin'.le (Nat.le_of_lt hjk)
  have hereS : RunHere P dep (movePc (R.T.st k.1) cl.pos.val) := by
    have h := here j hinj (by rw [hsj]; exact stack.1.1)
    rwa [hsj] at h
  -- both sides at the call
  have hm := r.mem k.1 (hin'.le (Nat.le_of_lt hlt))
  have al8 := hm.al8
  have hnc : ∀ a, (R.T.st k.1).proc.youngLo.toNat ≤ a → a + 8 ≤ ((R.T.st k.1).m.regs P.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → (R.T.st k.1).proc.ctxAddrs y = false := fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1)
  have key1 : ∀ (a1 : U8) (kk : U64), cl.pB.ri.args.val[1]? = some a1 →
      mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some kk) →
      P.arch.arg (R.T.st k.1).m 1 = kk.bv := by
    intro a1 kk h1 h2
    have h := arg1_run (σ := R.T.st) (ev := R.T.ev) (n := j) (g := g) (fun q hq => R.T.step q (hinj.le (by omega))) init
      (by rw [hsj]; exact stack.1.1) (by rw [hsj]; exact fk) (S.facts g hg).code (c := cl)
      (congrArg (fun s => s.m.pc) hsj) hcop (F.args _ _ cl A.call)
      (cs.run.noPoll_at_of (op := cl.op)
        (by rw [hsj, fk]; simp [MachEv.Prog.opAt, (S.facts g hg).code, movePc, MState.goto, cl.atOp])
        (by rw [hcop]; simp)) h1 h2
    rw [hsj] at h
    exact h
  obtain ⟨pi0, ci0, ar00, w00, t0, y0, psT0, ps0, lits0, arA, arB, stA, stB, curA, curB, step0, op0, imm0, args0, H⟩ :=
    bar_here S hg hp hx hl hk hI A ra
  have hcb_of : ∀ {pi' ci' : Usize} {ar0' : BeamcCore.Opt.ssa_sym.sym.Arena} {w0' : U64} {t' : List (Nat × Nat)}
      {y' : WState} {psT' ps'' : certcheck_mach.path_check.P} {lits' : certcheck_word.Lits}
      {ar' ar2' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' st2' : certcheck_mach.MState}
      {cur' cur2' : certcheck_mach.Cursor} {step' op' : U32} {imm' : alloc.vec.Vec U64}
      {args' : alloc.vec.Vec U32}
      (H' : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2'
        st' st2' cur' cur2' step' op' imm' args' cl), op' = mach_verify.segprod.B_CALL_BIF := by
    intro pi' ci' ar0' w0' t' y' psT' ps'' lits' ar' ar2' st' st2' cur' cur2' step' op' imm' args' H'
    obtain ⟨_, a0, ha0⟩ := barrier_at H'.iter
    obtain ⟨first0, -⟩ := bar_at H'
    obtain ⟨_, _, _, _, _, barOp0, _, _, _, _, _, -, -, -, -, -, hk0, -⟩ :=
      resolver_step (F.table.inv ci' H'.hs) (F.table.noErr ci' H'.hs) H'.call hf hcop ha0 first0 hbif
    have hopE := (iter_args H'.iter ha0 hk0).1
    obtain ⟨piR, ar0R, w0R, tR, chR, raR, hnR⟩ := ra
    obtain ⟨ch', hn'⟩ := H'.here
    obtain ⟨eci, estep⟩ := BeamcProofs.RouteB.Checker.CallResume.same_step H'.run raR hn' hnR
    have hstep : ((P.X g).segs.val[ci.val]?.bind fun s => s.steps.val[y.2.2.1.step.val]?) = some a0 := by
      rw [← eci, ← estep]
      simp [List.getElem?_eq_getElem H'.hs, ha0]
    exact hopE.trans (hcb a0 barOp0 _ _ _ hstep hk0)
  have hcb0 : op0 = mach_verify.segprod.B_CALL_BIF := hcb_of H
  obtain ⟨a, immB, xs, ro, σ1', tr1', m, fn, nr, vs, own, ha, BS, run', stop', md, safe, bifRow, htrT, htrF, -, -, key, adm, hadm_ok, h16, same⟩ :=
    resolver_pair R0 S hg G K H hcop hf al8 hnc hcb0 key1 hbif
  obtain ⟨eσ, -⟩ := sil_det run' run stop' stop
  rw [eσ] at md safe bifRow
  have key : unpack (P.arch.arg (movePc (R.T.st k.1) cl.pos.val).m 1) = some (m.val, fn.val, nr.val) := key
  have same : ArgsRepr (heapView P.arch P.prog (movePc (R.T.st k.1) cl.pos.val))
      ((List.range nr.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) vs := same
  have small : nr.val < abiReal.xMax := by
    have h : abiReal.xMax = 256 := by simp [abiReal]
    omega
  have vlen : vs.length = nr.val := by
    have h := List.Forall₂.length_eq same
    simpa using h.symm
  have ah1 : Ahead P.runtime P.arch P.prog σ1 (movePc (R.T.st k.1) cl.pos.val) :=
    stack.2.2.1.keep pk.world pk.mailbox pk.pid rfl rfl rfl (BeamcProofs.CertCheck.CutWalk.viewLe_refl _)
  obtain ⟨naX, buX, flX, ahX, modX, hmod, sameX⟩ :=
    own_ctx S hg BL (hpid k.1 hin) (s := movePc (R.T.st k.1) cl.pos.val) md A.pos.1 ah1 adm vlen same
  -- the homes
  have homes : ∀ r ∈ P.arch.csrs, homeCsr P.arch P.prog (R.T.st k.1) r = eC r := by
    obtain ⟨_, _, _, _, _, -, -, hcr, -⟩ := BS.clob
    have fr := BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr BS.noNone
      fun h => S.ret.fc.noSave0 g (by rw [frame, h]; rfl)
    rw [x86] at fr
    exact homes_bar x86 S.shared hg F S.ret.fc frame R0 CutStepGlue.gcGrows H ha BS.kind BS.col fr
  have free : σ1.frame.caught = none := RtOutRun.free_bif bifRow md (by
    rw [e5]
    exact pos_quiet S.shared hg F.edge.rows stack.2.2.2.2.2.pos run pk)
  -- the row and a source step that calls the builtin make the same request
  have effect : ∀ {tr : Trace} {s1 : MachEv.State World} (σ' : State World), Called P.runtime σ1 σ' m.val fn.val vs →
      ∀ w₁, MachEv.RowSem.holds P.arch abiReal P.prog P.runtime (P.tbl.row (.thunk .applyMfaPacked)).sem
        (movePc (R.T.st k.1) cl.pos.val) tr w₁ s1 →
      EffectAhead P.runtime P.prog.f0Adm (movePc (R.T.st k.1) cl.pos.val).proc.pid σs σ'
        (movePc (R.T.st k.1) cl.pos.val).proc.world w₁ := by
    intro tr s1 σ' called w₁ hh
    rw [K.sem] at hh
    obtain ⟨m', f', a', key', hh⟩ := hh
    rw [key] at key'
    cases key'
    rw [if_pos small] at hh
    obtain ⟨-, -, hh⟩ := hh
    rw [if_pos (Or.inl adm)] at hh
    obtain ⟨us, outcome, repr, call, step, -⟩ := hh
    exact effect_of_call pk called ⟨us, outcome, by simpa using (List.Forall₂.length_eq repr).symm, call, repr, step⟩
      adm hmod same
  by_cases raised : ∃ i, k.1 ≤ i ∧ i < k'.1 ∧ R.T.st i = movePc (R.T.st k.1) cl.pos.val ∧ AtResolver P (R.T.st i) ∧
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0
  · -- the builtin raised
    obtain ⟨ir, hki, hik, hsi, atR, hz⟩ := raised
    rw [hsi] at atR
    have hcalS : P.tbl.calleeAt P.prog (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc =
        some (.thunk .applyMfaPacked) := by
      rw [ft]
      exact hcal
    have sat := (BeamcProofs.Sim.F0.step_call' (by rw [hsi]; exact hcalS) (R.T.step ir (hin'.le hik))).2
    rw [hsi] at sat
    obtain ⟨w₁, -, -, hh⟩ := resolver_holds sat K.sem key small
    rw [if_pos (Or.inl adm)] at hh
    obtain ⟨us, outcome, repr, -, hstep, ans⟩ := hh
    cases outcome with
    | returned v => exact absurd (ans.1.symm.trans hz) BL.xret0
    | raised e =>
      cases own with
      | true =>
        -- Option B cold trampoline: r0 = 0 -> l_rerr -> MovRI r0, TNV -> Jmp l_chk -> pos + 4
        have htr_ok : mach_verify.segprod.resolver_tramp_at cl.pA (P.W g).mf cl.pos = ok true := htrT rfl
        have htr_p0 : mach_verify.segprod.resolver_tramp_at (P.W g).p0 (P.W g).mf cl.pos = ok true := by
          have hrb := ((F.table.inv ci0 H.hs).ok _ _ H.call).pb.2
          have hrest := hrb.trans (one_op_ext cl.eq).rest
          rwa [AbsorbedOf.resolver_tramp_at_congr hrest] at htr_ok
        have htr_st : HasResolverTramp P (R.T.st ir) := ⟨cl.pos, by rw [hsi]; rfl, by
          have : (R.T.st ir).func = g := by rw [hsi]; exact ft
          rw [this]; exact htr_p0⟩
        have htrR : TrampRaised P R.T.st ir := ⟨by rwa [hsi], htr_st, hz⟩
        have hcb_op : P.prog.opAt g cl.pos.val = some cl.op := by
          simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
          exact cl.atOp
        have hsat_i := sat
        have cb_i := CallContract.rowSat_callBack hsat_i next hereS.extra
        have at_g : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
          intro j; simp [MachEv.Prog.opAt, F.table.code]
        obtain ⟨l_rerr, l_chk, atPos, r0, hr0, o1, o2, o4, hlp, hno, om, oj⟩ := MacroWindow.tramp_ops htr_p0
        have hlp' := S.prod.lp g _ F.table.code
        have h1 : (R.T.st (ir + 1)).func = g := cb_i.func.trans ft
        have p1 : (R.T.st (ir + 1)).m.pc = cl.pos.val + 1 := cb_i.pc
        have op1 : P.prog.opAt (R.T.st (ir + 1)).func (R.T.st (ir + 1)).m.pc =
            some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by rw [h1, p1, at_g]; exact o1
        have hno_res_i : ¬ BifRaised P R.T.st ir := by
          rintro ⟨c', hc', hnr, -⟩
          obtain ⟨⟨c0, hc0, hr0c⟩, -⟩ := atR
          cases Option.some.inj (hc0.symm.trans (by rwa [hsi] at hc'))
          exact hnr hr0c
        have hnot_b_of_np : ∀ m, ir < m → m < ir + 6 → m ≤ k'.1 → ¬ InProp P R.T.st m → m < k'.1 := by
          intro m h1m h2m hmk hnp
          by_contra h
          have heq : k'.1 = m := by omega
          exact RunBounds.tramp_not_boundary (τ := trajOf R) S.prod hin'
            (fun g' hg' => cutLabels_of (S.facts g' hg') (S.fn g' hg').entry)
            (fun m' hm' hs' => r.stub m' hm' hs') htrR (by omega) (by omega) hB (heq ▸ hnp)
        have hnp_i : ∀ q, q = ir → ¬ ((UnwindJump P (R.T.st q) ∧ ¬ ∃ r, q = r + 2 ∧ TrampRaised P R.T.st r) ∨
            BifRaised P R.T.st q) := by
          rintro q rfl (⟨hu, -⟩ | hb)
          · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;>
              (rw [opOf, hsi, ft] at hopq; change P.prog.opAt g cl.pos.val = _ at hopq; rw [hcb_op, hcop] at hopq; cases hopq)
          · exact hno_res_i hb
        have hnp_inl_lt : ∀ m q, ir < m → q < ir →
            (∀ t, q < t → t < m → ∃ ops, P.prog.funcs[(R.T.st t).func]? = some ops ∧
              (R.T.st (t + 1)).func = (R.T.st t).func ∧
              RunOp P.arch P.prog (R.T.st t).func ops (R.T.st t).m.pc (R.T.st (t + 1)).m.pc) → False := by
          intro m q hm hq ch
          obtain ⟨ops, hops, -, hstep⟩ := ch ir hq hm
          rw [hsi, ft, F.table.code] at hops
          cases Option.some.inj hops
          have hcl_at : (P.W g).mf.ops.val[(R.T.st ir).m.pc]? = some cl.op := by
            rw [hsi]; change (P.W g).mf.ops.val[cl.pos.val]? = some cl.op; exact cl.atOp
          exact (propOp_notCall hstep hcl_at).2.2 _ _ hcop
        have hnp_inr_lt : ∀ q, q < ir → ir ≤ q + 2 → AtResolver P (R.T.st q) →
            (R.T.st (q + 1)).m.regs P.arch.retReg = 0 → False := by
          intro q hqi hq2 hrq hzq
          obtain ⟨⟨c', hcal', hcr'⟩, qr, hqr, hshq⟩ := hrq
          have hq_fn : P.prog.funcs[(R.T.st q).func]? ≠ none := by
            intro hn; simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hn] at hcal'
          have hsat_q := (BeamcProofs.Sim.F0.step_call' hcal' (R.T.step q (hin'.le (by omega)))).2
          have hcb_q := CallContract.rowSat_callBack hsat_q (S.prod.next c' hcr') (here q (hin'.le (by omega))
            (MacroPred.edge_running (R.T.step q (hin'.le (by omega))))).extra
          cases hqf : P.prog.funcs[(R.T.st q).func]? with
          | none => exact hq_fn hqf
          | some opsq =>
            have hmfq := S.prod.ops _ _ hqf
            have ⟨lq, hoq1_raw, hoq2_raw⟩ : ∃ lq,
                (P.W (R.T.st q).func).mf.ops.val[qr.val + 1]? =
                  some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) ∧
                (P.W (R.T.st q).func).mf.ops.val[qr.val + 2]? = some (.Jcc .Eq lq) := by
              rcases hshq with hshq | hshq
              · obtain ⟨lq, _, ho1, ho2, -⟩ := MacroWindow.resolver_ops hshq
                exact ⟨lq, ho1, ho2⟩
              · obtain ⟨lq, _, ho1, ho2, -⟩ := MacroWindow.tail_ops hshq
                exact ⟨lq, ho1, ho2⟩
            have hoq1 : P.prog.opAt (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc =
                some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) := by
              rw [hcb_q.func, hcb_q.pc, hqr]
              simp only [MachEv.Prog.opAt, hqf, hmfq, Option.bind_eq_bind, Option.bind_some]
              exact hoq1_raw
            rcases (show ir = q + 1 ∨ ir = q + 2 by omega) with rfl | rfl
            · rw [hsi, ft] at hoq1
              change P.prog.opAt g cl.pos.val = _ at hoq1
              rw [hcb_op, hcop] at hoq1; cases hoq1
            · obtain ⟨-, eq2⟩ := BeamcProofs.RouteB.E2.step_cmpRI hoq1 (R.T.step (q + 1) (hin'.le (by omega)))
              have hoq2 : P.prog.opAt (R.T.st (q + 2)).func (R.T.st (q + 2)).m.pc = some (.Jcc .Eq lq) := by
                rw [eq2]; simp only [MState.adv, MState.setFlags, hcb_q.func, hcb_q.pc, hqr, MachEv.Prog.opAt, hqf, hmfq,
                  Option.bind_eq_bind, Option.bind_some]
                exact hoq2_raw
              rw [hsi, ft] at hoq2
              change P.prog.opAt g cl.pos.val = _ at hoq2
              rw [hcb_op, hcop] at hoq2; cases hoq2
        have hgt1 : ir + 1 < k'.1 := hnot_b_of_np (ir + 1) (by omega) (by omega) (by omega) (by
          rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inl_lt (ir + 1) q (by omega) hqi ch
            · exact hnp_i q (by omega) hd
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inr_lt q hqi (by omega) hrq hzq
            · have hqi' : q = ir := by omega
              rw [hqi'] at hntq
              exact hntq htr_st)
        obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI op1 (R.T.step (ir + 1) (hin'.le (by omega)))
        have hgt2 : ir + 2 < k'.1 := hnot_b_of_np (ir + 2) (by omega) (by omega) (by omega) (by
          rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inl_lt (ir + 2) q (by omega) hqi ch
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hnp_i ir rfl hd
              · have hq1' : q = ir + 1 := by omega
                rw [hq1'] at hd
                rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
                · simp [MachEv.AbiTable.calleeAt, op1] at hc'
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inr_lt q hqi (by omega) hrq hzq
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hntq htr_st
              · have hq1' : q = ir + 1 := by omega
                rw [hq1'] at hrq
                obtain ⟨c', hc', -⟩ := hrq.1
                simp [MachEv.AbiTable.calleeAt, op1] at hc')
        have hcond : (R.T.st (ir + 2)).m.condition .Eq = some true := by
          rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]; rw [S.prod.cret]; simpa using hz
        obtain ⟨l', hlab_mf, hlab_eq⟩ := hlp'.2 l_rerr.val atPos hlp hno
        obtain ⟨q3, hlab_q, e3⟩ := step_of_jccTaken (by rw [e2]; simp only [MState.adv, MState.setFlags]; rw [h1]; exact F.table.code)
          (by rw [e2]; simp only [MState.adv, MState.setFlags, h1, p1]; exact o2) hcond
          (R.T.step (ir + 2) (hin'.le (by omega)))
        have hlab_at_mf : (P.W g).mf.ops.val[atPos.val]? = some (.Label l_rerr) := by
          rcases hlab_eq with h | h
          · have : l' = l_rerr := UScalar.eq_of_val_eq h; rwa [this] at hlab_mf
          · have hbel : l_rerr.val < (P.W g).mf.num_labels.val :=
              (S.prod.below g _ F.table.code) q3 l_rerr hlab_q
            have hlen_lp := hlp'.1
            omega
        have hq3_eq : q3 = atPos.val := S.prod.uniq g _ F.table.code l_rerr q3 atPos.val hlab_q hlab_at_mf
        subst hq3_eq
        have op2 : P.prog.opAt (R.T.st (ir + 2)).func (R.T.st (ir + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
          rw [e2]; simp only [MState.adv, MState.setFlags, h1, p1, at_g]; exact o2
        have op3 : P.prog.opAt (R.T.st (ir + 3)).func (R.T.st (ir + 3)).m.pc = some (.Label l_rerr) := by
          rw [e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1, at_g]; exact hlab_at_mf
        have hgt3 : ir + 3 < k'.1 := hnot_b_of_np (ir + 3) (by omega) (by omega) (by omega) (by
          rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inl_lt (ir + 3) q (by omega) hqi ch
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hnp_i ir rfl hd
              · rcases (show q = ir + 1 ∨ q = ir + 2 by omega) with hq' | hq' <;> rw [hq'] at hd
                · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                  · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
                  · simp [MachEv.AbiTable.calleeAt, op1] at hc'
                · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
                  · exact hnt ⟨ir, rfl, htrR⟩
                  · simp [MachEv.AbiTable.calleeAt, op2] at hc'
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inr_lt q hqi (by omega) hrq hzq
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hntq htr_st
              · obtain ⟨c', hc', -⟩ := hrq.1
                rcases (show q = ir + 1 ∨ q = ir + 2 by omega) with hq' | hq' <;> rw [hq'] at hc' <;>
                  simp [MachEv.AbiTable.calleeAt, op1, op2] at hc')
        have e4' := step_of_label (by rw [e3, e2]; exact h1 ▸ F.table.code)
          (by rw [e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1]; exact hlab_at_mf)
          (R.T.step (ir + 3) (hin'.le (by omega)))
        have op4 : P.prog.opAt (R.T.st (ir + 4)).func (R.T.st (ir + 4)).m.pc =
            some (.MovRI r0 abi.TERM_THE_NON_VALUE) := by
          rw [e4', e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1, at_g]; exact om
        have hgt4 : ir + 4 < k'.1 := hnot_b_of_np (ir + 4) (by omega) (by omega) (by omega) (by
          rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inl_lt (ir + 4) q (by omega) hqi ch
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hnp_i ir rfl hd
              · rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 by omega) with hq' | hq' | hq' <;> rw [hq'] at hd
                · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                  · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
                  · simp [MachEv.AbiTable.calleeAt, op1] at hc'
                · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
                  · exact hnt ⟨ir, rfl, htrR⟩
                  · simp [MachEv.AbiTable.calleeAt, op2] at hc'
                · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                  · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op3] at hopq
                  · simp [MachEv.AbiTable.calleeAt, op3] at hc'
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inr_lt q hqi (by omega) hrq hzq
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hntq htr_st
              · obtain ⟨c', hc', -⟩ := hrq.1
                rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 by omega) with hq' | hq' | hq' <;>
                  rw [hq'] at hc' <;> simp [MachEv.AbiTable.calleeAt, op1, op2, op3] at hc')
        have e5' := step_of_movRI (by rw [e4', e3, e2]; exact h1 ▸ F.table.code)
          (by rw [e4', e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1]; exact om)
          (R.T.step (ir + 4) (hin'.le (by omega)))
        have hgt5 : ir + 5 < k'.1 := hnot_b_of_np (ir + 5) (by omega) (by omega) (by omega) (by
          rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inl_lt (ir + 5) q (by omega) hqi ch
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hnp_i ir rfl hd
              · rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 ∨ q = ir + 4 by omega) with hq' | hq' | hq' | hq' <;>
                  rw [hq'] at hd
                · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                  · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
                  · simp [MachEv.AbiTable.calleeAt, op1] at hc'
                · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
                  · exact hnt ⟨ir, rfl, htrR⟩
                  · simp [MachEv.AbiTable.calleeAt, op2] at hc'
                · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                  · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op3] at hopq
                  · simp [MachEv.AbiTable.calleeAt, op3] at hc'
                · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                  · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op4] at hopq
                  · simp [MachEv.AbiTable.calleeAt, op4] at hc'
          · rcases Nat.lt_or_ge q ir with hqi | hqi
            · exact hnp_inr_lt q hqi (by omega) hrq hzq
            · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
              · exact hntq htr_st
              · obtain ⟨c', hc', -⟩ := hrq.1
                rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 ∨ q = ir + 4 by omega) with hq' | hq' | hq' | hq' <;>
                  rw [hq'] at hc' <;> simp [MachEv.AbiTable.calleeAt, op1, op2, op3, op4] at hc')
        have e6_raw : ∃ q6, BeamcProofs.Sim.LabelAt (P.W g).mf.ops.val l_chk q6 ∧
            R.T.st (ir + 6) = { R.T.st (ir + 5) with m := (R.T.st (ir + 5)).m.goto q6 } := by
          obtain ⟨ev', s5', hs5, heq5⟩ : ∃ ev' s5', MachEvStep P.arch abiReal P.prog P.tbl P.runtime
              (R.T.st (ir + 5)) ev' s5' ∧ s5' = R.T.st (ir + 6) :=
            ⟨_, _, R.T.step (ir + 5) (hin'.le (by omega)), rfl⟩
          have hf5 : (R.T.st (ir + 5)).func = g := by rw [e5', e4', e3, e2]; exact h1
          have ho5 : (P.W g).mf.ops.val[(R.T.st (ir + 5)).m.pc]? = some (.Jmp l_chk) := by
            rw [e5', e4', e3, e2]; simp only [MState.adv, MState.set, MState.setFlags, MState.goto]; exact oj
          have o5' : P.prog.opAt (R.T.st (ir + 5)).func (R.T.st (ir + 5)).m.pc = some (.Jmp l_chk) := by
            rw [hf5, at_g]; exact ho5
          cases hs5 with
          | localOp _ hops' ms _ =>
            rw [hf5] at hops'
            rw [F.table.code] at hops'
            cases Option.some.inj hops'
            cases ms with
            | jmp h1' hl => rw [ho5] at h1'; cases h1'; exact ⟨_, hl, heq5.symm⟩
            | _ => simp [ho5] at *
          | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, o5'] at hc'
          | callInd _ hop' => rw [o5'] at hop'; cases hop'
          | callXret _ hop' => rw [o5'] at hop'; cases hop'
          | tailInd _ hop' => rw [o5'] at hop'; cases hop'
          | callFunc _ hop' => rw [o5'] at hop'; cases hop'
          | tailFunc _ hop' => rw [o5'] at hop'; cases hop'
          | xret _ hop' => rw [o5'] at hop'; cases hop'
          | xretTop _ hop' => rw [o5'] at hop'; cases hop'
          | retTop _ hop' => rw [o5'] at hop'; cases hop'
          | ret _ hop' => rw [o5'] at hop'; cases hop'
          | frameNop _ hop' => simp [o5'] at hop'
          | frameEnter _ hop' => rw [o5'] at hop'; cases hop'
          | frameExit _ hop' => rw [o5'] at hop'; cases hop'
          | trap _ hop' => rw [o5'] at hop'; cases hop'
          | jumpTable _ hop' => rw [o5'] at hop'; cases hop'
        obtain ⟨q6, hq6_lab, e6'⟩ := e6_raw
        have hq6_eq : q6 = cl.pos.val + 4 := S.prod.uniq g _ F.table.code l_chk q6 (cl.pos.val + 4) hq6_lab o4
        subst hq6_eq
        have r0_val : r0.val = P.arch.retReg := S.prod.rets0 g r0 hr0
        have hki6 : k'.1 = ir + 6 := by
          by_contra hne
          exact nB (ir + 6) (by omega) (by omega) (.inr (.inr (.inl (.inr ⟨ir, htrR, rfl⟩))))
        have nv : (R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue := by
          rw [hki6, e6', e5', e4', e3, e2]; simp [MState.adv, MState.set, MState.setFlags, MState.goto, r0_val,
            abi.TERM_THE_NON_VALUE, MachEv.theNonValue]
        have fE : (R.T.st k'.1).func = g := by rw [hki6, e6', e5', e4', e3, e2]; exact h1
        have pE : (R.T.st k'.1).m.pc = cl.pos.val + 4 := by rw [hki6, e6', e5', e4', e3, e2]; rfl
        have frE : (R.T.st k'.1).frames = (R.T.st k.1).frames := by
          rw [hki6, e6', e5', e4', e3, e2]; exact cb_i.frames
        have hk2 : k'.2 = 0 := by
          rcases id hop with ⟨h, -⟩ | ⟨-, h, -⟩
          · exact absurd he (Nat.ne_of_lt h)
          · exact h
        have PP : Past P.prog (R.T.st (ir + 1)) (R.T.st k'.1) := by
          have hr_ne : ∀ r, r ≠ 0 → r ≠ r0.val := fun r hr => by rw [r0_val, e0]; exact hr
          refine ⟨fE.trans h1.symm, ?_, ?_, ?_, ?_, fun r hr => ?_, fun a _ => ?_, ?_, ?_⟩
          · rw [hki6, e6', e5', e4', e3, e2]
          · rw [hki6, e6', e5', e4', e3, e2]
          · rw [hki6, e6', e5', e4', e3, e2]
          · rw [hki6, e6', e5', e4', e3, e2]
          · rw [hki6, e6', e5', e4', e3, e2]
            dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
            exact Function.update_of_ne (hr_ne r hr) _ _
          · rw [hki6, e6', e5', e4', e3, e2]; rfl
          · rw [hki6, e6', e5', e4', e3, e2]
            exact BeamcProofs.RouteB.Checker.CutUnwind.heapView_congr rfl (by
              dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
              have hne_h : Arch.x86.heapReg ≠ r0.val := by
                have := hr_ne P.arch.heapReg (by rw [x86]; decide)
                rwa [x86] at this
              exact Function.update_of_ne hne_h _ _) rfl
          · rw [hki6, e6', e5', e4', e3, e2]; rfl
        have np6 : ¬ InProp P R.T.st (ir + 6) := by
          rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
          · rcases Nat.lt_trichotomy q ir with hqi | rfl | hqi
            · exact hnp_inl_lt (ir + 6) q (by omega) hqi ch
            · exact hnp_i q rfl hd
            · rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 ∨ q = ir + 4 ∨ q = ir + 5 by omega) with
                hq' | hq' | hq' | hq' | hq' <;> rw [hq'] at hd
              · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
                · simp [MachEv.AbiTable.calleeAt, op1] at hc'
              · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
                · exact hnt ⟨ir, rfl, htrR⟩
                · simp [MachEv.AbiTable.calleeAt, op2] at hc'
              · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op3] at hopq
                · simp [MachEv.AbiTable.calleeAt, op3] at hc'
              · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op4] at hopq
                · simp [MachEv.AbiTable.calleeAt, op4] at hc'
              · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
                · rcases hu with ⟨_, hopq, _⟩ | ⟨_, p', _, -, hp', hopr⟩
                  · simp [opOf, e5', e4', e3, e2, h1, at_g, MState.adv, MState.set, MState.setFlags, MState.goto, oj] at hopq
                  · have hp_eq : p' = atPos.val + 1 := by
                      simp [e5', e4', e3, e2, MState.adv, MState.set, MState.setFlags, MState.goto] at hp'; omega
                    rw [hp_eq, show (R.T.st (ir + 5)).func = g by rw [e5', e4', e3, e2]; exact h1, at_g, om] at hopr
                    cases hopr
                · simp [MachEv.AbiTable.calleeAt, e5', e4', e3, e2, h1, at_g, MState.adv, MState.set, MState.setFlags, MState.goto, oj] at hc'
          · rcases Nat.lt_or_eq_of_le (show ir ≤ q by omega) with hqi | rfl
            · obtain ⟨-, opq, hoq, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hqi (by omega)
              rcases RunBounds.res_call hrq hoq with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
            · omega
        have np_k : ¬ InProp P R.T.st k'.1 := by rw [hki6]; exact np6
        have hno_win : ¬ InWindow P R.T.st k'.1 := by
          rintro hw
          rw [hki6] at hw
          rcases hw with ⟨m, h1m, h2m, hrm, _⟩ | ⟨m, h1m, h2m, htm⟩
          · rcases Nat.lt_trichotomy m ir with hmi | hm_eq | hmi
            · exact (RunBounds.no_nested (τ := trajOf R) S.prod (hin'.le (by omega)) hrm hmi (by omega)) (by change AtResolver P (R.T.st ir); rwa [hsi])
            · rw [hm_eq] at hrm; exact hrm.2 hz
            · obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hmi (by omega)
              rcases RunBounds.res_call hrm.1 hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
          · rcases Nat.lt_trichotomy m ir with hmi | hm_eq | hmi
            · exact (RunBounds.no_nested_tramp (τ := trajOf R) S.prod (hin'.le (by omega)) htm hmi (by omega)) (by change AtResolver P (R.T.st ir); rwa [hsi])
            · omega
            · obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hmi (by omega)
              rcases RunBounds.res_call htm.1 hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
        have hno_fail : ¬ AtFail P (R.T.st k'.1) :=
          noFail_op (by rw [opOf, fE, pE, at_g]; exact o4) (fun _ _ h => by cases h)
        have hno_raise : ¬ AtRaise P (R.T.st k'.1) := by
          rintro ⟨_, hopr⟩
          change P.prog.opAt (R.T.st k'.1).func (R.T.st k'.1).m.pc = _ at hopr
          rw [fE, pE, at_g, o4] at hopr; cases hopr
        have land : Landed R g k k' := by
          refine ⟨?_, fE, by rw [frE], ?_, hno_win⟩
          · exact StubBounds.noStub_boundary (τ := trajOf R) S.prod hin'
              (fun m' hm' hs' => r.stub m' (hin'.le hm') hs') hB np_k
          · rintro (hp | hst | ⟨m, hm_eq, hm_f⟩)
            · exact np_k hp
            · exact hno_fail hst
            · have hm_eq' : m = ir + 5 := by omega
              subst hm_eq'
              have ho5_m : opOf P (R.T.st (ir + 5)) = some (.Jmp l_chk) := by
                rw [opOf, e5', e4', e3, e2, h1, at_g]; exact oj
              rcases hm_f with hf' | hr'
              · exact noFail_op ho5_m (fun _ _ h => by cases h) hf'
              · rcases hr' with ⟨_, hopr⟩
                change opOf P (R.T.st (ir + 5)) = _ at hopr
                rw [ho5_m] at hopr; cases hopr
        have trav' : R.ATrav k0 (i + 1) (k'.1, 0) := by
          have h := atrav_next S r hg hop trav ep hI hp hx hl arm he ⟨land.stub, land.func, land.prop, land.window⟩ fk frE
          rwa [show k' = (k'.1, 0) from Prod.ext rfl hk2] at h
        have hin1 : InLen R.T.len (ir + 1) := hin'.le (by omega)
        have hereE : RunHere P dep (R.T.st k'.1) := here k'.1 hin' (PP.outcome.trans cb_i.running)
        have up : dep (movePc (R.T.st k.1) cl.pos.val).func (movePc (R.T.st k.1) cl.pos.val).m.pc = true := by
          rw [ft]; exact cs.run.depth.callFunc _ _ _ _ hopP
        have site : SiteOk P.arch abiReal P.prog (movePc (R.T.st k.1) cl.pos.val) := by
          have h1s := hereS.probe.window cs.probe
          have h2s := RunFrames.entrySlot_up (prog := P.prog) up
          rw [x86]
          exact ⟨RunSites.chainUp_of_run cs.run hereS.frames up, RunSites.frameUp_of_run hereS.frames up,
            hereS.heap.sep, by omega⟩
        have lims1 := BarTgtRun.stack_between (R := R) (Nat.le_succ ir) hin1
        rw [hsi] at lims1
        have limsE := BarTgtRun.stack_between (R := R) (show ir ≤ k'.1 by omega) hin'
        rw [hsi] at limsE
        have cbV : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val)
            (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) := by
          have fc := S.ret.fc
          rw [x86] at fc site cb_i ⊢
          exact back_past S.ret.row fc site coll ((tblFacts_of S x86).noSlots _ _ (by nofun) (by nofun))
            cb_i lims1.1 PP _
        have own_k : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
            Kept P.arch abiReal P.prog a (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) ∧
            EntryBack P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val)
              (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) := by
          have fc := S.ret.fc
          have sat' := sat
          rw [x86] at fc site cbV sat' ⊢
          have le : (lim (R.T.st k'.1)).toNat ≤ (lim (movePc (R.T.st k.1) cl.pos.val)).toNat := by
            rw [PP.lim]
            exact KeptStep.lim_row (limFacts_of S) sat'
          have sl : CallContract.StackLim abiReal (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) :=
            KeptStep.stackLim_of limsE.2 hereE.probe le
          exact fun a sa ka => CalleeRun.kept_call_site S.ret.row.collects S.ret.row.noSlots saveLayout_x86 fc sa ka
            (RunSites.atCall_of_run hereS.frames up ka.frames ka.lims.1) site cbV sl limsE
        have own1 : ∀ a, SiteOk P.arch abiReal P.prog a → Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
            Kept P.arch abiReal P.prog a (R.T.st k'.1) := fun a sa ka => by
          have h := (own_k a sa ka).1; rw [x86] at h ⊢; exact kept_asBack h
        have ent : EntryCsr P abiReal eC ks (R.T.st k.1) →
            EntryCsr P abiReal (homeCsr P.arch P.prog (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)))
              ks (R.T.st k'.1) := fun ent0 =>
          entry_past x86 (t0 := R.T.st k.1) rfl (fun a sa ka => (own_k a sa ka).2) homes stack.2.1 ent0
        have hev : ev = R.T.ev ir := by
          rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
          · exact absurd he (Nat.ne_of_lt h)
          · rw [h]
            obtain ⟨i0, hki0, hik0, hsi0, -, pass0⟩ :=
              OpenTgtOf.to_call (τ := trajOf R) r.frames r.pc S.thunk F.table
                (cutLabels_of (S.facts g hg) F.entry) hlt hin' hB br fk ab
                (fun _ h => by rw [hcop] at h; cases h) (fun _ h => by rw [hcop] at h; cases h)
            have hi_eq : ir = i0 := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
              · have hc := (pass0 ir hki hlt').call
                change P.tbl.calleeAt P.prog (R.T.st ir).func (R.T.st ir).m.pc = none at hc
                rw [hsi, hcalS] at hc; cases hc
              · have htr0 : HasResolverTramp P (R.T.st i0) := ⟨cl.pos, by change (R.T.st i0).m.pc = _; rw [show R.T.st i0 = (trajOf R).st i0 from rfl, hsi0]; rfl, by
                  have : (R.T.st i0).func = g := by change ((trajOf R).st i0).func = g; rw [hsi0]; exact ft
                  rw [this]; exact htr_p0⟩
                have atR_ir : AtResolver P (R.T.st ir) := by rwa [hsi]
                have atR0 : AtResolver P (R.T.st i0) := by
                  have hsi0' : R.T.st i0 = movePc (R.T.st k.1) cl.pos.val := hsi0
                  rwa [hsi0']
                by_cases hz0 : (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0
                · have htrR0 : TrampRaised P R.T.st i0 := ⟨atR0, htr0, hz0⟩
                  have hlt6 : ir < i0 + 6 := by
                    by_contra hge
                    exact nB (i0 + 6) (by omega) (by omega) (.inr (.inr (.inl (.inr ⟨i0, htrR0, rfl⟩))))
                  obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR0 hgt' hlt6
                  rcases RunBounds.res_call atR_ir hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                    (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
                · have hr0' : Resolved P R.T.st i0 := ⟨atR0, hz0⟩
                  have hlt4 : ir < i0 + 4 := by
                    by_contra hge
                    exact nB (i0 + 4) (by omega) (by omega) (.inr (.inr (.inl (.inl ⟨i0, hr0', .inl rfl⟩))))
                  obtain ⟨-, -, -, opm, hom, h4⟩ := MacroWindow.resolver_at (τ := trajOf R) S.prod (hin'.le (by omega)) hr0' hgt' hlt4
                  rcases RunBounds.res_call atR_ir hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at h4
            rw [hi_eq]
            exact evs_at R.T hki0 hik0 hin' (fun m hkm hmi => (pass0 m hkm hmi).call)
              (fun m hmi hmk => by
                have hmi' : ir < m := by rw [hi_eq]; exact hmi
                obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hmi' (by omega)
                rcases h5 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;>
                  (change P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = _ at hom
                   simp [MachEv.AbiTable.calleeAt, hom]))
        have excE : ∀ e', some e = some e' → MachEv.ExcOf P.arch abiReal P.prog (R.T.st k'.1) e' ∧ e'.stacktrace = .nil := by
          rintro _ ⟨rfl⟩
          have hm_k : (R.T.st k'.1).m.mem = (R.T.st (ir + 1)).m.mem := by rw [hki6, e6', e5', e4', e3, e2]; rfl
          have hh_k : (R.T.st k'.1).m.regs P.arch.heapReg = (R.T.st (ir + 1)).m.regs P.arch.heapReg := by
            rw [hki6, e6', e5', e4', e3, e2]
            dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
            exact Function.update_of_ne (show P.arch.heapReg ≠ r0.val by rw [r0_val, e0, x86]; decide) _ _
          exact ⟨(BeamcProofs.RouteB.Checker.CutUnwind.excOf_congr hm_k hh_k PP.proc).mpr ans.2, ans.2.2.2⟩
        have after : ∀ σ', σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
            Called P.runtime σ1 σ' m.val fn.val vs → Gains P.code (some e) σ1 σ' →
            StackR P abiReal R row ks σ' (R.T.st k'.1) := fun σ' h1s h2s h3s h4s =>
          stack_past_exc S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.sem]; nofun) (by rw [K.sem]; rfl) sat PP own1 stack pk
            h1s h2s free h4s excE (effect σ' h3s)
        have threwX : BifThrew (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val)
            (R.T.ev ir) w₁ (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) m.val fn.val nr.val us e := by
          rw [eA, eP, e4]
          exact ⟨by simpa using (List.Forall₂.length_eq repr).symm, adm, repr, hstep⟩
        have tgt : ∀ pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
            (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2
              step op imm args cl),
            (CallTgt (P.X g) eC (homeCsr P.arch P.prog (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1))) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
              σs (R.T.st k.1) (R.T.st k'.1) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step
              ar2 st2 cur2 ∧
            (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
              HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
              RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m) ∧
            (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] →
              ∃ q, RegHolds st2 q r.val)) ∧
            ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r, bar.results.val = [r] → ∀ q,
              RegHolds st2 q r.val →
                (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m).reg q =
                  MachEv.theNonValue := by
          intro pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm args H'
          obtain ⟨a, immB, xs, ro, _, _, _, _, _, _, ownP, ha', BS', -, -, -, -, -, -, htrTP, hnmd', hresTy', -, -, -, -, -⟩ :=
            resolver_pair R0 S hg G K H' hcop hf al8 hnc (hcb_of H') key1 hbif
          have hs' := H'.hs
          have I' := F.table.inv ci hs'
          have hy' := BeamcProofs.RouteB.Checker.Walk.iter_running H'.iter
          obtain ⟨_, _, _, -, -, -, -, -, -, tpc'⟩ := id H'.body
          obtain ⟨hka', -⟩ := id BS'
          obtain ⟨a', ha2', hn'⟩ := BeamcProofs.CertCheck.OpenTgt.event_next H'.iter H'.event (.inl ⟨_, _, _, _, rfl⟩)
          obtain rfl : a = a' := Option.some.inj (ha'.symm.trans ha2')
          obtain ⟨a2, sT⟩ := stepTo_of H'.iter H'.event (.inl ⟨_, _, _, _, rfl⟩)
            (by rw [hn']; exact bar_lt H'.run hs' H'.tgt hy' ha' hka' I'.cap) H'.call
          have ri' := (I'.lp _ _ H'.call).2.ri
          have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inl ⟨f, n, hf, hcop⟩
          have hr_s : ∃ op' imm' xs' ro' ws', cl.r = .Ok (.Step (.Barrier op' imm' xs' ro') ws') := by
            rcases resOp_answer H'.call (F.table.noErr ci hs') ho with h | h
            · exact h
            · obtain ⟨-, -, _, _, -, -, hfe, -⟩ := h
              obtain ⟨_, _, _, hci', -⟩ := tramp_callInd_at htr_p0
              rw [hci'] at hfe; cases hfe
          obtain ⟨op', imm', xs', ro', ws', hrb'⟩ := hr_s
          have named : n ≠ opt_verify.seg.NONE := by
            rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨f', n', h, hn⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
            · cases Option.some.inj (h.symm.trans hopP)
              exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
            · cases h.symm.trans hopP
            · cases h.symm.trans hopP
          have hsp_k : (R.T.st k'.1).m.regs P.arch.spReg = (movePc (R.T.st k.1) cl.pos.val).m.regs P.arch.spReg := by
            rw [hki6, e6', e5', e4', e3, e2]
            dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
            rw [Function.update_of_ne (by rw [r0_val, e0, x86]; decide)]
            exact cb_i.sp
          have hctx_k : (R.T.st k'.1).m.regs P.arch.ctxReg = (movePc (R.T.st k.1) cl.pos.val).m.regs P.arch.ctxReg := by
            rw [hki6, e6', e5', e4', e3, e2]
            dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
            rw [Function.update_of_ne (by rw [r0_val, e0, x86]; decide)]
            exact cb_i.ctx
          have pc' : TgtPc (P.X g) (P.W g) pin ci (R.T.st k'.1) (restart ar2 st2 cur2) :=
            ResolverTgt.tgtPc_resolver_of (T := F.table) hs' tpc' sT (F.fwd ci hs')
              (by rw [ri', eA]; exact F.ri.1) (by rw [ri', eA]; exact F.ri.2) ho hrb' fun d ab =>
                ⟨fE.trans fk.symm, pE, by rw [eA]; exact hsp_k, by rw [eA]; exact hctx_k,
                  fun h => PP.entered.symm ▸ cb_i.entered h,
                  fun hd hf0 => by
                    refine .inl ?_
                    rw [PP.entered]
                    have hent_eq : (R.T.st (ir + 1)).entered = (movePc (R.T.st k.1) cl.pos.val).entered := by
                      have hsat' := hsat_i
                      unfold MachEv.RowSat at hsat'
                      rw [next] at hsat'
                      exact hsat'.1.2.2.2.1
                    exact hent_eq.trans hf0⟩
          have seenV : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) (restart ar2 st2 cur2)).m =
              Reads.ofState (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)).m := by
            rw [seen_step F.table hs' (F.fwd ci hs') sT ho hrb']
            exact reads_asBack (by rwa [← e0])
          have notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64) := by
            intro ⟨hopB, _⟩
            obtain ⟨est, -⟩ := barrier_at H'.iter
            have ha3 : ((P.X g).segs.val[ci.val]'hs').steps.val[step.val]? = some a := by
              rw [show step.val = y.2.2.1.step.val from congrArg (·.val) est]; exact ha'
            have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H'.iter ha3 BS'.kind
            rw [← eop] at hopB
            unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_PRIM at hopB
            cases hopB
          have vV : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog
              (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) := by
            rw [x86]; exact asBack_view.symm
          have hr0' : (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)).m.regs P.arch.retReg =
              MachEv.theNonValue := by rw [e0, asBack_ret]
          have hownP_t : ownP = true := by
            cases h : ownP with
            | true => rfl
            | false => exact absurd htr_ok (htrTP h)
          refine ⟨barTgt_core (σv := asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)) R0 CutStepGlue.gcGrows S r x86 hg G B hmf frame epo pwo H' (.inl ⟨f, hcop⟩) named ha' BS'
            (Nat.le_of_lt hlt) hin' trav' pc' cbV (cbV.rootsMove S.ret.row.collects) seenV vV rfl (.inr ⟨hr0', hnmd' hownP_t, notMap⟩)
            hresTy' notMap
            (BeamcProofs.RouteB.Checker.BarTgtRun.barStackOk_of_here S cs hereS fk
              (fun _ => cs.run.depth.callFunc _ _ _ _ hopP)),
            fun bar hbar => by
              rw [seenV]
              exact held_core R0 S hg H' ha' BS' (R' := Reads.ofState (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)).m)
                hr0' hbar notMap⟩
        exact .returned land (homeCsr P.arch P.prog (asBack (R.T.st k'.1) MachEv.theNonValue (cl.pos.val + 1)))
          (runs_raised (ret := MachEv.theNonValue) R0 S hg hI H (BeamcProofs.RouteB.Checker.CallResume.notArith_func hcop)
            (BeamcProofs.RouteB.Checker.CallResume.notFunArity_func hcop)
            run stop bifRow md safe naX buX threwX rfl flX.1 flX.2 ahX modX sameX hev after tgt) ent
      | false =>
      have noTramp : mach_verify.segprod.resolver_tramp_at cl.pA (P.W g).mf cl.pos ≠ ok true := htrF rfl
      have reprX : ArgsRepr (heapView (P.X g).arch (P.X g).prog (movePc (R.T.st k.1) cl.pos.val))
          ((List.range nr.val).map fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) us := by
        rw [eA, eP]
        exact repr
      have stepX : (P.X g).runtime.bifStep (movePc (R.T.st k.1) cl.pos.val).proc.world
          ((P.X g).prog.modAtom (movePc (R.T.st k.1) cl.pos.val).func) m.val fn.val us = (.raised e, w₁, R.T.ev ir) := by
        rw [e4, eP]
        exact hstep
      have nh1 : StackLand P.code σ1 := stack.2.2.2.2.1.keep pk.handlers pk.stack
      obtain ⟨trs, pr, t1, called, rf⟩ := BifRaise.raised_from bifRow md naX buX nh1.frame flX.1
        (by rw [vlen]; exact flX.2) ahX modX sameX reprX stepX
      rw [e4] at called
      rw [e4, e5] at rf
      have hnt_st : ¬ HasResolverTramp P (R.T.st ir) := by
        rintro ⟨q', hq', ht'⟩
        rw [hsi] at hq' ht'
        have hqp : q' = cl.pos := UScalar.eq_of_val_eq hq'.symm
        rw [hqp] at ht'
        have hrb := ((F.table.inv ci0 H.hs).ok _ _ H.call).pb.2
        have hrest := hrb.trans (one_op_ext cl.eq).rest
        rw [show (movePc (R.T.st k.1) cl.pos.val).func = g from ft] at ht'
        exact noTramp ((AbsorbedOf.resolver_tramp_at_congr hrest).trans ht')
      refine .resolver ⟨atR, by rwa [hsi] at hnt_st, ?_,
        RetSiteOf.not_stepAt_resolver (by rw [ft]; exact F.table) S.uniq atR, fun cal h => ?_⟩ fun q hq hkq => ?_
      · have hdisj_res :
            ((∀ (r : U8) (ni l_chk : U32), P.prog.opAt g (cl.pos.val + 3) = some (.CallInd r ni) →
                P.prog.opAt g (cl.pos.val + 4) ≠ some (.Label l_chk)) ∨
              ∃ l, (P.W g).mf.ops.val[cl.pos.val + 2]? = some (.Jcc .Eq l) ∧
                mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l = ok true) := by
          obtain ⟨⟨_, -, -⟩, q', hq', hsh⟩ := atR
          have hqp : q' = cl.pos := UScalar.eq_of_val_eq hq'.symm
          rcases hsh with hsh | hsh
          · rw [hqp, ft] at hsh
            obtain ⟨l, _, -, ho2, -⟩ := MacroWindow.resolver_ops hsh
            have hprop : mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l = ok true := by
              rcases ResolverTgt.resolver_prop hsh ho2 with h | h
              · exact h
              · exact absurd ((AbsorbedOf.resolver_tramp_at_congr
                  (((F.table.inv ci0 H.hs).ok _ _ H.call).pb.2.trans (one_op_ext cl.eq).rest)).trans h) noTramp
            exact .inr ⟨l, ho2, hprop⟩
          · rw [hqp, ft] at hsh
            obtain ⟨_, _, -, -, hfe, -⟩ := MacroWindow.tail_ops hsh
            refine .inl (fun r ni l_chk ho3 _ => ?_)
            simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some] at ho3
            rw [hfe] at ho3
            cases ho3
        obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := BL.res g cl.pos.val f n hopP hth hdisj_res
        refine ⟨ops, pcs, ⟨h1, ?_, ?_, h4, stack.1.2, ?_⟩, h5, h6⟩
        · show P.prog.funcs[(R.T.st k.1).func]? = some ops
          rw [fk]
          exact h2
        · show PropCode P.arch P.prog (R.T.st k.1).func ops pcs
          rw [fk]
          exact h3
        · exact callers k.1 cl.pos.val (.thunk .applyMfaPacked) hin (by rw [fk]; exact hcal) (fun h => h)
      · obtain rfl : cal = .thunk .applyMfaPacked := Option.some.inj (h.symm.trans hcalS)
        refine CutUnwindEntry.rowRaises_packed K.sem ?_ ?_
        · intro m' f' a' hkey
          have e := key.symm.trans hkey
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨e1, e2, e3⟩ := e
          subst e1 e2 e3
          exact ⟨small, adm⟩
        · intro m' f' a' vals outcome w₂ evs hkey hrepr hst
          have e := key.symm.trans hkey
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨e1, e2, e3⟩ := e
          subst e1 e2 e3
          rw [argsRepr_functional hrepr repr] at hst
          have ho := hstep.symm.trans hst
          simp only [Prod.mk.injEq] at ho
          obtain ⟨ho, -, hev⟩ := ho
          exact ⟨e, trs, _, ho.symm, t1, rf⟩
      · -- the callers at the row's end
        have hin1 : InLen R.T.len (q + 1) := hkq ▸ hin'
        have satq := (BeamcProofs.Sim.F0.step_call' (by rw [hq]; exact hcalS) (R.T.step q hin1)).2
        rw [hq] at satq
        have cbq := CallContract.rowSat_callBack satq next hereS.extra
        have hereq : RunHere P dep (R.T.st (q + 1)) := here _ hin1 cbq.running
        have fq : (R.T.st (q + 1)).func = g := cbq.func.trans fk
        have pq : (R.T.st (q + 1)).m.pc = cl.pos.val + 1 := cbq.pc
        have up : dep (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc = true := by
          rw [fq, pq]
          exact (cs.run.depth.next _ _ _ hopP (by unfold BeamcProofs.Top.DepthKeeping; simp)).trans
            (cs.run.depth.callFunc _ _ _ _ hopP)
        have ownq : ∀ a, SiteOk P.arch abiReal P.prog a →
            Kept P.arch abiReal P.prog a (movePc (R.T.st k.1) cl.pos.val) →
            Kept P.arch abiReal P.prog a (R.T.st (q + 1)) := fun a sa ka => by
          have fc := S.ret.fc
          have sat' := satq
          rw [x86] at fc sa ka sat' ⊢
          exact KeptStep.kept_row cs.run cs.probe (tblFacts_of S x86) (limFacts_of S) fc hereS.frames hereS.probe
            hereq.probe hereS.heap.sep hereS.extra hcalS next (by rw [K.sem]; rfl) sat' sa ka
        have stackq : StackR P abiReal R row ks { σ1 with process := pr } (R.T.st (q + 1)) :=
          stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.sem]; nofun) (by rw [K.sem]; rfl) satq
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ ownq stack pk rfl id free (.of_eq rfl)
            (effect _ called)
        have entq := GcRun.entry_inline S x86 cs (t0 := R.T.st k.1) rfl hereS hcalS next satq homes
          (fun h => by rw [coll] at h; cases h) stack.2.1 entC
        have len : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length := by
          rw [hkq]
          exact Nat.le_of_eq (congrArg List.length cbq.frames).symm
        have pendq := Pending.pend_hop S.ret.nr r.B hop len pend
        rw [hkq] at pendq
        exact unwStacked_here S x86 cs hereq (.inl up) rf ans.2.2.2 (by rw [← e4, ← e5]; exact safe) stackq entq pendq
  -- the builtin returned
  have ret : ∀ i, k.1 ≤ i → i < k'.1 → R.T.st i = movePc (R.T.st k.1) cl.pos.val → AtResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i h1 h2 h3 h4 h5 => raised ⟨i, h1, h2, h3, h4, h5⟩
  have ho : BeamcProofs.RouteB.E2.ResOp cl.op := .inl ⟨f, n, hf, hcop⟩
  have pkAt : AtPacked P (movePc (R.T.st k.1) cl.pos.val) := by
    refine ⟨?_, ?_⟩
    · show P.tbl.calleeAt P.prog (R.T.st k.1).func cl.pos.val = _
      rw [fk]; exact hcal
    · obtain ⟨_, a0, ha0⟩ := barrier_at H.iter
      obtain ⟨first0, -⟩ := bar_at H
      obtain ⟨a1', k1', m', fn', nr', barOp0, _, _, _, _, _, h1', h2', h3', -, -, hk0, -, hdisj0, -⟩ :=
        resolver_step (F.table.inv ci0 H.hs) (F.table.noErr ci0 H.hs) H.call hf hcop ha0 first0 hbif
      have h4' : ResolverKey.Admitted (P.W g).atoms m' fn' nr' := by
        rcases hdisj0 with ⟨-, h⟩ | ⟨hta0, -⟩
        · exact h
        · exfalso
          have e_op : barOp0 = op0 := (iter_args H.iter ha0 hk0).1.symm
          rw [e_op, hcb0] at hta0
          unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_TAIL_APPLY at hta0
          cases hta0
      have hri := ((S.fn g hg).table.inv ci0 H.hs).ok _ _ H.call |>.pb.2.ri
      exact ⟨a1', k1', m', fn', nr', cl.pos, rfl,
        (by show (↑(P.W (R.T.st k.1).func).p0.ri.args)[1]? = some a1'; rw [fk]; exact hri ▸ h1'),
        fk ▸ h2', h3', fk ▸ h4'⟩
  obtain ⟨j1, V⟩ := went S r x86 hg here hlt hin' hB nB br stack.1.1 A ho ret fun i hi rs hsi nt =>
    r.xret i (hin'.le (by omega)) rs (by rw [hsi]; exact pkAt) (.inl nt)
  have hi1 : InLen R.T.len (j1 + 1) := hin'.le (by have := V.hi; omega)
  have hev : ev = R.T.ev j1 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · exact absurd he (Nat.ne_of_lt h)
    · rw [h]
      exact evs_at R.T V.lo (by have := V.hi; omega) hin' (fun m a b => (V.pass m a b).call)
        fun m a b => (V.mid m a b).quiet
  have sat := (BeamcProofs.Sim.F0.step_call' (c := .thunk .applyMfaPacked) (by rw [V.here, ft]; exact hcal)
    (R.T.step j1 hi1)).2
  rw [V.here] at sat
  have PP := V.past
  have cb0 := CallContract.rowSat_callBack sat next hereS.extra
  obtain ⟨w₁, hh⟩ := resolver_holds sat K.sem key small
  obtain ⟨us, v, isXret, back0⟩ := resolve_back hh adm V.res.2
  have view : heapView P.arch P.prog (R.T.st k'.1) = heapView P.arch P.prog (R.T.st (j1 + 1)) := by
    rw [x86]
    exact PP.view
  have hv : FullRepr (heapView P.arch P.prog (R.T.st k'.1)) (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) v := by
    rw [view]
    exact back0.word
  have fE : (R.T.st k'.1).func = g := PP.func.trans (cb0.func.trans fk)
  have nf : ¬ AtFail P (R.T.st k'.1) := by
    rcases V.shape with ⟨-, -, -, -, _, hx⟩ | ⟨-, -, hr, h1, h2, _, _, h3⟩
    · exact noFail_op hx (by nofun)
    · refine noFail_ind F.table h1 h2 h3 (h := heapView P.arch P.prog (R.T.st k'.1)) (v := v) ?_
      rw [e0, hr]
      exact hv
  have named : n ≠ opt_verify.seg.NONE := by
    rcases (cs.run.rowRoots g cl.pos.val _ hcal (.inl coll)).1 with ⟨f', n', h, hn⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · cases Option.some.inj (h.symm.trans hopP)
      exact fun e => hn (by rw [e]; exact BeamcProofs.CertCheck.SegprodSound.seg_none_val)
    · cases h.symm.trans hopP
    · cases h.symm.trans hopP
  have CL := cutLabels_of (S.facts g hg) F.entry
  -- the machine's half
  obtain ⟨land, own1, ent, tgt⟩ := back_resolver R0 S r x86 hg G B hmf frame cs epo pwo here hop trav ep hI hp hx hl hk
    arm stack A he ra hereS hcal next coll ⟨by nofun, by nofun⟩ (.inl ⟨f, hcop⟩) named (cs.run.depth.callFunc _ _ _ _ hopP) V nf ⟨v, hv⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H' => by
      obtain ⟨a, immB, xs, ro, _, _, _, _, _, _, _, ha, BS, -, -, -, -, -, -, -, -, resTy, -⟩ :=
        resolver_pair R0 S hg G K H' hcop hf al8 hnc (hcb_of H') key1 hbif
      exact ⟨a, _, immB, xs, ro, ha, BS,
        by unfold mach_verify.segprod.B_CALL_BIF certcheck_mach.path_check.B_PRIM; decide, resTy⟩)
    fun ci hs y y' a tpc sT spR ctxR => by
      rcases V.shape with ⟨hT, hm, hr, -⟩ | ⟨⟨_, _, _, _, _, hr⟩, -, hw, -⟩
      · refine ⟨tgtPc_tailResolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg S.thunk CL hlt hin' hB nB br
          hs tpc sT spR ctxR hT ret, ?_⟩
        have hw : ctxWord abiReal (R.T.st k'.1) (.xReg 0) = ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0) := by
          unfold ctxWord
          rw [hm, PP.proc]
        have e1 : (resultIn (P.X g) (R.T.st k'.1)).m =
            (R.T.st k'.1).m.set 0 (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) := by
          show (R.T.st k'.1).m.set (P.X g).arch.retReg (tailResult (P.X g) (R.T.st k'.1)) = _
          rw [tailResult_xret (X := P.X g) (σ := R.T.st k'.1)
            (by rw [eA, eP, e0, hr]; exact (e0 ▸ isXret :)), eA, e0, F.mabi, hw]
        rw [seen_tail F.table hs sT hT, e1]
        rfl
      · have e_cl := cl.eq
        rw [hr] at e_cl
        obtain ⟨-, -, hrA⟩ := AbsorbedOf.barrier_of_resOp ho e_cl
        have hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
          resolver_call_at_congr (((F.table.inv ci hs).ok _ _ sT.call).pb.2.trans (one_op_ext cl.eq).rest) hrA
        obtain ⟨_, _, -, -, o3⟩ := resolver_ops hres
        have htmF : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf cl.pos = ok false := by
          have e_tm := cl.eq
          rw [hr, hcop] at e_tm
          obtain ⟨_, _, _, _, _, -, -, -, -, -, -, htm, -⟩ :=
            BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hf e_tm
          have hrb := ((F.table.inv ci hs).ok _ _ sT.call).pb.2
          have hrest := hrb.trans (one_op_ext cl.eq).rest
          exact (BeamcProofs.RouteB.Checker.MacroPred.tail_mfa_at_congr hrest _ _).symm.trans htm
        refine ⟨tgtPc_resolver (τ := trajOf R) r.frames r.pc S.prod F.table S.shared hg
          (by rw [x86]; exact BeamcProofs.Sim.F0.archOk_x86) (by rw [x86]; decide) S.ret.rh
          (len := k'.1) ⟨S.thunk, S.xret, fun i h rs pk nt => r.xret i (hin'.le h) rs pk (.inl nt)⟩ CL hlt (Nat.le_refl _) hin' hB nB
          br hs tpc sT (F.fwd ci hs) spR ctxR ho hr ret fun i hi rs hf hp => r.xret i (hin'.le (by omega)) rs (by
            dsimp only [trajOf] at hf hp
            exact ⟨by rw [hf, hp]; exact hcal, by
              obtain ⟨_, rest⟩ := pkAt
              rw [hf, hp]
              change _ at rest
              rwa [fk] at rest⟩) (.inl (by
            rintro ⟨q, hq, htm'⟩
            dsimp only [trajOf] at hf hp hq htm'
            have hqp : q = cl.pos := UScalar.eq_of_val_eq (hq.symm.trans hp)
            rw [hqp] at htm'
            rw [hf] at htm'
            rw [htmF] at htm'
            cases Result.ok_injective htm')), ?_⟩
        rw [seen_step F.table hs (F.fwd ci hs) sT ho hr]
        exact reads_asBack hw
  -- the source's half
  have back : BifBack P.arch P.prog P.runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1) (R.T.ev j1) w₁
      (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j) (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) m.val
      fn.val nr.val us v := ⟨back0.len, back0.adm, back0.repr, back0.step, hv⟩
  have backX : BifBack (P.X g).arch (P.X g).prog (P.X g).runtime (movePc (R.T.st k.1) cl.pos.val) (R.T.st k'.1)
      (R.T.ev j1) w₁ (fun j => xWord abiReal (movePc (R.T.st k.1) cl.pos.val) j)
      (ctxWord abiReal (R.T.st (j1 + 1)) (.xReg 0)) m.val fn.val nr.val us v := by
    rw [eA, eP, e4]
    exact back
  have after : ∀ σ', σ'.stack = σ1.stack → (σ1.frame.handlers = [] → σ'.frame.handlers = []) →
      Called P.runtime σ1 σ' m.val fn.val vs → Gains P.code none σ1 σ' →
      StackR P abiReal R row ks σ' (R.T.st k'.1) := fun σ' h1 h2 h3 h4 =>
    stack_past S x86 BL (hpid k.1 hin) rfl hereS next (by rw [K.sem]; nofun) (by rw [K.sem]; rfl) sat PP own1 stack pk
      h1 h2 free h4 (effect σ' h3)
  exact .returned land _ (runs_back R0 S hg hI H
    (BeamcProofs.RouteB.Checker.CallResume.notArith_func hcop)
    (BeamcProofs.RouteB.Checker.CallResume.notFunArity_func hcop) run stop bifRow md safe naX buX backX flX.1 flX.2
    (fun na hna => by
      have : na = nr := UScalar.eq_of_val_eq hna
      rw [this]
      exact hadm_ok)
    ahX modX sameX hev fE
    after tgt) ent

/-- When a packed MFA resolver with an Option B cold trampoline (`resolver_tramp_at = ok true`)
returns `0` at step `ir`, the target follows `CmpRI r0, 0 -> Jcc Eq, l_rerr -> Label l_rerr ->
MovRI r0, TNV -> Jmp l_chk` and lands at `k'.1 = ir + 6` (`cl.pos + 4`, `retReg = theNonValue`). -/
theorem tramp_raised_land (S : ProgStat P abiReal row sigs) (r : RunStat R) (x86 : P.arch = Arch.x86)
    {dep : Nat → Nat → Bool}
    (here : ∀ m, InLen R.T.len m → (R.T.st m).outcome = .running → RunHere P dep (R.T.st m))
    {g : Nat} (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P abiReal).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1)
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {f n : U32}
    (hcop : cl.op = .CallFunc f n)
    (fk : (R.T.st k.1).func = g)
    (htr_p0 : mach_verify.segprod.resolver_tramp_at (P.W g).p0 (P.W g).mf cl.pos = ok true)
    {ir : Nat} (hki : k.1 ≤ ir) (hik : ir < k'.1)
    (hsi : R.T.st ir = movePc (R.T.st k.1) cl.pos.val)
    (atR : AtResolver P (R.T.st ir))
    (hz : (R.T.st (ir + 1)).m.regs P.arch.retReg = 0)
    (cb_i : CallContract.CallBack P.arch abiReal P.prog row (movePc (R.T.st k.1) cl.pos.val) (R.T.st (ir + 1))) :
    ∃ r0 : U8,
      (P.W g).p0.ri.rets.val[0]? = some r0 ∧
      r0.val = P.arch.retReg ∧
      k'.1 = ir + 6 ∧
      k'.2 = 0 ∧
      (R.T.st k'.1).func = g ∧
      (R.T.st k'.1).m.pc = cl.pos.val + 4 ∧
      (R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue ∧
      (R.T.st k'.1).frames = (R.T.st k.1).frames ∧
      (R.T.st k'.1).m.mem = (R.T.st (ir + 1)).m.mem ∧
      (R.T.st k'.1).m.regs P.arch.heapReg = (R.T.st (ir + 1)).m.regs P.arch.heapReg ∧
      (R.T.st k'.1).m.regs P.arch.spReg = (movePc (R.T.st k.1) cl.pos.val).m.regs P.arch.spReg ∧
      (R.T.st k'.1).m.regs P.arch.ctxReg = (movePc (R.T.st k.1) cl.pos.val).m.regs P.arch.ctxReg ∧
      Landed R g k k' ∧
      Past P.prog (R.T.st (ir + 1)) (R.T.st k'.1) ∧
      TrampRaised P R.T.st ir := by
  have F := S.fn g hg
  have e0 : P.arch.retReg = 0 := by rw [x86]; rfl
  have ft : (movePc (R.T.st k.1) cl.pos.val).func = g := fk
  obtain ⟨hlt, hin', hB, nB⟩ := macro_at r hop he
  have htr_st : HasResolverTramp P (R.T.st ir) := ⟨cl.pos, by rw [hsi]; rfl, by
    have : (R.T.st ir).func = g := by rw [hsi]; exact ft
    rw [this]; exact htr_p0⟩
  have htrR : TrampRaised P R.T.st ir := ⟨atR, htr_st, hz⟩
  have at_g : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := fun j => by
    simp [MachEv.Prog.opAt, F.table.code]
  have hcb_op : P.prog.opAt g cl.pos.val = some cl.op := by rw [at_g]; exact cl.atOp
  obtain ⟨l_rerr, l_chk, atPos, r0, hr0, o1, o2, o4, hlp, hno, om, oj⟩ := MacroWindow.tramp_ops htr_p0
  have hlp' := S.prod.lp g _ F.table.code
  have h1 : (R.T.st (ir + 1)).func = g := cb_i.func.trans ft
  have p1 : (R.T.st (ir + 1)).m.pc = cl.pos.val + 1 := cb_i.pc
  have op1 : P.prog.opAt (R.T.st (ir + 1)).func (R.T.st (ir + 1)).m.pc =
      some (.CmpRI (P.W g).p0.ri.cret 0#i32) := by rw [h1, p1, at_g]; exact o1
  have hno_res_i : ¬ BifRaised P R.T.st ir := by
    rintro ⟨c', hc', hnr, -⟩
    obtain ⟨⟨c0, hc0, hr0c⟩, -⟩ := atR
    cases Option.some.inj (hc0.symm.trans hc')
    exact hnr hr0c
  have hnot_b_of_np : ∀ m, ir < m → m < ir + 6 → m ≤ k'.1 → ¬ InProp P R.T.st m → m < k'.1 := by
    intro m h1m h2m hmk hnp
    by_contra h
    have heq : k'.1 = m := by omega
    exact RunBounds.tramp_not_boundary (τ := trajOf R) S.prod hin'
      (fun g' hg' => cutLabels_of (S.facts g' hg') (S.fn g' hg').entry)
      (fun m' hm' hs' => r.stub m' hm' hs') htrR (by omega) (by omega) hB (heq ▸ hnp)
  have hnp_i : ∀ q, q = ir → ¬ ((UnwindJump P (R.T.st q) ∧ ¬ ∃ r, q = r + 2 ∧ TrampRaised P R.T.st r) ∨
      BifRaised P R.T.st q) := by
    rintro q rfl (⟨hu, -⟩ | hb)
    · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;>
        (rw [opOf, hsi, ft] at hopq; change P.prog.opAt g cl.pos.val = _ at hopq; rw [hcb_op, hcop] at hopq; cases hopq)
    · exact hno_res_i hb
  have hnp_inl_lt : ∀ m q, ir < m → q < ir →
      (∀ t, q < t → t < m → ∃ ops, P.prog.funcs[(R.T.st t).func]? = some ops ∧
        (R.T.st (t + 1)).func = (R.T.st t).func ∧
        RunOp P.arch P.prog (R.T.st t).func ops (R.T.st t).m.pc (R.T.st (t + 1)).m.pc) → False := by
    intro m q hm hq ch
    obtain ⟨ops, hops, -, hstep⟩ := ch ir hq hm
    rw [hsi, ft, F.table.code] at hops
    cases Option.some.inj hops
    have hcl_at : (P.W g).mf.ops.val[(R.T.st ir).m.pc]? = some cl.op := by
      rw [hsi]; change (P.W g).mf.ops.val[cl.pos.val]? = some cl.op; exact cl.atOp
    exact (propOp_notCall hstep hcl_at).2.2 _ _ hcop
  have hnp_inr_lt : ∀ q, q < ir → ir ≤ q + 2 → AtResolver P (R.T.st q) →
      (R.T.st (q + 1)).m.regs P.arch.retReg = 0 → False := by
    intro q hqi hq2 hrq hzq
    obtain ⟨⟨c', hcal', hcr'⟩, qr, hqr, hshq⟩ := hrq
    have hq_fn : P.prog.funcs[(R.T.st q).func]? ≠ none := by
      intro hn; simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hn] at hcal'
    have hsat_q := (BeamcProofs.Sim.F0.step_call' hcal' (R.T.step q (hin'.le (by omega)))).2
    have hcb_q := CallContract.rowSat_callBack hsat_q (S.prod.next c' hcr')
      (here q (hin'.le (by omega)) (MacroPred.edge_running (R.T.step q (hin'.le (by omega))))).extra
    cases hqf : P.prog.funcs[(R.T.st q).func]? with
    | none => exact hq_fn hqf
    | some opsq =>
      have hmfq := S.prod.ops _ _ hqf
      have ⟨lq, hoq1_raw, hoq2_raw⟩ : ∃ lq,
          (P.W (R.T.st q).func).mf.ops.val[qr.val + 1]? =
            some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) ∧
          (P.W (R.T.st q).func).mf.ops.val[qr.val + 2]? = some (.Jcc .Eq lq) := by
        rcases hshq with hshq | hshq
        · obtain ⟨lq, _, ho1, ho2, -⟩ := MacroWindow.resolver_ops hshq; exact ⟨lq, ho1, ho2⟩
        · obtain ⟨lq, _, ho1, ho2, -⟩ := MacroWindow.tail_ops hshq; exact ⟨lq, ho1, ho2⟩
      have hoq1 : P.prog.opAt (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc =
          some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) := by
        rw [hcb_q.func, hcb_q.pc, hqr]
        simp only [MachEv.Prog.opAt, hqf, hmfq, Option.bind_eq_bind, Option.bind_some]
        exact hoq1_raw
      rcases (show ir = q + 1 ∨ ir = q + 2 by omega) with rfl | rfl
      · rw [hsi, ft] at hoq1
        change P.prog.opAt g cl.pos.val = _ at hoq1
        rw [hcb_op, hcop] at hoq1; cases hoq1
      · obtain ⟨-, eq2⟩ := BeamcProofs.RouteB.E2.step_cmpRI hoq1 (R.T.step (q + 1) (hin'.le (by omega)))
        have hoq2 : P.prog.opAt (R.T.st (q + 2)).func (R.T.st (q + 2)).m.pc = some (.Jcc .Eq lq) := by
          rw [eq2]; simp only [MState.adv, MState.setFlags, hcb_q.func, hcb_q.pc, hqr, MachEv.Prog.opAt, hqf, hmfq,
            Option.bind_eq_bind, Option.bind_some]
          exact hoq2_raw
        rw [hsi, ft] at hoq2
        change P.prog.opAt g cl.pos.val = _ at hoq2
        rw [hcb_op, hcop] at hoq2; cases hoq2
  have hgt1 : ir + 1 < k'.1 := hnot_b_of_np (ir + 1) (by omega) (by omega) (by omega) (by
    rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inl_lt (ir + 1) q (by omega) hqi ch
      · exact hnp_i q (by omega) hd
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inr_lt q hqi (by omega) hrq hzq
      · have hqi' : q = ir := by omega
        rw [hqi'] at hntq; exact hntq htr_st)
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI op1 (R.T.step (ir + 1) (hin'.le (by omega)))
  have hgt2 : ir + 2 < k'.1 := hnot_b_of_np (ir + 2) (by omega) (by omega) (by omega) (by
    rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inl_lt (ir + 2) q (by omega) hqi ch
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hnp_i ir rfl hd
        · have hq1' : q = ir + 1 := by omega
          rw [hq1'] at hd
          rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
          · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
          · simp [MachEv.AbiTable.calleeAt, op1] at hc'
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inr_lt q hqi (by omega) hrq hzq
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hntq htr_st
        · have hq1' : q = ir + 1 := by omega
          rw [hq1'] at hrq
          obtain ⟨c', hc', -⟩ := hrq.1
          simp [MachEv.AbiTable.calleeAt, op1] at hc')
  have hcond : (R.T.st (ir + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]; rw [S.prod.cret]; simpa using hz
  obtain ⟨l', hlab_mf, hlab_eq⟩ := hlp'.2 l_rerr.val atPos hlp hno
  obtain ⟨q3, hlab_q, e3⟩ := step_of_jccTaken (by rw [e2]; simp only [MState.adv, MState.setFlags]; rw [h1]; exact F.table.code)
    (by rw [e2]; simp only [MState.adv, MState.setFlags, h1, p1]; exact o2) hcond
    (R.T.step (ir + 2) (hin'.le (by omega)))
  have hlab_at_mf : (P.W g).mf.ops.val[atPos.val]? = some (.Label l_rerr) := by
    rcases hlab_eq with h | h
    · have : l' = l_rerr := UScalar.eq_of_val_eq h; rwa [this] at hlab_mf
    · have hbel : l_rerr.val < (P.W g).mf.num_labels.val :=
        (S.prod.below g _ F.table.code) q3 l_rerr hlab_q
      have hlen_lp := hlp'.1
      omega
  have hq3_eq : q3 = atPos.val := S.prod.uniq g _ F.table.code l_rerr q3 atPos.val hlab_q hlab_at_mf
  subst hq3_eq
  have op2 : P.prog.opAt (R.T.st (ir + 2)).func (R.T.st (ir + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [e2]; simp only [MState.adv, MState.setFlags, h1, p1, at_g]; exact o2
  have op3 : P.prog.opAt (R.T.st (ir + 3)).func (R.T.st (ir + 3)).m.pc = some (.Label l_rerr) := by
    rw [e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1, at_g]; exact hlab_at_mf
  have hgt3 : ir + 3 < k'.1 := hnot_b_of_np (ir + 3) (by omega) (by omega) (by omega) (by
    rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inl_lt (ir + 3) q (by omega) hqi ch
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hnp_i ir rfl hd
        · rcases (show q = ir + 1 ∨ q = ir + 2 by omega) with hq' | hq' <;> rw [hq'] at hd
          · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
            · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
            · simp [MachEv.AbiTable.calleeAt, op1] at hc'
          · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
            · exact hnt ⟨ir, rfl, htrR⟩
            · simp [MachEv.AbiTable.calleeAt, op2] at hc'
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inr_lt q hqi (by omega) hrq hzq
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hntq htr_st
        · obtain ⟨c', hc', -⟩ := hrq.1
          rcases (show q = ir + 1 ∨ q = ir + 2 by omega) with hq' | hq' <;> rw [hq'] at hc' <;>
            simp [MachEv.AbiTable.calleeAt, op1, op2] at hc')
  have e4' := step_of_label (by rw [e3, e2]; exact h1 ▸ F.table.code)
    (by rw [e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1]; exact hlab_at_mf)
    (R.T.step (ir + 3) (hin'.le (by omega)))
  have op4 : P.prog.opAt (R.T.st (ir + 4)).func (R.T.st (ir + 4)).m.pc =
      some (.MovRI r0 abi.TERM_THE_NON_VALUE) := by
    rw [e4', e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1, at_g]; exact om
  have hgt4 : ir + 4 < k'.1 := hnot_b_of_np (ir + 4) (by omega) (by omega) (by omega) (by
    rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inl_lt (ir + 4) q (by omega) hqi ch
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hnp_i ir rfl hd
        · rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 by omega) with hq' | hq' | hq' <;> rw [hq'] at hd
          · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
            · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
            · simp [MachEv.AbiTable.calleeAt, op1] at hc'
          · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
            · exact hnt ⟨ir, rfl, htrR⟩
            · simp [MachEv.AbiTable.calleeAt, op2] at hc'
          · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
            · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op3] at hopq
            · simp [MachEv.AbiTable.calleeAt, op3] at hc'
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inr_lt q hqi (by omega) hrq hzq
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hntq htr_st
        · obtain ⟨c', hc', -⟩ := hrq.1
          rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 by omega) with hq' | hq' | hq' <;>
            rw [hq'] at hc' <;> simp [MachEv.AbiTable.calleeAt, op1, op2, op3] at hc')
  have e5' := step_of_movRI (by rw [e4', e3, e2]; exact h1 ▸ F.table.code)
    (by rw [e4', e3, e2]; simp only [MState.adv, MState.setFlags, MState.goto, h1]; exact om)
    (R.T.step (ir + 4) (hin'.le (by omega)))
  have hgt5 : ir + 5 < k'.1 := hnot_b_of_np (ir + 5) (by omega) (by omega) (by omega) (by
    rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inl_lt (ir + 5) q (by omega) hqi ch
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hnp_i ir rfl hd
        · rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 ∨ q = ir + 4 by omega) with hq' | hq' | hq' | hq' <;>
            rw [hq'] at hd
          · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
            · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
            · simp [MachEv.AbiTable.calleeAt, op1] at hc'
          · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
            · exact hnt ⟨ir, rfl, htrR⟩
            · simp [MachEv.AbiTable.calleeAt, op2] at hc'
          · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
            · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op3] at hopq
            · simp [MachEv.AbiTable.calleeAt, op3] at hc'
          · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
            · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op4] at hopq
            · simp [MachEv.AbiTable.calleeAt, op4] at hc'
    · rcases Nat.lt_or_ge q ir with hqi | hqi
      · exact hnp_inr_lt q hqi (by omega) hrq hzq
      · rcases Nat.eq_or_lt_of_le hqi with rfl | hqi'
        · exact hntq htr_st
        · obtain ⟨c', hc', -⟩ := hrq.1
          rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 ∨ q = ir + 4 by omega) with hq' | hq' | hq' | hq' <;>
            rw [hq'] at hc' <;> simp [MachEv.AbiTable.calleeAt, op1, op2, op3, op4] at hc')
  have e6_raw : ∃ q6, BeamcProofs.Sim.LabelAt (P.W g).mf.ops.val l_chk q6 ∧
      R.T.st (ir + 6) = { R.T.st (ir + 5) with m := (R.T.st (ir + 5)).m.goto q6 } := by
    obtain ⟨ev', s5', hs5, heq5⟩ : ∃ ev' s5', MachEvStep P.arch abiReal P.prog P.tbl P.runtime
        (R.T.st (ir + 5)) ev' s5' ∧ s5' = R.T.st (ir + 6) :=
      ⟨_, _, R.T.step (ir + 5) (hin'.le (by omega)), rfl⟩
    have hf5 : (R.T.st (ir + 5)).func = g := by rw [e5', e4', e3, e2]; exact h1
    have ho5 : (P.W g).mf.ops.val[(R.T.st (ir + 5)).m.pc]? = some (.Jmp l_chk) := by
      rw [e5', e4', e3, e2]; simp only [MState.adv, MState.set, MState.setFlags, MState.goto]; exact oj
    have o5' : P.prog.opAt (R.T.st (ir + 5)).func (R.T.st (ir + 5)).m.pc = some (.Jmp l_chk) := by
      rw [hf5, at_g]; exact ho5
    cases hs5 with
    | localOp _ hops' ms _ =>
      rw [hf5, F.table.code] at hops'
      cases Option.some.inj hops'
      cases ms with
      | jmp h1' hl => rw [ho5] at h1'; cases h1'; exact ⟨_, hl, heq5.symm⟩
      | _ => simp [ho5] at *
    | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, o5'] at hc'
    | callInd _ hop' => rw [o5'] at hop'; cases hop'
    | callXret _ hop' => rw [o5'] at hop'; cases hop'
    | tailInd _ hop' => rw [o5'] at hop'; cases hop'
    | callFunc _ hop' => rw [o5'] at hop'; cases hop'
    | tailFunc _ hop' => rw [o5'] at hop'; cases hop'
    | xret _ hop' => rw [o5'] at hop'; cases hop'
    | xretTop _ hop' => rw [o5'] at hop'; cases hop'
    | retTop _ hop' => rw [o5'] at hop'; cases hop'
    | ret _ hop' => rw [o5'] at hop'; cases hop'
    | frameNop _ hop' => simp [o5'] at hop'
    | frameEnter _ hop' => rw [o5'] at hop'; cases hop'
    | frameExit _ hop' => rw [o5'] at hop'; cases hop'
    | trap _ hop' => rw [o5'] at hop'; cases hop'
    | jumpTable _ hop' => rw [o5'] at hop'; cases hop'
  obtain ⟨q6, hq6_lab, e6'⟩ := e6_raw
  have hq6_eq : q6 = cl.pos.val + 4 := S.prod.uniq g _ F.table.code l_chk q6 (cl.pos.val + 4) hq6_lab o4
  subst hq6_eq
  have r0_val : r0.val = P.arch.retReg := S.prod.rets0 g r0 hr0
  have hki6 : k'.1 = ir + 6 := by
    by_contra hne
    exact nB (ir + 6) (by omega) (by omega) (.inr (.inr (.inl (.inr ⟨ir, htrR, rfl⟩))))
  have nv : (R.T.st k'.1).m.regs P.arch.retReg = MachEv.theNonValue := by
    rw [hki6, e6', e5', e4', e3, e2]; simp [MState.adv, MState.set, MState.setFlags, MState.goto, r0_val,
      abi.TERM_THE_NON_VALUE, MachEv.theNonValue]
  have fE : (R.T.st k'.1).func = g := by rw [hki6, e6', e5', e4', e3, e2]; exact h1
  have pE : (R.T.st k'.1).m.pc = cl.pos.val + 4 := by rw [hki6, e6', e5', e4', e3, e2]; rfl
  have frE : (R.T.st k'.1).frames = (R.T.st k.1).frames := by
    rw [hki6, e6', e5', e4', e3, e2]; exact cb_i.frames
  have hk2 : k'.2 = 0 := by
    rcases id hop with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd he (Nat.ne_of_lt h)
    · exact h
  have PP : Past P.prog (R.T.st (ir + 1)) (R.T.st k'.1) := by
    have hr_ne : ∀ r, r ≠ 0 → r ≠ r0.val := fun r hr => by rw [r0_val, e0]; exact hr
    refine ⟨fE.trans h1.symm, ?_, ?_, ?_, ?_, fun r hr => ?_, fun a _ => ?_, ?_, ?_⟩
    · rw [hki6, e6', e5', e4', e3, e2]
    · rw [hki6, e6', e5', e4', e3, e2]
    · rw [hki6, e6', e5', e4', e3, e2]
    · rw [hki6, e6', e5', e4', e3, e2]
    · rw [hki6, e6', e5', e4', e3, e2]
      dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
      exact Function.update_of_ne (hr_ne r hr) _ _
    · rw [hki6, e6', e5', e4', e3, e2]; rfl
    · rw [hki6, e6', e5', e4', e3, e2]
      exact BeamcProofs.RouteB.Checker.CutUnwind.heapView_congr rfl (by
        dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
        have hne_h : Arch.x86.heapReg ≠ r0.val := by
          have := hr_ne P.arch.heapReg (by rw [x86]; decide)
          rwa [x86] at this
        exact Function.update_of_ne hne_h _ _) rfl
    · rw [hki6, e6', e5', e4', e3, e2]; rfl
  have np6 : ¬ InProp P R.T.st (ir + 6) := by
    rintro (⟨q, hq, hd, ch⟩ | ⟨q, hq1, hq2, hrq, hzq, hntq⟩)
    · rcases Nat.lt_trichotomy q ir with hqi | rfl | hqi
      · exact hnp_inl_lt (ir + 6) q (by omega) hqi ch
      · exact hnp_i q rfl hd
      · rcases (show q = ir + 1 ∨ q = ir + 2 ∨ q = ir + 3 ∨ q = ir + 4 ∨ q = ir + 5 by omega) with
          hq' | hq' | hq' | hq' | hq' <;> rw [hq'] at hd
        · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
          · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op1] at hopq
          · simp [MachEv.AbiTable.calleeAt, op1] at hc'
        · rcases hd with ⟨_, hnt⟩ | ⟨c', hc', -⟩
          · exact hnt ⟨ir, rfl, htrR⟩
          · simp [MachEv.AbiTable.calleeAt, op2] at hc'
        · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
          · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op3] at hopq
          · simp [MachEv.AbiTable.calleeAt, op3] at hc'
        · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
          · rcases hu with ⟨_, hopq, _⟩ | ⟨_, _, _, hopq, _⟩ <;> simp [opOf, op4] at hopq
          · simp [MachEv.AbiTable.calleeAt, op4] at hc'
        · rcases hd with ⟨hu, -⟩ | ⟨c', hc', -⟩
          · rcases hu with ⟨_, hopq, _⟩ | ⟨_, p', _, -, hp', hopr⟩
            · simp [opOf, e5', e4', e3, e2, h1, at_g, MState.adv, MState.set, MState.setFlags, MState.goto, oj] at hopq
            · have hp_eq : p' = atPos.val + 1 := by
                simp [e5', e4', e3, e2, MState.adv, MState.set, MState.setFlags, MState.goto] at hp'; omega
              rw [hp_eq, show (R.T.st (ir + 5)).func = g by rw [e5', e4', e3, e2]; exact h1, at_g, om] at hopr
              cases hopr
          · simp [MachEv.AbiTable.calleeAt, e5', e4', e3, e2, h1, at_g, MState.adv, MState.set, MState.setFlags, MState.goto, oj] at hc'
    · rcases Nat.lt_or_eq_of_le (show ir ≤ q by omega) with hqi | rfl
      · obtain ⟨-, opq, hoq, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hqi (by omega)
        rcases RunBounds.res_call hrq hoq with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
      · omega
  have np_k : ¬ InProp P R.T.st k'.1 := by rw [hki6]; exact np6
  have hno_win : ¬ InWindow P R.T.st k'.1 := by
    rintro hw
    rw [hki6] at hw
    rcases hw with ⟨m, h1m, h2m, hrm, _⟩ | ⟨m, h1m, h2m, htm⟩
    · rcases Nat.lt_trichotomy m ir with hmi | hm_eq | hmi
      · exact (RunBounds.no_nested (τ := trajOf R) S.prod (hin'.le (by omega)) hrm hmi (by omega)) (by change AtResolver P (R.T.st ir); rwa [hsi])
      · rw [hm_eq] at hrm; exact hrm.2 hz
      · obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hmi (by omega)
        rcases RunBounds.res_call hrm.1 hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
    · rcases Nat.lt_trichotomy m ir with hmi | hm_eq | hmi
      · exact (RunBounds.no_nested_tramp (τ := trajOf R) S.prod (hin'.le (by omega)) htm hmi (by omega)) (by change AtResolver P (R.T.st ir); rwa [hsi])
      · omega
      · obtain ⟨-, opm, hom, h5⟩ := MacroWindow.tramp_at (τ := trajOf R) S.prod (hin'.le (by omega)) htrR hmi (by omega)
        rcases RunBounds.res_call htm.1 hom with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          (rcases h5 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')
  have hno_fail : ¬ AtFail P (R.T.st k'.1) :=
    noFail_op (by rw [opOf, fE, pE, at_g]; exact o4) (fun _ _ h => by cases h)
  have hno_raise : ¬ AtRaise P (R.T.st k'.1) := by
    rintro ⟨_, hopr⟩
    change P.prog.opAt (R.T.st k'.1).func (R.T.st k'.1).m.pc = _ at hopr
    rw [fE, pE, at_g, o4] at hopr; cases hopr
  have land : Landed R g k k' := by
    refine ⟨?_, fE, by rw [frE], ?_, hno_win⟩
    · exact StubBounds.noStub_boundary (τ := trajOf R) S.prod hin'
        (fun m' hm' hs' => r.stub m' (hin'.le hm') hs') hB np_k
    · rintro (hp | hst | ⟨m, hm_eq, hm_f⟩)
      · exact np_k hp
      · exact hno_fail hst
      · have hm_eq' : m = ir + 5 := by omega
        subst hm_eq'
        have ho5_m : opOf P (R.T.st (ir + 5)) = some (.Jmp l_chk) := by
          rw [opOf, e5', e4', e3, e2, h1, at_g]; exact oj
        rcases hm_f with hf' | hr'
        · exact noFail_op ho5_m (fun _ _ h => by cases h) hf'
        · rcases hr' with ⟨_, hopr⟩
          change opOf P (R.T.st (ir + 5)) = _ at hopr
          rw [ho5_m] at hopr; cases hopr
  have hm_k : (R.T.st k'.1).m.mem = (R.T.st (ir + 1)).m.mem := by rw [hki6, e6', e5', e4', e3, e2]; rfl
  have hh_k : (R.T.st k'.1).m.regs P.arch.heapReg = (R.T.st (ir + 1)).m.regs P.arch.heapReg := by
    rw [hki6, e6', e5', e4', e3, e2]
    dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
    exact Function.update_of_ne (show P.arch.heapReg ≠ r0.val by rw [r0_val, e0, x86]; decide) _ _
  have hsp_k : (R.T.st k'.1).m.regs P.arch.spReg = (movePc (R.T.st k.1) cl.pos.val).m.regs P.arch.spReg := by
    rw [hki6, e6', e5', e4', e3, e2]
    dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
    rw [Function.update_of_ne (by rw [r0_val, e0, x86]; decide)]
    exact cb_i.sp
  have hctx_k : (R.T.st k'.1).m.regs P.arch.ctxReg = (movePc (R.T.st k.1) cl.pos.val).m.regs P.arch.ctxReg := by
    rw [hki6, e6', e5', e4', e3, e2]
    dsimp [MState.adv, MState.set, MState.setFlags, MState.goto]
    rw [Function.update_of_ne (by rw [r0_val, e0, x86]; decide)]
    exact cb_i.ctx
  exact ⟨r0, hr0, r0_val, hki6, hk2, fE, pE, nv, frE, hm_k, hh_k, hsp_k, hctx_k, land, PP, htrR⟩

end Call

end BeamcProofs.RouteB.Checker.RtOutResolver
