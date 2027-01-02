import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.E2.T14MakeFun
import BeamcProofs.Sim.F0.CertCheck

/-!
# `TgtPc` after an event, at the runtime's table (OPEN-SIDE; LV)

`EventTgt.tgtPc_event` asks two facts of the runtime's table. Here they are those of `MachEv.abiTable` with
`thunkOfLinear`, the ids `segprod.rs` reads:

* `uniq`: only the packed resolver's id has the resolver's row (`packed_linear`);
* `next`: the row of a call the walk accepted resumes at the next op. Every row does but the receive wait's
  (`ResolverTgt.abiTable_next`), and the producer refuses a `CallRt RecvWait`: its entry suspends
  (`recvWait_refused`).

`tgtPc_eventAt` is `tgtPc_event` without the two, and at a next boundary in no propagation code (`np`): there a resolver
met on the way returned (`ret`, `MacroBounds.returned_of_np`). Left: `stub` (T6).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.EventAt

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.F0.CertCheck (thunkOfLinear)

/-! ## The table's ids -/

/-- The packed resolver's id, as the producer reads it. -/
theorem packed_val {f : U32} (h : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) : f.val = 4294967292 := by
  have := BeamcProofs.RouteB.E2.u32_max_sub (by unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at h; exact h)
  simp at this
  omega

/-- **The packed resolver's id has the resolver's row** (`ResolverOk.thunk`). -/
theorem thunk_linear {f : U32} (h : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) :
    thunkOfLinear f.val = some .applyMfaPacked := by
  simp [thunkOfLinear, BeamcProofs.Sim.F0.CertCheck.applyMfaPackedId, packed_val h]

/-- **No other id has it.** -/
theorem packed_linear {f : U32} (h : thunkOfLinear f.val = some .applyMfaPacked) :
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
  have hv : f.val = 4294967292 := by
    unfold thunkOfLinear BeamcProofs.Sim.F0.CertCheck.applyMfaPackedId at h
    split at h
    · assumption
    · split at h <;> cases h
  obtain ⟨f', hf'⟩ : ∃ f', mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f' := by
    unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED
    exact ⟨_, rfl⟩
  rw [hf', UScalar.eq_of_val_eq ((packed_val hf').trans hv.symm)]

/-! ## The receive wait -/

/-- The receive wait's entry suspends and is not an arithmetic row. -/
theorem rt_row_recvWait {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_row .RecvWait = ok (some r)) :
    r.suspends = true ∧ r.result ≠ .Arith := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hmem with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> simp_all

/-- **The producer refuses a receive wait.** -/
theorem recvWait_refused {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : Call mf sigs atoms) {k : U32} (hop : c.op = .CallRt .RecvWait k) : ∀ o, c.r ≠ .Ok o := by
  intro o hr
  have e := c.eq
  rw [hop, hr] at e
  obtain ⟨h, -⟩ := BeamcProofs.RouteB.E2.one_op_callRt_row (sym := .RecvWait) (by trivial) e
  obtain ⟨nt, r, h1, h2, -, h3, -⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok h
  unfold abi_names.native_thunk.NativeThunk.from_rt at h1
  cases Result.ok_injective h1
  obtain ⟨hs, ha⟩ := rt_row_recvWait h2
  rcases h3 with h3 | h3
  · rw [hs] at h3; cases h3
  · exact ha h3

/-! ## On the run -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **The row of any callee at the runtime's table** resumes at the next op, or is `RecvWait` polling
at its own call site (`Sim/RecvWaitPoll.lean`). -/
theorem resumes_of (htbl : P.tbl = MachEv.abiTable P.arch thunkOfLinear unpack exportOf) {g : Nat} (_T : TableOf P g)
    {ci : Usize} {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (_hc : (P.W g).C ci j = some c) {cal : MachEv.Callee}
    (_hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) :
    (P.tbl.row cal).resumes = .next ∨ (cal = .rt .RecvWait ∧ (P.tbl.row cal).resumes = .poll) := by
  rw [htbl]
  exact ResolverTgt.abiTable_next (W := World) P.arch thunkOfLinear unpack exportOf cal

/-- **The row of an accepted call resumes at the next op** (`next` of `tgtPc_event`). -/
theorem next_of (htbl : P.tbl = MachEv.abiTable P.arch thunkOfLinear unpack exportOf) {g : Nat} (T : TableOf P g)
    {ci : Usize} {j : Nat} (hs : ci.val < (P.X g).segs.val.length)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j = some c) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) : (P.tbl.row cal).resumes = .next := by
  rcases ResolverTgt.abiTable_next (W := World) P.arch thunkOfLinear unpack exportOf cal with h | ⟨rfl, -⟩
  · rw [htbl]
    exact h
  · exfalso
    have hat : P.prog.opAt g c.pos.val = some c.op := by
      simp [MachEv.Prog.opAt, T.code, c.atOp]
    obtain ⟨k, hop⟩ : ∃ k, c.op = .CallRt .RecvWait k := by
      unfold MachEv.AbiTable.calleeAt at hcal
      rw [hat] at hcal
      cases ho : c.op <;> simp_all
    cases hr : c.r with
    | Ok o => exact recvWait_refused c hop o hr
    | Err e =>
      have h := c.eq
      rw [hop] at h
      exact one_op_nz_CallRt (by simp) h _ hr (T.noErr ci hs _ _ _ hc hr)

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) (hP : ProducerOf P)
  {g : Nat} (T : TableOf P g) (Sh : P.Shared) (hg : g < P.nfun)
include h0 hz hP T Sh hg

/-- **`TgtPc` at the restart after an event at a macro step, at the runtime's table** (`StayTgt.pc` / `CallTgt.pc`). -/
theorem tgtPc_eventAt (htbl : P.tbl = MachEv.abiTable P.arch thunkOfLinear unpack exportOf) (F : FnFacts P g)
    (A : BeamcProofs.Sim.F0.ArchOk P.arch) (hrc : P.arch.retReg ≠ P.arch.ctxReg)
    (hrh : P.arch.retReg ∉ P.arch.havoc) {len : Nat} (RO : ResolverOk P τ.st len) (CL : CutLabels P g)
    {k k' : Nat} (hlt : k < k') (hlen : k' ≤ len) (hin : InLen τ.len k') (hB : B P τ.st k')
    (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
    {pin : EntryPin} {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c) (sf : SegFwd (P.X g).segs.val[ci.val])
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    (nc : ∀ f n, c.op = .CallFunc f n → P.tbl.thunkOf f.val ≠ none)
    (np : ¬ InProp P τ.st k')
    (nt : ∀ i, k ≤ i → i < k' → (τ.st i).m.pc = c.pos.val → ¬ HasResolverTramp P (τ.st i))
    (xa : (∃ n, c.op = .CallRt .ApplyMfa n ∨ c.op = .CallRt .ApplyFun n) ∨
        (∃ f n, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ c.op = .CallFunc f n) →
      ∀ i, k' = i + 4 → Resolved P τ.st i → (τ.st i).func = g → (τ.st i).m.pc = c.pos.val →
        (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret)
    (stub : ∀ cond l sb, c.op = .Jcc cond l →
      mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) →
        AtBack P (τ.st k') sb ∧ ∃ p, BackAtPc (P.X g) (τ.st k) (τ.st k') c.sp p) :
    TgtPc (P.X g) (P.W g) pin ci (τ.st k') y' :=
  EventTgt.tgtPc_event h0 hz hP T Sh hg F A hrc hrh RO CL (fun f hf => packed_linear (by rw [htbl] at hf; exact hf))
    hlt hlen hin hB nB R hs ht S sf spR ctxR nc (fun _ h => next_of htbl T hs S.call h)
    (fun i h1 h2 hp hr => returned_of_np nB np h1 h2 hr (nt i h1 h2 hp)) xa stub

end Run

end BeamcProofs.RouteB.Checker.EventAt
