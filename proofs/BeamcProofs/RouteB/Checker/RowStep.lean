import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.OpenTgtOf
import BeamcProofs.RouteB.Checker.ResolverOp

/-!
# The macro step at a runtime call (EMPTY-STEPS, UNW-BOUNDARY; LV)

At an op after which there is a boundary the macro step is the ops the producer absorbs, which move the pc only and emit
nothing, and the op's one machine step (`op_step`): the hop ends just after it, with its events. So it is at every
runtime call other than the packed resolver's (`call_step`), at a resolver whose builtin raised (`UnwindArm`) and at a
call or tail call of a function (`StepArm`).
`StepW`'s `.raise` and `.rtcall` arms read their row there. `OpenTgtOf.next_row` is the same step as `TgtPc` asks of it.
-/

namespace BeamcProofs.RouteB.Checker.RowStep

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MacroWindow (silent_off)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- A state that steps runs. -/
theorem running_of_step {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') : s.outcome = .running := by
  cases h <;> assumption

/-- The events of a run whose steps but the last emit nothing. -/
theorem evs_last (T : WTrace P mabi) : ∀ n k, (∀ m, k ≤ m → m < k + n → T.ev m = []) → T.evs k (n + 1) = T.ev (k + n)
  | 0, k, _ => by
    show T.ev k ++ [] = T.ev k
    exact List.append_nil _
  | n + 1, k, h => by
    show T.ev k ++ T.evs (k + 1) (n + 1) = _
    rw [h k (Nat.le_refl k) (by omega), List.nil_append, evs_last T n (k + 1) fun m a b => h m (by omega) (by omega)]
    congr 1
    omega

/-- **Before a runtime call other than the resolver's the machine is on the absorbed ops**: the walk is at no tail
resolver's step and no `Jcc`'s edge. -/
theorem absorb_of_callee {X : CutCtx World} {g : Nat} {pin : EntryPin} {ci : Usize} {σt : MachEv.State World}
    {y : WState}
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (ht : TgtPc X (P.W g) pin ci σt y) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci y.2.2.1.step.val = some c) (hopc : P.prog.opAt g c.pos.val = some c.op) {cal : MachEv.Callee}
    (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal) :
    ∃ d, Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (σt.m.pc, d) c.entry := by
  obtain ⟨-, _, c0, d, -, -, hc0, ha, -⟩ := ht
  rw [hc] at hc0
  cases hc0
  rcases ha with ⟨h, -⟩ | h | h
  · exact ⟨d, h⟩
  · obtain ⟨⟨-, ho, -⟩, -⟩ := h
    obtain ⟨cal', h1, h2⟩ := ResolverOp.callee_of_resOp thunk ho hopc
    cases hcal.symm.trans h1
    exact absurd h2 nres
  · rcases h.1 with ⟨-, ⟨_, _, hop⟩, -⟩ | ⟨-, ⟨_, _, hop⟩, -⟩ <;>
      (rcases callee_op hopc hcal with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases hop.symm.trans e)

/-- **The macro step at an op after which there is a boundary** (`bnd`): from the boundary `k` the machine comes to the
op at `i` with the pc alone moved, and the hop is over after the op's step, with that step's events. `out`:
the boundary is none of a resolver's ops. -/
theorem op_step_out {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (hf : (R.T.st k.1).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (out : ¬ InRes P R.T.st k.1)
    (bnd : ∀ i, k.1 ≤ i → InLen R.T.len (i + 1) → R.T.st i = movePc (R.T.st k.1) c.pos.val → ¬ InRes P R.T.st i →
      ¬ InStub P R.T.st i → (∀ m, k.1 ≤ m → m < i → Passed P R.T.st m) → B P R.T.st (i + 1)) :
    ∃ i, k.1 ≤ i ∧ k' = (i + 1, 0) ∧ ev = R.T.ev i ∧ InLen R.T.len (i + 1) ∧
      R.T.st i = movePc (R.T.st k.1) c.pos.val ∧ ¬ InRes P R.T.st i ∧ ¬ InStub P R.T.st i ∧
      (R.T.st i).outcome = .running := by
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, hB, nB, hlen, hev⟩
  · exact absurd he (Nat.ne_of_lt h)
  obtain rfl : e' = 0 := h2
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB nB
  obtain ⟨i, hki, hik, hsi, out, pass⟩ := to_call_out (τ := trajOf R) h0 hz thunk T CL hlt hin hB run hf a nl out
  have hsi : R.T.st i = movePc (R.T.st k) c.pos.val := hsi
  have nst : ¬ InStub P R.T.st i := by
    rintro ⟨i0, sb, hi0, hat, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact run.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    · exact onGoto_noStub (pass i0 h hi0).goto sb hat
  have hB1 : B P R.T.st (i + 1) := bnd i hki (hin.le hik) hsi out nst pass
  obtain rfl : k' = i + 1 := by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd hB1 (nB _ (by show k < i + 1; omega) h)
    · have : i < k' := hik
      omega
  refine ⟨i, hki, rfl, ?_, hin, hsi, out, nst, running_of_step (R.T.step i (hlen i (Nat.lt_succ_self i)))⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = k + n := ⟨i - k, by omega⟩
  have hev : ev = R.T.evs k (k + n + 1 - k) := hev
  rw [hev, show k + n + 1 - k = n + 1 by omega]
  exact evs_last R.T n k fun m h1 h2 =>
    silent_off (R.T.step m (hlen m (by show m < k + n + 1; omega))) (pass m h1 h2).call

/-- `op_step_out` at an op that is no `FrameExit`. -/
theorem op_step {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = [])
    (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1) (hf : (R.T.st k.1).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (nl : ∀ l, c.op ≠ .Label l) (nx : ∀ f, c.op ≠ .FrameExit f)
    (bnd : ∀ i, k.1 ≤ i → InLen R.T.len (i + 1) → R.T.st i = movePc (R.T.st k.1) c.pos.val → ¬ InRes P R.T.st i →
      ¬ InStub P R.T.st i → (∀ m, k.1 ≤ m → m < i → Passed P R.T.st m) → B P R.T.st (i + 1)) :
    ∃ i, k.1 ≤ i ∧ k' = (i + 1, 0) ∧ ev = R.T.ev i ∧ InLen R.T.len (i + 1) ∧
      R.T.st i = movePc (R.T.st k.1) c.pos.val ∧ ¬ InRes P R.T.st i ∧ ¬ InStub P R.T.st i ∧
      (R.T.st i).outcome = .running :=
  op_step_out hRB h0 hz thunk T CL hop he run hf a nl (run.out hf T.code a nx) bnd

/-- An op that calls the runtime is no `Label` and no `FrameExit`. -/
theorem callee_plain {g : Nat} {pc : Nat} {op : beamc_core.mach.MachOp} (hop : P.prog.opAt g pc = some op)
    {cal : MachEv.Callee} (h : P.tbl.calleeAt P.prog g pc = some cal) :
    (∀ l, op ≠ .Label l) ∧ ∀ f, op ≠ .FrameExit f := by
  rcases callee_op hop h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> subst e <;> exact ⟨nofun, nofun⟩

/-- **`op_step` at a runtime call other than the resolver's**: the call pushed a producer's step. -/
theorem call_step {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (Sh : P.Shared) (CL : CutLabels P g) (hg : g < P.nfun) {k k' : Nat × Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
    {pin : EntryPin} {ci : Usize} {y : WState} (ht : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    {cal : MachEv.Callee} (hcal : P.tbl.calleeAt P.prog g c.pos.val = some cal) (nres : ¬ CutWhole.ResolverCallee cal) :
    ∃ i, k.1 ≤ i ∧ k' = (i + 1, 0) ∧ ev = R.T.ev i ∧ InLen R.T.len (i + 1) ∧
      R.T.st i = movePc (R.T.st k.1) c.pos.val ∧ ¬ InRes P R.T.st i ∧ ¬ InStub P R.T.st i ∧
      (R.T.st i).outcome = .running := by
  have hf : (R.T.st k.1).func = g := ht.1.trans (Sh g hg).2.2.2.2.2
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  have ops := callee_op hopc hcal
  have hs : ci.val < (P.X g).segs.val.length := ht.2.1
  obtain ⟨d, a⟩ := absorb_of_callee thunk ht hc hopc hcal nres
  refine op_step hRB h0 hz thunk T CL hop he run hf a (callee_plain hopc hcal).1 (callee_plain hopc hcal).2
    fun i hki _ hsi out _ pass => ?_
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have hpi : (R.T.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  refine b_after hg hs ((T.inv ci hs).lt hc) hc run hki hfi hpi
    (fun l h => by rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e) out pass ?_ ?_ ?_
  · rintro sb ⟨cd, l, h, -⟩
    unfold opOf at h
    rw [hfi, hpi, hopc] at h
    rcases ops with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> (rw [e] at h; cases h)
  · rintro ⟨⟨c1, h, hr⟩, -⟩
    rw [hfi, hpi, hcal] at h
    cases h
    exact nres hr
  · rintro ⟨q, cal', l', hpq, -, -, hrh, hop1, -⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨imm_c, hcmp1, -⟩, -, -, -⟩ :=
      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hrh
    obtain ⟨-, hres'⟩ := BeamcProofs.Sim.F0.step_call' (by rw [hfi, hpi]; exact hcal) (R.T.step i (by
      have := (WTrace.hop_in hop).1
      intro n hn; have := this n hn; omega))
    obtain ⟨hr', -⟩ := hres'
    cases hrm : (P.tbl.row cal).resumes <;> rw [hrm] at hr'
    · obtain ⟨hpc', hfn', -⟩ := hr'
      have hq5 : (R.T.st i).m.pc = q.val + 5 := by omega
      have hci' : P.tbl.calleeAt P.prog (R.T.st (i + 1)).func (q.val + 5) = some cal := by
        rw [hfn', ← hq5, hfi, hpi]; exact hcal
      unfold MachEv.AbiTable.calleeAt at hci'
      rw [hfn', hfi] at hcmp1 hci'
      simp [MachEv.Prog.opAt, T.code, hcmp1] at hci'
    · obtain ⟨hpc', -⟩ := hr'; rw [hpc'] at hpq; omega
    · obtain ⟨hpc', hfn', -⟩ := hr'
      rcases hpc' with hpc' | hpc'
      · have hq5 : (R.T.st i).m.pc = q.val + 5 := by omega
        have hci' : P.tbl.calleeAt P.prog (R.T.st (i + 1)).func (q.val + 5) = some cal := by
          rw [hfn', ← hq5, hfi, hpi]; exact hcal
        unfold MachEv.AbiTable.calleeAt at hci'
        rw [hfn', hfi] at hcmp1 hci'
        simp [MachEv.Prog.opAt, T.code, hcmp1] at hci'
      · have hci' : P.tbl.calleeAt P.prog (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc = some cal := by
          rw [hfn', hpc', hfi, hpi]; exact hcal
        unfold MachEv.AbiTable.calleeAt at hci'
        unfold opOf at hop1
        simp [hop1] at hci'

/-- **A runtime call that resumes at the next op keeps the depth** over its macro step. -/
theorem depth_row {R : WRun P mabi} {k i q : Nat} {e : Nat × Nat} {c : MachEv.Callee} {tr : Trace}
    (hk : e.1 = k) (hsi : R.T.st i = movePc (R.T.st k) q) (hr : (R.T.st i).outcome = .running)
    (hrow : MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row c) (R.T.st i) tr (R.T.st (i + 1)))
    (next : (P.tbl.row c).resumes = .next) : wdepthT R (i + 1, 0) ≤ wdepthT R e := by
  subst hk
  obtain ⟨hR, hout, -⟩ := hrow
  rw [next] at hR
  obtain ⟨-, -, hfr, -⟩ := hR
  have h1 : (R.T.st i).frames = (R.T.st e.1).frames := by rw [hsi]
  have h2 : (R.T.st e.1).outcome = .running := by rw [← hr, hsi]
  unfold wdepthT wdepth
  show (R.T.st (i + 1)).frames.length + _ ≤ _
  rw [hfr, h1, h2, show (R.T.st (i + 1)).outcome = .running from hout]

end BeamcProofs.RouteB.Checker.RowStep
