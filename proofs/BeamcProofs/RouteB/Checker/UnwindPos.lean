import BeamcProofs.RouteB.Checker.BranchHopOf
import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.StubBounds

/-!
# The positions of a propagation code's steps, where it is entered (UNW-BOUNDARY; LV)

`WRun.UnwPos L 0 k` at each way a run comes into a propagation code at position `k`:

* **after a raise** (`unwPos_raise`, `StepW`'s `.raise`): the first op is the `Jmp` behind the `CallRt Raise`, an
  unwinding jump;
* **after a runtime call that raised** (`unwPos_bif`, `StepW`'s `.rtcall`): every state from there on is a boundary by
  `InProp`, with a check in the code or without;
* **where a code's `Ret` returns into the next frame** (`enter_of`, `unwStep_of_M`'s `enter`): the first op is the
  check's `CmpRI`. The producer has a step for it (`RetSite`, of the frame the call pushed, carried by `unwW`), so the
  state after it is a boundary; the second is the folded `Jcc Eq`, an unwinding jump by `RetSite`'s fold and the flags
  of the check;
* **after a packed resolver whose builtin raised** (`unwPos_resolver`, RAISE-RESOLVER): the two states after it are
  boundaries by `InProp`'s second case.

Past the unwinding jump every state is in propagation code (`InProp`), a boundary with no empty step (`E_prop`):
`unwPos_jump`, over the steps the run makes. At the `CmpRI`, the `Jcc` and the raise's `Jmp` themselves there is no
empty step (`E_off`): the op is no `Label`, so no cut point, and the next state is a boundary, so the next call is the
op's own, which is no `LeadOp` (a code's `Jcc` goes to no cold stub).

Named premises: `ops` (T6: inside a cold stub the run is at one of the stub's ops), `cl` (CUT-LABELS) and, after a
resolver, `fold` (N2, #2108: the producer goes over its `Jcc`).
-/

namespace BeamcProofs.RouteB.Checker.UnwindPos

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.BranchHopOf (CutLabels InRes)
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.StubBounds
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## The code's ops, from the relation -/

section Rel
variable {L j : Nat} {σs : State World} {σt σt' : MachEv.State World} {tr : Trace}

/-- **A step of the code is a `RunOp`**, in the same function. -/
theorem code_step (hj : j + 1 < L) (hu : unwW P mabi L j σs σt)
    (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime σt tr σt') :
    ∃ ops, P.prog.funcs[σt.func]? = some ops ∧ σt'.func = σt.func ∧
      RunOp P.arch P.prog σt.func ops σt.m.pc σt'.m.pc := by
  obtain ⟨_, ops, pcs, hjl, -, hlen, hops, hpc, hpcj, -, -, hflg, -⟩ := hu
  have hpo := hpc.steps j (by omega)
  rw [← hpcj] at hpo hflg
  generalize pcs[j + 1] = p1 at hpo
  have hopAt : ∀ op, ops[σt.m.pc]? = some op → P.prog.opAt σt.func σt.m.pc = some op := by
    intro op h
    simp [MachEv.Prog.opAt, hops, h]
  refine ⟨ops, hops, ?_⟩
  suffices h : σt'.func = σt.func ∧ σt'.m.pc = p1 by rw [h.2]; exact ⟨h.1, hpo⟩
  rcases hpo with hpo | ⟨op, hop, hw, rfl⟩
  swap
  · cases hw with
    | check _ =>
      obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_cmpRI hm hop; subst hm'
      exact ⟨rfl, by simp [MState.adv, MState.setFlags]⟩
    | move =>
      obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_movRR hm hop; subst hm'
      exact ⟨rfl, by simp [MState.adv, MState.set]⟩
    | load =>
      obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_load hm hop; subst hm'
      exact ⟨rfl, by simp [MState.adv, MState.load64, MState.set]⟩
  cases hpo with
  | cmp hop _ _ =>
    obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
    rw [hops] at hf2; cases hf2
    have hm' := ms_cmpRI hm hop; subst hm'
    exact ⟨rfl, by simp [MState.adv, MState.setFlags]⟩
  | jcc hop _ huniq =>
    obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
    rw [hops] at hf2; cases hf2
    obtain ⟨w, hfl⟩ := hflg _ hop
    rcases ms_jcc hm hop with ⟨_, k', hk', rfl⟩ | ⟨hc, _⟩
    · exact ⟨rfl, huniq k' hk'⟩
    · simp [MState.condition, hfl, cmpCond] at hc
  | label hop =>
    obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
    rw [hops] at hf2; cases hf2
    have hm' := ms_label hm hop; subst hm'
    exact ⟨rfl, by simp [MState.adv]⟩
  | jmp hop _ huniq =>
    obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
    rw [hops] at hf2; cases hf2
    obtain ⟨k', hk', rfl⟩ := ms_jmp hm hop
    exact ⟨rfl, huniq k' hk'⟩
  | movNV hop _ _ =>
    obtain ⟨-, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
    rw [hops] at hf2; cases hf2
    have hm' := ms_movRI hm hop; subst hm'
    exact ⟨rfl, by simp [MState.adv, MState.set]⟩
  | frameExit hop _ hnz =>
    obtain ⟨-, m', hpost, rfl⟩ := frameExit_step hs (hopAt _ hop) hnz
    obtain ⟨_, _, _, -, -, hpcm, -⟩ := hpost
    exact ⟨rfl, hpcm⟩

/-- **The code's last op is its `Ret`.** -/
theorem code_last (hj : j + 1 = L) (hu : unwW P mabi L j σs σt) : opOf P σt = some .Ret := by
  obtain ⟨_, ops, pcs, hjl, -, hlen, hops, ⟨-, -, ⟨last, hlast, hop⟩, -⟩, hpcj, -⟩ := hu
  have e : pcs[j] = last := by
    rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hjl] at hlast
    exact Option.some.inj hlast
  simp [opOf, MachEv.Prog.opAt, hops, hpcj, e, hop]

theorem code_pos (hu : unwW P mabi L j σs σt) : j < L := by
  obtain ⟨_, _, _, hjl, -, hlen, -⟩ := hu
  omega

theorem code_running (hu : unwW P mabi L j σs σt) : σt.outcome = .running := by
  obtain ⟨_, _, _, _, -, -, -, -, -, h, -⟩ := hu
  exact h

/-- The frames below return to propagation codes. -/
theorem code_frames (hu : unwW P mabi L j σs σt) :
    ∀ fr ∈ σt.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨ LocalCheck P fr.func (fr.retOp - 1) := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hu
  exact h

/-- **The code's `Jcc Eq` is taken.** -/
theorem code_taken (hu : unwW P mabi L j σs σt) {l : U32} (hop : opOf P σt = some (.Jcc .Eq l)) :
    σt.m.condition .Eq = some true := by
  obtain ⟨_, ops, pcs, hjl, -, -, hops, -, hpcj, -, -, hflg, -⟩ := hu
  have h : ops[pcs[j]]? = some (.Jcc .Eq l) := by
    rw [← hpcj]
    simpa [opOf, MachEv.Prog.opAt, hops] using hop
  obtain ⟨w, hw⟩ := hflg l h
  simp [MState.condition, hw, cmpCond]

/-- **The code goes to no cold stub.** -/
theorem code_noStub (hW : ProducerOf P) (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
    (hu : unwW P mabi L j σs σt) (sb : mach_verify.segprod.Stub) :
    ¬ AtStub P σt sb := by
  rintro ⟨cc, l, hop, hst⟩
  obtain ⟨_, ops, pcs, hjl, -, -, hops, hpc, hpcj, -⟩ := hu
  have hlp := lp _ _ hops
  have hbl := below _ _ hops
  have hmf := hW.ops _ _ hops
  subst hmf
  refine noStub_of_code hpc hlp hbl hjl ?_ hst (cond := cc)
  rw [← hpcj]
  simpa [opOf, MachEv.Prog.opAt, hops] using hop

end Rel

/-! ## No empty step at the ops before the jump -/

/-- **At an op that is no `Label` and whose own call has no empty first step** there is no empty step, when the next
state the run comes to is a boundary. -/
theorem E_off (hW : ProducerOf P) (cl : ∀ g, g < P.nfun → CutLabels P g) {st : Nat → MachEv.State World}
    {len : Option Nat} {k : Nat} {op : beamc_core.mach.MachOp} (hop : opOf P (st k) = some op)
    (nl : ∀ l, op ≠ .Label l) (h0 : 0 < (st k).m.pc) (nlead : ¬ LeadOp P (st k))
    (hb : InLen len (k + 1) → B P st (k + 1)) : E P st len k = 0 := by
  have h1 : arr P st k = 0 := by
    refine arr_off ?_
    rintro ⟨⟨hlt, c, hc, hpc⟩, -⟩
    obtain ⟨l, h⟩ := (cl _ hlt c hc).1 (by omega)
    rw [← hpc] at h
    cases hf : P.prog.funcs[(st k).func]? with
    | none => simp [opOf, MachEv.Prog.opAt, hf] at hop
    | some ops =>
      have hmf := hW.ops _ _ hf
      subst hmf
      have h' : opOf P (st k) = some (.Label l) := by simp [opOf, MachEv.Prog.opAt, hf, h]
      exact nl l (Option.some.inj (hop.symm.trans h'))
  have h2 : lead P st len k = 0 := by
    refine if_neg ?_
    rintro ⟨-, i, hki, hin, nb, -, -, hl⟩
    rcases Nat.lt_or_eq_of_le hki with h | rfl
    · exact nb (k + 1) (by omega) h (hb (hin.le h))
    · exact nlead hl
  unfold E
  omega

/-- An op of a code that is no call and goes to no stub is no `LeadOp`. -/
theorem not_lead {s : MachEv.State World} {op : beamc_core.mach.MachOp} (hop : opOf P s = some op)
    (h : (∃ r imm, op = .CmpRI r imm) ∨ (∃ l, op = .Jmp l) ∨ ∃ c l, op = .Jcc c l) (ns : ∀ sb, ¬ AtStub P s sb) :
    ¬ LeadOp P s := by
  rintro (⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨sb, e⟩)
  · cases Option.some.inj (hop.symm.trans e); simp at h
  · cases Option.some.inj (hop.symm.trans e); simp at h
  · cases Option.some.inj (hop.symm.trans e); simp at h
  · exact ns sb e

/-! ## Along the run -/

section Run
variable {R : WRun P mabi} (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) (hRB : R.B = B P R.T.st)
  (hE : R.E = E P R.T.st R.T.len)
include hP hA

/-- The relation after a step of the run in the code. -/
theorem code_next {L j k : Nat} {σs : State World} (hL : L ∈ P.ulens) (hin : InLen R.T.len (k + 1)) (hj : j + 1 < L)
    (hu : unwW P mabi L j σs (R.T.st k)) : unwW P mabi L (j + 1) σs (R.T.st (k + 1)) := by
  have h := ((unwStep_of_gen P mabi hP hA hL (by omega) (by rw [hP]; exact hu) (R.T.step k hin)
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))).1 hj).2.1
  rwa [hP] at h

/-- Step `m` of the run is a `RunOp`. -/
def PropAt (P : WProg World) (st : Nat → MachEv.State World) (m : Nat) : Prop :=
  ∃ ops, P.prog.funcs[(st m).func]? = some ops ∧ (st (m + 1)).func = (st m).func ∧
    RunOp P.arch P.prog (st m).func ops (st m).m.pc (st (m + 1)).m.pc

/-- **The run through the code**: `m` steps on, the relation is at step `j + m` and every step was a `RunOp`. -/
theorem run_code {i L j k : Nat} {σs : State World} (hL : L ∈ P.ulens)
    (mid : ∀ m, i < m → m < k → PropAt P R.T.st m) (hu : unwW P mabi L j σs (R.T.st k)) :
    ∀ m, j + m < L → InLen R.T.len (k + m) → unwW P mabi L (j + m) σs (R.T.st (k + m)) ∧
      ∀ m', i < m' → m' < k + m → PropAt P R.T.st m' := by
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨hu, mid⟩
  | succ m ih =>
    intro hm hin
    obtain ⟨h1, h2⟩ := ih (by omega) (hin.le (by omega))
    refine ⟨code_next hP hA hL (k := k + m) hin (by omega) h1, fun m' a b => ?_⟩
    rcases Nat.lt_or_ge m' (k + m) with h | h
    · exact h2 m' a h
    · obtain rfl : m' = k + m := by omega
      exact code_step (by omega) h1 (R.T.step (k + m) hin)

include hRB hE

/-- **Past an unwinding jump or a builtin that raised** at `i`, the code's positions are its steps'. -/
theorem unwPos_jump {i L j k : Nat} {σs : State World} (hi : i < k)
    (uj : (UnwindJump P (R.T.st i) ∧ ¬ ∃ r, i = r + 2 ∧ TrampRaised P R.T.st r) ∨ BifRaised P R.T.st i)
    (mid : ∀ m, i < m → m < k → PropAt P R.T.st m) (hL : L ∈ P.ulens) (hu : unwW P mabi L j σs (R.T.st k)) :
    R.UnwPos L j k := by
  have run := run_code hP hA hL mid hu
  refine ⟨fun _ => ?_, fun m hm hlen => ?_⟩
  · rw [hE]
    exact E_prop (.inl ⟨i, hi, uj, mid⟩)
  have hin : InLen R.T.len (k + m + 1) := fun n hn => hlen n hn
  rcases Nat.lt_or_eq_of_le (show m + 1 ≤ L - j from hm) with h | h
  · have hp : InProp P R.T.st (k + m + 1) :=
      .inl ⟨i, by omega, uj, (run (m + 1) (by omega) hin).2⟩
    exact ⟨by rw [hRB]; exact .inr (.inr (.inr (.inl hp))), fun _ => by rw [hE]; exact E_prop hp⟩
  · refine ⟨?_, fun h' => by omega⟩
    obtain ⟨h1, -⟩ := run m (by omega) (hin.le (by omega))
    have hr := code_last (by omega) h1
    rw [hRB]
    exact .inr (.inr (.inr (.inr ⟨k + m, rfl, .inr ⟨.Ret, hr, trivial⟩⟩)))

/-- **After a runtime call that raised** (`CutUnwindEntry.unwW_entry_bif`'s landing), whether the code checks it or
hands the non-value on (CALL-PROP-CHECK): every position from the call on is in the code. -/
theorem unwPos_bif {L k : Nat} {σs : State World} (hb : BifRaised P R.T.st k) (hL : L ∈ P.ulens)
    (hu : unwW P mabi L 0 σs (R.T.st (k + 1))) : R.UnwPos L 0 (k + 1) :=
  unwPos_jump hP hA hRB hE (Nat.lt_succ_self k) (.inr hb) (fun m a b => by omega) hL hu

omit hP hA hRB hE in
/-- One position back. -/
theorem unwPos_cons {L j k : Nat} (h0 : R.E k = 0)
    (h : InLen R.T.len (k + 1) → R.B (k + 1) ∧ R.UnwPos L (j + 1) (k + 1)) : R.UnwPos L j k := by
  refine ⟨fun _ => h0, fun m hm hlen => ?_⟩
  obtain ⟨b, p⟩ := h fun n hn => by have := hlen n hn; omega
  cases m with
  | zero => exact ⟨b, fun h' => p.1 (by omega)⟩
  | succ m =>
    have h1 := p.2 m (by omega) fun n hn => by have := hlen n hn; omega
    rw [show k + 1 + m = k + (m + 1) by omega] at h1
    exact ⟨h1.1, fun h' => h1.2 (by omega)⟩

/-- **At an unwinding jump of the code.** -/
theorem unwPos_atJump {L j k : Nat} {σs : State World} (h0 : R.E k = 0) (uj : UnwindJump P (R.T.st k))
    (nt : ¬ ∃ r, k = r + 2 ∧ TrampRaised P R.T.st r)
    (hL : L ∈ P.ulens) (hu : unwW P mabi L j σs (R.T.st k)) : R.UnwPos L j k := by
  have hj := code_pos hu
  have hj1 : j + 1 < L := by
    rcases Nat.lt_or_eq_of_le (show j + 1 ≤ L from hj) with h | h
    · exact h
    · have hr := code_last h hu
      rcases uj with ⟨l, h, -⟩ | ⟨l, _, _, h, -⟩ <;> cases hr.symm.trans h
  refine unwPos_cons h0 fun hin => ⟨by rw [hRB]; exact b_of_unwind uj nt, ?_⟩
  exact unwPos_jump hP hA hRB hE (Nat.lt_succ_self k) (.inl ⟨uj, nt⟩) (fun m a b => by omega) hL
    (code_next hP hA hL hin hj1 hu)

variable (hW : ProducerOf P) (cl : ∀ g, g < P.nfun → CutLabels P g)
include hW cl

/-- **After a raise** (`CutUnwindEntry.unwW_entry_raise`'s landing): the code starts at the `Jmp` behind the
`CallRt Raise`. -/
theorem unwPos_raise {L k p : Nat} {σs : State World} {l sf : U32} (hin : InLen R.T.len k)
    (hop : opOf P (R.T.st k) = some (.Jmp l))
    (hp : (R.T.st k).m.pc = p + 1) (hr : P.prog.opAt (R.T.st k).func p = some (.CallRt .Raise sf))
    (hL : L ∈ P.ulens) (hu : unwW P mabi L 0 σs (R.T.st k)) : R.UnwPos L 0 k := by
  have uj : UnwindJump P (R.T.st k) := .inr ⟨l, p, sf, hop, hp, hr⟩
  have nt : ¬ ∃ r, k = r + 2 ∧ TrampRaised P R.T.st r := by
    rintro ⟨r, rfl, ⟨⟨c0, hcal0, hcr0⟩, q, hq, -⟩, ⟨qt, hqt, htr_ok⟩, -⟩
    have hqq : qt = q := UScalar.eq_of_val_eq (hqt.symm.trans hq)
    subst hqq
    obtain ⟨l_rerr, -, -, -, -, o1, o2, -⟩ := tramp_ops htr_ok
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(R.T.st r).func]? = some ops := by
      cases hf : P.prog.funcs[(R.T.st r).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal0
    have hmf := hW.ops _ _ hops
    have at_ : ∀ m, P.prog.opAt (R.T.st r).func m = ops[m]? := fun m => by simp [MachEv.Prog.opAt, hops]
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal0 (R.T.step r (hin.le (by omega)))
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -, -⟩ := hrow
    rw [hW.next c0 hcr0] at hres
    obtain ⟨hpc1, hfn1, -, -, -⟩ := hres
    have op1 : P.prog.opAt (R.T.st (r + 1)).func (R.T.st (r + 1)).m.pc =
        some (.CmpRI (P.W (R.T.st r).func).p0.ri.cret 0#i32) := by
      rw [hfn1, hpc1, at_, hmf, hq]; exact o1
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI op1 (R.T.step (r + 1) (hin.le (by omega)))
    have op2 : opOf P (R.T.st (r + 2)) = some (.Jcc .Eq l_rerr) := by
      show P.prog.opAt _ _ = _
      rw [e2]; simp only [MState.adv, MState.setFlags]; rw [hfn1, hpc1, at_, hmf, hq]; exact o2
    cases Option.some.inj (hop.symm.trans op2)
  refine unwPos_atJump hP hA hRB hE ?_ uj nt hL hu
  rw [hE]
  refine E_off hW cl hop (by simp) (by omega) (not_lead hop (.inr (.inl ⟨l, rfl⟩)) ?_) fun _ => b_of_unwind uj nt
  rintro sb ⟨_, _, h, -⟩
  cases hop.symm.trans h

variable (lp : ∀ g ops, P.prog.funcs[g]? = some ops → LP (P.W g).mf (P.W g).p0.label_pos)
    (below : ∀ g ops, P.prog.funcs[g]? = some ops → LabelsBelow (P.W g).mf)
include lp below

/-- **At a call's failure check**: the `CmpRI`, then the folded `Jcc Eq`, an unwinding jump. `b1`: past the `CmpRI` is a
boundary. -/
theorem unwPos_check {L k : Nat} {σs : State World} {r : U8} {imm : I32} {l : U32}
    (hop : opOf P (R.T.st k) = some (.CmpRI r imm)) (h0 : 0 < (R.T.st k).m.pc)
    (hj : P.prog.opAt (R.T.st k).func ((R.T.st k).m.pc + 1) = some (.Jcc .Eq l))
    (fold : ¬ StepAt P (R.T.st k).func ((R.T.st k).m.pc + 1)) (b1 : InLen R.T.len (k + 1) → B P R.T.st (k + 1))
    (nt : ¬ ∃ r0, k = r0 + 1 ∧ TrampRaised P R.T.st r0)
    (hL : L ∈ P.ulens) (hu : unwW P mabi L 0 σs (R.T.st k)) : R.UnwPos L 0 k := by
  have hj1 : 0 + 1 < L := by
    rcases Nat.lt_or_eq_of_le (show 0 + 1 ≤ L from code_pos hu) with h | h
    · exact h
    · cases (code_last h hu).symm.trans hop
  refine unwPos_cons ?_ fun hin => ⟨by rw [hRB]; exact b1 hin, ?_⟩
  · rw [hE]
    refine E_off hW cl hop (by simp) h0 (not_lead hop (.inl ⟨_, _, rfl⟩) ?_) b1
    rintro sb ⟨_, _, h, -⟩
    cases hop.symm.trans h
  have hu1 := code_next hP hA hL hin hj1 hu
  obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_cmpRI hop (R.T.step k hin)
  have ef : (R.T.st (k + 1)).func = (R.T.st k).func := by rw [e]
  have ep : (R.T.st (k + 1)).m.pc = (R.T.st k).m.pc + 1 := by rw [e]; simp [MState.adv, MState.setFlags]
  have hop1 : opOf P (R.T.st (k + 1)) = some (.Jcc .Eq l) := by
    show P.prog.opAt _ _ = _
    rw [ef, ep]
    exact hj
  have uj : UnwindJump P (R.T.st (k + 1)) := by
    refine .inl ⟨l, hop1, fun h => fold ?_, code_taken hu1 hop1⟩
    unfold Produced at h
    rwa [ef, ep] at h
  have nt' : ¬ ∃ r0, k + 1 = r0 + 2 ∧ TrampRaised P R.T.st r0 := fun ⟨r0, e0, htr⟩ => nt ⟨r0, by omega, htr⟩
  refine unwPos_atJump hP hA hRB hE ?_ uj nt' hL hu1
  rw [hE]
  exact E_off hW cl hop1 (by simp) (by omega)
    (not_lead hop1 (.inr (.inr ⟨_, _, rfl⟩)) (code_noStub hW lp below hu1)) fun _ => b_of_unwind uj nt'

omit hP hA hRB hE hW cl lp below in
/-- Inside a packed resolver's cold trampoline, no position `j` with `i + 1 < j < i + 6` is a `CmpRI`. -/
private theorem tramp_ne_cmpRI (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat} (hin : InLen τ.len j)
    (htr : TrampRaised P τ.st i) (hij : i + 1 < j) (hj6 : j < i + 6) {r : U8} {imm : I32}
    (hop : opOf P (τ.st j) = some (.CmpRI r imm)) : False := by
  obtain ⟨⟨⟨c, hcal, hcr⟩, q, hq, -⟩, ⟨qt, hqt, htr_ok⟩, hret0⟩ := htr
  have hqq : qt = q := UScalar.eq_of_val_eq (hqt.symm.trans hq)
  subst hqq
  have s0' := τ.step i (hin.le (by omega))
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal s0'
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, -, -⟩ := hrow
  rw [hP.next c hcr] at hres
  obtain ⟨hpc, hfn, -, -, -⟩ := hres
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hP.ops _ _ hops
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = ops[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  obtain ⟨l_rerr, l_chk, atPos, r0, -, h1, h2, -, hlp, hno, hm, hj⟩ := MacroWindow.tramp_ops htr_ok
  have o1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn, hpc, at_, hmf, hq]; exact h1
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc]
  have o2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hmf, hq]; exact h2
  rcases Nat.lt_or_ge j (i + 3) with h | h
  · obtain rfl : j = i + 2 := by omega
    unfold opOf at hop; rw [o2] at hop; cases hop
  have hcond : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret]; simpa using hret0
  obtain ⟨l', hlab_mf, hlab_eq⟩ := (hP.lp _ _ hops).2 l_rerr.val atPos hlp hno
  obtain ⟨q3, hlab_q, e3⟩ := MacroWindow.step_of_jccTaken (f2 ▸ hops) (by rw [p2, hmf, hq]; exact h2) hcond
    (τ.step (i + 2) (hin.le (by omega)))
  have hlab_at_mf : (P.W (τ.st i).func).mf.ops.val[atPos.val]? = some (.Label l_rerr) := by
    rcases hlab_eq with h | h
    · have : l' = l_rerr := UScalar.eq_of_val_eq h; rwa [this] at hlab_mf
    · have hq_mf : (P.W (τ.st i).func).mf.ops.val[q3]? = some (.Label l_rerr) := by rwa [← hmf]
      have hbel : l_rerr.val < (P.W (τ.st i).func).mf.num_labels.val := (hP.below _ _ hops) q3 l_rerr hq_mf
      have hlen_lp := (hP.lp _ _ hops).1
      omega
  have hlab : ops[atPos.val]? = some (.Label l_rerr) := by rw [hmf]; exact hlab_at_mf
  have hq3_eq : q3 = atPos.val := hP.uniq _ _ hops l_rerr q3 atPos.val hlab_q hlab
  subst hq3_eq
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = atPos.val := by rw [e3]; rfl
  have o3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_]; exact hlab
  rcases Nat.lt_or_ge j (i + 4) with h | h
  · obtain rfl : j = i + 3 := by omega
    unfold opOf at hop; rw [o3] at hop; cases hop
  have e4 := MacroWindow.step_of_label (f3 ▸ hops) (by rw [p3]; exact hlab) (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = atPos.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have o4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = some (.MovRI r0 abi.TERM_THE_NON_VALUE) := by
    rw [f4, p4, at_, hmf]; exact hm
  rcases Nat.lt_or_ge j (i + 5) with h | h
  · obtain rfl : j = i + 4 := by omega
    unfold opOf at hop; rw [o4] at hop; cases hop
  have e5 := MacroWindow.step_of_movRI (f4 ▸ hops) (by rw [p4, hmf]; exact hm) (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = atPos.val + 2 := by rw [e5]; simp [MState.adv, MState.set, p4]
  have o5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_, hmf]; exact hj
  obtain rfl : j = i + 5 := by omega
  unfold opOf at hop; rw [o5] at hop; cases hop

omit hP hA hRB hE hW cl lp below in
/-- **Past the check's `CmpRI` is a boundary**: the producer has a step for it, and it is in no cold stub and in no
resolver's call. `ns` .. `nw`: the call before it is in none, and is neither a stub's branch nor a resolver. -/
theorem b_check {st : Nat → MachEv.State World} {k : Nat} {r : U8} {imm : I32}
    (hop : opOf P (st (k + 1)) = some (.CmpRI r imm)) (hs : StepAt P (st (k + 1)).func (st (k + 1)).m.pc)
    (ns : ¬ InStub P st k) (nj : ∀ sb, ¬ AtStub P (st k) sb) (na : ¬ AtResolver P (st k))
    (nw : ∀ i, k = i + 1 → ¬ Resolved P st i)
    (nt : ∀ i, i < k → k + 1 < i + 6 → ¬ TrampRaised P st i) : B P st (k + 1 + 1) := by
  refine b_of_produced hs (fun h => ?_) (fun hw => ?_)
  · rcases inStub_prev h with h | ⟨sb, _, _, h, -⟩
    · rcases inStub_prev h with h | ⟨sb, h⟩
      · exact ns h
      · exact nj sb h
    · cases hop.symm.trans h
  · rcases hw with ⟨i, h1, h2, hr, _⟩ | ⟨i, h1, h2, htr⟩
    · obtain rfl | rfl | h : i = k + 1 ∨ i = k ∨ k = i + 1 := by omega
      · obtain ⟨c, hc, -⟩ := hr.1.1
        have hop' : P.prog.opAt (st (k + 1)).func (st (k + 1)).m.pc = some (.CmpRI r imm) := hop
        simp [MachEv.AbiTable.calleeAt, hop'] at hc
      · exact na hr.1
      · exact nw i h hr
    · obtain rfl | rfl | h : i = k + 1 ∨ i = k ∨ i < k := by omega
      · obtain ⟨c, hc, -⟩ := htr.1.1
        have hop' : P.prog.opAt (st (k + 1)).func (st (k + 1)).m.pc = some (.CmpRI r imm) := hop
        simp [MachEv.AbiTable.calleeAt, hop'] at hc
      · exact na htr.1
      · exact nt i h (by omega) htr

/-- **After a packed resolver whose builtin raised** (RAISE-RESOLVER). `fold`: the producer goes over the check. -/
theorem unwPos_resolver {L k : Nat} {σs : State World} (hin : InLen R.T.len (k + 1)) (hr : AtResolver P (R.T.st k))
    (hz : (R.T.st (k + 1)).m.regs P.arch.retReg = 0) (nt : ¬ HasResolverTramp P (R.T.st k))
    (fold : ¬ StepAt P (R.T.st k).func ((R.T.st k).m.pc + 2))
    (hL : L ∈ P.ulens) (hu : unwW P mabi L 0 σs (R.T.st (k + 1))) : R.UnwPos L 0 (k + 1) := by
  have hr' := hr
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hr'
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (R.T.step k hin)
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, -⟩ := hrow
  rw [hW.next c hcr] at hres
  obtain ⟨hpc, hfn, -⟩ := hres
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(R.T.st k).func]? = some ops := by
    cases hf : P.prog.funcs[(R.T.st k).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hW.ops _ _ hops
  subst hmf
  obtain ⟨l, h1, h2⟩ : ∃ l, (P.W (R.T.st k).func).mf.ops.val[q.val + 1]? =
        some (.CmpRI (P.W (R.T.st k).func).p0.ri.cret 0#i32) ∧
      (P.W (R.T.st k).func).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) := by
    rcases hshape with h | h
    · obtain ⟨l, _, a, b, -⟩ := resolver_ops h
      exact ⟨l, a, b⟩
    · obtain ⟨l, _, a, b, -⟩ := tail_ops h
      exact ⟨l, a, b⟩
  have at_ : ∀ j, P.prog.opAt (R.T.st k).func j = (P.W (R.T.st k).func).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, hops]
  refine unwPos_check hP hA hRB hE hW cl lp below (r := (P.W (R.T.st k).func).p0.ri.cret) (imm := 0#i32) (l := l)
    ?_ (by omega) ?_ ?_
    (fun _ => .inr (.inr (.inr (.inl (.inr ⟨k, by omega, by omega, hr, hz, nt⟩)))))
    (fun ⟨r0, e0, htr⟩ => by
      have hr0 : r0 = k := by omega
      exact nt (hr0 ▸ htr.2.1)) hL hu
  · show P.prog.opAt _ _ = _
    rw [hfn, hpc, at_, hq]
    exact h1
  · rw [hfn, hpc, at_, hq]
    exact h2
  · rw [hfn, hpc]
    exact fold

/-- **After a primitive that raised** (`CutUnwindEntry.unwW_entry_applyMfa`'s landing at a `CallRt Prim`): it returned
`0`, and the check right after it (`site`) is folded. `ns`: the call is in no cold stub. -/
theorem unwPos_prim {L k : Nat} {σs : State World} {sf : U32} (hin : InLen R.T.len (k + 1))
    (hop : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.CallRt .Prim sf))
    (hpc : (R.T.st (k + 1)).m.pc = (R.T.st k).m.pc + 1) (hfn : (R.T.st (k + 1)).func = (R.T.st k).func)
    {r : U8} {imm : I32} (hcmp : P.prog.opAt (R.T.st k).func ((R.T.st k).m.pc + 1) = some (.CmpRI r imm))
    (site : RetSite P (R.T.st k).func ((R.T.st k).m.pc + 1)) (ns : ¬ InStub P R.T.st k) (hL : L ∈ P.ulens)
    (hu : unwW P mabi L 0 σs (R.T.st (k + 1))) : R.UnwPos L 0 (k + 1) := by
  rw [← hfn, ← hpc] at site
  have hop1 : opOf P (R.T.st (k + 1)) = some (.CmpRI r imm) := by
    show P.prog.opAt _ _ = _
    rw [hfn, hpc]
    exact hcmp
  obtain ⟨l, hj⟩ := site.2.2.1
  refine unwPos_check hP hA hRB hE hW cl lp below hop1 site.1 hj site.2.2.2 (fun _ => ?_)
    (fun ⟨r0, e0, htr⟩ => by
      obtain rfl : r0 = k := by omega
      obtain ⟨c, hc, hr⟩ := htr.1.1
      simp only [MachEv.AbiTable.calleeAt, hop, Option.some.injEq] at hc
      subst hc
      rcases hr with h | h | h <;> cases h)
    hL hu
  refine b_check hop1 site.2.1 ns ?_ (fun h => ?_) (fun i h hres => ?_) (fun i hlt h6 htr => ?_)
  · rintro sb ⟨_, _, h, -⟩
    have h : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = _ := h
    cases hop.symm.trans h
  · obtain ⟨c, hc, hr⟩ := h.1
    simp only [MachEv.AbiTable.calleeAt, hop, Option.some.injEq] at hc
    subst hc
    rcases hr with h | h | h <;> cases h
  · subst h
    obtain ⟨-, -, -, op, ho, h4⟩ :=
      resolver_at hW (τ := EmptyWire.trajOf R) (hin.le (by omega)) hres (Nat.lt_succ_self i) (by omega)
    cases Option.some.inj (ho.symm.trans hop)
    simp at h4
  · exact tramp_ne_cmpRI hW (τ := EmptyWire.trajOf R) hin htr (by omega) h6 hop1

/-- **`unwStep_of_M`'s `enter`**: a code's `Ret` returns into the next frame's code. `ops`: T6. -/
theorem enter_of
    (ops : ∀ m, InLen R.T.len m → InStub P R.T.st m → ∃ op, opOf P (R.T.st m) = some op ∧ StubLike op) :
    ∀ L σs σs' L' (k : Nat), (∀ n, R.T.len = some n → k < n) → P.unw L (L - 1) σs (R.T.st k) →
      R.UnwPos L (L - 1) k → L' ∈ P.ulens → P.unw L' 0 σs' (R.T.st (k + 1)) →
      (∀ fr rest, (R.T.st k).frames = fr :: rest →
        ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) →
      R.UnwPos L' 0 (k + 1) := by
  intro L σs σs' L' k hk hu _ hL' hu' htop_prop
  have hin : InLen R.T.len (k + 1) := fun n hn => hk n hn
  rw [hP] at hu hu'
  have hr := code_last (by have := code_pos hu; omega) hu
  obtain ⟨-, h⟩ := ret_step (R.T.step k hin) hr
  rcases h with ⟨fr, rest, m', hfrs, hpost, hst⟩ | ⟨-, hst⟩
  swap
  · have h := code_running hu'
    rw [hst] at h
    cases h
  obtain ⟨-, -, ⟨ops', pcs', hf', -, -, -, a, imm, hcmp, -⟩, site⟩ := htop_prop fr rest hfrs
  obtain ⟨-, -, -, hpcm, -⟩ := hpost
  have ef : (R.T.st (k + 1)).func = fr.func := by rw [hst]
  have ep : (R.T.st (k + 1)).m.pc = fr.retOp := by rw [hst]; exact hpcm
  have hop : opOf P (R.T.st (k + 1)) = some (.CmpRI a imm) := by
    show P.prog.opAt _ _ = _
    rw [ef, ep]
    simp [MachEv.Prog.opAt, hf', hcmp]
  rw [← ef, ← ep] at site
  obtain ⟨l, hj⟩ := site.2.2.1
  refine unwPos_check hP hA hRB hE hW cl lp below hop site.1 hj site.2.2.2 (fun _ => ?_)
    (fun ⟨r0, e0, htr⟩ => by
      have hr0 : r0 = k := by omega
      obtain ⟨c, hc, -⟩ := (hr0 ▸ htr).1.1
      have hr' : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some .Ret := hr
      simp [MachEv.AbiTable.calleeAt, hr'] at hc)
    hL' hu'
  refine b_check hop site.2.1 (fun h => ?_) ?_ (fun h => ?_) (fun i h hres => ?_) (fun i hlt h6 htr => ?_)
  · obtain ⟨op, ho, hs⟩ := ops k (hin.le (by omega)) h
    cases Option.some.inj (ho.symm.trans hr)
    exact hs.2.2.2.2.1 (by simp [EndOp])
  · rintro sb ⟨_, _, h, -⟩
    cases hr.symm.trans h
  · have hc := h.1
    have hr' : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some .Ret := hr
    simp [MachEv.AbiTable.calleeAt, hr'] at hc
  · subst h
    obtain ⟨-, -, -, op, ho, h4⟩ :=
      resolver_at hW (τ := EmptyWire.trajOf R) (hin.le (by omega)) hres (Nat.lt_succ_self i) (by omega)
    cases Option.some.inj (ho.symm.trans hr)
    simp at h4
  · exact tramp_ne_cmpRI hW (τ := EmptyWire.trajOf R) hin htr (by omega) h6 hop

end Run

end BeamcProofs.RouteB.Checker.UnwindPos
