import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.WalkStateAt
import BeamcProofs.RouteB.Checker.MidStateJcc
import BeamcProofs.CertCheck.SegprodGoto

/-!
# A run comes to the walk's current call (MACRO-FACTS' `later`; LV)

At a walk boundary the machine's op reaches the call of the walk's current step over ops the
producer absorbs (`TgtPc`, `Absorb`). `reach_call` follows the run along them: it comes to that
call's op, or an absorbed folded check takes its unwinding jump on the way. `absorbed` is one such
op's machine step: it goes where the producer goes on, or is an unwinding jump (`Label` / `Jmp`:
`MidState`; the folded `Jcc`: P4's `MidStateJcc`; a resolver's own ops are not met here, their
states being no boundaries).
-/

namespace BeamcProofs.RouteB.Checker.WalkReach

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.Sim

variable {World : Type} {P : WProg World}

/-- A taken `Jcc Eq` at `q + 2` of a `try/catch` `ApplyMfa` handler call (`Jcc Eq, l_rerr`):
jumps into the cold trampoline that sets `retReg = TERM_THE_NON_VALUE` and jumps to `l_chk`. -/
def TrampolineJump (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ (q : Usize) (c : MachEv.Callee) (l : U32),
    s.m.pc = q.val + 2 ∧
    P.tbl.calleeAt P.prog s.func q.val = some c ∧ ResolverCallee c ∧
    BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true ∧
    opOf P s = some (.Jcc .Eq l) ∧
    s.m.condition .Eq = some true

/-- **The absorbed op's step at position `i`** of the run `st`, in function `g`. -/
def AbsorbedAt (P : WProg World) (st : Nat → MachEv.State World) (g i : Nat) : Prop :=
  ∀ (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (q : Usize), (st i).func = g →
    (st i).m.pc = ca.pos.val → ca.r = .Ok (.Goto q) →
    ca.pA.steps.val.length = ca.pB.steps.val.length → CallOk (P.W g).p0 ca →
    ((st (i + 1)).func = g ∧ (st (i + 1)).m.pc = q.val) ∨ UnwindJump P (st i) ∨
      HandlerJump P (st i) ∨ TrampolineJump P (st i)

/-- **One absorbed op's step** along the run `st` from position `k` in function `g`. -/
def AbsorbedStep (P : WProg World) (st : Nat → MachEv.State World) (g k : Nat) : Prop :=
  ∀ i, k ≤ i → AbsorbedAt P st g i

/-- **Over the absorbed ops the run comes to where they lead**, or to an unwinding jump. -/
theorem reach_call {st : Nat → MachEv.State World} {g k0 : Nat} (step : AbsorbedStep P st g k0)
    {x y : Nat × I64} (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) :
    ∀ k, k0 ≤ k → (st k).func = g → (st k).m.pc = x.1 →
      (∃ i, k ≤ i ∧ (st i).func = g ∧ (st i).m.pc = y.1) ∨
        ∃ i, k ≤ i ∧ (UnwindJump P (st i) ∨ HandlerJump P (st i) ∨ TrampolineJump P (st i)) := by
  induction a with
  | refl x => exact fun k _ hf hp => .inl ⟨k, Nat.le_refl k, hf, hp⟩
  | goto ca hx hr np lp nc rest ih =>
    intro k h0 hf hp
    subst hx
    rcases step k h0 ca _ hf hp hr np lp with ⟨hf', hp'⟩ | hu | hh
    · rcases ih (k + 1) (by omega) hf' hp' with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact .inl ⟨i, by omega, h⟩
      · exact .inr ⟨i, by omega, h⟩
    · exact .inr ⟨k, Nat.le_refl k, .inl hu⟩
    · exact .inr ⟨k, Nat.le_refl k, .inr hh⟩

/-- **From the walk's position the run comes to the call of the current step** (at a cut `Label`,
where another segment starts, if that is what the step's call is), or to an unwinding jump. -/
theorem reach_of_tgtPc {st : Nat → MachEv.State World} {g : Nat} (hg : (P.X g).func = g)
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {k : Nat} (step : AbsorbedStep P st g k) {pin : EntryPin}
    {ci : Usize}
    (h : TgtPc (P.X g) (P.W g) pin ci (st k) y)
    (notEdge : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (st k) d y) :
    (∃ i c, k ≤ i ∧ (st i).func = g ∧ (P.W g).C ci y.2.2.1.step.val = some c ∧
        (st i).m.pc = c.pos.val) ∨ (∃ i, k ≤ i ∧ (UnwindJump P (st i) ∨ HandlerJump P (st i) ∨ TrampolineJump P (st i))) ∨
      ∃ c d, (P.W g).C ci y.2.2.1.step.val = some c ∧ TailAt (P.W g) c (st k) d y := by
  obtain ⟨hf, -, c, d, -, -, hc, ⟨ha, -⟩ | tl | ed, -⟩ := h
  · rcases reach_call step ha k (Nat.le_refl k) (hf.trans hg) rfl with ⟨i, hi, hfi, hp⟩ | h
    · exact .inl ⟨i, c, hi, hfi, hc, hp⟩
    · exact .inr (.inl h)
  · exact .inr (.inr ⟨c, d, hc, tl⟩)
  · exact absurd ed (notEdge c d hc)

/-- A `Jcc` whose condition is undefined does not step. -/
theorem jcc_none_stuck {mabi : MachEv.Abi} {s s' : MachEv.State World} {tr : BeamcProofs.Spec.Trace}
    {c : beamc_core.mach.Cond} {l : U32} (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : P.prog.opAt s.func s.m.pc = some (.Jcc c l)) (hc : s.m.condition c = none) : False := by
  cases h with
  | localOp _ hops h _ =>
    simp only [MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, hop] at hc'
  | frameNop _ h1 => rcases h1 with h1 | h1 <;> (rw [hop] at h1; cases h1)
  | _ => simp_all

/-- **`AbsorbedAt` where the run steps** (a finite run too): `Label` and `Jmp` go where the producer goes on; a folded
check goes on when it is not taken and is an unwinding jump when it is; no other op but a
resolver's `CmpRI` and `CallInd` is absorbed (`goto_op`). `indirect`: an absorbed `CallInd` comes back at the
next op (it is the last op of a resolver's call, so its target is `beamc_xret`); `folded`: no
segment pushed a step at a folded check. Both from the producer's table: `AbsorbedOf`. -/
theorem absorbedAt_of {mabi : MachEv.Abi} {s0 : MachEv.State World}
    {τ : BeamcProofs.Top.Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P mabi) s0} {g : Nat}
    {i : Nat} (hin : BeamcProofs.Top.InLen τ.len (i + 1)) (hfn : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (below : LabelsBelow (P.W g).mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val)
    (indirect : ∀ (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (q : Usize) reg n,
      (τ.st i).func = g → (τ.st i).m.pc = ca.pos.val → ca.r = .Ok (.Goto q) → CallOk (P.W g).p0 ca →
      ca.op = .CallInd reg n →
      (τ.st (i + 1)).func = g ∧ (τ.st (i + 1)).m.pc = (τ.st i).m.pc + 1)
    (folded : ∀ (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (q : Usize) c l,
      (τ.st i).func = g → (τ.st i).m.pc = ca.pos.val → ca.r = .Ok (.Goto q) →
      ca.pA.steps.val.length = ca.pB.steps.val.length → CallOk (P.W g).p0 ca → ca.op = .Jcc c l →
      ¬ Produced P (τ.st i)) :
    AbsorbedAt P τ.st g i := by
  intro ca q hf hp hr np lp
  have hst := τ.step i hin
  have hfn' : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hf]; exact hfn
  have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some ca.op := call_opAt ca hfn' hp
  rcases goto_op ca hr with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨c, l, hl⟩ | ⟨reg, n, hl⟩ | ⟨reg, imm, hl⟩
  · obtain ⟨-, e, -⟩ := absorb_label_step ca hr hl hst hop hp
    left
    rw [e]
    exact ⟨hf, rfl⟩
  · obtain ⟨-, e, -⟩ := absorb_jmp_step ca hr hl (labelPosOK_of_lp lp.pb.1 below l) uniq hfn' hst hop
    left
    rw [e]
    exact ⟨hf, rfl⟩
  · obtain ⟨hq, -, hc⟩ := MidState.absorbed_jcc ca hr np hl
    subst hc
    rw [hl] at hop
    cases hcond : (τ.st i).m.condition .Eq with
    | none =>
      exact (jcc_none_stuck hst hop hcond).elim
    | some b =>
      cases b with
      | false =>
        obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hop hcond hst
        left
        rw [e]
        exact ⟨hf, by simp [MState.adv, hp, hq]⟩
      | true =>
        by_cases hj : IsHandlerJcc P (τ.st i)
        · rcases hj with ⟨q', c', hpc_q, hcal_q, hcr_q, hrh_q⟩
          rcases hpc_q with h2 | h6
          · exact .inr (.inr (.inr ⟨q', c', l, h2, hcal_q, hcr_q, hrh_q, hop, hcond⟩))
          · exact .inr (.inr (.inl ⟨q', c', l, h6, hcal_q, hcr_q, hrh_q, hop, hcond⟩))
        · exact .inr (.inl (.inl ⟨l, hop, folded ca q _ l hf hp hr np lp hl, hj, hcond⟩))
  · obtain ⟨h1, h2⟩ := indirect ca q reg n hf hp hr lp hl
    exact .inl ⟨h1, by rw [h2, hp, callInd_goto ca hr hl]⟩
  · rw [hl] at hop
    obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_cmpRI hop hst
    left
    rw [e]
    exact ⟨hf, by simp [MState.adv, MState.setFlags, hp, cmpRI_goto ca hr hl]⟩

/-- **A `CallInd` of `beamc_xret` comes back at the next op** (`indirect` of `absorbedAt_of`, from
the resolver's result: it returned `beamc_xret`, which is no function entry). -/
theorem indirect_of_xret {mabi : MachEv.Abi} {s s' : MachEv.State World} {tr : BeamcProofs.Spec.Trace} {reg : U8}
    {n : U32} (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : opOf P s = some (.CallInd reg n)) (hx : s.m.regs reg.val = P.prog.xret)
    (none : P.prog.funcAt P.prog.xret = none) :
    s'.func = s.func ∧ s'.m.pc = s.m.pc + 1 := by
  have hop' : P.prog.opAt s.func s.m.pc = some (.CallInd reg n) := hop
  cases h with
  | localOp _ hops h _ =>
    exfalso
    simp only [MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop'
    cases h <;> simp_all
  | rtCall _ hc => simp [MachEv.AbiTable.calleeAt, hop'] at hc
  | callInd _ h1 h2 =>
    rw [hop'] at h1
    cases h1
    rw [hx, none] at h2
    cases h2
  | callXret _ _ _ _ _ _ hr => exact ⟨rfl, hr.2.2.2.1⟩
  | frameNop _ h1 => rcases h1 with h1 | h1 <;> (rw [hop'] at h1; cases h1)
  | _ => simp_all

/-- A run inside a cold stub has a later boundary: where the stub comes back. -/
theorem later_of_inStub {st : Nat → MachEv.State World}
    (back : ∀ i sb, AtStub P (st i) sb → ∃ j, i < j ∧ AtBack P (st j) sb)
    {i : Nat} (h : InStub P st i) : ∃ k', i < k' ∧ B P st k' := by
  obtain ⟨i0, sb, hlt, hat, no⟩ := h
  classical
  have ex : ∃ j, i0 < j ∧ AtBack P (st j) sb := back i0 sb hat
  have hj := Nat.find_spec ex
  have hmin : ∀ m, m < Nat.find ex → ¬ (i0 < m ∧ AtBack P (st m) sb) :=
    fun m hm => Nat.find_min ex hm
  have hgt : i < Nat.find ex := by
    by_contra hle
    exact no _ hj.1 (by omega) hj.2
  exact ⟨Nat.find ex, hgt, .inr (.inl ⟨i0, sb, hj.1, hat, hj.2, fun m h1 h2 h3 => hmin m h2 ⟨h1, h3⟩⟩)⟩

/-- **From a walk position to a later boundary**: past the current step's call, or the cut `Label`
the walk runs into. `cutLabel`: the `Label`s a segment has a step for are the cut points; `moved`:
the walk's current step is not the `Label` the machine is at (at a cut point the run is followed by
the path that starts there). -/
theorem later_of_tgtPc {st : Nat → MachEv.State World} {g : Nat} (hlt : g < P.nfun)
    (hg : (P.X g).func = g) {k : Nat} (step : AbsorbedStep P st g k)
    (back : ∀ i sb, AtStub P (st i) sb → ∃ j, i < j ∧ AtBack P (st j) sb)
    {pin : EntryPin} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : TgtPc (P.X g) (P.W g) pin ci (st k) y)
    (cutLabel : ∀ c l, (P.W g).C ci y.2.2.1.step.val = some c → c.op = .Label l →
      ∃ e, e < (P.X g).cert.cut.cuts.val.length ∧ c.pos.val = cutPc (P.X g) e)
    (moved : ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (st k).m.pc = c.pos.val →
      ∀ l, c.op ≠ .Label l)
    -- nor is it a `Jcc`'s cut edge (EMPTY-STEPS)
    (notEdge : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (st k) d y)
    -- in a tail resolver's exit the next state is a boundary: past the `FrameExit`, `AfterWindow` at `i + 4`;
    -- past the `TailJmpInd`, the activation's end (`b_of_end`). MACRO-FACTS, LV; also P4's `tailLand_of`
    (tail : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (st k) d y → B P st (k + 1))
    (hnd : ∀ i, AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      HandlerJump P (st (i + 8)))
    (htr : ∀ i, TrampolineJump P (st i) → ∃ k', i < k' ∧ B P st k') :
    ∃ k', k < k' ∧ B P st k' := by
  have hs : ci.val < (P.X g).segs.val.length := h.2.1
  have hI : BeamcProofs.CertCheck.SegprodTrace.Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0
      (P.X g).segs.val[ci.val].steps.val (P.W g).arF ((P.W g).C ci) := by
    obtain ⟨_, _, _, _, _, hI, _⟩ := h
    exact hI
  rcases reach_of_tgtPc hg step h notEdge with ⟨i, c, hi, hfi, hc, hp⟩ | ⟨i, hi, hu⟩ | ⟨c, d, hc, tl⟩
  · by_cases hl : ∃ l, c.op = .Label l
    · obtain ⟨l, hl⟩ := hl
      have hne : i ≠ k := by
        rintro rfl
        exact moved c hc hp l hl
      by_cases hin : InStub P st i
      · obtain ⟨k', h1, h2⟩ := later_of_inStub back hin
        exact ⟨k', by omega, h2⟩
      · obtain ⟨e, he, hpe⟩ := cutLabel c l hc hl
        refine ⟨i, by omega, .inl ⟨?_, hin⟩⟩
        unfold AtCut
        rw [hfi]
        exact ⟨hlt, e, he, hp.trans hpe⟩
    · refine next_boundary back hnd ⟨i, hi, .inl ?_⟩
      unfold Produced
      rw [hfi]
      exact ⟨hlt, ci, hs, _, c, hI.lt hc, hc, hp.symm, fun l hl' => hl ⟨l, hl'⟩⟩
  · rcases hu with hu | hh | ht
    · exact next_boundary back hnd ⟨i, hi, .inr (.inr (.inl hu))⟩
    · exact ⟨i + 1, by omega, b_of_handler hh⟩
    · obtain ⟨k', hk', hB⟩ := htr i ht
      exact ⟨k', by omega, hB⟩
  · exact ⟨k + 1, by omega, tail c d hc tl⟩

end BeamcProofs.RouteB.Checker.WalkReach
