import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.WalkStateAt
import BeamcProofs.RouteB.Checker.MidStateJcc

/-!
# A run comes to the walk's current call (MACRO-FACTS' `toCall`; LV)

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

/-- **One absorbed op's step** along the run `st` in function `g`. -/
def AbsorbedStep (P : WProg World) (st : Nat → MachEv.State World) (g : Nat) : Prop :=
  ∀ i (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (q : Usize), (st i).func = g →
    (st i).m.pc = ca.pos.val → ca.r = .Ok (.Goto q) →
    ca.pA.steps.val.length = ca.pB.steps.val.length → LP (P.W g).mf ca.pB.label_pos →
    ((st (i + 1)).func = g ∧ (st (i + 1)).m.pc = q.val) ∨ UnwindJump P (st i)

/-- **Over the absorbed ops the run comes to where they lead**, or to an unwinding jump. -/
theorem reach_call {st : Nat → MachEv.State World} {g : Nat} (step : AbsorbedStep P st g)
    {x y : Nat × I64} (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms x y) :
    ∀ k, (st k).func = g → (st k).m.pc = x.1 →
      (∃ i, k ≤ i ∧ (st i).func = g ∧ (st i).m.pc = y.1) ∨ ∃ i, k ≤ i ∧ UnwindJump P (st i) := by
  induction a with
  | refl x => exact fun k hf hp => .inl ⟨k, Nat.le_refl k, hf, hp⟩
  | goto ca hx hr np lp rest ih =>
    intro k hf hp
    subst hx
    rcases step k ca _ hf hp hr np lp with ⟨hf', hp'⟩ | hu
    · rcases ih (k + 1) hf' hp' with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact .inl ⟨i, by omega, h⟩
      · exact .inr ⟨i, by omega, h⟩
    · exact .inr ⟨k, Nat.le_refl k, hu⟩

/-- **From the walk's position the run comes to the call of the current step** (at a cut `Label`,
where another segment starts, if that is what the step's call is), or to an unwinding jump. -/
theorem reach_of_tgtPc {st : Nat → MachEv.State World} {g : Nat} (hg : (P.X g).func = g)
    (step : AbsorbedStep P st g) {pin : EntryPin} {ci : Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {k : Nat}
    (h : TgtPc (P.X g) (P.W g) pin ci (st k) y) :
    (∃ i c, k ≤ i ∧ (st i).func = g ∧ (P.W g).C ci y.2.2.1.step.val = some c ∧
        (st i).m.pc = c.pos.val) ∨ ∃ i, k ≤ i ∧ UnwindJump P (st i) := by
  obtain ⟨hf, -, c, d, -, -, hc, ha, -⟩ := h
  rcases reach_call step ha k (hf.trans hg) rfl with ⟨i, hi, hfi, hp⟩ | h
  · exact .inl ⟨i, c, hi, hfi, hc, hp⟩
  · exact .inr h

/-- **`AbsorbedStep` of a followed run**: `Label` and `Jmp` go where the producer goes on; a folded
check goes on when it is not taken and is an unwinding jump when it is. `classify`: these are the
ops a run meets absorbed (a resolver's own ops are absorbed too, but the run is then inside its
call); `folded`: no segment pushed a step at a folded check. -/
theorem absorbedStep_of {mabi : MachEv.Abi} {s0 : MachEv.State World}
    {τ : BeamcProofs.Top.Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P mabi) s0} {g : Nat}
    (hinf : τ.len = none) (hfn : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (below : LabelsBelow (P.W g).mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val)
    (classify : ∀ i (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (q : Usize),
      (τ.st i).func = g → (τ.st i).m.pc = ca.pos.val → ca.r = .Ok (.Goto q) →
      ca.pA.steps.val.length = ca.pB.steps.val.length →
      (∃ l, ca.op = .Label l) ∨ (∃ l, ca.op = .Jmp l) ∨ ∃ c l, ca.op = .Jcc c l)
    (folded : ∀ i (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (q : Usize) c l,
      (τ.st i).func = g → (τ.st i).m.pc = ca.pos.val → ca.r = .Ok (.Goto q) →
      ca.pA.steps.val.length = ca.pB.steps.val.length → ca.op = .Jcc c l → ¬ Produced P (τ.st i)) :
    AbsorbedStep P τ.st g := by
  intro i ca q hf hp hr np lp
  have hst := τ.step i (by rw [hinf]; intro n hn; cases hn)
  have hfn' : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hf]; exact hfn
  have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some ca.op := call_opAt ca hfn' hp
  rcases classify i ca q hf hp hr np with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨c, l, hl⟩
  · obtain ⟨-, e, -⟩ := absorb_label_step ca hr hl hst hop hp
    left
    rw [e]
    exact ⟨hf, rfl⟩
  · obtain ⟨-, e, -⟩ := absorb_jmp_step ca hr hl (labelPosOK_of_lp lp below l) uniq hfn' hst hop
    left
    rw [e]
    exact ⟨hf, rfl⟩
  · obtain ⟨hq, -, hc⟩ := MidState.absorbed_jcc ca hr np hl
    subst hc
    rw [hl] at hop
    cases hcond : (τ.st i).m.condition .Eq with
    | none =>
      exfalso
      cases hst with
      | localOp _ hops h _ =>
        simp only [MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
        cases h <;> simp_all
      | rtCall _ hc => simp [MachEv.AbiTable.calleeAt, hop] at hc
      | _ => simp_all
    | some b =>
      cases b with
      | false =>
        obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hop hcond hst
        left
        rw [e]
        exact ⟨hf, by simp [MState.adv, hp, hq]⟩
      | true =>
        exact .inr (.inl ⟨l, hop, folded i ca q _ l hf hp hr np hl, hcond⟩)

end BeamcProofs.RouteB.Checker.WalkReach
