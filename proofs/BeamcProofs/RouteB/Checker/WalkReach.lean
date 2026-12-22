import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.WalkStateAt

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
    ca.pA.steps.val.length = ca.pB.steps.val.length →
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
    rcases step k ca _ hf hp hr np with ⟨hf', hp'⟩ | hu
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

end BeamcProofs.RouteB.Checker.WalkReach
