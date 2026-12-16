import BeamcProofs.RouteB.E2.Glue
import BeamcProofs.Sim.FullReprFacts

/-!
# Rule 6: the machine call and the src `CallBif` agree (P1)

A paired BIF barrier (`pair_barrier`: same BIF key `[m, f]`, each argument word represents the src
operand, `ArgsDenote`) is one call of the runtime's single BIF door on both sides: the machine's
`RowSem.bifDirect` row asks `runtime.bifStep` on the process world with the values its argument
registers represent; the src `CallBif` asks `runtime.callBif` (= `bifStep` on the process's world)
with the src operand values. A word represents one value (`FullRepr.functional`), so the values are
the same, and so are the outcome, the trace and the world after.

`barrier_result_agree` gives exactly that: the src `callBif` on the src process (whose world is the
machine's) has the machine's outcome and trace, and its world is the row's own world, which
`RowSat` relates to the machine's world after the call (equal, or followed by signal arrival); on `returned v` the return register represents `v`
after the call (rule 6 binds the paired result node `Val(dst)` to it); on `raised e` the return
register holds `THE_NON_VALUE` and the exception words are `e` (the exception edge, rule 10, LV).
-/

namespace BeamcProofs.RouteB.Checker.Rule6

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace BifOutcome Process FullVal)

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **A word list represents at most one value list** (`FullRepr.functional`, pointwise). -/
theorem argsRepr_functional {h : HeapView} {ws : List (BitVec 64)} {xs ys : List FullVal}
    (hx : ArgsRepr h ws xs) (hy : ArgsRepr h ws ys) : xs = ys := by
  induction ws generalizing xs ys with
  | nil => cases hx; cases hy; rfl
  | cons w ws ih =>
    cases hx with
    | cons r rs =>
      cases hy with
      | cons r' rs' => rw [FullRepr.functional r r', ih rs rs']

/-- **Rule 6, the call itself.** At a `bifDirect` row whose key names `(m, f, |args|)` and whose
argument registers represent the src operand values `args`, the src `callBif` on any process
whose world is the machine's has the machine call's outcome and trace, and its world `w₁` is the
row's own world: the machine's world after the call is `w₁` (a row that cannot exhaust) or `w₁`
followed by signal arrival (`signals`, `RowSat`'s last clause, carried over verbatim). -/
theorem barrier_result_agree {runtime : Runtime W} {sig} {row : AbiRow} {s s' : State W}
    {tr : Trace} (h : RowSat arch abi prog runtime sig row s tr s') (sem : row.sem = .bifDirect)
    {P : Process W} (world : P.world = s.proc.world) {m f : Nat} {args : List FullVal}
    (key : prog.bifOfKey (arch.arg s.m 1).toNat = some (m, f, args.length))
    (rep : ArgsRepr (heapView arch prog s)
      ((List.range args.length).map (fun i => arch.arg s.m (2 + i))) args) :
    ∃ outcome w₁, runtime.callBif P (prog.modAtom s.func) m f args = (outcome, { P with world := w₁ }, tr) ∧
      (match outcome with
      | .returned v => FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v
      | .raised e => s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e) ∧
      (if row.mayExhaust then
        ∃ msgs exit, sig w₁ msgs exit s'.proc.world ∧
          ArgsRepr (heapView arch prog s') (s'.proc.mailbox.drop s.proc.mailbox.length) msgs ∧
          s.proc.mailbox.length ≤ s'.proc.mailbox.length ∧
          s'.proc.pendingExit = (s.proc.pendingExit.orElse fun _ => exit)
      else
        s'.proc.world = w₁ ∧ s'.proc.mailbox = s.proc.mailbox ∧
          s'.proc.pendingExit = s.proc.pendingExit) := by
  unfold RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hsem, hsig, -⟩ := h
  rw [sem] at hsem
  obtain ⟨m', f', n, vals, outcome, hk, -, -, hargs, hstep, hout⟩ := hsem
  rw [key] at hk
  obtain ⟨rfl, rfl, hn⟩ : m = m' ∧ f = f' ∧ args.length = n := by
    cases hk; exact ⟨rfl, rfl, rfl⟩
  subst hn
  obtain rfl : vals = args := argsRepr_functional hargs rep
  refine ⟨outcome, w₁, ?_, hout, hsig⟩
  rw [← world] at hstep
  exact Runtime.callBif_of_bifStep hstep

/-- **Rule 6, the raised outcome (U1, P2's `u1raised`).** At a paired BIF row whose return
register holds `THE_NON_VALUE` after the call (what the walk's justified
`SetCC(Eq, result, THE_NON_VALUE)` says through the coherent valuation, the barrier result node
being the return register's word), the src `callBif` raised, with the machine call's trace: a
returned value would be represented by `THE_NON_VALUE`, which represents nothing. -/
theorem barrier_raised_of_nonValue {runtime : Runtime W} {sig} {row : AbiRow} {s s' : State W}
    {tr : Trace} (h : RowSat arch abi prog runtime sig row s tr s') (sem : row.sem = .bifDirect)
    {P : Process W} (world : P.world = s.proc.world) {m f : Nat} {args : List FullVal}
    (key : prog.bifOfKey (arch.arg s.m 1).toNat = some (m, f, args.length))
    (rep : ArgsRepr (heapView arch prog s)
      ((List.range args.length).map (fun i => arch.arg s.m (2 + i))) args)
    (nv : s'.m.regs arch.retReg = theNonValue) :
    ∃ e w₁, runtime.callBif P (prog.modAtom s.func) m f args =
      (.raised e, { P with world := w₁ }, tr) := by
  obtain ⟨outcome, w₁, hcb, hout, -⟩ := barrier_result_agree h sem world key rep
  cases outcome with
  | returned v =>
    dsimp only at hout
    rw [nv] at hout
    exact absurd hout FullRepr.not_theNonValue
  | raised e => exact ⟨e, w₁, hcb⟩

end BeamcProofs.RouteB.Checker.Rule6
