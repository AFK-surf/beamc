import BeamcProofs.Refine.RunsOfBoundaries
import BeamcProofs.RouteB.Checker.MacroBounds

/-!
# The positions of a run that lead into propagation code (`Raising`; UNW-BOUNDARY, LV)

`InProp` says that the run is in propagation code. The jump into it is some ops earlier: a call that raised returned to
the check after it (`CmpRI cret, k; Jcc Eq l`), and the walk's position there is one of a run that goes on. So the
traversal must leave the code out from the check on: `Raising` is `InProp`, or the position is

* at the `CmpRI` of a check that will fail (`AtFail`), or just after it;
* or just after `CallRt Raise`, at the `Jmp` to the code (`AtRaise`).

Outside `Raising` no position is at an unwinding jump (`RaisingRun.unw_of`), so a step of the walk that starts there
asks no premise for it.

`CheckAt` is the check of the call at `q`, as the producer reads it.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.RetSiteOf

open BeamcCore.CertCheck

/-- **The check of the call at `q`, as the producer reads it** (T11, `p_prop`): `CmpRI cret, k` and `Jcc Eq l` after it,
`k` what the call signals an exception by and `l` the propagation block. A `CallInd`'s is its own only where it is the
last one the producer went over (`exc`). -/
structure CheckAt (p0 : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (q : Usize) (l : U32) :
    Prop where
  prop : mach_verify.segprod.prop_block p0 mf l = ok true
  jcc : mf.ops.val[q.val + 2]? = some (.Jcc .Eq l)
  cmp : ∃ (imm : I32) (k : U64), mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm) ∧
    (∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k) ∧
    ∀ p : mach_verify.segprod.Prod, p.ri = p0.ri →
      (∀ r n, mf.ops.val[q.val]? = some (.CallInd r n) → p.last_callind = q) →
      mach_verify.segprod.call_exc_value p mf q k = ok true

end BeamcProofs.RouteB.Checker.RetSiteOf

namespace BeamcProofs.RouteB.Checker.MacroBounds

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt)
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {st : Nat → MachEv.State World}

/-- **The state is at the `CmpRI` of a call's check that fails**: the return register holds what the call signals an
exception by. -/
def AtFail (P : WProg World) (s : MachEv.State World) : Prop :=
  s.outcome = .running ∧ ∃ (q : Usize) (l : U32) (imm : I32),
    (CheckAt (P.W s.func).p0 (P.W s.func).mf q l ∨
      (∃ op, BeamcProofs.CertCheck.SegprodTrace.ResCall op ∧
        (P.W s.func).mf.ops.val[q.val]? = some op ∧
        BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true ∧
        (P.W s.func).mf.ops.val[q.val + 1]? = some (.CmpRI (P.W s.func).p0.ri.cret 0#i32) ∧
        (P.W s.func).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧
        imm = 0#i32)) ∧
    s.m.pc = q.val + 1 ∧ opOf P s = some (.CmpRI (P.W s.func).p0.ri.cret imm) ∧
    s.m.regs P.arch.retReg = imm.bv.signExtend 64

/-- The state is at `CallRt Raise`. -/
def AtRaise (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ sp, opOf P s = some (.CallRt .Raise sp)

/-- **Position `j` is on the way to an unwinding jump**: at the `CmpRI` of a check that fails, at the `Jcc` after it, or
at the `Jmp` after `CallRt Raise`. -/
def Failing (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  AtFail P (st j) ∨ ∃ m, j = m + 1 ∧ (AtFail P (st m) ∨ AtRaise P (st m))

/-- **Position `j` is in propagation code or on the way to the jump into it.** -/
def Raising (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  InProp P st j ∨ Failing P st j

theorem Raising.of_prop {j : Nat} (h : InProp P st j) : Raising P st j := .inl h

theorem not_inProp_of {j : Nat} (h : ¬ Raising P st j) : ¬ InProp P st j := fun hp => h (.inl hp)

/-- **A step from an op that is no `CmpRI` and no `CallRt Raise` lands outside `Raising`** where it lands in no
propagation code and at no check that fails. -/
theorem raising_land {i : Nat} (np : ¬ InProp P st (i + 1)) (nc : ∀ r imm, opOf P (st i) ≠ some (.CmpRI r imm))
    (nr : ∀ sp, opOf P (st i) ≠ some (.CallRt .Raise sp)) (nf : ¬ AtFail P (st (i + 1))) : ¬ Raising P st (i + 1) := by
  rintro (h | h | ⟨m, hm, h⟩)
  · exact np h
  · exact nf h
  · obtain rfl : i = m := by omega
    rcases h with ⟨-, _, _, _, -, -, ho, -⟩ | ⟨sp, ho⟩
    · exact nc _ _ ho
    · exact nr sp ho

/-- An op that calls nothing is no `CallRt Raise`. -/
theorem noRaise_of {s : MachEv.State World} (off : P.tbl.calleeAt P.prog s.func s.m.pc = none) :
    ∀ sp, opOf P s ≠ some (.CallRt .Raise sp) := by
  intro sp h
  have h : P.prog.opAt s.func s.m.pc = some (.CallRt .Raise sp) := h
  simp [MachEv.AbiTable.calleeAt, h] at off

/-- Nothing comes before position `0`: it is in no propagation code. -/
theorem not_inProp_zero (st : Nat → MachEv.State World) : ¬ InProp P st 0 := by
  rintro (⟨i, h, -⟩ | ⟨i, h, -⟩) <;> omega

/-- **Position `0` of a run that starts at a function's first op is outside `Raising`.** -/
theorem not_raising_zero (hz : (st 0).m.pc = 0) : ¬ Raising P st 0 := by
  rintro (h | ⟨-, _, _, _, -, h, -⟩ | ⟨m, h, -⟩)
  · exact not_inProp_zero st h
  · omega
  · omega

/-! ## Returns -/

/-- **A value returned is no failure**: where the run is after a `Ret` or a jump to `beamc_xret` and the return register
represents a value, it is at no check that fails (`RaisingRun.retSafe_of`). -/
def RetSafe {mabi : MachEv.Abi} (P : WProg World) (R : WRun P mabi) : Prop :=
  ∀ i, BeamcProofs.Top.InLen R.T.len (i + 1) →
    (opOf P (R.T.st i) = some .Ret ∨ ∃ r, opOf P (R.T.st i) = some (.TailJmpInd r)) →
    ∀ h v, FullRepr h ((R.T.st (i + 1)).m.regs P.arch.retReg) v → ¬ AtFail P (R.T.st (i + 1))

theorem RetSafe.lands {mabi : MachEv.Abi} {R : WRun P mabi} (H : RetSafe P R) {i : Nat}
    (hin : BeamcProofs.Top.InLen R.T.len (i + 1))
    (hop : opOf P (R.T.st i) = some .Ret ∨ ∃ r, opOf P (R.T.st i) = some (.TailJmpInd r)) {h : HeapView}
    {w : BitVec 64} {v : BeamcProofs.Spec.FullVal} (e : (R.T.st (i + 1)).m.regs P.arch.retReg = w)
    (hv : FullRepr h w v) : ¬ AtFail P (R.T.st (i + 1)) := by
  subst e
  exact H i hin hop h v hv

/-- One returned term is represented by the return register. -/
theorem fullRepr_of_ret {h : HeapView} {w : BitVec 64} {ts : List BeamcCore.Opt.ssa.ValType}
    {vs : List BeamcProofs.Spec.FullVal} (one : ts = [.Term]) (hv : RetRepr h w ts vs) : ∃ v, FullRepr h w v := by
  subst one
  unfold RetRepr at hv
  cases hv with
  | cons h _ => exact ⟨_, h⟩

end BeamcProofs.RouteB.Checker.MacroBounds
