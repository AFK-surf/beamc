import BeamcProofs.Sim.MachEv
import BeamcProofs.Opt.FullPassSound.Trace

/-!
# Which machine steps emit, and where a running state ends (MACRO-FACTS 2 and 4; LV)

* `emit_callee`: a step that emits an external event is a runtime call to none of the entries whose
  row has no external event (`QuietCallee`: a yield, an allocation, a raise, a stack growth, a term
  comparison, a closure's allocation), so a cold stub's runtime call emits nothing;
* `ends_running`: a running state that ends is at a runtime call (a pending exit leaves there), so
  the ops of a resolver's call end nothing.
-/

namespace BeamcProofs.RouteB.Checker.MacroEmit

open BeamcProofs.Spec (Runtime Trace Final)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W}

/-- The entries whose row has no external event. -/
def QuietCallee (c : Callee) : Prop :=
  c = .rt .Yield ∨ c = .rt .GcAlloc ∨ c = .rt .Raise ∨ c = .grow ∨ c = .rt .BifCmp ∨
    c = .rt .MakeFun

/-- A quiet entry's row emits nothing external. -/
theorem quiet_row {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {c : Callee} {s s' : State W} {tr : Trace}
    (q : QuietCallee c)
    (h : RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
      ((abiTable (W := W) arch thunkOf unpack exportOf).row c) s tr s') :
    eraseInternalEvents tr = [] := by
  unfold RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hh, -⟩ := h
  have key : tr = [.evYield] ∨ tr = [] := by
    rcases q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl hh.1
    all_goals exact .inr hh.1
  rcases key with rfl | rfl <;> rfl

/-- **Only a runtime call emits, and no quiet one.** -/
theorem emit_callee {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : State W} {tr : Trace}
    (h : MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime s tr s')
    (ne : eraseInternalEvents tr ≠ []) :
    ∃ c, (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func s.m.pc = some c ∧
      ¬ QuietCallee c := by
  cases h with
  | rtCall _ hc _ hrow => exact ⟨_, hc, fun q => ne (quiet_row q hrow)⟩
  | _ => exact absurd rfl ne

/-- **A running state that ends is at a runtime call.** -/
theorem ends_running {tbl : AbiTable W} {s : State W} {output : Trace} {final : Final}
    (hr : s.outcome = .running) (h : Ends arch abi prog tbl s output final) :
    ∃ c, tbl.calleeAt prog s.func s.m.pc = some c := by
  cases h <;> first
    | exact ⟨_, by assumption⟩
    | (exfalso; simp_all)

end BeamcProofs.RouteB.Checker.MacroEmit
