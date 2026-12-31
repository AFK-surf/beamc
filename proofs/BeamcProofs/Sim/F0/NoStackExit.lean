import BeamcProofs.Sim.MachEv
import BeamcProofs.Top.F0.RunData

/-!
# F0 has no stack-reservation exit

`MachEv.StackExit` holds only at a `GrowStack` op (`Sim/MachEv.lean`, R-GROW). A program none of
whose functions contains a `GrowStack` never reaches it (`stackExit_absent`), so its permitted
middle terminals (`MidStop` of the second hop, `Sim/F0/Hop.lean`) are the instance-level
fail-stops `MachEv.Halts` and the kill `MachEv.Killed` (none with no exit pending, `killed_absent`).

The F0 sample's selected functions (`stF0.mach`, `Top/F0/RunData.lean`) contain no `GrowStack`:
function 0 is a leaf without a frame, functions 1 and 2 have an 8-byte frame within the stack
guard, so the selection elides the stack probe (`f0_noGrowStack`). For a `MachEv` program whose
functions are `stF0.mach`'s ops (`f0Funcs`), `StackExit` is empty (`f0_stackExit_absent`): the top
level needs no slot for it on F0.
-/

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec
open BeamcProofs.Top.F0.RunData

/-- `op` is a `GrowStack`. -/
def isGrowStack : mach.MachOp → Bool
  | .GrowStack _ => true
  | _ => false

/-- No function of `prog` contains a `GrowStack`. -/
def NoGrowStack (prog : MachEv.Prog) : Prop :=
  ∀ (f : Nat) (ops : List mach.MachOp), prog.funcs[f]? = some ops → ∀ op ∈ ops,
    isGrowStack op = false

/-- **No `GrowStack`, no stack-reservation exit.** -/
theorem stackExit_absent {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable W} (noGrow : NoGrowStack prog) {s : MachEv.State W} {trace : Trace} :
    ¬ MachEv.StackExit arch abi prog tbl s trace := by
  rintro ⟨-, -, -, ⟨frame, at_, -⟩, -⟩
  unfold MachEv.Prog.opAt at at_
  cases hops : prog.funcs[s.func]? with
  | none => simp [hops] at at_
  | some ops =>
    simp only [hops, Option.bind_eq_bind, Option.bind_some] at at_
    have := noGrow s.func ops hops _ (List.mem_of_getElem? at_)
    simp [isGrowStack] at this

/-- The ops of F0's selected functions, in function order. -/
def f0Funcs : List (List mach.MachOp) :=
  stF0.mach.functions.val.map (·.ops.val)

/-- F0's selected functions contain no `GrowStack` (no stack probe: every frame is within the
guard). -/
theorem f0_noGrowStack_all :
    (f0Funcs.all fun ops => ops.all fun op => !isGrowStack op) = true := by
  decide

theorem f0_noGrowStack {prog : MachEv.Prog} (funcs : prog.funcs = f0Funcs) : NoGrowStack prog := by
  unfold NoGrowStack
  intro f ops hops op mem
  rw [funcs] at hops
  have all := f0_noGrowStack_all
  rw [List.all_eq_true] at all
  have hops' := all ops (List.mem_of_getElem? hops)
  rw [List.all_eq_true] at hops'
  simpa using hops' op mem

/-- **F0 has no `StackExit`.** -/
theorem f0_stackExit_absent {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} (funcs : prog.funcs = f0Funcs)
    {s : MachEv.State W} {trace : Trace} : ¬ MachEv.StackExit arch abi prog tbl s trace :=
  stackExit_absent (f0_noGrowStack funcs)

/-- No state with no pending exit is `MachEv.Killed`. -/
theorem killed_absent {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} {s : MachEv.State W} {trace : Trace}
    (noExit : s.proc.pendingExit = none) : ¬ MachEv.Killed arch abi prog tbl s trace := by
  rintro ⟨-, r, hr, -⟩
  rw [noExit] at hr; cases hr

end BeamcProofs.Sim.F0
