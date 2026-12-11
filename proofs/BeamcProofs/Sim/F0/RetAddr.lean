/-
# F0: return addresses of the F0 run (`Prog.retAddr`)

`Prog.retAddr f k` is the code address of op `k` of function `f` (`MachEv.lean`, the `Prog`
docstring); a call at op `k` returns to `retAddr f (k + 1)` (`MachEv.lean`, `CallPost`). For the F0
run it is read from the encoder's grouping of each function's ops into steps (`stepsF0` /
`stepsF0A64`, `Top/F0/RunData*.lean`) and the functions' text offsets (`funcOffsetsF0` /
`funcOffsetsF0A64`): the address of op `k` is its function's offset plus the `off` of the step that
contains `k` (`retAddrOf`); an op outside every step (none on F0, `stepsCover_*`) gets `0`.

**What is checked where.** `f0-rundata.sh --check` checks the steps' `first` / `count` against the
Lean-computed selection and the x86-64 function offsets against the certified build, but not `off`
(producer bookkeeping, see `RunData.lean`'s header), nor any AArch64 offset. So the addresses here
are the encoder's claims; the real bytes at them are checked by Front B's `decide` on `imgF0`
(#1158), scoreboard row `F0-RETADDR-BYTES`. That row covers x86-64 only: `retAddrA64` (AArch64
function offsets and `off`, neither checked against a build) is not counted there and stays
unchecked until an AArch64 image is in `RunData`.

Proved here by `decide` on the data, for both targets:
* `callsEndSteps_*`: every call (`CallFunc`, `CallRt`) is the last op of its step and the next op
  starts the next step, so `retAddrOf f (k + 1)` is the address right after the call's step;
* `stepsCover_*`: every op of every function lies in exactly one step;
* `retAddrInjective_*`: the addresses of the step-starting ops of non-empty steps are pairwise
  distinct across the whole program. (A step of zero bytes, a `Label`, has the address of the
  step after it, so injectivity holds only for non-empty steps.)
* `retAddrBound_*`: every address of a function that has a successor lies before the
  successor's offset. The last function's length is not in `RunData` (the text and the function
  lengths come with `CompiledData`, #1145), so its addresses are bounded only there.
-/
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.F0.RunDataA64

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.RetAddr

open BeamcProofs.Top.F0.RunData

abbrev Step := BeamcCore.Verify.encode.verify.Step

/-- The step containing op `k`. -/
def stepOf (ss : List Step) (k : Nat) : Option Step :=
  ss.find? fun s => decide (s.first.val ≤ k ∧ k < s.first.val + s.count.val)

/-- The code address of op `k` of function `f`: the function's text offset plus the `off` of the
step containing `k` (`0` outside every step). -/
def retAddrOf (offs : List Nat) (steps : List (List Step)) (f k : Nat) : BitVec 64 :=
  match offs[f]?, steps[f]? with
  | some base, some ss =>
    match stepOf ss k with
    | some s => BitVec.ofNat 64 (base + s.off.val)
    | none => 0
  | _, _ => 0

/-- Every op of `ops` lies in exactly one step of `ss`. -/
def covers (ops : List beamc_core.mach.MachOp) (ss : List Step) : Bool :=
  (List.range ops.length).all fun k =>
    (ss.filter fun s => decide (s.first.val ≤ k ∧ k < s.first.val + s.count.val)).length == 1

/-- Every call of `ops` is the last op of its step, and the op after it starts a step. -/
def callsEnd (ops : List beamc_core.mach.MachOp) (ss : List Step) : Bool :=
  (List.range ops.length).all fun k =>
    match ops[k]? with
    | some (.CallFunc _ _) | some (.CallRt _ _) =>
      (match stepOf ss k with
        | some s => s.first.val + s.count.val == k + 1
        | none => false) &&
      ss.any fun s => s.first.val == k + 1
    | _ => true

/-- The program-wide addresses of the first ops of the non-empty steps (a step is empty when the
next step has the same `off`). -/
def startAddrs (offs : List Nat) (steps : List (List Step)) : List Nat :=
  (List.range steps.length).flatMap fun f =>
    match offs[f]?, steps[f]? with
    | some base, some ss =>
      (List.range ss.length).filterMap fun i =>
        match ss[i]?, ss[i + 1]? with
        | some s, some s' => if s.off.val == s'.off.val then none else some (base + s.off.val)
        | some s, none => some (base + s.off.val)
        | _, _ => none
    | _, _ => []

/-- Every step of a function with a successor starts before the successor's offset. -/
def bounded (offs : List Nat) (steps : List (List Step)) : Bool :=
  (List.range steps.length).all fun f =>
    match offs[f]?, steps[f]?, offs[f + 1]? with
    | some base, some ss, some next => ss.all fun s => decide (base + s.off.val < next)
    | _, _, _ => true

/-! ## x86-64 -/

abbrev stepsX86 : List (List Step) := stepsF0.val.map (·.val)
abbrev opsX86 : List (List beamc_core.mach.MachOp) := stF0.mach.functions.val.map (·.ops.val)

/-- The address of op `k` of function `f` in the x86-64 text. -/
def retAddrX86 (f k : Nat) : BitVec 64 := retAddrOf funcOffsetsF0 stepsX86 f k

theorem stepsCover_x86 :
    (List.zip opsX86 stepsX86).all (fun p => covers p.1 p.2) = true ∧ opsX86.length = stepsX86.length := by
  decide

theorem callsEndSteps_x86 : (List.zip opsX86 stepsX86).all (fun p => callsEnd p.1 p.2) = true := by
  decide

theorem retAddrInjective_x86 : (startAddrs funcOffsetsF0 stepsX86).Nodup := by
  decide

theorem retAddrBound_x86 : bounded funcOffsetsF0 stepsX86 = true := by
  decide

/-! ## AArch64 -/

abbrev stepsA64 : List (List Step) := stepsF0A64.val.map (·.val)
abbrev opsA64 : List (List beamc_core.mach.MachOp) := stF0A64.mach.functions.val.map (·.ops.val)

/-- The address of op `k` of function `f` in the AArch64 text. -/
def retAddrA64 (f k : Nat) : BitVec 64 := retAddrOf funcOffsetsF0A64 stepsA64 f k

theorem stepsCover_a64 :
    (List.zip opsA64 stepsA64).all (fun p => covers p.1 p.2) = true ∧ opsA64.length = stepsA64.length := by
  decide

theorem callsEndSteps_a64 : (List.zip opsA64 stepsA64).all (fun p => callsEnd p.1 p.2) = true := by
  decide

theorem retAddrInjective_a64 : (startAddrs funcOffsetsF0A64 stepsA64).Nodup := by
  decide

theorem retAddrBound_a64 : bounded funcOffsetsF0A64 stepsA64 = true := by
  decide

end BeamcProofs.Sim.F0.RetAddr
