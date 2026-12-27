import BeamcProofs.Sim.MachToIsa.X86GcAllocWitness
import BeamcProofs.Top.R10.DynTailStats

/-!
# `RowSem.applyMfa` at a compiled dynamic tail call (`ABI-ROWS-NONDEGENERATE`, x86-64)

The site is the `ApplyMfa` call of `dyn_tail:none/2` (`M:F()`, `Top/R10/DynTailObject.lean`), op 9, where
`DynTailStats.apply_call` has the producer's call. `apply_nondegenerate`: the row's effect, with the object's own export
table, has a successor for two targets, both of arity 0, so the call takes no argument:

* `dyn_tail:module_info/0`: the resolver returns the x-entry 810, function 3's;
* `dyn_tail:none/0`, which the object does not export: it returns 0, `error:undef` pending in `ctx`.

## What it does not show

* Only the row's effect (`RowSem.holds`), not the whole row (`RowSat`): the row may collect, and what a collection keeps
  is not witnessed here.
* No target with an argument, so nothing about the x registers; no admitted builtin; no module or function that is no
  atom.
* The state is chosen; that a run from the boot reaches it is not shown. That beamrt's resolver meets the row is
  `META-RT` / `R-RT-ApplyMfa`, measured by machev-probe (`cutdyn` and its companions).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.R10.DynTailCall

open beamc_core BeamcProofs BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Sim.X86GcAllocWitness (wr)
open BeamcProofs.Sim.X86YieldWitness (CTX SP)
open BeamcProofs.Top.R10.DynTailObject (progD tblD)
open BeamcProofs.Top.R10.DynTailStats (exportD runtimeD missing_none0)

set_option maxRecDepth 100000

/-- The word of atom `n`. -/
def atomW (n : Nat) : BitVec 64 := BitVec.ofNat 64 (encodeAtom n).toNat

/-- The called name: `module_info` (atom 35), or `none` (atom 32). -/
def funAtom : Bool → Nat
  | true => 35
  | false => 32

/-- What the resolver returns: the x-entry of `module_info/0`, or 0. -/
def answer : Bool → BitVec 64
  | true => 810
  | false => 0

/-- The registers at the call: `ctx`, the two atoms and the arity 0 in the row's arguments; SP, the heap top, the
reductions, and what the moves before the call left. -/
def regsB (found : Bool) : Nat → BitVec 64
  | 0 => atomW 31
  | 2 => atomW (funAtom found)
  | 4 => SP
  | 6 => atomW 31
  | 7 => CTX
  | 13 => 0x200000
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The registers after: the answer, and SP, the heap top, the reductions and `ctx` kept. -/
def regsA (found : Bool) : Nat → BitVec 64
  | 0 => answer found
  | 4 => SP
  | 13 => 0x200000
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The memory at the call: the `ctx` words. -/
def memB : Memory := wr (fun _ => 0)
  [(CTX + 0x08, 0x200400), (CTX + 0x10, 0x6000), (CTX + 0x38, 0x1B), (CTX + 0x40, 0x1B), (CTX + 0xe8, 0x880)]

/-- The memory after: a name that was not found leaves `error:undef` in `ctx`. -/
def memA : Bool → Memory
  | true => memB
  | false => wr memB [(CTX + 0x30, 2), (CTX + 0x38, atomW atomUndef), (CTX + 0x40, 0x1B)]

/-- The process: an empty young generation. -/
def procB : Proc Bool where
  ctxAddr := CTX
  youngLo := 0x200000
  off _ := none
  bins _ := none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := false

/-- The state at the call: in `none/2` (function 0), called from outside the image. -/
noncomputable def before (found : Bool) : MachEv.State Bool where
  m := { pc := 9, regs := regsB found, flags := none, mem := memB, env := progD.consts 0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procB

/-- The state after. -/
noncomputable def after (found : Bool) : MachEv.State Bool :=
  { before found with
    m := { pc := 10, regs := regsA found, flags := none, mem := memA found, env := progD.consts 0 } }

/-- The table's own row has this effect. -/
theorem row_sem : ((tblD Bool).row (.rt .ApplyMfa)).sem = .applyMfa .terms exportD := rfl

/-- The names are atoms' words, whatever the heap is. -/
theorem repr_atom {h : HeapView} {n : Nat} (small : n < 2 ^ 32) : FullRepr h (atomW n) (.atom n) :=
  fullRepr_atom small

/-- **`RowSem.applyMfa` has a successor at a compiled `M:F()`**, whether the resolver finds the name or not. -/
theorem apply_holds (found : Bool) :
    RowSem.holds Arch.x86 abiReal progD runtimeD (.applyMfa .terms exportD) (before found) [] false (after found) := by
  have arity : (Arch.x86.arg (before found).m 3).toNat = 0 := by cases found <;> rfl
  refine ⟨.atom 31, .atom (funAtom found), repr_atom (by decide), ?_, ?_⟩
  · have e : Arch.x86.arg (before found).m 2 = atomW (funAtom found) := by cases found <;> rfl
    rw [e]
    exact repr_atom (by cases found <;> decide)
  · show if _ then _ else _
    rw [arity, if_pos (show 0 < abiReal.xMax by decide)]
    have none_ : ¬ (F0Builtin (progD.atomName 31) (progD.atomName (funAtom found)) 0 ∨
        F0ArgBuiltin (progD.atomName 31) (progD.atomName (funAtom found)) 0) := by
      cases found <;> decide +kernel
    refine ⟨fun h => absurd (.inr h) none_, rfl, ?_, ?_⟩
    · cases found <;> decide +kernel
    · rw [if_neg none_]
      cases found with
      | true =>
        have e : exportD 31 (funAtom true) 0 = some 810 := by decide +kernel
        rw [e]
        exact ⟨rfl, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
      | false =>
        obtain ⟨e, -, notFirst⟩ := missing_none0
        have e : exportD 31 (funAtom false) 0 = none := e
        rw [e]
        have cls : ctxWord abiReal (after false) .excClass = 2 := by decide +kernel
        have rsn : ctxWord abiReal (after false) .excReason = atomW atomUndef := by decide +kernel
        refine ⟨rfl, rfl, rfl, ⟨?_, ?_, rfl⟩, notFirst⟩
        · rw [cls]
          rfl
        · rw [rsn]
          exact repr_atom (by decide)

/-- **Each answer occurs** at the object's dynamic apply: the op, a state there and a successor, with an address of the
program's own (function 3's x-entry) or with 0. -/
theorem apply_nondegenerate (found : Bool) :
    ∃ s s', progD.opAt s.func s.m.pc = some (.CallRt .ApplyMfa 1#u32) ∧
      RowSem.holds Arch.x86 abiReal progD runtimeD ((tblD Bool).row (.rt .ApplyMfa)).sem s [] s.proc.world s' ∧
      s'.m.regs Arch.x86.retReg = answer found ∧
      progD.funcAt (s'.m.regs Arch.x86.retReg) = if found then some 3 else none := by
  refine ⟨before found, after found, rfl, ?_, rfl, ?_⟩
  · rw [row_sem]
    exact apply_holds found
  · show progD.funcAt (answer found) = _
    cases found <;> decide +kernel

end BeamcProofs.Top.R10.DynTailCall
