import BeamcProofs.Sim.MachToIsa.X86GcAllocWitness
import BeamcProofs.Top.R10.SaveSlotObject

/-!
# `RowSem.termCmp` at a compiled `BifCmp` call (`ABI-ROWS-NONDEGENERATE`, `CUT-WITNESS`, x86-64)

The site is the one `BifCmp` call of the save-slot object (`Top/R10/SaveSlotObject.lean`): op 60 of `k/2`, whose first
clause is `k(A, B) when A =:= B`, called from `g/2`, called from `f/2`. The two operands are pointers to two bignums of
one limb each, in different words of the young generation: the words differ, their tags are equal and they are no
immediates, so the compiled test before the call (ops 8, 12 and 15) cannot decide them (`undecided`).

`termCmp_rowSat`: at that call the table's own row for `BifCmp` has a successor, once with equal operands (the result
word is 0) and once with different ones (1). So `RowSem.termCmp`, both ways of its `=:=` half, and the whole `RowSat`
around it can be met at a call the compiler makes.

## What it does not show

* The runtime is made up: `bigCmp` compares the two header words and the two limbs, which is right on the operands
  here. That beamrt's comparison meets the row is `META-RT` / `R-RT-BifCmp`, measured by machev-probe.
* The call writes no memory and fetches nothing (the thunk's fast path; its slow path also stores the synchronised
  `ctx` fields, which the row allows).
* Only the `=:=` half of the row (`exact = 1`). The other half, the order (`exact = 0`, a `<` or `>=`), which the
  certified build calls too, has no instance at a compiled call yet. The operands are integers; no term with components
  and no atom is compared.
* The state is chosen; that a run from the boot reaches it is not shown.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.R10.SaveSlotCmp

open beamc_core BeamcProofs BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Sim.X86YieldWitness (CTX SP)
open BeamcProofs.Sim.X86GcAllocWitness (wr)
open BeamcProofs.Top.LoadsImageWitness (runtimeF0)
open BeamcProofs.Top.R10.SaveSlotObject (objS progS tblS)

set_option maxRecDepth 100000

/-! ## The runtime's comparison -/

/-- The words at `a` and `b`, pointers to one-limb bignums, hold the same bignum: 0, else 1. -/
def bigCmp (_exact : BitVec 64) (M : Memory) (a b : BitVec 64) : BitVec 64 :=
  if M.read64 (a - 2) = M.read64 (b - 2) ∧ M.read64 (a + 6) = M.read64 (b + 6) then 0 else 1

/-- `runtimeF0` with that comparison. -/
noncomputable def runtimeC : Runtime Unit := { runtimeF0 with termCmpWord := bigCmp }

/-! ## The state at the call -/

/-- The second operand's limb: equal to the first's, or one more. -/
def limb (same : Bool) : BitVec 64 := if same then 0x1000000000000000 else 0x1000000000000001

/-- The second operand. -/
def valB (same : Bool) : Int := if same then 2 ^ 60 else 2 ^ 60 + 1

/-- The operands' words. -/
def wordA : BitVec 64 := 0x200002
def wordB : BitVec 64 := 0x200012

/-- The memory: the two bignums (header, limb), the `ctx` words and `k/2`'s two spilled operands. The row reads nothing
of the callers' frames, which are left zero. -/
def memC (same : Bool) : Memory := wr (fun _ => 0)
  [(0x200000, 0x48), (0x200008, 0x1000000000000000), (0x200010, 0x48), (0x200018, limb same),
    (CTX + 0x08, 0x200400), (CTX + 0x10, 0x6000), (CTX + 0x38, 0x1B), (CTX + 0x40, 0x1B), (CTX + 0xe8, 0x880),
    (SP, wordA), (SP + 8, wordB)]

/-- The registers at the call: the row's arguments `ctx`, `A`, `B`, `exact = 1` in `rdi`, `rsi`, `rdx`, `rcx`; SP, the
heap top, the reductions; `B`, `g/2`'s value across the call, in `rbx`. -/
def regsC : Nat → BitVec 64
  | 0 => wordA
  | 1 => 1
  | 2 => wordB
  | 3 => wordB
  | 4 => SP
  | 6 => wordA
  | 7 => CTX
  | 13 => 0x200020
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The process: the two bignums are its young generation. -/
def procC : Proc Unit where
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
  world := ()

/-- The state at the call: in `k/2` (function 2), called from op 14 of `g/2`, called from op 15 of `f/2`. -/
noncomputable def before (same : Bool) : MachEv.State Unit where
  m := { pc := 60, regs := regsC, flags := none, mem := memC same, env := progS.consts 2 }
  func := 2
  frames := [⟨1, 15, SP + 24⟩, ⟨0, 16, SP + 56⟩]
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procC

/-- The registers after: the comparison's word, and every register the row does not keep cleared. -/
def regsD (same : Bool) : Nat → BitVec 64
  | 0 => if same then 0 else 1
  | 3 => wordB
  | 4 => SP
  | 13 => 0x200020
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The state after. -/
noncomputable def after (same : Bool) : MachEv.State Unit :=
  { before same with m := { pc := 61, regs := regsD same, flags := none, mem := memC same, env := progS.consts 2 } }

/-- The call, and what the ops before it test: the words differ, have one tag and are no immediates. -/
theorem undecided (same : Bool) :
    progS.opAt (before same).func (before same).m.pc = some (.CallRt .BifCmp 1#u32) ∧
      wordA ≠ wordB ∧ (wordB ^^^ wordA) &&& 3 = 0 ∧ wordA &&& 3 ≠ 3 := by
  have op : progS.opAt 2 60 = some (.CallRt .BifCmp 1#u32) := rfl
  exact ⟨op, by decide, by decide, by decide⟩

/-! ## The operands -/

/-- A one-limb bignum `n` at `p`. -/
theorem big_repr {h : HeapView} {p : Nat} {n : Int} {l : UInt64} (al : p % 8 = 0) (lt : p < 2 ^ 64)
    (big : ¬ IsFixnum n) (pos : ¬ n < 0) (val : l.toNat = n.natAbs)
    (h1 : h.stable p = some 0x48) (h2 : h.stable (p + 8) = some l)
    {w : BitVec 64} (hw : wordU w = UInt64.ofNat (p + 2)) : FullRepr h w (.int n) := by
  refine .of_legacy ⟨.int n, ?_, rfl⟩
  rw [hw]
  refine .bignum (limbs := [l]) al lt big (by simp) ?_ (.cons h2 .nil) (by simpa [limbsVal] using val)
  rw [h1, if_neg pos]
  show some 0x48 = some (makeHeader hdrBignumPos 1)
  decide

theorem repr_A (same : Bool) : FullRepr (heapView Arch.x86 progS (before same)) wordA (.int (2 ^ 60)) :=
  big_repr (p := 0x200000) (l := 0x1000000000000000) (by decide) (by decide)
    (by unfold IsFixnum fixMin fixMax; omega) (by decide) (by decide)
    (by cases same <;> decide +kernel) (by cases same <;> decide +kernel) (by decide)

theorem repr_B (same : Bool) : FullRepr (heapView Arch.x86 progS (before same)) wordB (.int (valB same)) := by
  cases same
  · exact big_repr (p := 0x200010) (l := 0x1000000000000001) (by decide) (by decide)
      (by unfold IsFixnum fixMin fixMax valB; simp) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide)
  · exact big_repr (p := 0x200010) (l := 0x1000000000000000) (by decide) (by decide)
      (by unfold IsFixnum fixMin fixMax valB; simp) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide)

/-- The operands are the same term exactly when the case says so. -/
theorem exact_AB (same : Bool) : (FullVal.int (2 ^ 60)).exactEq (.int (valB same)) = same := by
  have e : (FullVal.int (2 ^ 60)).exactEq (.int (valB same)) = ((2 ^ 60 : Int) == valB same) := by
    simp [FullVal.exactEq]
  rw [e]
  cases same <;> decide

/-! ## The row -/

/-- The table's own row of `CallRt BifCmp`. -/
def rowC : AbiRow :=
  { osBodyRow false false [] (fun _ => 0) .termCmp with regsKept := [Arch.x86.heapReg, Arch.x86.redsReg] }

theorem rowC_table : (tblS Unit).row (.rt .BifCmp) = rowC := rfl

/-- **`RowSem.termCmp` has a successor at a compiled `BifCmp` call**, with equal and with different operands. -/
theorem termCmp_holds (same : Bool) :
    RowSem.holds Arch.x86 abiReal progS runtimeC .termCmp (before same) [] () (after same) := by
  refine ⟨rfl, rfl, by cases same <;> decide +kernel, .int (2 ^ 60), .int (valB same), repr_A same, repr_B same,
    fun h => absurd h (by cases same <;> decide +kernel), fun _ => ?_⟩
  rw [exact_AB]
  cases same <;> decide

/-- The registers the row keeps, and the callee-saved ones. -/
theorem kept_C (same : Bool) : ∀ r ∈ [3, 5, 12, 13, 14], (after same).m.regs r = (before same).m.regs r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The whole row holds there**: `RowSat` of the table's row for `BifCmp`, at the call the compiler makes in `k/2`
(`undecided`), with the result word 0 for equal operands and 1 for different ones. -/
theorem termCmp_rowSat (same : Bool) :
    let row := (tblS Unit).row (.rt .BifCmp)
    progS.opAt (before same).func (before same).m.pc = some (.CallRt .BifCmp 1#u32) ∧
      RowSat Arch.x86 abiReal progS runtimeC (tblS Unit).signals row (before same) [] (after same) ∧
      (after same).m.regs Arch.x86.retReg = (if same then 0 else 1) := by
  intro row
  refine ⟨(undecided same).1, ?_, by cases same <;> rfl⟩
  show RowSat Arch.x86 abiReal progS runtimeC (tblS Unit).signals rowC (before same) [] (after same)
  have regs : ∀ r ∈ rowC.regsKept, (after same).m.regs r = (before same).m.regs r := fun r hr =>
    kept_C same r (List.mem_append_right [3, 5, 12] hr)
  have csrs : ∀ r ∈ Arch.x86.csrs, (after same).m.regs r = (before same).m.regs r := fun r hr =>
    kept_C same r (List.mem_append_left [13, 14] hr)
  have view : heapView Arch.x86 progS (after same) = heapView Arch.x86 progS (before same) := rfl
  unfold RowSat
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, regs, fun _ _ _ => .inl rfl,
    fun _ _ _ _ => .inr (.inl rfl), ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg (show ¬ rowC.collects = true from Bool.false_ne_true)]
    refine ⟨csrs, rfl, fun _ => ?_, rfl, rfl, fun _ => rfl, fun _ => ?_⟩
    · unfold ReprKept
      rw [view]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · rw [view]
      exact HeapView.Le.refl _
  · refine ⟨(), termCmp_holds same, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, fun h => h, fun _ h => h, fun _ h => h,
      fun _ _ _ _ => .inl rfl, fun h => h.1, fun h => h, fun h => h⟩
    rw [if_pos (show rowC.mayExhaust = true ∧ rowC.sem.ownsMailbox = false from ⟨rfl, rfl⟩)]
    exact ⟨[], none, Spec.Runtime.Fetches.done _, .nil, le_refl _, rfl, rfl⟩

/-- **Both answers occur**: equal operands give 0, different ones 1, and each pair is what the two words represent. -/
theorem termCmp_nondegenerate :
    (∃ s s', RowSem.holds Arch.x86 abiReal progS runtimeC .termCmp s [] () s' ∧ s'.m.regs Arch.x86.retReg = 0) ∧
      ∃ s s', RowSem.holds Arch.x86 abiReal progS runtimeC .termCmp s [] () s' ∧ s'.m.regs Arch.x86.retReg = 1 :=
  ⟨⟨_, _, termCmp_holds true, rfl⟩, ⟨_, _, termCmp_holds false, rfl⟩⟩

end BeamcProofs.Top.R10.SaveSlotCmp
