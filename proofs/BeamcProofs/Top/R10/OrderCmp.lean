import BeamcProofs.Sim.MachToIsa.X86GcAllocWitness
import BeamcProofs.Top.R10.OrderObject

/-!
# `RowSem.termCmp` at a compiled `<` (`ABI-ROWS-NONDEGENERATE`, x86-64)

The site is the `BifCmp` call of `lo/2` (`Top/R10/OrderObject.lean`), op 35, for its guard `A < B`: `exact = 0`, the
order half of the row; `Top/R10/SaveSlotCmp.lean` has the `=:=` half. The two operands are pointers to two bignums of
one limb each: they are no small integers, so the compiled test before the call (ops 6 to 11) leaves them to the runtime
(`undecided`).

`order_rowSat`: at that call the table's own row for `BifCmp` has a successor for each answer: -1 when the first operand
is less, 0 when they are equal, 1 when it is greater.

## What it does not show

* The runtime is made up: `limbCmp` compares the two limbs, which is right on the operands here (two positive one-limb
  bignums). That beamrt's comparison meets the row is `META-RT` / `R-RT-BifCmp`, measured by machev-probe.
* The call writes no memory and fetches nothing (the thunk's fast path; its slow path also stores the synchronised
  `ctx` fields, which the row allows).
* The operands are integers; no term with components and no atom is compared, so the row's condition on the atom names
  is not used.
* The state is chosen; that a run from the boot reaches it is not shown.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.R10.OrderCmp

open beamc_core BeamcProofs BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Sim.X86YieldWitness (CTX SP)
open BeamcProofs.Sim.X86GcAllocWitness (wr)
open BeamcProofs.Top.LoadsImageWitness (runtimeF0)
open BeamcProofs.Top.R10.OrderObject (progO tblO)

set_option maxRecDepth 100000

/-! ## The runtime's comparison -/

/-- The order of the one-limb positive bignums at `a` and `b`, as `beamrt_bif_cmp` returns it. -/
def limbCmp (_exact : BitVec 64) (M : Memory) (a b : BitVec 64) : BitVec 64 :=
  termCmpCanon (compare (M.read64 (a + 6)).toNat (M.read64 (b + 6)).toNat)

/-- `runtimeF0` with that comparison. -/
noncomputable def runtimeO : Runtime Unit := { runtimeF0 with termCmpWord := limbCmp }

/-! ## The state at the call -/

/-- The first operand's limb: `o` is its order against the second's. -/
def limb : Ordering → BitVec 64
  | .lt => 0x1000000000000000
  | .eq => 0x1000000000000001
  | .gt => 0x1000000000000002

/-- The first operand. -/
def valA : Ordering → Int
  | .lt => 2 ^ 60
  | .eq => 2 ^ 60 + 1
  | .gt => 2 ^ 60 + 2

/-- The second operand. -/
def valB : Int := 2 ^ 60 + 1

/-- The operands' words. -/
def wordA : BitVec 64 := 0x200002
def wordB : BitVec 64 := 0x200012

/-- The memory: the two bignums (header, limb), the `ctx` words and `lo/2`'s two spilled operands. -/
def memO (o : Ordering) : Memory := wr (fun _ => 0)
  [(0x200000, 0x48), (0x200008, limb o), (0x200010, 0x48), (0x200018, 0x1000000000000001),
    (CTX + 0x08, 0x200400), (CTX + 0x10, 0x6000), (CTX + 0x38, 0x1B), (CTX + 0x40, 0x1B), (CTX + 0xe8, 0x880),
    (SP, wordA), (SP + 8, wordB)]

/-- The registers at the call: the row's arguments `ctx`, `A`, `B`, `exact = 0` in `rdi`, `rsi`, `rdx`, `rcx`; SP, the
heap top, the reductions; what the test before the call left in the others it uses. -/
def regsC : Nat → BitVec 64
  | 0 => wordA
  | 2 => wordB
  | 4 => SP
  | 6 => wordA
  | 7 => CTX
  | 10 => 2
  | 11 => wordA
  | 13 => 0x200020
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The process: the two bignums are its young generation. -/
def procO : Proc Unit where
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

/-- The state at the call: in `lo/2` (function 0), called from outside the image. -/
noncomputable def before (o : Ordering) : MachEv.State Unit where
  m := { pc := 35, regs := regsC, flags := none, mem := memO o, env := progO.consts 0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procO

/-- The registers after: the comparison's word, and every register the row does not keep cleared. -/
def regsD (o : Ordering) : Nat → BitVec 64
  | 0 => termCmpCanon o
  | 4 => SP
  | 13 => 0x200020
  | 14 => 100
  | 15 => CTX
  | _ => 0

/-- The state after. -/
noncomputable def after (o : Ordering) : MachEv.State Unit :=
  { before o with m := { pc := 36, regs := regsD o, flags := none, mem := memO o, env := progO.consts 0 } }

/-- The call, and what the ops before it test: the operands are not both small integers. -/
theorem undecided (o : Ordering) :
    progO.opAt (before o).func (before o).m.pc = some (.CallRt .BifCmp 1#u32) ∧
      progO.opAt 0 34 = some (.MovRI 1#u8 0#u64) ∧ (wordB &&& wordA) &&& 15 ≠ 15 := by
  have op : progO.opAt 0 35 = some (.CallRt .BifCmp 1#u32) := rfl
  exact ⟨op, rfl, by decide⟩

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

theorem repr_A (o : Ordering) : FullRepr (heapView Arch.x86 progO (before o)) wordA (.int (valA o)) :=
  big_repr (p := 0x200000) (l := ⟨limb o⟩) (by decide) (by decide)
    (by cases o <;> simp [IsFixnum, fixMin, fixMax, valA]) (by cases o <;> decide) (by cases o <;> decide)
    (by cases o <;> decide +kernel) (by cases o <;> decide +kernel) (by decide)

theorem repr_B (o : Ordering) : FullRepr (heapView Arch.x86 progO (before o)) wordB (.int valB) :=
  big_repr (p := 0x200010) (l := 0x1000000000000001) (by decide) (by decide)
    (by simp [IsFixnum, fixMin, fixMax, valB]) (by decide) (by decide)
    (by cases o <;> decide +kernel) (by cases o <;> decide +kernel) (by decide)

/-- The operands' term order is what the case says, whatever the atoms are called. -/
theorem order_AB (names : List String) (o : Ordering) :
    (FullVal.int (valA o)).compareTerm names (.int valB) = some o := by
  have e : (FullVal.int (valA o)).compareTerm names (.int valB) = some (compare (valA o) valB) := rfl
  rw [e]
  cases o <;> decide

/-! ## The row -/

/-- The table's own row of `CallRt BifCmp`. -/
def rowO : AbiRow :=
  { osBodyRow false false [] (fun _ => 0) .termCmp with regsKept := [Arch.x86.heapReg, Arch.x86.redsReg] }

theorem rowO_table : (tblO Unit).row (.rt .BifCmp) = rowO := rfl

/-- **`RowSem.termCmp` has a successor at a compiled `<`**, for each order of the operands. -/
theorem order_holds (o : Ordering) :
    RowSem.holds Arch.x86 abiReal progO runtimeO .termCmp (before o) [] () (after o) := by
  refine ⟨rfl, rfl, by cases o <;> decide +kernel, .int (valA o), .int valB, repr_A o, repr_B o,
    fun _ names _ _ q h => ?_, fun h => (h rfl).elim⟩
  rw [order_AB] at h
  cases h
  cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- The registers the row keeps, and the callee-saved ones. -/
theorem kept_O (o : Ordering) : ∀ r ∈ [3, 5, 12, 13, 14], (after o).m.regs r = (before o).m.regs r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The whole row holds there**: `RowSat` of the table's row for `BifCmp`, at the call the compiler makes for `A < B`
(`undecided`), with the result word -1, 0 or 1 for the operands' order. -/
theorem order_rowSat (o : Ordering) :
    let row := (tblO Unit).row (.rt .BifCmp)
    progO.opAt (before o).func (before o).m.pc = some (.CallRt .BifCmp 1#u32) ∧
      RowSat Arch.x86 abiReal progO runtimeO (tblO Unit).signals row (before o) [] (after o) ∧
      (after o).m.regs Arch.x86.retReg = termCmpCanon o := by
  intro row
  refine ⟨(undecided o).1, ?_, rfl⟩
  show RowSat Arch.x86 abiReal progO runtimeO (tblO Unit).signals rowO (before o) [] (after o)
  have regs : ∀ r ∈ rowO.regsKept, (after o).m.regs r = (before o).m.regs r := fun r hr =>
    kept_O o r (List.mem_append_right [3, 5, 12] hr)
  have csrs : ∀ r ∈ Arch.x86.csrs, (after o).m.regs r = (before o).m.regs r := fun r hr =>
    kept_O o r (List.mem_append_left [13, 14] hr)
  have view : heapView Arch.x86 progO (after o) = heapView Arch.x86 progO (before o) := rfl
  unfold RowSat
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, regs, fun _ _ _ => .inl rfl,
    fun _ _ _ _ => .inr (.inl rfl), ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg (show ¬ rowO.collects = true from Bool.false_ne_true)]
    refine ⟨csrs, rfl, fun _ => ?_, rfl, rfl, fun _ => rfl, fun _ => ?_⟩
    · unfold ReprKept
      rw [view]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · rw [view]
      exact HeapView.Le.refl _
  · refine ⟨(), order_holds o, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, fun h => h, fun _ h => h, fun _ h => h,
      fun _ _ _ _ => .inl rfl, fun h => h.1, fun h => h, fun h => h⟩
    rw [if_pos (show rowO.mayExhaust = true ∧ rowO.sem.ownsMailbox = false from ⟨rfl, rfl⟩)]
    exact ⟨[], none, Spec.Runtime.Fetches.done _, .nil, le_refl _, rfl, rfl⟩

/-- **Each answer occurs** in the order half: a state whose fourth argument is 0, and a successor with the word of
`o`. -/
theorem order_nondegenerate (o : Ordering) :
    ∃ s s', Arch.x86.arg s.m 3 = 0 ∧ RowSem.holds Arch.x86 abiReal progO runtimeO .termCmp s [] () s' ∧
      s'.m.regs Arch.x86.retReg = termCmpCanon o :=
  ⟨before o, after o, rfl, order_holds o, rfl⟩

end BeamcProofs.Top.R10.OrderCmp
