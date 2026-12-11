/-
**R10 consistency witness of `RT-COLLECT-CONTRACT`** on F0's real Yield site (x86-64).

The contract is trusted and not instantiated (the thunk is `naked_asm`, the helper Rust); this
shows it is not contradictory at a real site: the `CallRt Yield` of `module_info/1` (function 2
of `stF0.mach`, op 18, safepoint 0) whose StackMap row is real and nonempty (`StackSlot 0`, a
tagged term spilled to `[rsp]` by the `Store` before it). The Mach program `progW` takes the ops
and the StackMap rows from `stF0.mach` (`RunData`); a StackMap root `StackSlot o` is the byte
offset `o` from SP and `PhysReg r` the register `r` (as `machRoots` reads them). The thunk return
is the one a yield without a collection makes: back at the return address with RSP restored,
registers and memory as at the thunk entry, the process unchanged, trace `[evYield]`.
-/
import BeamcProofs.Sim.MachToIsa.RtCollect
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Top.F0.RunData

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.X86YieldWitness

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Sim BeamcProofs.Top.F0.RunData BeamcProofs.Sim.F0.AbiWitness

/-- A StackMap root as a frame location. -/
def rootLoc (r : abi.StackMapRoot) : FLoc :=
  match r.loc_kind with
  | .StackSlot => .slot r.reg_or_slot.val.toNat
  | _ => .reg r.reg_or_slot.val.toNat

/-- The StackMap row of the call returning to op `k` of function `f` of `stF0.mach`: the
safepoint the call op (`CallRt _ sp` / `CallFunc _ sp`) at `k - 1` names. -/
def f0StackRoots (f k : Nat) : Option (List FLoc) :=
  match stF0.mach.functions.val[f]? with
  | none => none
  | some fn =>
    match fn.ops.val[k - 1]? with
    | some (.CallRt _ sp) | some (.CallFunc _ sp) =>
      (fn.safepoints.val[sp.val]?).map (fun s => s.roots.val.map rootLoc)
    | _ => none

/-- The Mach program of F0 with its real ops and StackMap rows (the other fields are not read by
the contract). -/
@[irreducible] def progW : Prog where
  funcs := stF0.mach.functions.val.map (fun f => f.ops.val)
  consts _ := {}
  savedCsrMask _ := 0
  frameSize _ := 8
  funcAt _ := none
  xret := 0
  retAddr _ _ := 0
  entryRet := 0
  literals _ := none
  stackRoots := f0StackRoots
  modAtom _ := 0
  bifOfKey _ := none
  atomName _ := ""

theorem progW_yield : progW.opAt 2 18 = some (.CallRt .Yield 0#u32) := by
  unfold progW; simp only [Prog.opAt]; rfl

theorem progW_roots : progW.stackRoots 2 19 = some [FLoc.slot 0] := by
  unfold progW; simp only [f0StackRoots]; rfl

def SP : BitVec 64 := 0x8000
def CTX : BitVec 64 := 0x100000
def RA : BitVec 64 := 0x3005

def M0 : Memory := fun _ => 0

def FL : X86Flags := ⟨none, none, none, none, none⟩

def R0 : Nat → BitVec 64 := fun r => if r = 4 then SP else if r = 15 then CTX else 0

def procW : Proc Unit where
  ctxAddr := CTX
  youngLo := 0
  off _ := none
  bins _ := none
  excTrace := []
  mailbox := []
  cursor := 0
  dict := []
  peers := []
  xExtra := []
  pendingExit := none
  liveX := 0
  world := ()

/-- The Mach state at the `CallRt Yield`. -/
def ms1 : State Unit where
  m := { pc := 18, regs := R0, flags := none, mem := M0 }
  func := 2
  frames := []
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procW

def rowY : AbiRow := osBodyRow true true [] (fun _ => 0) .yield

/-- The thunk entry (after the site's `call`) and its return. -/
def tW : X86St := { pc := externPc 0, r := Function.update R0 4 (SP - 8), flags := FL, mem := Memory.write64 M0 (SP - 8) RA }
def tW' : X86St := { tW with pc := (tW.mem.read64 (tW.r 4)).toNat, r := R0 }

private theorem far_ret (a : BitVec 64) (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat ≤ 2 ^ 64 - 16) :
    Far a (SP - 8) := by
  unfold Far SP
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp; omega

theorem read_keep (a : BitVec 64) (h1 : 0x8000 ≤ a.toNat) (h2 : a.toNat ≤ 2 ^ 64 - 16) :
    tW.mem.read64 a = Memory.read64 M0 a :=
  read64_write64_far _ _ _ _ (far_ret a h1 h2)

theorem ctx_toNat (f : CtxField) (hf : CtxReal abiReal f) :
    (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat = 0x100000 + abiReal.ctxOff f := by
  have := abiOk_real.small f hf
  have hC : CTX.toNat = 0x100000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hC, Nat.mod_eq_of_lt (show abiReal.ctxOff f < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **The witness.** At F0's real Yield site (`progW_yield`, its real StackMap row
`progW_roots`), a thunk entry / return pair and a process satisfy both halves of
`RT-COLLECT-CONTRACT` for the yield row, and the return changed memory only where `RtWritable`
allows. -/
theorem yield_collect_consistent (runtime : Runtime Unit) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    X86RtThunk (rtKept Arch.x86 abiReal progW rowY ms1) (RtWritable Arch.x86 abiReal progW rowY ms1)
      tW tW' ∧
    (∀ a, tW'.mem a ≠ ms1.m.mem a → RtWritable Arch.x86 abiReal progW rowY ms1 a) ∧
    RtCollectSem Arch.x86 abiReal progW runtime
      (abiTable (W := Unit) Arch.x86 thunkOf unpack exportOf).signals rowY ms1 [.evYield]
      { ms1 with m := x86GrowM ms1.m tW', proc := ms1.proc } := by
  have hkept : ∀ r ∈ rtKept Arch.x86 abiReal progW rowY ms1, r ≠ 4 := by
    intro r hr
    simp only [rtKept, Arch.x86, List.mem_cons, List.mem_filter] at hr
    rcases hr with rfl | ⟨hr, -⟩
    · decide
    · simp at hr; omega
  -- The heap view is the same (empty young generation: `youngLo = heap top = 0`).
  have hview : heapView Arch.x86 progW { ms1 with m := x86GrowM ms1.m tW', proc := ms1.proc } =
      heapView Arch.x86 progW ms1 := by
    simp only [heapView]
    congr 1
  -- Every root reads the same.
  have hroots : ∀ l ∈ machRoots Arch.x86 abiReal progW ms1 (ms1.m.pc + 1) (rowY.liveX ms1.m),
      ({ ms1 with m := x86GrowM ms1.m tW', proc := ms1.proc } : State Unit).read l = ms1.read l := by
    intro l hl
    have hlist : machRoots Arch.x86 abiReal progW ms1 (ms1.m.pc + 1) (rowY.liveX ms1.m) =
        [.slot (SP + BitVec.ofNat 64 0), .slot (CTX + BitVec.ofNat 64 0x38),
          .slot (CTX + BitVec.ofNat 64 0x40)] := by
      unfold machRoots
      rw [show progW.stackRoots ms1.func (ms1.m.pc + 1) = some [FLoc.slot 0] from progW_roots]
      rfl
    rw [hlist] at hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · show Memory.read64 tW.mem (SP + BitVec.ofNat 64 0) = Memory.read64 M0 (SP + BitVec.ofNat 64 0)
      exact read_keep _ (by decide) (by decide)
    · show Memory.read64 tW.mem (CTX + BitVec.ofNat 64 0x38) = Memory.read64 M0 (CTX + BitVec.ofNat 64 0x38)
      exact read_keep _ (by decide) (by decide)
    · show Memory.read64 tW.mem (CTX + BitVec.ofNat 64 0x40) = Memory.read64 M0 (CTX + BitVec.ofNat 64 0x40)
      exact read_keep _ (by decide) (by decide)
  have hWK : ∀ (ws : List (BitVec 64)) (h : HeapView), WordsKeep h h ws ws :=
    fun ws h => ⟨le_refl _, fun i w v hw hrep => ⟨w, hw, hrep⟩⟩
  refine ⟨⟨rfl, ?_, fun r hr => ?_, fun a ha => absurd rfl ha⟩, fun a ha => ?_, ?_⟩
  · show R0 4 = Function.update R0 4 (SP - 8) 4 + 8
    simp [R0, SP]
  · show R0 r = Function.update R0 4 (SP - 8) r
    rw [Function.update_of_ne (hkept r hr)]
  · left
    show InWord (SP - 8) a
    unfold InWord
    by_contra hk
    apply ha
    have e1 : tW'.mem = Memory.write64 M0 (SP - 8) RA := rfl
    have e2 : ms1.m.mem = M0 := rfl
    rw [e1, e2]
    refine write64_byte_outside _ _ _ _ (fun k hk8 hka => hk ?_)
    rw [hka]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp [SP]
    omega
  · refine ⟨rfl, fun _ => rfl, rfl, ?_, ?_, rfl, fun h => ?_⟩
    · simp only [Relocated]
      rw [hview]
      refine ⟨fun l hl v hrep => ?_, hWK _ _, hWK _ _, hWK _ _, hWK _ _, ?_⟩
      · rw [hroots l hl]; exact hrep
      · exact (show WordsKeep _ _ ([] : List (BitVec 64)) [] from
          ⟨le_refl _, fun i w v hw => by simp at hw⟩)
    · refine ⟨(), ⟨rfl, rfl⟩, ?_⟩
      simp only [rowY, osBodyRow, ite_true]
      exact ⟨[], none, ⟨rfl, rfl, rfl⟩, by simp [ArgsRepr], le_refl _, rfl⟩
    · unfold Separated at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      have hctx : ∀ f, CtxReal abiReal f →
          ctxWord abiReal ({ ms1 with m := x86GrowM ms1.m tW', proc := ms1.proc } : State Unit) f =
            ctxWord abiReal ms1 f := by
        intro f hf
        have := ctx_toNat f hf
        have hs := abiOk_real.small f hf
        show tW.mem.read64 _ = Memory.read64 M0 _
        exact read_keep _ (by simp only [ms1, procW] at *; omega) (by simp only [ms1, procW] at *; omega)
      refine ⟨?_, ?_, fun f hf => ?_⟩
      · rw [hctx .heapLimit trivial]; exact h1
      · rw [hctx .heapLimit trivial]; exact h2
      · obtain ⟨a1, a2, a3⟩ := h3 f hf
        exact ⟨a1, by rw [hctx .heapLimit trivial]; exact a2, a3⟩

end BeamcProofs.Sim.X86YieldWitness
