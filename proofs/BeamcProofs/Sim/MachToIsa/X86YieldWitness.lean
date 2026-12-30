/-
**R10 consistency witness of `RT-COLLECT-CONTRACT`** on F0's real Yield site (x86-64).

The contract is trusted and not instantiated (the thunk is `naked_asm`, the helper Rust); this
shows it is not contradictory at a real site: the `CallRt Yield` of `module_info/1` (function 2
of `stF0.mach`, op 18, safepoint 0) whose StackMap row is real and nonempty (`StackSlot 0`, a
tagged term spilled to `[rsp]` by the `Store` before it). The Mach program `progW` takes the ops
and the StackMap rows from `stF0.mach` (`RunData`); a StackMap root `StackSlot o` is the byte
offset `o` from SP and `PhysReg r` the register `r` (as `machRoots` reads them). The thunk return
is a suspend and resume as the real thunk makes it (`beamrt_t2_suspend`, x86-64 `asm_ctx.rs:3804`, writes `:3806-3817`):
the 56-byte switch frame written at `[SP - 56, SP)` below the site's SP, then back at the return
address with RSP restored, registers as at the thunk entry, the process unchanged, trace
`[evYield]`. It is a witness that the contract is not empty on the shape of this site; it does
not instantiate `x86_yield_machEv`'s premises at the site.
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
  literals := .empty
  stackRoots := f0StackRoots
  modAtom _ := 0
  bifOfKey _ := none
  atomName _ := ""
  bifFirst := fun _ _ _ => False
  nparams _ := 0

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
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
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
/-- The memory after the suspend path: its 56-byte switch frame `[SP - 56, SP)` overwritten. -/
def memSwitch : Memory := fun a =>
  if 0x8000 - 56 ≤ a.toNat ∧ a.toNat < 0x8000 then 0xA5 else tW.mem a

def tW' : X86St := { tW with pc := (tW.mem.read64 (tW.r 4)).toNat, r := R0, mem := memSwitch }

/-- Outside the switch frame the memory is the entry's. -/
theorem memSwitch_out (a : BitVec 64) (h : ¬ (0x8000 - 56 ≤ a.toNat ∧ a.toNat < 0x8000)) :
    memSwitch a = tW.mem a := by
  simp only [memSwitch, h, ite_false]

/-- A word at or above SP reads the same after the switch. -/
theorem switch_read (p : BitVec 64) (h1 : 0x8000 ≤ p.toNat) (h2 : p.toNat ≤ 2 ^ 64 - 16) :
    memSwitch.read64 p = tW.mem.read64 p :=
  read64_keep (by omega) fun a ha _ => memSwitch_out a (by omega)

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
  have hroots : ∀ l ∈ machRoots Arch.x86 abiReal progW ms1 (ms1.m.pc + 1) (rowY.liveX ms1.m) rowY.ctxWrites,
      ({ ms1 with m := x86GrowM ms1.m tW', proc := ms1.proc } : State Unit).read l = ms1.read l := by
    intro l hl
    have hlist : machRoots Arch.x86 abiReal progW ms1 (ms1.m.pc + 1) (rowY.liveX ms1.m) rowY.ctxWrites =
        [.slot (SP + BitVec.ofNat 64 0), .slot (CTX + BitVec.ofNat 64 0x38),
          .slot (CTX + BitVec.ofNat 64 0x40)] := by
      unfold machRoots
      rw [show progW.stackRoots ms1.func (ms1.m.pc + 1) = some [FLoc.slot 0] from progW_roots]
      rfl
    rw [hlist] at hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · show Memory.read64 memSwitch (SP + BitVec.ofNat 64 0) = Memory.read64 M0 (SP + BitVec.ofNat 64 0)
      rw [switch_read _ (by decide) (by decide)]
      exact read_keep _ (by decide) (by decide)
    · show Memory.read64 memSwitch (CTX + BitVec.ofNat 64 0x38) = Memory.read64 M0 (CTX + BitVec.ofNat 64 0x38)
      rw [switch_read _ (by decide) (by decide)]
      exact read_keep _ (by decide) (by decide)
    · show Memory.read64 memSwitch (CTX + BitVec.ofNat 64 0x40) = Memory.read64 M0 (CTX + BitVec.ofNat 64 0x40)
      rw [switch_read _ (by decide) (by decide)]
      exact read_keep _ (by decide) (by decide)
  have hWK : ∀ (ws : List (BitVec 64)) (h : HeapView), WordsKeep h h ws ws :=
    fun ws h => ⟨le_refl _, fun i w v hw hrep => ⟨w, hw, hrep⟩⟩
  -- Every byte the return changed (against the call op's memory) is in `[SP - 56, SP)`.
  have hchg : ∀ a, memSwitch a ≠ M0 a → 0x8000 - 56 ≤ a.toNat ∧ a.toNat < 0x8000 := by
    intro a ha
    by_contra hout
    apply ha
    rw [memSwitch_out a hout]
    show Memory.write64 M0 (SP - 8) RA a = M0 a
    refine write64_byte_outside _ _ _ _ (fun k hk8 hka => hout ?_)
    rw [hka, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp [SP]
    omega
  have hwr : ∀ a, 0x8000 - 56 ≤ a.toNat ∧ a.toNat < 0x8000 →
      RtWritable Arch.x86 abiReal progW rowY ms1 a := fun a h =>
    Or.inl ⟨by show 0x1000 ≤ a.toNat; omega, by show a.toNat < (R0 4).toNat; simp [R0, SP]; omega⟩
  refine ⟨⟨rfl, ?_, fun r hr => ?_, fun a ha => hwr a ?_⟩, fun a ha => hwr a (hchg a ha), ?_⟩
  · show R0 4 = Function.update R0 4 (SP - 8) 4 + 8
    simp [R0, SP]
  · show R0 r = Function.update R0 4 (SP - 8) r
    rw [Function.update_of_ne (hkept r hr)]
  · by_contra hout
    exact ha (memSwitch_out a hout)
  · have hnopin : ¬ ((ctxWord abiReal ms1 .xExtra).toNat + 8 * xExtraCap abiReal =
        ms1.stackLo.toNat) := by decide +kernel
    refine ⟨rfl, fun _ => rfl, rfl, ?_, ⟨id, fun _ _ => rfl, fun l hl _ => hroots l hl⟩, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, fun h => ?_, fun _ => ?_, fun _ => ?_,
      fun h => absurd h.1 hnopin, fun h => absurd h.1.1 hnopin, fun h => absurd h.1 hnopin,
      -- HEAP-ALIGN: the witness returns heap top 0.
      fun _ => rfl⟩
    · simp only [Relocated]
      rw [hview]
      refine ⟨fun l hl v hrep => ?_, hWK _ _, hWK _ _, hWK _ _, hWK _ _, ?_⟩
      · rw [hroots l hl]; exact hrep
      · intro k hk; exact absurd hk (by simp [rowY, osBodyRow])
    · refine ⟨(), ⟨rfl, rfl⟩, ?_⟩
      simp only [rowY, osBodyRow, ite_true]
      exact ⟨[], none, Spec.Runtime.Fetches.done _, by simp [ArgsRepr], le_refl _, by simp, rfl⟩
    · unfold Separated at h ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have hctx : ∀ f, CtxReal abiReal f →
          ctxWord abiReal ({ ms1 with m := x86GrowM ms1.m tW', proc := ms1.proc } : State Unit) f =
            ctxWord abiReal ms1 f := by
        intro f hf
        clear h5
        have := ctx_toNat f hf
        have hs := abiOk_real.small f hf
        show memSwitch.read64 _ = Memory.read64 M0 _
        rw [switch_read _ (by simp only [ms1, procW] at *; omega) (by simp only [ms1, procW] at *; omega)]
        exact read_keep _ (by simp only [ms1, procW] at *; omega) (by simp only [ms1, procW] at *; omega)
      refine ⟨?_, ?_, fun f hf => ?_, h4, by rw [hctx .heapLimit trivial]; exact h5⟩
      · rw [hctx .heapLimit trivial]; exact h1
      · rw [hctx .heapLimit trivial]; exact h2
      · obtain ⟨a1, a2, a3⟩ := h3 f hf
        exact ⟨a1, by rw [hctx .heapLimit trivial]; exact a2, a3⟩
    · -- No heap outside the young generation and no constant area: both clauses hold vacuously.
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · simp [ms1, procW, progW, ConstArea.empty, Option.orElse] at hx
      · simp [ms1, procW, progW, ConstArea.empty, Option.orElse] at ha
    · -- No off-heap binaries: both clauses hold vacuously.
      exact ⟨fun _ _ h => by simp [ms1, procW] at h, fun _ _ h => by simp [ms1, procW] at h⟩

end BeamcProofs.Sim.X86YieldWitness
