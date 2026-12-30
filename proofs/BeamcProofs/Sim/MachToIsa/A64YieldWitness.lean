/-
**R10 consistency witness of `RT-COLLECT-CONTRACT` on AArch64** at F0's real Yield site.

The `CallRt Yield` of `module_info/1` on AArch64 (function 2 of `stF0A64.mach`, op 16, safepoint
0) whose StackMap row is real and nonempty (`StackSlot 0`, the term the `Store` before it spills
to `[sp]`). The Mach program `progWA` takes the ops and StackMap rows from `stF0A64.mach`
(`RunData`). The thunk return is a suspend and resume as the real thunk makes it
(`beamrt_t2_suspend`, AArch64 path, `asm_ctx.rs:3857`, writes `:3859-3872`): the 160-byte switch
frame at `[SP - 160, SP)` below the site's SP (`bl` pushes nothing, so `saved_sp` is the site's
SP), then back at `x30` with SP as at entry, registers as at the thunk entry, the process
unchanged, trace `[evYield]`. A witness that the contract is not empty on the shape of this site;
it does not instantiate `a64_yield_machEv`'s premises there.
-/
import BeamcProofs.Sim.MachToIsa.RtCollectA64
import BeamcProofs.Sim.MachToIsa.X86YieldWitness
import BeamcProofs.Top.F0.RunDataA64

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.A64YieldWitness

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Sim.X86YieldWitness (rootLoc)
open BeamcProofs.Sim BeamcProofs.Top.F0.RunData BeamcProofs.Sim.F0.AbiWitness

/-- The StackMap row of the call returning to op `k` of function `f` of `stF0A64.mach`: the
safepoint the call op (`CallRt _ sp` / `CallFunc _ sp`) at `k - 1` names. -/
def f0StackRootsA (f k : Nat) : Option (List FLoc) :=
  match stF0A64.mach.functions.val[f]? with
  | none => none
  | some fn =>
    match fn.ops.val[k - 1]? with
    | some (.CallRt _ sp) | some (.CallFunc _ sp) =>
      (fn.safepoints.val[sp.val]?).map (fun s => s.roots.val.map rootLoc)
    | _ => none

/-- The Mach program of F0 with its real ops and StackMap rows (the other fields are not read by
the contract). -/
@[irreducible] def progWA : Prog where
  funcs := stF0A64.mach.functions.val.map (fun f => f.ops.val)
  consts _ := {}
  savedCsrMask _ := 0
  frameSize _ := 8
  funcAt _ := none
  xret := 0
  retAddr _ _ := 0
  entryRet := 0
  literals := .empty
  stackRoots := f0StackRootsA
  modAtom _ := 0
  bifOfKey _ := none
  atomName _ := ""
  bifFirst := fun _ _ _ => False
  nparams _ := 0

theorem progWA_yield : progWA.opAt 2 16 = some (.CallRt .Yield 0#u32) := by
  unfold progWA; simp only [Prog.opAt]; rfl

theorem progWA_roots : progWA.stackRoots 2 17 = some [FLoc.slot 0] := by
  unfold progWA; simp only [f0StackRootsA]; rfl

def SP : BitVec 64 := 0x8000
def CTX : BitVec 64 := 0x100000
def RA : BitVec 64 := 0x3005

def M0 : Memory := fun _ => 0

def FL : NZCV := ⟨false, false, false, false⟩

def R0 : Nat → BitVec 64 := fun r => if r = 31 then SP else if r = 28 then CTX else 0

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
  m := { pc := 16, regs := R0, flags := none, mem := M0 }
  func := 2
  frames := []
  outcome := .running
  stackTop := 0x10000
  stackLo := 0x1000
  entered := true
  proc := procW

def rowY : AbiRow := osBodyRow true true [] (fun _ => 0) .yield

/-- The thunk entry (after the site's `bl`: `x30` = the return address) and its return. -/
def tW : A64St := { pc := externPc 0, x := Function.update R0 30 RA, sp := SP, nzcv := FL, mem := M0 }

/-- The memory after the suspend path: its 160-byte switch frame `[SP - 160, SP)` overwritten. -/
def memSwitch : Memory := fun a =>
  if 0x8000 - 160 ≤ a.toNat ∧ a.toNat < 0x8000 then 0xA5 else M0 a

def tW' : A64St := { tW with pc := (tW.x 30).toNat, x := R0, mem := memSwitch }

theorem memSwitch_out (a : BitVec 64) (h : ¬ (0x8000 - 160 ≤ a.toNat ∧ a.toNat < 0x8000)) :
    memSwitch a = M0 a := by
  simp only [memSwitch, h, ite_false]

/-- A word at or above SP reads the same after the switch. -/
theorem switch_read (p : BitVec 64) (h1 : 0x8000 ≤ p.toNat) (h2 : p.toNat ≤ 2 ^ 64 - 16) :
    memSwitch.read64 p = Memory.read64 M0 p :=
  read64_keep (by omega) fun a ha _ => memSwitch_out a (by omega)

theorem ctx_toNat (f : CtxField) (hf : CtxReal abiReal f) :
    (CTX + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat = 0x100000 + abiReal.ctxOff f := by
  have := abiOk_real.small f hf
  have hC : CTX.toNat = 0x100000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hC, Nat.mod_eq_of_lt (show abiReal.ctxOff f < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **The witness.** At F0's real Yield site (`progWA_yield`, its real StackMap row
`progWA_roots`), a thunk entry / return pair and a process satisfy both halves of
`RT-COLLECT-CONTRACT` for the yield row, and the return changed memory only where `RtWritable`
allows. -/
theorem yield_collect_consistent (runtime : Runtime Unit) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    A64RtThunk (rtKept Arch.a64 abiReal progWA rowY ms1) (RtWritable Arch.a64 abiReal progWA rowY ms1)
      tW tW' ∧
    (∀ a, tW'.mem a ≠ ms1.m.mem a → RtWritable Arch.a64 abiReal progWA rowY ms1 a) ∧
    RtCollectSem Arch.a64 abiReal progWA runtime
      (abiTable (W := Unit) Arch.a64 thunkOf unpack exportOf).signals rowY ms1 [.evYield]
      { ms1 with m := a64GrowM ms1.m tW', proc := ms1.proc } := by
  have hkept : ∀ r ∈ rtKept Arch.a64 abiReal progWA rowY ms1, r ≠ 30 := by
    intro r hr
    simp only [rtKept, Arch.a64, List.mem_cons, List.mem_filter] at hr
    rcases hr with rfl | ⟨hr, -⟩
    · decide
    · simp at hr; omega
  have hview : heapView Arch.a64 progWA { ms1 with m := a64GrowM ms1.m tW', proc := ms1.proc } =
      heapView Arch.a64 progWA ms1 := by
    simp only [heapView]
    congr 1
  have hroots : ∀ l ∈ machRoots Arch.a64 abiReal progWA ms1 (ms1.m.pc + 1) (rowY.liveX ms1.m) rowY.ctxWrites,
      ({ ms1 with m := a64GrowM ms1.m tW', proc := ms1.proc } : State Unit).read l = ms1.read l := by
    intro l hl
    have hlist : machRoots Arch.a64 abiReal progWA ms1 (ms1.m.pc + 1) (rowY.liveX ms1.m) rowY.ctxWrites =
        [.slot (SP + BitVec.ofNat 64 0), .slot (CTX + BitVec.ofNat 64 0x38),
          .slot (CTX + BitVec.ofNat 64 0x40)] := by
      unfold machRoots
      rw [show progWA.stackRoots ms1.func (ms1.m.pc + 1) = some [FLoc.slot 0] from progWA_roots]
      rfl
    rw [hlist] at hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact switch_read _ (by decide) (by decide)
    · exact switch_read _ (by decide) (by decide)
    · exact switch_read _ (by decide) (by decide)
  have hWK : ∀ (ws : List (BitVec 64)) (h : HeapView), WordsKeep h h ws ws :=
    fun ws h => ⟨le_refl _, fun i w v hw hrep => ⟨w, hw, hrep⟩⟩
  have hchg : ∀ a, memSwitch a ≠ M0 a → 0x8000 - 160 ≤ a.toNat ∧ a.toNat < 0x8000 := by
    intro a ha
    by_contra hout
    exact ha (memSwitch_out a hout)
  have hwr : ∀ a, 0x8000 - 160 ≤ a.toNat ∧ a.toNat < 0x8000 →
      RtWritable Arch.a64 abiReal progWA rowY ms1 a := fun a h =>
    Or.inl ⟨by show 0x1000 ≤ a.toNat; omega, by show a.toNat < (R0 31).toNat; simp [R0, SP]; omega⟩
  refine ⟨⟨rfl, rfl, fun r hr => ?_, fun a ha => hwr a (hchg a ha)⟩, fun a ha => hwr a (hchg a ha),
    ?_⟩
  · show R0 r = Function.update R0 30 RA r
    rw [Function.update_of_ne (hkept r hr)]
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
          ctxWord abiReal ({ ms1 with m := a64GrowM ms1.m tW', proc := ms1.proc } : State Unit) f =
            ctxWord abiReal ms1 f := by
        intro f hf
        clear h5
        have := ctx_toNat f hf
        have hs := abiOk_real.small f hf
        show memSwitch.read64 _ = Memory.read64 M0 _
        exact switch_read _ (by simp only [ms1, procW] at *; omega)
          (by simp only [ms1, procW] at *; omega)
      have h26 : (a64GrowM ms1.m tW').regs Arch.a64.heapReg = ms1.m.regs Arch.a64.heapReg := rfl
      refine ⟨?_, ?_, fun f hf => ?_, by rw [h26]; exact h4,
        by rw [hctx .heapLimit trivial]; exact h5⟩
      · rw [hctx .heapLimit trivial, h26]; exact h1
      · rw [hctx .heapLimit trivial]; exact h2
      · obtain ⟨a1, a2, a3⟩ := h3 f hf
        exact ⟨a1, by rw [hctx .heapLimit trivial]; exact a2, a3⟩
    · -- No heap outside the young generation and no constant area: both clauses hold vacuously.
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · simp [ms1, procW, progWA, ConstArea.empty, Option.orElse] at hx
      · simp [ms1, procW, progWA, ConstArea.empty, Option.orElse] at ha
    · -- No off-heap binaries: both clauses hold vacuously.
      exact ⟨fun _ _ h => by simp [ms1, procW] at h, fun _ _ h => by simp [ms1, procW] at h⟩

end BeamcProofs.Sim.A64YieldWitness
