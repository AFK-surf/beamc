import BeamcProofs.RouteB.Checker.CutWhole
import BeamcProofs.Sim.MachEvFrameChain

/-!
# The pending frames as the collector walks them (K2, CUT-P-GUARD)

`CutWhole.StackRel` ties the pending activations to the target's `frames` and the source's
continuations; it says nothing of the stack words. `ChainHere` (the first hop's guard) needs
beamrt's own walk (`GcChain`): every return-address slot, in memory, frame by frame.

* `FrameChain arch prog stackTop mem a ks frs`: from the current activation's entry slot `a`, each
  pending frame's slot holds its return address, its call has a safepoint, and the slot above its
  body is its caller's entry slot (`Kont.pin.sp`); the last slot holds the boot return address.
  It rides beside `StackW` in `wholeChecked`'s `Stack` parameter (agreed with LV, 12-22).
* `FrameChain.keep`: kept by any step that leaves the words at and above `a` alone.
* `gcChain_of_frameChain`: at a call with a safepoint, whose SP is the body of the activation
  entered at `a`, the frames are the collector's walk, given the object's rows (`RowsOf`).
-/

namespace BeamcProofs.RouteB.Checker.FrameChain

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.CutWhole (Kont)

variable {World : Type}

/-- **The pending frames in memory**, from the entry slot `a` of the activation above them. -/
def FrameChain (arch : Arch) (prog : Prog) (stackTop : Nat) (mem : Memory) :
    Nat → List (Kont World) → List MachFrame → Prop
  | a, [], [] => a + 8 ≤ stackTop ∧ mem.read64 (BitVec.ofNat 64 a) = prog.entryRet
  | a, k :: ks, fr :: frs =>
    a + 8 ≤ stackTop ∧ fr.sp.toNat = a ∧ mem.read64 fr.sp = prog.retAddr fr.func fr.retOp ∧
      (∃ pc, fr.retOp = pc + 1 ∧ SafepointCallAt prog fr.func pc) ∧
      k.pin.sp.toNat = a + arch.raPush + prog.frameSize fr.func ∧
      FrameChain arch prog stackTop mem k.pin.sp.toNat ks frs
  | _, _, _ => False

/-- **Kept by a step that leaves the words at and above the entry slot alone** (compiled stores go
below the entry SP, `writes_outside_frame`; a runtime row by its own facts). -/
theorem FrameChain.keep {arch : Arch} {prog : Prog} {stackTop : Nat} {mem mem' : Memory} :
    ∀ {ks : List (Kont World)} {frs : List MachFrame} {a : Nat},
      FrameChain arch prog stackTop mem a ks frs →
      (∀ p : BitVec 64, a ≤ p.toNat → p.toNat + 8 ≤ stackTop → mem'.read64 p = mem.read64 p) →
      stackTop ≤ 2 ^ 64 → FrameChain arch prog stackTop mem' a ks frs
  | [], [], a, h, same, wrap => by
    obtain ⟨le, ra⟩ := h
    refine ⟨le, ?_⟩
    have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [same _ (by omega) (by omega)]
    exact ra
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | k :: ks, fr :: frs, a, h, same, wrap => by
    obtain ⟨le, sp, ra, safe, next, rest⟩ := h
    refine ⟨le, sp, ?_, safe, next, rest.keep (fun p hp => same p (by omega)) wrap⟩
    rw [same _ (by omega) (by omega)]
    exact ra

/-- **The object's rows** (static facts of the emitted StackMap): a call with a safepoint has the
row of its return point, with the function's frame size and the StackMap's roots; the boot return
address has none. -/
structure RowsOf (prog : Prog) (rows : Nat → Option (Nat × List FLoc)) : Prop where
  row : ∀ g pc, SafepointCallAt prog g pc →
    ∃ l, rows (prog.retAddr g (pc + 1)).toNat = some (prog.frameSize g, l) ∧
      ∃ l', prog.stackRoots g (pc + 1) = some l' ∧ l'.Perm l
  boot : rows prog.entryRet.toNat = none

/-- The frames are the collector's walk from the entry slot. -/
theorem gcWalk_of_frameChain {arch : Arch} {prog : Prog} {stackTop : Nat} {mem : Memory}
    {rows : Nat → Option (Nat × List FLoc)} (ro : RowsOf prog rows) :
    ∀ {ks : List (Kont World)} {frs : List MachFrame} {a : Nat},
      FrameChain arch prog stackTop mem a ks frs → GcWalk arch prog rows mem a frs
  | [], [], a, h => by
    show rows (mem.read64 (BitVec.ofNat 64 a)).toNat = none
    rw [h.2]; exact ro.boot
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | k :: ks, fr :: frs, a, h => by
    obtain ⟨-, sp, ra, ⟨pc, hpc, safe⟩, next, rest⟩ := h
    obtain ⟨l, hr, l', hl, perm⟩ := ro.row fr.func pc safe
    refine ⟨sp, ra, prog.frameSize fr.func, l, by rw [hpc]; exact hr,
      ⟨l', by rw [hpc]; exact hl, perm⟩, ?_⟩
    rw [← next]
    exact gcWalk_of_frameChain ro rest

/-- **`GcChain` at a call with a safepoint**: the activation entered at `a` is in its body
(`SP + frameSize = a`), and its pending frames chain from `a`. -/
theorem gcChain_of_frameChain {arch : Arch} {prog : Prog}
    {rows : Nat → Option (Nat × List FLoc)} (ro : RowsOf prog rows) {s : MachEv.State World}
    {pc a : Nat} {ks : List (Kont World)} (safe : SafepointCallAt prog s.func pc)
    (body : (s.m.regs arch.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain arch prog s.stackTop.toNat s.m.mem a ks s.frames) :
    GcChain arch prog rows pc s := by
  obtain ⟨l, hr, l', hl, perm⟩ := ro.row s.func pc safe
  refine ⟨prog.frameSize s.func, l, hr, ⟨l', hl, perm⟩, ?_⟩
  rw [body]
  exact gcWalk_of_frameChain ro h

end BeamcProofs.RouteB.Checker.FrameChain
