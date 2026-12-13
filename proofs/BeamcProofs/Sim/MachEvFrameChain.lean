import BeamcProofs.Sim.MachEv

/-!
# The stack chain beamrt's collector walks (owner K2; preservation P1)

beamrt's collector walks the native stack (`crates/beamrt/src/gc.rs`, `next_frame`): from the
return address the runtime call pushed it looks the row up by address, steps over that row's
`frame_size` and the return address slot to the next return address, and stops at the first
address without a row (the boot landing `Prog.entryRet`). `MachEv` keeps the activations as
`frames` (function, return op, the callee's entry SP); `FrameChain` says the two agree: each
frame's entry SP holds its return address, consecutive frames are one frame size and one return
address slot apart, each returns past a call with a safepoint (`SafepointCallAt`: its row is
the one `ProgOfImage` pins), and the slot above the outermost frame holds `entryRet`. `CurLink` ties the
current activation to the chain: its SP plus its frame size is the next frame's entry SP.

THUNK-RETURN (`ThunkReturnX86`) asks for both at a runtime call; the chain is kept by every
`MachEv` edge of a program whose writes miss the return address slots (P1, as `reach_mem`).
-/

namespace BeamcProofs.Sim.MachEv

variable {W : Type}

/-- `mach::NO_SAFEPOINT` (`u32::MAX`): a call that records no safepoint (the inline-BIF thunk
calls, `mach/inline_bif.rs`), which `meta::op_safepoint` skips. -/
def noSafepoint : Nat := 2 ^ 32 - 1

/-- Op `k` of `g` is a call (`CallFunc` / `CallInd` / `CallRt`) with a safepoint: its return
point is where `machRoots` reads roots (the collecting call's `pc + 1`, a frame's `retOp`).
`GrowStack` has no safepoint and its row does not collect; a `NO_SAFEPOINT` call is a runtime
thunk call that pushes no frame, and `CallSiteOk` refuses to collect at it
(`machStackRoots` is `none` there). -/
def SafepointCallAt (prog : Prog) (g k : Nat) : Prop :=
  ((∃ f n, prog.opAt g k = some (.CallFunc f n) ∧ n.val ≠ noSafepoint) ∨
    (∃ r n, prog.opAt g k = some (.CallInd r n) ∧ n.val ≠ noSafepoint) ∨
    (∃ s n, prog.opAt g k = some (.CallRt s n) ∧ n.val ≠ noSafepoint))

/-- The chain from the entry SP `a` of an activation whose callers are `frames`
(`raPush`-byte return address slots, x86-64: 8). -/
def ChainFrom (arch : Arch) (prog : Prog) (mem : Memory) : Nat → List MachFrame → Prop
  | a, [] => mem.read64 (BitVec.ofNat 64 a) = prog.entryRet
  | a, fr :: rest =>
    fr.sp.toNat = a ∧ mem.read64 fr.sp = prog.retAddr fr.func fr.retOp ∧
      (∃ k, fr.retOp = k + 1 ∧ SafepointCallAt prog fr.func k) ∧
      ChainFrom arch prog mem (a + arch.raPush + prog.frameSize fr.func) rest

/-- **The frames are the native stack chain**, from the current activation's entry SP `entrySp`
(at boot, the boot SP, whose slot holds `entryRet`). -/
def FrameChain (arch : Arch) (prog : Prog) (entrySp : Nat) (s : State W) : Prop :=
  ChainFrom arch prog s.m.mem entrySp s.frames

/-- **The current activation's frame is set up**: its SP plus its frame size is its entry SP. -/
def CurLink (arch : Arch) (prog : Prog) (entrySp : Nat) (s : State W) : Prop :=
  (s.m.regs arch.spReg).toNat + prog.frameSize s.func = entrySp

end BeamcProofs.Sim.MachEv
