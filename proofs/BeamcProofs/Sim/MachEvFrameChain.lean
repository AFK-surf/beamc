import BeamcProofs.Sim.MachEvLanding
import BeamcProofs.Sim.LimitKeep

/-!
# The stack walk beamrt's collector makes (owner K2; preservation G4-try / P1)

beamrt's collector walks the native stack (`crates/beamrt/src/gc.rs`, `next_frame`): from the
return address the runtime call pushed it looks the row up by address (`rows`: return address ↦
the row's `frame_size` and roots), steps over that `frame_size` and the return-address slot to the
next return address, and stops at the first address without a row (the boot landing). `GcChain`
says `MachEv`'s `frames` are exactly that walk, row by row: each frame's entry SP is the next slot,
holds its return address, has a row there, and its `stackRoots` are the row's roots (up to order);
after the last frame the walk stops. It is the walk itself, with no list of which ops push frames:
which return points have rows is a fact of the object and the validator, used where `GcChain` is
proved (G4-try), not in the definition.
-/

namespace BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std beamc_core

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

/-- The walk from the return-address slot `a` over the callers `frames`. -/
def GcWalk (arch : Arch) (prog : Prog) (rows : Nat → Option (Nat × List FLoc)) (mem : Memory) :
    Nat → List MachFrame → Prop
  | a, [] => rows (mem.read64 (BitVec.ofNat 64 a)).toNat = none
  | a, fr :: rest =>
    fr.sp.toNat = a ∧ mem.read64 fr.sp = prog.retAddr fr.func fr.retOp ∧
      ∃ fs l, rows (prog.retAddr fr.func fr.retOp).toNat = some (fs, l) ∧
        (∃ l', prog.stackRoots fr.func fr.retOp = some l' ∧ l'.Perm l) ∧
        GcWalk arch prog rows mem (a + arch.raPush + fs) rest

/-- **At the runtime call op `pc` of `ms`'s function, the frames are the collector's walk**: it
starts at the return address the call pushes (op `pc + 1`, slot `SP - raPush`), whose row is this
function's. -/
def GcChain (arch : Arch) (prog : Prog) (rows : Nat → Option (Nat × List FLoc)) (pc : Nat)
    (ms : State W) : Prop :=
  ∃ fs l, rows (prog.retAddr ms.func (pc + 1)).toNat = some (fs, l) ∧
    (∃ l', prog.stackRoots ms.func (pc + 1) = some l' ∧ l'.Perm l) ∧
    GcWalk arch prog rows ms.m.mem ((ms.m.regs arch.spReg).toNat + fs) ms.frames

/-- **The callers' roots in memory lie in the live stack** `[SP, stackTop)` (G4-try, 12-13): the
collector relocates them (`machRoots`' frame part, `frameLoc`: a caller's StackMap slot, or the
save slot of a younger frame holding a caller's CSR root), so none may alias the word the `call`
pushes at `SP - raPush`; a slot past `stackTop` could wrap onto it and leave `Relocated` without
successor. -/
def RootsInStack (arch : Arch) (prog : Prog) (s : State W) : Prop :=
  ∀ p ∈ s.frames.zipIdx, ∀ x ∈ (prog.stackRoots p.1.func p.1.retOp).getD [], ∀ a,
    frameLoc arch prog s p.2 (p.1.sp + BitVec.ofNat 64 arch.raPush) x = .slot a →
    (s.m.regs arch.spReg).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.stackTop.toNat

/-- **The current frame's root slots at the call op `pc` lie below `stackTop`** (G4-try P1b, 12-13):
`SP + off` for each slot root of the call's return point (`machRoots`' first part); past
`stackTop` such a slot could wrap onto a `ctx` word the runtime writes (`x_regs[0]`) and leave
`Relocated` without successor. A real frame's slots are in `[SP, SP + frameSize)` (the certificate's
`RootsInFrame`) and the frame lies in the stack. -/
def CurRootsInStack (arch : Arch) (prog : Prog) (pc : Nat) (s : State W) : Prop :=
  ∀ off, FLoc.slot off ∈ (prog.stackRoots s.func (pc + 1)).getD [] →
    (s.m.regs arch.spReg).toNat + off + 8 ≤ s.stackTop.toNat

/-- No frames, no caller root slots. -/
theorem RootsInStack.of_nil {arch : Arch} {prog : Prog} {s : State W} (h : s.frames = []) :
    RootsInStack arch prog s := by
  intro p hp; simp [h] at hp

/-- **At a collecting runtime call, the frames are the collector's walk**, looking past `Label`s
(`nextNonLabel`, the first hop's block `Label* op`, as `StoreKept`), on a running state, and the callers' root slots
lie in the live stack (`RootsInStack`), the current frame's below `stackTop` (`CurRootsInStack`). -/
def ChainHere (arch : Arch) (prog : Prog) (tbl : AbiTable W) (rows : Nat → Option (Nat × List FLoc))
    (s : State W) : Prop :=
  s.outcome = .running →
  ∀ ops, prog.funcs[s.func]? = some ops → ∀ c, tbl.calleeAt prog s.func (nextNonLabel ops s.m.pc) = some c →
    (tbl.row c).collects = true → GcChain arch prog rows (nextNonLabel ops s.m.pc) s ∧
      RootsInStack arch prog s ∧ CurRootsInStack arch prog (nextNonLabel ops s.m.pc) s

/-- **At a runtime call ahead, the state is in the called row's domain** (`RowSem.pre`,
`THUNK-RETURN-ROWPRE`), looking past `Label`s as `ChainHere`. The second hop gives it where it
gives `ChainHere` (K2); `rtSite_plan` hands it to `THUNK-RETURN`. -/
def PreHere (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  s.outcome = .running →
  ∀ ops, prog.funcs[s.func]? = some ops → ∀ c, tbl.calleeAt prog s.func (nextNonLabel ops s.m.pc) = some c →
    (tbl.row c).sem.pre arch abi prog s

/-- The off-heap words and the binaries are in machine memory and apart from the young
generation, the stack and `ctx` (`OffInMem`, `OffSeparated`, `BinsInMem`, `BinsSeparated`): what the
return landing reads (`ReturnLandingX86.repr` / `exitSound`), and where a runtime row may lay out
its result at the heap top without moving an old-generation or binary word (`R-RT-SEPARATED`; V5
12-14). `Init` has all four and every `MachEv` edge keeps them (`relSeg_mem`); the second hop gives
them on its related states (P1 `w` with V2 `reach_mem`), like `LandingVal`. The overflow x registers
(`XExtraSep`, also `Init`'s and kept by every edge, `machEvStep_xsep`) ride along: an x-entry stub
past six parameters shifts arguments into them (`XENTRY-SHIFT`, `xentryOutX86_post`). -/
def InMem (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  (OffInMem prog s ∧ OffSeparated abi prog s) ∧ (BinsInMem s ∧ BinsSeparated abi s) ∧
    XExtraSep abi prog s

/-- **The first hop's guard**: the second hop's `GuardL`, the collector's walk at collecting
runtime calls, the called row's domain at runtime calls (`PreHere`, `THUNK-RETURN-ROWPRE`), and the
heap the landing reads in memory. -/
def GuardLC (arch : Arch) (mabi : Abi) (prog : Prog) (tbl : AbiTable W)
    (rows : Nat → Option (Nat × List FLoc)) (s : State W) : Prop :=
  GuardL arch mabi prog tbl s ∧
    (ChainHere arch prog tbl rows s ∧ PreHere arch mabi prog tbl s ∧ InMem mabi prog s ∧
      LimitOk mabi s)

/-- **`GuardLC` with the first hop's guard** (`GuardHop`, no ban on `CallInd`): what the x86-64 first
hop is stated with (CUT-CALLXRET-PLAN). The narrow build's `GuardLC` gives it; a CUT run, whose
`GuardLC` is false at the T8 call's `CallInd`, gives it directly (CUT-P-GUARD). -/
def GuardHopLC (arch : Arch) (mabi : Abi) (prog : Prog) (tbl : AbiTable W)
    (rows : Nat → Option (Nat × List FLoc)) (s : State W) : Prop :=
  GuardHopL arch mabi prog tbl s ∧
    (ChainHere arch prog tbl rows s ∧ PreHere arch mabi prog tbl s ∧ InMem mabi prog s ∧
      LimitOk mabi s)

theorem GuardHopLC.of_guardLC {arch : Arch} {mabi : Abi} {prog : Prog} {tbl : AbiTable W}
    {rows : Nat → Option (Nat × List FLoc)} {s : State W} (h : GuardLC arch mabi prog tbl rows s) :
    GuardHopLC arch mabi prog tbl rows s :=
  ⟨⟨GuardHop.of_guard h.1.1, h.1.2⟩, h.2⟩

/-- A `Label` step keeps `ChainHere` (only the pc moves). -/
theorem ChainHere.label {arch : Arch} {prog : Prog} {tbl : AbiTable W}
    {rows : Nat → Option (Nat × List FLoc)} {ms : State W} {ops : List mach.MachOp} {l : Std.U32}
    (hf : prog.funcs[ms.func]? = some ops) (hop : ops[ms.m.pc]? = some (.Label l))
    (ch : ChainHere arch prog tbl rows ms) : ChainHere arch prog tbl rows { ms with m := ms.m.adv } := by
  intro run ops' hf' c hc hcol
  rw [hf] at hf'; cases hf'
  simp only [MState.adv] at hc ⊢
  rw [nextNonLabel_label hop] at hc ⊢
  exact ch run ops hf c hc hcol

/-- `RowSem.pre` reads no pc: it is the same after the pc moves on. -/
theorem RowSem.pre_adv {arch : Arch} {abi : Abi} {prog : Prog} (sem : RowSem) (ms : State W) :
    sem.pre arch abi prog { ms with m := ms.m.adv } ↔ sem.pre arch abi prog ms := by
  cases sem <;> (try cases ‹MfaSrc›) <;> try exact Iff.rfl
  simp only [RowSem.pre, bsCreateBinXArgs_adv]
  exact Iff.rfl

/-- `PreHere` survives a `Label` (the op ahead and every word `RowSem.pre` reads are the same). -/
theorem PreHere.label {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {ms : State W}
    {ops : List mach.MachOp} {l : Std.U32}
    (hf : prog.funcs[ms.func]? = some ops) (hop : ops[ms.m.pc]? = some (.Label l))
    (ph : PreHere arch abi prog tbl ms) : PreHere arch abi prog tbl { ms with m := ms.m.adv } := by
  intro run ops' hf' c hc
  rw [hf] at hf'; cases hf'
  simp only [MState.adv] at hc
  rw [nextNonLabel_label hop] at hc
  exact (RowSem.pre_adv _ ms).mpr (ph run ops hf c hc)

end BeamcProofs.Sim.MachEv
