import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.Checker.RunFrames

/-!
# A call site's frames, from the run (`CUT-P-CALLEE`'s `call`; P1; x86-64)

The stack relation is pushed at a call with three facts of the frames (`CalleeRun.stackK_push`): the
activation chain (`ChainUp`), the frame up (`FrameUp`), and where the calling frame lies below its own
pending caller (`AtCall`). `CalleeFrame.atCall_of_offset` takes the last from the producer's offset and the
activation's pinned entry SP, which the stack relation does not carry. All three hold of the machine's run
by itself: `RunFrames.FrInv` holds at every running state from boot, and its chain has every pending frame's
recorded SP.

* `chainUp_of_run`, `chainUp_flat`, `frameUp_of_run`, `atCall_of_run`: at a call that pushes a frame;
* `down_of_run`: where the frame is down (a `Ret`, a tail jump), SP is the entry SP the pending call left.
-/

namespace BeamcProofs.RouteB.Checker.RunSites

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.RunFrames

variable {W : Type} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}

/-- The run's frames are a chain of activations. -/
theorem chain_of_frameChain {top : Nat} {mem : Memory} : ∀ {frs : List MachFrame} {a : Nat},
    FrameChain Arch.x86 prog top mem a frs → Chain Arch.x86 prog top a frs
  | [], _, h => h.1
  | _ :: _, _, h => ⟨h.2.1, chain_of_frameChain h.2.2.2.2⟩

/-- **The activation chain at a state whose frame is up.** -/
theorem chainUp_of_run (st : RunStatic prog tbl dep) {t : MachEv.State W} (I : FrInv abi prog tbl dep t)
    (up : dep t.func t.m.pc = true) : ChainUp Arch.x86 prog t := by
  have ea := entrySlot_up (prog := prog) up
  have al := I.align (entrySlot prog dep t) (by cases t.frames <;> simp [slots])
  have fa := (st.cs.frameAlign t.func).resolve_left (st.up _ _ up)
  exact ⟨by omega, by rw [← ea]; exact chain_of_frameChain I.chain⟩

/-- `chainUp_of_run` where the frame is up, or the function has none. -/
theorem chainUp_flat (st : RunStatic prog tbl dep) {t : MachEv.State W} (I : FrInv abi prog tbl dep t)
    (up : dep t.func t.m.pc = true ∨ prog.frameSize t.func = 0) : ChainUp Arch.x86 prog t := by
  rcases up with up | h0
  · exact chainUp_of_run st I up
  have ea : entrySlot prog dep t = (t.m.regs Arch.x86.spReg).toNat + prog.frameSize t.func := by
    simp [entrySlot, h0]
  have al := I.align (entrySlot prog dep t) (by cases t.frames <;> simp [slots])
  exact ⟨by omega, by rw [← ea]; exact chain_of_frameChain I.chain⟩

theorem frameUp_of_run {t : MachEv.State W} (I : FrInv abi prog tbl dep t)
    (up : dep t.func t.m.pc = true) : FrameUp Arch.x86 prog t :=
  .inl (I.entered up)

/-- The entry slot of an activation called at `s` is one return address below `s`'s SP. -/
theorem entrySlot_of_run {s t : MachEv.State W} (I : FrInv abi prog tbl dep t)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1,
      s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush⟩ :: s.frames) :
    entrySlot prog dep t = (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush).toNat ∧
      entrySlot prog dep t + 8 = (s.m.regs Arch.x86.spReg).toNat := by
  have ch := I.chain
  have ht := t.stackTop.isLt
  have hs := (s.m.regs Arch.x86.spReg).isLt
  rw [hfr] at ch
  obtain ⟨le, sp, -⟩ := ch
  have e8 : Arch.x86.raPush = 8 := rfl
  simp only at sp
  refine ⟨sp.symm, ?_⟩
  rw [e8, BitVec.toNat_sub, BitVec.toNat_ofNat] at sp
  omega

/-- **A call site against its own pending caller `s`** (`AtCall`), from the run alone. -/
theorem atCall_of_run {s t : MachEv.State W} (I : FrInv abi prog tbl dep t)
    (up : dep t.func t.m.pc = true)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1,
      s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush⟩ :: s.frames)
    (top : t.stackTop = s.stackTop) : AtCall Arch.x86 prog s t := by
  have ea := entrySlot_up (prog := prog) up
  have e := (entrySlot_of_run I hfr).2
  have e8 : Arch.x86.raPush = 8 := rfl
  exact ⟨frameUp_of_run I up, by omega, top⟩

/-- `atCall_of_run` where the frame is up or the function has none. -/
theorem atCall_of_frame (st : RunStatic prog tbl dep) (fc : FrameCert Arch.x86 prog) {s t : MachEv.State W}
    (I : FrInv abi prog tbl dep t) (up : dep t.func t.m.pc = true ∨ prog.frameSize t.func = 0)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1,
      s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush⟩ :: s.frames)
    (top : t.stackTop = s.stackTop) : AtCall Arch.x86 prog s t := by
  rcases up with up | h0
  · exact atCall_of_run I up hfr top
  have down : dep t.func t.m.pc = false := by
    cases h : dep t.func t.m.pc with
    | false => rfl
    | true => exact absurd h0 (st.up _ _ h)
  have ea := entrySlot_down (prog := prog) down
  have e := (entrySlot_of_run I hfr).2
  have e8 : Arch.x86.raPush = 8 := rfl
  exact ⟨.inr (fc.noSave0 _ h0), by omega, top⟩

/-- **Where the frame is down, SP is the entry SP** the pending call at `s` left. -/
theorem down_of_run {s t : MachEv.State W} (I : FrInv abi prog tbl dep t)
    (down : dep t.func t.m.pc = false)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1,
      s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush⟩ :: s.frames) :
    t.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush := by
  apply BitVec.eq_of_toNat_eq
  rw [← entrySlot_down (prog := prog) down]
  exact (entrySlot_of_run I hfr).1

/-- A call that pushes a frame is made with the frame up. -/
theorem up_of_push (st : RunStatic prog tbl dep) {g k : Nat}
    (hop : (∃ f n, prog.opAt g k = some (.CallFunc f n)) ∨ ∃ r n, prog.opAt g k = some (.CallInd r n)) :
    dep g k = true := by
  rcases hop with ⟨f, n, h⟩ | ⟨r, n, h⟩
  · exact st.depth.callFunc _ _ _ _ h
  · exact st.depth.callInd _ _ _ _ h

end BeamcProofs.RouteB.Checker.RunSites
