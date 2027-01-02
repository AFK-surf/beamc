import BeamcProofs.RouteB.Checker.StepReady
import BeamcProofs.Sim.MachToIsa.SpillReadWrite
import BeamcProofs.Sim.BinsKeep
import BeamcProofs.Top.NativeFrameDepth

/-!
# The pending frames along a `MachEv` run (K2, CUT-P-GUARD; x86-64)

SITE and FRAMES of CUT-P-GUARD, proved by induction on the machine's own steps: no walk state is
read, so the states between two walk boundaries (GUARD-MID) need nothing of their own.

* `RunStatic prog tbl dep`: the static facts, each checked op by op of every function: the frame-depth
  table `dep` (`FRAME-DEPTH`, reason 61), SP and `ctx` pinned (62), the frame ops carry the function's
  frame (61), a runtime call of a framed function runs with the frame up, a call that pushes a frame
  or may collect names a safepoint, and a `TailJmpInd` follows a `FrameExit`;
* `FrInv prog dep s`: at a running state, SP is the entry slot `entrySlot`, less the frame when it is
  up; the pending frames chain from it (`FrameChain`); `ctx` is in its register;
* `FrInv.step`: every edge keeps it, when a `Store` leaves the words from the entry slot up alone
  (`StoreLow`, the checker's `writes_outside_frame`) and the walk meets no `DivRem`.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.RunFrames

open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (FrameDepth PinnedSafe DepthKeeping)
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.FrameRoots
open BeamcProofs.RouteB.Checker.StepClass

variable {W : Type}

/-- **The static facts of a CUT build's program that the frames' induction reads** (x86-64). -/
structure RunStatic (prog : Prog) (tbl : AbiTable W) (dep : Nat → Nat → Bool) : Prop where
  cs : CutStatic prog
  depth : FrameDepth prog dep
  /-- The table is `false` in a function without a frame. -/
  up : ∀ g k, dep g k = true → prog.frameSize g ≠ 0
  /-- A frame op carries the function's frame. -/
  frameOp : ∀ g k fr, (prog.opAt g k = some (.FrameEnter fr) ∨ prog.opAt g k = some (.FrameExit fr)) →
    fr.val = prog.frameSize g
  /-- No local op writes SP or `ctx`. -/
  pinned : PinnedSafe [4, 15] prog
  /-- A runtime call of a framed function runs with the frame up. -/
  callRt : ∀ g k sym n, prog.opAt g k = some (.CallRt sym n) → prog.frameSize g ≠ 0 → dep g k = true
  /-- A call that pushes a frame names a safepoint, with a StackMap row. -/
  pushRoots : ∀ g k, ((∃ f n, prog.opAt g k = some (.CallFunc f n) ∧ tbl.thunkOf f.val = none) ∨
      (∃ r n, prog.opAt g k = some (.CallInd r n))) →
    SafepointCallAt prog g k ∧ (prog.stackRoots g (k + 1)).isSome
  /-- So does a runtime call that may collect, and `Send`, which the checker compares as a barrier. -/
  rowRoots : ∀ g k c, tbl.calleeAt prog g k = some c → ((tbl.row c).collects = true ∨ c = .rt .Send) →
    SafepointCallAt prog g k ∧ (prog.stackRoots g (k + 1)).isSome
  /-- Only `CallRt RecvWait` polls (`resumes = .poll`), never any other callee. -/
  pollOnlyRecvWait : ∀ g k c, tbl.calleeAt prog g k = some c →
    (tbl.row c).resumes = .poll → c = .rt .RecvWait ∧ ∃ n, prog.opAt g k = some (.CallRt .RecvWait n)
  /-- An indirect tail jump follows a `FrameExit`. -/
  tail : ∀ g k r, prog.opAt g k = some (.TailJmpInd r) →
    ∃ j n, k = j + 1 ∧ prog.opAt g j = some (.FrameExit n)

/-- At any non-`RecvWait` call site, no callee resumes with `.poll`. -/
theorem RunStatic.noPoll_at {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
    (st : RunStatic prog tbl dep) {g k : Nat}
    (h : ∀ n, prog.opAt g k ≠ some (.CallRt .RecvWait n)) :
    ∀ c, tbl.calleeAt prog g k = some c → (tbl.row c).resumes ≠ .poll := by
  intro c hc hp
  obtain ⟨-, n, hop⟩ := st.pollOnlyRecvWait g k c hc hp
  exact h n hop

/-- At a call site whose op is known not to be `CallRt RecvWait`, no callee resumes with `.poll`. -/
theorem RunStatic.noPoll_at_of {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
    (st : RunStatic prog tbl dep) {g k : Nat} {op : mach.MachOp}
    (hop : prog.opAt g k = some op) (hne : ∀ n, op ≠ .CallRt .RecvWait n) :
    ∀ c, tbl.calleeAt prog g k = some c → (tbl.row c).resumes ≠ .poll :=
  st.noPoll_at fun n h => hne n (Option.some.inj (hop.symm.trans h))

/-- **The runtime table's facts**: no row other than `.rtBs` (`BsStartMatch` / `BsMatch`, which write
their caller's 32-byte frame slot) writes a stack slot of its own, and neither the stack growth nor
`BifCmp` collects. -/
structure TblFacts (tbl : AbiTable W) : Prop where
  noSlots : ∀ c m, c ≠ .rt .BsStartMatch → c ≠ .rt .BsMatch → (tbl.row c).writtenSlots m = []
  bsWritten : ∀ c m, c = .rt .BsStartMatch ∨ c = .rt .BsMatch →
    (tbl.row c).writtenSlots m = [(Arch.x86.arg m 1, 32)]
  bsSem : ∀ c, c = .rt .BsStartMatch ∨ c = .rt .BsMatch →
    (tbl.row c).sem = .bsStartMatch ∨ (tbl.row c).sem = .bsMatch
  grow : (tbl.row .grow).collects = false
  bifCmp : (tbl.row (.rt .BifCmp)).collects = false

/-- **The entry slot of the current activation**: SP, plus the frame when it is up. -/
def entrySlot (prog : Prog) (dep : Nat → Nat → Bool) (s : MachEv.State W) : Nat :=
  (s.m.regs Arch.x86.spReg).toNat + if dep s.func s.m.pc then prog.frameSize s.func else 0

/-- A runtime row at `s` never writes at or above `entrySlot prog dep s` (a `.rtBs` row writes only its
32-byte frame slot strictly below the save area and `entrySlot`). -/
theorem not_written_above {abi : MachEv.Abi} {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (tf : TblFacts tbl) {c : Callee} (hc : tbl.calleeAt prog s.func s.m.pc = some c)
    (sat : RowSat Arch.x86 abi prog runtime tbl.signals (tbl.row c) s tr s')
    {a : Nat} (ha : entrySlot prog dep s ≤ a) : ¬ Written (tbl.row c) s.m a := by
  intro hw
  by_cases hbs : c = .rt .BsStartMatch ∨ c = .rt .BsMatch
  · unfold RowSat at sat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hold, -⟩ := sat
    have hub : (Arch.x86.arg s.m 1).toNat + 32 +
        8 * ((prog.saved Arch.x86 s.func).length + (if Arch.x86.lr.isSome then 1 else 0)) ≤
        (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func ∧
        (s.m.regs Arch.x86.spReg).toNat ≤ (Arch.x86.arg s.m 1).toNat := by
      rcases tf.bsSem c hbs with hs | hs
      · rw [hs] at hold
        exact ⟨hold.2.2.2.2.1, hold.2.2.2.1⟩
      · rw [hs] at hold
        exact ⟨hold.2.2.2.2.1, hold.2.2.2.1⟩
    have hfs : prog.frameSize s.func ≠ 0 := by omega
    have hd : dep s.func s.m.pc = true := by
      unfold AbiTable.calleeAt at hc
      split at hc
      · rename_i sym n hop
        exact st.callRt _ _ _ _ hop hfs
      · cases hc
        rcases hbs with h | h <;> cases h
      · rename_i g n hop
        cases ht : tbl.thunkOf g.val with
        | none => rw [ht] at hc; cases hc
        | some t => rw [ht] at hc; cases hc; rcases hbs with h | h <;> cases h
      · cases hc
    have he : entrySlot prog dep s = (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func := by
      unfold entrySlot; rw [hd]; simp
    obtain ⟨base, len, hmem, hlo, hhi⟩ := hw
    rw [tf.bsWritten c s.m hbs] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    omega
  · push_neg at hbs
    obtain ⟨base, len, hmem, -⟩ := hw
    rw [tf.noSlots c s.m hbs.1 hbs.2] at hmem
    cases hmem

/-- A runtime row at `s` never writes a callee CSR save slot of `s.func` (at offset `o` inside the
frame's save area, i.e. `frameSize - saveBytes ≤ o`). -/
theorem not_written_save {abi : MachEv.Abi} {s s' : MachEv.State W} {tr : Trace}
    (tf : TblFacts tbl) {c : Callee}
    (sat : RowSat Arch.x86 abi prog runtime tbl.signals (tbl.row c) s tr s')
    {a o : Nat} (hb : a = (s.m.regs Arch.x86.spReg).toNat + o)
    (ho : prog.frameSize s.func -
      8 * ((prog.saved Arch.x86 s.func).length + (if Arch.x86.lr.isSome then 1 else 0)) ≤ o) :
    ¬ Written (tbl.row c) s.m a := by
  intro hw
  by_cases hbs : c = .rt .BsStartMatch ∨ c = .rt .BsMatch
  · unfold RowSat at sat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hold, -⟩ := sat
    have hub : (Arch.x86.arg s.m 1).toNat + 32 +
        8 * ((prog.saved Arch.x86 s.func).length + (if Arch.x86.lr.isSome then 1 else 0)) ≤
        (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func := by
      rcases tf.bsSem c hbs with h | h
      · rw [h] at hold; exact hold.2.2.2.2.1.1
      · rw [h] at hold; exact hold.2.2.2.2.1
    obtain ⟨base, len, hmem, hblo, hbhi⟩ := hw
    rw [tf.bsWritten c s.m hbs] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    omega
  · push_neg at hbs
    obtain ⟨base, len, hmem, -⟩ := hw
    rw [tf.noSlots c s.m hbs.1 hbs.2] at hmem
    cases hmem

/-- **The frames at a running state** (x86-64). -/
structure FrInv (abi : MachEv.Abi) (prog : Prog) (tbl : AbiTable W) (dep : Nat → Nat → Bool)
    (s : MachEv.State W) : Prop where
  chain : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem (entrySlot prog dep s) s.frames
  low : s.stackLo.toNat ≤ entrySlot prog dep s
  align : ∀ b ∈ slots Arch.x86 prog (entrySlot prog dep s) s.frames, b % 16 = 8
  /-- Each pending frame was pushed by a call that pushes one, and returns to where the frame is up
  and the StackMap has a row. -/
  calls : ∀ fr ∈ s.frames, dep fr.func fr.retOp = true ∧ (prog.stackRoots fr.func fr.retOp).isSome ∧
    ∃ k, fr.retOp = k + 1 ∧ ((∃ f n, prog.opAt fr.func k = some (.CallFunc f n) ∧
      tbl.thunkOf f.val = none) ∨ ∃ r n, prog.opAt fr.func k = some (.CallInd r n))
  ctx : s.m.regs Arch.x86.ctxReg = s.proc.ctxAddr
  entered : dep s.func s.m.pc = true → s.entered = true
  /-- The `ctx` words lie outside the process stack. -/
  ctxOut : ∀ f, CtxReal abi f →
    (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
      ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.stackLo.toNat ∨
        s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)

/-- Every byte `mem'` changes lies below `a` or at or above `top`. -/
def KeepsAbove (a top : Nat) (mem mem' : Memory) : Prop :=
  ∀ p, mem' p ≠ mem p → p.toNat < a ∨ top ≤ p.toNat

/-- **What is owed of a `Store`**: its word lies outside `[entry slot, stackTop)`. -/
def StoreLow (prog : Prog) (dep : Nat → Nat → Bool) (s : MachEv.State W) : Prop :=
  ∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) → ∀ i < 8,
    (s.m.addr b.val off + BitVec.ofNat 64 i).toNat < entrySlot prog dep s ∨
      s.stackTop.toNat ≤ (s.m.addr b.val off + BitVec.ofNat 64 i).toNat

theorem KeepsAbove.refl {a top : Nat} {mem : Memory} : KeepsAbove a top mem mem :=
  fun _ h => absurd rfl h

theorem KeepsAbove.write {a top : Nat} {mem mem' : Memory} (h : KeepsAbove a top mem mem')
    {b w : BitVec 64} (hb : ∀ i < 8, (b + BitVec.ofNat 64 i).toNat < a ∨
      top ≤ (b + BitVec.ofNat 64 i).toNat) : KeepsAbove a top mem (mem'.write64 b w) := by
  intro p hp
  by_cases e : (mem'.write64 b w) p = mem' p
  · rw [e] at hp; exact h p hp
  · obtain ⟨i, hi, rfl⟩ := write64_changed e
    exact hb i hi

theorem KeepsAbove.read {a top b : Nat} {mem mem' : Memory} (h : KeepsAbove a top mem mem')
    (lo : a ≤ b) (hi : b + 8 ≤ top) (wrap : top < 2 ^ 64) :
    mem'.read64 (BitVec.ofNat 64 b) = mem.read64 (BitVec.ofNat 64 b) :=
  read64_congr fun i hi' => by
    by_contra hne
    have e : (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat = b + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have := h _ hne
    rw [e] at this
    omega

theorem KeepsAbove.chain {prog : Prog} {a top : Nat} {mem mem' : Memory} {frs : List MachFrame}
    (h : KeepsAbove a top mem mem') (wrap : top < 2 ^ 64)
    (ch : FrameChain Arch.x86 prog top mem a frs) : FrameChain Arch.x86 prog top mem' a frs :=
  ch.keep wrap fun _ hb ht => h.read (slots_ge hb) ht wrap

/-- A stack word below `a` is outside `[a, top)`, byte by byte. -/
theorem below_bytes {b : BitVec 64} {a top : Nat} (h : b.toNat + 8 ≤ a) (ha : a < 2 ^ 64) :
    ∀ i < 8, (b + BitVec.ofNat 64 i).toNat < a ∨ top ≤ (b + BitVec.ofNat 64 i).toNat := by
  intro i hi
  left
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The callers' roots lie strictly inside the frames -/

/-- A body word of a pending frame is no return-address slot. -/
theorem body_not_slot {prog : Prog} {top : Nat} {mem : Memory} :
    ∀ {frs : List MachFrame} {a : Nat}, FrameChain Arch.x86 prog top mem a frs →
      ∀ fr ∈ frs, ∀ c ∈ slots Arch.x86 prog a frs,
        c ≤ fr.sp.toNat ∨ fr.sp.toNat + 8 + prog.frameSize fr.func ≤ c
  | [], _, _, _, hm, _, _ => by simp at hm
  | f :: frs, a, h, fr, hm, c, hc => by
    obtain ⟨-, sp, -, -, rest⟩ := h
    have e8 : Arch.x86.raPush = 8 := rfl
    simp only [slots, List.mem_cons] at hc
    rcases List.mem_cons.mp hm with rfl | hm
    · rcases hc with rfl | hc
      · left; omega
      · right; have := slots_ge hc; omega
    · rcases hc with rfl | hc
      · left; have := (frame_bounds rest fr hm).1; omega
      · exact body_not_slot rest fr hm c hc

/-- **Where a caller's root in memory lies**: in the body of a pending frame, or of the current one. -/
theorem callerRoot_body {prog : Prog} (ff : FrameFacts prog) {s : MachEv.State W} {a : Nat}
    (body : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a s.frames)
    {p : MachFrame × Nat} (hp : p ∈ s.frames.zipIdx) {x : FLoc}
    (hx : x ∈ (prog.stackRoots p.1.func p.1.retOp).getD []) {b : BitVec 64}
    (hb : frameLoc Arch.x86 prog s p.2 (p.1.sp + BitVec.ofNat 64 Arch.x86.raPush) x = .slot b) :
    (∃ fr ∈ s.frames, fr.sp.toNat + 8 ≤ b.toNat ∧
        b.toNat + 8 ≤ fr.sp.toNat + 8 + prog.frameSize fr.func) ∨
      b.toNat + 8 ≤ a := by
  have top := s.stackTop.isLt
  have entry : a + 8 ≤ s.stackTop.toNat := h.top
  obtain ⟨fr, j⟩ := p
  have hfr : fr ∈ s.frames := by
    rw [List.mem_zipIdx_iff_getElem?] at hp
    exact List.mem_of_getElem? hp
  have base : ∀ f ∈ s.frames, (f.sp + BitVec.ofNat 64 Arch.x86.raPush).toNat = f.sp.toNat + 8 := by
    intro f hf
    obtain ⟨-, hi⟩ := frame_bounds h f hf
    show (f.sp + BitVec.ofNat 64 8).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨lo, hi⟩ := frame_bounds h fr hfr
  cases x with
  | slot off =>
    have hoff : off + 8 ≤ prog.frameSize fr.func := ff.slot hx
    simp only [frameLoc, Loc.slot.injEq] at hb
    subst hb
    refine .inl ⟨fr, hfr, ?_⟩
    rw [BitVec.toNat_add, base fr hfr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  | reg r =>
    simp only [frameLoc] at hb
    split at hb
    case h_2 => cases hb
    rename_i c hc
    cases hb
    obtain ⟨⟨g, bsp⟩, hmem, hs⟩ := List.exists_of_findSome?_eq_some hc
    simp only [youngerFrames, List.mem_append, List.mem_map, List.mem_reverse] at hmem
    rcases hmem with ⟨f, hf, he⟩ | hcur
    · have hf' : f ∈ s.frames := List.mem_of_mem_take hf
      obtain ⟨lo', hi'⟩ := frame_bounds h f hf'
      cases he
      have e := base f hf'
      replace hs : saveSlot Arch.x86 prog f.func (f.sp + BitVec.ofNat 64 Arch.x86.raPush) r =
        some _ := hs
      have := ff.save hs (by omega)
      exact .inl ⟨f, hf', by omega, by omega⟩
    · split at hcur
      · simp only [List.mem_singleton, Prod.mk.injEq] at hcur
        obtain ⟨rfl, rfl⟩ := hcur
        replace hs : saveSlot Arch.x86 prog s.func (s.m.regs Arch.x86.spReg) r = some _ := hs
        have := ff.save hs (by omega)
        exact .inr (by omega)
      · simp at hcur

/-- **No root is a return-address slot**, at a call in the body of the activation. -/
theorem root_not_slot {abi : MachEv.Abi} {prog : Prog} (ff : FrameFacts prog)
    {s : MachEv.State W} {a k liveX : Nat} {wr : CtxField → Bool}
    (body : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a s.frames) (low : s.stackLo.toNat ≤ a)
    (ctxOut : ∀ f, CtxReal abi f →
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.stackLo.toNat ∨
        s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    {b : Nat} (hb : b ∈ slots Arch.x86 prog a s.frames) (hi : b + 8 ≤ s.stackTop.toNat) :
    Loc.slot (BitVec.ofNat 64 b) ∉ machRoots Arch.x86 abi prog s k liveX wr := by
  have top := s.stackTop.isLt
  have ge := slots_ge hb
  have eb : (BitVec.ofNat 64 b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  intro hm
  simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with ((⟨x, hx, e⟩ | ⟨p, hp, x, hx, e⟩) | ⟨f, hf, e⟩) | ⟨i, hi', e⟩
  · cases x with
    | reg r => simp [FLoc.at] at e
    | slot off =>
      have hoff := ff.slot hx
      simp only [FLoc.at, Loc.slot.injEq] at e
      have e' := congrArg BitVec.toNat e
      rw [eb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega),
        Nat.mod_eq_of_lt (by have := h.top; omega)] at e'
      omega
  · rcases callerRoot_body ff body h hp hx e with ⟨fr, hfr, l1, l2⟩ | l
    · rw [eb] at l1 l2
      rcases body_not_slot h fr hfr b hb with c | c <;> omega
    · rw [eb] at l; omega
  · simp only [Loc.slot.injEq] at e
    have hr : CtxReal abi f := by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf.1 with rfl | rfl <;> trivial
    have := ctxOut f hr
    rw [e, eb] at this
    omega
  · simp only [Loc.slot.injEq] at e
    have hr : CtxReal abi (.xReg i) := by
      simp only [List.mem_filter, List.mem_range] at hi'
      show i < abi.xRegs
      omega
    have := ctxOut _ hr
    rw [e, eb] at this
    omega

/-! ## The edges -/

section
variable {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool}
  {runtime : Runtime W}

theorem entrySlot_up {s : MachEv.State W} (h : dep s.func s.m.pc = true) :
    entrySlot prog dep s = (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func := by
  simp [entrySlot, h]

theorem entrySlot_down {s : MachEv.State W} (h : dep s.func s.m.pc = false) :
    entrySlot prog dep s = (s.m.regs Arch.x86.spReg).toNat := by
  simp [entrySlot, h]

/-- A step that keeps the activation and its entry slot. -/
theorem FrInv.same {s s' : MachEv.State W} (I : FrInv abi prog tbl dep s)
    (top : s'.stackTop = s.stackTop) (lo : s'.stackLo = s.stackLo) (fr : s'.frames = s.frames)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr) (ea : entrySlot prog dep s' = entrySlot prog dep s)
    (ch : FrameChain Arch.x86 prog s.stackTop.toNat s'.m.mem (entrySlot prog dep s) s.frames)
    (cr : s'.m.regs Arch.x86.ctxReg = s.m.regs Arch.x86.ctxReg)
    (en : dep s'.func s'.m.pc = true → s'.entered = true) : FrInv abi prog tbl dep s' where
  chain := by rw [top, ea, fr]; exact ch
  low := by rw [lo, ea]; exact I.low
  align := by rw [ea, fr]; exact I.align
  calls := by rw [fr]; exact I.calls
  ctx := by rw [cr, ca]; exact I.ctx
  entered := en
  ctxOut := by rw [top, lo, ca]; exact I.ctxOut

/-- The x-entry stub's writes lie outside `[a, stackTop)`. -/
theorem keepsAbove_xentry {s : MachEv.State W} {a n : Nat} {xWords : Nat → BitVec 64}
    {mem mem' : Memory} (x : XExtraSep abi prog s) (hn : n ≤ abi.xMax)
    (low : s.stackLo.toNat ≤ a)
    (ctxOut : ∀ f, CtxReal abi f →
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
        ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.stackLo.toNat ∨
          s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat))
    (h : KeepsAbove a s.stackTop.toNat mem mem') :
    KeepsAbove a s.stackTop.toNat mem
      (xentryMem Arch.x86 abi s.proc.ctxAddr (ctxWord abi s .xExtra) xWords n mem') := by
  have pin : (ctxWord abi s .xExtra).toNat + 8 * xExtraCap abi = s.stackLo.toNat := x.1
  have hlo := s.stackLo.isLt
  have word : ∀ j, j < n - 6 → ∀ i < 8,
      (xAddr abi s.proc.ctxAddr (ctxWord abi s .xExtra) j + BitVec.ofNat 64 i).toNat < a ∨
        s.stackTop.toNat ≤
          (xAddr abi s.proc.ctxAddr (ctxWord abi s .xExtra) j + BitVec.ofNat 64 i).toNat := by
    intro j hj i hi
    unfold xAddr
    split
    · rename_i hx
      obtain ⟨w, o⟩ := ctxOut (.xReg j) hx
      rw [BitVec.toNat_add (_ + _) _, BitVec.toNat_ofNat i 64, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rename_i hx
      have cap : xExtraCap abi = abi.xMax - abi.xRegs := rfl
      have e : (ctxWord abi s .xExtra + BitVec.ofNat 64 (8 * (j - abi.xRegs))).toNat =
          (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * _) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add (_ + _) _, e, BitVec.toNat_ofNat i 64,
        Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have six : Arch.x86.cArgs.length = 6 := rfl
  unfold xentryMem
  rw [six]
  have all : ∀ j ∈ List.range (n - 6), j < n - 6 := fun j hj => List.mem_range.mp hj
  generalize List.range (n - 6) = l at all
  induction l generalizing mem' with
  | nil => exact h
  | cons j l ih =>
    simp only [List.foldl_cons]
    exact ih (h.write (word j (all j (List.mem_cons_self ..))))
      fun j' hj' => all j' (List.mem_cons_of_mem _ hj')

/-- **A call pushes a frame**: the state in the callee's entry. -/
theorem FrInv.push {s s' : MachEv.State W} (st : RunStatic prog tbl dep) (I : FrInv abi prog tbl dep s)
    {mem₁ : Memory}
    (hop : (∃ f n, prog.opAt s.func s.m.pc = some (.CallFunc f n) ∧ tbl.thunkOf f.val = none) ∨
      ∃ r n, prog.opAt s.func s.m.pc = some (.CallInd r n))
    (room : s.stackLo.toNat + 8 ≤ (s.m.regs Arch.x86.spReg).toNat)
    (top : s'.stackTop = s.stackTop) (lo : s'.stackLo = s.stackLo)
    (fr : s'.frames = ⟨s.func, s.m.pc + 1, s'.m.regs Arch.x86.spReg⟩ :: s.frames)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr) (pc : s'.m.pc = 0)
    (sp : s'.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8)
    (hm₁ : mem₁ = s.m.mem.write64 (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8)
      (prog.retAddr s.func (s.m.pc + 1)))
    (hm : KeepsAbove ((s.m.regs Arch.x86.spReg).toNat - 8) s.stackTop.toNat mem₁ s'.m.mem)
    (cr : s'.m.regs Arch.x86.ctxReg = s.m.regs Arch.x86.ctxReg) : FrInv abi prog tbl dep s' := by
  have hd : dep s.func s.m.pc = true := by
    rcases hop with ⟨f, n, h, -⟩ | ⟨r, n, h⟩
    · exact st.depth.callFunc _ _ _ _ h
    · exact st.depth.callInd _ _ _ _ h
  have hd1 : dep s.func (s.m.pc + 1) = true := by
    rw [← hd]
    rcases hop with ⟨f, n, h, -⟩ | ⟨r, n, h⟩ <;>
      exact st.depth.next _ _ _ h (by unfold DepthKeeping; simp)
  have h0 := st.up _ _ hd
  have ha := entrySlot_up (prog := prog) hd
  have hl := s.stackLo.isLt
  have ht := s.stackTop.isLt
  have hsp := (s.m.regs Arch.x86.spReg).isLt
  have hle := I.chain.top
  have esub : (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8).toNat =
      (s.m.regs Arch.x86.spReg).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ea : entrySlot prog dep s' = (s.m.regs Arch.x86.spReg).toNat - 8 := by
    rw [entrySlot_down (by rw [pc]; exact st.depth.entry _), sp, esub]
  have next : (s.m.regs Arch.x86.spReg).toNat - 8 + 8 + prog.frameSize s.func =
      entrySlot prog dep s := by rw [ha]; omega
  have hal : (prog.frameSize s.func + 8) % 16 = 0 := (st.cs.frameAlign s.func).resolve_left h0
  have k1 : KeepsAbove (entrySlot prog dep s) s.stackTop.toNat s.m.mem mem₁ := by
    rw [hm₁]
    exact KeepsAbove.refl.write (below_bytes (by rw [esub]; omega) (by omega))
  have roots := st.pushRoots _ _ hop
  have walked : WalkedCallAt prog s.func s.m.pc := by
    refine ⟨roots.1, fun n e => ?_⟩
    rcases hop with ⟨_, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h.symm.trans e
  have ch₁ : FrameChain Arch.x86 prog s.stackTop.toNat mem₁ ((s.m.regs Arch.x86.spReg).toNat - 8)
      (⟨s.func, s.m.pc + 1, s'.m.regs Arch.x86.spReg⟩ :: s.frames) := by
    refine ⟨by omega, by rw [sp]; exact esub, ?_, ⟨_, rfl, walked⟩, ?_⟩
    · show mem₁.read64 (s'.m.regs Arch.x86.spReg) = _
      rw [sp, hm₁]
      exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _
    · have e8 : Arch.x86.raPush = 8 := rfl
      show FrameChain Arch.x86 prog _ _ (_ + Arch.x86.raPush + prog.frameSize s.func) _
      rw [e8, next]
      exact k1.chain ht I.chain
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [top, ea, fr]; exact hm.chain ht ch₁
  · rw [lo, ea]; omega
  · rw [ea, fr]
    intro b hb
    have e8 : Arch.x86.raPush = 8 := rfl
    simp only [slots, List.mem_cons] at hb
    have hal' := I.align (entrySlot prog dep s) (by cases s.frames <;> simp [slots])
    rcases hb with rfl | hb
    · omega
    · rw [e8, next] at hb
      exact I.align b hb
  · rw [fr]
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨hd1, roots.2, _, rfl, hop⟩
    · exact I.calls f hf
  · rw [cr, ca]; exact I.ctx
  · rw [pc, st.depth.entry]; intro h; cases h
  · rw [top, lo, ca]; exact I.ctxOut

/-- **A return pops a frame**: the state after the caller's call. -/
theorem FrInv.pop {s s' : MachEv.State W} (I : FrInv abi prog tbl dep s) {fr : MachFrame}
    {rest : List MachFrame} (hfr : s.frames = fr :: rest) (hd : dep s.func s.m.pc = false)
    (top : s'.stackTop = s.stackTop) (lo : s'.stackLo = s.stackLo) (fr' : s'.frames = rest)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr) (fn : s'.func = fr.func) (pc : s'.m.pc = fr.retOp)
    (sp : s'.m.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg + BitVec.ofNat 64 8)
    (hm : s'.m.mem = s.m.mem) (en : s'.entered = true)
    (cr : s'.m.regs Arch.x86.ctxReg = s.m.regs Arch.x86.ctxReg) : FrInv abi prog tbl dep s' := by
  have ch := I.chain
  have al := I.align
  have ht := s.stackTop.isLt
  rw [hfr] at ch al
  obtain ⟨le, -, -, -, rest'⟩ := ch
  have e8 : Arch.x86.raPush = 8 := rfl
  have ha := entrySlot_down (prog := prog) hd
  have hd' := (I.calls fr (by rw [hfr]; exact List.mem_cons_self ..)).1
  have ea : entrySlot prog dep s' = entrySlot prog dep s + Arch.x86.raPush + prog.frameSize fr.func := by
    rw [entrySlot_up (by rw [fn, pc]; exact hd'), sp, fn, ha, e8, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 8) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => en, ?_⟩
  · rw [top, ea, fr', hm]; exact rest'
  · rw [lo, ea]; have := I.low; omega
  · rw [ea, fr']; exact fun b hb => al b (by simp [slots, hb])
  · rw [fr']; exact fun f hf => I.calls f (by rw [hfr]; exact List.mem_cons_of_mem _ hf)
  · rw [cr, ca]; exact I.ctx
  · rw [top, lo, ca]; exact I.ctxOut

/-- At a runtime call other than the stack growth, the activation is in its body. -/
theorem body_of_callee {s : MachEv.State W} (st : RunStatic prog tbl dep) {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) (hg : c ≠ .grow) :
    (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = entrySlot prog dep s ∧
      (dep s.func s.m.pc = true ∨ prog.frameSize s.func = 0) := by
  have h : dep s.func s.m.pc = true ∨ prog.frameSize s.func = 0 := by
    by_cases h0 : prog.frameSize s.func = 0
    · exact .inr h0
    · left
      unfold AbiTable.calleeAt at hc
      split at hc
      · rename_i sym n hop; exact st.callRt _ _ _ _ hop h0
      · cases hc; exact absurd rfl hg
      · rename_i g n hop; exact st.depth.callFunc _ _ _ _ hop
      · cases hc
  refine ⟨?_, h⟩
  rcases h with h | h
  · exact (entrySlot_up h).symm
  · unfold entrySlot; split <;> omega

/-- A runtime call goes on at the next op at the same depth. -/
theorem dep_callee {s : MachEv.State W} (st : RunStatic prog tbl dep) {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) :
    dep s.func (s.m.pc + 1) = dep s.func s.m.pc := by
  unfold AbiTable.calleeAt at hc
  split at hc
  · rename_i hop; exact st.depth.next _ _ _ hop (by unfold DepthKeeping; simp)
  · rename_i hop; exact st.depth.next _ _ _ hop (by unfold DepthKeeping; simp)
  · rename_i hop; exact st.depth.next _ _ _ hop (by unfold DepthKeeping; simp)
  · cases hc

/-- A `TailJmpInd` is no dense table's dispatch. -/
theorem noDense {g k : Nat} {r : Std.U8} (st : RunStatic prog tbl dep)
    (h : prog.opAt g k = some (.TailJmpInd r)) : prog.denseAt g k = none := by
  obtain ⟨j, n, rfl, hj⟩ := st.tail _ _ _ h
  simp only [Prog.denseAt, hj]

/-- **Every edge keeps the frames** (x86-64), into a running state. -/
theorem FrInv.step {s s' : MachEv.State W} {tr : Trace} (st : RunStatic prog tbl dep)
    (tf : TblFacts tbl) (I : FrInv abi prog tbl dep s) (x : XExtraSep abi prog s)
    (store : StoreLow prog dep s)
    (noDiv : ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem))
    (h : MachEvStep Arch.x86 abi prog tbl runtime s tr s') (run' : s'.outcome = .running) :
    FrInv abi prog tbl dep s' := by
  have ht := s.stackTop.isLt
  have hsp := (s.m.regs Arch.x86.spReg).isLt
  have hle := I.chain.top
  have hlow := I.low
  have ge : (s.m.regs Arch.x86.spReg).toNat ≤ entrySlot prog dep s := by unfold entrySlot; omega
  cases h with
  | localOp _ hops hstep _ =>
    rename_i ops m' _ _
    have hdep : dep s.func m'.pc = dep s.func s.m.pc := st.depth.step hops hstep
    have p4 : m'.regs 4 = s.m.regs 4 := st.pinned _ _ _ _ hops hstep 4 (by simp)
    have p15 : m'.regs 15 = s.m.regs 15 := st.pinned _ _ _ _ hops hstep 15 (by simp)
    have opAt : ∀ o, ops[s.m.pc]? = some o → prog.opAt s.func s.m.pc = some o := fun o ho => by
      simp [Prog.opAt, hops, ho]
    have k : KeepsAbove (entrySlot prog dep s) s.stackTop.toNat s.m.mem m'.mem := by
      rcases machStep_mem hstep with e | ⟨r, b, off, hop, e⟩ | ⟨rem, hop, -, -⟩
      · rw [e]; exact KeepsAbove.refl
      · rw [e]; exact KeepsAbove.refl.write (store r b off (opAt _ hop))
      · exact absurd (opAt _ hop) (noDiv rem)
    refine I.same rfl rfl rfl rfl ?_ (k.chain ht I.chain) p15 ?_
    · show (m'.regs 4).toNat + (if dep s.func m'.pc then _ else _) = _
      rw [p4, hdep]; rfl
    · show dep s.func m'.pc = true → _
      rw [hdep]; exact I.entered
  | rtCall _ hc _ sat =>
    rename_i c _ _
    have sat0 := sat
    unfold RowSat at sat
    obtain ⟨res, -, top, lo, -, -, -, -, ca, cr, -, -, stk, -⟩ := sat
    cases hr : (tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, fr, en, sp⟩ := res
      have ea : entrySlot prog dep s' = entrySlot prog dep s := by
        unfold entrySlot; rw [fn, pc, sp, dep_callee st hc]
      refine I.same top lo fr ca ea ?_ cr ?_
      · refine I.chain.keep ht fun b hb hi => ?_
        have ge' := slots_ge hb
        have al := I.align b hb
        rcases stk hr b ⟨by omega, hi⟩ (by omega) with w | e | ⟨col, m⟩
        · exact absurd w (not_written_above st tf hc sat0 ge')
        · exact e
        · have hg : c ≠ .grow := by rintro rfl; rw [tf.grow] at col; cases col
          exact absurd m (root_not_slot st.cs.frames (body_of_callee st hc hg).1 I.chain hlow
            (fun f hf => (I.ctxOut f hf).2) hb hi)
      · rw [fn, pc, dep_callee st hc, en]; exact I.entered
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, fr, en, sp, stk⟩ := res
      have hd : dep s'.func s'.m.pc = dep s.func s.m.pc := by
        rcases hpos with pc | pc
        · rw [fn, pc, dep_callee st hc]
        · rw [fn, pc]
      have ea : entrySlot prog dep s' = entrySlot prog dep s := by
        unfold entrySlot; rw [sp, hd, fn]
      refine I.same top lo fr ca ea ?_ cr ?_
      · refine I.chain.keep ht fun b hb hi => ?_
        have ge' := slots_ge hb
        have al := I.align b hb
        rcases stk b ⟨by omega, hi⟩ (by omega) with w | e | ⟨col, m⟩
        · obtain ⟨_, _, w, -⟩ := w
          have hrc := (st.pollOnlyRecvWait _ _ _ hc hr).1
          rw [tf.noSlots c _ (by rw [hrc]; intro h; cases h) (by rw [hrc]; intro h; cases h)] at w; simp at w
        · exact e
        · have hg : c ≠ .grow := by rintro rfl; rw [tf.grow] at col; cases col
          exact absurd m (root_not_slot st.cs.frames (body_of_callee st hc hg).1 I.chain hlow
            (fun f hf => (I.ctxOut f hf).2) hb hi)
      · rw [hd, en]; exact I.entered
    | restart =>
      rw [hr] at res
      obtain ⟨pc, fr, en, -, ra, l1, l2, al, -, -⟩ := res
      have hd : dep s'.func s'.m.pc = false := by rw [pc]; exact st.depth.entry _
      have ea := entrySlot_down (prog := prog) hd
      have e8 : Arch.x86.raPush = 8 := rfl
      rw [e8] at l2 al
      refine ⟨?_, by rw [ea]; exact l1, ?_, by rw [fr]; simp, by rw [cr, ca]; exact I.ctx,
        (by rw [hd]; intro h; cases h), by rw [top, lo, ca]; exact I.ctxOut⟩
      · rw [ea, fr]
        refine ⟨l2, ?_⟩
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ra
      · rw [ea, fr]
        intro b hb
        simp only [slots, List.mem_singleton] at hb
        omega
  | callFunc _ hop th _ room post =>
    obtain ⟨sp, mem, regs, pc, -⟩ := post
    exact I.push st (.inl ⟨_, _, hop, th⟩) room rfl rfl rfl rfl pc sp mem KeepsAbove.refl
      (regs 15 (by simp [Arch.x86]) (by decide) (by simp [Arch.x86]))
  | callInd _ hop _ _ room post xp =>
    obtain ⟨sp, mem, regs, pc, -⟩ := post
    obtain ⟨hn, -, xr, xpc, xm, -⟩ := xp
    have r4 := xr 4 (fun hm => absurd (List.mem_of_mem_take hm) (by decide)) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel)
    have r15 := xr 15 (fun hm => absurd (List.mem_of_mem_take hm) (by decide)) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel)
    have e8 : Arch.x86.raPush = 8 := rfl
    rw [e8] at room
    refine I.push st (.inr ⟨_, _, hop⟩) room rfl rfl rfl rfl (xpc.trans pc) (r4.trans sp) mem ?_
      (r15.trans (regs 15 (by simp [Arch.x86]) (by decide) (by simp [Arch.x86])))
    show KeepsAbove _ _ _ (MState.mem _)
    rw [xm]
    exact keepsAbove_xentry x hn (by omega) I.ctxOut KeepsAbove.refl
  | ret _ hop hfr _ _ post =>
    obtain ⟨sp, regs, mem, pc, -⟩ := post
    exact I.pop hfr (st.depth.ret _ _ hop) rfl rfl rfl rfl rfl pc sp mem rfl
      (regs 15 (by simp [Arch.x86]) (by decide))
  | retTop => simp at run'
  | tailFunc _ hop _ _ post =>
    obtain ⟨regs, mem, pc, -⟩ := post
    have hd := st.depth.tailFunc _ _ _ hop
    refine I.same rfl rfl rfl rfl ?_ ?_ (regs 15 (by simp [Arch.x86])) ?_
    · rw [entrySlot_down hd, entrySlot_down (by
        show dep _ (MState.pc _) = false
        rw [pc]; exact st.depth.entry _)]
      exact congrArg BitVec.toNat (regs 4 (by simp [Arch.x86]))
    · show FrameChain _ _ _ (MState.mem _) _ _
      rw [mem]; exact I.chain
    · show dep _ (MState.pc _) = true → _
      rw [pc, st.depth.entry]; intro h; cases h
  | tailInd _ hop _ _ post xp =>
    obtain ⟨regs, mem, pc, -⟩ := post
    obtain ⟨hn, -, xr, xpc, xm, -⟩ := xp
    have r4 := xr 4 (fun hm => absurd (List.mem_of_mem_take hm) (by decide)) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel)
    have r15 := xr 15 (fun hm => absurd (List.mem_of_mem_take hm) (by decide)) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel)
    have hd := st.depth.tailInd _ _ _ hop
    refine I.same rfl rfl rfl rfl ?_ ?_ (r15.trans (regs 15 (by simp [Arch.x86]))) ?_
    · rw [entrySlot_down hd, entrySlot_down (by
        show dep _ (MState.pc _) = false
        rw [xpc, pc]; exact st.depth.entry _)]
      exact congrArg BitVec.toNat (r4.trans (regs 4 (by simp [Arch.x86])))
    · show FrameChain _ _ _ (MState.mem _) _ _
      rw [xm, mem]
      exact (keepsAbove_xentry x hn hlow I.ctxOut KeepsAbove.refl).chain ht I.chain
    · show dep _ (MState.pc _) = true → _
      rw [xpc, pc, st.depth.entry]; intro h; cases h
  | xret _ hop _ hfr _ _ post =>
    obtain ⟨sp, regs, mem, pc, -⟩ := post
    have r4 : (s.m.set Arch.x86.retReg (ctxWord abi s (.xReg 0))).regs Arch.x86.spReg =
        s.m.regs Arch.x86.spReg := by
      show Function.update s.m.regs 0 (ctxWord abi s (.xReg 0)) 4 = _
      exact Function.update_of_ne (by decide) _ _
    have r15 : (s.m.set Arch.x86.retReg (ctxWord abi s (.xReg 0))).regs 15 = s.m.regs 15 := by
      show Function.update s.m.regs 0 (ctxWord abi s (.xReg 0)) 15 = _
      exact Function.update_of_ne (by decide) _ _
    rw [r4] at sp
    exact I.pop hfr (st.depth.tailInd _ _ _ hop) rfl rfl rfl rfl rfl pc sp mem rfl
      ((regs 15 (by simp [Arch.x86]) (by decide)).trans r15)
  | xretTop => simp at run'
  | callXret _ hop _ _ room post rpost =>
    rename_i r n m₁ m' _ _ _
    obtain ⟨sp, mem, regs, pc, -⟩ := post
    obtain ⟨sp2, regs2, mem2, pc2, -⟩ := rpost
    have hd := st.depth.callInd _ _ _ _ hop
    have hd1 : dep s.func (s.m.pc + 1) = dep s.func s.m.pc :=
      st.depth.next _ _ _ hop (by unfold DepthKeeping; simp)
    have e8 : Arch.x86.raPush = 8 := rfl
    rw [e8] at room
    have esub : (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8).toNat =
        (s.m.regs Arch.x86.spReg).toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have r4 : m'.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg := by
      rw [sp2]
      show Function.update m₁.regs 0 (ctxWord abi s (.xReg 0)) 4 + BitVec.ofNat 64 8 = _
      rw [Function.update_of_ne (by decide)]
      show m₁.regs Arch.x86.spReg + _ = _
      rw [sp]; exact BitVec.sub_add_cancel _ _
    have r15 : m'.regs Arch.x86.ctxReg = s.m.regs Arch.x86.ctxReg := by
      show m'.regs 15 = s.m.regs 15
      rw [regs2 15 (by simp [Arch.x86]) (by decide)]
      show Function.update m₁.regs 0 (ctxWord abi s (.xReg 0)) 15 = _
      rw [Function.update_of_ne (by decide)]
      exact regs 15 (by simp [Arch.x86]) (by decide) (by simp [Arch.x86])
    refine I.same rfl rfl rfl rfl ?_ ?_ r15 ?_
    · show (m'.regs Arch.x86.spReg).toNat + (if dep s.func m'.pc then _ else _) = _
      rw [r4, pc2, hd1]; rfl
    · show FrameChain _ _ _ m'.mem _ _
      have e : m'.mem = s.m.mem.write64 (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 8)
          (prog.retAddr s.func (s.m.pc + 1)) := mem2.trans mem
      rw [e]
      exact (KeepsAbove.refl.write (below_bytes (by rw [esub]; omega) (by omega))).chain ht I.chain
    · show dep s.func m'.pc = true → _
      rw [pc2, hd1]; exact I.entered
  | frameNop _ hop h0 =>
    exfalso
    have e := st.frameOp _ _ _ hop
    rcases hop with hop | hop
    · exact st.up _ _ (st.depth.enter _ _ _ hop).2 (by omega)
    · exact st.up _ _ (st.depth.exit _ _ _ hop).1 (by omega)
  | frameEnter _ hop _ room post =>
    rename_i frame m' _ _
    obtain ⟨sp, regs, -, -, mem, pc, -⟩ := post
    obtain ⟨d0, d1⟩ := st.depth.enter _ _ _ hop
    have e := st.frameOp _ _ _ (.inl hop)
    have hl := s.stackLo.isLt
    have esub : (s.m.regs Arch.x86.spReg - BitVec.ofNat 64 frame.val).toNat =
        (s.m.regs Arch.x86.spReg).toNat - frame.val := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have ha := entrySlot_down (prog := prog) d0
    refine I.same rfl rfl rfl rfl ?_ ?_ (regs 15 (by decide)) fun _ => rfl
    · rw [ha, entrySlot_up (by show dep s.func m'.pc = true; rw [pc]; exact d1)]
      show (m'.regs Arch.x86.spReg).toNat + prog.frameSize s.func = _
      rw [sp, esub, ← e]; omega
    · show FrameChain _ _ _ m'.mem _ _
      have k : KeepsAbove (entrySlot prog dep s) s.stackTop.toNat s.m.mem m'.mem := by
        intro p hp
        by_contra hc
        refine hp (mem p fun hlt => hc (.inl ?_))
        rw [BitVec.toNat_sub, esub] at hlt
        have := p.isLt
        omega
      exact k.chain ht I.chain
  | frameExit _ hop _ post =>
    rename_i frame m' _ _
    obtain ⟨sp, -, -, regs, mem, pc, -⟩ := post
    obtain ⟨d0, d1⟩ := st.depth.exit _ _ _ hop
    have e := st.frameOp _ _ _ (.inr hop)
    have ha := entrySlot_up (prog := prog) d0
    have ns : 15 ∉ prog.saved Arch.x86 s.func := fun hm =>
      absurd ((StepReady.savedCsrs_sublist _ _).subset hm) (by decide)
    refine I.same rfl rfl rfl rfl ?_ ?_ (regs 15 (by decide) ns (by simp [Arch.x86])) ?_
    · rw [ha, entrySlot_down (by show dep s.func m'.pc = false; rw [pc]; exact d1)]
      show (m'.regs Arch.x86.spReg).toNat = _
      rw [sp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := frame.val) (by omega),
        Nat.mod_eq_of_lt (by omega), e]
    · show FrameChain _ _ _ m'.mem _ _
      rw [mem]; exact I.chain
    · show dep s.func m'.pc = true → _
      rw [pc, d1]; intro h; cases h
  | trap => simp at run'
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense; cases hdense

end

/-- **A function's x-entry** at the address `w`, of a function of the program with at most `CTX_X_MAX_ARGS` (256)
parameters, the most its stub loads: where a resolver sends an indirect call or tail jump, besides `beamc_xret`. -/
def XEntry (prog : Prog) (w : BitVec 64) : Prop :=
  ∃ g, prog.funcAt w = some g ∧ g < prog.funcs.length ∧ prog.nparams g ≤ 256

end BeamcProofs.RouteB.Checker.RunFrames
