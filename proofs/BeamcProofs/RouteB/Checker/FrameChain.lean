import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.RouteB.Checker.CallGeoSave
import BeamcProofs.Sim.F0.Shared

section

/-!
# The pending frames as the collector walks them (K2, CUT-P-GUARD)

`ChainHere` (the first hop's guard) needs beamrt's own walk (`GcChain`): every return-address slot,
in memory, frame by frame.

* `FrameChain arch prog stackTop mem a frs`: from the current activation's entry slot `a`, each
  pending frame's slot holds its return address, its call is one the collector walks
  (`WalkedCallAt`: with a safepoint, not `CallRt BifCmp`), and the slot above its
  body is its caller's entry slot; the last slot holds the boot return address. It reads only the
  machine, so it is carried along `MachEv` runs (`RunFrames.lean`), not by the walk;
* `FrameChain.keep`: kept by any step that leaves the return-address slots alone;
* `gcChain_of_frameChain`: at such a call, whose SP is the body of the activation
  entered at `a`, the frames are the collector's walk, given the object's rows (`RowsOf`).
-/

namespace BeamcProofs.RouteB.Checker.FrameChain

open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {World : Type}

/-- Op `k` of `g` is a call whose return point the collector may walk: a call with a safepoint, other than
`CallRt BifCmp`. `BifCmp` runs on the scheduler's OS stack, pushes no frame and never collects, so its safepoint may
have no StackMap row (`meta.rs` `op_safepoint_need`, `ProgOfImage.walked`). -/
def WalkedCallAt (prog : Prog) (g k : Nat) : Prop :=
  SafepointCallAt prog g k ∧ ∀ n, prog.opAt g k ≠ some (.CallRt .BifCmp n)

/-- A call site whose callee is a `CallRt` row is that `CallRt`. -/
theorem callRt_of_callee {tbl : AbiTable World} {prog : Prog} {g k : Nat} {sym : beamc_core.mach.RtSym}
    (h : tbl.calleeAt prog g k = some (.rt sym)) : ∃ n, prog.opAt g k = some (.CallRt sym n) := by
  unfold AbiTable.calleeAt at h
  split at h
  · rename_i s n e
    cases h
    exact ⟨n, e⟩
  · cases h
  · rename_i f n e
    cases ht : tbl.thunkOf f.val with
    | none => rw [ht] at h; cases h
    | some t => rw [ht] at h; cases h
  · cases h

/-- And the callee of a `CallRt` is its row. -/
theorem callee_of_callRt {tbl : AbiTable World} {prog : Prog} {g k : Nat} {sym : beamc_core.mach.RtSym}
    {n : Aeneas.Std.U32} (h : prog.opAt g k = some (.CallRt sym n)) : tbl.calleeAt prog g k = some (.rt sym) := by
  unfold AbiTable.calleeAt
  rw [h]

/-- **The pending frames in memory**, from the entry slot `a` of the activation above them. -/
def FrameChain (arch : Arch) (prog : Prog) (stackTop : Nat) (mem : Memory) :
    Nat → List MachFrame → Prop
  | a, [] => a + 8 ≤ stackTop ∧ mem.read64 (BitVec.ofNat 64 a) = prog.entryRet
  | a, fr :: frs =>
    a + 8 ≤ stackTop ∧ fr.sp.toNat = a ∧ mem.read64 fr.sp = prog.retAddr fr.func fr.retOp ∧
      (∃ pc, fr.retOp = pc + 1 ∧ WalkedCallAt prog fr.func pc) ∧
      FrameChain arch prog stackTop mem (a + arch.raPush + prog.frameSize fr.func) frs

/-- The return-address slots of the pending frames, from the entry slot `a`. -/
def slots (arch : Arch) (prog : Prog) : Nat → List MachFrame → List Nat
  | a, [] => [a]
  | a, fr :: frs => a :: slots arch prog (a + arch.raPush + prog.frameSize fr.func) frs

theorem FrameChain.top {arch : Arch} {prog : Prog} {stackTop : Nat} {mem : Memory} {a : Nat}
    {frs : List MachFrame} (h : FrameChain arch prog stackTop mem a frs) : a + 8 ≤ stackTop := by
  cases frs <;> exact h.1

/-- **Kept by a step that leaves the return-address slots alone.** -/
theorem FrameChain.keep {arch : Arch} {prog : Prog} {stackTop : Nat} {mem mem' : Memory}
    (wrap : stackTop < 2 ^ 64) : ∀ {frs : List MachFrame} {a : Nat},
      FrameChain arch prog stackTop mem a frs →
      (∀ b ∈ slots arch prog a frs, b + 8 ≤ stackTop →
        mem'.read64 (BitVec.ofNat 64 b) = mem.read64 (BitVec.ofNat 64 b)) →
      FrameChain arch prog stackTop mem' a frs
  | [], a, h, same => by
    obtain ⟨le, ra⟩ := h
    exact ⟨le, by rw [same a (by simp [slots]) le]; exact ra⟩
  | fr :: frs, a, h, same => by
    obtain ⟨le, sp, ra, safe, rest⟩ := h
    have e : fr.sp = BitVec.ofNat 64 a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact sp
    refine ⟨le, sp, ?_, safe, rest.keep wrap fun b hb => same b (by simp [slots, hb])⟩
    rw [e, same a (by simp [slots]) le, ← e]
    exact ra

/-- Every return-address slot is at or above the entry slot. -/
theorem slots_ge {arch : Arch} {prog : Prog} : ∀ {frs : List MachFrame} {a b : Nat},
    b ∈ slots arch prog a frs → a ≤ b
  | [], a, b, h => by simp [slots] at h; omega
  | fr :: frs, a, b, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := slots_ge h; omega

/-- **The object's rows** (static facts of the emitted StackMap): a call the collector walks has the
row of its return point, with the function's frame size and the StackMap's roots; the boot return
address has none. -/
structure RowsOf (prog : Prog) (rows : Nat → Option (Nat × List FLoc)) : Prop where
  row : ∀ g pc, WalkedCallAt prog g pc →
    ∃ l, rows (prog.retAddr g (pc + 1)).toNat = some (prog.frameSize g, l) ∧
      ∃ l', prog.stackRoots g (pc + 1) = some l' ∧ l'.Perm l
  boot : rows prog.entryRet.toNat = none

/-- The frames are the collector's walk from the entry slot. -/
theorem gcWalk_of_frameChain {arch : Arch} {prog : Prog} {stackTop : Nat} {mem : Memory}
    {rows : Nat → Option (Nat × List FLoc)} (ro : RowsOf prog rows) :
    ∀ {frs : List MachFrame} {a : Nat},
      FrameChain arch prog stackTop mem a frs → GcWalk arch prog rows mem a frs
  | [], a, h => by
    show rows (mem.read64 (BitVec.ofNat 64 a)).toNat = none
    rw [h.2]; exact ro.boot
  | fr :: frs, a, h => by
    obtain ⟨-, sp, ra, ⟨pc, hpc, safe⟩, rest⟩ := h
    obtain ⟨l, hr, l', hl, perm⟩ := ro.row fr.func pc safe
    exact ⟨sp, ra, prog.frameSize fr.func, l, by rw [hpc]; exact hr,
      ⟨l', by rw [hpc]; exact hl, perm⟩, gcWalk_of_frameChain ro rest⟩

/-- **`GcChain` at a call the collector walks**: the activation entered at `a` is in its body
(`SP + frameSize = a`), and its pending frames chain from `a`. -/
theorem gcChain_of_frameChain {arch : Arch} {prog : Prog}
    {rows : Nat → Option (Nat × List FLoc)} (ro : RowsOf prog rows) {s : MachEv.State World}
    {pc a : Nat} (safe : WalkedCallAt prog s.func pc)
    (body : (s.m.regs arch.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain arch prog s.stackTop.toNat s.m.mem a s.frames) :
    GcChain arch prog rows pc s := by
  obtain ⟨l, hr, l', hl, perm⟩ := ro.row s.func pc safe
  refine ⟨prog.frameSize s.func, l, hr, ⟨l', hl, perm⟩, ?_⟩
  rw [body]
  exact gcWalk_of_frameChain ro h

end BeamcProofs.RouteB.Checker.FrameChain

end

section

/-!
# The pending frames' roots lie in the live stack (K2, CUT-P-GUARD; x86-64)

`ChainHere`'s two geometry conjuncts from `FrameChain` and the certificate's frame facts:

* `rootsInStack_of_frameChain`: every caller root slot (a StackMap slot of the caller's body, or the
  save slot of a younger frame holding a caller's CSR root) lies in `[SP, stackTop)`;
* `curRootsInStack_of_frameChain`: so do the current frame's root slots at the call;
* `chainHere_of_frameChain`: with `gcChain_of_frameChain`, `ChainHere` at a state whose activation
  is in its body.

Static premises (`FrameFacts`): the StackMap's slots lie below the save area (`RootsInFrame`), a
nonzero frame holds its save area (`FrameFits`), and a function without a frame saves nothing.
-/

namespace BeamcProofs.RouteB.Checker.FrameRoots

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.Callee (saveSlot_x86)

variable {World : Type} {prog : Prog}

/-- The certificate's frame facts (x86-64). -/
structure FrameFacts (prog : Prog) : Prop where
  roots : ∀ g, Sim.F0.RootsInFrame Arch.x86 prog g
  fits : prog.FrameFits Arch.x86
  noSave0 : ∀ g, prog.frameSize g = 0 → prog.saved Arch.x86 g = []

/-- A StackMap slot of `g` lies in its frame. -/
theorem FrameFacts.slot (ff : FrameFacts prog) {g p off : Nat}
    (h : FLoc.slot off ∈ (prog.stackRoots g p).getD []) : off + 8 ≤ prog.frameSize g := by
  cases e : prog.stackRoots g p with
  | none => rw [e] at h; simp at h
  | some rs =>
    rw [e] at h
    have := ff.roots g p rs e _ h off rfl
    omega

/-- A save slot of `g` lies in its body. -/
theorem FrameFacts.save (ff : FrameFacts prog) {g r : Nat} {sp b : BitVec 64}
    (h : saveSlot Arch.x86 prog g sp r = some b)
    (wrap : sp.toNat + prog.frameSize g ≤ 2 ^ 64) :
    sp.toNat ≤ b.toNat ∧ b.toNat + 8 ≤ sp.toNat + prog.frameSize g := by
  obtain ⟨k, hk, -, rfl⟩ := saveSlot_x86 h
  rcases ff.fits g with h0 | ⟨hfit, -⟩
  · rw [ff.noSave0 g h0] at hk; simp at hk
  · have hfit' : 8 * (prog.saved Arch.x86 g).length ≤ prog.frameSize g := by
      simpa [Arch.x86] using hfit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := prog.frameSize g - _) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Every pending frame lies at or above the entry slot `a`, its body below `stackTop`. -/
theorem frame_bounds {top : Nat} {mem : Memory} :
    ∀ {frs : List MachFrame} {a : Nat},
      FrameChain Arch.x86 prog top mem a frs → ∀ fr ∈ frs,
        a ≤ fr.sp.toNat ∧ fr.sp.toNat + 8 + prog.frameSize fr.func + 8 ≤ top
  | [], _, _, _, hm => by simp at hm
  | f :: frs, a, h, fr, hm => by
    obtain ⟨-, sp, -, -, rest⟩ := h
    have low := rest.top
    have e8 : Arch.x86.raPush = 8 := rfl
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := frame_bounds rest fr hm
      omega

/-- **`RootsInStack`** at a state in the body of the activation entered at `a`. -/
theorem rootsInStack_of_frameChain (ff : FrameFacts prog) {s : MachEv.State World} {a : Nat}
    (body : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a s.frames) :
    RootsInStack Arch.x86 prog s := by
  have top := s.stackTop.isLt
  have entry : a + 8 ≤ s.stackTop.toNat := h.top
  rintro ⟨fr, j⟩ hp x hx b hb
  have hfr : fr ∈ s.frames := by
    rw [List.mem_zipIdx_iff_getElem?] at hp
    exact List.mem_of_getElem? hp
  obtain ⟨lo, hi⟩ := frame_bounds h fr hfr
  have base : ∀ f ∈ s.frames, (f.sp + BitVec.ofNat 64 Arch.x86.raPush).toNat = f.sp.toNat + 8 := by
    intro f hf
    obtain ⟨-, hi⟩ := frame_bounds h f hf
    show (f.sp + BitVec.ofNat 64 8).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  cases x with
  | slot off =>
    have hoff : off + 8 ≤ prog.frameSize fr.func := ff.slot hx
    simp only [frameLoc, Loc.slot.injEq] at hb
    subst hb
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
      omega
    · split at hcur
      · simp only [List.mem_singleton, Prod.mk.injEq] at hcur
        obtain ⟨rfl, rfl⟩ := hcur
        replace hs : saveSlot Arch.x86 prog s.func (s.m.regs Arch.x86.spReg) r = some _ := hs
        have := ff.save hs (by omega)
        omega
      · simp at hcur

/-- **`CurRootsInStack`** at a state in the body of the activation entered at `a`. -/
theorem curRootsInStack_of_frameChain (ff : FrameFacts prog) {s : MachEv.State World} {a pc : Nat}
    (body : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (entry : a + 8 ≤ s.stackTop.toNat) : CurRootsInStack Arch.x86 prog pc s := by
  intro off hoff
  have := ff.slot hoff
  omega

/-- **`ChainHere` from the pending frames** (x86-64): at a state whose next op past `Label`s, when
it is a collecting runtime call, is one the collector walks and runs in the body of the activation entered at
`a`. -/
theorem chainHere_of_frameChain (ff : FrameFacts prog) {tbl : AbiTable World}
    {rows : Nat → Option (Nat × List FLoc)} (ro : RowsOf prog rows) {s : MachEv.State World}
    {a : Nat}
    (site : ∀ ops, prog.funcs[s.func]? = some ops → ∀ c,
      tbl.calleeAt prog s.func (nextNonLabel ops s.m.pc) = some c → (tbl.row c).collects = true →
        WalkedCallAt prog s.func (nextNonLabel ops s.m.pc) ∧
          (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a s.frames) :
    ChainHere Arch.x86 prog tbl rows s := by
  have entry : a + 8 ≤ s.stackTop.toNat := h.top
  intro _ ops hops c hc hcol
  obtain ⟨safe, body⟩ := site ops hops c hc hcol
  exact ⟨gcChain_of_frameChain ro safe body h, rootsInStack_of_frameChain ff body h,
    curRootsInStack_of_frameChain ff body entry⟩

end BeamcProofs.RouteB.Checker.FrameRoots

end
