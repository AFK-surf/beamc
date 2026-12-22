import BeamcProofs.RouteB.Checker.FrameChain
import BeamcProofs.RouteB.Checker.CallGeoSave
import BeamcProofs.Sim.F0.Shared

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
open BeamcProofs.RouteB.Checker.CutWhole (Kont)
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
    ∀ {ks : List (Kont World)} {frs : List MachFrame} {a : Nat},
      FrameChain Arch.x86 prog top mem a ks frs → ∀ fr ∈ frs,
        a ≤ fr.sp.toNat ∧ fr.sp.toNat + 8 + prog.frameSize fr.func + 8 ≤ top
  | [], [], _, _, _, hm => by simp at hm
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | k :: ks, f :: frs, a, h, fr, hm => by
    obtain ⟨-, sp, -, -, next, rest⟩ := h
    have next' : k.pin.sp.toNat = a + 8 + prog.frameSize f.func := next
    have low : k.pin.sp.toNat + 8 ≤ top := by
      cases ks <;> cases frs <;> first | exact rest.elim | exact rest.1
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := frame_bounds rest fr hm
      omega

/-- **`RootsInStack`** at a state in the body of the activation entered at `a`. -/
theorem rootsInStack_of_frameChain (ff : FrameFacts prog) {s : MachEv.State World} {a : Nat}
    {ks : List (Kont World)}
    (body : (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a ks s.frames) :
    RootsInStack Arch.x86 prog s := by
  have top := s.stackTop.isLt
  have entry : a + 8 ≤ s.stackTop.toNat := by
    revert h; generalize s.frames = frs; intro h
    cases ks <;> cases frs <;> first | exact h.elim | exact h.1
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
it is a collecting runtime call, has a safepoint and runs in the body of the activation entered at
`a`. -/
theorem chainHere_of_frameChain (ff : FrameFacts prog) {tbl : AbiTable World}
    {rows : Nat → Option (Nat × List FLoc)} (ro : RowsOf prog rows) {s : MachEv.State World}
    {a : Nat} {ks : List (Kont World)}
    (site : ∀ ops, prog.funcs[s.func]? = some ops → ∀ c,
      tbl.calleeAt prog s.func (nextNonLabel ops s.m.pc) = some c → (tbl.row c).collects = true →
        SafepointCallAt prog s.func (nextNonLabel ops s.m.pc) ∧
          (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a)
    (h : FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a ks s.frames) :
    ChainHere Arch.x86 prog tbl rows s := by
  have entry : a + 8 ≤ s.stackTop.toNat := by
    revert h; generalize s.frames = frs; intro h
    cases ks <;> cases frs <;> first | exact h.elim | exact h.1
  intro _ ops hops c hc hcol
  obtain ⟨safe, body⟩ := site ops hops c hc hcol
  exact ⟨gcChain_of_frameChain ro safe body h, rootsInStack_of_frameChain ff body h,
    curRootsInStack_of_frameChain ff body entry⟩

end BeamcProofs.RouteB.Checker.FrameRoots
