import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.Sim.MachEvFrameChain

/-!
# `CallGeo.saveNotRoot` from the frame layout (V2, CSR-SAVE-NOTROOT)

At an inner call site `t` of a callee entered from caller `s` (`t.frames = ⟨s.func, …⟩ ::
s.frames`), a save slot `b` of CSR `r` in the callee's frame is no machine root of `t`, unless
the caller's `Reg r` was a root at its call:

* not a slot of the callee's own StackMap row: those lie below the save area (`rif`, the
  certificate's `RootsInFrame`), the save slots in it (`saveOff`);
* not a slot of a caller's row: those are the caller's roots (`frameLoc_zero` / `frameLoc_succ`),
  in the caller's stack (`sRootsIn`), which the save slot is not (`CallGeo.save`); a caller's CSR
  root located in this save slot is `Reg r` itself (`saveInj`), excluded by the premise;
* not a `ctx` word: the save slot is in the stack (`saveIn`), `ctx` is not (`ctxApart`).
-/

namespace BeamcProofs.RouteB.Checker.Callee

open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

theorem mem_machRoots_own {s : State W} {k liveX : Nat} {written : CtxField → Bool} {x : FLoc}
    (hx : x ∈ (prog.stackRoots s.func k).getD []) :
    FLoc.at (s.m.regs arch.spReg) x ∈ machRoots arch abi prog s k liveX written := by
  simp only [machRoots, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl ⟨x, hx, rfl⟩))

theorem mem_machRoots_frame {s : State W} {k liveX : Nat} {written : CtxField → Bool}
    {j : Nat} {fr : MachFrame} (hj : s.frames[j]? = some fr) {x : FLoc}
    (hx : x ∈ (prog.stackRoots fr.func fr.retOp).getD []) :
    frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) x ∈
      machRoots arch abi prog s k liveX written := by
  simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap]
  refine .inl (.inl (.inr ⟨(fr, j), ?_, x, hx, rfl⟩))
  rw [List.mem_zipIdx_iff_getElem?]
  simpa using hj

/-! ## The x86-64 frame layout: save slots above the slot area, one per saved CSR -/

theorem idxOf?_some {l : List Nat} {r k : Nat} (h : l.idxOf? r = some k) : k < l.length ∧ l[k]? = some r := by
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hk, he, -⟩ := h
  exact ⟨hk, by simpa [List.getElem?_eq_getElem hk] using he⟩

/-- An x86-64 save slot: `bodySp + (frame - 8 (n - k))` for the saved index `k < n`. -/
theorem saveSlot_x86 {g : Nat} {sp b : BitVec 64} {r : Nat}
    (h : saveSlot MachEv.Arch.x86 prog g sp r = some b) :
    ∃ k, k < (prog.saved MachEv.Arch.x86 g).length ∧ (prog.saved MachEv.Arch.x86 g)[k]? = some r ∧
      b = sp + BitVec.ofNat 64 (prog.frameSize g - 8 * ((prog.saved MachEv.Arch.x86 g).length - k)) := by
  unfold saveSlot at h
  cases hk : (prog.saved MachEv.Arch.x86 g).idxOf? r with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    obtain ⟨hlt, hget⟩ := idxOf?_some hk
    exact ⟨k, hlt, hget, (Option.some.inj h).symm⟩

/-- **`rif` on x86-64**: a StackMap slot below the save area (`RootsInFrame`) is no save slot. -/
theorem slot_ne_save_x86 {g : Nat} {sp b : BitVec 64} {r off : Nat}
    (hb : saveSlot MachEv.Arch.x86 prog g sp r = some b)
    (hoff : off + 8 + 8 * (prog.saved MachEv.Arch.x86 g).length ≤ prog.frameSize g)
    (hf : prog.frameSize g < 2 ^ 31) : sp + BitVec.ofNat 64 off ≠ b := by
  obtain ⟨k, hk, -, rfl⟩ := saveSlot_x86 hb
  intro he
  have h2 := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  have := sp.isLt
  omega

/-- **`saveInj` on x86-64**: two CSRs have two save slots. -/
theorem saveInj_x86 {g : Nat} {sp b : BitVec 64} {r r' : Nat}
    (hb : saveSlot MachEv.Arch.x86 prog g sp r = some b)
    (hb' : saveSlot MachEv.Arch.x86 prog g sp r' = some b)
    (hfit : 8 * (prog.saved MachEv.Arch.x86 g).length ≤ prog.frameSize g)
    (hf : prog.frameSize g < 2 ^ 31) : r = r' := by
  obtain ⟨k, hk, hr, e⟩ := saveSlot_x86 hb
  obtain ⟨k', hk', hr', e'⟩ := saveSlot_x86 hb'
  rw [e] at e'
  have h2 := congrArg BitVec.toNat e'
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (a := prog.frameSize g - 8 * ((prog.saved MachEv.Arch.x86 g).length - k)) (by omega),
    Nat.mod_eq_of_lt (a := prog.frameSize g - 8 * ((prog.saved MachEv.Arch.x86 g).length - k')) (by omega)] at h2
  have := sp.isLt
  have : k = k' := by omega
  subst this
  rw [hr] at hr'
  exact Option.some.inj hr'

theorem saveNotRoot_of {s t : State W} {sp : BitVec 64} {liveX : Nat} {written : CtxField → Bool}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg)
    (rif : ∀ rs, prog.stackRoots t.func (t.m.pc + 1) = some rs → ∀ off, FLoc.slot off ∈ rs →
      ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
        t.m.regs arch.spReg + BitVec.ofNat 64 off ≠ b)
    (saveInj : ∀ r r' b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      saveSlot arch prog t.func (t.m.regs arch.spReg) r' = some b → r = r')
    (save : ∀ r b, t.entered = true → saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      ∀ a, InStack arch s a → b ≠ BitVec.ofNat 64 a)
    (sRootsIn : ∀ a, Loc.slot a ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      InStack arch s a.toNat)
    (saveIn : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      InStack arch t b.toNat)
    (ctxApart : ∀ f, CtxReal abi f → ¬ InStack arch t (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    (ten : FrameUp arch prog t) :
    ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      Loc.slot b ∉ machRoots arch abi prog t (t.m.pc + 1) liveX written := by
  intro r b hb hnr hmem
  -- a save slot exists only when the function saves a CSR, so the frame is up
  replace ten : t.entered = true := ten.resolve_right fun h => by
    rw [saveSlot_nil h] at hb; cases hb
  -- a caller root equal to the save slot is impossible
  have viaS : Loc.slot b ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) → False := by
    intro h
    exact save r b ten hb _ (sRootsIn b h) (by simp)
  have viaReg : ∀ r' b', saveSlot arch prog t.func (t.m.regs arch.spReg) r' = some b' →
      Loc.slot b = .slot b' → Loc.reg r' ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      False := by
    intro r' b' hb' he hm
    cases he
    rw [saveInj r' r b hb' hb] at hm
    exact hnr hm
  simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hmem
  rcases hmem with ((⟨x, hx, hxe⟩ | ⟨⟨fr, j⟩, hj, x, hx, hxe⟩) | ⟨f, ⟨hf, -⟩, hfe⟩) | ⟨i, ⟨hi, -⟩, hie⟩
  · -- the callee's own row
    cases x with
    | reg r' => simp [FLoc.at] at hxe
    | slot off =>
      simp only [FLoc.at, Loc.slot.injEq] at hxe
      cases hrs : prog.stackRoots t.func (t.m.pc + 1) with
      | none => rw [hrs] at hx; simp at hx
      | some rs =>
        rw [hrs] at hx
        exact rif rs hrs off (by simpa using hx) r b hb hxe
  · -- a caller's row
    rw [List.mem_zipIdx_iff_getElem?] at hj
    rw [hfr] at hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rcases frameLoc_zero (arch := arch) (prog := prog) (t := t) hsp x with h | ⟨r', b', rfl, h, -, hb'⟩
      · rw [h] at hxe
        exact viaS (hxe ▸ mem_machRoots_own hx)
      · rw [h] at hxe
        exact viaReg r' b' hb' hxe.symm (by
          have := mem_machRoots_own (arch := arch) (abi := abi) (prog := prog) (s := s)
            (k := s.m.pc + 1) (liveX := 0) (written := fun _ => true) hx
          simpa [FLoc.at] using this)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      rcases frameLoc_succ (arch := arch) (prog := prog) hfr sen hsp j
          (fr.sp + BitVec.ofNat 64 arch.raPush) x with h | ⟨r', b', rfl, h, -, hb', hs⟩
      · rw [h] at hxe
        exact viaS (hxe ▸ mem_machRoots_frame hj hx)
      · rw [h] at hxe
        exact viaReg r' b' hb' hxe.symm (hs ▸ mem_machRoots_frame (abi := abi) (k := s.m.pc + 1)
          (liveX := 0) (written := fun _ => true) hj hx)
  · -- a `ctx` field
    simp only [Loc.slot.injEq] at hfe
    have real : CtxReal abi f := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> trivial
    exact ctxApart f real (hfe ▸ saveIn r b hb)
  · simp only [Loc.slot.injEq] at hie
    have real : CtxReal abi (.xReg i) := by
      simp only [List.mem_range] at hi
      show i < abi.xRegs
      omega
    exact ctxApart _ real (hie ▸ saveIn r b hb)

/-- **`CallGeo.saveNotRoot` on x86-64**: from the certificate's `RootsInFrame` for the callee
(`rootsIn`), a save area that fits the frame (`hfit`, `hf`), and `CallGeo`'s `save` / `saveIn`;
`sRootsIn` (the caller's roots lie in its stack) and `ctxApart` (`ctx` is not in the stack,
`Separated`) are the two machine facts left to the caller. -/
theorem saveNotRoot_x86 {s t : State W} {sp : BitVec 64} {liveX : Nat} {written : CtxField → Bool}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp MachEv.Arch.x86 prog s)
    (hsp : sp + BitVec.ofNat 64 MachEv.Arch.x86.raPush = s.m.regs MachEv.Arch.x86.spReg)
    (rootsIn : ∀ p rs, prog.stackRoots t.func p = some rs → ∀ off, FLoc.slot off ∈ rs →
      off + 8 + 8 * (prog.saved MachEv.Arch.x86 t.func).length ≤ prog.frameSize t.func)
    (hfit : 8 * (prog.saved MachEv.Arch.x86 t.func).length ≤ prog.frameSize t.func)
    (hf : prog.frameSize t.func < 2 ^ 31)
    (save : ∀ r b, t.entered = true →
      saveSlot MachEv.Arch.x86 prog t.func (t.m.regs MachEv.Arch.x86.spReg) r = some b →
      ∀ a, InStack MachEv.Arch.x86 s a → b ≠ BitVec.ofNat 64 a)
    (sRootsIn : ∀ a, Loc.slot a ∈ machRoots MachEv.Arch.x86 abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      InStack MachEv.Arch.x86 s a.toNat)
    (saveIn : ∀ r b, saveSlot MachEv.Arch.x86 prog t.func (t.m.regs MachEv.Arch.x86.spReg) r = some b →
      InStack MachEv.Arch.x86 t b.toNat)
    (ctxApart : ∀ f, CtxReal abi f → ¬ InStack MachEv.Arch.x86 t (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    (ten : FrameUp MachEv.Arch.x86 prog t) :
    ∀ r b, saveSlot MachEv.Arch.x86 prog t.func (t.m.regs MachEv.Arch.x86.spReg) r = some b →
      Loc.reg r ∉ machRoots MachEv.Arch.x86 abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      Loc.slot b ∉ machRoots MachEv.Arch.x86 abi prog t (t.m.pc + 1) liveX written :=
  saveNotRoot_of hfr sen hsp
    (fun rs hrs off hoff _ _ hb => slot_ne_save_x86 hb (rootsIn _ rs hrs off hoff) hf)
    (fun _ _ _ hb hb' => saveInj_x86 hb hb' hfit hf) save sRootsIn saveIn ctxApart ten

/-- `ctxApart` from `Separated`: a real `ctx` word lies outside `[stackLo, stackTop)`, and SP is at
or above `stackLo`. -/
theorem ctxApart_of_sep {t : State W} (sep : Separated arch abi t)
    (lo : t.stackLo.toNat ≤ (t.m.regs arch.spReg).toNat) :
    ∀ f, CtxReal abi f → ¬ InStack arch t (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat := by
  intro f hf hin
  obtain ⟨-, -, hc, -⟩ := sep
  obtain ⟨-, -, h3⟩ := hc f hf
  unfold InStack at hin
  omega

/-- `sRootsIn` from the frame-chain invariants: the caller's current row (`CurRootsInStack`) and its
callers' rows (`RootsInStack`) lie in its stack; with every `ctx` field written and no live x
register, no other root is a slot. -/
theorem sRootsIn_of {s : State W} (cur : CurRootsInStack arch prog s.m.pc s)
    (callers : RootsInStack arch prog s) :
    ∀ a, Loc.slot a ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      InStack arch s a.toNat := by
  intro a ha
  simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_range] at ha
  rcases ha with ((⟨x, hx, hxe⟩ | ⟨p, hp, x, hx, hxe⟩) | ⟨f, ⟨-, hw⟩, -⟩) | ⟨i, ⟨hi, -⟩, -⟩
  · cases x with
    | reg r => simp [FLoc.at] at hxe
    | slot off =>
      simp only [FLoc.at, Loc.slot.injEq] at hxe
      subst hxe
      have h := cur off hx
      have hs := (s.m.regs arch.spReg).isLt
      have hof : (s.m.regs arch.spReg + BitVec.ofNat 64 off).toNat = (s.m.regs arch.spReg).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have ht := s.stackTop.isLt
      exact ⟨by omega, by omega⟩
  · exact callers p hp x hx a hxe
  · simp at hw
  · omega

/-- **`saveNotRoot_x86` from the certificate's frame facts**: `FrameFits` (cert `frame_fits`,
reject 57: a frame holds its save area and fits in 31 bits) and "no saved CSR without a frame"
(cert reject 65, `check_func_cert`) give `hfit` / `hf`; with no saved CSR there is no save slot. -/
theorem saveNotRoot_x86_of_fits {s t : State W} {sp : BitVec 64} {liveX : Nat}
    {written : CtxField → Bool}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp MachEv.Arch.x86 prog s)
    (hsp : sp + BitVec.ofNat 64 MachEv.Arch.x86.raPush = s.m.regs MachEv.Arch.x86.spReg)
    (rootsIn : ∀ p rs, prog.stackRoots t.func p = some rs → ∀ off, FLoc.slot off ∈ rs →
      off + 8 + 8 * (prog.saved MachEv.Arch.x86 t.func).length ≤ prog.frameSize t.func)
    (fits : prog.FrameFits MachEv.Arch.x86)
    (noSave0 : prog.frameSize t.func = 0 → prog.saved MachEv.Arch.x86 t.func = [])
    (save : ∀ r b, t.entered = true →
      saveSlot MachEv.Arch.x86 prog t.func (t.m.regs MachEv.Arch.x86.spReg) r = some b →
      ∀ a, InStack MachEv.Arch.x86 s a → b ≠ BitVec.ofNat 64 a)
    (sRootsIn : ∀ a, Loc.slot a ∈ machRoots MachEv.Arch.x86 abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      InStack MachEv.Arch.x86 s a.toNat)
    (saveIn : ∀ r b, saveSlot MachEv.Arch.x86 prog t.func (t.m.regs MachEv.Arch.x86.spReg) r = some b →
      InStack MachEv.Arch.x86 t b.toNat)
    (ctxApart : ∀ f, CtxReal abi f → ¬ InStack MachEv.Arch.x86 t (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    (ten : FrameUp MachEv.Arch.x86 prog t) :
    ∀ r b, saveSlot MachEv.Arch.x86 prog t.func (t.m.regs MachEv.Arch.x86.spReg) r = some b →
      Loc.reg r ∉ machRoots MachEv.Arch.x86 abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      Loc.slot b ∉ machRoots MachEv.Arch.x86 abi prog t (t.m.pc + 1) liveX written := by
  intro r b hb
  rcases fits t.func with h0 | ⟨hfit, hf⟩
  · exfalso
    obtain ⟨k, hk, -, -⟩ := saveSlot_x86 hb
    rw [noSave0 h0] at hk
    simp at hk
  · have hfit' : 8 * (prog.saved MachEv.Arch.x86 t.func).length ≤ prog.frameSize t.func := by
      simpa [MachEv.Arch.x86] using hfit
    exact saveNotRoot_x86 hfr sen hsp rootsIn hfit' hf save sRootsIn saveIn ctxApart ten r b hb

end BeamcProofs.RouteB.Checker.Callee
