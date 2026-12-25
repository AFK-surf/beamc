import BeamcProofs.RouteB.Checker.CallGeoSave
import BeamcProofs.RouteB.E2.EnterInv
import BeamcProofs.Sim.F0.Shared

/-!
# The frame geometry of the callee contract (`CUT-P-CALLEE`; P1)

`CalleeObligations.call` asks for `CallGeo` at every inner call site and for the frame flag `Up`;
`exit` asks for `ExitGeo` and `Up = false` at the return edge. This file proves them, on both
architectures, from

* `FrameCert`: what the certificate says of every function's frame (`FrameFits`, 8-byte frames, no
  saved CSR without a frame, `RootsInFrame`, register roots only among the saved CSRs);
* `Chain` at the caller: the activations' frames lie one above the other below `stackTop` (kept by
  `chain_callee` at the call, so an induction over the calls carries it);
* `AtCall`: at the callee's call site, its frame is up with the body SP one frame and one return
  address below the caller's SP. This is all the callee's own walk has to give, and it gives it
  from the producer's stack offset (`atCall_of_offset`).

`Up` is read off the machine state (`spUp`): the callee's SP is not the entry SP. So `exit` gives
`Up = false` by itself (a `Ret` runs at the frame's SP), and a frameless callee, whose SP never
moves, is always "down", which changes nothing (`soFar_frameView`: it saves no CSR).
-/

namespace BeamcProofs.RouteB.Checker.Callee

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (saveBytes RootsInFrame)
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-! ## The static facts -/

/-- **What the checks say of every function's frame.** The checks named are the strict route's
(`check_func_cert`); on the cut route `CalleeFrameCut.frameCert_of_cut` gives `fits`, `frame8` and
`noSave0` from the producer, and `slots` waits for `check_func_struct` (#1933). -/
structure FrameCert (arch : MachEv.Arch) (prog : MachEv.Prog) : Prop where
  /-- Cert `frame_fits`: a nonzero frame holds its save area and is below `2 ^ 31`. -/
  fits : prog.FrameFits arch
  /-- Cert `parity` (`(frame + raPush) % 16 = 0`), `segprod`'s `frame_fits`: 8-byte frames. -/
  frame8 : ∀ g, prog.frameSize g % 8 = 0
  /-- Cert reject 65 (`csr_mask_frame_ok`): no saved CSR without a frame. -/
  noSave0 : ∀ g, prog.frameSize g = 0 → prog.saved arch g = []
  /-- Cert `roots_in_frame`: a StackMap slot lies below the save area. -/
  slots : ∀ g, RootsInFrame arch prog g
  /-- Every register root of a StackMap row is a CSR its function saves. The selection does keep
  `Term`s in callee-saved registers across calls (`mach::record_value_root`, `GcLocKind::PhysReg`), and
  computes the mask from every location it uses; on the cut route it is
  reason 115 of CUT-STRUCT-UNCHECKED (`cert::reg_roots_saved`, #1933). -/
  regs : ∀ g p rs, prog.stackRoots g p = some rs → ∀ r, FLoc.reg r ∈ rs → r ∈ prog.saved arch g

/-- **The save area's layout**: one 8-byte slot per saved CSR, at the top of the frame. -/
structure SaveLayout (arch : MachEv.Arch) : Prop where
  ra8 : arch.raPush % 8 = 0
  slot : ∀ frame n k, k < n → 8 * (n + (if arch.lr.isSome then 1 else 0)) ≤ frame →
    frame - 8 * (n + (if arch.lr.isSome then 1 else 0)) ≤ arch.csrSaveSlotOffset frame n k ∧
    arch.csrSaveSlotOffset frame n k + 8 ≤ frame ∧
    (frame % 8 = 0 → arch.csrSaveSlotOffset frame n k % 8 = 0)
  inj : ∀ frame n k k', k < n → k' < n → 8 * (n + (if arch.lr.isSome then 1 else 0)) ≤ frame →
    arch.csrSaveSlotOffset frame n k = arch.csrSaveSlotOffset frame n k' → k = k'

theorem saveLayout_x86 : SaveLayout MachEv.Arch.x86 where
  ra8 := rfl
  slot := fun frame n k hk h => by
    simp only [MachEv.Arch.x86, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h ⊢
    omega
  inj := fun frame n k k' hk hk' h e => by
    simp only [MachEv.Arch.x86, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h e
    omega

theorem saveLayout_a64 : SaveLayout MachEv.Arch.a64 where
  ra8 := rfl
  slot := fun frame n k hk h => by
    simp only [MachEv.Arch.a64, Option.isSome_some, ↓reduceIte] at h ⊢
    omega
  inj := fun frame n k k' hk hk' h e => by
    simp only [MachEv.Arch.a64, Option.isSome_some, ↓reduceIte] at h e
    omega

/-- The registers the caller keeps things in survive a return edge. -/
def RetKeeps (arch : MachEv.Arch) : Prop :=
  ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg) →
    r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ r ≠ arch.retReg

theorem retKeeps_x86 : RetKeeps MachEv.Arch.x86 := by
  intro r h
  simp only [MachEv.Arch.x86, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    true_and] at h ⊢
  omega

theorem retKeeps_a64 : RetKeeps MachEv.Arch.a64 := by
  intro r h
  simp only [MachEv.Arch.a64, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

theorem toNat_add_ofNat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **Where a save slot is**: in the frame's save area, 8-aligned from the body SP. -/
theorem saveSlot_in (lay : SaveLayout arch) (c : FrameCert arch prog) {g r : Nat}
    {sp b : BitVec 64} (h : saveSlot arch prog g sp r = some b) :
    ∃ o, b = sp + BitVec.ofNat 64 o ∧ prog.frameSize g - saveBytes arch prog g ≤ o ∧
      o + 8 ≤ prog.frameSize g ∧ o % 8 = 0 := by
  unfold saveSlot at h
  cases hk : (prog.saved arch g).idxOf? r with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    obtain ⟨hlt, -⟩ := idxOf?_some hk
    rcases c.fits g with h0 | ⟨hfit, -⟩
    · rw [c.noSave0 g h0] at hlt; simp at hlt
    · obtain ⟨h1, h2, h3⟩ := lay.slot _ _ k hlt hfit
      exact ⟨_, (Option.some.inj h).symm, h1, h2, h3 (c.frame8 g)⟩

/-- Two CSRs have two save slots. -/
theorem saveSlot_inj (lay : SaveLayout arch) (c : FrameCert arch prog) {g r r' : Nat}
    {sp b : BitVec 64} (room : sp.toNat + prog.frameSize g < 2 ^ 64)
    (h : saveSlot arch prog g sp r = some b) (h' : saveSlot arch prog g sp r' = some b) : r = r' := by
  unfold saveSlot at h h'
  cases hk : (prog.saved arch g).idxOf? r with
  | none => rw [hk] at h; cases h
  | some k =>
    cases hk' : (prog.saved arch g).idxOf? r' with
    | none => rw [hk'] at h'; cases h'
    | some k' =>
      rw [hk] at h; rw [hk'] at h'
      obtain ⟨hlt, hr⟩ := idxOf?_some hk
      obtain ⟨hlt', hr'⟩ := idxOf?_some hk'
      rcases c.fits g with h0 | ⟨hfit, -⟩
      · rw [c.noSave0 g h0] at hlt; simp at hlt
      · obtain ⟨-, h2, -⟩ := lay.slot _ _ k hlt hfit
        obtain ⟨-, h2', -⟩ := lay.slot _ _ k' hlt' hfit
        have e := congrArg BitVec.toNat ((Option.some.inj h).trans (Option.some.inj h').symm)
        simp only at e
        rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at e
        have : k = k' := lay.inj _ _ k k' hlt hlt' hfit (by omega)
        subst this
        rw [hr] at hr'
        exact Option.some.inj hr'

/-! ## The activations' frames, one above the other -/

/-- **The callers' frames from entry SP `E` up**: each recorded SP is the entry SP of the activation
inside it, and each caller's entry SP is its frame above its own body SP; the outermost entry SP
has the boot return address above it, below `top` (`EntryInit`). -/
def Chain (arch : MachEv.Arch) (prog : MachEv.Prog) (top : Nat) : Nat → List MachFrame → Prop
  | E, [] => E + arch.raPush ≤ top
  | E, fr :: rest => fr.sp.toNat = E ∧ Chain arch prog top (E + arch.raPush + prog.frameSize fr.func) rest

/-- **The activation chain of a state whose frame is up** (`Pre`'s geometry part). -/
def ChainUp (arch : MachEv.Arch) (prog : MachEv.Prog) (s : State W) : Prop :=
  (s.m.regs arch.spReg).toNat % 8 = 0 ∧
  Chain arch prog s.stackTop.toNat
    ((s.m.regs arch.spReg).toNat + prog.frameSize s.func) s.frames

theorem chain_le {top : Nat} : ∀ {l : List MachFrame} {E : Nat}, Chain arch prog top E l →
    E + arch.raPush ≤ top
  | [], _, h => h
  | _ :: _, _, h => by have := chain_le h.2; omega

theorem chain_mem {top : Nat} : ∀ {l : List MachFrame} {E : Nat}, Chain arch prog top E l →
    ∀ fr ∈ l, E ≤ fr.sp.toNat ∧ fr.sp.toNat + arch.raPush + prog.frameSize fr.func ≤ top
  | [], _, _, _, h => by simp at h
  | fr0 :: rest, E, h, fr, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · have := chain_le h.2; have := h.1; omega
    · have := chain_mem h.2 fr hm; omega

/-- Every caller's body SP is 8-aligned when the innermost entry SP is. -/
theorem chain_mem8 (lay : SaveLayout arch) (c : FrameCert arch prog) {top : Nat} :
    ∀ {l : List MachFrame} {E : Nat}, E % 8 = 0 → Chain arch prog top E l →
      ∀ fr ∈ l, (fr.sp.toNat + arch.raPush) % 8 = 0
  | [], _, _, _, _, h => by simp at h
  | fr0 :: rest, E, h8, h, fr, hm => by
    have ra8 := lay.ra8
    have f8 := c.frame8 fr0.func
    rcases List.mem_cons.mp hm with rfl | hm
    · have := h.1; omega
    · exact chain_mem8 lay c (by omega) h.2 fr hm

/-- The body SP of the current activation and of every caller, with its frame, in the live stack. -/
theorem younger_in {s : State W} (g : ChainUp arch prog s) {j : Nat} {gb : Nat × BitVec 64}
    (h : gb ∈ youngerFrames arch s j) :
    (s.m.regs arch.spReg).toNat ≤ gb.2.toNat ∧
      gb.2.toNat + prog.frameSize gb.1 ≤ s.stackTop.toNat := by
  have ht := s.stackTop.isLt
  simp only [youngerFrames, List.mem_append, List.mem_map, List.mem_reverse] at h
  rcases h with ⟨fr, hfr, rfl⟩ | h
  · obtain ⟨h1, h2⟩ := chain_mem g.2 fr (List.mem_of_mem_take hfr)
    simp only
    rw [toNat_add_ofNat (by omega)]
    omega
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      have := chain_le g.2
      simp only
      omega
    · simp at h

/-- The body SPs of the current activation and of its callers are 8-aligned. -/
theorem younger_al (lay : SaveLayout arch) (c : FrameCert arch prog) {s : State W} (g : ChainUp arch prog s) {j : Nat}
    {gb : Nat × BitVec 64} (h : gb ∈ youngerFrames arch s j) : gb.2.toNat % 8 = 0 := by
  have ht := s.stackTop.isLt
  simp only [youngerFrames, List.mem_append, List.mem_map, List.mem_reverse] at h
  rcases h with ⟨fr, hfr, rfl⟩ | h
  · have hm := List.mem_of_mem_take hfr
    obtain ⟨-, h2⟩ := chain_mem g.2 fr hm
    simp only
    rw [toNat_add_ofNat (by omega)]
    exact chain_mem8 lay c (by have := g.1; have := c.frame8 s.func; omega) g.2 fr hm
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      exact g.1
    · simp at h

/-- **Where a level's root in memory is**: in the live stack, below an 8-aligned address of it (its frame's end, or, for
a saved register, its save slot's). -/
theorem slotRoot_in (lay : SaveLayout arch) (c : FrameCert arch prog) {s : State W} (g : ChainUp arch prog s) {i : Nat}
    {x : FLoc} {b : BitVec 64} (hi : i ≤ s.frames.length) (hx : x ∈ rowAt prog s i)
    (hl : lvlLoc arch prog s 0 i x = .slot b) :
    ∃ hi', (s.m.regs arch.spReg).toNat ≤ b.toNat ∧ b.toNat + 8 ≤ hi' ∧ hi' % 8 = 0 ∧ hi' ≤ s.stackTop.toNat := by
  have htz := s.stackTop.isLt
  have ra8 := lay.ra8
  cases i with
  | zero =>
    cases x with
    | reg r => simp [lvlLoc, FLoc.at] at hl
    | slot off =>
      have hb : s.m.regs arch.spReg + BitVec.ofNat 64 off = b := by simpa [lvlLoc, FLoc.at] using hl
      subst hb
      have le := chain_le g.2
      have f8 := c.frame8 s.func
      have al := g.1
      cases hrs : prog.stackRoots s.func (s.m.pc + 1) with
      | none => simp [rowAt, hrs] at hx
      | some rs =>
        have sz := c.slots _ _ rs hrs _ (by simpa [rowAt, hrs] using hx) off rfl
        refine ⟨(s.m.regs arch.spReg).toNat + prog.frameSize s.func, ?_, ?_, by omega, by omega⟩ <;>
          rw [toNat_add_ofNat (by omega)] <;> omega
  | succ j =>
    obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hl' : frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) x = .slot b := by
      simpa [lvlLoc, hj] using hl
    cases x with
    | slot off =>
      have hb : fr.sp + BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 off = b := by simpa [frameLoc] using hl'
      subst hb
      have hx' : FLoc.slot off ∈ (prog.stackRoots fr.func fr.retOp).getD [] := by simpa [rowAt, hj] using hx
      obtain ⟨m1, m2⟩ := chain_mem g.2 fr (List.mem_of_getElem? hj)
      have al := chain_mem8 lay c (by have := g.1; have := c.frame8 s.func; omega) g.2 fr (List.mem_of_getElem? hj)
      have f8 := c.frame8 fr.func
      cases hrs : prog.stackRoots fr.func fr.retOp with
      | none => rw [hrs] at hx'; simp at hx'
      | some rs =>
        have hm : FLoc.slot off ∈ rs := by rw [hrs] at hx'; simpa using hx'
        have sz := c.slots _ _ rs hrs _ hm off rfl
        refine ⟨fr.sp.toNat + arch.raPush + prog.frameSize fr.func, ?_, ?_, by omega, m2⟩ <;>
          rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)] <;> omega
    | reg r =>
      simp only [frameLoc] at hl'
      split at hl'
      · rename_i b' hb
        simp only [Loc.slot.injEq] at hl'
        subst hl'
        obtain ⟨gb, hgb, hs⟩ := List.exists_of_findSome?_eq_some hb
        obtain ⟨h3, h4⟩ := younger_in g hgb
        have h5 := younger_al lay c g hgb
        obtain ⟨o, rfl, -, ho, ho8⟩ := saveSlot_in lay c hs
        have e := toNat_add_ofNat (a := gb.2) (n := o) (by omega)
        exact ⟨(gb.2 + BitVec.ofNat 64 o).toNat + 8, by omega, le_rfl, by omega, by omega⟩
      · cases hl'

/-- **The current row's slots lie in the live stack.** -/
theorem curRoots_of (c : FrameCert arch prog) {s : State W} (g : ChainUp arch prog s) :
    CurRootsInStack arch prog s.m.pc s := by
  intro off h
  cases hr : prog.stackRoots s.func (s.m.pc + 1) with
  | none => rw [hr] at h; simp at h
  | some rs =>
    rw [hr] at h
    have := c.slots _ _ rs hr _ (by simpa using h) off rfl
    have := chain_le g.2
    omega

/-- **The callers' roots in memory lie in the live stack.** -/
theorem callerRoots_of (lay : SaveLayout arch) (c : FrameCert arch prog) {s : State W}
    (g : ChainUp arch prog s) : RootsInStack arch prog s := by
  have ht := s.stackTop.isLt
  rintro ⟨fr, j⟩ hz x hx a ha
  have hm : fr ∈ s.frames := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)
  obtain ⟨h1, h2⟩ := chain_mem g.2 fr hm
  cases x with
  | slot off =>
    simp only [frameLoc, Loc.slot.injEq] at ha
    subst ha
    cases hr : prog.stackRoots fr.func fr.retOp with
    | none => simp only at hx; rw [hr] at hx; simp at hx
    | some rs =>
      simp only at hx
      rw [hr] at hx
      have := c.slots _ _ rs hr _ (by simpa using hx) off rfl
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      omega
  | reg r =>
    simp only [frameLoc] at ha
    split at ha
    · rename_i b hb
      simp only [Loc.slot.injEq] at ha
      subst ha
      obtain ⟨gb, hgb, hs⟩ := List.exists_of_findSome?_eq_some hb
      obtain ⟨h3, h4⟩ := younger_in g hgb
      obtain ⟨o, rfl, -, ho, -⟩ := saveSlot_in lay c hs
      rw [toNat_add_ofNat (by omega)]
      omega
    · simp at ha

/-! ## An inner call site -/

/-- **The callee at one of its own call sites, against its caller's SP** (what the callee's walk
gives there, `atCall_of_offset`): its frame up, its body SP one frame and one return address below
the caller's SP, on the same stack (`stack_run`). -/
structure AtCall (arch : MachEv.Arch) (prog : MachEv.Prog) (s t : State W) : Prop where
  up : FrameUp arch prog t
  sp : (t.m.regs arch.spReg).toNat + prog.frameSize t.func + arch.raPush =
    (s.m.regs arch.spReg).toNat
  top : t.stackTop = s.stackTop

/-- Every edge keeps the stack's bounds. -/
theorem stack_step {s s' : State W} {tr : Trace} (e : MachEvStep arch abi prog tbl runtime s tr s') :
    s'.stackTop = s.stackTop ∧ s'.stackLo = s.stackLo := by
  cases e with
  | rtCall _ _ _ h =>
    unfold RowSat at h
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  | _ => exact ⟨rfl, rfl⟩

/-- A run keeps the stack's bounds: the callee and its inner calls run on their caller's stack. -/
theorem stack_run {s s' : State W} {tr : Trace} (r : Run arch abi prog tbl runtime s tr s') :
    s'.stackTop = s.stackTop ∧ s'.stackLo = s.stackLo := by
  induction r with
  | refl => exact ⟨rfl, rfl⟩
  | step e _ ih => exact ⟨ih.1.trans (stack_step e).1, ih.2.trans (stack_step e).2⟩

/-- The edge out of a call site has room for the return address above `stackLo`. -/
theorem callSite_lo {t : State W} {tr : Trace} {t₁ : State W} (site : CallSite prog tbl t)
    (e : MachEvStep arch abi prog tbl runtime t tr t₁) :
    t.stackLo.toNat + arch.raPush ≤ (t.m.regs arch.spReg).toNat := by
  obtain ⟨-, sp, h⟩ := callSite_step site e
  have len := congrArg List.length h
  simp only [List.length_cons] at len
  cases e with
  | callFunc _ _ _ _ lo => exact lo
  | callInd _ _ _ _ lo => exact lo
  | rtCall _ _ _ hrow =>
    exfalso
    unfold RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    split at hres
    · rw [hres.2.2.1] at len; omega
    · rw [hres.2.2.1] at len; omega
    · rw [hres.2.1] at len; simp at len
  | ret _ _ hfr =>
    exfalso; have l2 := congrArg List.length hfr; simp only [List.length_cons] at l2 len; omega
  | xret _ _ _ hfr =>
    exfalso; have l2 := congrArg List.length hfr; simp only [List.length_cons] at l2 len; omega
  | _ => exfalso; simp at len

/-- **`AtCall` from the producer's stack offset** (`CutWalk.TgtPc`'s SP and `EnterInv` conjuncts):
the pinned entry SP is the one the call pushed, SP is it plus the offset `d`, and at a call of a
framed function `d ≠ 0` (`RouteB/E2/Framed.lean`, `call_roots_framed`). The stack starts above
`2 ^ 31` (`EntryInit`), so a frame does not wrap below it. -/
theorem atCall_of_offset (c : FrameCert arch prog) {s t : State W} {pinSp : BitVec 64}
    {d : Aeneas.Std.I64}
    (hp : pinSp = s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush)
    (hsp : t.m.regs arch.spReg = pinSp + d.bv)
    (ent : BeamcProofs.RouteB.E2.EnterInv (prog.frameSize t.func) t d.val)
    (framed : prog.frameSize t.func ≠ 0 → d.val ≠ 0) (low : 2 ^ 31 ≤ s.stackLo.toNat)
    (room : s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    (top : t.stackTop = s.stackTop) : AtCall arch prog s t := by
  have hs := (s.m.regs arch.spReg).isLt
  have er : (BitVec.ofNat 64 arch.raPush).toNat = arch.raPush := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpn : pinSp.toNat = (s.m.regs arch.spReg).toNat - arch.raPush := by
    rw [hp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, er]; omega), er]
  have hd : d.bv = BitVec.ofInt 64 d.val := (BitVec.ofInt_toInt (x := d.bv)).symm
  by_cases h0 : prog.frameSize t.func = 0
  · have hz : d.val = 0 := by
      rcases ent with h | ⟨h, -⟩
      · exact h
      · rw [h, h0]; rfl
    refine ⟨.inr (c.noSave0 _ h0), ?_, top⟩
    have hsp0 : t.m.regs arch.spReg = pinSp := by rw [hsp, hd, hz]; simp
    rw [hsp0, hpn, h0]
    omega
  · obtain ⟨hv, en⟩ := ent.resolve_left (framed h0)
    have h31 : prog.frameSize t.func < 2 ^ 31 := ((c.fits t.func).resolve_left h0).2
    have ef : (BitVec.ofNat 64 (prog.frameSize t.func)).toNat = prog.frameSize t.func := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨.inl en, ?_, top⟩
    have hsp1 : t.m.regs arch.spReg = pinSp - BitVec.ofNat 64 (prog.frameSize t.func) := by
      rw [hsp, hd, hv, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
    rw [hsp1, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ef]; omega), ef]
    omega

/-- **The chain at the callee's own call site** (`CalleeObligations.pre`'s geometry part). -/
theorem chain_callee (lay : SaveLayout arch) (c : FrameCert arch prog) {s t : State W}
    (g : ChainUp arch prog s)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames) (at_ : AtCall arch prog s t) : ChainUp arch prog t := by
  have hs := (s.m.regs arch.spReg).isLt
  have h1 := at_.sp
  have h8 := c.frame8 t.func
  have ra8 := lay.ra8
  have hsp : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat =
      (s.m.regs arch.spReg).toNat - arch.raPush := by
    have e : (BitVec.ofNat 64 arch.raPush).toNat = arch.raPush := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e]
  refine ⟨by have := g.1; omega, ?_⟩
  rw [hfr, at_.top]
  refine ⟨by rw [hsp]; omega, ?_⟩
  have e : (t.m.regs arch.spReg).toNat + prog.frameSize t.func + arch.raPush +
      prog.frameSize s.func = (s.m.regs arch.spReg).toNat + prog.frameSize s.func := by omega
  simp only
  rw [e]
  exact g.2

/-- **`CallGeo` at an inner call site**, from the certificate's frame facts, the caller's chain and
the callee's position. -/
theorem callGeo_of {row : AbiRow} (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s t : State W} (g : ChainUp arch prog s) (sup : FrameUp arch prog s)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames) (at_ : AtCall arch prog s t) (sep : Separated arch abi t)
    (lo : t.stackLo.toNat ≤ (t.m.regs arch.spReg).toNat) : CallGeo arch abi prog row s t := by
  have hs := (s.m.regs arch.spReg).isLt
  have ht := s.stackTop.isLt
  have h1 := at_.sp
  have h8 := c.frame8 t.func
  have ra8 := lay.ra8
  have al := g.1
  have le := chain_le g.2
  have own : ∀ off, FLoc.slot off ∈ (prog.stackRoots t.func (t.m.pc + 1)).getD [] →
      off + 8 + saveBytes arch prog t.func ≤ prog.frameSize t.func := by
    intro off h
    cases hr : prog.stackRoots t.func (t.m.pc + 1) with
    | none => rw [hr] at h; simp at h
    | some rs => rw [hr] at h; exact c.slots _ _ rs hr _ (by simpa using h) off rfl
  have save : ∀ r b, t.entered = true →
      saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      ∀ a, InStack arch s a → b ≠ BitVec.ofNat 64 a := by
    rintro r b - hb a ⟨ha1, ha2⟩ e
    obtain ⟨o, rfl, -, ho, -⟩ := saveSlot_in lay c hb
    have e2 := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e2
    omega
  have saveIn : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      InStack arch t b.toNat ∧ b.toNat % 8 = 0 := by
    intro r b hb
    obtain ⟨o, rfl, -, ho, ho8⟩ := saveSlot_in lay c hb
    unfold InStack
    rw [toNat_add_ofNat (by omega), at_.top]
    omega
  refine ⟨at_.up, fun a ⟨ha1, ha2⟩ => ⟨by omega, by rw [at_.top]; exact ha2⟩, ?_, save, ?_, saveIn, ?_⟩
  · intro x hx a ⟨ha1, ha2⟩ e
    cases x with
    | reg r => simp [FLoc.at] at e
    | slot off =>
      have := own off hx
      simp only [FLoc.at, Loc.slot.injEq] at e
      have e2 := congrArg BitVec.toNat e
      rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e2
      omega
  · intro r hr hn
    cases hrs : prog.stackRoots t.func (t.m.pc + 1) with
    | none => rw [hrs] at hr; simp at hr
    | some rs =>
      rw [hrs] at hr
      have hm := c.regs _ _ rs hrs r (by simpa using hr)
      simp only [saveSlot, Option.map_eq_none_iff, List.idxOf?_eq_none_iff] at hn
      exact hn hm
  · refine saveNotRoot_of hfr sup (BitVec.sub_add_cancel _ _) ?_ ?_ save
      (sRootsIn_of (curRoots_of c g) (callerRoots_of lay c g)) (fun r b h => (saveIn r b h).1)
      (ctxApart_of_sep sep lo) at_.up
    · intro rs hrs off hoff r b hb e
      have h2 := own off (by rw [hrs]; simpa using hoff)
      obtain ⟨o, rfl, ho1, ho2, -⟩ := saveSlot_in lay c hb
      have e2 := congrArg BitVec.toNat e
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at e2
      omega
    · intro r r' b hb hb'
      exact saveSlot_inj lay c (by omega) hb hb'

/-! ## The frame flag -/

/-- **`Up`, read off the machine**: the callee's SP is not its entry SP (the caller's SP less the
return address). -/
def spUp (arch : MachEv.Arch) (s t : State W) : Bool :=
  decide (t.m.regs arch.spReg ≠ s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush)

/-- At an inner call site the frame is up, or there is none and no CSR is saved. -/
theorem spUp_call (c : FrameCert arch prog) {s t : State W} (at_ : AtCall arch prog s t) :
    spUp arch s t = true ∨ prog.saved arch t.func = [] := by
  by_cases h0 : prog.frameSize t.func = 0
  · exact .inr (c.noSave0 _ h0)
  · refine .inl (decide_eq_true fun e => h0 ?_)
    have hs := (s.m.regs arch.spReg).isLt
    have h1 := at_.sp
    have e2 := congrArg BitVec.toNat e
    have er : (BitVec.ofNat 64 arch.raPush).toNat = arch.raPush := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, er]; omega), er] at e2
    omega

/-- An inner call gives SP back, so the flag is as at the call. -/
theorem spUp_congr {s t t' : State W} (sp : t'.m.regs arch.spReg = t.m.regs arch.spReg) :
    spUp arch s t' = spUp arch s t := by
  simp [spUp, sp]

/-- **At the return edge the frame is down**: `Ret` (and a tail jump to `beamc_xret`) runs at the
SP the call pushed. -/
theorem spUp_exit {s t : State W} {tr : Trace} {t' : State W}
    (e : MachEvStep arch abi prog tbl runtime t tr t')
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames) (hf : t'.frames = s.frames) (npc : t'.m.pc ≠ 0) : spUp arch s t = false := by
  have down : t.m.regs arch.spReg = s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush →
      spUp arch s t = false := fun h => by simp [spUp, h]
  cases e with
  | ret _ _ hfr' hsp =>
    rw [hfr] at hfr'; simp only [List.cons.injEq] at hfr'; obtain ⟨rfl, rfl⟩ := hfr'
    exact down hsp
  | xret _ _ _ hfr' hsp =>
    rw [hfr] at hfr'; simp only [List.cons.injEq] at hfr'; obtain ⟨rfl, rfl⟩ := hfr'
    exact down hsp
  | rtCall _ _ _ h =>
    exfalso
    unfold RowSat at h
    obtain ⟨hres, -⟩ := h
    split at hres
    · have h3 := congrArg List.length hres.2.2.1
      rw [hf, hfr] at h3
      simp at h3
    · have h3 := congrArg List.length hres.2.2.1
      rw [hf, hfr] at h3
      simp at h3
    · exact npc hres.1
  | _ =>
    exfalso
    have l1 := congrArg List.length hf
    have l2 := congrArg List.length hfr
    simp only [List.length_cons] at l1 l2
    omega

/-- **A register root of a level is a callee-saved register** (`FrameCert.regs`). -/
theorem regRoot_csr (c : FrameCert arch prog) {s : State W} {i r : Nat} (h : FLoc.reg r ∈ rowAt prog s i) :
    r ∈ arch.csrs := by
  have row : ∀ g p, FLoc.reg r ∈ (prog.stackRoots g p).getD [] → r ∈ arch.csrs := by
    intro g p hr
    cases hrs : prog.stackRoots g p with
    | none => rw [hrs] at hr; simp at hr
    | some rs =>
      rw [hrs] at hr
      exact (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset (c.regs _ _ rs hrs r (by simpa using hr))
  cases i with
  | zero => exact row _ _ h
  | succ j =>
    cases hj : s.frames[j]? with
    | none => simp [rowAt, hj] at h
    | some fr => exact row fr.func fr.retOp (by simpa [rowAt, hj] using h)

/-- **`ExitGeo`**: the registers the caller's roots, its CSRs, `ctx` and the heap top live in
survive a return edge. -/
theorem exitGeo_of (c : FrameCert arch prog) (k : RetKeeps arch) (s t : State W) :
    ExitGeo arch prog s t where
  kept := fun r h => by
    rcases h with h | h | h | ⟨i, h⟩
    · exact k r (.inl h)
    · exact k r (.inr (.inl h))
    · exact k r (.inr (.inr h))
    · exact k r (.inl (regRoot_csr c h))

/-! ## The two obligations' geometry -/

/-- **`CalleeObligations.call` but for the walk**: with `Up := spUp`, the geometry conjuncts at an
inner call site, from `AtCall` and the young generation and `ctx` apart from the stack
(`Separated`). -/
theorem call_geo {row : AbiRow} (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s t t₁ t' : State W} (site : CallSite prog tbl t)
    (e : MachEvStep arch abi prog tbl runtime t [] t₁) (g : ChainUp arch prog s) (sup : FrameUp arch prog s)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames) (at_ : AtCall arch prog s t) (sep : Separated arch abi t)
    (cb : CallBack arch abi prog row t t') :
    CallGeo arch abi prog row s t ∧ (spUp arch s t = true ∨ prog.saved arch t.func = []) ∧
      spUp arch s t' = spUp arch s t :=
  ⟨callGeo_of lay c g sup hfr at_ sep (by have := callSite_lo site e; omega), spUp_call c at_, spUp_congr cb.sp⟩

/-- **`CalleeObligations.exit` but for the outcome**: with `Up := spUp`, the geometry conjuncts at
the return edge; nothing of the walk is needed. -/
theorem exit_geo (c : FrameCert arch prog) (k : RetKeeps arch) {s t : State W} {tr : Trace}
    {t' : State W} (e : MachEvStep arch abi prog tbl runtime t tr t')
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames) (hf : t'.frames = s.frames) (hpc : t'.m.pc = s.m.pc + 1) :
    spUp arch s t = false ∧ ExitGeo arch prog s t :=
  ⟨spUp_exit e hfr hf (by omega), exitGeo_of c k s t⟩

end BeamcProofs.RouteB.Checker.Callee
