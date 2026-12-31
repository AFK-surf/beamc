/-
x86-64 `GrowStack` refines `MachEv`'s runtime-call edge with the `.grow` row (Front B V1.6b).

From the ISA facts of `X86GrowSite` (site → shared stub → thunk → resume, the thunk under the
trusted `X86GrowThunk`, R-GROW) this file proves `RowSat` for `abiTable`'s `.grow` row and the
`MachEvStep.rtCall` edge, with the resumed ISA state related (`RegsRelX86`) to the Mach state
after the edge. `RowSat (.grow)` is proved, not assumed.

Premises besides the bytes and the contract:
* `Separated` (MachEv's own invariant), `CallSiteOk`'s SP bounds and alignment, `ctx` in `r15`;
* `hslot`: the return-address slot `[SP − 8, SP)` the site call writes lies in the process
  stack (`stackLo + 8 ≤ SP`: a `GrowStack` runs at the entry SP, at or above `stack_limit`);
* `hapart`: the real `ctx` words do not overlap `stack_limit` / `saved_sp` (the `offset_of!`
  layout, `AbiOk.apart` with no wrap-around);
* `hown`: runtime-owned memory (the scheduler's OS stack the thunk runs on) is outside the
  process stack, the young generation and the real `ctx` words (R-RT-SEPARATED); `hownOff` /
  `hownBins`: and outside the heap words of `proc.off` and the off-heap binaries;
* `henv` / `hrun`: the Mach state's constants are its function's, and it is running.
-/
import BeamcProofs.Sim.MachToIsa.X86GrowSite
import BeamcProofs.Sim.MachToIsa.X86CallMachEv
import BeamcProofs.Sim.BinsKeep

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The Mach state after the `.grow` edge: next op, registers and memory as the ISA left them,
flags forgotten. -/
def x86GrowM (m : MState) (t' : X86St) : MState :=
  { m with pc := m.pc + 1, regs := t'.r, mem := t'.mem, flags := none, mulOverflow := none,
           xflags := none }

theorem byte_toNat (p : BitVec 64) (i : Nat) (hi : i < 8) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem read64_congr {m m' : Memory} {p : BitVec 64}
    (h : ∀ i < 8, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    m'.read64 p = m.read64 p := by
  have k0 : m' p = m p := by simpa using h 0 (by decide)
  change m' (p + BitVec.ofNat 64 7) ++ m' (p + BitVec.ofNat 64 6) ++
    m' (p + BitVec.ofNat 64 5) ++ m' (p + BitVec.ofNat 64 4) ++
    m' (p + BitVec.ofNat 64 3) ++ m' (p + BitVec.ofNat 64 2) ++
    m' (p + BitVec.ofNat 64 1) ++ m' p =
    m (p + BitVec.ofNat 64 7) ++ m (p + BitVec.ofNat 64 6) ++ m (p + BitVec.ofNat 64 5) ++
    m (p + BitVec.ofNat 64 4) ++ m (p + BitVec.ofNat 64 3) ++ m (p + BitVec.ofNat 64 2) ++
    m (p + BitVec.ofNat 64 1) ++ m p
  rw [k0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

/-- A word none of whose bytes changed reads the same. -/
theorem read64_keep {m m' : Memory} {p : BitVec 64} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ a : BitVec 64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 8 → m' a = m a) :
    m'.read64 p = m.read64 p :=
  read64_congr fun i hi =>
    h _ (by rw [byte_toNat p i hi hp]; omega) (by rw [byte_toNat p i hi hp]; omega)

theorem slot_toNat (sp : BitVec 64) (k : Nat) (hk : k < 8) (h8 : 8 ≤ sp.toNat) :
    (sp - 8 + BitVec.ofNat 64 k).toNat = sp.toNat - 8 + k := by
  have h1 : (sp - 8).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h8)]
    rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by have := sp.isLt; omega)]

/-- The `ctx` word address of field `f`. -/
abbrev ctxAt (abi : Abi) (ms : State W) (f : CtxField) : BitVec 64 :=
  ms.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)

theorem x86GrowM_rel (m : MState) (t' : X86St) : RegsRelX86 (x86GrowM m t') t' :=
  ⟨fun _ _ => rfl, fun a b h => by simp [x86GrowM] at h, rfl, fun ov h => by simp [x86GrowM] at h,
    fun src h => by simp [x86GrowM] at h⟩

/-- **`RowSat` for the `.grow` row** (x86-64), from the resume facts of `x86_grow_resume`. -/
theorem x86_growStack_rowSat {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (ms : State W) (s t' : X86St) (frame : Std.U32) (owned : BitVec 64 → Prop)
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some (.GrowStack frame))
    (hr : RegsRelX86 ms.m s) (henv : ms.m.env = prog.consts ms.func)
    (hsep : Separated Arch.x86 abi ms)
    (hslot : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (htop : (ms.m.regs 4).toNat ≤ ms.stackTop.toNat)
    (hapart : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ∀ g, (g = .stackLimit ∨ g = .savedSp) →
        (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
          (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat)
    (hown : ∀ a, owned a → ¬ (ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < ms.stackTop.toNat) ∧
      ¬ (ms.proc.youngLo.toNat ≤ a.toNat ∧ a.toNat < (ms.m.regs 13).toNat) ∧
      ∀ f, CtxReal abi f → ¬ InWord (ctxAt abi ms f) a)
    (hownOff : ∀ a, owned a → ∀ w, ((ms.proc.off w).orElse fun _ => prog.literals w).isSome →
      ¬ (w ≤ a.toNat ∧ a.toNat < w + 8))
    (hownBins : ∀ a, owned a → ¬ BinsByte ms a)
    (hownBuf : ∀ a, owned a → ¬ ((ctxWord abi ms .xExtra).toNat ≤ a.toNat ∧
      a.toNat < (ctxWord abi ms .xExtra).toNat + 8 * xExtraCap abi))
    (sp : t'.r 4 = s.r 4) (keep : ∀ r ∈ x86GrowKept, t'.r r = s.r r)
    (mem : ∀ a, t'.mem a ≠ s.mem a →
      (∃ k < 8, a = s.r 4 - 8 + BitVec.ofNat 64 k) ∨ InWord (ctxAt abi ms .stackLimit) a ∨
        InWord (ctxAt abi ms .savedSp) a ∨ owned a)
    (lower : (t'.mem.read64 (ctxAt abi ms .stackLimit)).toNat + (frame.val + 15) / 16 * 16 ≤
      (s.mem.read64 (ctxAt abi ms .stackLimit)).toNat)
    (guard : ms.stackLo.toNat + abi.stackGuard + 16 ≤ (t'.mem.read64 (ctxAt abi ms .stackLimit)).toNat) :
    RowSat Arch.x86 abi prog runtime (abiTable (W := W) Arch.x86 thunkOf unpack exportOf).signals
      ((abiTable (W := W) Arch.x86 thunkOf unpack exportOf).row .grow) ms []
      { ms with m := x86GrowM ms.m t' } := by
  have hm : s.mem = ms.m.mem := hr.mem
  have hreg : ∀ r, r < 16 → s.r r = ms.m.regs r := fun r h => hr.regs r h
  have h4 := hreg 4 (by decide)
  have hsp : 8 ≤ (ms.m.regs 4).toNat := by omega
  -- Bytes of the return-address slot are in `[stackLo, SP)`.
  have slot : ∀ a k, k < 8 → a = s.r 4 - 8 + BitVec.ofNat 64 k →
      ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < (ms.m.regs 4).toNat := by
    intro a k hk ha
    rw [ha, h4, slot_toNat _ k hk hsp]
    omega
  obtain ⟨hheap, hyoung, hctxs, hyl⟩ := hsep
  simp only [Arch.x86] at hheap
  have h13 : t'.r 13 = ms.m.regs 13 := by
    rw [keep 13 (by decide), hreg 13 (by decide)]
  -- A byte in a real ctx word other than `stack_limit` / `saved_sp` did not change.
  have ctxKeep : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ∀ a : BitVec 64, (ctxAt abi ms f).toNat ≤ a.toNat → a.toNat < (ctxAt abi ms f).toNat + 8 →
        t'.mem a = ms.m.mem a := by
    intro f hf hl hs a h1 h2
    rw [← hm]
    by_contra hne
    obtain ⟨_, _, hst⟩ := hctxs f hf
    rcases mem a hne with ⟨k, hk, ha⟩ | hw | hw | ho
    · have := slot a k hk ha; simp only [ctxAt] at *; omega
    · have := hapart f hf hl hs .stackLimit (.inl rfl); simp only [ctxAt, InWord] at *; omega
    · have := hapart f hf hl hs .savedSp (.inr rfl); simp only [ctxAt, InWord] at *; omega
    · exact (hown a ho).2.2 f hf ⟨h1, h2⟩
  have ctxWordKeep : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ctxWord abi { ms with m := x86GrowM ms.m t' } f = ctxWord abi ms f := by
    intro f hf hl hs
    exact read64_keep (hctxs f hf).1 (ctxKeep f hf hl hs)
  have heapLim : ctxWord abi { ms with m := x86GrowM ms.m t' } .heapLimit =
      ctxWord abi ms .heapLimit :=
    ctxWordKeep .heapLimit trivial (by decide) (by decide)
  have xPtr : ctxWord abi { ms with m := x86GrowM ms.m t' } .xExtra = ctxWord abi ms .xExtra :=
    ctxWordKeep .xExtra trivial (by decide) (by decide)
  -- Overflow x-register bytes did not change (the buffer lies below `stackLo`, apart from `ctx`).
  have bufKeep : XExtraPlaced abi ms → ∀ a : BitVec 64, (ctxWord abi ms .xExtra).toNat ≤ a.toNat →
      a.toNat < (ctxWord abi ms .xExtra).toNat + 8 * xExtraCap abi → t'.mem a = ms.m.mem a := by
    intro hpl a h1 h2
    obtain ⟨pin, -, hc⟩ := hpl
    rw [← hm]
    by_contra hne
    rcases mem a hne with ⟨k, hk, ha⟩ | hw | hw | ho
    · have := slot a k hk ha; omega
    · have := hc .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
    · have := hc .savedSp trivial; simp only [ctxAt, InWord] at *; omega
    · exact hownBuf a ho ⟨h1, h2⟩
  -- Young-generation bytes did not change.
  have youngKeep : ∀ a : BitVec 64, ms.proc.youngLo.toNat ≤ a.toNat →
      a.toNat < (ms.m.regs 13).toNat → t'.mem a = ms.m.mem a := by
    intro a h1 h2
    rw [← hm]
    by_contra hne
    rcases mem a hne with ⟨k, hk, ha⟩ | hw | hw | ho
    · have := slot a k hk ha; omega
    · obtain ⟨_, hy, _⟩ := hctxs .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
    · obtain ⟨_, hy, _⟩ := hctxs .savedSp trivial; simp only [ctxAt, InWord] at *; omega
    · exact (hown a ho).2.1 ⟨h1, h2⟩
  have hwords : ∀ a, ms.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms.m.regs 13).toNat →
      t'.mem.words a = ms.m.mem.words a := by
    intro a hin
    have hlt13 := (ms.m.regs 13).isLt
    unfold Memory.words
    by_cases ha : a % 8 = 0 ∧ a < 2 ^ 64
    · rw [if_pos ha, if_pos ha]
      have hto : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.2
      rw [read64_keep (m := ms.m.mem) (m' := t'.mem) (by rw [hto]; omega)
        (fun b hb1 hb2 => youngKeep b (by rw [hto] at hb1; omega) (by rw [hto] at hb2; omega))]
    · rw [if_neg ha, if_neg ha]
  have hview : heapView Arch.x86 prog { ms with m := x86GrowM ms.m t' } =
      heapView Arch.x86 prog ms := by
    have h13' : t'.r Arch.x86.heapReg = ms.m.regs Arch.x86.heapReg := h13
    simp only [heapView, x86GrowM, h13']
    congr 1
    funext a
    by_cases hctx : (List.range 8).any (fun i => ms.proc.ctxAddrs (a + i))
    · rw [if_pos hctx, if_pos hctx]
    · rw [if_neg hctx, if_neg hctx]
      by_cases hin : ms.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms.m.regs Arch.x86.heapReg).toNat
      · rw [if_pos hin, if_pos hin]; exact hwords a hin
      · rw [if_neg hin, if_neg hin]
  have lower' : (ctxWord abi { ms with m := x86GrowM ms.m t' } .stackLimit).toNat +
      (frame.val + 15) / 16 * 16 ≤ (ctxWord abi ms .stackLimit).toNat := by
    rw [hm] at lower; exact lower
  have keepReg : ∀ r, r ∈ x86GrowKept → (x86GrowM ms.m t').regs r = ms.m.regs r := by
    intro r hr'
    show t'.r r = ms.m.regs r
    rw [keep r hr', hreg r (by simp [x86GrowKept] at hr'; omega)]
  have hsubK : ∀ r ∈ Arch.x86.growKeeps, r ∈ x86GrowKept := by decide
  have hsubC : ∀ r ∈ Arch.x86.csrs, r ∈ x86GrowKept := by decide
  -- Now the row, clause by clause.
  simp only [RowSat, abiTable, rowOf, entryOf]
  refine ⟨⟨rfl, trivial, trivial, trivial, ?_⟩, hrun, trivial, trivial, henv, rfl, rfl, rfl, trivial,
    keepReg 15 (by decide), fun r hr' => keepReg r (hsubK r hr'), ?_, ?_, ?_, ms.proc.world, ?_, ?_,
    (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show t'.r 4 = ms.m.regs 4
    rw [sp, h4]
  · intro f hf hw
    left
    simp only [decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    exact ctxWordKeep f hf hw.1 hw.2
  · intro _ a hin _
    right; left
    unfold InStack at hin
    simp only [Arch.x86] at hin
    have hlt : a < 2 ^ 64 := by have := ms.stackTop.isLt; omega
    have hto : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
    refine read64_keep (by rw [hto]; omega) (fun b hb1 hb2 => ?_)
    rw [hto] at hb1 hb2
    rw [← hm]
    by_contra hne
    rcases mem b hne with ⟨k, hk, hb⟩ | hw | hw | ho
    · have := slot b k hk hb; omega
    · obtain ⟨_, _, hs⟩ := hctxs .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
    · obtain ⟨_, _, hs⟩ := hctxs .savedSp trivial; simp only [ctxAt, InWord] at *; omega
    · exact (hown b ho).1 ⟨by omega, by omega⟩
  · rw [if_neg Bool.false_ne_true]
    exact ⟨fun r hr' => keepReg r (hsubC r hr'), trivial,
      fun _ => ⟨fun w v h => by rw [hview]; exact h, fun _ _ h => h⟩, trivial, trivial, fun _ => List.take_length,
      fun _ => by rw [hview]; exact BeamcProofs.Sim.HeapView.Le.refl _⟩
  · exact ⟨rfl, rfl, frame, hop, lower', guard⟩
  · rw [if_pos ⟨trivial, rfl⟩]
    refine ⟨[], none, Spec.Runtime.Fetches.done _, by simp [ArgsRepr], le_refl _, by simp, ?_⟩
    cases ms.proc.pendingExit <;> rfl
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, fun f hf => ?_, ?_, by rw [heapLim]; exact h5, fun a ha hlim => ?_⟩
    · show (t'.r 13).toNat ≤ _
      rw [h13, heapLim]; exact h1
    · rw [heapLim]; exact h2
    · obtain ⟨a1, a2, a3⟩ := h3 f hf
      exact ⟨a1, by rw [heapLim]; exact a2, a3⟩
    · show _ ≤ (t'.r 13).toNat
      rw [h13]; exact h4
    · exact h6 a ha (by rwa [heapLim] at hlim)
  · -- The old words: the thunk wrote the stack, two `ctx` words and its own memory, all apart
    -- from them (`OffSeparated`, `hownOff`); `off`, `youngLo`, the stack and `heap_limit` stay.
    rintro _ ⟨hin, hos⟩
    refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
    · have hsome : ((ms.proc.off a).orElse fun _ => prog.literals a).isSome := by rw [hx]; rfl
      obtain ⟨a1, _, a3, a4, -⟩ := hos a hsome
      rw [← hin a x hx]
      show Memory.words t'.mem a = Memory.words ms.m.mem a
      unfold Memory.words
      by_cases ha : a % 8 = 0 ∧ a < 2 ^ 64
      · rw [if_pos ha, if_pos ha]
        have hto : (BitVec.ofNat 64 a).toNat = a := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.2
        rw [read64_keep (m := ms.m.mem) (m' := t'.mem) (by rw [hto]; omega) (fun b hb1 hb2 => ?_)]
        rw [hto] at hb1 hb2
        rw [← hm]
        by_contra hne
        rcases mem b hne with ⟨k, hk, hb⟩ | hw | hw | ho
        · have := slot b k hk hb; omega
        · have := a4 .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
        · have := a4 .savedSp trivial; simp only [ctxAt, InWord] at *; omega
        · exact hownOff b ho a hsome ⟨hb1, hb2⟩
      · rw [if_neg ha, if_neg ha]
    · obtain ⟨a1, a2, a3, a4⟩ := hos a ha
      exact ⟨a1, by rw [heapLim]; exact a2, a3, a4⟩
  · -- The binaries: the thunk wrote the return-address slot, two `ctx` words other than
    -- `heap_limit` and its own memory, all apart from them (`BinsSeparated`, `hownBins`).
    intro _ hb
    have bsep := hb.2
    obtain ⟨nwl, -, hstl⟩ := hctxs .heapLimit trivial
    refine bins_keep (s := ms) rfl rfl rfl (fun b hne => ?_) hb
    have hne' : t'.mem b ≠ s.mem b := by rw [hm]; exact hne
    rcases mem b hne' with ⟨k, hk, hb'⟩ | hw | hw | ho
    · have := slot b k hk hb'
      exact ⟨not_limitByte nwl fun h => by omega,
        not_binsByte bsep fun a len ⟨_, _, hst, _⟩ h1 h2 => by omega⟩
    · have := hapart .heapLimit trivial (by decide) (by decide) .stackLimit (.inl rfl)
      simp only [ctxAt, InWord] at hw this
      exact ⟨not_limitByte nwl fun h => by omega,
        not_binsByte bsep fun a len ⟨_, _, _, hc⟩ h1 h2 => by have := hc .stackLimit trivial; omega⟩
    · have := hapart .heapLimit trivial (by decide) (by decide) .savedSp (.inr rfl)
      simp only [ctxAt, InWord] at hw this
      exact ⟨not_limitByte nwl fun h => by omega,
        not_binsByte bsep fun a len ⟨_, _, _, hc⟩ h1 h2 => by have := hc .savedSp trivial; omega⟩
    · exact ⟨not_limitByte nwl fun h => (hown b ho).2.2 .heapLimit trivial h, hownBins b ho⟩
  · -- The overflow x registers: the thunk writes none of them.
    intro hpl j hj _
    left
    have pin := hpl.1
    have hsl := ms.stackLo.isLt
    have e : (ctxWord abi ms .xExtra + BitVec.ofNat 64 (8 * j)).toNat =
        (ctxWord abi ms .xExtra).toNat + 8 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    unfold xExtraWord
    rw [xPtr]
    exact read64_keep (by rw [e]; omega)
      (fun a h1 h2 => bufKeep hpl a (by rw [e] at h1; omega) (by rw [e] at h2; omega))
  · -- `XExtraSep`: the pointer, `heap_limit`, `proc` and the binary headers are unchanged.
    rintro ⟨⟨pin, young, ctxs, offs, bins⟩, bsep⟩
    have hdr : ∀ rc bs, ms.proc.bins rc = some bs →
        Memory.words t'.mem (rc + 32) = Memory.words ms.m.mem (rc + 32) := by
      intro rc bs hb
      obtain ⟨nw, -, hst, hc⟩ := (bsep rc bs hb).1
      unfold Memory.words
      by_cases ha : (rc + 32) % 8 = 0 ∧ rc + 32 < 2 ^ 64
      · rw [if_pos ha, if_pos ha]
        have hto : (BitVec.ofNat 64 (rc + 32)).toNat = rc + 32 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha.2
        rw [read64_keep (m := ms.m.mem) (m' := t'.mem) (by rw [hto]; omega) (fun b h1 h2 => ?_)]
        rw [hto] at h1 h2
        rw [← hm]
        by_contra hne
        rcases mem b hne with ⟨k, hk, hb'⟩ | hw | hw | ho
        · have := slot b k hk hb'; omega
        · have := hc .stackLimit trivial; simp only [ctxAt, InWord] at *; omega
        · have := hc .savedSp trivial; simp only [ctxAt, InWord] at *; omega
        · exact hownBins b ho ⟨rc, bs, hb, .inl ⟨by omega, by omega⟩⟩
      · rw [if_neg ha, if_neg ha]
    refine ⟨by rw [xPtr]; exact pin, by rw [xPtr, heapLim]; exact young,
      fun f hf => by rw [xPtr]; exact ctxs f hf, fun a x hx => by rw [xPtr]; exact offs a x hx,
      fun rc bs hb => ?_⟩
    obtain ⟨r1, r2⟩ := bins rc bs hb
    refine ⟨by rw [xPtr]; exact r1, fun d hd => ?_⟩
    rw [xPtr]
    exact r2 d ((hdr rc bs hb).symm.trans hd)
  · -- `XExtraPlaced`: the pointer, `heap_limit` and `ctx` are unchanged.
    rintro ⟨pin, young, ctxs⟩
    exact ⟨by rw [xPtr]; exact pin, by rw [xPtr, heapLim]; exact young,
      fun f hf => by rw [xPtr]; exact ctxs f hf⟩
  · -- HEAP-ALIGN: the grow thunk keeps the heap register.
    intro h; exact (congrArg (fun x : BitVec 64 => x.toNat % 8) h13).trans h

/-- **`GrowStack` refines `MachEvStep.rtCall` with the `.grow` row** (x86-64): from the site
bytes and the stub bytes (`ENC-STUB-BYTES`), the ISA reaches the thunk; for any return of the
thunk that satisfies `X86GrowThunk` (R-GROW), the ISA is at the next op and the Mach edge to
`{ ms with m := x86GrowM ms.m t' }` exists, with the states related. -/
theorem x86_growStack_machEv {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {code : List Std.U8} {relocs : List Reloc} (ms : State W) (s : X86St) (frame : Std.U32)
    {stub : Nat} (owned : BitVec 64 → Prop) (b : X86GrowBytes code relocs s.pc frame.val stub)
    (hpc : s.pc + 5 < 2 ^ 64)
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some (.GrowStack frame))
    (hr : RegsRelX86 ms.m s) (henv : ms.m.env = prog.consts ms.func)
    (hsep : Separated Arch.x86 abi ms)
    (hslot : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (htop : (ms.m.regs 4).toNat ≤ ms.stackTop.toNat)
    (halign : (ms.m.regs 4).toNat % 8 = 0) (hctx : ms.m.regs 15 = ms.proc.ctxAddr)
    (hapart : ∀ f, CtxReal abi f → f ≠ .stackLimit → f ≠ .savedSp →
      ∀ g, (g = .stackLimit ∨ g = .savedSp) →
        (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
          (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat)
    (hown : ∀ a, owned a → ¬ (ms.stackLo.toNat ≤ a.toNat ∧ a.toNat < ms.stackTop.toNat) ∧
      ¬ (ms.proc.youngLo.toNat ≤ a.toNat ∧ a.toNat < (ms.m.regs 13).toNat) ∧
      ∀ f, CtxReal abi f → ¬ InWord (ctxAt abi ms f) a)
    (hownOff : ∀ a, owned a → ∀ w, ((ms.proc.off w).orElse fun _ => prog.literals w).isSome →
      ¬ (w ≤ a.toNat ∧ a.toNat < w + 8))
    (hownBins : ∀ a, owned a → ¬ BinsByte ms a)
    (hownBuf : ∀ a, owned a → ¬ ((ctxWord abi ms .xExtra).toNat ≤ a.toNat ∧
      a.toNat < (ctxWord abi ms .xExtra).toNat + 8 * xExtraCap abi)) :
    ∃ t off, Star (x86LTSR code relocs dataAddr) s [] t ∧ t.pc = externPc off ∧
      RelocAtX86 relocs off "beamrt_grow_stack_thunk" ∧
      ∀ t', X86GrowThunk ms.proc.ctxAddr (abi.ctxOff .stackLimit) (abi.ctxOff .savedSp) frame.val
          (ms.stackLo.toNat + abi.stackGuard + 16) owned t t' →
        t'.pc = s.pc + 5 ∧
        MachEvStep Arch.x86 abi prog (abiTable (W := W) Arch.x86 thunkOf unpack exportOf) runtime ms []
          { ms with m := x86GrowM ms.m t' } ∧
        RegsRelX86 (x86GrowM ms.m t') t' := by
  obtain ⟨t, off, ht, tpc, hrel, tmem, hres⟩ := x86_grow_resume (dataAddr := dataAddr) (ctx := ms.proc.ctxAddr)
    (offLimit := abi.ctxOff .stackLimit) (offSaved := abi.ctxOff .savedSp)
    (lo := ms.stackLo.toNat + abi.stackGuard + 16) (owned := owned) b hpc
  refine ⟨t, off, ht, tpc, hrel, fun t' c => ?_⟩
  obtain ⟨rpc, rsp, rkeep, rmem, rlower, rguard⟩ := hres t' c
  have h4 : s.r 4 = ms.m.regs 4 := hr.regs 4 (by decide)
  have hsp : 8 ≤ (ms.m.regs 4).toNat := by omega
  -- The site call wrote only the return-address slot, which is not the `stack_limit` word.
  have tlim : t.mem.read64 (ctxAt abi ms .stackLimit) = s.mem.read64 (ctxAt abi ms .stackLimit) := by
    obtain ⟨_, _, hctxs, -⟩ := hsep
    obtain ⟨hn, _, hs⟩ := hctxs .stackLimit trivial
    rw [tmem]
    refine read64_keep hn (fun a h1 h2 => write64_byte_outside _ _ _ _ (fun k hk ha => ?_))
    have e := slot_toNat (s.r 4) k hk (by rw [h4]; exact hsp)
    rw [ha, e, h4] at h1 h2
    simp only [ctxAt] at h1 h2 hs
    omega
  refine ⟨rpc, .rtCall hrun (by simp [AbiTable.calleeAt, hop]) ?_
    (x86_growStack_rowSat ms s t' frame owned hrun hop hr henv hsep hslot htop hapart hown hownOff hownBins hownBuf rsp
      rkeep rmem (by rw [← tlim]; exact rlower) rguard), x86GrowM_rel ms.m t'⟩
  simp only [CallSiteOk, abiTable, rowOf, entryOf, Arch.x86]
  exact ⟨by omega, htop, halign, hctx, trivial, fun h => by simp at h⟩

end BeamcProofs.Sim
