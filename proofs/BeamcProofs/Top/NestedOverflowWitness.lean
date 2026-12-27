/-
# Non-vacuous overflow fragment and refc-binary witness (`ABI-ROWS-NONDEGENERATE`, #1629 residual)

The nested witness of #1629 (`Top/F0/NestedResult.lean`, `Top/ThunkReturnLive.lean`) places a
1-byte heap binary inside a tuple and a cons cell in the young block, with `proc.off`, `proc.bins`
and `prog.literals` all empty (so `OffSeparated`, `BinsSeparated` and `offLitsApart` hold vacuously)
and fails to cover an overflow fragment allocation (`beamrt`'s `alloc_words`, `process.rs:1186-1197`,
when the young block has less room than needed and `heap_limit` is lowered to `heap_top`).

This module gives a concrete, non-vacuous witness closing those structural gaps:
* Non-empty `prog.literals` (`litAddr = 0x5000`),
* Non-empty pre-existing `proc.off` (`oldOffAddr = 0x6000`),
* Non-empty `proc.bins` (`rcAddr = 0x8000`, `RcBinary` header pointing to `binDataAddr = 0x9000`
  with payload `helloBytes = "hello"`),
* A pre-overflow state `stateBefore` whose young block `[0x4000, 0x4060)` has `heap_top = 0x4040`
  (only 4 words left, fewer than the 8 words needed) and `fragAddr = 0x7000` unallocated in `off`,
* A post-overflow state `stateAfter` that lowers `heap_limit` to `heap_top` (`0x4040`), leaves the
  young block unchanged, and places an 8-word nested result `[{ok, <<"hello">>}]` holding a **refc
  binary** (`HDR_REFC_BIN`) inside a tuple and a cons cell into the new overflow fragment
  `[0x7000, 0x7040)` in `proc.off`,
* `nested_overflow_refc_witness`: simultaneously proves `OffInMem`, `OffSeparated`, `BinsInMem`,
  `BinsSeparated`, non-vacuity of `proc.off` / `prog.literals` / `proc.bins`, freshness of the
  overflow fragment, lowering of `heap_limit` to `heap_top`, and `FullRepr` of the nested
  refc-binary list in `heapView .x86 ovProg stateAfter`.

Note: this is a standalone structural witness for the post-overflow `MachEv` state invariants and
`FullRepr` nesting (not reached from boot, and not yet wired into a full `ThunkReturnX86` model).
-/
import BeamcProofs.Top.LoadsImageWitness
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.NestedOverflowWitness

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.LoadsImageWitness (wordMem read64_wordMem)

/-! ## Well-separated 8-aligned layout -/

def ctxBase : Nat := 0x1000
def stackLoNat : Nat := 0x2000
def stackTopNat : Nat := 0x3000
def youngLoNat : Nat := 0x4000
def heapTopNat : Nat := 0x4040
def heapLimitBeforeNat : Nat := 0x4060
def heapLimitAfterNat : Nat := 0x4040
def litAddr : Nat := 0x5000
def oldOffAddr : Nat := 0x6000
def fragAddr : Nat := 0x7000
def rcAddr : Nat := 0x8000
def binDataAddr : Nat := 0x9000

/-- The payload bytes of `<<"hello">>`. -/
def helloBytes : List UInt8 := [0x68, 0x65, 0x6c, 0x6c, 0x6f]

/-- `[{ok, <<"hello">>}]` (`ok` is atom 2), with a refc binary payload. -/
def gmiRefcResult : FullVal :=
  .cons (.tuple [.atom 2, .bitstring (BitSlice.ofBytes helloBytes)]) .nil

/-- The 8 words laid out in the overflow fragment `[fragAddr, fragAddr + 64)`:
* `[fragAddr + 0, +24)`: `[hdr(HDR_REFC_BIN, 2)][5][rcAddr]`
* `[fragAddr + 24, +48)`: `[hdr(HDR_TUPLE, 2)][ok][fragAddr + 2]`
* `[fragAddr + 48, +64)`: `[fragAddr + 26][nil]` -/
def fragWord (a : Nat) : Option UInt64 :=
  if a = fragAddr then some (makeHeader hdrRefcBin 2)
  else if a = fragAddr + 8 then some (UInt64.ofNat helloBytes.length)
  else if a = fragAddr + 16 then some (UInt64.ofNat rcAddr)
  else if a = fragAddr + 24 then some (makeHeader hdrTuple 2)
  else if a = fragAddr + 32 then some (encodeAtom 2)
  else if a = fragAddr + 40 then some (UInt64.ofNat (fragAddr + 2))
  else if a = fragAddr + 48 then some (UInt64.ofNat (fragAddr + 26))
  else if a = fragAddr + 56 then some termNil
  else none

def offBefore : Mem := fun a =>
  if a = oldOffAddr then some (encodeSmall 7) else none

def offAfter : Mem := fun a =>
  (fragWord a).orElse fun _ => offBefore a

def litsWords : Mem := fun a =>
  if a = litAddr then some (encodeAtom 2) else none

def litsArea : ConstArea :=
  { ConstArea.empty with words := litsWords }

def binsMap : Nat → Option (List UInt8) := fun rc =>
  if rc = rcAddr then some helloBytes else none

/-- Minimal `Prog` carrying a non-empty constant area `litsArea`. -/
def ovProg : Prog where
  funcs := []
  consts _ := {}
  savedCsrMask _ := 0
  frameSize _ := 0
  funcAt _ := none
  xret := 0
  retAddr _ _ := 0
  entryRet := 0
  literals := litsArea
  stackRoots _ _ := none
  modAtom _ := 0
  bifOfKey _ := none
  atomName _ := ""
  bifFirst _ _ _ := False
  nparams _ := 0

/-! ## Machine memory with aligned words and raw refc payload bytes -/

def ovWords (heapLim : Nat) (a : Nat) : BitVec 64 :=
  if a = ctxBase + 0x08 then BitVec.ofNat 64 heapLim
  else if a = litAddr then BitVec.ofNat 64 (encodeAtom 2).toNat
  else if a = oldOffAddr then BitVec.ofNat 64 (encodeSmall 7).toNat
  else if a = fragAddr then BitVec.ofNat 64 (makeHeader hdrRefcBin 2).toNat
  else if a = fragAddr + 8 then BitVec.ofNat 64 (UInt64.ofNat helloBytes.length).toNat
  else if a = fragAddr + 16 then BitVec.ofNat 64 (UInt64.ofNat rcAddr).toNat
  else if a = fragAddr + 24 then BitVec.ofNat 64 (makeHeader hdrTuple 2).toNat
  else if a = fragAddr + 32 then BitVec.ofNat 64 (encodeAtom 2).toNat
  else if a = fragAddr + 40 then BitVec.ofNat 64 (UInt64.ofNat (fragAddr + 2)).toNat
  else if a = fragAddr + 48 then BitVec.ofNat 64 (UInt64.ofNat (fragAddr + 26)).toNat
  else if a = fragAddr + 56 then BitVec.ofNat 64 termNil.toNat
  else if a = rcAddr + 32 then BitVec.ofNat 64 binDataAddr
  else 0#64

/-- `wordMem (ovWords heapLim)` overlaid with `helloBytes` at `[binDataAddr, binDataAddr + 5)`. -/
def ovMem (heapLim : Nat) : Memory := fun p =>
  let n := p.toNat
  if binDataAddr ≤ n ∧ n < binDataAddr + helloBytes.length then
    (helloBytes.getD (n - binDataAddr) 0).toBitVec
  else
    wordMem (ovWords heapLim) p

private theorem ovMem_eq_wordMem_outside (heapLim : Nat) (p : BitVec 64)
    (out : p.toNat < binDataAddr ∨ binDataAddr + helloBytes.length ≤ p.toNat) :
    ovMem heapLim p = wordMem (ovWords heapLim) p := by
  unfold ovMem
  rw [ite_eq_right_iff]; intro h; omega

private theorem read64_ovMem_outside (heapLim a : Nat) (al : a % 8 = 0) (lt : a < 2 ^ 64)
    (out : a + 8 ≤ binDataAddr ∨ binDataAddr + helloBytes.length ≤ a) :
    (ovMem heapLim).read64 (BitVec.ofNat 64 a) = ovWords heapLim a := by
  have b : ∀ i : BitVec 64, i.toNat < 8 →
      ovMem heapLim (BitVec.ofNat 64 a + i) =
        wordMem (ovWords heapLim) (BitVec.ofNat 64 a + i) := by
    intro i hi
    apply ovMem_eq_wordMem_outside
    have e : (BitVec.ofNat 64 a + i).toNat = a + i.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]; omega
  have h0 : ovMem heapLim (BitVec.ofNat 64 a) = wordMem (ovWords heapLim) (BitVec.ofNat 64 a) := by
    apply ovMem_eq_wordMem_outside
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; omega
  have readEq : (ovMem heapLim).read64 (BitVec.ofNat 64 a) =
      (wordMem (ovWords heapLim)).read64 (BitVec.ofNat 64 a) := by
    unfold Memory.read64
    rw [h0, b 1 (by decide), b 2 (by decide), b 3 (by decide),
      b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide)]
  rw [readEq,
    read64_wordMem (ovWords heapLim) (BitVec.ofNat 64 a)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact al),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

private theorem words_ovMem_outside (heapLim a : Nat) (al : a % 8 = 0) (lt : a < 2 ^ 64)
    (out : a + 8 ≤ binDataAddr ∨ binDataAddr + helloBytes.length ≤ a) :
    Memory.words (ovMem heapLim) a = some (UInt64.ofNat (ovWords heapLim a).toNat) := by
  unfold Memory.words
  rw [ite_eq_left ⟨al, lt⟩, read64_ovMem_outside heapLim a al lt out]

/-! ## Pre- and post-overflow `MachEv` states -/

private def mkRegs (r : Nat) : BitVec 64 :=
  if r = Arch.x86.ctxReg then BitVec.ofNat 64 ctxBase
  else if r = Arch.x86.heapReg then BitVec.ofNat 64 heapTopNat
  else 0#64

private def mkState (heapLim : Nat) (off : Mem) : State Unit where
  m := { pc := 0, regs := mkRegs, flags := none, mem := ovMem heapLim }
  func := 0
  frames := []
  outcome := .running
  stackTop := BitVec.ofNat 64 stackTopNat
  stackLo := BitVec.ofNat 64 stackLoNat
  entered := true
  proc := {
    ctxAddr := BitVec.ofNat 64 ctxBase
    youngLo := BitVec.ofNat 64 youngLoNat
    off := off
    bins := binsMap
    excTrace := []
    mbox := {}
    dict := []
    peers := []
    pendingExit := none
    liveX := 0
    world := ()
    pid := ⟨0, 0, 0, 0⟩
  }

/-- State before the overflow write: young heap has only 4 words left (`0x4040..0x4060`),
`fragAddr` is unallocated in `proc.off`, while `oldOffAddr`, `litAddr` and `rcAddr` are populated. -/
def stateBefore : State Unit := mkState heapLimitBeforeNat offBefore

/-- State after the overflow write: `heap_limit` is lowered to `heap_top` (`0x4040`), the new
8-word overflow fragment `[fragAddr, fragAddr + 64)` holding `[{ok, <<"hello">>}]` (with a refc
binary) is installed in `proc.off`, and all pre-existing `off` / `bins` / `literals` remain. -/
def stateAfter : State Unit := mkState heapLimitAfterNat offAfter

/-! ## Structural & non-vacuity theorems -/

private theorem ctxAddr_bounds (f : CtxField) (hf : CtxReal abiReal f) :
    ctxBase ≤ (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ∧
    (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ ctxBase + 0x100 := by
  have offLt : abiReal.ctxOff f ≤ 0xe8 := by
    cases f with
    | xReg i =>
      change i < 16 at hf
      simp [abiReal]; omega
    | _ => simp [abiReal]
  have e : (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat =
      ctxBase + abiReal.ctxOff f := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : ctxBase < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : abiReal.ctxOff f < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by unfold ctxBase; omega)
  rw [e]; omega

private theorem ctxWord_heapLimit_mk (heapLim : Nat) (off : Mem) :
    ctxWord abiReal (mkState heapLim off) .heapLimit = BitVec.ofNat 64 heapLim := by
  unfold ctxWord mkState
  simp only [abiReal]
  have addrEq : BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 0x08 = BitVec.ofNat 64 (ctxBase + 0x08) := by
    decide
  rw [addrEq,
    read64_ovMem_outside heapLim (ctxBase + 0x08) (by decide) (by decide) (Or.inl (by decide))]
  simp [ovWords]

private theorem offAfter_mem : OffInMem ovProg stateAfter := by
  intro a x hx
  change ((fragWord a).orElse (fun _ => offBefore a) |>.orElse fun _ => litsWords a) = some x at hx
  change Memory.words (ovMem heapLimitAfterNat) a = some x
  have hcheck :
      ((a = fragAddr ∧ x = makeHeader hdrRefcBin 2) ∨
       (a = fragAddr + 8 ∧ x = UInt64.ofNat helloBytes.length) ∨
       (a = fragAddr + 16 ∧ x = UInt64.ofNat rcAddr) ∨
       (a = fragAddr + 24 ∧ x = makeHeader hdrTuple 2) ∨
       (a = fragAddr + 32 ∧ x = encodeAtom 2) ∨
       (a = fragAddr + 40 ∧ x = UInt64.ofNat (fragAddr + 2)) ∨
       (a = fragAddr + 48 ∧ x = UInt64.ofNat (fragAddr + 26)) ∨
       (a = fragAddr + 56 ∧ x = termNil) ∨
       (a = oldOffAddr ∧ x = encodeSmall 7) ∨
       (a = litAddr ∧ x = encodeAtom 2)) := by
    by_cases h0 : a = fragAddr
    · subst h0; simp [fragWord] at hx; exact Or.inl ⟨rfl, hx.symm⟩
    · by_cases h1 : a = fragAddr + 8
      · subst h1; simp [fragWord] at hx; exact Or.inr (Or.inl ⟨rfl, hx.symm⟩)
      · by_cases h2 : a = fragAddr + 16
        · subst h2; simp [fragWord] at hx; exact Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩))
        · by_cases h3 : a = fragAddr + 24
          · subst h3; simp [fragWord] at hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩)))
          · by_cases h4 : a = fragAddr + 32
            · subst h4; simp [fragWord] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩))))
            · by_cases h5 : a = fragAddr + 40
              · subst h5; simp [fragWord] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩)))))
              · by_cases h6 : a = fragAddr + 48
                · subst h6; simp [fragWord] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩))))))
                · by_cases h7 : a = fragAddr + 56
                  · subst h7; simp [fragWord] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩)))))))
                  · by_cases h8 : a = oldOffAddr
                    · subst h8; simp [fragWord, offBefore, fragAddr, oldOffAddr] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx.symm⟩))))))))
                    · by_cases h9 : a = litAddr
                      · subst h9; simp [fragWord, offBefore, litsWords, fragAddr, oldOffAddr, litAddr] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx.symm⟩))))))))
                      · simp [fragWord, offBefore, litsWords, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hx
  rcases hcheck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rw [words_ovMem_outside heapLimitAfterNat _ (by decide) (by decide) (Or.inl (by decide))]
    decide

private theorem offAfter_isSome_range {a : Nat}
    (hoff : ((fragWord a).orElse fun _ => offBefore a).isSome) :
    a = oldOffAddr ∨ (fragAddr ≤ a ∧ a ≤ fragAddr + 56) := by
  unfold fragWord offBefore at hoff
  by_cases h0 : a = fragAddr
  · exact Or.inr (by omega)
  · rw [ite_eq_right h0] at hoff
    by_cases h1 : a = fragAddr + 8
    · exact Or.inr (by omega)
    · rw [ite_eq_right h1] at hoff
      by_cases h2 : a = fragAddr + 16
      · exact Or.inr (by omega)
      · rw [ite_eq_right h2] at hoff
        by_cases h3 : a = fragAddr + 24
        · exact Or.inr (by omega)
        · rw [ite_eq_right h3] at hoff
          by_cases h4 : a = fragAddr + 32
          · exact Or.inr (by omega)
          · rw [ite_eq_right h4] at hoff
            by_cases h5 : a = fragAddr + 40
            · exact Or.inr (by omega)
            · rw [ite_eq_right h5] at hoff
              by_cases h6 : a = fragAddr + 48
              · exact Or.inr (by omega)
              · rw [ite_eq_right h6] at hoff
                by_cases h7 : a = fragAddr + 56
                · exact Or.inr (by omega)
                · rw [ite_eq_right h7] at hoff
                  change (if a = oldOffAddr then some (encodeSmall 7) else none).isSome = true at hoff
                  by_cases h8 : a = oldOffAddr
                  · exact Or.inl h8
                  · rw [ite_eq_right h8] at hoff; simp at hoff

private theorem litsWords_isSome_eq {b : Nat} (hb : (litsWords b).isSome) : b = litAddr := by
  unfold litsWords at hb
  by_cases h : b = litAddr
  · exact h
  · rw [ite_eq_right h] at hb; simp at hb

private theorem offAfter_sep : OffSeparated abiReal ovProg stateAfter := by
  intro a ha
  have aRange : a = litAddr ∨ a = oldOffAddr ∨ (fragAddr ≤ a ∧ a ≤ fragAddr + 56) := by
    change ((fragWord a).orElse (fun _ => offBefore a) |>.orElse fun _ => litsWords a).isSome at ha
    cases ho : (fragWord a).orElse fun _ => offBefore a with
    | some _ => exact Or.inr (offAfter_isSome_range (by rw [ho]; rfl))
    | none =>
      rw [ho] at ha
      simp only [Option.orElse_none] at ha
      exact Or.inl (litsWords_isSome_eq ha)
  have limEq : (ctxWord abiReal stateAfter .heapLimit).toNat = heapLimitAfterNat := by
    change (ctxWord abiReal (mkState heapLimitAfterNat offAfter) .heapLimit).toNat = _
    rw [ctxWord_heapLimit_mk]; decide
  have stEq : stateAfter.stackTop.toNat = stackTopNat := by decide
  refine ⟨by unfold litAddr oldOffAddr fragAddr at aRange; omega,
    Or.inr (by rw [limEq]; unfold heapLimitAfterNat litAddr oldOffAddr fragAddr at *; omega),
    Or.inr (by rw [stEq]; unfold stackTopNat litAddr oldOffAddr fragAddr at *; omega),
    fun f hf => ?_,
    fun hoff b hb => ?_⟩
  · have ⟨_, hhi⟩ := ctxAddr_bounds f hf
    exact Or.inr (by
      change (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ a
      unfold ctxBase litAddr oldOffAddr fragAddr at *; omega)
  · have hlit : b = litAddr := litsWords_isSome_eq hb
    have hoff' : a = oldOffAddr ∨ (fragAddr ≤ a ∧ a ≤ fragAddr + 56) := offAfter_isSome_range hoff
    subst hlit
    unfold litAddr oldOffAddr fragAddr at *; omega

private theorem binsAfter_mem : BinsInMem stateAfter := by
  intro rc bs hrc
  change binsMap rc = some bs at hrc
  unfold binsMap at hrc
  by_cases heq : rc = rcAddr
  · rw [ite_eq_left heq] at hrc
    subst heq
    simp only [Option.some.injEq] at hrc
    subst hrc
    refine ⟨UInt64.ofNat binDataAddr, ?_, ?_⟩
    · change Memory.words (ovMem heapLimitAfterNat) (rcAddr + 32) = some _
      rw [words_ovMem_outside heapLimitAfterNat (rcAddr + 32) (by decide) (by decide)
        (Or.inl (by decide))]
      decide
    · intro i hi
      change i < helloBytes.length at hi
      have hi5 : i < 5 := hi
      have dt : (UInt64.ofNat binDataAddr).toNat = binDataAddr := by decide
      have e : (BitVec.ofNat 64 ((UInt64.ofNat binDataAddr).toNat + i)).toNat =
          binDataAddr + i := by
        rw [dt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold binDataAddr; omega)]
      change ovMem heapLimitAfterNat _ = (helloBytes[i]).toBitVec
      unfold ovMem
      rw [e, ite_eq_left ⟨by omega, by change binDataAddr + i < binDataAddr + 5; omega⟩,
        show binDataAddr + i - binDataAddr = i by omega, List.getD_eq_getElem _ _ hi]
      rfl
  · rw [ite_eq_right heq] at hrc
    exact absurd hrc (by simp)

private theorem binsAfter_sep : BinsSeparated abiReal stateAfter := by
  intro rc bs hrc
  change binsMap rc = some bs at hrc
  unfold binsMap at hrc
  by_cases heq : rc = rcAddr
  · rw [ite_eq_left heq] at hrc
    subst heq
    simp only [Option.some.injEq] at hrc
    subst hrc
    have limEq : (ctxWord abiReal stateAfter .heapLimit).toNat = heapLimitAfterNat := by
      change (ctxWord abiReal (mkState heapLimitAfterNat offAfter) .heapLimit).toNat = _
      rw [ctxWord_heapLimit_mk]; decide
    have stEq : stateAfter.stackTop.toNat = stackTopNat := by decide
    refine ⟨⟨by decide,
        Or.inr (by rw [limEq]; decide),
        Or.inr (by rw [stEq]; decide),
        fun f hf => Or.inr (by
          have ⟨_, hhi⟩ := ctxAddr_bounds f hf
          change (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ rcAddr
          unfold ctxBase rcAddr at *; omega)⟩,
      fun d hd => ?_⟩
    have dEq : d = UInt64.ofNat binDataAddr := by
      change Memory.words (ovMem heapLimitAfterNat) (rcAddr + 32) = some d at hd
      rw [words_ovMem_outside heapLimitAfterNat (rcAddr + 32) (by decide) (by decide)
        (Or.inl (by decide))] at hd
      simp only [Option.some.injEq] at hd
      rw [← hd]; decide
    subst dEq
    have dt : (UInt64.ofNat binDataAddr).toNat = binDataAddr := by decide
    refine ⟨by rw [dt]; decide,
      Or.inr (by rw [limEq, dt]; decide),
      Or.inr (by rw [stEq, dt]; decide),
      fun f hf => Or.inr (by
        have ⟨_, hhi⟩ := ctxAddr_bounds f hf
        rw [dt]
        change (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ binDataAddr
        unfold ctxBase binDataAddr at *; omega)⟩
  · rw [ite_eq_right heq] at hrc
    exact absurd hrc (by simp)

private theorem stable_frag_after (off : Nat) (w : UInt64)
    (hlo : fragAddr ≤ off) (hhi : off < fragAddr + 64) (hw : fragWord off = some w) :
    (heapView .x86 ovProg stateAfter).stable off = some w := by
  change (if youngLoNat ≤ off ∧ off + 8 ≤ heapTopNat then
      Memory.words (ovMem heapLimitAfterNat) off
    else (offAfter off).orElse fun _ => litsWords off) = some w
  rw [ite_eq_right (by unfold youngLoNat heapTopNat fragAddr at *; omega)]
  unfold offAfter
  rw [hw]; rfl

/-- The nested result `[{ok, <<"hello">>}]` with a **refc binary** inside a tuple and a cons cell
lives in the overflow fragment `[fragAddr, fragAddr + 64)` of `stateAfter.proc.off`. -/
theorem frag_refc_repr :
    FullRepr (heapView .x86 ovProg stateAfter)
      (BitVec.ofNat 64 (fragAddr + 49)) gmiRefcResult := by
  have c0 := stable_frag_after fragAddr (makeHeader hdrRefcBin 2) (by omega) (by omega) (by decide)
  have c1 := stable_frag_after (fragAddr + 8) (UInt64.ofNat helloBytes.length)
    (by omega) (by omega) (by decide)
  have c2 := stable_frag_after (fragAddr + 16) (UInt64.ofNat rcAddr)
    (by omega) (by omega) (by decide)
  have c3 := stable_frag_after (fragAddr + 24) (makeHeader hdrTuple 2)
    (by omega) (by omega) (by decide)
  have c4 := stable_frag_after (fragAddr + 32) (encodeAtom 2)
    (by omega) (by omega) (by decide)
  have c5 := stable_frag_after (fragAddr + 40) (UInt64.ofNat (fragAddr + 2))
    (by omega) (by omega) (by decide)
  have c6 := stable_frag_after (fragAddr + 48) (UInt64.ofNat (fragAddr + 26))
    (by omega) (by omega) (by decide)
  have c7 := stable_frag_after (fragAddr + 56) termNil
    (by omega) (by omega) (by decide)
  have bin : FullRepr (heapView .x86 ovProg stateAfter)
      (BitVec.ofNat 64 (fragAddr + 2)) (.bitstring (BitSlice.ofBytes helloBytes)) := by
    have htake : helloBytes.take helloBytes.length = helloBytes := by simp
    have br : BinRoot (heapView .x86 ovProg stateAfter) fragAddr
        (BitSlice.ofBytes (helloBytes.take helloBytes.length)) :=
      .refc (by decide) (by decide) c0 c1 c2 (by change binsMap rcAddr = some helloBytes; decide)
        (le_refl _)
    rw [htake] at br
    exact .binary (by decide) (by decide) br
  have atomOk : FullRepr (heapView .x86 ovProg stateAfter)
      (BitVec.ofNat 64 (encodeAtom 2).toNat) (.atom 2) := fullRepr_atom (by decide)
  have binW : BitVec.ofNat 64 (UInt64.ofNat (fragAddr + 2)).toNat =
      BitVec.ofNat 64 (fragAddr + 2) := by decide
  have tup : FullRepr (heapView .x86 ovProg stateAfter)
      (BitVec.ofNat 64 (fragAddr + 24 + 2))
      (.tuple [.atom 2, .bitstring (BitSlice.ofBytes helloBytes)]) := by
    refine .tuple (by decide) (by decide) (by decide) c3 ?_
    refine .cons c4 atomOk (.cons c5 ?_ .nil)
    rw [binW]; exact bin
  have tupW : BitVec.ofNat 64 (UInt64.ofNat (fragAddr + 26)).toNat =
      BitVec.ofNat 64 (fragAddr + 24 + 2) := by decide
  have r := FullRepr.cons (h := heapView .x86 ovProg stateAfter) (p := fragAddr + 48)
    (by decide) (by decide) c6 c7 (by rw [tupW]; exact tup) fullRepr_nil
  rw [show fragAddr + 48 + 1 = fragAddr + 49 by omega] at r
  exact r

/-- **Non-vacuous overflow fragment and refc-binary witness**:
1. The overflow fragment `[fragAddr, fragAddr + 64)` is fresh (`none` before, `some` after);
2. `heap_limit` is lowered from `heap_top + 32` (4 words < 8 needed) to `heap_top`;
3. `proc.off`, `prog.literals` and `proc.bins` are all simultaneously non-empty;
4. `OffInMem`, `OffSeparated`, `BinsInMem` and `BinsSeparated` all hold on `stateAfter`;
5. `fragAddr + 49` represents `[{ok, <<"hello">>}]` with a refc binary inside the tuple and cons. -/
theorem nested_overflow_refc_witness :
    stateBefore.proc.off fragAddr = none ∧
    (stateAfter.proc.off fragAddr).isSome ∧
    (ctxWord abiReal stateBefore .heapLimit).toNat = heapTopNat + 32 ∧
    (ctxWord abiReal stateAfter .heapLimit).toNat = heapTopNat ∧
    (stateAfter.proc.off oldOffAddr).isSome ∧
    (ovProg.literals litAddr).isSome ∧
    (stateAfter.proc.bins rcAddr).isSome ∧
    OffInMem ovProg stateAfter ∧
    OffSeparated abiReal ovProg stateAfter ∧
    BinsInMem stateAfter ∧
    BinsSeparated abiReal stateAfter ∧
    FullRepr (heapView .x86 ovProg stateAfter)
      (BitVec.ofNat 64 (fragAddr + 49)) gmiRefcResult := by
  refine ⟨by change offBefore fragAddr = none; decide,
    by change (offAfter fragAddr).isSome; decide,
    by change (ctxWord abiReal (mkState heapLimitBeforeNat offBefore) .heapLimit).toNat = _
       rw [ctxWord_heapLimit_mk]; decide,
    by change (ctxWord abiReal (mkState heapLimitAfterNat offAfter) .heapLimit).toNat = _
       rw [ctxWord_heapLimit_mk]; decide,
    by change (offAfter oldOffAddr).isSome; decide,
    by change (litsWords litAddr).isSome; decide,
    by change (binsMap rcAddr).isSome; decide,
    offAfter_mem,
    offAfter_sep,
    binsAfter_mem,
    binsAfter_sep,
    frag_refc_repr⟩

end BeamcProofs.Top.NestedOverflowWitness
