/-
# `LoadsImage` on the real F0 object (x86-64): the headline's loader premise is satisfiable (R10)

`loadsImage_f0_x86` gives a native model, a signature table, a boot return address and a constant
area for which every field of `NativeModel.LoadsImage objF0 …` holds at once, on the object
`write_object` writes for F0 (`objF0`, `Top/F0/CompiledData.lean`):

* `coherent`: the model has no message events (`otherEvent` is empty);
* `interned`: the runtime interns `erlang`, `try_clause`, `all` at the F0 table's ids 25 / 27 / 28
  and the other well-known atoms past the 35 registered ones;
* `booting`: an `ExportBoot` whose `entered` is the G1 state `beamrt_call_xentry` builds
  (`BootEnteredX86`), constructed for every `BootArgs` call (arguments a heap lays out, empty
  mailbox): `ctx` at `ctxBase`, the arguments' heap objects (`BootArgsHeap.encArgs`) filling the
  young block from `youngBase` up to the heap top, the process stack
  `[stackBase, stackEnd)` with the boot frame's return word `bootRetNat` at `rsp`, the arguments
  in `ctx.x_regs` / `x_extra`;
* `marks`: nothing is marked inside the text, the instance fail-stops only at the thunk entries
  (the targets of `objF0`'s relocations), and at the landing `bootRetNat`
  the ABI reports the value (exception) the return register (`ctx`) represents in every ghost heap
  that `GhostSub` relates to the native state. That value is unique by `GhostSub.bins`: two ghost
  heaps read their stable words and their refc payloads from the same native memory;
* `loads`: the link table is the object's atoms.
* `bifTable`: the link's builtins are exactly the BIF-first names other than `erlang:apply/2,3`
  (`linkF0`'s registry is that table by definition, `linkF0_bifTable`).

Non-vacuity (R10 (a), (b)): `f0_boots` starts F0's `f0/0` export with no arguments and an empty
mailbox; `f0_landing_returns` shows the landing reports a return, on a landing state built
directly (`landed`), not one run to from the boot state.

This is a joint satisfiability witness (R10) with a degenerate model: `abiF0` has no BIF, GC or
message events. It does not show that beamrt's real model satisfies these premises; that stays in
`TCB-ORACLE` / `META-RT`.
-/
import BeamcProofs.Top.General
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.Top.MarksRuntime

namespace BeamcProofs.Top.LoadsImageWitness

variable {dataAddr : String → Option (BitVec 64)}

open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Proc ctxWord theNonValue exitOf CtxReal CtxField xWord
  xExtraWord xExtraCap XExtraSep)
open BeamcProofs.Sim.BootEntered
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.F0.RunData (objF0)

/-! ## A memory given by its aligned words -/

/-- The memory whose aligned word at byte address `a` (a multiple of 8) is `g a`. -/
def wordMem (g : Nat → BitVec 64) : Memory :=
  fun p => (g (p.toNat / 8 * 8)).extractLsb' (8 * (p.toNat % 8)) 8

theorem read64_wordMem (g : Nat → BitVec 64) (p : BitVec 64) (al : p.toNat % 8 = 0) :
    (wordMem g).read64 p = g p.toNat := by
  have hp := p.isLt
  have byte : ∀ i, i < 8 →
      wordMem g (p + BitVec.ofNat 64 i) = (g p.toNat).extractLsb' (8 * i) 8 := by
    intro i hi
    have e : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [wordMem, e]
    rw [show (p.toNat + i) / 8 * 8 = p.toNat by omega, show (p.toNat + i) % 8 = i by omega]
  unfold Memory.read64
  have h0 := byte 0 (by decide)
  change wordMem g (p + 0) = _ at h0
  rw [add_zero] at h0
  change
    wordMem g (p + BitVec.ofNat 64 7) ++ wordMem g (p + BitVec.ofNat 64 6) ++
    wordMem g (p + BitVec.ofNat 64 5) ++ wordMem g (p + BitVec.ofNat 64 4) ++
    wordMem g (p + BitVec.ofNat 64 3) ++ wordMem g (p + BitVec.ofNat 64 2) ++
    wordMem g (p + BitVec.ofNat 64 1) ++ wordMem g p = g p.toNat
  rw [h0, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide),
    byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
  repeat' rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem words_wordMem (g : Nat → BitVec 64) (a : Nat) (al : a % 8 = 0) (lt : a < 2 ^ 64) :
    Memory.words (wordMem g) a = some (UInt64.ofNat (g a).toNat) := by
  unfold Memory.words
  rw [if_pos ⟨al, lt⟩, read64_wordMem g _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact al),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

/-! ## The boot layout -/

/-- `ProcessCtx`. -/
def ctxBase : Nat := 0x10000000
/-- The young block: the arguments' heap objects fill it from here up to the heap top
(`heap_top = heap_limit`). -/
def youngBase : Nat := 2 ^ 62
/-- The process stack `[stackBase, stackEnd)`. -/
def stackBase : Nat := 0x100000000
def stackEnd : Nat := 0x100100000
/-- `rsp` at the x-entry: the boot frame's return word is there (`call rsi`). -/
def spAt : Nat := stackEnd - 24
/-- `ctx.stack_limit`: `stack_lo + STACK_GUARD + 16` (`BootEnteredCore.limitLo`, R-RT-STACK-LIMIT). -/
def limitAt : Nat := stackBase + 18560
/-- The return landing in beamrt's boot trampoline, past the text. -/
def bootRetNat : Nat := 2 ^ 40

def bootRetBV : BitVec 64 := BitVec.ofNat 64 bootRetNat

/-- `ctx.x_extra`: the bottom of the stack reservation, `8 · 240` bytes below `stackLo`. -/
def xExtraAt : Nat := stackBase - 1920

/-- The heap top (and `heap_limit`) when the young block holds the words `hs`. -/
def heapTop (hs : List (BitVec 64)) : BitVec 64 := BitVec.ofNat 64 (youngBase + 8 * hs.length)

/-- The memory at the entry for the argument words `ws` and the heap words `hs`: `heap_limit`,
`stack_limit`, the x registers, the boot frame's return word, the young block; zero elsewhere. -/
def bootWords (ws hs : List (BitVec 64)) (a : Nat) : BitVec 64 :=
  if a = ctxBase + 0x08 then heapTop hs
  else if a = ctxBase + 0x10 then BitVec.ofNat 64 limitAt
  else if ctxBase + 0x68 ≤ a ∧ a < ctxBase + 0x68 + 8 * abiReal.xRegs then
    (ws[(a - (ctxBase + 0x68)) / 8]?).getD 0
  else if a = spAt then bootRetBV
  else if youngBase ≤ a then (hs[(a - youngBase) / 8]?).getD 0
  else if a = ctxBase + 0xe8 then BitVec.ofNat 64 xExtraAt
  else if xExtraAt ≤ a ∧ a < stackBase then
    (ws[abiReal.xRegs + (a - xExtraAt) / 8]?).getD 0
  else 0

def bootRegs (hs : List (BitVec 64)) : Nat → BitVec 64 := fun i =>
  if i = 15 then BitVec.ofNat 64 ctxBase
  else if i = 13 then heapTop hs
  else if i = 4 then BitVec.ofNat 64 spAt
  else 0

def bootState (entry : Nat) (ws hs : List (BitVec 64)) : X86St where
  pc := entry
  r := bootRegs hs
  flags := ⟨none, none, none, none, none⟩
  mem := wordMem (bootWords ws hs)

def bootProc {World : Type} (ws : List (BitVec 64)) (world : World) : Proc World where
  ctxAddr := BitVec.ofNat 64 ctxBase
  youngLo := BitVec.ofNat 64 youngBase
  off := fun _ => none
  bins := fun _ => none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := world

/-- The constant area of the witness (the F0 entries need none at the boot). -/
def noLiterals : ConstArea := .empty

theorem ctx_field_toNat (f : CtxField) (real : CtxReal abiReal f) :
    (BitVec.ofNat 64 ctxBase + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat =
      ctxBase + abiReal.ctxOff f ∧ abiReal.ctxOff f < 0x68 + 8 * abiReal.xRegs + 8 ∧
      abiReal.ctxOff f % 8 = 0 := by
  have lt : abiReal.ctxOff f < 0x68 + 8 * abiReal.xRegs + 8 ∧ abiReal.ctxOff f % 8 = 0 := by
    cases f with
    | xReg i =>
      have : i < 16 := real
      simp only [abiReal]
      omega
    | _ => simp [abiReal]
  refine ⟨?_, lt⟩
  simp only [abiReal] at lt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [ctxBase, abiReal] at *
  omega

theorem ctxWord_boot {World : Type} (ws hs : List (BitVec 64)) (world : World) (f : CtxField)
    (real : CtxReal abiReal f) :
    ctxWord abiReal (bootView (heapTop hs) (wordMem (bootWords ws hs))
      (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)) f =
      bootWords ws hs (ctxBase + abiReal.ctxOff f) := by
  obtain ⟨e, -, al⟩ := ctx_field_toNat f real
  unfold ctxWord
  simp only [bootView, bootProc]
  rw [read64_wordMem _ _ (by rw [e]; simp only [ctxBase]; omega), e]

theorem bootWords_heapLimit (ws hs : List (BitVec 64)) :
    bootWords ws hs (ctxBase + abiReal.ctxOff .heapLimit) = heapTop hs := by
  simp [bootWords, abiReal]

theorem bootWords_stackLimit (ws hs : List (BitVec 64)) :
    bootWords ws hs (ctxBase + abiReal.ctxOff .stackLimit) = BitVec.ofNat 64 limitAt := by
  simp [bootWords, abiReal, ctxBase]

theorem bootWords_xReg (ws hs : List (BitVec 64)) (i : Nat) (hi : i < abiReal.xRegs) :
    bootWords ws hs (ctxBase + abiReal.ctxOff (.xReg i)) = (ws[i]?).getD 0 := by
  simp only [abiReal] at hi ⊢
  unfold bootWords
  rw [if_neg (by simp only [ctxBase]; omega), if_neg (by simp only [ctxBase]; omega),
    if_pos (by simp only [ctxBase, abiReal]; omega)]
  congr 2
  omega

theorem bootWords_xExtraPtr (ws hs : List (BitVec 64)) :
    bootWords ws hs (ctxBase + abiReal.ctxOff .xExtra) = BitVec.ofNat 64 xExtraAt := by
  show bootWords ws hs (ctxBase + 0xe8) = _
  unfold bootWords
  rw [if_neg (by unfold ctxBase; omega), if_neg (by unfold ctxBase; omega),
    if_neg (by simp only [abiReal]; unfold ctxBase; omega),
    if_neg (by unfold ctxBase spAt stackEnd; omega), if_neg (by unfold ctxBase youngBase; omega),
    if_pos rfl]

theorem bootWords_buf (ws hs : List (BitVec 64)) (k : Nat) (hk : k < 240) :
    bootWords ws hs (xExtraAt + 8 * k) = (ws[abiReal.xRegs + k]?).getD 0 := by
  unfold bootWords
  rw [if_neg (by unfold ctxBase xExtraAt stackBase; omega),
    if_neg (by unfold ctxBase xExtraAt stackBase; omega),
    if_neg (by simp only [abiReal]; unfold ctxBase xExtraAt stackBase; omega),
    if_neg (by unfold spAt stackEnd xExtraAt stackBase; omega),
    if_neg (by unfold youngBase xExtraAt stackBase; omega),
    if_neg (by unfold ctxBase xExtraAt stackBase; omega),
    if_pos (by unfold xExtraAt stackBase; omega)]
  congr 2
  omega

/-- The x register words of the boot state are the argument words. -/
theorem xWord_boot {World : Type} (ws hs : List (BitVec 64)) (world : World) (i : Nat)
    (h256 : i < 256) :
    xWord abiReal (bootView (heapTop hs) (wordMem (bootWords ws hs))
      (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)) i =
      (ws[i]?).getD 0 := by
  unfold xWord
  split
  · next hi =>
    rw [ctxWord_boot ws hs world (.xReg i) hi, bootWords_xReg ws hs i hi]
  · next hi =>
    -- `x[i]`, `i ≥ 16`, is the overflow buffer word `i - 16` (`xExtraWord`), at `xExtraAt`.
    have hb : i - abiReal.xRegs < 240 := by simp only [abiReal] at hi ⊢; omega
    have xa : xExtraAt = 4294965376 := by unfold xExtraAt stackBase; norm_num
    have e : (BitVec.ofNat 64 xExtraAt + BitVec.ofNat 64 (8 * (i - abiReal.xRegs))).toNat =
        xExtraAt + 8 * (i - abiReal.xRegs) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, xa]; omega
    unfold xExtraWord
    rw [ctxWord_boot ws hs world .xExtra trivial, bootWords_xExtraPtr]
    show (wordMem (bootWords ws hs)).read64 _ = _
    rw [read64_wordMem _ _ (by rw [e, xa]; omega), e, bootWords_buf ws hs _ hb]
    congr 2
    simp only [abiReal] at hi ⊢
    omega

/-- The overflow buffer of the boot state (`XExtraSep`): `ctx.x_extra = stackBase - 1920`, below
the stack and above `ctx`; no old heap, constant area or binaries. -/
theorem xsep_boot {World : Type} (ws hs : List (BitVec 64)) (world : World) (prog : MachEv.Prog)
    (lits : prog.literals = noLiterals) :
    XExtraSep abiReal prog (bootView (heapTop hs) (wordMem (bootWords ws hs))
      (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)) := by
  have xp := ctxWord_boot ws hs world .xExtra trivial
  rw [bootWords_xExtraPtr] at xp
  have xa : (BitVec.ofNat 64 xExtraAt).toNat = 4294965376 := by
    rw [BitVec.toNat_ofNat]; unfold xExtraAt stackBase; norm_num
  simp only [XExtraSep]
  rw [xp, xa]
  refine ⟨?_, Or.inl ?_, fun f real => Or.inl ?_, fun a x hx => ?_, fun rc bs hb => ?_⟩
  · show 4294965376 + 8 * (256 - 16) = (BitVec.ofNat 64 stackBase).toNat
    unfold stackBase; norm_num
  · show (BitVec.ofNat 64 stackEnd).toNat ≤ (BitVec.ofNat 64 youngBase).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold stackEnd youngBase; norm_num
  · obtain ⟨e, lt, -⟩ := ctx_field_toNat f real
    simp only [bootView, bootProc] at e ⊢
    rw [e]
    simp only [abiReal, ctxBase] at lt ⊢
    omega
  · simp [bootView, bootProc, lits, noLiterals, ConstArea.empty] at hx
  · simp [bootView, bootProc] at hb

theorem heapTop_toNat (hs : List (BitVec 64)) (h : hs.length < 2 ^ 57) :
    (heapTop hs).toNat = youngBase + 8 * hs.length := by
  unfold heapTop youngBase
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem wordsAt_of_get (m : Mem) :
    ∀ (a : Nat) (ws : List UInt64), (∀ j (hj : j < ws.length), m (a + 8 * j) = some ws[j]) →
      WordsAt m a ws
  | _, [], _ => trivial
  | a, w :: ws, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    refine ⟨h0, wordsAt_of_get m (a + 8) ws fun j hj => ?_⟩
    have := h (j + 1) (by simp; omega)
    rw [show a + 8 * (j + 1) = a + 8 + 8 * j by ring] at this
    simpa using this

/-- The heap view of the boot state. -/
def bootHeapView {World : Type} (ws hs : List (BitVec 64)) (world : World) : HeapView :=
  bootHeap Arch.x86 noLiterals (bootView (heapTop hs) (wordMem (bootWords ws hs))
    (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd))

/-- The boot heap view reads the heap words `W` from `youngBase` on. -/
theorem bootHeapView_words {World : Type} (ws : List (BitVec 64)) (W : List UInt64) (world : World)
    (fit : W.length < 2 ^ 57) :
    WordsAt (bootHeapView ws (W.map fun w => BitVec.ofNat 64 w.toNat) world).stable youngBase W := by
  apply wordsAt_of_get
  intro j hj
  have top := heapTop_toNat (W.map fun w => BitVec.ofNat 64 w.toNat) (by simpa using fit)
  simp only [List.length_map] at top
  have lt : youngBase + 8 * j < 2 ^ 64 := by unfold youngBase; omega
  have c1 : (BitVec.ofNat 64 youngBase).toNat ≤ youngBase + 8 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold youngBase; omega)]; omega
  have c2 : youngBase + 8 * j + 8 ≤ (heapTop (W.map fun w => BitVec.ofNat 64 w.toNat)).toNat := by
    rw [top]; omega
  simp only [bootHeapView, bootHeap, bootView, bootProc, c1, c2, and_self, ite_true]
  rw [words_wordMem _ _ (by unfold youngBase; omega) lt]
  have ne : ¬ (youngBase + 8 * j = ctxBase + 0x08) ∧ ¬ (youngBase + 8 * j = ctxBase + 0x10) ∧
      ¬ (ctxBase + 0x68 ≤ youngBase + 8 * j ∧
        youngBase + 8 * j < ctxBase + 0x68 + 8 * abiReal.xRegs) ∧
      ¬ (youngBase + 8 * j = spAt) := by
    simp only [youngBase, ctxBase, spAt, stackEnd, abiReal]; omega
  simp only [bootWords, if_neg ne.1, if_neg ne.2.1, if_neg ne.2.2.1, if_neg ne.2.2.2,
    if_pos (Nat.le_add_right youngBase (8 * j)),
    show (youngBase + 8 * j - youngBase) / 8 = j by omega]
  simp [List.getElem?_eq_getElem hj, BitVec.toNat_ofNat]

/-- **G1 at the boot state** for arguments `args` whose words are `ws` over the heap words `W`
laid out from `youngBase`, and an empty mailbox. -/
theorem bootEntered {World : Type} (args : List FullVal) (ws : List (BitVec 64)) (W : List UInt64)
    (fit : W.length < 2 ^ 57) (len : ws.length = args.length) (hmax : args.length ≤ 255)
    (repr : ∀ h : HeapView, WordsAt h.stable youngBase W →
      ∀ i (hi : i < args.length), FullRepr h (ws[i]'(len ▸ hi)) args[i])
    (process : Process World) (empty : process.mailbox.messages = []) (entry : Nat) :
    BootEnteredX86 abiReal noLiterals args process
      (bootState entry ws (W.map fun w => BitVec.ofNat 64 w.toNat)) := by
  generalize ehs : (W.map fun w => BitVec.ofNat 64 w.toNat) = hs
  have hsl : hs.length < 2 ^ 57 := by rw [← ehs]; simpa using fit
  refine ⟨bootProc ws process.world, BitVec.ofNat 64 stackBase, BitVec.ofNat 64 stackEnd, ?_⟩
  have regs15 : (bootState entry ws hs).r Arch.x86.ctxReg = BitVec.ofNat 64 ctxBase := rfl
  have regs13 : (bootState entry ws hs).r Arch.x86.heapReg = heapTop hs := rfl
  have regs4 : (bootState entry ws hs).r Arch.x86.spReg = BitVec.ofNat 64 spAt := rfl
  have memEq : (bootState entry ws hs).mem = wordMem (bootWords ws hs) := rfl
  rw [regs15, regs13, regs4, memEq]
  have hl : ∀ f, CtxReal abiReal f → _ := fun f real => ctxWord_boot ws hs process.world f real
  have limit := hl .stackLimit trivial
  have heapLimit := hl .heapLimit trivial
  rw [bootWords_stackLimit] at limit
  rw [bootWords_heapLimit] at heapLimit
  have top := heapTop_toNat hs hsl
  have limitLo' : (BitVec.ofNat 64 stackBase).toNat + abiReal.stackGuard + 16 ≤
      (BitVec.ofNat 64 limitAt).toNat := by
    show (BitVec.ofNat 64 stackBase).toNat + 18544 + 16 ≤ (BitVec.ofNat 64 limitAt).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold limitAt stackBase
    norm_num
  have limitHi' : (BitVec.ofNat 64 limitAt).toNat ≤ (BitVec.ofNat 64 spAt).toNat := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold limitAt stackBase spAt stackEnd
    norm_num
  have yb : (BitVec.ofNat 64 youngBase).toNat = youngBase := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold youngBase; norm_num)
  refine
    { ctx := rfl
      noExit := rfl
      lo := by simp [stackBase]
      spLo := by simp [stackBase, spAt, stackEnd]
      spHi := by
        show (BitVec.ofNat 64 spAt).toNat + 8 ≤ (BitVec.ofNat 64 stackEnd).toNat
        norm_num [spAt, stackEnd]
      align := by
        show ((BitVec.ofNat 64 spAt).toNat + 8) % 16 = 0
        norm_num [spAt, stackEnd]
      limitLo := limitLo'.trans_eq (congrArg BitVec.toNat limit).symm
      limitHi := (congrArg BitVec.toNat limit).trans_le limitHi'
      sep := ?_
      xsep := fun prog lits => xsep_boot ws hs process.world prog lits
      args := ?_
      world := rfl
      mailbox := by rw [empty]; exact List.Forall₂.nil
      youngHp := by
        show (BitVec.ofNat 64 youngBase).toNat ≤ (heapTop hs).toNat
        rw [yb, top]; omega
      hpAlign := by rw [top]; unfold youngBase; omega
      fresh := fun _ _ => ⟨rfl, rfl⟩
      noWrap := by rw [heapLimit, top]; unfold youngBase; omega
      offMem := fun _ _ h => by cases h
      literalsMem := fun _ _ h => by cases h
      offSep := fun _ h => by simp [bootProc, noLiterals, ConstArea.empty] at h
      binsMem := fun _ _ h => by simp [bootProc] at h
      binsSep := fun _ _ h => by simp [bootProc] at h }
  · refine ⟨?_, Or.inl ?_, fun f real => ?_, ?_, by rw [heapLimit, top]; unfold youngBase; omega⟩
    rotate_right
    · show (BitVec.ofNat 64 youngBase).toNat ≤ (heapTop hs).toNat
      rw [yb, top]; omega
    · rw [heapLimit]; exact le_refl _
    · show (BitVec.ofNat 64 stackEnd).toNat ≤ (BitVec.ofNat 64 youngBase).toNat
      rw [yb]; norm_num [youngBase, stackEnd]
    · obtain ⟨e, lt, -⟩ := ctx_field_toNat f real
      simp only [bootView, bootProc] at e ⊢
      rw [e, yb]
      simp only [abiReal, ctxBase, youngBase, stackBase, stackEnd] at lt ⊢
      have p64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      refine ⟨by omega, Or.inl (by simp; omega), Or.inl (by simp; omega)⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [len], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_range]
    rw [xWord_boot ws hs process.world i (by omega), List.getElem?_eq_getElem (len ▸ h₂), Option.getD_some]
    have words := bootHeapView_words ws W process.world fit
    rw [ehs] at words
    exact repr _ words i h₂

/-! ## Ghost heaps read the native memory: a word represents one value across them -/

/-- The refc payloads `bins` are the bytes at their `RcBinary.data` in `mem` (`GhostSub.bins`). -/
def BinsInMem (mem : Memory) (bins : Nat → Option (List UInt8)) : Prop :=
  ∀ rc bs, bins rc = some bs → ∃ d : UInt64, Memory.words mem (rc + 32) = some d ∧
    ∀ i (hi : i < bs.length), mem (BitVec.ofNat 64 (d.toNat + i)) = (bs[i]'hi).toBitVec

/-- Two payloads read from the same bytes: the shorter is a prefix of the longer. -/
theorem prefix_of_bins {mem : Memory} {b1 b2 : Nat → Option (List UInt8)}
    (in1 : BinsInMem mem b1) (in2 : BinsInMem mem b2) {rc : Nat} {a b : List UInt8}
    (ha : b1 rc = some a) (hb : b2 rc = some b) (le : a.length ≤ b.length) : a <+: b := by
  obtain ⟨d, hd, ea⟩ := in1 rc a ha
  obtain ⟨d', hd', eb⟩ := in2 rc b hb
  rw [hd] at hd'
  cases hd'
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  rw [List.getElem_take]
  have x := ea i h₁
  rw [eb i (by omega)] at x
  exact (UInt8.toBitVec_inj.mp x).symm

/-- The larger of two payload tables that agree with the same memory. -/
def joinBins (b1 b2 : Nat → Option (List UInt8)) : Nat → Option (List UInt8) := fun rc =>
  match b1 rc, b2 rc with
  | some a, some b => some (if a.length ≤ b.length then b else a)
  | some a, none => some a
  | none, b => b

theorem le_join_left {mem : Memory} {b1 b2 : Nat → Option (List UInt8)}
    (in1 : BinsInMem mem b1) (in2 : BinsInMem mem b2) (rc : Nat) (a : List UInt8)
    (ha : b1 rc = some a) : ∃ bs', joinBins b1 b2 rc = some bs' ∧ a <+: bs' := by
  unfold joinBins
  rw [ha]
  cases hb : b2 rc with
  | none => exact ⟨a, rfl, List.prefix_refl a⟩
  | some b =>
    refine ⟨_, rfl, ?_⟩
    split
    · next le => exact prefix_of_bins in1 in2 ha hb le
    · exact List.prefix_refl a

theorem le_join_right {mem : Memory} {b1 b2 : Nat → Option (List UInt8)}
    (in1 : BinsInMem mem b1) (in2 : BinsInMem mem b2) (rc : Nat) (b : List UInt8)
    (hb : b2 rc = some b) : ∃ bs', joinBins b1 b2 rc = some bs' ∧ b <+: bs' := by
  unfold joinBins
  rw [hb]
  cases ha : b1 rc with
  | none => exact ⟨b, rfl, List.prefix_refl b⟩
  | some a =>
    refine ⟨_, rfl, ?_⟩
    split
    · exact List.prefix_refl b
    · next lt => exact prefix_of_bins in2 in1 hb ha (by omega)

/-- **A word represents at most one value across the ghost heaps of a native state.** Each view
reads its stable words from the native memory and its refc payloads from the native bytes. -/
theorem repr_unique {World : Type} {s : X86St} {lit : ConstArea} {ms1 ms2 : MachEv.State World}
    (g1 : GhostSub x86View Arch.x86 abiReal lit ms1 s)
    (g2 : GhostSub x86View Arch.x86 abiReal lit ms2 s)
    (bins1 : BinsInMem s.mem ms1.proc.bins) (bins2 : BinsInMem s.mem ms2.proc.bins)
    {w : BitVec 64} {v1 v2 : FullVal}
    (r1 : FullRepr (landingView Arch.x86 lit ms1) w v1)
    (r2 : FullRepr (landingView Arch.x86 lit ms2) w v2) : v1 = v2 := by
  let hj : HeapView := ⟨Memory.words s.mem, joinBins ms1.proc.bins ms2.proc.bins, lit⟩
  have le1 : (landingView Arch.x86 lit ms1).Le hj :=
    ⟨g1.stable, le_join_left bins1 bins2, rfl⟩
  have le2 : (landingView Arch.x86 lit ms2).Le hj :=
    ⟨g2.stable, le_join_right bins1 bins2, rfl⟩
  exact FullRepr.functional (r1.mono le1) (r2.mono le2)

/-- A `ctx` word of a ghost state is the native word at the native `ctx` register. -/
theorem ctxWord_ghost {World : Type} {s : X86St} {lit : ConstArea} {ms : MachEv.State World}
    (g : GhostSub x86View Arch.x86 abiReal lit ms s) (f : CtxField) :
    ctxWord abiReal ms f = s.mem.read64 (s.r 15 + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
  unfold ctxWord
  have em : s.mem = ms.m.mem := g.mem
  have ec : ms.proc.ctxAddr = s.r 15 := g.ctx
  rw [em, ec]

/-! ## The model -/

/-- At the landing the process returns the value the return register represents in every ghost
heap of the state (when it is not `THE_NON_VALUE`). -/
def landingReturn (s : X86St) (v : FullVal) : Prop :=
  s.pc = bootRetNat ∧ s.r Arch.x86.retReg ≠ theNonValue ∧
  ∀ (ms : MachEv.State Unit), GhostSub x86View Arch.x86 abiReal noLiterals ms s →
    ∀ w, ms.outcome = .returned w → s.r Arch.x86.retReg = w →
    ∀ v', FullRepr (landingView Arch.x86 noLiterals ms) w v' → v' = v

/-- At the landing with `THE_NON_VALUE` the process exits with the exception recorded in `ctx`, or
`exit(normal)` when none is. -/
def landingExit (s : X86St) (e : Exception) : Prop :=
  s.pc = bootRetNat ∧ s.r Arch.x86.retReg = theNonValue ∧
  ∀ (ms : MachEv.State Unit), GhostSub x86View Arch.x86 abiReal noLiterals ms s →
    ms.outcome = .returned (s.r Arch.x86.retReg) → ms.proc.pendingExit = none →
    ((ctxWord abiReal ms .excClass ≠ 0 ∧
        ∀ cls reason, ExcHead Arch.x86 abiReal noLiterals ms cls reason →
          e.cls = cls ∧ e.reason = reason) ∨
      (ctxWord abiReal ms .excClass = 0 ∧ e = exitOf landingNormal))

/-- The ABI: the landing's return and exit, and a fail-stop at every thunk entry (the target of a
relocated branch of `objF0`), nothing else. The fail-stop at the thunk entries makes the runtime's
clause `THUNK-RETURN` hold (its liveness conjunct): this model does not run the runtime. -/
def abiF0 : EventABI X86St Unit where
  definingModule _ := 0
  bifAt _ := none
  resumeBif _ _ _ := False
  gcAt _ _ _ := False
  exitAt := landingExit
  returnAt := landingReturn
  otherEvent _ _ _ _ _ := False
  failStopAt s := ∃ off sym, s.pc = externPc off ∧ RelocAtX86 objF0.relocs off sym

/-- The runtime: the F0 table names `erlang`, `try_clause`, `all` (25, 27, 28); beamrt interns
`load_nif`, `EXIT`, `infinity`, `timeout_value`, `badfield`, `novalue` after its 35 atoms. -/
def runtimeF0 : Runtime Unit where
  atoms := ⟨25, 35⟩
  tryClauseAtom := 27
  exceptionExitAtom := 36
  infinityAtom := 37
  timeoutValueAtom := 38
  allAtom := 28
  badfieldAtom := 39
  novalueAtom := 40
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  atomNames := objF0.atoms

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstN ApplyNameN BootFirstN BifFirstExactN) in
/-- The linkage: the object's atoms, and as builtins exactly the BIF-first names that are neither
`erlang:apply/2,3` nor OTP boot export-first names (beamrt's `bif_first` resolver, `R-RT-BIFTABLE`). -/
noncomputable def linkF0 : Frontend.Linkage :=
  ⟨objF0.atoms, fun m f a => by
    classical exact decide (BifFirstN objF0.atoms m f a ∧ ¬ ApplyNameN objF0.atoms m f a ∧
      ¬ BootFirstN objF0.atoms m f a),
    fun _ => none, fun _ => 0⟩

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstExactN) in
/-- `bifTable` on the witness: its registry is the BIF-first table by definition. -/
theorem linkF0_bifTable : BifFirstExactN linkF0 linkF0.names := by
  intro m f a
  simp [linkF0]

theorem runtimeF0_agrees : RuntimeAtomsAgree objF0.atoms runtimeF0 where
  erlang := Or.inl (by decide)
  loadNif := Or.inr ⟨by decide, by decide⟩
  tryClause := Or.inl (by decide)
  exceptionExit := Or.inr ⟨by decide, by decide⟩
  infinity := Or.inr ⟨by decide, by decide⟩
  timeoutValue := Or.inr ⟨by decide, by decide⟩
  all := Or.inl (by decide)
  badfield := Or.inr ⟨by decide, by decide⟩
  novalue := Or.inr ⟨by decide, by decide⟩
  names := rfl

set_option maxRecDepth 100000 in
theorem text_below_landing : objF0.text.length < bootRetNat := by decide

theorem bootRetBV_toNat : bootRetBV.toNat = bootRetNat := by decide

theorem codeQuiet_f0 : CodeQuiet x86View abiF0 objF0.text.length := by
  intro s lt
  have ne : s.pc ≠ bootRetNat := by
    have := text_below_landing
    change s.pc < _ at lt
    omega
  refine ⟨rfl, fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => ne h.1, fun _ h => ne h.1, ?_⟩
  rintro ⟨off, _, hpc, _⟩
  change s.pc < _ at lt
  have : objF0.text.length < bootRetNat := text_below_landing
  unfold externPc at hpc
  unfold bootRetNat at this
  omega

theorem failStopScope_f0 : FailStopScope x86View abiF0 (RelocAtX86 objF0.relocs) :=
  fun _ h => h

theorem coherent_f0 (boot : Image → BeamcProofs.Opt.FullPassSound.ExportedCall → Process Unit →
    EventState X86St Unit → Prop) :
    (NativeModel.mk abiF0 runtimeF0 linkF0 boot).Coherent :=
  ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h _ => h.elim⟩

/-! ## The return landing -/

theorem returnLanding_f0 :
    ReturnLanding x86View abiF0 runtimeF0 Arch.x86 abiReal noLiterals objF0.text.length
      bootRetBV.toNat where
  killed _ _ _ := ⟨fun h => h.elim, fun h => by simp [runtimeF0] at h⟩
  outside := by rw [bootRetBV_toNat]; exact Nat.le_of_lt text_below_landing
  notThunk off h := by
    rw [bootRetBV_toNat] at h
    unfold externPc bootRetNat at h
    omega
  quiet s hpc := by
    refine ⟨rfl, fun _ _ h => h, fun _ _ _ _ h => h, ?_⟩
    rintro ⟨off, _, h, _⟩
    rw [bootRetBV_toNat] at hpc
    change s.pc = bootRetNat at hpc
    rw [hpc] at h
    unfold externPc bootRetNat at h
    omega
  done := by
    intro s _ hpc
    refine or_assoc.mp (.inl ?_)
    rw [bootRetBV_toNat] at hpc
    change s.pc = bootRetNat at hpc
    by_cases hnv : s.r Arch.x86.retReg = theNonValue
    · right
      by_cases c0 : s.mem.read64 (s.r 15 + BitVec.ofNat 64 (abiReal.ctxOff .excClass)) = 0
      · exact ⟨exitOf landingNormal, hpc, hnv, fun ms g _ _ =>
          Or.inr ⟨by rw [ctxWord_ghost g]; exact c0, rfl⟩⟩
      · by_cases ex : ∃ (ms : MachEv.State Unit) (cls : ExcClass) (reason : FullVal),
            GhostSub x86View Arch.x86 abiReal noLiterals ms s ∧
              ExcHead Arch.x86 abiReal noLiterals ms cls reason
        · obtain ⟨ms0, cls0, reason0, g0, h0⟩ := ex
          refine ⟨⟨cls0, reason0, .nil⟩, hpc, hnv, fun ms g _ _ =>
            Or.inl ⟨by rw [ctxWord_ghost g]; exact c0, fun cls reason h => ?_⟩⟩
          have cw : ctxWord abiReal ms .excClass = ctxWord abiReal ms0 .excClass := by
            rw [ctxWord_ghost g, ctxWord_ghost g0]
          have rw' : ctxWord abiReal ms .excReason = ctxWord abiReal ms0 .excReason := by
            rw [ctxWord_ghost g, ctxWord_ghost g0]
          refine ⟨?_, ?_⟩
          · have a := h.1
            have b := h0.1
            rw [cw] at a
            rw [a] at b
            exact (Option.some.inj b).symm
          · have a := h.2
            rw [rw'] at a
            exact repr_unique g0 g g0.bins g.bins h0.2 a
        · exact ⟨⟨.error, .nil, .nil⟩, hpc, hnv, fun ms g _ _ =>
            Or.inl ⟨by rw [ctxWord_ghost g]; exact c0,
              fun cls reason h => (ex ⟨ms, cls, reason, g, h⟩).elim⟩⟩
    · left
      by_cases ex : ∃ (ms : MachEv.State Unit) (v : FullVal),
          GhostSub x86View Arch.x86 abiReal noLiterals ms s ∧
            FullRepr (landingView Arch.x86 noLiterals ms) (s.r Arch.x86.retReg) v
      · obtain ⟨ms0, v0, g0, r0⟩ := ex
        refine ⟨v0, hpc, hnv, fun ms g w _ hw v' r => ?_⟩
        rw [← hw] at r
        exact repr_unique g g0 g.bins g0.bins r r0
      · exact ⟨.nil, hpc, hnv, fun ms g w _ hw v' r =>
          (ex ⟨ms, v', g, by rw [hw]; exact r⟩).elim⟩
  nonValue _ _ h := h.2.1
  repr ms _ _ h g w hw hr v' r := h.2.2 ms g w hw hr v' r
  exitSound ms _ _ h g hw hp := ⟨h.2.1, h.2.2 ms g hw hp⟩

/-- The state without its world: the landing laws read nothing of the world. -/
def forget {World : Type} (ms : MachEv.State World) : MachEv.State Unit where
  m := ms.m
  func := ms.func
  frames := ms.frames
  outcome := ms.outcome
  stackTop := ms.stackTop
  stackLo := ms.stackLo
  entered := ms.entered
  proc :=
    { ctxAddr := ms.proc.ctxAddr, youngLo := ms.proc.youngLo, off := ms.proc.off,
      bins := ms.proc.bins, excTrace := ms.proc.excTrace, mbox := ms.proc.mbox,
      dict := ms.proc.dict, peers := ms.proc.peers, pendingExit := ms.proc.pendingExit,
      liveX := ms.proc.liveX, world := (), pid := ms.proc.pid }

theorem ghostSub_forget {World : Type} {ms : MachEv.State World} {s : X86St}
    (g : GhostSub x86View Arch.x86 abiReal noLiterals ms s) :
    GhostSub x86View Arch.x86 abiReal noLiterals (forget ms) s :=
  ⟨g.mem, g.ctx, g.stable, g.bins⟩

/-- `abiF0`'s landing under any runtime and world: an ABI with the same return and exit relations,
quiet at the landing, that marks the process killed there exactly when it holds a fetched exit. -/
theorem returnLanding_ofF0 {World : Type} {abi : EventABI X86St World} {runtime : Runtime World}
    (exits : abi.exitAt = landingExit) (returns : abi.returnAt = landingReturn)
    (quiet : ∀ s, s.pc = bootRetNat → abi.bifAt s = none ∧ (∀ words t, ¬ abi.gcAt s words t) ∧
      (∀ event world next t, ¬ abi.otherEvent s event world next t) ∧ ¬ abi.failStopAt s)
    (killed : ∀ s w, s.pc = bootRetNat →
      (abi.envEndAt s w .killed ↔ (runtime.fetchedExit w).isSome)) :
    ReturnLanding x86View abi runtime Arch.x86 abiReal noLiterals objF0.text.length
      bootRetBV.toNat where
  outside := returnLanding_f0.outside
  notThunk := returnLanding_f0.notThunk
  quiet s hpc := quiet s (by rw [bootRetBV_toNat] at hpc; exact hpc)
  done s _ hpc := by
    rw [exits, returns]
    rcases returnLanding_f0.done s () hpc with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  killed s w hpc := killed s w (by rw [bootRetBV_toNat] at hpc; exact hpc)
  nonValue s v h := returnLanding_f0.nonValue s v (by rw [returns] at h; exact h)
  repr ms s v h g :=
    returnLanding_f0.repr (forget ms) s v (by rw [returns] at h; exact h) (ghostSub_forget g)
  exitSound ms s e h g :=
    returnLanding_f0.exitSound (forget ms) s e (by rw [exits] at h; exact h) (ghostSub_forget g)

/-! ## The boot -/

theorem bootState_ret (entry : Nat) (ws hs : List (BitVec 64)) :
    x86BootRet (bootState entry ws hs) = bootRetBV := by
  unfold x86BootRet
  change (wordMem (bootWords ws hs)).read64 (BitVec.ofNat 64 spAt) = _
  rw [read64_wordMem _ _ (by simp [spAt, stackEnd])]
  simp [bootWords, spAt, stackEnd, ctxBase, abiReal]

/-- The signature table of the witness (no closure is ever an argument: a closure is not laid
out by `BootArgsHeap.ArgFits`). -/
def noFuns : FunSignatures := fun _ _ => none

/-- The state beamrt enters the x-entry `entry` with (G1), its return word `bootRetBV`. -/
def enteredF0 {World : Type} (entry : Nat) (args : List FullVal) (process : Process World)
    (s : X86St) : Prop :=
  s.pc = entry ∧ x86BootRet s = bootRetBV ∧ (∀ v ∈ args, ValidEntryValue noFuns v) ∧
    BootEnteredX86 abiReal noLiterals args process s ∧ args.length ≤ maxEntryArgs ∧
    process.mailbox.peeked = none ∧ process.mailbox.since = none

open BootArgsHeap in
def exportBootF0 {World : Type} : ExportBoot X86St World X86St.pc x86BootRet noFuns bootRetBV
    (fun _ args process s => BootEnteredX86 abiReal noLiterals args process s) where
  entered := enteredF0
  entered_pc h := h.1
  entered_ret h := h.2.1
  entered_valid h := h.2.2.1
  entered_isa h := h.2.2.2.1
  entered_args h := h.2.2.2.2.1
  entered_fresh h := h.2.2.2.2.2
  nonempty entry args process covered := by
    obtain ⟨len, valid, ⟨sizes, fits, total⟩, empty, fresh⟩ := covered
    obtain ⟨specs, lays, sz⟩ := specs_of_fits fits
    have hl := encArgs_length specs youngBase
    have sum : (specs.map ArgSpec.size).sum ≤ maxBootArgWords := by rw [sz]; exact total
    unfold maxBootArgWords at sum
    have speclen : specs.length = args.length := lays.length_eq
    let e := encArgs specs youngBase
    refine ⟨bootState entry (e.1.map fun r => BitVec.ofNat 64 r.toNat)
        (e.2.map fun w => BitVec.ofNat 64 w.toNat), rfl, bootState_ret _ _ _, valid, ?_, len,
        fresh⟩
    refine bootEntered args _ e.2 (by rw [hl.1]; omega) (by simp [e, hl.2, speclen]) len
      (fun h words i hi => ?_) process empty entry
    have all := encArgs_repr h lays youngBase (by unfold youngBase; omega)
      (by unfold youngBase; omega) (by omega) words
    rw [List.forall₂_iff_get] at all
    have := all.2 i (by rw [hl.2, speclen]; exact hi) hi
    simpa using this

/-- The native model of the witness. -/
noncomputable def modelF0 : NativeModel X86St Unit := ⟨abiF0, runtimeF0, linkF0, exportBootF0.boot⟩

theorem marks_f0 :
    modelF0.MarksRuntime x86View (RelocAtX86 objF0.relocs) .x86 abiReal noLiterals
      objF0.text.length bootRetBV.toNat :=
  ⟨codeQuiet_f0, returnLanding_f0, failStopScope_f0, fun _ _ _ h => False.elim h⟩

/-- The object's text ends below the external addresses. -/
theorem text_le_extern : objF0.text.length ≤ 2 ^ 64 := by
  have := text_below_landing
  unfold bootRetNat at this
  omega

/-- **`THUNK-RETURN` on the witness (R10, `LoadsImage.thunkReturn`)**, for every program
`ProgOfImage` reads off `objF0` and whatever the call-site premises: F0 has no runtime-call site
that resumes. At a thunk entry (`externPc off`):
* no native edge leaves: nothing is decoded outside the text (`x86LTSR_stuck_extern`), `objF0`'s
  reduction sites (12, 83) are text offsets, `abiF0` has no BIF, GC or observable event;
* the landing's return and exit are not there (the landing is `bootRetNat`, below the extern pcs);
* the instance fail-stops there (`abiF0.failStopAt`, the thunk entry of a relocation).
So the edge and end clauses hold vacuously and liveness by fail-stop; `CallSiteOk`, `GcChain` and
`X86RtEnter` are not used. -/
theorem thunkReturn_f0 : General.ThunkReturnAllX86 (obj := objF0) modelF0 bootRetBV noLiterals := by
  intro prog tbl _ c off hrel t ms1 hpc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_,
    .inr (.inr (.inl ⟨off, _, hpc, hrel⟩)), fun h => h.elim⟩
  · exfalso
    cases edge with
    | instruction _ step => exact x86LTSR_stuck_extern text_le_extern off hpc step
    | reduction hcost _ =>
      have none : objF0.redsSites t.pc = none := by
        rw [hpc]
        change (([(12, 1), (83, 1)] : List (Nat × Nat)).find? (fun s => s.1 == externPc off)).map (·.2)
          = none
        have h1 : ((12 : Nat) == externPc off) = false := by
          rw [beq_eq_false_iff_ne]; unfold externPc; omega
        have h2 : ((83 : Nat) == externPc off) = false := by
          rw [beq_eq_false_iff_ne]; unfold externPc; omega
        simp [List.find?, h1, h2]
      change objF0.redsSites t.pc = _ at hcost
      rw [none] at hcost
      cases hcost
    | «bif» hbif _ _ => cases hbif
    | gc h => exact h
    | observable _ h => exact h
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1

/-- F0 has no lambda, so its lambda table is empty. `LinkDataWitness.loadsImage_lam` has one. -/
theorem lambdaCode_f0 : objF0.lambdaCode = noLiterals.lambda := rfl

/-- **D4: `LoadsImage` holds on the real F0 object (x86-64)**, THUNK-RETURN by `thunkReturn_f0`. -/
theorem loadsImage_f0_x86 :
    ∃ (World : Type) (model : NativeModel (X86StOf objF0.text objF0.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
      model.LoadsImage objF0 (x86RedsBackend objF0.text).pc x86BootRet funs bootRet
        (fun _ args process s => BootEnteredX86 abiReal literals args process s)
        x86View (RelocAtX86 objF0.relocs) .x86 literals
        (General.ThunkReturnAllX86 model bootRet literals) :=
  ⟨Unit, modelF0, noFuns, bootRetBV, noLiterals,
    { coherent := coherent_f0 _
      interned := runtimeF0_agrees
      booting := ⟨⟨exportBootF0, rfl⟩, by rw [bootRetBV_toNat]; exact text_below_landing⟩
      marks := marks_f0
      loads := rfl
      bifTable := linkF0_bifTable
      thunkReturn := thunkReturn_f0
      arrivals := Runtime.OneProcess.arrivalsOk ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
      linkData := NativeModel.LinkData.of_eq fun _ => rfl
      litLoaded := fun _ h => by cases h
      lambdas := lambdaCode_f0.symm }⟩

/-! ## Non-vacuity (R10) -/

/-- A process of the witness with an empty mailbox. -/
def process0 : Process Unit := ⟨⟨0, 0, 0, 0⟩, 0, #[], {}, ()⟩

/-- **R10 (a).** F0's `f0/0` export (`31 32 0`, x-entry 342) boots with no arguments. -/
theorem f0_boots : ∃ native, modelF0.boot objF0 ⟨31, 32, []⟩ process0 native :=
  exportBootF0.boot_nonempty (img := objF0) (call := ⟨31, 32, []⟩) (entry := 342)
    (BootArgs.of_immediate (by decide) (fun _ m => (List.not_mem_nil m).elim) rfl rfl rfl) (by decide)

/-- The C item's non-vacuity: G1 holds with a top-level binary argument (`<<"a">>`, a heap
binary). F0 exports no function of arity 1, so this is the entry state, not a boot of F0. -/
theorem f0_entered_binary :
    ∃ s, exportBootF0.entered 342 [.bitstring (BitSlice.ofBytes [97])] process0 s :=
  exportBootF0.nonempty 342 [.bitstring (BitSlice.ofBytes [97])] process0
    ⟨by decide, fun v m => by simp at m; subst m; exact .bitstring _,
      ⟨[2 + ((BitSlice.ofBytes [97]).bits.length + 63) / 64],
        .cons (.bitstring _) .nil, by simp [BitSlice.ofBytes, maxBootArgWords]⟩, rfl, rfl, rfl⟩

/-- The C item's non-vacuity: G1 holds with a list of character lists (`["a"]`, the shape of a
non-OTP `main/1`'s argv), laid out in the young block. -/
theorem f0_entered_charlists :
    ∃ s, exportBootF0.entered 342 [.cons (.cons (.int 97) .nil) .nil] process0 s := by
  have lg : BootArgsHeap.LegacyArg (.cons (.cons (.int 97) .nil) .nil) :=
    .cons (.cons (.int 97) .nil) .nil
  have fits := BootArgsHeap.ArgFits.legacy lg
  have w : BootArgsHeap.words (.cons (.cons (.int 97) .nil) .nil) = 4 := by
    simp [BootArgsHeap.words, IsFixnum, fixMin, fixMax]
  rw [w] at fits
  exact exportBootF0.nonempty 342 [.cons (.cons (.int 97) .nil) .nil] process0
    ⟨by decide, fun v m => by
        simp at m; subst m; exact .cons (.cons (.int 97) .nil) .nil,
      ⟨[4], .cons fits .nil, by simp [maxBootArgWords]⟩, rfl, rfl, rfl⟩

/-- A state at the landing whose return register holds the small integer `0`. -/
def landed : X86St :=
  { pc := bootRetNat, r := fun _ => BitVec.ofNat 64 (encodeSmall 0).toNat,
    flags := ⟨none, none, none, none, none⟩ }

/-- **R10 (b).** The landing reports a return: `0` from the state `landed`. -/
theorem f0_landing_returns : modelF0.abi.returnAt landed (.int 0) := by
  have small : IsFixnum (0 : Int) := by unfold IsFixnum fixMin fixMax; norm_num
  refine ⟨rfl, by decide, fun ms _ w _ hw v' r => ?_⟩
  rw [← hw] at r
  exact FullRepr.functional r (fullRepr_small small)

end BeamcProofs.Top.LoadsImageWitness
