/-
# `LoadsImage` on an object with a non-empty literal table (x86-64): `LINK-DATA` is not degenerate

`loadsImage_f0lit_x86` gives a native model, a signature table, a boot return address and a
constant area for which every field of `NativeModel.LoadsImage objF0L …` holds at once, on the object
the certified driver writes for the F0L sample (`tests/fixtures/f0lit/f0lit.beam`, `f() -> {ok, 42}.`,
`Top/F0/CompiledDataLit.lean`). Unlike `objF0` (`LoadsImageWitness.loadsImage_f0_x86`,
`ThunkReturnLive.loadsImage_live`), this object has a literal table: the `LINK-DATA` clause holds
non-vacuously, and `litLoaded` too, with `decode_f0lit` (`Top/LinkDataDecode.lean`):

* `linkData` (`TCB-LINK`'s clause `LINK-DATA`): the object's data symbols are read from the
  written object (`objF0L.dataSyms`: `Image.ofProgram`'s reading of the object's data view
  `viewObjF0L`, `objfile::data_view`), and they are not empty: `beamc_pure_literals` (`.rodata` 816)
  and `beamc_lit_2` (`.rodata` 818, the tuple `{ok, 42}`), `objF0L_dataSyms_pure` /
  `objF0L_dataSyms_lit`. The link places each at its data section's load address plus its offset
  (`linkF0L`: `.rodata` at `litLo + 2 ^ 32`, `litLo = 2 ^ 48`).
* `litLoaded` (`LIT-AREA-LOADED`): `objF0L.litProg` is the object's data view, and the constant
  area `litsF0L` holds the read-only area `decode_areas` decodes from it, when it decodes, at the
  linked address of `beamc_pure_literals` (`litsF0L_loaded`). That `decode_areas` succeeds on this
  view, with three read-only words, is `LinkDataDecode.decode_f0lit` (its loops are
  `partial_fixpoint`s the kernel does not evaluate, run forward there); together:
  `LinkDataDecode.litLoaded_nondegenerate`.
* `booting`: the G1 entry state also holds the constant area (`BootEnteredCore.literalsMem`):
  `bootWordsL` is `LoadsImageWitness.bootWords` with the constant area's words in
  `[litLo, litHi)`, a range apart from `ctx`, the stack, the overflow buffer and the young block.

The model is `LoadsImageWitness.modelF0`'s, over `objF0L`'s atoms and relocations and the constant
area `litsF0L`: it has no BIF, GC or message events and fail-stops at the thunk entries, so
`THUNK-RETURN` holds as for F0 (`thunkReturn_f0lit`).
-/
import BeamcProofs.Top.LoadsImageWitness
import BeamcProofs.Top.F0.CompiledDataLit
import BeamcProofs.Top.LitValue

namespace BeamcProofs.Top.LinkDataWitness

open Aeneas Aeneas.Std
open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Proc ctxWord theNonValue exitOf CtxReal CtxField xWord
  xExtraWord xExtraCap XExtraSep)
open BeamcProofs.Sim.BootEntered
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.LoadsImageWitness
open BeamcProofs.Top.F0.CompiledDataLit (tablesF0L tablesObjF0L viewObjF0L)

set_option maxRecDepth 100000

/-! ## The object -/

/-- The certified image of the F0L sample (x86-64). -/
def imgF0L : Image := Image.ofCompiled tablesF0L

/-- The object the certified driver writes for F0L, read back from its bytes
(`CompiledDataLit.tablesObjF0L`), with its data view (`viewObjF0L`, `objfile::data_view`) as
`litProg` and that view's data symbols, read as `Image.ofProgram` reads them, as `dataSyms`: the
reading the headline's `LitAgrees` (`Top/Obligations.lean`, real-driver branch:
`obj.litProg = some vo`, `obj.dataSyms = (Image.ofProgram vo).dataSyms`) states of the written
object (`objF0L_litProg`, `objF0L_dataSyms`). The reduction sites and the function table are the
image's, as for `objF0` (not object data; `DriverAgrees` reads them from the image).

The sample has no lambda, so its local fun rows are `[]` (`objF0L`). The rows are a parameter for
`objF0Lam` only: everything here but `LoadsImage.lambdas` is about the object's other tables. -/
noncomputable def objF0LRows (rows : List ((Nat × Nat × Nat) × Nat)) : Image :=
  { Image.ofCompiled tablesObjF0L with
    redsSites := imgF0L.redsSites
    funcs := imgF0L.funcs
    localFuns := rows
    dataSyms := (Image.ofProgram viewObjF0L).dataSyms
    litProg := some viewObjF0L }

/-- The object the certified driver writes for F0L (`objF0LRows` with the sample's own local fun rows:
none). -/
noncomputable def objF0L : Image := objF0LRows []

/-- **A made up object with a lambda**: `objF0L`'s tables with one local fun row the driver did not write.
No certified image has a lambda today (`META-LOAD`), so none could be read from a real one. The row makes
`module_info/1` (x-entry 368, one parameter) a lambda with one capture and FunT index 0. It is there to
show `LoadsImage.lambdas` and `ClosureLambda.closure_is_lambda` on a table that is not empty; no code of
the object makes a closure. -/
noncomputable def objF0Lam : Image := objF0LRows [((368, 1, 31), 0)]

theorem objF0L_litProg : objF0L.litProg = some viewObjF0L := rfl

theorem objF0L_localFuns : objF0L.localFuns = [] := rfl

theorem objF0Lam_funcs : objF0Lam.funcs = [(358, 31, 0), (363, 31, 0), (368, 31, 1)] := rfl

theorem objF0Lam_localFuns : objF0Lam.localFuns = [((368, 1, 31), 0)] := rfl

/-- **`objF0Lam`'s lambda table is not empty**: its lambda, of no argument and one capture. -/
theorem objF0Lam_lambdaCode : objF0Lam.lambdaCode 31 0 0 1 = some 368 := by
  unfold Image.lambdaCode
  rw [objF0Lam_funcs, objF0Lam_localFuns]
  rfl

theorem objF0L_dataSyms : objF0L.dataSyms = (Image.ofProgram viewObjF0L).dataSyms := rfl

/-- **The object's literal table is not empty**: the read-only literal area. -/
theorem objF0L_dataSyms_pure : objF0L.dataSyms "beamc_pure_literals" = some (1, 816) := by
  decide +kernel

/-- **The object's literal table is not empty**: the literal `{ok, 42}` (a boxed pointer, tag 2). -/
theorem objF0L_dataSyms_lit : objF0L.dataSyms "beamc_lit_2" = some (1, 818) := by
  decide +kernel

/-! ## The link and the constant area -/

/-- The load address of the object's `.rodata` (section 1); `.data.rel.ro` and the literal `.bss`
follow at `2 ^ 32`-byte strides. -/
def litLo : Nat := 281474976710656
/-- The end of the range the constant area lies in. -/
def litHi : Nat := 281474976710656 + 68719476736

def dataBaseF0L (sec : Nat) : BitVec 64 := BitVec.ofNat 64 (litLo + 4294967296 * sec)

/-- The link places each data symbol of the object at its section's base plus its offset. -/
noncomputable def dataAddrF0L (S : String) : Option (BitVec 64) :=
  (objF0L.dataSyms S).map fun p => dataBaseF0L p.1 + BitVec.ofNat 64 p.2

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstN ApplyNameN BootFirstN BifFirstExactN) in
/-- The linkage: the object's atoms, `linkF0`'s builtin registry over them, and the object's data
symbols placed at `dataBaseF0L`. -/
noncomputable def linkF0L : Frontend.Linkage :=
  ⟨objF0L.atoms, fun m f a => by
    classical exact decide (BifFirstN objF0L.atoms m f a ∧ ¬ ApplyNameN objF0L.atoms m f a ∧
      ¬ BootFirstN objF0L.atoms m f a),
    dataAddrF0L, dataBaseF0L⟩

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstExactN) in
theorem linkF0L_bifTable : BifFirstExactN linkF0L linkF0L.names := by
  intro m f a
  simp [linkF0L]

/-- **`LINK-DATA` on `objF0L`**, whatever its local fun rows. -/
theorem linkData_f0lit (rows : List ((Nat × Nat × Nat) × Nat)) {St World : Type}
    (model : NativeModel St World) (h : model.link = linkF0L) : model.LinkData (objF0LRows rows) :=
  NativeModel.LinkData.of_eq fun S => by rw [h]; rfl

/-- The linked address of the read-only literal area. -/
def roBase : Nat := litLo + 4294967296 + 816

theorem symAddr_pure : LitValue.symAddr linkF0L "beamc_pure_literals" = some roBase := by
  unfold LitValue.symAddr
  rw [show linkF0L.dataAddr "beamc_pure_literals" = dataAddrF0L "beamc_pure_literals" from rfl]
  unfold dataAddrF0L
  rw [objF0L_dataSyms_pure]
  decide

/-- The words of the witness's constant area: the read-only words `decode_areas` decodes from the
object's data view, from `roBase` on (no literal storage: the object's literal `.bss` is empty). -/
noncomputable def litsF0LWords : Mem := fun a =>
  open Classical in
  if h : ∃ d, BeamcCore.Verify.encode.verify.lits.decode_areas viewObjF0L = .ok (.Ok d) then
    if roBase ≤ a ∧ (a - roBase) % 8 = 0 then
      (h.choose.areas.ro.val[(a - roBase) / 8]?).map fun w => UInt64.ofNat w.val
    else none
  else none

/-- A lambda table (`ConstArea.lambda`). -/
abbrev LamTable := Nat → Nat → Nat → Nat → Option UInt64

/-- The constant area of the witness, with the lambda table `lam` (`LoadsImage.lambdas` fixes it to the
object's). The witness holds no map: no two keys are in order. -/
noncomputable def litsOf (lam : LamTable) : ConstArea :=
  { ConstArea.empty with words := litsF0LWords, lambda := lam }

/-- The constant area of `objF0L`. -/
noncomputable abbrev litsF0L : ConstArea := litsOf objF0L.lambdaCode

/-- Every word of the constant area is aligned and inside `[roBase, roBase + 2 ^ 32)`. -/
theorem litsF0L_range {lam : LamTable} {a : Nat} (h : (litsOf lam a).isSome) :
    roBase ≤ a ∧ a + 8 ≤ roBase + 2 ^ 32 ∧ a % 8 = 0 := by
  change (litsF0LWords a).isSome at h
  unfold litsF0LWords at h
  split at h
  · next hd =>
    split at h
    · next hr =>
      have len := (EncodeVerify.LitAreas.decode_areas_spec hd.choose_spec).2.1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      simp only [Option.map_eq_some_iff] at hw
      obtain ⟨x, hx, -⟩ := hw
      have lt := (List.getElem?_eq_some_iff.mp hx).1
      refine ⟨hr.1, ?_, ?_⟩
      · omega
      · have : roBase % 8 = 0 := by unfold roBase litLo; norm_num
        omega
    · simp at h
  · simp at h

theorem litsF0L_lo {lam : LamTable} {a : Nat} (h : (litsOf lam a).isSome) :
    litLo ≤ a ∧ a + 8 ≤ litHi := by
  obtain ⟨h1, h2, -⟩ := litsF0L_range h
  have e1 : roBase = litLo + 4294967296 + 816 := rfl
  have e2 : litHi = litLo + 68719476736 := rfl
  omega

/-- **`LIT-AREA-LOADED` on `objF0L`**: the constant area holds the decoded read-only area at the
linked address of `beamc_pure_literals`; the literal storage is empty (the object's literal
`.bss` size is `0`). -/
theorem litsF0L_loaded (rows : List ((Nat × Nat × Nat) × Nat)) (lam : LamTable) :
    ∀ v, (objF0LRows rows).litProg = some v → LitValue.LitAreaLoaded linkF0L v (litsOf lam) := by
  intro v hv
  have hv : v = viewObjF0L := (Option.some.inj hv).symm
  subst hv
  intro d hd
  have spec := EncodeVerify.LitAreas.decode_areas_spec hd
  refine ⟨fun _ => ⟨roBase, symAddr_pure, by unfold roBase litLo; norm_num, ?_, fun i w hw => ?_⟩,
    fun ne => (spec.2.2.2 ne rfl).elim⟩
  · have := spec.2.1
    unfold roBase litLo
    omega
  · have ex : ∃ d, BeamcCore.Verify.encode.verify.lits.decode_areas viewObjF0L = .ok (.Ok d) :=
      ⟨d, hd⟩
    have hc : ex.choose = d := by
      have e := Result.ok_injective (hd.symm.trans ex.choose_spec)
      injection e with e
      exact e.symm
    show litsF0LWords _ = _
    unfold litsF0LWords
    rw [dif_pos ex, if_pos ⟨by omega, by omega⟩, hc]
    simp [hw]

theorem litsF0L_none_of_lt {lam : LamTable} {a : Nat} (h : a + 8 ≤ litLo ∨ litHi ≤ a) :
    litsOf lam a = none := by
  cases hl : litsOf lam a with
  | none => rfl
  | some x =>
    have := litsF0L_lo (lam := lam) (a := a) (by rw [hl]; rfl)
    omega

/-! ## The boot memory: `bootWords` and the constant area -/

/-- The memory words at the entry: `bootWords` outside `[litLo, litHi)`, the constant area inside. -/
noncomputable def bootWordsL (ws hs : List (BitVec 64)) (a : Nat) : BitVec 64 :=
  if litLo ≤ a ∧ a < litHi then ((litsF0LWords a).map fun x => BitVec.ofNat 64 x.toNat).getD 0
  else bootWords ws hs a

theorem bootWordsL_out {ws hs : List (BitVec 64)} {a : Nat} (h : a < litLo ∨ litHi ≤ a) :
    bootWordsL ws hs a = bootWords ws hs a := by
  unfold bootWordsL
  rw [if_neg (by omega)]

noncomputable def bootStateL (entry : Nat) (ws hs : List (BitVec 64)) : X86St where
  pc := entry
  r := bootRegs hs
  flags := ⟨none, none, none, none, none⟩
  mem := wordMem (bootWordsL ws hs)

theorem ctxWord_bootL {World : Type} (ws hs : List (BitVec 64)) (world : World) (f : CtxField)
    (real : CtxReal abiReal f) :
    ctxWord abiReal (bootView (heapTop hs) (wordMem (bootWordsL ws hs))
      (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)) f =
      bootWords ws hs (ctxBase + abiReal.ctxOff f) := by
  obtain ⟨e, lt, al⟩ := ctx_field_toNat f real
  unfold ctxWord
  simp only [bootView, bootProc]
  rw [read64_wordMem _ _ (by rw [e]; simp only [ctxBase]; omega), e,
    bootWordsL_out (Or.inl (by simp only [abiReal, ctxBase, litLo] at lt ⊢; omega))]

theorem xWord_bootL {World : Type} (ws hs : List (BitVec 64)) (world : World) (i : Nat)
    (h256 : i < 256) :
    xWord abiReal (bootView (heapTop hs) (wordMem (bootWordsL ws hs))
      (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)) i =
      (ws[i]?).getD 0 := by
  unfold xWord
  split
  · next hi =>
    rw [ctxWord_bootL ws hs world (.xReg i) hi, bootWords_xReg ws hs i hi]
  · next hi =>
    have hb : i - abiReal.xRegs < 240 := by simp only [abiReal] at hi ⊢; omega
    have xa : xExtraAt = 4294965376 := by unfold xExtraAt stackBase; norm_num
    have e : (BitVec.ofNat 64 xExtraAt + BitVec.ofNat 64 (8 * (i - abiReal.xRegs))).toNat =
        xExtraAt + 8 * (i - abiReal.xRegs) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, xa]; omega
    unfold xExtraWord
    rw [ctxWord_bootL ws hs world .xExtra trivial, bootWords_xExtraPtr]
    show (wordMem (bootWordsL ws hs)).read64 _ = _
    rw [read64_wordMem _ _ (by rw [e, xa]; omega), e,
      bootWordsL_out (Or.inl (by rw [xa]; unfold litLo; omega)), bootWords_buf ws hs _ hb]
    congr 2
    simp only [abiReal] at hi ⊢
    omega

/-- The overflow buffer of the boot state (`XExtraSep`): as `xsep_boot`; the constant area lies
above the stack. -/
theorem xsep_bootL {World : Type} (ws hs : List (BitVec 64)) (world : World) (prog : MachEv.Prog)
    {lam : LamTable} (lits : prog.literals = litsOf lam) :
    XExtraSep abiReal prog (bootView (heapTop hs) (wordMem (bootWordsL ws hs))
      (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)) := by
  have xp := ctxWord_bootL ws hs world .xExtra trivial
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
  · simp only [bootView, bootProc, Option.orElse, lits] at hx
    have := litsF0L_lo (lam := lam) (a := a) (by rw [hx]; rfl)
    right
    show (BitVec.ofNat 64 stackBase).toNat ≤ a
    rw [BitVec.toNat_ofNat]; unfold stackBase litLo at *; omega
  · simp [bootView, bootProc] at hb

/-- The heap view of the boot state, with the constant area. -/
noncomputable def bootHeapViewL (lam : LamTable) {World : Type} (ws hs : List (BitVec 64))
    (world : World) : HeapView :=
  bootHeap Arch.x86 (litsOf lam) (bootView (heapTop hs) (wordMem (bootWordsL ws hs))
    (bootProc ws world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd))

/-- The boot heap view reads the heap words `W` from `youngBase` on. -/
theorem bootHeapViewL_words (lam : LamTable) {World : Type} (ws : List (BitVec 64)) (W : List UInt64)
    (world : World)
    (fit : W.length < 2 ^ 57) :
    WordsAt (bootHeapViewL lam ws (W.map fun w => BitVec.ofNat 64 w.toNat) world).stable youngBase W := by
  apply wordsAt_of_get
  intro j hj
  have top := heapTop_toNat (W.map fun w => BitVec.ofNat 64 w.toNat) (by simpa using fit)
  simp only [List.length_map] at top
  have lt : youngBase + 8 * j < 2 ^ 64 := by unfold youngBase; omega
  have c1 : (BitVec.ofNat 64 youngBase).toNat ≤ youngBase + 8 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold youngBase; omega)]; omega
  have c2 : youngBase + 8 * j + 8 ≤ (heapTop (W.map fun w => BitVec.ofNat 64 w.toNat)).toNat := by
    rw [top]; omega
  simp only [bootHeapViewL, bootHeap, bootView, bootProc, c1, c2, and_self, ite_true]
  rw [words_wordMem _ _ (by unfold youngBase; omega) lt,
    bootWordsL_out (Or.inr (by unfold litHi youngBase; omega))]
  have ne : ¬ (youngBase + 8 * j = ctxBase + 0x08) ∧ ¬ (youngBase + 8 * j = ctxBase + 0x10) ∧
      ¬ (ctxBase + 0x68 ≤ youngBase + 8 * j ∧
        youngBase + 8 * j < ctxBase + 0x68 + 8 * abiReal.xRegs) ∧
      ¬ (youngBase + 8 * j = spAt) := by
    simp only [youngBase, ctxBase, spAt, stackEnd, abiReal]; omega
  simp only [bootWords, if_neg ne.1, if_neg ne.2.1, if_neg ne.2.2.1, if_neg ne.2.2.2,
    if_pos (Nat.le_add_right youngBase (8 * j)),
    show (youngBase + 8 * j - youngBase) / 8 = j by omega]
  simp [List.getElem?_eq_getElem hj]

/-- **G1 at the boot state, with the constant area**, as `bootEntered`. -/
theorem bootEnteredL (lam : LamTable) {World : Type} (args : List FullVal) (ws : List (BitVec 64))
    (W : List UInt64)
    (fit : W.length < 2 ^ 57) (len : ws.length = args.length) (hmax : args.length ≤ 255)
    (repr : ∀ h : HeapView, WordsAt h.stable youngBase W →
      ∀ i (hi : i < args.length), FullRepr h (ws[i]'(len ▸ hi)) args[i])
    (process : Process World) (empty : process.mailbox.messages = []) (entry : Nat) :
    BootEnteredX86 abiReal (litsOf lam) args process
      (bootStateL entry ws (W.map fun w => BitVec.ofNat 64 w.toNat)) := by
  generalize ehs : (W.map fun w => BitVec.ofNat 64 w.toNat) = hs
  have hsl : hs.length < 2 ^ 57 := by rw [← ehs]; simpa using fit
  refine ⟨bootProc ws process.world, BitVec.ofNat 64 stackBase, BitVec.ofNat 64 stackEnd, ?_⟩
  have regs15 : (bootStateL entry ws hs).r Arch.x86.ctxReg = BitVec.ofNat 64 ctxBase := rfl
  have regs13 : (bootStateL entry ws hs).r Arch.x86.heapReg = heapTop hs := rfl
  have regs4 : (bootStateL entry ws hs).r Arch.x86.spReg = BitVec.ofNat 64 spAt := rfl
  have memEq : (bootStateL entry ws hs).mem = wordMem (bootWordsL ws hs) := rfl
  rw [regs15, regs13, regs4, memEq]
  have hl : ∀ f, CtxReal abiReal f → _ := fun f real => ctxWord_bootL ws hs process.world f real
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
  have sb : (BitVec.ofNat 64 stackBase).toNat = stackBase := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold stackBase; norm_num)
  have se : (BitVec.ofNat 64 stackEnd).toNat = stackEnd := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold stackEnd; norm_num)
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
      xsep := fun prog lits => xsep_bootL ws hs process.world prog lits
      args := ?_
      world := rfl
      mailbox := by rw [empty]; exact List.Forall₂.nil
      youngHp := by
        show (BitVec.ofNat 64 youngBase).toNat ≤ (heapTop hs).toNat
        rw [yb, top]; omega
      hpAlign := by rw [top]; unfold youngBase; omega
      fresh := fun a ha => ⟨rfl, litsF0L_none_of_lt ?_⟩
      noWrap := by rw [heapLimit, top]; unfold youngBase; omega
      offMem := fun _ _ h => by cases h
      literalsMem := fun a x h => ?_
      offSep := fun a h => ?_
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
    refine ⟨by simp, fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_range]
    rw [xWord_bootL ws hs process.world i (by omega), List.getElem?_eq_getElem (len ▸ h₂),
      Option.getD_some]
    have words := bootHeapViewL_words lam ws W process.world fit
    rw [ehs] at words
    exact repr _ words i h₂
  · -- `fresh`: the young block, the stack and `ctx` are below `litLo` or above `litHi`.
    rw [heapLimit] at ha
    simp only [bootProc] at ha
    rw [top, yb, sb, se] at ha
    rcases ha with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨f, real, -, h3⟩
    · right; unfold litHi youngBase at *; omega
    · left; unfold litLo stackEnd at *; omega
    · left
      obtain ⟨e, lt, -⟩ := ctx_field_toNat f real
      rw [e] at h3
      simp only [abiReal, ctxBase, litLo] at lt h3 ⊢
      omega
  · -- `literalsMem`: the constant area's words are in the boot memory.
    have r := litsF0L_range (lam := lam) (a := a) (by rw [h]; rfl)
    have lo := litsF0L_lo (lam := lam) (a := a) (by rw [h]; rfl)
    rw [words_wordMem _ _ r.2.2 (by unfold litHi at lo; omega)]
    unfold bootWordsL
    rw [if_pos ⟨lo.1, by omega⟩, show litsF0LWords a = some x from h]
    simp
  · -- `offSep`: the constant area is apart from the young block, the stack and `ctx`.
    simp only [bootProc, Option.orElse] at h
    have lo := litsF0L_lo (lam := lam) h
    rw [heapLimit]
    simp only [bootProc]
    rw [top, yb, sb, se]
    refine ⟨by unfold litHi at lo; omega, Or.inl (by unfold litHi youngBase at *; omega),
      Or.inr (by unfold litLo stackEnd at *; omega), fun f real => Or.inr ?_, fun h => by simp at h⟩
    obtain ⟨e, lt, -⟩ := ctx_field_toNat f real
    rw [e]
    simp only [abiReal, ctxBase, litLo] at lt lo ⊢
    omega

/-! ## The model (`LoadsImageWitness.modelF0`'s, over `objF0L` and the constant area `litsOf lam`) -/

/-- At the landing the process returns the value the return register represents in every ghost heap
of the state, as `landingReturn`, over the constant area `litsOf lam`. -/
def landingReturnL (lam : LamTable) (s : X86St) (v : FullVal) : Prop :=
  s.pc = bootRetNat ∧ s.r Arch.x86.retReg ≠ theNonValue ∧
  ∀ (ms : MachEv.State Unit), GhostSub x86View Arch.x86 abiReal (litsOf lam) ms s →
    ∀ w, ms.outcome = .returned w → s.r Arch.x86.retReg = w →
    ∀ v', FullRepr (landingView Arch.x86 (litsOf lam) ms) w v' → v' = v

/-- `landingExit` over the constant area `litsOf lam`. -/
def landingExitL (lam : LamTable) (s : X86St) (e : Exception) : Prop :=
  s.pc = bootRetNat ∧ s.r Arch.x86.retReg = theNonValue ∧
  ∀ (ms : MachEv.State Unit), GhostSub x86View Arch.x86 abiReal (litsOf lam) ms s →
    ms.outcome = .returned (s.r Arch.x86.retReg) → ms.proc.pendingExit = none →
    ((ctxWord abiReal ms .excClass ≠ 0 ∧
        ∀ cls reason, ExcHead Arch.x86 abiReal (litsOf lam) ms cls reason →
          e.cls = cls ∧ e.reason = reason) ∨
      (ctxWord abiReal ms .excClass = 0 ∧ e = exitOf landingNormal))

/-- The ABI: `abiF0`'s, the thunk entries being those of `objF0L`'s relocations. -/
def abiF0L (lam : LamTable) : EventABI X86St Unit where
  definingModule _ := 0
  bifAt _ := none
  resumeBif _ _ _ := False
  gcAt _ _ _ := False
  exitAt := landingExitL lam
  returnAt := landingReturnL lam
  otherEvent _ _ _ _ _ := False
  failStopAt s := ∃ off sym, s.pc = externPc off ∧ RelocAtX86 objF0L.relocs off sym

/-- The runtime: `runtimeF0`'s; F0L's atom table is F0's with `f0lit` for `f0`, so the well-known
atoms have the same ids. -/
noncomputable def runtimeF0L : Runtime Unit := { runtimeF0 with atomNames := objF0L.atoms }

theorem runtimeF0L_agrees : RuntimeAtomsAgree objF0L.atoms runtimeF0L where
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
theorem text_below_landingL : objF0L.text.length < bootRetNat := by decide

theorem codeQuiet_f0lit (lam : LamTable) : CodeQuiet x86View (abiF0L lam) objF0L.text.length := by
  intro s lt
  have ne : s.pc ≠ bootRetNat := by
    have := text_below_landingL
    change s.pc < _ at lt
    omega
  refine ⟨rfl, fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => ne h.1, fun _ h => ne h.1, ?_⟩
  rintro ⟨off, _, hpc, _⟩
  change s.pc < _ at lt
  have : objF0L.text.length < bootRetNat := text_below_landingL
  unfold externPc at hpc
  unfold bootRetNat at this
  omega

theorem failStopScope_f0lit (lam : LamTable) :
    FailStopScope x86View (abiF0L lam) (RelocAtX86 objF0L.relocs) :=
  fun _ h => h

theorem coherent_f0lit (lam : LamTable)
    (boot : Image → BeamcProofs.Opt.FullPassSound.ExportedCall → Process Unit →
    EventState X86St Unit → Prop) :
    (NativeModel.mk (abiF0L lam) runtimeF0L linkF0L boot).Coherent :=
  ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h _ => h.elim⟩

theorem returnLanding_f0lit (lam : LamTable) :
    ReturnLanding x86View (abiF0L lam) runtimeF0L Arch.x86 abiReal (litsOf lam) objF0L.text.length
      bootRetBV.toNat where
  killed _ _ _ := ⟨fun h => h.elim, fun h => by simp [runtimeF0L, runtimeF0] at h⟩
  outside := by rw [bootRetBV_toNat]; exact Nat.le_of_lt text_below_landingL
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
            GhostSub x86View Arch.x86 abiReal (litsOf lam) ms s ∧
              ExcHead Arch.x86 abiReal (litsOf lam) ms cls reason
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
          GhostSub x86View Arch.x86 abiReal (litsOf lam) ms s ∧
            FullRepr (landingView Arch.x86 (litsOf lam) ms) (s.r Arch.x86.retReg) v
      · obtain ⟨ms0, v0, g0, r0⟩ := ex
        refine ⟨v0, hpc, hnv, fun ms g w _ hw v' r => ?_⟩
        rw [← hw] at r
        exact repr_unique g g0 g.bins g0.bins r r0
      · exact ⟨.nil, hpc, hnv, fun ms g w _ hw v' r =>
          (ex ⟨ms, v', g, by rw [hw]; exact r⟩).elim⟩
  nonValue _ _ h := h.2.1
  repr ms _ _ h g w hw hr v' r := h.2.2 ms g w hw hr v' r
  exitSound ms _ _ h g hw hp := ⟨h.2.1, h.2.2 ms g hw hp⟩

/-! ## The boot -/

theorem bootStateL_ret (entry : Nat) (ws hs : List (BitVec 64)) :
    x86BootRet (bootStateL entry ws hs) = bootRetBV := by
  unfold x86BootRet
  change (wordMem (bootWordsL ws hs)).read64 (BitVec.ofNat 64 spAt) = _
  rw [read64_wordMem _ _ (by simp [spAt, stackEnd]),
    bootWordsL_out (Or.inl (by rw [BitVec.toNat_ofNat]; simp [spAt, stackEnd, litLo]))]
  simp [bootWords, spAt, stackEnd, ctxBase, abiReal]

/-- The state beamrt enters the x-entry `entry` with (G1), its return word `bootRetBV`. -/
def enteredF0L (lam : LamTable) (entry : Nat) (args : List FullVal)
    (process : Process Unit) (s : X86St) : Prop :=
  s.pc = entry ∧ x86BootRet s = bootRetBV ∧ (∀ v ∈ args, ValidEntryValue noFuns v) ∧
    BootEnteredX86 abiReal (litsOf lam) args process s ∧ args.length ≤ maxEntryArgs ∧
    process.mailbox.peeked = none ∧ process.mailbox.since = none

open BootArgsHeap in
noncomputable def exportBootF0L (lam : LamTable) :
    ExportBoot X86St Unit X86St.pc x86BootRet noFuns bootRetBV
    (fun _ args process s => BootEnteredX86 abiReal (litsOf lam) args process s) where
  entered := enteredF0L lam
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
    refine ⟨bootStateL entry (e.1.map fun r => BitVec.ofNat 64 r.toNat)
        (e.2.map fun w => BitVec.ofNat 64 w.toNat), rfl, bootStateL_ret _ _ _, valid, ?_, len,
        fresh⟩
    refine bootEnteredL lam args _ e.2 (by rw [hl.1]; omega) (by simp [e, hl.2, speclen]) len
      (fun h words i hi => ?_) process empty entry
    have all := encArgs_repr h lays youngBase (by unfold youngBase; omega)
      (by unfold youngBase; omega) (by omega) words
    rw [List.forall₂_iff_get] at all
    have := all.2 i (by rw [hl.2, speclen]; exact hi) hi
    simpa using this

/-- The native model of the witness, over the constant area `litsOf lam`. -/
noncomputable def modelOf (lam : LamTable) : NativeModel X86St Unit :=
  ⟨abiF0L lam, runtimeF0L, linkF0L, (exportBootF0L lam).boot⟩

/-- The native model of `objF0L`. -/
noncomputable abbrev modelF0L : NativeModel X86St Unit := modelOf objF0L.lambdaCode

theorem marks_f0lit (lam : LamTable) :
    (modelOf lam).MarksRuntime x86View (RelocAtX86 objF0L.relocs) .x86 abiReal (litsOf lam)
      objF0L.text.length bootRetBV.toNat :=
  ⟨codeQuiet_f0lit lam, returnLanding_f0lit lam, failStopScope_f0lit lam, fun _ _ _ h => False.elim h⟩

theorem text_le_externL : objF0L.text.length ≤ 2 ^ 64 := by
  have := text_below_landingL
  unfold bootRetNat at this
  omega

/-- **`THUNK-RETURN` on the witness**, as `thunkReturn_f0`: no native edge leaves a thunk entry,
`objF0L`'s reduction sites (14, 85) are text offsets, `abiF0L` has no BIF, GC or observable event,
and the instance fail-stops there. -/
theorem thunkReturn_f0lit (rows : List ((Nat × Nat × Nat) × Nat)) (lam : LamTable) :
    General.ThunkReturnAllX86 (obj := objF0LRows rows) (modelOf lam) bootRetBV (litsOf lam) := by
  intro prog tbl _ c off hrel t ms1 hpc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_,
    .inr (.inr (.inl ⟨off, _, hpc, hrel⟩)), fun h => h.elim⟩
  · exfalso
    cases edge with
    | instruction _ step => exact x86LTSR_stuck_extern text_le_externL off hpc step
    | reduction hcost _ =>
      have none : objF0L.redsSites t.pc = none := by
        rw [hpc]
        change (([(14, 1), (85, 1)] : List (Nat × Nat)).find? (fun s => s.1 == externPc off)).map (·.2)
          = none
        have h1 : ((14 : Nat) == externPc off) = false := by
          rw [beq_eq_false_iff_ne]; unfold externPc; omega
        have h2 : ((85 : Nat) == externPc off) = false := by
          rw [beq_eq_false_iff_ne]; unfold externPc; omega
        simp [List.find?, h1, h2]
      change objF0L.redsSites t.pc = _ at hcost
      rw [none] at hcost
      cases hcost
    | «bif» hbif _ _ => cases hbif
    | gc h => exact h
    | observable _ h => exact h
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1

/-! ## `LoadsImage` on `objF0L` -/

/-- `LoadsImage` on the sample's object with any local fun rows, every field at once; the constant area's
lambdas are the object's. -/
theorem loadsImage_rows (rows : List ((Nat × Nat × Nat) × Nat)) :
    General.LoadsImageX86 (obj := objF0LRows rows) (modelOf (objF0LRows rows).lambdaCode) noFuns
      bootRetBV (litsOf (objF0LRows rows).lambdaCode) :=
  { coherent := coherent_f0lit _ _
    interned := runtimeF0L_agrees
    booting := ⟨⟨exportBootF0L _, rfl⟩, by rw [bootRetBV_toNat]; exact text_below_landingL⟩
    marks := marks_f0lit _
    loads := rfl
    bifTable := linkF0L_bifTable
    thunkReturn := thunkReturn_f0lit rows _
    arrivals := Runtime.OneProcess.arrivalsOk ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    linkData := linkData_f0lit rows _ rfl
    litLoaded := litsF0L_loaded rows _
    lambdas := rfl }

/-- **`LoadsImage` holds on an object with a non-empty literal table (x86-64)**: every field at
once, `linkData` over the object's own data symbols (`objF0L_dataSyms_pure`, `objF0L_dataSyms_lit`)
and `litLoaded` over its data view. -/
theorem loadsImage_f0lit :
    General.LoadsImageX86 (obj := objF0L) modelF0L noFuns bootRetBV litsF0L :=
  loadsImage_rows []

/-- **`LoadsImage` holds on an object with a non-empty lambda table** (`objF0Lam_lambdaCode`; the
object is made up, see `objF0Lam`): every field at once, `lambdas` over that table. -/
theorem loadsImage_lam :
    General.LoadsImageX86 (obj := objF0Lam) (modelOf objF0Lam.lambdaCode) noFuns bootRetBV
      (litsOf objF0Lam.lambdaCode) :=
  loadsImage_rows _

/-- **`LINK-DATA` is not degenerate (R10)**: on the joint witness the object's data symbols include
a literal, and the link places it, and the read-only literal area, at their section's base plus
their offsets. -/
theorem linkData_nondegenerate :
    General.LoadsImageX86 (obj := objF0L) modelF0L noFuns bootRetBV litsF0L ∧
      objF0L.dataSyms "beamc_lit_2" = some (1, 818) ∧
      modelF0L.link.dataAddr "beamc_lit_2" = some (modelF0L.link.dataBase 1 + BitVec.ofNat 64 818) ∧
      objF0L.dataSyms "beamc_pure_literals" = some (1, 816) ∧
      modelF0L.link.dataAddr "beamc_pure_literals" =
        some (modelF0L.link.dataBase 1 + BitVec.ofNat 64 816) :=
  ⟨loadsImage_f0lit, objF0L_dataSyms_lit, loadsImage_f0lit.linkData _ _ objF0L_dataSyms_lit,
    objF0L_dataSyms_pure, loadsImage_f0lit.linkData _ _ objF0L_dataSyms_pure⟩

/-- The F0L sample's `f/0` export boots with no arguments (its x-entry 358). -/
theorem f0lit_boots : ∃ native, modelF0L.boot objF0L ⟨31, 32, []⟩ process0 native :=
  (exportBootF0L objF0L.lambdaCode).boot_nonempty (img := objF0L) (call := ⟨31, 32, []⟩) (entry := 358)
    (BootArgs.of_immediate (by decide) (fun _ m => (List.not_mem_nil m).elim) rfl rfl rfl) (by decide)

end BeamcProofs.Top.LinkDataWitness
