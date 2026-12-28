import BeamcProofs.Top.CutLocalEnd
import BeamcProofs.Top.MakeFunObject

/-!
# A real `--cut-switch` lambda start (`BOOT-CLOSURE` item 1, x86-64)

`CutLocalEnd.localBoot_lam` witnesses `LocalBoot` on the made-up lambda row of `LinkDataWitness.objF0Lam`.
This file witnesses `LocalBoot` on **`MakeFunObject.objMk`**, the object the production driver writes for
`crates/beamc-driver/tests/fixtures/closure.erl` with `--certified --cut-switch`:

```erlang
-module(closure).
-export([make/1]).
make(X) -> fun(_) -> X end.
```

Its lambda row `(31, 0)` (one argument, one capture, x-entry `445`) is the compiler's (`MakeFunObject.lambdaCode_mk`).

* `exportBootMk`: `ExportBoot` for `objMk` and its constant area `litsMk` (`litsMk.words = noLiterals.words`,
  `litsMk.lambda = objMk.lambdaCode`), reusing `LoadsImageWitness.bootState`, `bootProc`, `bootWords`,
  `ctxWord_boot`, and `xsep_boot`.
* `localBoot_mk`: `LocalBoot exportBootMk 31 0 1 1 [.int 7, .int 42] process0 native` is inhabited.
* `closure_boot_mk`: bundles `localBoot_mk` with the object's own lambda, FunT index, and function-table rows.

## What it does not show

* It witnesses `LocalBoot` (item 1 of `BOOT-CLOSURE`) on a real compiled `--cut-switch` object, not that the process
  was spawned by `spawn/1` or `spawn/3` (`R-RT-SPAWN`, item 3) or that `LocalStartsRefine` is a conjunct of the
  headlines (item 2).
* The object's `funs` field (`objMk.funs`) is `noFuns` (`fun _ _ => none`), as `Image.ofCompiled` leaves it; the
  two sample arguments `[.int 7, .int 42]` are small-integer immediates, so they require no closure signature.
-/

namespace BeamcProofs.Top.MakeFunLocalBoot

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered BeamcProofs.Sim.EndToEnd
open BeamcProofs.Top.CutLocalEnd (BootX86 LocalBoot)
open BeamcProofs.Top.LoadsImageWitness
  (bootRetBV noLiterals noFuns bootState bootState_ret bootProc bootWords ctxWord_boot
   bootWords_stackLimit bootWords_heapLimit heapTop heapTop_toNat xsep_boot xWord_boot
   ctx_field_toNat bootHeapView_words ctxBase youngBase stackBase stackEnd spAt limitAt process0
   wordMem)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.MakeFunObject (objMk litsMk objMk_funcs lambdaCode_mk funIndexOf_mk)

/-- `litsMk` has the same constant words as `noLiterals`; only its lambda table differs. -/
theorem litsMk_words : litsMk.words = noLiterals.words := rfl

/-- `objMk.funs` is `noFuns`, as `Image.ofCompiled` leaves it. -/
theorem objMk_funs : objMk.funs = noFuns := rfl

/-- `BootEnteredX86` for `litsMk` (same proof as `LoadsImageWitness.bootEntered`, since `litsMk` differs from
`noLiterals` only in its `lambda` table, and `xsep_boot` / `encArgs_repr` are parametric in `literals`). -/
theorem bootEnteredMk {World : Type} (args : List FullVal) (ws : List (BitVec 64)) (W : List UInt64)
    (fit : W.length < 2 ^ 57) (len : ws.length = args.length) (hmax : args.length ≤ 255)
    (repr : ∀ h : HeapView, WordsAt h.stable youngBase W →
      ∀ i (hi : i < args.length), FullRepr h (ws[i]'(len ▸ hi)) args[i])
    (process : Process World) (empty : process.mailbox.messages = []) (entry : Nat) :
    BootEnteredX86 abiReal litsMk args process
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
      xsep := fun prog lits => by
        have hx := xsep_boot ws hs process.world { prog with literals := noLiterals } rfl
        dsimp only [XExtraSep] at hx ⊢
        rwa [lits, litsMk_words]
      args := ?_
      world := rfl
      mailbox := by rw [empty]; exact List.Forall₂.nil
      youngHp := by
        show (BitVec.ofNat 64 youngBase).toNat ≤ (heapTop hs).toNat
        rw [yb, top]; omega
      hpAlign := by rw [top]; unfold youngBase; omega
      fresh := fun _ _ => ⟨rfl, rfl⟩
      offMem := fun _ _ h => by cases h
      literalsMem := fun _ _ h => by cases h
      offSep := fun _ h => by simp [bootProc, litsMk, noLiterals, ConstArea.empty] at h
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
    rw [xWord_boot ws hs process.world i (by omega), List.getElem?_eq_getElem (len ▸ h₂), Option.getD_some]
    have words := bootHeapView_words ws W process.world fit
    rw [ehs] at words
    exact repr (bootHeap Arch.x86 litsMk (bootView (heapTop hs) (wordMem (bootWords ws hs))
      (bootProc ws process.world) (BitVec.ofNat 64 stackBase) (BitVec.ofNat 64 stackEnd)))
      words i h₂

/-- Small integer `n` (within fixnum bounds) is an immediate value. -/
theorem immediate_small (n : Int) (hfix : IsFixnum n) :
    ImmediateValue (.int n) :=
  ⟨BitVec.ofNat 64 (encodeSmall n).toNat, fun _ => .legacy ⟨.int n, by
    rw [wordU_ofNat_toNat]; exact .small hfix, rfl⟩ rfl⟩

/-- The entry state beamrt enters an x-entry of `objMk` with (G1), its return word `bootRetBV`. -/
def enteredMk {World : Type} (entry : Nat) (args : List FullVal) (process : Process World)
    (s : X86St) : Prop :=
  s.pc = entry ∧ x86BootRet s = bootRetBV ∧ (∀ v ∈ args, ValidEntryValue objMk.funs v) ∧
    BootEnteredX86 abiReal litsMk args process s ∧ args.length ≤ maxEntryArgs ∧
    process.mailbox.peeked = none ∧ process.mailbox.since = none

/-- `BootArgs` covering the two immediate arguments `[.int 7, .int 42]` on an empty mailbox. -/
theorem bootArgs_mk : BootArgs objMk.funs [.int 7, .int 42] process0 :=
  BootArgs.of_immediate (by decide) (fun v mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.int 7, immediate_small 7 (by unfold IsFixnum; decide), fun _ => nofun⟩
    · exact ⟨.int 42, immediate_small 42 (by unfold IsFixnum; decide), fun _ => nofun⟩)
    rfl rfl rfl

/-- `ExportBoot` for `objMk` and its constant area `litsMk`. -/
def exportBootMk : BootX86 Unit objMk bootRetBV litsMk where
  entered := enteredMk
  entered_pc h := h.1
  entered_ret h := h.2.1
  entered_valid h := h.2.2.1
  entered_isa h := h.2.2.2.1
  entered_args h := h.2.2.2.2.1
  entered_fresh h := h.2.2.2.2.2
  nonempty entry args process covered := by
    obtain ⟨len, valid, ⟨sizes, fits, total⟩, empty, fresh⟩ := covered
    obtain ⟨specs, lays, sz⟩ := BootArgsHeap.specs_of_fits fits
    have hl := BootArgsHeap.encArgs_length specs youngBase
    have sum : (specs.map BootArgsHeap.ArgSpec.size).sum ≤ BeamcProofs.Top.maxBootArgWords := by
      rw [sz]; exact total
    unfold BeamcProofs.Top.maxBootArgWords at sum
    have speclen : specs.length = args.length := lays.length_eq
    let e := BootArgsHeap.encArgs specs youngBase
    refine ⟨bootState entry (e.1.map fun r => BitVec.ofNat 64 r.toNat)
      (e.2.map fun w => BitVec.ofNat 64 w.toNat), rfl, bootState_ret _ _ _, valid, ?_, len, fresh⟩
    refine bootEnteredMk args _ e.2 (by rw [hl.1]; omega) (by simp [e, hl.2, speclen]) len
      (fun h words i hi => ?_) process empty entry
    have all := BootArgsHeap.encArgs_repr h lays youngBase (by unfold youngBase; omega)
      (by unfold youngBase; omega) (by omega) words
    rw [List.forall₂_iff_get] at all
    have := all.2 i (by rw [hl.2, speclen]; exact hi) hi
    simpa using this

/-- **`LocalBoot` is inhabited on the real compiled `--cut-switch` lambda object `objMk`** (`closure.beam`,
module atom `31`, FunT index `0`, arity `1`, captures `1`, argument `7`, captured value `42`). -/
theorem localBoot_mk :
    ∃ native, LocalBoot (obj := objMk) (literals := litsMk)
      exportBootMk 31 0 1 1 [.int 7, .int 42] process0 native :=
  LocalBoot.nonempty (obj := objMk) exportBootMk lambdaCode_mk rfl bootArgs_mk

/-- Combined witness tying `localBoot_mk` to `objMk`'s own compiler-generated lambda, FunT index, and function-table
rows (`BOOT-CLOSURE` item 1). -/
theorem closure_boot_mk :
    objMk.lambdaCode 31 0 1 1 = some 445 ∧
    objMk.funIndexOf 3 = some 0 ∧
    objMk.funcs[3]? = some (445, 31, 2) ∧
    ∃ native, LocalBoot (obj := objMk) (literals := litsMk)
      exportBootMk 31 0 1 1 [.int 7, .int 42] process0 native :=
  ⟨lambdaCode_mk, funIndexOf_mk, by rw [objMk_funcs]; rfl, localBoot_mk⟩

end BeamcProofs.Top.MakeFunLocalBoot
