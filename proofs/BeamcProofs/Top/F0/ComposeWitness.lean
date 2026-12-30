import BeamcProofs.Top.ProgOfImageF0
import BeamcProofs.Top.MachSimRunLC
import BeamcProofs.Top.ThunkReturnLive
import BeamcProofs.Sim.F0.Witness
import BeamcProofs.Top.F0.LinksWitness
import BeamcProofs.Top.F0.EncodedRows
import BeamcProofs.Sim.BeamToSsa.LiftExportShadowed

/-!
# R10 (i) on objF0: the second hop's premises are inhabited (G4-try)

The headline's `compose_all` reads, for an instance of the run, `MachSimAtBoot i (GuardLC …)`:
from a booted call whose lowered entry the lowered program is safe from, a `MachBoot` state and a
hop whose related states satisfy `GuardLC`. This file instantiates its premises on the F0 run
(`stF0`, `objF0`) in the kernel, without `CertifiedRun` (G0a: not instantiable in the kernel):

* **the instance** `iF0` (`progR`: F0's program as `objF0` describes it, `ProgOfImageF0.progF0`,
  with the x86-64 constants): `InstanceOf .LinuxX86_64 stF0 imgF0 iF0` (`instanceOf_f0`) and
  `ProgOfImage … objF0 …` (`progOfImage_r`), `entryRet = bootRetBV`;
* **the model** `modelLive` (`ThunkReturnLive`): `LoadsImageX86` on `objF0` (`loadsImage_live`),
  its runtime really running `apply_mfa_packed` and the yield;
* **the call** `module_info/0` (`callMI`, x-entry 347): booted under `modelLive`, its lowered
  entry in the lowered program of `modelLive`'s linkage (`loweredLive`), which is safe from there
  (`safeLive`);
* **the boot state** `sR`: a `MachBoot iF0 stF0 callMI processMI sR` state of the export's function
  (not tied to the native state `modelLive` boots at; that is the first hop's relation);
* `DriverAgrees objF0 imgF0` and the boot landing's absence from the object's rows.

The hop from `sR`, `GuardLC` on every related state: `ComposeHop.compose_hop_f0` (R10 (ii)).

**`Coherent` is vacuous here, and must be** (`loadsImage_live.coherent`): its three premises are
`otherEvent` edges (`evSend` / `evRecv` / `evApply` · `evFunCall`). `CodeQuiet` forbids them in the
text and `ReturnLanding` at the landing; control leaves the text only at relocated thunk entries,
which on a certified object are `Yield` / `Raise` / `ApplyMfaPacked` (CERT-RT-RELOCS), whose rows'
traces (`[evYield]`, `[]`, the BIF's `evBif`) THUNK-RETURN's erased-trace equality matches with no
observable event. So on the current certified fragment no reachable state has an `otherEvent`
edge; the premises become inhabited with the receive / send and dynamic-call packages.
-/

namespace BeamcProofs.Top.F0.ComposeWitness

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (objF0 imgF0 stF0)
open BeamcProofs.Top.ProgOfImageF0 (progF0 tblF0 progOfImage_f0)
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)

set_option maxRecDepth 100000

/-! ## The instance -/

/-- The x86-64 constants of every function (the target-fixed part, `targetConsts`). -/
def x86C : MachConsts where
  div := some ⟨10, 11, true⟩
  fneg := some ⟨some 47⟩
  logicFlags := true
  shiftFlags := true

/-- F0's program as `objF0` describes it, with the x86-64 constants. -/
def progR : Prog := { progF0 with consts := fun _ => x86C }

/-- The instance of the F0 run. -/
def iF0 : MachEvInst where
  arch := Arch.x86
  abi := F0.AbiWitness.abiReal
  prog := progR
  thunkOf := reservedThunk
  unpack := unpackMfa
  exportOf m f a := (imgF0.entries m f a).map (BitVec.ofNat 64)

/-- `ProgOfImage` reads nothing of the constants: `progR` is `progOfImage_f0`'s program. -/
theorem progOfImage_r (W : Type) :
    ProgOfImage Arch.x86 objF0 noLiterals bootRetBV progR (tblF0 W) :=
  let h := progOfImage_f0 W
  ⟨h.table, h.stackRoots, h.frameSize, h.csrMask, h.walked, h.safepoint, h.atomName, h.atomCount, h.bifFirst, h.literals,
    h.entryRet,
    h.funcCount, h.funcAt, h.modAtom, h.funIndexAt, h.primOf, h.bifOfKey, h.xret⟩

/-- The two copies of the call's safepoint agree (`WitnessStF0`'s has no `CallInd` case: the
narrow build makes no indirect call). -/
theorem stackRoots_small : ∀ g, g < 3 → ∀ k, k < 26 →
    machStackRoots Arch.x86.csrs stF0.mach g k = Sim.F0.WitnessStF0.stackRootsS g k := by
  decide

theorem stackRoots_eq (g k : Nat) :
    machStackRoots Arch.x86.csrs stF0.mach g k = Sim.F0.WitnessStF0.stackRootsS g k := by
  by_cases hg : g < 3
  · by_cases hk : k < 26
    · exact stackRoots_small g hg k hk
    · have hb : ∀ g (hg : g < stF0.mach.functions.val.length),
          (stF0.mach.functions.val[g]).ops.val.length < 26 := by decide
      unfold machStackRoots Sim.F0.WitnessStF0.stackRootsS
      cases hf : stF0.mach.functions.val[g]? with
      | none => simp [hf]
      | some f =>
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hf
        have hl := hb g hlt
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h1 : (stF0.mach.functions.val[g]).ops.val[k']? = none := List.getElem?_eq_none (by omega)
        simp [callSafepoint, Sim.F0.WitnessStF0.callSafepoint, h1]
  · have h1 : stF0.mach.functions.val[g]? = none := List.getElem?_eq_none (by
      have : stF0.mach.functions.val.length = 3 := by decide
      omega)
    simp [machStackRoots, Sim.F0.WitnessStF0.stackRootsS, h1]

theorem atoms_eq : objF0.atoms = stF0.mach.atom_table.val := by decide

theorem funcs_len3 : stF0.mach.functions.val.length = 3 := by decide

theorem funcAt_r : ∀ w g, progR.funcAt w = some g → g < 3 ∧
    w = BitVec.ofNat 64 (((objF0.funcs[g]?).map (·.1)).getD 0) := by
  intro w g h
  change objF0.funcs.findIdx? (fun f => f.1 == w.toNat) = some g at h
  have hlt : g < objF0.funcs.length := by
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact hlt
  have hlen : objF0.funcs.length = 3 := by decide
  refine ⟨by omega, ?_⟩
  obtain ⟨hlt', hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have e : (objF0.funcs[g]).1 = w.toNat := by simpa using hget
  rw [List.getElem?_eq_getElem hlt', Option.map_some, Option.getD_some, e, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- **The instance of the F0 run** (`InstanceOf`), read off `stF0` / `imgF0` / `objF0`. -/
theorem instanceOf_f0 : InstanceOf .LinuxX86_64 stF0 imgF0 iF0 where
  arch := rfl
  abi := rfl
  thunkOf := rfl
  unpack := rfl
  exportOf _ _ _ := rfl
  funcs := rfl
  frameSize _ := rfl
  savedCsrMask _ := rfl
  modAtom _ := rfl
  atomName n := by
    show objF0.atoms.getD n "" = _
    rw [atoms_eq]
  atomCount := by
    show objF0.atoms.length = _
    rw [atoms_eq]
  bifFirst := by
    show BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objF0.atoms = _
    rw [atoms_eq]
  bifOfKey := by
    show directBifKey objF0 = _
    funext k; unfold directBifKey; rw [atoms_eq]
  stackRoots g k := (stackRoots_eq g k).symm
  denseTables g d := by
    have none : ∀ g (hg : g < stF0.mach.functions.val.length),
        (stF0.mach.functions.val[g]).jump_tables.val.isEmpty = true := by decide
    exact (machDenseTables_none (fun g hg => List.isEmpty_iff.mp (none g hg)) g d).symm
  consts _ := ⟨rfl, rfl, rfl, rfl⟩
  xretNotEntry := by decide
  xretNe := by decide
  entryAddr := by
    refine ⟨fun g => BitVec.ofNat 64 (((objF0.funcs[g]?).map (·.1)).getD 0), fun g hg => ?_,
      fun w g h => ?_⟩
    · have hg' : g < objF0.funcs.length := by
        have : objF0.funcs.length = 3 := by decide
        rw [funcs_len3] at hg; omega
      exact ProgOfImageF0.funcAt_f0 g hg'
    · obtain ⟨hg, hw⟩ := funcAt_r w g h
      exact ⟨by rw [funcs_len3]; exact hg, hw⟩
  exportEntry m f a w h := by
    change (imgF0.entries m f a).map (BitVec.ofNat 64) = some w at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    change ((CompiledData.tablesF0.exports.getD []).find?
      (fun e => e.1 == m && e.2.1 == f && e.2.2.1 == a)).bind
        (fun e => if e.2.2.2 = 0 then none else some e.2.2.2) = some e at he
    obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp he
    have hm := List.mem_of_find?_eq_some hx
    have hxs : CompiledData.tablesF0.exports.getD [] =
        [(31, 32, 0, 342), (31, 33, 0, 347), (31, 33, 1, 352)] := rfl
    rw [hxs] at hm
    split_ifs at hb
    cases hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  frameFits := Sim.F0.WitnessStF0.frameFitsS (er := bootRetBV) (lits := noLiterals)


/-! ## The boot state of `module_info/0` (function 1) -/

open BeamcProofs.Sim.F0.Witness (sp0 ctx0 young0 lim0 xe0)
open BeamcProofs.Sim.F0 (apart_of_sep read64_write64_apart)

/-- The boot memory: the boot frame's return word `bootRetBV` at `rsp`, `ctx.heap_limit` and
`ctx.stack_limit` (as `Witness.mem0`, the return word the landing's). -/
def memR : Memory :=
  ((Memory.write64 (Memory.write64 (fun _ => 0) (ctx0 + BitVec.ofNat 64 232) xe0) sp0
    bootRetBV).write64 (ctx0 + BitVec.ofNat 64 16) lim0).write64
    (ctx0 + BitVec.ofNat 64 8) young0

def regsR (r : Nat) : BitVec 64 :=
  if r = 4 then sp0 else if r = 15 then ctx0 else if r = 13 then young0 else 0

/-- `Witness.proc0` over `modelLive`'s worlds: no exit has been fetched (`false`). -/
def procB : Proc Bool where
  ctxAddr := ctx0
  youngLo := young0
  off _ := none
  bins _ := none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := false

/-- The `MachEv` boot state of `module_info/0` (function 1 of the run). -/
def sR : MachEv.State Bool where
  m := { pc := 0, regs := regsR, flags := none, mem := memR, env := progR.consts 1 }
  func := 1
  frames := []
  outcome := .running
  stackTop := sp0 + 8
  stackLo := 0x100000000
  entered := false
  proc := procB

theorem readR_hl : memR.read64 (ctx0 + BitVec.ofNat 64 8) = young0 :=
  Memory.read64_write64_same _ _ _

theorem readR_lim : memR.read64 (ctx0 + BitVec.ofNat 64 16) = lim0 := by
  unfold memR
  rw [read64_write64_apart _ (ctx0 + BitVec.ofNat 64 16) (ctx0 + BitVec.ofNat 64 8) _
    (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

theorem readR_ra : memR.read64 sp0 = bootRetBV := by
  unfold memR
  rw [read64_write64_apart _ sp0 (ctx0 + BitVec.ofNat 64 8) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    read64_write64_apart _ sp0 (ctx0 + BitVec.ofNat 64 16) _
      (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

theorem sepR : Separated Arch.x86 F0.AbiWitness.abiReal sR := by
  refine ⟨?_, ?_, ?_, by show young0.toNat ≤ (regsR 13).toNat; decide, ?_, fun _ _ _ => rfl⟩
  rotate_right
  · show (memR.read64 (ctx0 + BitVec.ofNat 64 8)).toNat + 2 ^ 31 ≤ 2 ^ 64
    rw [readR_hl]; decide
  · show (regsR 13).toNat ≤ (memR.read64 (ctx0 + BitVec.ofNat 64 8)).toNat
    rw [readR_hl]; decide
  · left; decide
  · intro f hf
    have hle : F0.AbiWitness.abiReal.ctxOff f ≤ 232 := BeamcProofs.Sim.F0.Witness.off_le hf
    show (ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
      ((ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat + 8 ≤ young0.toNat ∨
        (memR.read64 (ctx0 + BitVec.ofNat 64 8)).toNat ≤
          (ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat) ∧
      ((ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat + 8 ≤
          (0x100000000 : BitVec 64).toNat ∨
        (sp0 + 8).toNat ≤ (ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat)
    have e : (ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat =
        0x10000000000 + F0.AbiWitness.abiReal.ctxOff f := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show F0.AbiWitness.abiReal.ctxOff f < 2 ^ 64 by omega),
        show ctx0.toNat = 0x10000000000 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    have : young0.toNat = 0x20000000000 := by decide
    have : (sp0 + 8).toNat = 4296015872 := by decide
    omega

theorem readR_xe : memR.read64 (ctx0 + BitVec.ofNat 64 232) = xe0 := by
  unfold memR
  rw [read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) (ctx0 + BitVec.ofNat 64 8) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) (ctx0 + BitVec.ofNat 64 16) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) sp0 _
      (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

/-- The overflow buffer sits right below `stackLo`, apart from the young generation and `ctx`
(as `Witness.xsep0`). -/
theorem xsepR : XExtraSep F0.AbiWitness.abiReal progR sR := by
  refine ⟨?_, .inl (by decide), ?_, fun _ _ h => by
    simp [sR, procB, show ∀ a, progR.literals a = none from fun _ => rfl] at h,
    fun _ _ h => by simp [sR, procB] at h⟩
  · show (memR.read64 (ctx0 + BitVec.ofNat 64 232)).toNat + 8 * (256 - 16) =
      (0x100000000 : BitVec 64).toNat
    rw [readR_xe]; decide
  · intro f hf
    right
    have hle : F0.AbiWitness.abiReal.ctxOff f ≤ 232 := BeamcProofs.Sim.F0.Witness.off_le hf
    show (0x100000000 : BitVec 64).toNat ≤
      (ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat
    have e : (ctx0 + BitVec.ofNat 64 (F0.AbiWitness.abiReal.ctxOff f)).toNat =
        0x10000000000 + F0.AbiWitness.abiReal.ctxOff f := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show F0.AbiWitness.abiReal.ctxOff f < 2 ^ 64 by omega),
        show ctx0.toNat = 0x10000000000 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    have : (0x100000000 : BitVec 64).toNat = 0x100000000 := by decide
    omega

theorem offR : OffInMem progR sR ∧ OffSeparated F0.AbiWitness.abiReal progR sR :=
  have hl : ∀ a, progR.literals a = none := fun _ => rfl
  ⟨fun _ _ h => by simp [sR, procB, hl] at h, fun _ h => by simp [sR, procB, hl] at h⟩

theorem binsR : BinsInMem sR ∧ BinsSeparated F0.AbiWitness.abiReal sR :=
  ⟨fun _ _ h => by simp [sR, procB] at h, fun _ _ h => by simp [sR, procB] at h⟩

/-- **`MachEv.Init`** of `module_info/0` at `sR`. -/
theorem initR : Init Arch.x86 F0.AbiWitness.abiReal progR 1 sR := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    ?_, ?_, sepR, offR.1, offR.2, binsR.1, binsR.2, xsepR⟩
  · show memR.read64 sp0 = bootRetBV
    exact readR_ra
  · show 0x100000000 + 18544 + 16 ≤ (memR.read64 (ctx0 + BitVec.ofNat 64 16)).toNat
    rw [readR_lim]; decide
  · show (memR.read64 (ctx0 + BitVec.ofNat 64 16)).toNat ≤ sp0.toNat
    rw [readR_lim]; decide

/-- The call: `f0:module_info()` (module 31, function 33, no argument). -/
def callMI : BeamcProofs.Opt.FullPassSound.ExportedCall := ⟨31, 33, []⟩

/-- The booted process: an empty mailbox, in the world where no exit has been fetched. -/
abbrev processMI : Process Bool := ⟨⟨0, 0, 0, 0⟩, 0, #[], {}, false⟩

/-- **`MachBoot`** of `module_info/0`: `Init` at the function the export names, no argument, the
empty mailbox. -/
theorem machBoot_r : MachBoot iF0 stF0 callMI processMI sR where
  init := ⟨1, by decide, initR⟩
  argsRepr _ _ h := by simp [callMI] at h
  world := rfl
  mailbox := by
    show List.Forall₂ _ [] ((processMI.mailbox.messages).map (·.value))
    exact List.Forall₂.nil
  pid := rfl
  mbox := rfl
  heapAlign := by
    show young0.toNat % 8 = 0
    decide


/-! ## The lowered program of `modelLive`'s linkage, safe from `module_info/0` -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink)
open BeamcProofs.Sim.F0.Witness (code0)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot)
open BeamcProofs.Sim.F0 (step_reds execEdge_spec jump_spec step_move step_tail_bif)
open BeamcProofs.Top.LoadsImageWitness (linkF0 linkF0_bifTable)

/-- The external exports only fill the names the program does not export itself. -/
theorem programExt_external {p : BeamcCore.Opt.ssa.SsaProgram} {e e' : Exports}
    {c : FullSsa.Program} (h : programExt (funIndex := funIndex) p e = some c) :
    programExt (funIndex := funIndex) p e' = some { c with exports := fun m n a =>
      match (programLink (funIndex := funIndex) p).exportId m n a with
      | some _ => c.exports m n a
      | none => e' m n a } := by
  unfold programExt at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨code, hcode, rfl⟩ := h
  simp only [Option.bind_eq_bind, hcode, Option.bind_some, Option.pure_def, Option.some.injEq]
  congr 1
  funext m n a
  split <;> simp_all

/-- The lowered program of the F0 run under `modelLive`'s linkage (`linkF0`). -/
noncomputable def loweredLive : FullSsa.Program :=
  { code0 with exports := fun m n a =>
      match (programLink (funIndex := none) (lowOf stF0)).exportId m n a with
      | some _ => code0.exports m n a
      | none => BeamcProofs.Top.linkExternal linkF0 m n a }

theorem loweredLive_eq :
    programExt (funIndex := none) (lowOf stF0) (BeamcProofs.Top.linkExternal linkF0) = some loweredLive :=
  programExt_external BeamcProofs.Top.F0.LinksWitness.f0_lowLinks

private theorem deref_erlang :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "erlang" = .ok (toStr "erlang") := by
  have l1 : (toStr "erlang").val = beamc_core.utf8Bytes "erlang" := by
    decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "erlang").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

private theorem deref_gmi :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "get_module_info" =
      .ok (toStr "get_module_info") := by
  have l1 : (toStr "get_module_info").val = beamc_core.utf8Bytes "get_module_info" := by
    decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "get_module_info").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

/-- `erlang:get_module_info/1` is a builtin of `linkF0` (BIF first, not `apply`). -/
theorem gmi_builtin : linkF0.builtin 25 34 1 = true := by
  refine (linkF0_bifTable 25 34 1).mpr ⟨⟨toStr "erlang", toStr "get_module_info", 1#u32,
    ⟨"erlang", "get_module_info", rfl, by decide, by decide, deref_erlang, deref_gmi⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "get_module_info", 1#u32,
        ⟨"erlang", "get_module_info", rfl, by decide, by decide, deref_erlang, deref_gmi⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

/-- `erlang` is no module of the program: its exports are the external ones. -/
theorem gmiBuiltin : loweredLive.exports 25 34 1 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 34 1 with
    | some _ => code0.exports 25 34 1
    | none => BeamcProofs.Top.linkExternal linkF0 25 34 1) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 34 1 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, gmi_builtin]

/-- `erlang:get_module_info/2` is a builtin of `linkF0`. -/
theorem gmi_builtin2 : linkF0.builtin 25 34 2 = true := by
  refine (linkF0_bifTable 25 34 2).mpr ⟨⟨toStr "erlang", toStr "get_module_info", 2#u32,
    ⟨"erlang", "get_module_info", rfl, by decide, by decide, deref_erlang, deref_gmi⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "get_module_info", 2#u32,
        ⟨"erlang", "get_module_info", rfl, by decide, by decide, deref_erlang, deref_gmi⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

theorem gmiBuiltin2 : loweredLive.exports 25 34 2 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 34 2 with
    | some _ => code0.exports 25 34 2
    | none => BeamcProofs.Top.linkExternal linkF0 25 34 2) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 34 2 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, gmi_builtin2]

private theorem deref_exit :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "exit" = .ok (toStr "exit") := by
  have l1 : (toStr "exit").val = beamc_core.utf8Bytes "exit" := by
    decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "exit").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

/-- `erlang:exit/1` is a builtin of `linkF0` (the program's table has the atom `exit`, 21). -/
theorem exit_builtin : linkF0.builtin 25 21 1 = true := by
  refine (linkF0_bifTable 25 21 1).mpr ⟨⟨toStr "erlang", toStr "exit", 1#u32,
    ⟨"erlang", "exit", rfl, by decide, by decide, deref_erlang, deref_exit⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "exit", 1#u32,
        ⟨"erlang", "exit", rfl, by decide, by decide, deref_erlang, deref_exit⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

theorem exitBuiltin : loweredLive.exports 25 21 1 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 21 1 with
    | some _ => code0.exports 25 21 1
    | none => BeamcProofs.Top.linkExternal linkF0 25 21 1) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 21 1 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, exit_builtin]

private theorem deref_error :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "error" = .ok (toStr "error") := by
  have l1 : (toStr "error").val = beamc_core.utf8Bytes "error" := by
    decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "error").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

/-- `erlang:error/1` is a builtin of `linkF0` (the program's table has the atom `error`, 3). -/
theorem error_builtin1 : linkF0.builtin 25 3 1 = true := by
  refine (linkF0_bifTable 25 3 1).mpr ⟨⟨toStr "erlang", toStr "error", 1#u32,
    ⟨"erlang", "error", rfl, by decide, by decide, deref_erlang, deref_error⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "error", 1#u32,
        ⟨"erlang", "error", rfl, by decide, by decide, deref_erlang, deref_error⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

theorem errorBuiltin1 : loweredLive.exports 25 3 1 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 3 1 with
    | some _ => code0.exports 25 3 1
    | none => BeamcProofs.Top.linkExternal linkF0 25 3 1) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 3 1 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, error_builtin1]

/-- `erlang:error/2` is a builtin of `linkF0` (the program's table has the atom `error`, 3). -/
theorem error_builtin2 : linkF0.builtin 25 3 2 = true := by
  refine (linkF0_bifTable 25 3 2).mpr ⟨⟨toStr "erlang", toStr "error", 2#u32,
    ⟨"erlang", "error", rfl, by decide, by decide, deref_erlang, deref_error⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "error", 2#u32,
        ⟨"erlang", "error", rfl, by decide, by decide, deref_erlang, deref_error⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

theorem errorBuiltin2 : loweredLive.exports 25 3 2 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 3 2 with
    | some _ => code0.exports 25 3 2
    | none => BeamcProofs.Top.linkExternal linkF0 25 3 2) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 3 2 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, error_builtin2]

/-- `erlang:error/3` is a builtin of `linkF0` (the program's table has the atom `error`, 3). -/
theorem error_builtin3 : linkF0.builtin 25 3 3 = true := by
  refine (linkF0_bifTable 25 3 3).mpr ⟨⟨toStr "erlang", toStr "error", 3#u32,
    ⟨"erlang", "error", rfl, by decide, by decide, deref_erlang, deref_error⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "error", 3#u32,
        ⟨"erlang", "error", rfl, by decide, by decide, deref_erlang, deref_error⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

theorem errorBuiltin3 : loweredLive.exports 25 3 3 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 3 3 with
    | some _ => code0.exports 25 3 3
    | none => BeamcProofs.Top.linkExternal linkF0 25 3 3) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 3 3 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, error_builtin3]

private theorem deref_throw :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "throw" = .ok (toStr "throw") := by
  have l1 : (toStr "throw").val = beamc_core.utf8Bytes "throw" := by
    decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "throw").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

/-- `erlang:throw/1` is a builtin of `linkF0` (the program's table has the atom `throw`, 22). -/
theorem throw_builtin : linkF0.builtin 25 22 1 = true := by
  refine (linkF0_bifTable 25 22 1).mpr ⟨⟨toStr "erlang", toStr "throw", 1#u32,
    ⟨"erlang", "throw", rfl, by decide, by decide, deref_erlang, deref_throw⟩,
    .inl (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩, ?_, ?_⟩
  · rintro ⟨-, hf, -⟩
    revert hf; decide
  · exact BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.not_bootFirstN_of_shadowedN
      ⟨toStr "erlang", toStr "throw", 1#u32,
        ⟨"erlang", "throw", rfl, by decide, by decide, deref_erlang, deref_throw⟩,
        BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
          (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))⟩

theorem throwBuiltin : loweredLive.exports 25 22 1 = .builtin := by
  show (match (programLink (funIndex := none) (lowOf stF0)).exportId 25 22 1 with
    | some _ => code0.exports 25 22 1
    | none => BeamcProofs.Top.linkExternal linkF0 25 22 1) = _
  have hn : (programLink (funIndex := none) (lowOf stF0)).exportId 25 22 1 = none := by decide
  rw [hn]
  simp [BeamcProofs.Top.linkExternal, throw_builtin]

open FullSsa in
theorem safeLive (runtime : Runtime Bool) :
    SafeFrom (FullSsa.step runtime loweredLive) (State.initial ⟨31, 4⟩ processMI []) := by
  set t0 : FullMachine.State Bool := State.initial ⟨31, 4⟩ processMI [] with ht0
  obtain ⟨tr1, t1, h0, -, hp1, -, hh1, -, hs1, -, -⟩ := step_reds runtime loweredLive t0 BeamcProofs.Sim.F0.Witness.row4
  have r5' : (loweredLive.blocks t1.frame.point.modAtom)[t1.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) ⟨6, []⟩ ⟨6, []⟩)) := by
    rw [hp1]; exact BeamcProofs.Sim.F0.Witness.row5
  obtain ⟨pairs, rel, hedge⟩ := execEdge_spec runtime t1 ⟨6, []⟩ (fun q h => by cases h)
  obtain rfl : pairs = [] := by cases rel; rfl
  obtain ⟨tr2, t2, hj, -, hp2, -, hh2, -, hs2, -, -⟩ :=
    jump_spec runtime (t1.withRegs (([] : List (Nat × FullVal)).foldl
      (fun (r : RegFile) (p : Nat × FullVal) => r.write p.1 p.2) t1.frame.regs)) 6
  have h1 : FullSsa.step runtime loweredLive t1 = .next tr2 t2 := by
    rw [← hj]
    show _ = FullMachine.jump runtime _ (Edge.target ⟨6, []⟩)
    rw [← hedge]
    simp only [FullSsa.step, State.currentModule, r5', exec, execTerm, Operand.read, ite_true]
  obtain ⟨v, r6⟩ := BeamcProofs.Sim.F0.Witness.row6
  have r6' : (loweredLive.blocks t2.frame.point.modAtom)[t2.frame.point.pc]? =
      some (.prim ⟨.move, [.constant v], [slot [] 1#u32], none⟩) := by
    rw [hp2]; show (loweredLive.blocks t1.frame.point.modAtom)[6]? = _
    rw [hp1]; exact r6
  have h2 := step_move runtime loweredLive t2 r6'
  set t3 := t2.advance.withRegs (t2.frame.regs.write (slot [] 1#u32) v) with ht3
  have r7' : (loweredLive.blocks t3.frame.point.modAtom)[t3.frame.point.pc]? =
      some (.control (.callImport (25#u32).val (34#u32).val ([1#u32].map (operand [])) .tail)) := by
    show (loweredLive.blocks t2.frame.point.modAtom)[t2.frame.point.pc + 1]? = _
    rw [hp2]; show (loweredLive.blocks t1.frame.point.modAtom)[7]? = _
    rw [hp1]; exact BeamcProofs.Sim.F0.Witness.row7
  have reads : ([1#u32].map (operand [])).mapM (FullSsa.Operand.read t3.frame.regs) =
      some [v] := by
    simp [t3, operand, FullSsa.Operand.read, FullMachine.State.withRegs, FullMachine.State.advance,
      FullMachine.State.atPc, RegFile.write]
  obtain ⟨trc, -, h3⟩ := step_tail_bif runtime loweredLive t3 r7' reads (by simp [Runtime.isApply]) gmiBuiltin
    (by show t2.frame.handlers = []; rw [hh2]; show t1.frame.handlers = []; rw [hh1]; rfl)
    (by show t2.stack = []; rw [hs2]; show t1.stack = []; rw [hs1]; rfl)
  obtain ⟨last, fin, hd⟩ : ∃ last fin, FullSsa.step runtime loweredLive t3 = .done last fin := by
    rw [h3]; split <;> exact ⟨_, _, rfl⟩
  intro n trace s seg
  cases seg with
  | nil => rw [h0]; simp
  | cons first rest =>
    rw [resumeStep_next h0] at first
    cases first
    cases rest with
    | nil => rw [h1]; simp
    | cons first2 rest2 =>
      rw [resumeStep_next h1] at first2
      cases first2
      cases rest2 with
      | nil => rw [h2]; simp
      | cons first3 rest3 =>
        rw [resumeStep_next h2] at first3
        cases first3
        cases rest3 with
        | nil => rw [hd]; simp
        | cons first4 _ =>
          rw [resumeStep_done hd] at first4
          cases first4


/-- `module_info/0` enters at row 4 of module 31. -/
theorem callMI_entry : callMI.entry loweredLive = some ⟨31, 4⟩ := by decide

/-- `module_info/0` boots under `modelLive` (`exportBootF0`, x-entry 347). -/
theorem callMI_boots : ∃ native, ThunkReturnLive.modelLive.boot objF0 callMI processMI native :=
  LoadsImageWitness.exportBootF0.boot_nonempty (img := objF0) (call := callMI) (entry := 347)
    ⟨by decide, fun _ m => (List.not_mem_nil m).elim, ⟨[], .nil, Nat.zero_le _⟩, rfl, rfl, rfl⟩ (by decide)


/-! ## The first ops of `module_info/0` -/

theorem opR : iF0.prog.opAt 1 0 = some (.FrameEnter 8#u32) := by rfl

theorem opsR : iF0.prog.funcs[1]? = some Sim.F0.WitnessStF0.opsB := by
  rw [show iF0.prog.funcs = _ from Sim.F0.WitnessStF0.funcs_eq (er := bootRetBV) (lits := noLiterals)]; rfl

/-! ## The witness -/

theorem entries_eq : imgF0.entries = objF0.entries := by
  funext m f a
  show (Image.ofCompiled CompiledData.tablesF0).entries m f a =
    (Image.ofCompiled CompiledData.tablesObjF0).entries m f a
  simp only [Image.ofCompiled]
  rw [show CompiledData.tablesF0.exports = CompiledData.tablesObjF0.exports from rfl]

theorem tbl_eq (W : Type) : iF0.tbl W = tblF0 W := by
  show abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (imgF0.entries m f a).map _) = _
  rw [entries_eq]
  rfl

/-- The boot landing has no stack-map row in the object. -/
theorem entryNoRow_f0 : objRows Arch.x86 objF0 bootRetBV.toNat = none := by decide

/-- **R10 (i) on objF0: the second hop's premises, jointly inhabited.** In the kernel, without
`CertifiedRun`: the model `modelLive` satisfies `LoadsImageX86` on `objF0` (its runtime really
running `apply_mfa_packed` and the yield); `iF0` is an instance of the F0 run that `objF0`
describes, its entry activation returning to the boot landing; the call `f0:module_info()` boots
under `modelLive`; its entry is in the lowered program of `modelLive`'s linkage, which is safe from
there; `sR` is a `MachBoot` state of the export's function (not tied to the native state the model
boots at: that relation is the first hop's, which needs `CertifiedRun`); the object agrees with the
compiler's image (`DriverAgrees`); and the boot landing has no row in the object. The hop from `sR`
and `GuardLC` on its related states: `ComposeHop.compose_hop_f0`. Not witnessed here:
`CertifiedRun` and `BackendParts`. -/
theorem compose_inhabited_f0 :
    LoadsImageX86 (obj := objF0) ThunkReturnLive.modelLive LoadsImageWitness.noFuns bootRetBV
        noLiterals ∧
      InstanceOf .LinuxX86_64 stF0 imgF0 iF0 ∧ iF0.prog.entryRet = bootRetBV ∧
      ProgOfImage iF0.arch objF0 noLiterals bootRetBV iF0.prog (iF0.tbl Bool) ∧
      programExt (funIndex := none) (lowOf stF0) (BeamcProofs.Top.linkExternal ThunkReturnLive.modelLive.link) =
        some loweredLive ∧
      (∃ native, ThunkReturnLive.modelLive.boot objF0 callMI processMI native) ∧
      callMI.entry loweredLive = some ⟨31, 4⟩ ∧
      SafeFrom (FullSsa.step ThunkReturnLive.modelLive.runtime loweredLive)
        (State.initial ⟨31, 4⟩ processMI callMI.args) ∧
      MachBoot iF0 stF0 callMI processMI sR ∧
      DriverAgrees objF0 imgF0 ∧ objRows iF0.arch objF0 bootRetBV.toNat = none :=
  ⟨ThunkReturnLive.loadsImage_live, instanceOf_f0, rfl,
    by rw [tbl_eq]; exact progOfImage_r Bool, loweredLive_eq, callMI_boots, callMI_entry,
    safeLive _, machBoot_r, EncodedRows.f0_obj_driverAgrees, entryNoRow_f0⟩

end BeamcProofs.Top.F0.ComposeWitness
