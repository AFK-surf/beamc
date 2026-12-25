import BeamcProofs.Top.CutStmt
import BeamcProofs.Top.LinkDataDecode
import BeamcProofs.Top.R10.CompiledData

/-!
# The CUT headline's runtime premises hold together on a real `--cut-switch` object (`CUT-WITNESS`, R10, x86-64)

`premises_r10`: one native model of the object the production driver writes for `tests/fixtures/r10/r10.beam` with
`--certified --cut-switch` (`Top/R10/CompiledData.lean`) satisfies at once every premise `Stmt.endToEndCut`
(`Top/CutStmt.lean`) puts on the runtime, and starts a process:

* `LoadsImage`, every field, at the object's own signature table (`loadsImage_r10`);
* `FetchCommuteAtBoot` (R-RT-FETCH-COMMUTE), the premise the strict headline does not take (`fetchCommute_r10`);
* the call `r10:f(a)` meets `BootArgs`, and the model boots it at the object's entry (`r10_boots`).

The object is one the strict certified build does not make: that build refuses the sample (checked by the test that
generates the data). What the F0 objects of the other `LoadsImage` witnesses lack is the call of `f/1` to `g/1`, which
returns into compiled code: `call_g` reads it from the object's bytes, with the stack-map row at its return address. `Top/R10/CutObjectProg.lean` gives a program the object describes (`ProgOfImage`), so
that `LoadsImage.thunkReturn` is not about an empty range.

## What it does not show

* The model is `LoadsImageWitness.modelF0`'s, over this object: no BIF, GC or message events, and a fail-stop at every
  runtime entry. So `THUNK-RETURN` holds because the instance stops there, not because a runtime call returns, and
  nothing here is evidence that beamrt satisfies the premises (`META-RT`, `TCB-ORACLE`, `CUT-RT-EVIDENCE`).
  Nor is `THUNK-RETURN`'s returning branch shown satisfiable on a CUT object: `ThunkReturnLive.loadsImage_live` has
  runtime calls that return (`ApplyMfaPacked` and `Yield`), but on the F0 object. A model of this object whose runtime
  returns is owed before `Stmt.endToEnd` takes the CUT conjunct (V5, `SCOPE-CUTSWITCH`).
* Nothing arrives in the model's world, which has one state, so `FetchCommuteAtBoot` holds for that reason;
  `Spec/FetchCommute.lean` has a runtime where a message does arrive.
* The two premises on the driver are not in `premises_r10`. `FixedModelCut` is satisfiable
  (`fixedModelCut_checkedDriverCut`), but that the extracted orchestration returns this object on `r10.beam`
  (`prod.driver raw .LinuxX86_64 witness = some objR10`) is not proved: that the bytes are the driver's is checked by
  `crates/beamc-driver/tests/f0_compiled_data.rs` on every run. The F0 witness is in the same position (`F0-RUN-TRACE`).
* The object has no lambda and an empty literal area; `LinkDataWitness` has an object with literals and a made up one
  with a lambda.
-/

namespace BeamcProofs.Top.R10.CutObject

open Aeneas Aeneas.Std Result
open BeamcCore.Verify
open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)
open BeamcProofs.Sim.BootEntered
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top.LoadsImageWitness
open BeamcProofs.Top.LinkDataDecode
open BeamcProofs.Top.LinkDataWitness (dataBaseF0L)
open BeamcProofs.Top.R10.CompiledData (tablesR10 tablesObjR10 viewObjR10)

set_option maxRecDepth 100000

/-! ## The object -/

/-- The object the driver writes for `r10.beam` with `--certified --cut-switch`, read back from its bytes
(`tablesObjR10`), with its data view and that view's data symbols as `LinkDataWitness.objF0L` has them. The reduction
sites and the function table are the certified image's, as for `objF0` (they are not object data). It has no local fun
row (the generating test checks it), so `funs` and `localFuns` are empty. -/
noncomputable def objR10 : Image :=
  { Image.ofCompiled tablesObjR10 with
    redsSites := (Image.ofCompiled tablesR10).redsSites
    funcs := (Image.ofCompiled tablesR10).funcs
    dataSyms := (Image.ofProgram viewObjR10).dataSyms
    litProg := some viewObjR10 }

theorem objR10_funs : objR10.funs = noFuns := rfl

theorem lambdaCode_r10 : objR10.lambdaCode = noLiterals.lambda := rfl

/-- **`f/1` calls `g/1` and is returned to**: at byte 30 of the object's code is a `call rel32` (opcode 232) that no
relocation touches, whose target `35 + 59 = 94` is where `g/1`'s code starts (`beam__r10__g__1__f1`), and the object's
stack map has a row at its return address 35. -/
theorem call_g :
    objR10.text[30]? = some 232#u8 ∧ rdLe32 objR10.text 31 = some 59 ∧
      objR10.relocs.all (fun r => r.offset.val != 31) = true ∧
      (viewObjR10.symbols.val.find? fun s => s.name == "beam__r10__g__1__f1").map (·.offset.val) = some (35 + 59) ∧
      (objR10.stackMap 35).isSome = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The literal areas are empty -/

theorem find_pure : encode.verify.lits.find viewObjR10 (toStr "beamc_pure_literals") = ok (some 6#usize) :=
  find_fwd 6#usize (by decide) (by decide +kernel) (by decide +kernel)

theorem find_header : encode.verify.lits.find viewObjR10 beamc_core.abi.SYM_LITERALS = ok (some 22#usize) :=
  find_fwd 22#usize (by decide) (by decide +kernel) (by decide +kernel)

/-- `decode_areas` succeeds on the object's data view, with no read-only word and no storage. -/
theorem decode_r10 :
    ∃ d, encode.verify.lits.decode_areas viewObjR10 = ok (.Ok d) ∧ d.areas.ro.val = [] ∧
      d.areas.storage.val = [] := by
  have rodlen : (alloc.vec.Vec.deref viewObjR10.rodata).val.length = 1090 := by decide +kernel
  obtain ⟨ro, hro, vro⟩ := ro_words_fwd (b := alloc.vec.Vec.deref viewObjR10.rodata)
    (base := 968#usize) (len := 0#usize) (by decide) (by rw [rodlen]; decide)
    (by simp; scalar_tac)
  obtain ⟨v, hv⟩ := rd32_fwd (alloc.vec.Vec.deref viewObjR10.relro) 8#usize (by decide +kernel)
  have v0 : v.val = 0 := by
    have := EncodeVerify.Exports.rd32_some hv
    have e : BeamcProofs.Top.rdLe32 (alloc.vec.Vec.deref viewObjR10.relro).val (8#usize : Usize).val =
        some 0 := by decide +kernel
    rw [e] at this
    exact (Option.some.inj this).symm
  refine ⟨encode.verify.lits.Decoded.mk { ro := ro, storage := alloc.vec.Vec.new _ } 0#usize 16#usize,
    ?_, List.eq_nil_of_length_eq_zero (by simpa using vro), rfl⟩
  unfold encode.verify.lits.decode_areas
  rw [find_pure, bind_ok]
  dsimp only
  rw [find_header, bind_ok]
  dsimp only
  rw [vec_index _ _ (by decide), bind_ok, vec_index _ _ (by decide), bind_ok]
  have sym6 : ∀ h, viewObjR10.symbols.val[(6#usize : Usize).val]'h =
      { «name» := "beamc_pure_literals", «section» := .Rodata, offset := 968#u32, size := 0#u32,
        global := false, is_func := false } := fun _ => rfl
  have sym22 : ∀ h, viewObjR10.symbols.val[(22#usize : Usize).val]'h =
      { «name» := "beamc_literals", «section» := .Relro, offset := 0#u32, size := 16#u32,
        global := true, is_func := false } := fun _ => rfl
  have c968 : UScalar.cast .Usize (968#u32) = 968#usize := UScalar.eq_of_val_eq (by simp)
  have c0 : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have c16 : UScalar.cast .Usize (16#u32) = 16#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨i8, h8, v8⟩ := usize_add 0#usize 8#usize (by simp; scalar_tac)
  have e8 : i8 = 8#usize := UScalar.eq_of_val_eq (by simpa using v8)
  subst e8
  have hv' : v = UScalar.cast .U32 (0#usize) := UScalar.eq_of_val_eq (by rw [v0]; simp)
  subst hv'
  simp only [sym6, sym22, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq, bind_ok, lift, c968, c0, c16, hro,
    core.result.Result.Insts.CoreOpsTry.branch, h8, hv,
    BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have bss : viewObjR10.literal_bss_size.val = 0 := rfl
  simp [liftFun2, core.cmp.impls.PartialEqU32.eq, bss]

/-! ## The link and the runtime -/

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstN ApplyNameN BootFirstN) in
/-- The linkage: the object's atoms, `linkF0`'s builtin registry over them, and the object's data symbols placed at
their sections' bases. -/
noncomputable def linkR10 : Frontend.Linkage :=
  ⟨objR10.atoms, fun m f a => by
    classical exact decide (BifFirstN objR10.atoms m f a ∧ ¬ ApplyNameN objR10.atoms m f a ∧
      ¬ BootFirstN objR10.atoms m f a),
    fun S => (objR10.dataSyms S).map fun p => dataBaseF0L p.1 + BitVec.ofNat 64 p.2, dataBaseF0L⟩

open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstExactN) in
theorem linkR10_bifTable : BifFirstExactN linkR10 linkR10.names := by
  intro m f a
  simp [linkR10]

/-- `LIT-AREA-LOADED`: both areas are empty (`decode_r10`). -/
theorem litLoaded_r10 : ∀ v, objR10.litProg = some v → LitValue.LitAreaLoaded linkR10 v noLiterals := by
  intro v hv d hd
  have hv : v = viewObjR10 := (Option.some.inj hv).symm
  subst hv
  obtain ⟨d', hd', ro, storage⟩ := decode_r10
  have e := Result.ok_injective (hd.symm.trans hd')
  injection e with e
  subst e
  exact ⟨fun ne => (ne ro).elim, fun ne => (ne storage).elim⟩

/-- The runtime: `runtimeF0`'s oracles; beamrt interns `load_nif`, `EXIT`, `infinity`, `timeout_value`, `badfield`,
`novalue` after the object's 40 atoms. -/
noncomputable def runtimeR10 : Runtime Unit :=
  { runtimeF0 with
    atoms := ⟨25, 40⟩
    exceptionExitAtom := 41
    infinityAtom := 42
    timeoutValueAtom := 43
    badfieldAtom := 44
    novalueAtom := 45
    atomNames := objR10.atoms }

theorem runtimeR10_agrees : RuntimeAtomsAgree objR10.atoms runtimeR10 where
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

/-- Nothing arrives in the model's world. -/
theorem oneProcess_r10 : runtimeR10.OneProcess :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The model -/

/-- The ABI: `abiF0`'s landing, and a fail-stop at the thunk entries of this object's relocations. -/
def abiR10 : EventABI X86St Unit where
  definingModule _ := 0
  bifAt _ := none
  resumeBif _ _ _ := False
  gcAt _ _ _ := False
  exitAt := landingExit
  returnAt := landingReturn
  otherEvent _ _ _ _ _ := False
  failStopAt s := ∃ off sym, s.pc = externPc off ∧ RelocAtX86 objR10.relocs off sym

/-- The native model of the witness; it starts processes as `modelF0` does. -/
noncomputable def modelR10 : NativeModel X86St Unit := ⟨abiR10, runtimeR10, linkR10, exportBootF0.boot⟩

theorem text_below_landingR : objR10.text.length < bootRetNat := by decide

theorem text_le_externR : objR10.text.length ≤ 2 ^ 64 := by
  have := text_below_landingR
  unfold bootRetNat at this
  omega

theorem codeQuiet_r10 : CodeQuiet x86View abiR10 objR10.text.length := by
  intro s lt
  have below := text_below_landingR
  change s.pc < _ at lt
  have ne : s.pc ≠ bootRetNat := by omega
  refine ⟨rfl, fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => ne h.1, fun _ h => ne h.1, ?_⟩
  rintro ⟨off, _, hpc, _⟩
  unfold externPc at hpc
  unfold bootRetNat at below
  omega

/-- The landing: `modelF0`'s (the return and exit relations are the same), quiet there. -/
theorem returnLanding_r10 :
    ReturnLanding x86View abiR10 runtimeR10 Arch.x86 abiReal noLiterals objR10.text.length
      bootRetBV.toNat where
  killed := returnLanding_f0.killed
  outside := by rw [bootRetBV_toNat]; exact Nat.le_of_lt text_below_landingR
  notThunk := returnLanding_f0.notThunk
  quiet s hpc := by
    refine ⟨rfl, fun _ _ h => h, fun _ _ _ _ h => h, ?_⟩
    rintro ⟨off, _, h, _⟩
    rw [bootRetBV_toNat] at hpc
    change s.pc = bootRetNat at hpc
    rw [hpc] at h
    unfold externPc bootRetNat at h
    omega
  done := returnLanding_f0.done
  nonValue := returnLanding_f0.nonValue
  repr := returnLanding_f0.repr
  exitSound := returnLanding_f0.exitSound

theorem marks_r10 :
    modelR10.MarksRuntime x86View (RelocAtX86 objR10.relocs) .x86 abiReal noLiterals
      objR10.text.length bootRetBV.toNat :=
  ⟨codeQuiet_r10, returnLanding_r10, fun _ h => h, fun _ _ _ h => False.elim h⟩

/-- No reduction site of the object is an external address. -/
theorem redsSites_extern (off : Nat) : objR10.redsSites (externPc off) = none := by
  have ne : ∀ n, n < 1000 → (n == externPc off) = false := by
    intro n hn
    rw [beq_eq_false_iff_ne]
    unfold externPc
    omega
  change (([(21, 1), (101, 1), (186, 1), (234, 1), (305, 1)] : List (Nat × Nat)).find?
    (fun s => s.1 == externPc off)).map (·.2) = none
  simp [List.find?, ne 21 (by decide), ne 101 (by decide), ne 186 (by decide), ne 234 (by decide),
    ne 305 (by decide)]

/-- **`THUNK-RETURN` on the witness**, as `thunkReturn_f0`: no native edge leaves a runtime entry and the instance
fail-stops there. -/
theorem thunkReturn_r10 : General.ThunkReturnAllX86 (obj := objR10) modelR10 bootRetBV noLiterals := by
  intro prog tbl _ c off hrel t ms1 hpc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_,
    .inr (.inr (.inl ⟨off, _, hpc, hrel⟩)), fun h => h.elim⟩
  · exfalso
    cases edge with
    | instruction _ step => exact x86LTSR_stuck_extern text_le_externR off hpc step
    | reduction hcost _ =>
      change objR10.redsSites t.pc = _ at hcost
      rw [hpc, redsSites_extern] at hcost
      cases hcost
    | «bif» hbif _ _ => cases hbif
    | gc h => exact h
    | observable _ h => exact h
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1

/-! ## The premises, together -/

/-- **`LoadsImage` holds on a real `--cut-switch` object (x86-64)**, every field at once, at the object's own signature
table. -/
theorem loadsImage_r10 :
    General.LoadsImageX86 (obj := objR10) modelR10 objR10.funs bootRetBV noLiterals :=
  { coherent := ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h _ => h.elim⟩
    interned := runtimeR10_agrees
    booting := ⟨⟨exportBootF0, rfl⟩, by rw [bootRetBV_toNat]; exact text_below_landingR⟩
    marks := marks_r10
    loads := rfl
    bifTable := linkR10_bifTable
    thunkReturn := thunkReturn_r10
    arrivals := Runtime.OneProcess.arrivalsOk oneProcess_r10
    linkData := NativeModel.LinkData.of_eq fun _ => rfl
    litLoaded := litLoaded_r10
    lambdas := lambdaCode_r10.symm }

/-- R-RT-FETCH-COMMUTE at every process the model boots. -/
theorem fetchCommute_r10 : General.FetchCommuteAtBoot (obj := objR10) modelR10 :=
  fun _ _ _ _ => Runtime.OneProcess.fetchCommute oneProcess_r10

/-- `r10:f(a)`: the atoms `r10`, `f` and `a` are 31, 32 and 35. -/
def callF : BeamcProofs.Opt.FullPassSound.ExportedCall := ⟨31, 32, [.atom 35]⟩

/-- `r10:f(a)` is a call the headline's boot promise covers. -/
theorem callF_covered : BootArgs objR10.funs callF.args process0 := by
  refine BootArgs.of_immediate (by decide) (fun v m => ?_) rfl rfl
  obtain rfl : v = .atom 35 := by simpa [callF] using m
  exact ⟨.atom 35, ⟨_, fun _ => fullRepr_atom (by decide)⟩, fun _ h => by cases h⟩

/-- The model boots `r10:f(a)` (x-entry 630). -/
theorem r10_boots : ∃ native, modelR10.boot objR10 callF process0 native :=
  exportBootF0.boot_nonempty (img := objR10) (call := callF) (entry := 630) callF_covered (by decide)

/-- **`CUT-WITNESS`, the object: the premises `Stmt.endToEndCut` puts on the runtime hold together** on the object the
driver writes for `r10.beam` with `--certified --cut-switch`, and a call the headline covers boots there. -/
theorem premises_r10 :
    General.LoadsImageX86 (obj := objR10) modelR10 objR10.funs bootRetBV noLiterals ∧
      General.FetchCommuteAtBoot (obj := objR10) modelR10 ∧
      BootArgs objR10.funs callF.args process0 ∧
      ∃ native, modelR10.boot objR10 callF process0 native :=
  ⟨loadsImage_r10, fetchCommute_r10, callF_covered, r10_boots⟩

end BeamcProofs.Top.R10.CutObject
