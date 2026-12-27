import BeamcProofs.Top.LinkDataDecode
import BeamcProofs.Top.ProgOfImageF0
import BeamcProofs.Top.F0.ComposeWitness
import BeamcProofs.Top.R10.DynTailData

/-!
# A CUT object with dynamic tail calls (`ABI-ROWS-NONDEGENERATE`, x86-64)

`objD` is the object the production driver writes for `crates/beamc-driver/tests/fixtures/dyn_tail.beam` (`none(M, F) ->
M:F().`, `one/3` and `four/6` with one and four arguments) with `--certified --cut-switch` (`Top/R10/DynTailData.lean`,
checked against the compiler on every run). `progOfImage_dyn`: it describes a program, `progD`, the selected functions
with their return addresses, both printed from the compiler. `Top/R10/DynTailStats.lean` is about its `ApplyMfa` calls.

As in `Top/R10/OrderObject.lean`, that the object's code was encoded from `machD` is checked by the test that checks the
file, not proved here.
-/

namespace BeamcProofs.Top.R10.DynTailObject

open Aeneas Aeneas.Std
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)
open BeamcProofs.Top.ProgOfImageF0 (spCall spCall_of spCall_lt)
open BeamcProofs.Top.R10.DynTailData (tablesD tablesObjD viewObjD machD returnsD)

set_option maxRecDepth 100000

/-! ## The object and its program -/

/-- The object, read back from its bytes, with what is not object data (the reduction sites, the function table) from
the image, as `CutObject.objR10`. It has no local fun row (the generating test checks it). -/
noncomputable def objD : Image :=
  { Image.ofCompiled tablesObjD with
    redsSites := (Image.ofCompiled tablesD).redsSites
    funcs := (Image.ofCompiled tablesD).funcs
    dataSyms := (Image.ofProgram viewObjD).dataSyms
    litProg := some viewObjD }

/-- The return address of the op before `k` of `g`, when that is a call with a safepoint. -/
def retD (g k : Nat) : Nat :=
  (((machD.functions.val[g]?).bind (callSafepoint · k)).bind fun sp =>
    (returnsD[g]?).bind (·[sp.val]?)).getD 0

/-- The selected program as `objD` describes it. -/
noncomputable def progD : Prog where
  funcs := machD.functions.val.map (·.ops.val)
  consts := fun _ => F0.ComposeWitness.x86C
  savedCsrMask g := ((machD.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((machD.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun e => objD.funcs.findIdx? (fun f => f.1 == e.toNat)
  xret := BitVec.ofNat 64 (objD.xret.getD 0)
  retAddr g k := BitVec.ofNat 64 (retD g k)
  entryRet := bootRetBV
  literals := noLiterals
  stackRoots g k := machStackRoots Arch.x86.csrs machD g k
  modAtom g := ((objD.funcs[g]?).map (·.2.1)).getD 0
  bifOfKey := directBifKey objD
  atomName := fun n => objD.atoms.getD n ""
  atomCount := objD.atoms.length
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objD.atoms
  nparams g := ((machD.functions.val[g]?).map (·.nparams.val)).getD 0

/-- The runtime table `ProgOfImage.table` names for `objD`. -/
noncomputable def tblD (W : Type) : AbiTable W :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objD.entries m f a).map (BitVec.ofNat 64))

/-! ## The object describes the program -/

/-- What `ProgOfImage` asks at the return point of op `k` of `g`, as a `Bool`. -/
noncomputable def rowOk (g k : Nat) : Bool :=
  match (Image.ofCompiled tablesObjD).stackMap (BitVec.ofNat 64 (retD g (k + 1))).toNat with
  | some e =>
    (match machStackRoots Arch.x86.csrs machD g (k + 1) with
      | some l => decide (l.Perm (stackMapRoots Arch.x86 e))
      | none => false) && (e.frame_size.val == progD.frameSize g) &&
      decide (savedCsrs Arch.x86.csrs (rowCsrMask e) = progD.saved Arch.x86 g) &&
      ((progD.saved Arch.x86 g).isEmpty ||
        decide (8 * ((progD.saved Arch.x86 g).length + 0) ≤ progD.frameSize g))
  | none => false

/-- Every call with a safepoint passes `rowOk`. -/
theorem rows_dyn : ∀ g, g < progD.funcs.length → ∀ k, k < ((progD.funcs[g]?).getD []).length →
    spCall progD g k = true → rowOk g k = true := by
  decide +kernel

theorem rowOk_of {g k : Nat} (h : SafepointCallAt progD g k) : rowOk g k = true := by
  have hs := spCall_of h
  obtain ⟨hg, hk⟩ := spCall_lt hs
  exact rows_dyn g hg k hk hs

/-- The clauses at a return point the object has a row for. -/
theorem row_of {g k : Nat} {e : beamc_core.abi.StackMapEntry} (h : SafepointCallAt progD g k)
    (he : objD.stackMap (progD.retAddr g (k + 1)).toNat = some e) :
    (∃ l, progD.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots Arch.x86 e)) ∧
      e.frame_size.val = progD.frameSize g ∧
      savedCsrs Arch.x86.csrs (rowCsrMask e) = progD.saved Arch.x86 g ∧
      (progD.saved Arch.x86 g ≠ [] → 8 * ((progD.saved Arch.x86 g).length + 0) ≤ progD.frameSize g) := by
  have r := rowOk_of h
  have he' : (Image.ofCompiled tablesObjD).stackMap (BitVec.ofNat 64 (retD g (k + 1))).toNat = some e := he
  unfold rowOk at r
  rw [he'] at r
  cases hl : machStackRoots Arch.x86.csrs machD g (k + 1) with
  | none => rw [hl] at r; simp at r
  | some l =>
    rw [hl] at r
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at r
    exact ⟨⟨l, hl, r.1.1.1⟩, r.1.1.2, r.1.2, fun ne => r.2.resolve_left ne⟩

/-- Every call with a safepoint has a row. -/
theorem has_row {g k : Nat} (h : SafepointCallAt progD g k)
    (he : objD.stackMap (progD.retAddr g (k + 1)).toNat = none) : False := by
  have r := rowOk_of h
  have he' : (Image.ofCompiled tablesObjD).stackMap (BitVec.ofNat 64 (retD g (k + 1))).toNat = none := he
  unfold rowOk at r
  rw [he'] at r
  cases r

theorem funcAt_dyn : ∀ g, g < objD.funcs.length →
    progD.funcAt (BitVec.ofNat 64 (((objD.funcs[g]?).map (·.1)).getD 0)) = some g := by
  decide +kernel

/-- **`ProgOfImage` on `objD`**: `progD` with `tblD` is a program the object describes. -/
theorem progOfImage_dyn (W : Type) :
    ProgOfImage Arch.x86 objD noLiterals bootRetBV progD (tblD W) where
  table := rfl
  stackRoots _ _ _ hsp he := (row_of hsp he).1
  frameSize _ _ _ hsp he := (row_of hsp he).2.1
  csrMask _ _ _ hsp he := (row_of hsp he).2.2
  walked _ _ hsp _ hnone := (has_row hsp hnone).elim
  safepoint _ _ h := machStackRoots_safepoint rfl h
  atomName _ := rfl
  atomCount := Nat.le_refl _
  bifFirst := rfl
  literals := rfl
  entryRet := rfl
  funcCount := by decide +kernel
  funcAt g e he := by
    have hg := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp he).choose_spec.1).1
    have := funcAt_dyn g hg
    rw [he, Option.getD_some] at this
    exact this
  modAtom _ := rfl
  funIndexAt g := by
    show none = objD.funIndexOf g
    unfold Image.funIndexOf
    cases objD.funcs[g]? <;> rfl
  primOf _ := rfl
  bifOfKey := rfl
  xret := by decide +kernel

end BeamcProofs.Top.R10.DynTailObject
