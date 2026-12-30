import BeamcProofs.Top.LinkDataDecode
import BeamcProofs.Top.ProgOfImageF0
import BeamcProofs.Top.F0.ComposeWitness
import BeamcProofs.Top.R10.OrderData

/-!
# A CUT object with a `<` between two terms of unknown type (`ABI-ROWS-NONDEGENERATE`, x86-64)

`objO` is the object the production driver writes for `tests/fixtures/cmpord/cmpord.beam` (`lo(A, B) when A < B -> A;
lo(_, B) -> B.`) with `--certified --cut-switch` (`Top/R10/OrderData.lean`, checked against the compiler on every run).
`progOfImage_order`: it describes a program, `progO`, the selected functions with their return addresses, both printed
from the compiler. `Top/R10/OrderCmp.lean` is about its `BifCmp` call.

As in `Top/R10/SaveSlotObject.lean`, that the object's code was encoded from `machO` is checked by the test that checks
the file, not proved here.
-/

namespace BeamcProofs.Top.R10.OrderObject

open Aeneas Aeneas.Std
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)
open BeamcProofs.Top.ProgOfImageF0 (spCall spCall_of spCall_lt isBifCmp isBifCmp_eq)
open BeamcProofs.Top.R10.OrderData (tablesO tablesObjO viewObjO machO returnsO)

set_option maxRecDepth 100000

/-! ## The object and its program -/

/-- The object, read back from its bytes, with what is not object data (the reduction sites, the function table) from
the image, as `CutObject.objR10`. It has no local fun row (the generating test checks it). -/
noncomputable def objO : Image :=
  { Image.ofCompiled tablesObjO with
    redsSites := (Image.ofCompiled tablesO).redsSites
    funcs := (Image.ofCompiled tablesO).funcs
    dataSyms := (Image.ofProgram viewObjO).dataSyms
    litProg := some viewObjO }

/-- The return address of the op before `k` of `g`, when that is a call with a safepoint. -/
def retO (g k : Nat) : Nat :=
  (((machO.functions.val[g]?).bind (callSafepoint · k)).bind fun sp =>
    (returnsO[g]?).bind (·[sp.val]?)).getD 0

/-- The selected program as `objO` describes it. -/
noncomputable def progO : Prog where
  funcs := machO.functions.val.map (·.ops.val)
  consts := fun _ => F0.ComposeWitness.x86C
  savedCsrMask g := ((machO.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((machO.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun e => objO.funcs.findIdx? (fun f => f.1 == e.toNat)
  xret := BitVec.ofNat 64 (objO.xret.getD 0)
  retAddr g k := BitVec.ofNat 64 (retO g k)
  entryRet := bootRetBV
  literals := noLiterals
  stackRoots g k := machStackRoots Arch.x86.csrs machO g k
  modAtom g := ((objO.funcs[g]?).map (·.2.1)).getD 0
  bifOfKey := directBifKey objO
  atomName := fun n => objO.atoms.getD n ""
  atomCount := objO.atoms.length
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objO.atoms
  nparams g := ((machO.functions.val[g]?).map (·.nparams.val)).getD 0

/-- The runtime table `ProgOfImage.table` names for `objO`. -/
noncomputable def tblO (W : Type) : AbiTable W :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objO.entries m f a).map (BitVec.ofNat 64))

/-! ## The object describes the program -/

/-- What `ProgOfImage` asks at the return point of op `k` of `g`, as a `Bool`. -/
noncomputable def rowOk (g k : Nat) : Bool :=
  match (Image.ofCompiled tablesObjO).stackMap (BitVec.ofNat 64 (retO g (k + 1))).toNat with
  | some e =>
    (match machStackRoots Arch.x86.csrs machO g (k + 1) with
      | some l => decide (l.Perm (stackMapRoots Arch.x86 e))
      | none => false) && (e.frame_size.val == progO.frameSize g) &&
      decide (savedCsrs Arch.x86.csrs (rowCsrMask e) = progO.saved Arch.x86 g) &&
      ((progO.saved Arch.x86 g).isEmpty ||
        decide (8 * ((progO.saved Arch.x86 g).length + 0) ≤ progO.frameSize g))
  | none =>
    match progO.opAt g k with
    | some (.CallRt .BifCmp _) => true
    | _ => false

/-- Every call with a safepoint passes `rowOk`. -/
theorem rows_order : ∀ g, g < progO.funcs.length → ∀ k, k < ((progO.funcs[g]?).getD []).length →
    spCall progO g k = true → rowOk g k = true := by
  decide +kernel

theorem rowOk_of {g k : Nat} (h : SafepointCallAt progO g k) : rowOk g k = true := by
  have hs := spCall_of h
  obtain ⟨hg, hk⟩ := spCall_lt hs
  exact rows_order g hg k hk hs

/-- The clauses at a return point the object has a row for. -/
theorem row_of {g k : Nat} {e : beamc_core.abi.StackMapEntry} (h : SafepointCallAt progO g k)
    (he : objO.stackMap (progO.retAddr g (k + 1)).toNat = some e) :
    (∃ l, progO.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots Arch.x86 e)) ∧
      e.frame_size.val = progO.frameSize g ∧
      savedCsrs Arch.x86.csrs (rowCsrMask e) = progO.saved Arch.x86 g ∧
      (progO.saved Arch.x86 g ≠ [] → 8 * ((progO.saved Arch.x86 g).length + 0) ≤ progO.frameSize g) := by
  have r := rowOk_of h
  have he' : (Image.ofCompiled tablesObjO).stackMap (BitVec.ofNat 64 (retO g (k + 1))).toNat = some e := he
  unfold rowOk at r
  rw [he'] at r
  cases hl : machStackRoots Arch.x86.csrs machO g (k + 1) with
  | none => rw [hl] at r; simp at r
  | some l =>
    rw [hl] at r
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at r
    exact ⟨⟨l, hl, r.1.1.1⟩, r.1.1.2, r.1.2, fun ne => r.2.resolve_left ne⟩

/-- A call with a safepoint and no row is `BifCmp`'s, which never collects. -/
theorem noRow_of {g k : Nat} (h : SafepointCallAt progO g k)
    (he : objO.stackMap (progO.retAddr g (k + 1)).toNat = none) :
    ∃ sp, progO.opAt g k = some (.CallRt .BifCmp sp) := by
  have r := rowOk_of h
  have he' : (Image.ofCompiled tablesObjO).stackMap (BitVec.ofNat 64 (retO g (k + 1))).toNat = none := he
  unfold rowOk at r
  rw [he'] at r
  dsimp only at r
  split at r
  · next sp hop => exact ⟨sp, hop⟩
  · cases r

theorem funcAt_order : ∀ g, g < objO.funcs.length →
    progO.funcAt (BitVec.ofNat 64 (((objO.funcs[g]?).map (·.1)).getD 0)) = some g := by
  decide +kernel

/-- **`ProgOfImage` on `objO`**: `progO` with `tblO` is a program the object describes. -/
theorem progOfImage_order (W : Type) :
    ProgOfImage Arch.x86 objO noLiterals bootRetBV progO (tblO W) where
  table := rfl
  stackRoots _ _ _ hsp he := (row_of hsp he).1
  frameSize _ _ _ hsp he := (row_of hsp he).2.1
  csrMask _ _ _ hsp he := (row_of hsp he).2.2
  walked g k hsp hne hnone := by
    obtain ⟨sp, hop⟩ := noRow_of hsp hnone
    refine hne ?_
    unfold AbiTable.calleeAt
    rw [hop]
  safepoint _ _ h := machStackRoots_safepoint rfl h
  atomName _ := rfl
  atomCount := Nat.le_refl _
  bifFirst := rfl
  literals := rfl
  entryRet := rfl
  funcCount := by decide +kernel
  funcAt g e he := by
    have hg := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp he).choose_spec.1).1
    have := funcAt_order g hg
    rw [he, Option.getD_some] at this
    exact this
  modAtom _ := rfl
  funIndexAt g := by
    show none = objO.funIndexOf g
    unfold Image.funIndexOf
    cases objO.funcs[g]? <;> rfl
  primOf _ := rfl
  bifOfKey := rfl
  xret := by decide +kernel

end BeamcProofs.Top.R10.OrderObject
