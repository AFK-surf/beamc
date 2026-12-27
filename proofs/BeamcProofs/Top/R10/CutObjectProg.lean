import BeamcProofs.Top.R10.CutObject
import BeamcProofs.Top.R10.Sample
import BeamcProofs.Top.F0.ComposeWitness

/-!
# The CUT object of the R10 sample describes a program (`CUT-WITNESS`, R10, x86-64)

`LoadsImage.thunkReturn` speaks about every program `ProgOfImage` reads off the object. On `objR10` there is one:
`progOfImage_r10` gives `progR10`, the sample's selected functions (`Sample.machR`) with what `ProgOfImage` reads from the
object, as `ProgOfImageF0.progOfImage_f0` does for the F0 object. So that field of `loadsImage_r10` is not about an empty
range, and `ProgOfImage`'s clauses on a return point (the stack-map row's roots, its frame size, its saved registers, that
the row is there) hold at the return point of a call of compiled code (`call_row_r10`), which no F0 object has. On the
roots and the saved registers they say little here: the row at that return point (35) has no root, and no function of the
sample saves a register (`row_of`). `SaveSlotObject.lean` has an object whose called function has a frame, saves its caller's
root and calls in turn; a collection that moves that root is still owed (`CSR-SAVESLOT-NONDEGENERATE`,
`scoreboard/F0_HOP_PREMISES.jsonl`).

`Sample.machR` is the Rust compiler's output printed at an earlier commit (its header says so); that it is what the
object's code was encoded from is not proved. The return addresses are read off the object's stack map (`rowsR10`), and
each clause is checked against the object's own row there.
-/

namespace BeamcProofs.Top.R10.CutObjectProg

open Aeneas Aeneas.Std
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)
open BeamcProofs.Top.ProgOfImageF0 (spCall spCall_of spCall_lt isBifCmp isBifCmp_eq)
open BeamcProofs.Top.R10.CutObject (objR10)
open BeamcProofs.Top.R10.Sample (machR)

set_option maxRecDepth 100000

/-- Per function, the return addresses of its two calls with a safepoint: the call (of compiled code, of a builtin's
stub or of `raise`), and the yield. -/
def rowsR10 : List (Nat × Nat) := [(35, 78), (149, 163), (205, 224), (264, 286), (339, 365)]

/-- The return address of the op before `k` of `g`, when that is a call with a safepoint. -/
def retR10 (g k : Nat) : Nat :=
  match rowsR10[g]?, (machR.functions.val[g]?).bind (·.ops.val[k - 1]?) with
  | some row, some (.CallRt .Yield _) => row.2
  | some row, _ => row.1
  | none, _ => 0

/-- The sample's `MachEv` program as `objR10` describes it. -/
noncomputable def progR10 : Prog where
  funcs := machR.functions.val.map (·.ops.val)
  consts := fun _ => F0.ComposeWitness.x86C
  savedCsrMask g := ((machR.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((machR.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun e => objR10.funcs.findIdx? (fun f => f.1 == e.toNat)
  xret := BitVec.ofNat 64 672
  retAddr g k := BitVec.ofNat 64 (retR10 g k)
  entryRet := bootRetBV
  literals := noLiterals
  stackRoots g k := machStackRoots Arch.x86.csrs machR g k
  modAtom g := ((objR10.funcs[g]?).map (·.2.1)).getD 0
  bifOfKey := directBifKey objR10
  atomName := fun n => objR10.atoms.getD n ""
  atomCount := objR10.atoms.length
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objR10.atoms
  nparams g := ((machR.functions.val[g]?).map (·.nparams.val)).getD 0

/-- The runtime table `ProgOfImage.table` names for `objR10`. -/
noncomputable def tblR10 (W : Type) : AbiTable W :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objR10.entries m f a).map (BitVec.ofNat 64))

/-- What `ProgOfImage` asks at the return point of op `k` of `g`, as a `Bool`; every call with a safepoint of the
sample has a row. -/
noncomputable def rowOk (g k : Nat) : Bool :=
  match (Image.ofCompiled CompiledData.tablesObjR10).stackMap (BitVec.ofNat 64 (retR10 g (k + 1))).toNat with
  | some e =>
    (match machStackRoots Arch.x86.csrs machR g (k + 1) with
      | some l => decide (l.Perm (stackMapRoots Arch.x86 e))
      | none => false) &&
      (e.frame_size.val == ((machR.functions.val[g]?).map (·.frame_size.val)).getD 0) &&
      decide (savedCsrs Arch.x86.csrs (rowCsrMask e) = progR10.saved Arch.x86 g) &&
      (progR10.saved Arch.x86 g).isEmpty
  | none => false

/-- Every call with a safepoint of the sample passes `rowOk`. -/
theorem rows_r10 : ∀ g, g < progR10.funcs.length → ∀ k, k < ((progR10.funcs[g]?).getD []).length →
    spCall progR10 g k = true → rowOk g k = true := by
  decide +kernel

theorem rowOk_of {g k : Nat} (h : SafepointCallAt progR10 g k) : rowOk g k = true := by
  have hs := spCall_of h
  obtain ⟨hg, hk⟩ := spCall_lt hs
  exact rows_r10 g hg k hk hs

/-- The object's row at the return point of a call with a safepoint, and the clauses there. -/
theorem row_of {g k : Nat} (h : SafepointCallAt progR10 g k) :
    ∃ e l, objR10.stackMap (progR10.retAddr g (k + 1)).toNat = some e ∧
      progR10.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots Arch.x86 e) ∧
      e.frame_size.val = progR10.frameSize g ∧
      savedCsrs Arch.x86.csrs (rowCsrMask e) = progR10.saved Arch.x86 g ∧ progR10.saved Arch.x86 g = [] := by
  have r := rowOk_of h
  unfold rowOk at r
  split at r
  · next e he =>
    split at r
    · next l hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at r
      exact ⟨e, l, he, hl, r.1.1.1, r.1.1.2, r.1.2, r.2⟩
    · simp at r
  · cases r

theorem funcAt_r10 : ∀ g, g < objR10.funcs.length →
    progR10.funcAt (BitVec.ofNat 64 (((objR10.funcs[g]?).map (·.1)).getD 0)) = some g := by
  decide +kernel

/-- **`ProgOfImage` on `objR10`**: `progR10` with `tblR10` is a program the object describes. -/
theorem progOfImage_r10 (W : Type) :
    ProgOfImage Arch.x86 objR10 noLiterals bootRetBV progR10 (tblR10 W) where
  table := rfl
  stackRoots g k e hsp he := by
    obtain ⟨e', l, he', hl, perm, -⟩ := row_of hsp
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact ⟨l, hl, perm⟩
  frameSize g k e hsp he := by
    obtain ⟨e', l, he', -, -, frame, -⟩ := row_of hsp
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact frame
  csrMask g k e hsp he := by
    obtain ⟨e', l, he', -, -, -, saved, none⟩ := row_of hsp
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact ⟨saved, fun ne => (ne none).elim⟩
  walked g k hsp _ hnone := by
    obtain ⟨e, l, he, -⟩ := row_of hsp
    rw [he] at hnone
    cases hnone
  atomName _ := rfl
  atomCount := Nat.le_refl _
  bifFirst := rfl
  literals := rfl
  entryRet := rfl
  funcCount := by decide +kernel
  funcAt g e he := by
    have hg := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp he).choose_spec.1).1
    have := funcAt_r10 g hg
    rw [he, Option.getD_some] at this
    exact this
  modAtom _ := rfl
  funIndexAt g := by
    show none = objR10.funIndexOf g
    unfold Image.funIndexOf
    cases objR10.funcs[g]? <;> rfl
  primOf _ := rfl
  bifOfKey := rfl
  xret := rfl

/-- **The return point of `f/1`'s call of `g/1`**: op `11` of `progR10`'s function 0 is that call, with a safepoint, and
the object has a stack-map row where it returns to, byte 35 (`CutObject.call_g`). -/
theorem call_row_r10 :
    progR10.opAt 0 11 = some (.CallFunc 1#u32 1#u32) ∧ SafepointCallAt progR10 0 11 ∧
      (progR10.retAddr 0 12).toNat = 35 ∧ (objR10.stackMap 35).isSome = true := by
  have op : progR10.opAt 0 11 = some (.CallFunc 1#u32 1#u32) := rfl
  exact ⟨op, .inl ⟨_, _, op, by decide⟩, by decide +kernel, by decide +kernel⟩

end BeamcProofs.Top.R10.CutObjectProg
