import BeamcProofs.Top.LoadsImageWitness
import BeamcProofs.Sim.F0.WitnessStF0

/-!
# `ProgOfImage` has a resident on F0 (K2, R10 non-vacuity)

`ThunkReturnAllX86` (`LoadsImage.thunkReturn`) quantifies over the programs `ProgOfImage` reads off
the object. On `objF0` that range is not empty: `progOfImage_f0` exhibits one, `progF0` with the
runtime table `tblF0`, so THUNK-RETURN on the F0 witness (`thunkReturn_f0`) is not vacuously true
of an empty range.

`progF0` is the F0 run's program (`WitnessStF0.progS`: the selected functions' ops, frame sizes,
the encoder's return addresses, the safepoints' stack roots, the module atoms) with what
`ProgOfImage` reads from the object: the x-entries (`funcAt`, `objF0.funcs`), the atom table, the
direct-BIF keys, the loaded constants (`noLiterals`), the boot landing (`bootRetBV`) and
`beamc_xret` (`objF0.xret`, the Rust run's `xretOffF0`, as `progS`). The stack-map fields are
checked return point by return point (`rows_f0`, `decide`).
-/

namespace BeamcProofs.Top.ProgOfImageF0

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.F0.RunData (objF0)
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)

set_option maxRecDepth 100000

/-- F0's `MachEv` program as `objF0` describes it. -/
def progF0 : Prog :=
  { Sim.F0.WitnessStF0.progS bootRetBV noLiterals with
    funcAt := fun e => objF0.funcs.findIdx? (fun f => f.1 == e.toNat)
    bifOfKey := directBifKey objF0
    atomName := fun n => objF0.atoms.getD n ""
    atomCount := objF0.atoms.length
    bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objF0.atoms }

/-- The runtime table `ProgOfImage.table` names for `objF0`. -/
def tblF0 (W : Type) : AbiTable W :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objF0.entries m f a).map (BitVec.ofNat 64))

/-- Op `k` of `g` is a call with a safepoint (`SafepointCallAt`), as a `Bool`. -/
def spCall (prog : Prog) (g k : Nat) : Bool :=
  match prog.opAt g k with
  | some (.CallFunc _ n) => n.val != noSafepoint
  | some (.CallInd _ n) => n.val != noSafepoint
  | some (.CallRt _ n) => n.val != noSafepoint
  | _ => false

theorem spCall_of {prog : Prog} {g k : Nat} (h : SafepointCallAt prog g k) : spCall prog g k = true := by
  rcases h with ⟨_, n, hop, hn⟩ | ⟨_, n, hop, hn⟩ | ⟨_, n, hop, hn⟩ <;> simp [spCall, hop, hn]

theorem spCall_lt {prog : Prog} {g k : Nat} (h : spCall prog g k = true) :
    g < prog.funcs.length ∧ k < ((prog.funcs[g]?).getD []).length := by
  unfold spCall Prog.opAt at h
  cases hf : prog.funcs[g]? with
  | none => rw [hf] at h; simp at h
  | some ops =>
    refine ⟨(List.getElem?_eq_some_iff.mp hf).1, ?_⟩
    rw [hf] at h
    simp only [Option.getD_some]
    by_contra hk
    rw [Option.bind_eq_bind, Option.bind_some, List.getElem?_eq_none (by omega)] at h
    simp at h

/-- The table's callee does not read the world type. -/
theorem calleeAt_tblF0 (W : Type) (prog : Prog) (g k : Nat) :
    (tblF0 W).calleeAt prog g k = (tblF0 Unit).calleeAt prog g k := rfl

/-- The callee is `BifCmp`, as a `Bool`. -/
def isBifCmp : Option Callee → Bool
  | some (.rt .BifCmp) => true
  | _ => false

theorem isBifCmp_eq {c : Option Callee} (h : isBifCmp c = true) : c = some (.rt .BifCmp) := by
  match c, h with
  | some (.rt .BifCmp), _ => rfl

/-- What `ProgOfImage` asks at the return point of op `k` of `g`, as a `Bool`. -/
def rowOk (g k : Nat) : Bool :=
  match objF0.stackMap (progF0.retAddr g (k + 1)).toNat with
  | some e =>
    (match progF0.stackRoots g (k + 1) with
      | some l => decide (l.Perm (stackMapRoots Arch.x86 e))
      | none => false) && (e.frame_size.val == progF0.frameSize g) &&
      decide (savedCsrs Arch.x86.csrs (rowCsrMask e) = progF0.saved Arch.x86 g) &&
      ((progF0.saved Arch.x86 g).isEmpty ||
        decide (8 * ((progF0.saved Arch.x86 g).length + 0) ≤ progF0.frameSize g))
  | none => isBifCmp ((tblF0 Unit).calleeAt progF0 g k)

set_option maxHeartbeats 3000000 in
/-- Every call with a safepoint of F0 passes `rowOk`. -/
theorem rows_f0 : ∀ g, g < progF0.funcs.length → ∀ k, k < ((progF0.funcs[g]?).getD []).length →
    spCall progF0 g k = true → rowOk g k = true := by
  decide

theorem rowOk_of {g k : Nat} (h : SafepointCallAt progF0 g k) : rowOk g k = true := by
  have hs := spCall_of h
  obtain ⟨hg, hk⟩ := spCall_lt hs
  exact rows_f0 g hg k hk hs

theorem funcs_len : progF0.funcs.length = objF0.funcs.length := by decide

theorem funcAt_f0 : ∀ g, g < objF0.funcs.length →
    progF0.funcAt (BitVec.ofNat 64 (((objF0.funcs[g]?).map (·.1)).getD 0)) = some g := by
  decide

theorem modAtom_f0 : ∀ g, g < objF0.funcs.length →
    progF0.modAtom g = ((objF0.funcs[g]?).map (·.2.1)).getD 0 := by
  decide

theorem mfs_len : Sim.F0.WitnessStF0.mfs.length = objF0.funcs.length := by decide

/-- F0's roots follow calls with a safepoint: `stackRootsS` reads the safepoint table at the call's safepoint, and no
function has `NO_SAFEPOINT` many. -/
theorem roots_f0 {g k : Nat} (h : (progF0.stackRoots g k).isSome) :
    ∃ j, k = j + 1 ∧ SafepointCallAt progF0 g j := by
  change (Sim.F0.WitnessStF0.stackRootsS g k).isSome at h
  have few : ∀ g (hg : g < Sim.F0.WitnessStF0.mfs.length), (Sim.F0.WitnessStF0.mfs[g]).safepoints.val.length < 100 := by
    decide
  unfold Sim.F0.WitnessStF0.stackRootsS at h
  cases hf : Sim.F0.WitnessStF0.mfs[g]? with
  | none => simp [hf] at h
  | some f =>
    obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    cases hs : Sim.F0.WitnessStF0.callSafepoint (Sim.F0.WitnessStF0.mfs[g]) k with
    | none => simp [hf, hs] at h
    | some sp =>
      have ne : sp.val ≠ noSafepoint := by
        intro e
        have none_ : (Sim.F0.WitnessStF0.mfs[g]).safepoints.val[sp.val]? = none :=
          List.getElem?_eq_none (by have := few g hg; rw [e]; unfold noSafepoint; omega)
        simp [hf, hs, none_] at h
      have ops : ∀ j op, (Sim.F0.WitnessStF0.mfs[g]).ops.val[j]? = some op → progF0.opAt g j = some op := by
        intro j op hj
        show ((Sim.F0.WitnessStF0.mfs.map (·.ops.val))[g]?).bind (·[j]?) = _
        rw [List.getElem?_map, hf]
        exact hj
      cases k with
      | zero => simp [Sim.F0.WitnessStF0.callSafepoint] at hs
      | succ j =>
        refine ⟨j, rfl, ?_⟩
        simp only [Sim.F0.WitnessStF0.callSafepoint] at hs
        split at hs
        · next e =>
          obtain rfl := Option.some.inj hs
          exact .inl ⟨_, _, ops _ _ e, ne⟩
        · next e =>
          obtain rfl := Option.some.inj hs
          exact .inr (.inr ⟨_, _, ops _ _ e, ne⟩)
        · cases hs

/-- **`ProgOfImage` on `objF0`**: `progF0` with `tblF0` is a program the object describes. -/
theorem progOfImage_f0 (W : Type) :
    ProgOfImage Arch.x86 objF0 noLiterals bootRetBV progF0 (tblF0 W) where
  table := rfl
  stackRoots g k e hsp he := by
    have h := rowOk_of hsp
    unfold rowOk at h
    rw [he] at h
    cases hs : progF0.stackRoots g (k + 1) with
    | none => rw [hs] at h; simp at h
    | some l =>
      rw [hs] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨l, rfl, h.1.1.1⟩
  frameSize g k e hsp he := by
    have h := rowOk_of hsp
    unfold rowOk at h
    rw [he] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2
  csrMask g k e hsp he := by
    have h := rowOk_of hsp
    unfold rowOk at h
    rw [he] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff] at h
    refine ⟨h.1.2, fun hne => ?_⟩
    rcases h.2 with h | h
    · exact absurd h hne
    · simpa [Arch.x86] using h
  walked g k hsp hne hnone := by
    have h := rowOk_of hsp
    unfold rowOk at h
    rw [hnone] at h
    exact hne (by rw [calleeAt_tblF0]; exact isBifCmp_eq h)
  safepoint _ _ h := roots_f0 h
  atomName _ := rfl
  atomCount := Nat.le_refl _
  bifFirst := rfl
  literals := rfl
  entryRet := rfl
  funcCount := funcs_len
  funcAt g e he := by
    have hg := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp he).choose_spec.1).1
    have := funcAt_f0 g hg
    rw [he, Option.getD_some] at this
    exact this
  modAtom g := by
    by_cases hg : g < objF0.funcs.length
    · exact modAtom_f0 g hg
    · have h1 : objF0.funcs[g]? = none := List.getElem?_eq_none (by omega)
      have h2 : Sim.F0.WitnessStF0.mfs[g]? = none := List.getElem?_eq_none (by rw [mfs_len]; omega)
      show ((Sim.F0.WitnessStF0.mfs[g]?).map (·.mod_atom.val)).getD 0 = _
      rw [h1, h2]; rfl
  primOf _ := rfl
  bifOfKey := rfl
  xret := rfl
  funIndexAt g := by
    show none = objF0.funIndexOf g
    unfold Image.funIndexOf
    cases objF0.funcs[g]? <;> rfl

/-- **R10 non-vacuity**: some program and runtime table satisfy `ProgOfImage` on `objF0`. -/
theorem progOfImage_f0_nonempty (W : Type) :
    ∃ (prog : Prog) (tbl : AbiTable W), ProgOfImage Arch.x86 objF0 noLiterals bootRetBV prog tbl :=
  ⟨progF0, tblF0 W, progOfImage_f0 W⟩

end BeamcProofs.Top.ProgOfImageF0
