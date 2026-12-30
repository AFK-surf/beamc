import BeamcProofs.Top.LinkDataDecode
import BeamcProofs.Top.ProgOfImageF0
import BeamcProofs.Top.F0.ComposeWitness
import BeamcProofs.Top.R10.SaveSlotData

/-!
# A CUT object whose callee saves a register that is its caller's root (`CUT-WITNESS`, R10, x86-64)

`objS` is the object the production driver writes for `tests/fixtures/saveslot/saveslot.beam` with `--certified
--cut-switch` (`Top/R10/SaveSlotData.lean`, checked against the compiler on every run). `progOfImage_saveSlot`: it
describes a program, `progS`, the selected functions with their return addresses, both printed from the compiler. What
`r10`'s object lacks and this one has (`save_slot_shape`), on `f(X, Y) -> Z = g(Y, X), [X | Z].`:

* `f/2` keeps `X` in `rbx` across its call of `g/2`: the object's stack-map row at the return address has that register
  as a root;
* `g/2` has a frame and saves `rbx` in it;
* `g/2` makes a runtime call that may collect (`GcAlloc`, for its list cell) with its frame up, so a collection there
  finds `f/2`'s root in `g/2`'s save slot (`caller_root_in_save_slot`), not in the register.

`ProgOfImage`'s clause on the saved registers (`csrMask`) therefore says something here: no function of the F0 and R10
objects saves one.

## What it does not show

* No collection is run: a state in which that slot's word moves is in `Top/R10/SaveSlotCollect.lean`.
* `caller_root_in_save_slot` is about every state of the shape a call of `g/2` from `f/2` leaves; that a run from the
  boot reaches one is not shown.
* `machS` is the compiler's selected program, printed by the test that checks the file; that the object's code was
  encoded from it is checked there (the certified encoding of `machS` has this text), not proved here.
-/

namespace BeamcProofs.Top.R10.SaveSlotObject

open Aeneas Aeneas.Std
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals)
open BeamcProofs.Top.ProgOfImageF0 (spCall spCall_of spCall_lt isBifCmp isBifCmp_eq)
open BeamcProofs.Top.R10.SaveSlotData (tablesS tablesObjS viewObjS machS returnsS)

set_option maxRecDepth 100000

/-! ## The object and its program -/

/-- The object, read back from its bytes, with what is not object data (the reduction sites, the function table) from
the image, as `CutObject.objR10`. It has no local fun row (the generating test checks it). -/
noncomputable def objS : Image :=
  { Image.ofCompiled tablesObjS with
    redsSites := (Image.ofCompiled tablesS).redsSites
    funcs := (Image.ofCompiled tablesS).funcs
    dataSyms := (Image.ofProgram viewObjS).dataSyms
    litProg := some viewObjS }

/-- The return address of the op before `k` of `g`, when that is a call with a safepoint. -/
def retS (g k : Nat) : Nat :=
  (((machS.functions.val[g]?).bind (callSafepoint · k)).bind fun sp =>
    (returnsS[g]?).bind (·[sp.val]?)).getD 0

/-- The selected program as `objS` describes it. -/
noncomputable def progS : Prog where
  funcs := machS.functions.val.map (·.ops.val)
  consts := fun _ => F0.ComposeWitness.x86C
  savedCsrMask g := ((machS.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((machS.functions.val[g]?).map (·.frame_size.val)).getD 0
  funcAt := fun e => objS.funcs.findIdx? (fun f => f.1 == e.toNat)
  xret := BitVec.ofNat 64 (objS.xret.getD 0)
  retAddr g k := BitVec.ofNat 64 (retS g k)
  entryRet := bootRetBV
  literals := noLiterals
  stackRoots g k := machStackRoots Arch.x86.csrs machS g k
  modAtom g := ((objS.funcs[g]?).map (·.2.1)).getD 0
  bifOfKey := directBifKey objS
  atomName := fun n => objS.atoms.getD n ""
  atomCount := objS.atoms.length
  bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objS.atoms
  nparams g := ((machS.functions.val[g]?).map (·.nparams.val)).getD 0

/-- The runtime table `ProgOfImage.table` names for `objS`. -/
noncomputable def tblS (W : Type) : AbiTable W :=
  abiTable Arch.x86 reservedThunk unpackMfa (fun m f a => (objS.entries m f a).map (BitVec.ofNat 64))

/-! ## The object describes the program -/

/-- What `ProgOfImage` asks at the return point of op `k` of `g`, as a `Bool`. -/
noncomputable def rowOk (g k : Nat) : Bool :=
  match (Image.ofCompiled tablesObjS).stackMap (BitVec.ofNat 64 (retS g (k + 1))).toNat with
  | some e =>
    (match machStackRoots Arch.x86.csrs machS g (k + 1) with
      | some l => decide (l.Perm (stackMapRoots Arch.x86 e))
      | none => false) && (e.frame_size.val == progS.frameSize g) &&
      decide (savedCsrs Arch.x86.csrs (rowCsrMask e) = progS.saved Arch.x86 g) &&
      ((progS.saved Arch.x86 g).isEmpty ||
        decide (8 * ((progS.saved Arch.x86 g).length + 0) ≤ progS.frameSize g))
  | none =>
    match progS.opAt g k with
    | some (.CallRt .BifCmp _) => true
    | _ => false

/-- Every call with a safepoint passes `rowOk`. -/
theorem rows_saveSlot : ∀ g, g < progS.funcs.length → ∀ k, k < ((progS.funcs[g]?).getD []).length →
    spCall progS g k = true → rowOk g k = true := by
  decide +kernel

theorem rowOk_of {g k : Nat} (h : SafepointCallAt progS g k) : rowOk g k = true := by
  have hs := spCall_of h
  obtain ⟨hg, hk⟩ := spCall_lt hs
  exact rows_saveSlot g hg k hk hs

/-- The clauses at a return point the object has a row for. -/
theorem row_of {g k : Nat} {e : beamc_core.abi.StackMapEntry} (h : SafepointCallAt progS g k)
    (he : objS.stackMap (progS.retAddr g (k + 1)).toNat = some e) :
    (∃ l, progS.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots Arch.x86 e)) ∧
      e.frame_size.val = progS.frameSize g ∧
      savedCsrs Arch.x86.csrs (rowCsrMask e) = progS.saved Arch.x86 g ∧
      (progS.saved Arch.x86 g ≠ [] → 8 * ((progS.saved Arch.x86 g).length + 0) ≤ progS.frameSize g) := by
  have r := rowOk_of h
  have he' : (Image.ofCompiled tablesObjS).stackMap (BitVec.ofNat 64 (retS g (k + 1))).toNat = some e := he
  unfold rowOk at r
  rw [he'] at r
  cases hl : machStackRoots Arch.x86.csrs machS g (k + 1) with
  | none => rw [hl] at r; simp at r
  | some l =>
    rw [hl] at r
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at r
    exact ⟨⟨l, hl, r.1.1.1⟩, r.1.1.2, r.1.2, fun ne => r.2.resolve_left ne⟩

/-- A call with a safepoint and no row is `BifCmp`'s, which never collects. -/
theorem noRow_of {g k : Nat} (h : SafepointCallAt progS g k)
    (he : objS.stackMap (progS.retAddr g (k + 1)).toNat = none) :
    ∃ sp, progS.opAt g k = some (.CallRt .BifCmp sp) := by
  have r := rowOk_of h
  have he' : (Image.ofCompiled tablesObjS).stackMap (BitVec.ofNat 64 (retS g (k + 1))).toNat = none := he
  unfold rowOk at r
  rw [he'] at r
  dsimp only at r
  split at r
  · next sp hop => exact ⟨sp, hop⟩
  · cases r

theorem funcAt_saveSlot : ∀ g, g < objS.funcs.length →
    progS.funcAt (BitVec.ofNat 64 (((objS.funcs[g]?).map (·.1)).getD 0)) = some g := by
  decide +kernel

/-- **`ProgOfImage` on `objS`**: `progS` with `tblS` is a program the object describes. -/
theorem progOfImage_saveSlot (W : Type) :
    ProgOfImage Arch.x86 objS noLiterals bootRetBV progS (tblS W) where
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
    have := funcAt_saveSlot g hg
    rw [he, Option.getD_some] at this
    exact this
  modAtom _ := rfl
  funIndexAt g := by
    show none = objS.funIndexOf g
    unfold Image.funIndexOf
    cases objS.funcs[g]? <;> rfl
  primOf _ := rfl
  bifOfKey := rfl
  xret := by decide +kernel

/-! ## The save slot -/

/-- Op `k` of `g/2` lets control go on to op `k + 1` with the frame as it is: no frame op, and no op that always leaves.
(A `Jcc` may go on; a call returns to the next op.) -/
noncomputable def goesOn (k : Nat) : Bool :=
  match progS.opAt 1 k with
  | some (.FrameEnter _) | some (.FrameExit _) | some (.Jmp _) | some (.TailJmpFunc _) | some (.TailJmpInd _)
  | some .Ret | some .Trap | none => false
  | some _ => true

/-- **The shape `CUT-WITNESS` asks for.** Op 15 of `f/2` (function 0) calls `g/2` (function 1), and the object has a
row at its return address whose roots include `rbx` (register 3); `g/2` saves `rbx`; op 44 of `g/2` is a `GcAlloc` call,
whose row in the table collects, and the frame is up there. That last is by the jumps, not by the order of the ops: from
`FrameEnter` (op 5) control goes on to op 20 (its call of `k/2`, op 14, on the way), which jumps to label 7 (op 40) when
the young generation is full, and on to op 44, with no `FrameExit` passed; after the call op 46 jumps back to label 8 (op
21), before the `FrameExit` at op 26. (The other `FrameExit`, op 49, is where `k/2` answered with an exception.) -/
theorem save_slot_shape (W : Type) :
    progS.opAt 0 15 = some (.CallFunc 1#u32 1#u32) ∧
      (objS.stackMap (progS.retAddr 0 16).toNat).any
        (fun e => decide (FLoc.reg 3 ∈ stackMapRoots Arch.x86 e)) = true ∧
      progS.stackRoots 0 16 = some [.reg 3] ∧
      progS.saved Arch.x86 1 = [3] ∧
      progS.opAt 1 5 = some (.FrameEnter 24#u32) ∧ (∀ k, 5 < k → k ≤ 20 → goesOn k = true) ∧
      progS.opAt 1 20 = some (.Jcc .Ugt 7#u32) ∧ progS.opAt 1 40 = some (.Label 7#u32) ∧
      (∀ k, 40 ≤ k → k < 44 → goesOn k = true) ∧
      progS.opAt 1 44 = some (.CallRt .GcAlloc 2#u32) ∧ SafepointCallAt progS 1 44 ∧
      ((tblS W).row (.rt .GcAlloc)).collects = true ∧
      progS.opAt 1 46 = some (.Jmp 8#u32) ∧ progS.opAt 1 21 = some (.Label 8#u32) ∧
      progS.opAt 1 26 = some (.FrameExit 24#u32) := by
  have op : progS.opAt 1 44 = some (.CallRt .GcAlloc 2#u32) := rfl
  have up : ∀ k, k < 44 → (5 < k ∧ k ≤ 20) ∨ 40 ≤ k → goesOn k = true := by decide +kernel
  exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl,
    fun k lo hi => up k (by omega) (.inl ⟨lo, hi⟩), rfl, rfl, fun k lo hi => up k hi (.inr lo), op,
    .inr (.inr ⟨_, _, op, by decide⟩), rfl, rfl, rfl, rfl⟩

/-- **The caller's root lives in the callee's save slot**: in every state inside `g/2`'s frame, called from op 15 of
`f/2`, the root `rbx` of `f/2`'s row is the word at `SP + 16`, the slot where `g/2`'s `FrameEnter` saved it, and it is
among the roots a collection at op 44 relocates. -/
theorem caller_root_in_save_slot {W : Type} (abi : Abi) (s : MachEv.State W) (sp : BitVec 64)
    (rest : List MachFrame) (func : s.func = 1) (up : s.entered = true) (frames : s.frames = ⟨0, 16, sp⟩ :: rest)
    (live : Nat) (written : CtxField → Bool) :
    frameLoc Arch.x86 progS s 0 (sp + 8) (.reg 3) = .slot (s.m.regs 4 + 16) ∧
      MachEv.Loc.slot (s.m.regs 4 + 16) ∈ machRoots Arch.x86 abi progS s 45 live written := by
  have slot : saveSlot Arch.x86 progS 1 (s.m.regs 4) 3 = some (s.m.regs 4 + 16) := by
    have saved : progS.saved Arch.x86 1 = [3] := by decide +kernel
    have frame : progS.frameSize 1 = 24 := by decide +kernel
    unfold saveSlot
    rw [saved, frame]
    rfl
  have loc : ∀ base, frameLoc Arch.x86 progS s 0 base (.reg 3) = .slot (s.m.regs 4 + 16) := by
    intro base
    have young : youngerFrames Arch.x86 s 0 = [(1, s.m.regs 4)] := by
      unfold youngerFrames
      rw [up, func]
      rfl
    unfold frameLoc
    dsimp only
    rw [young, List.findSome?_cons, slot]
  refine ⟨loc _, ?_⟩
  have roots : progS.stackRoots 0 16 = some [.reg 3] := by decide +kernel
  unfold machRoots
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  rw [frames, List.zipIdx_cons, List.flatMap_cons]
  refine List.mem_append_left _ ?_
  dsimp only
  rw [roots, Option.getD_some, List.map_cons, loc]
  exact List.mem_cons_self ..

end BeamcProofs.Top.R10.SaveSlotObject
