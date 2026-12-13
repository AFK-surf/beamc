import BeamcProofs.Top.NativeInstX86

/-!
# `instX86` is the instance of the run (owner K2)

`instX86_instanceOf`: the value-pinned fields of `InstanceOf` hold by definition; `entryAddr`
and `exportEntry` follow from distinct x-entries below `2^64` and the exports being x-entries;
the remaining layout properties are named premises (`InstX86Layout`), each a fact of the
validated encoding (E3-In, lead ruling 12-12 10:50) or of `mach_verify` (`frameFits`, L1).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.EncodeVerify

/-- The x-entries of the selected functions are distinct addresses below `2^64`. -/
structure XEntriesDistinct (out : encode.CompiledProgram) (n : Nat) : Prop where
  lt : ∀ g < n, x86XEntryOf out g < 2 ^ 64
  inj : ∀ g g', g < n → g' < n → x86XEntryOf out g = x86XEntryOf out g' → g = g'

theorem x86FuncAt_entry {out : encode.CompiledProgram} {n : Nat} (D : XEntriesDistinct out n)
    {g : Nat} (hg : g < n) : x86FuncAt out n (BitVec.ofNat 64 (x86XEntryOf out g)) = some g := by
  have ht : (BitVec.ofNat 64 (x86XEntryOf out g)).toNat = x86XEntryOf out g := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (D.lt g hg)
  have h : ∃ g', g' < n ∧ x86XEntryOf out g' = (BitVec.ofNat 64 (x86XEntryOf out g)).toNat :=
    ⟨g, hg, ht.symm⟩
  unfold x86FuncAt
  rw [dif_pos h]
  have spec := Nat.find_spec h
  exact congrArg some (D.inj _ _ spec.1 hg (spec.2.trans ht))

theorem x86FuncAt_some {out : encode.CompiledProgram} {n : Nat} {w : BitVec 64} {g : Nat}
    (h : x86FuncAt out n w = some g) :
    g < n ∧ w = BitVec.ofNat 64 (x86XEntryOf out g) := by
  unfold x86FuncAt at h
  split at h
  · rename_i hex
    cases h
    have spec := Nat.find_spec hex
    refine ⟨spec.1, ?_⟩
    rw [spec.2]; simp
  · cases h

/-- The layout properties of `InstanceOf` at `instX86` not given by definition. -/
structure InstX86Layout (st : Stages) (img : Image) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (bootRet : BitVec 64) (literals : Spec.Mem) (bifOfKey : Nat → Option (Nat × Nat × Nat)) :
    Prop where
  retAddrInj : ∀ g k g' k',
    IsCallAt (instX86 st img out w addrs bootRet literals bifOfKey).prog g k →
    IsCallAt (instX86 st img out w addrs bootRet literals bifOfKey).prog g' k' →
    BitVec.ofNat 64 (encAddr out addrs g (k + 1)) = BitVec.ofNat 64 (encAddr out addrs g' (k' + 1)) →
    g = g' ∧ k = k'
  retAddrBoot : ∀ g k, BitVec.ofNat 64 (encAddr out addrs g k) ≠ bootRet
  retAddrNotEntry : ∀ g k, IsCallAt (instX86 st img out w addrs bootRet literals bifOfKey).prog g k →
    x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 (encAddr out addrs g (k + 1))) = none
  xretNotEntry : x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 (x86XRetAddr out)) = none
  xretNe : BitVec.ofNat 64 (x86XRetAddr out) ≠ 0
  xentries : XEntriesDistinct out st.mach.functions.val.length
  /-- Every export is the x-entry of a selected function. -/
  exportsAtEntries : ∀ m f a e, img.entries m f a = some e →
    ∃ g, g < st.mach.functions.val.length ∧ BitVec.ofNat 64 e = BitVec.ofNat 64 (x86XEntryOf out g)
  frameFits : (instX86 st img out w addrs bootRet literals bifOfKey).prog.FrameFits Arch.x86

/-- **`instX86` is the instance of the run.** -/
theorem instX86_instanceOf {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)} {bootRet : BitVec 64}
    {literals : Spec.Mem} {bifOfKey : Nat → Option (Nat × Nat × Nat)}
    (L : InstX86Layout st img out w addrs bootRet literals bifOfKey) :
    InstanceOf .LinuxX86_64 st img (instX86 st img out w addrs bootRet literals bifOfKey) where
  arch := rfl
  abi := rfl
  thunkOf := rfl
  unpack := rfl
  exportOf := fun _ _ _ => rfl
  funcs := rfl
  frameSize := fun _ => rfl
  savedCsrMask := fun _ => rfl
  modAtom := fun _ => rfl
  atomName := fun _ => rfl
  stackRoots := fun _ _ => rfl
  consts := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  retAddrInj := L.retAddrInj
  retAddrBoot := L.retAddrBoot
  retAddrNotEntry := L.retAddrNotEntry
  xretNotEntry := L.xretNotEntry
  xretNe := L.xretNe
  entryAddr := ⟨fun g => BitVec.ofNat 64 (x86XEntryOf out g),
    fun _ hg => x86FuncAt_entry L.xentries hg, fun _ _ h => x86FuncAt_some h⟩
  exportEntry := fun m f a v h => by
    simp only [instX86, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨g, hg, heq⟩ := L.exportsAtEntries m f a e he
    exact ⟨g, by rw [heq]; exact x86FuncAt_entry L.xentries hg⟩
  frameFits := L.frameFits

end BeamcProofs.Top
