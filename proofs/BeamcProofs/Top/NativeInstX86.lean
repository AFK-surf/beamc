import BeamcProofs.Top.MachEvInst
import BeamcProofs.Top.NativeEncodedIn
import BeamcProofs.Sim.MachToIsa.IsaMachEvRel

/-!
# The x86-64 `MachEv` instance of a certified run (owner K2)

`instX86` is the instance `Stmt.nativeMachEv` gives on x86-64. Its program fields are the selected
program's (`InstanceOf`'s value-pinned fields); its layout is the encoder's, as
`verify_encoded_layout` validated it:

* `retAddr g k := encAddr out addrs g k`, so `opAddrOf` is the validated step address of op `k`
  (one op per step in the narrow build, `NarrowKinds`) and the function's end past its last op;
* `funcAt w`: the first selected function whose x-entry (`CompiledFunc.xentry`) is at `w`;
* `xret := x86XRetAddr out`, the `beamc_xret` stub;
* `consts g`: `X86EnvOk`'s values: the x86-64 `DivRem` / `FloatNeg` expansion, flags on logic and
  shift ops, the global primitive ids of `wit.prims` and the x-entry / xret addresses;
* `entryRet := bootRet`, `literals`: the boot landing and the loaded constant area (parameters of
  `Stmt.nativeMachEv`);
* `bifOfKey` is a parameter (`INST-BIFKEY`: the `direct_bif::call_key` registry).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.EncodeVerify

/-- The x-entry address of selected function `g`. -/
def x86XEntryOf (out : encode.CompiledProgram) (g : Nat) : Nat :=
  ((out.funcs.val[g]?).map (·.xentry.val)).getD 0

open Classical in
/-- The selected function whose x-entry is at `w` (the least, if several). -/
noncomputable def x86FuncAt (out : encode.CompiledProgram) (n : Nat) (w : BitVec 64) : Option Nat :=
  if h : ∃ g, g < n ∧ x86XEntryOf out g = w.toNat then some (Nat.find h) else none

/-- A symbol's address on x86-64: an x-entry's or `beamc_xret`'s text offset (`x86XSymAddr`), a
literal's linked data address (`dataAddr` of its symbol, ISA-DATA-RELOC; `0` when unlinked). -/
noncomputable def x86SymAddrD (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (dataAddr : String → Option (BitVec 64)) : mach.SymRef → BitVec 64
  | .Literal n => (dataAddr (Sim.symRefName prog (.Literal n))).getD 0
  | x => BitVec.ofNat 64 (x86XSymAddr out x)

/-- Function `g`'s constants on x86-64 (`X86EnvOk`'s values). -/
noncomputable def x86ConstsOf (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (dataAddr : String → Option (BitVec 64)) (g : Nat) : MachConsts where
  prims l := (((w.prims.ids.val[((w.prims.starts.val[g]?).map (·.val)).getD 0 + l.val]?).map
    (·.bv.setWidth 64)).getD 0)
  syms x := x86SymAddrD prog out dataAddr x
  div := some ⟨10, 11, true⟩
  fneg := some ⟨some 47⟩
  logicFlags := true
  shiftFlags := true

/-- **The x86-64 instance** of a run with selected program `st.mach`, image `img` and encoder
output `out` / witness `w` / validated step addresses `addrs`. -/
noncomputable def instX86 (st : Stages) (img : Image) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (bootRet : BitVec 64) (literals : ConstArea) (bifOfKey : Nat → Option (Nat × Nat × Nat))
    (dataAddr : String → Option (BitVec 64)) :
    MachEvInst where
  arch := Arch.x86
  abi := Sim.F0.AbiWitness.abiReal
  prog :=
    { funcs := st.mach.functions.val.map (·.ops.val)
      consts := x86ConstsOf st.mach out w dataAddr
      savedCsrMask := fun g => ((st.mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
      frameSize := fun g => ((st.mach.functions.val[g]?).map (·.frame_size.val)).getD 0
      funcAt := x86FuncAt out st.mach.functions.val.length
      xret := BitVec.ofNat 64 (x86XRetAddr out)
      retAddr := fun g k => BitVec.ofNat 64 (encAddr out addrs g k)
      entryRet := bootRet
      literals := literals
      stackRoots := machStackRoots Arch.x86.csrs st.mach
      modAtom := fun g => ((st.mach.functions.val[g]?).map (·.mod_atom.val)).getD 0
      bifOfKey := bifOfKey
      atomName := fun n => st.mach.atom_table.val.getD n ""
      atomCount := st.mach.atom_table.val.length
      bifFirst := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN st.mach.atom_table.val
      nparams := fun g => ((st.mach.functions.val[g]?).map (·.nparams.val)).getD 0
      denseTables := machDenseTables st.mach.functions.val
      funIndexAt := img.funIndexOf
      primOf := img.primOf
      primUpdateRecordOf := img.primUpdateRecordOf
      primBsCreateBinOf := img.primBsCreateBinOf
      primRaiseClass := img.primRaiseClass }
  thunkOf := reservedThunk
  unpack := unpackMfa
  exportOf := fun m f a => (img.entries m f a).map (BitVec.ofNat 64)

/-- `opAddrOf` at the instance is the encoder's validated address. -/
theorem instX86_opAddr {st img out w addrs bootRet literals bifOfKey dataAddr} (g k : Nat) :
    opAddrOf (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g k =
      (BitVec.ofNat 64 (encAddr out addrs g k)).toNat := rfl

end BeamcProofs.Top
