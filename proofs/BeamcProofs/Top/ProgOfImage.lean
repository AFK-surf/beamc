import BeamcProofs.Top.ThunkReturn
import BeamcProofs.Top.MachEvInst
import BeamcProofs.Top.DirectBifKey
import BeamcProofs.Sim.BeamToSsa.BifFirst

/-!
# The `MachEv` programs an object describes (owner K2, ruling V5 12-13 03:32)

THUNK-RETURN (`ThunkReturnX86` / `ThunkReturnA64`, META-RT) reads a `MachEv` program: the GC
row's roots (`machRoots`: `prog.stackRoots` at return points), the restart's x-entry, the BIF
rows' atoms. The headline states it, through `LoadsImage.thunks`, for every program `obj`
describes: `ProgOfImage obj literals bootRet prog exportOf`. Each field is an equation whose right
side reads `obj` (or a binder the headline already has: the constant area `literals`, the boot
landing `bootRet`), so a program the runtime would not run as `obj` is not in its range.

`retAddr` is not pinned: the native stack holds `prog.retAddr g (k + 1)` (the first hop's
relation), and the collector looks the stack map up at that address, so the roots agree at it
(`stackRoots`). `machRoots` reads `stackRoots` only at the return points of calls with a safepoint
(`SafepointCallAt`'s `k + 1`: the collecting call's next op, and each frame's `retOp`), hence the
guard; off them an equation would
be false (a zero-byte `Label` after a call shares the return address).

`Image.funcs` / `Image.xret` default to `[]` / `none` in a hand-written `Image`: an empty `funcs`
means no x-entry a restart could land at, and `xret = none` admits no program at all (`xret`), so
the direction is fail-closed: THUNK-RETURN is then vacuous, never wrongly strong.

-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- A stack-map row's root locations as `MachEv` reads them (`flocOf` over its roots). -/
def stackMapRoots (arch : Arch) (e : beamc_core.abi.StackMapEntry) : List FLoc :=
  e.roots.val.filterMap (flocOf arch.csrs)

/-- The object's stack map as the collector reads it: return address (text offset) ↦ the row's
`frame_size` and roots (`GcChain`'s `rows`). -/
def objRows (arch : Arch) (obj : Image) (pc : Nat) : Option (Nat × List FLoc) :=
  (obj.stackMap pc).map fun e => (e.frame_size.val, stackMapRoots arch e)

/-- The direct-BIF key table as beamrt reads a key (`bif_fast::call_direct`): `split_key` gives the
module atom (the low `MODULE_BITS`) and the registry id; the registry names the function, whose
atom in the object's table is the first with that name (the compiler interned it when it emitted
the call). -/
def directBifKey (obj : Image) (key : Nat) : Option (Nat × Nat × Nat) :=
  directBifKeyOf obj.atoms key

-- `noSafepoint` and `SafepointCallAt` are `MachEv`'s (`Sim/MachEvFrameChain.lean`).

/-- The saved-CSR mask a stack-map row names, as the collector reads it (beamrt
`scan_stack_roots`, `gc.rs:2134-2144`): the bitwise OR of its `SavedCsrMask` roots' values in
`[0, 255]` (`savedCsrs` then reads its low `csrs.length` bits, beamrt's `& ((1 << CSR_COUNT) - 1)`). -/
def rowCsrMask (e : beamc_core.abi.StackMapEntry) : Nat :=
  e.roots.val.foldl (fun acc r =>
    match r.loc_kind with
    | .SavedCsrMask =>
      if 0 ≤ r.reg_or_slot.val ∧ r.reg_or_slot.val ≤ 255 then acc ||| r.reg_or_slot.val.toNat
      else acc
    | _ => acc) 0


/-- **The programs `obj` describes** on architecture `arch`, with the runtime table `tbl`. -/
structure ProgOfImage {W : Type} (arch : Arch) (obj : Image) (literals : ConstArea) (bootRet : BitVec 64)
    (prog : Prog) (tbl : AbiTable W) : Prop where
  /-- The runtime table: the reserved thunks, the packed-MFA decoding and the object's exports. -/
  table : tbl = abiTable arch reservedThunk unpackMfa
    (fun m f a => (obj.entries m f a).map (BitVec.ofNat 64))
  /-- The roots at a return point the object has a stack-map row for are that row's, up to order
  (`machRoots` is read only by membership: `Relocated`'s `∀ l ∈`, `RowSat`'s stack clause `∈` and
  CSR clause `∉`; V1b's `P_B2` gives the rows up to `Perm`). -/
  stackRoots : ∀ g k e, SafepointCallAt prog g k → obj.stackMap (prog.retAddr g (k + 1)).toNat = some e →
    ∃ l, prog.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots arch e)
  /-- The frame size of the stack-map row at a return point is the function's (`frame_size`, what
  the collector steps over to reach the caller's frame, `R-GC-1`; P-B2's frame conjunct). -/
  frameSize : ∀ g k e, SafepointCallAt prog g k → obj.stackMap (prog.retAddr g (k + 1)).toNat = some e →
    e.frame_size.val = prog.frameSize g
  /-- The callee-saved registers a function's frame saves are those its stack-map row at a return
  point names (`rowCsrMask`, R-GC-CSR: the collector redirects a caller's CSR roots to the save
  slots of the frames whose rows name them, `frameLoc` / `machRoots`), and the save area lies in the
  frame (beamrt's `csr_save_slot_offset` does not underflow). -/
  csrMask : ∀ g k e, SafepointCallAt prog g k → obj.stackMap (prog.retAddr g (k + 1)).toNat = some e →
    savedCsrs arch.csrs (rowCsrMask e) = prog.saved arch g ∧
      (prog.saved arch g ≠ [] →
        8 * ((prog.saved arch g).length + (if arch.lr.isSome then 1 else 0)) ≤ prog.frameSize g)
  /-- A return point the collector may walk has a stack-map row in the object: every call with a
  safepoint but `BifCmp` (a frame below a collection, a collecting runtime call: `CallSiteOk`
  asks for both; the runtime fail-stops at a collection without one). V1b: such safepoints are
  always kept
  (`meta.rs` `op_safepoint_need`). `BifCmp` never collects (`cmp_on_os`), and `GrowStack`'s row
  does not collect, so neither needs a row. -/
  walked : ∀ g k, SafepointCallAt prog g k → tbl.calleeAt prog g k ≠ some (.rt .BifCmp) →
    obj.stackMap (prog.retAddr g (k + 1)).toNat ≠ none
  /-- The atom names are the object's atom table. -/
  atomName : ∀ n, prog.atomName n = obj.atoms.getD n ""
  /-- The atom count is within the object's atom table (`RowSem.termCmp` names atoms only below
  it; Fable P1-1 on #1762). -/
  atomCount : prog.atomCount ≤ obj.atoms.length
  /-- The BIF-first names are the compiler's predicate (`resolves_to_bif` or a closed-world
  override) over the object's atom table: what `LoadsImage.bifTable` reads of the linkage. -/
  bifFirst : prog.bifFirst = BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN obj.atoms
  /-- The constant area is the loaded one (INST-LITERALS). -/
  literals : prog.literals = literals
  /-- The entry activation returns to the boot landing. -/
  entryRet : prog.entryRet = bootRet
  /-- The functions are the object's (`Image.funcs`, in `CompiledProgram.funcs` order): a restart
  lands at one of their x-entries. `nparams` is not pinned: it only shapes the existential
  successor of a restart (`X86RtRestartAt`), and the stub's loads are the engine's. -/
  funcCount : prog.funcs.length = obj.funcs.length
  funcAt : ∀ g e, (obj.funcs[g]?).map (·.1) = some e → prog.funcAt (BitVec.ofNat 64 e) = some g
  /-- The defining module of each function (the BIF rows' caller module). -/
  modAtom : ∀ g, prog.modAtom g = ((obj.funcs[g]?).map (·.2.1)).getD 0
  /-- The FunT index of each function's closures is the object's (FUNINDEX-OF-IMAGE): the
  `new_index` of its linked local fun row (`Image.funIndexOf`), the identity beamrt's
  `beamrt_make_fun` gives a closure of that x-entry (`program::local_fun`) and `beamrt_apply_fun`
  resolves it by (`RowSem.makeFun` / `applyFun` read it as `Prog.funIndexAt`). -/
  funIndexAt : ∀ g, prog.funIndexAt g = obj.funIndexOf g
  /-- The primitive of a descriptor word is the object's (PRIM-OF-IMAGE): the code of that row of its
  `beamc_prim_table`, which beamrt loads and indexes by the word (`prim.rs` `descriptor`; `RowSem.prim`). -/
  primOf : ∀ w, prog.primOf w = obj.primOf w
  /-- The direct-BIF keys as beamrt reads them (INST-BIFKEY). -/
  bifOfKey : prog.bifOfKey = directBifKey obj
  /-- `beamc_xret`, where an `apply` the runtime ran returns to. -/
  xret : obj.xret.map (BitVec.ofNat 64) = some prog.xret

end BeamcProofs.Top
