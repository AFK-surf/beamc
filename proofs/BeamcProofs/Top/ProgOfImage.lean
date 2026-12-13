import BeamcProofs.Top.ThunkReturn
import BeamcProofs.Top.MachEvInst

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
(`stackRoots`). `machRoots` reads `stackRoots` only at return points (`IsCallAt`'s `k + 1`: the
current call site's next op, and each frame's `retOp`), hence the guard; off them an equation would
be false (a zero-byte `Label` after a call shares the return address).

Still to add (IMAGE-DATA, V5's `Image.funcs` / `Image.xret`): `funcAt` / `nparams` / the
function count (the restart's x-entry), `modAtom`, `xret`; and `bifOfKey = directBifKey obj`
(INST-BIFKEY, `direct_bif::call_key`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- A stack-map row's root locations as `MachEv` reads them (`flocOf` over its roots). -/
def stackMapRoots (e : beamc_core.abi.StackMapEntry) : List FLoc :=
  e.roots.val.filterMap flocOf

/-- **The programs `obj` describes.** -/
structure ProgOfImage (obj : Image) (literals : Mem) (bootRet : BitVec 64) (prog : Prog)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  /-- The roots at a return point are the object's stack-map row at its address. -/
  stackRoots : ∀ g k, IsCallAt prog g k →
    prog.stackRoots g (k + 1) = (obj.stackMap (prog.retAddr g (k + 1)).toNat).map stackMapRoots
  /-- The export table is the object's. -/
  exportOf : ∀ m f a, exportOf m f a = (obj.entries m f a).map (BitVec.ofNat 64)
  /-- The atom names are the object's atom table. -/
  atomName : ∀ n, prog.atomName n = obj.atoms.getD n ""
  /-- The constant area is the loaded one (INST-LITERALS). -/
  literals : prog.literals = literals
  /-- The entry activation returns to the boot landing. -/
  entryRet : prog.entryRet = bootRet

end BeamcProofs.Top
