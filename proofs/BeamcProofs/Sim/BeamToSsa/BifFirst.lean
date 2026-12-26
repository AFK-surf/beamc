import BeamcCore.Lift.Funs

/-!
# The BIF-first names over an atom table (`BifFirstN`)

Apart from `LiftVisibleExports`, so that the programs an object describes (`Top/ProgOfImage.lean`,
`Top/MachEvInst.lean`) can name them without its import closure. `Sim/MachEv.lean` imports neither:
it reads the names as `Prog.bifFirst`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

open Aeneas Aeneas.Std Result

/-- The names at atom indices `m` / `f` of the table `names` (Nat indices, no bound on the table),
with arity `a`, as the `Str`s and `U32` the compiler's predicates read. -/
def NamesAt (names : List String) (m f a : Nat) (dm df : Str) (ua : U32) : Prop :=
  ∃ sm sf, ua.val = a ∧ names[m]? = some sm ∧ names[f]? = some sf ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df

/-- beamrt's BIF-first names (`ssa::bifs::bif_first`, `bif::lookup`'s resolver since #1415): the
compiler's `resolves_to_bif` or a closed-world override (`abi_names::is_closed_world_override`). -/
def BifFirstN (names : List String) (m f a : Nat) : Prop :=
  ∃ dm df ua, NamesAt names m f a dm df ua ∧
    (BeamcCore.Lift.ssa.bifs.resolves_to_bif dm df ua = ok true ∨
      BeamcCore.Lift.abi_names.is_closed_world_override dm df ua = ok true)

end BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
