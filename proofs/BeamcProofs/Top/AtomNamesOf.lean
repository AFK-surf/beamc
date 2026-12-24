import BeamcProofs.Top.ProgCheckedStrict
import BeamcProofs.RouteB.E2.TermCmpView

/-!
# The lowered program's atom names are the linked program's (`AtomNames`)

What `beamrt_bif_cmp`'s row needs to order atoms the way the source does (`viewCmp_row`). A certified build
has one atom table from the lifted program to the selected one (`atomsEq_of_compileSpec`), and the instance's
`atomName` / `atomCount` are the selected program's (`InstanceOf`).
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Top
open BeamcProofs.Opt.Extracted.CoreToFullSsa (ExtCtx)

/-- The names of `lowOf st`, the program whose functions a cut context is of, are the instance's. -/
theorem atomNames_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {img : Image} {i : MachEvInst} (inst : InstanceOf target st img i) :
    BeamcProofs.RouteB.E2.TermCmp.AtomNames (ExtCtx.ofProgram (lowOf st)).names i.prog := by
  obtain ⟨hm, hl, -⟩ := atomsEq_of_compileSpec compiled cert
  have e : (ExtCtx.ofProgram (lowOf st)).names = st.mach.atom_table.val := by
    rw [hm, hl]
    rfl
  rw [e]
  refine ⟨le_of_eq inst.atomCount.symm, fun k n hk => ?_⟩
  rw [inst.atomName, List.getD_eq_getElem?_getD, hk]
  rfl

end BeamcProofs.Top.General
