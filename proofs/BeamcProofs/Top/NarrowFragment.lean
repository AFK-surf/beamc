import BeamcProofs.Top.General
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.FragmentDecide
import BeamcProofs.Top.NarrowLiteralsTotal

/-! # `Stmt.inFragment` for the narrow certified build (E1, `FRAGMENT-DECIDE`)

`InFragmentRest` (the `InFragment` fields `check_fragment` does not decide) holds on every module a
certified run compiles:
* the three opcode groups (`F7` metadata, `S6` `put_record`, `S7` field lists): every instruction
  `check_narrow` admits lowers under the reference front end (`DecodeProj.CompileSpec.groupLowers`);
* `atomsUnique` (`U1`): `check_narrow` refuses a module whose atom table repeats a name
  (`Narrow.CompileSpec.atomsUnique`).

With `CompileSpec.inFragment_of_rest` and `CompileSpec.literalsTotal` (the literal scan) this is
`Stmt.inFragment`. -/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result BeamcCore.Opt

/-- **`InFragmentRest` on every module of a certified compilation** (narrow build). -/
theorem Narrow.CompileSpec.inFragmentRest {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) {link : Frontend.Linkage}
    (linked : link.names = st.core.atom_table.val) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      InFragmentRest link m (moduleLiterals link st.beam.modules.val i) := by
  intro i m hm
  have mem := List.mem_of_getElem? hm
  have lowers := DecodeProj.CompileSpec.groupLowers compiled linked
    (Narrow.CompileSpec.moduleLiteralsTotal compiled link linked) hm
  exact { metadata := lowers _ (by decide) (by decide) (by decide) (by decide)
          putRecord := lowers _ (by decide) (by decide) (by decide) (by decide)
          fieldLists := lowers _ (by decide) (by decide) (by decide) (by decide)
          atomsUnique := Narrow.CompileSpec.atomsUnique compiled m mem }

namespace General

/-- **`FRAGMENT-DECIDE` for every certified run** (narrow build). -/
theorem inFragment_all : Stmt.inFragment := by
  intro World isa model prod raw target witness st img bm _ run linked i m hm
  obtain ⟨_, _, _, cs, -, -⟩ := run
  exact cs.inFragment_of_rest linked (Narrow.CompileSpec.literalsTotal cs model.link linked)
    (Narrow.CompileSpec.inFragmentRest cs linked) i m hm

end General

end BeamcProofs.Top
