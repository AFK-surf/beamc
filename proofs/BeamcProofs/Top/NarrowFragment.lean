import BeamcProofs.Top.General
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.FragmentDecide
import BeamcProofs.Top.NarrowLiteralsTotal

/-! # `Stmt.inFragment` for the narrow certified build (E1, `FRAGMENT-DECIDE`)

`InFragmentRest` (the `InFragment` fields `check_fragment` does not decide) holds on every module a
certified run compiles:
* the five opcode groups (`F7` metadata, `S4` `bs_create_bin`, `S5` `bs_match`, `S6` `put_record`,
  `S7` field lists) are disjoint from the narrow build's allowlist (`LiftAdmit.certifiedOpcodes`, the
  extracted `CERTIFIED_OPCODES`), and `check_narrow` admits only allowlisted instructions
  (`Narrow.CompileSpec.certifiedInstr`), so each
  `GroupLowers` holds with no instruction to lower;
* `atomsUnique` (`U1`): `check_narrow` refuses a module whose atom table repeats a name
  (`Narrow.CompileSpec.atomsUnique`).

With `CompileSpec.inFragment_of_rest` and `CompileSpec.literalsTotal` (the literal scan) this is
`Stmt.inFragment`. -/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa.LiftAdmit (certifiedOpcodes certifiedOpcodes_eq)

/-- A group none of whose opcodes is in the allowlist (`certifiedOpcodes`) lowers on a module of
allowlisted instructions: no instruction of the module is in the group. -/
theorem groupLowers_of_f0 {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option Spec.FullVal)} {ops : List Nat}
    (f0 : ∀ ins ∈ m.code.val, ins.opcode.val ∈ certifiedOpcodes)
    (disjoint : ∀ n ∈ ops, n ∉ certifiedOpcodes) :
    Fragment.GroupLowers link m literals ops := by
  intro _ _ index ins hins member
  exact absurd (f0 ins (List.mem_of_getElem? hins)) (disjoint _ member)

/-- **`InFragmentRest` on every module of a certified compilation** (narrow build). -/
theorem Narrow.CompileSpec.inFragmentRest {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec certifiedMode raw target witness extra st) (link : Frontend.Linkage) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      InFragmentRest link m (moduleLiterals link st.beam.modules.val i) := by
  intro i m hm
  have mem := List.mem_of_getElem? hm
  have f0 := Narrow.CompileSpec.certifiedInstr compiled m mem
  exact { metadata := groupLowers_of_f0 f0 (by rw [certifiedOpcodes_eq]; decide)
          createBin := groupLowers_of_f0 f0 (by rw [certifiedOpcodes_eq]; decide)
          bsMatch := groupLowers_of_f0 f0 (by rw [certifiedOpcodes_eq]; decide)
          putRecord := groupLowers_of_f0 f0 (by rw [certifiedOpcodes_eq]; decide)
          fieldLists := groupLowers_of_f0 f0 (by rw [certifiedOpcodes_eq]; decide)
          atomsUnique := Narrow.CompileSpec.atomsUnique compiled m mem }

namespace General

/-- **`FRAGMENT-DECIDE` for every certified run** (narrow build). -/
theorem inFragment_all : Stmt.inFragment := by
  intro World isa model prod raw target witness st img run linked i m hm
  obtain ⟨_, _, _, cs, -, -⟩ := run
  exact cs.inFragment_of_rest linked (Narrow.CompileSpec.literalsTotal cs model.link linked)
    (Narrow.CompileSpec.inFragmentRest cs model.link) i m hm

end General

end BeamcProofs.Top
