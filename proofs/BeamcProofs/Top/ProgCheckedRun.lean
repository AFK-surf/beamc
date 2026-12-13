/-
# `ProgChecked` for a certified run, from `CompileSpec` alone (owner P1)

The single entry K2's `X86Owed.ahead` / V2's `guardAhead_of_progChecked` read. Its premises are:

* `compiled`, `cert`: the certified run (`CompileSpec` in a certified build mode). The strict
  linear check (`strictChecked`) and the lowered program's recheck (`rechecked`) are its
  fail-closed checks; the atom tables (`atomsEq_of_compileSpec`), the selected header
  (`selHeader_of_compileSpec`) and the Bridge (`strictMirror_of_compileSpec`) follow from them.
* `inst`: K2's instance values (`InstVals`; `rfl` for `instX86`).
* `built`: the lowered program's full-form translation, linked against the runtime.
* `table`: the runtime's BIF table, TCB row `R-RT-BIFTABLE` (`OtpBifTableN`).
-/
import BeamcProofs.Top.ProgCheckedStrict
import BeamcProofs.Top.ProgCheckedExports

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (OtpBifTableN)
open BeamcProofs.Top
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.Narrow

/-- **`ProgChecked` for a certified run.** -/
theorem progChecked_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages} {i : MachEvInst}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (inst : InstVals target st i)
    {link : Frontend.Linkage} {code : FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) =
      some code)
    (table : OtpBifTableN link (alloc.vec.Vec.deref (lowOf st).atom_table).val) :
    ProgChecked (archOf target) i.prog
      (certOf (strictMirror_of_compileSpec compiled cert inst) (lowOf st)) (lowOf st) code
      st.mach.atom_table.val (fnsOf st) i.thunkOf i.unpack := by
  obtain ⟨_mc, -, strict⟩ := compiled.strictChecked cert
  have atoms := atomsEq_of_compileSpec compiled cert
  exact progChecked_of_strict inst strict (compiled.rechecked cert)
    (strictMirror_of_compileSpec compiled cert inst) (selHeader_of_compileSpec compiled cert)
    (hexp_of_compileSpec compiled cert (atoms.1.trans atoms.2.1) built table inst)

end BeamcProofs.Top.General
