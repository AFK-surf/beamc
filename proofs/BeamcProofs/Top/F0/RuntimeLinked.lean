import BeamcProofs.Top.Pipeline
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

/-!
# F0 row 10: the lifter output is linked with the runtime

The optimizer's soundness needs the runtime's ids of the caller-sensitive atoms (`erlang`,
`load_nif`) to agree with the program's atom table (`FullSsa.Program.RuntimeLinked`). The
program's table is the compiler's (`programExt_atomTable`), which is the linked table
(`LinkAgrees`), and the runtime interns those atoms consistently with it
(`NativeModel.InternedAtomsAgree`). A program need not mention `load_nif`: the lifter does not
seed it, and the driver keeps the NIF API only for programs that mention it, so the runtime's id
for it may lie past the table (`FullSsa.AtomIdAgrees`).
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted

/-- The full-form translation keeps the program's atom table. -/
theorem programExt_atomTable {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {code : FullSsa.Program} (built : CoreToFullSsa.programExt core external funIndex = some code) :
    code.atomTable = core.atom_table.val := by
  unfold CoreToFullSsa.programExt at built
  simp only [bind, Option.bind] at built
  split at built
  · cases built
  · cases built
    rfl

/-- F0 row 10 (`OPT-RTLINK`): the `FullSsa` meaning of a program whose atom table is the linked
one agrees with the runtime on the caller-sensitive atoms. -/
theorem runtimeLinked_of_interned {St World : Type} {model : NativeModel St World}
    (interned : model.InternedAtomsAgree) {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {input : FullSsa.Program} (names : model.link.names = core.atom_table.val)
    (built : CoreToFullSsa.programExt core external funIndex = some input) :
    input.RuntimeLinked model.runtime := by
  have table := programExt_atomTable built
  right
  unfold FullSsa.Program.LoaderAtomsAgree
  rw [table, ← names]
  exact ⟨interned.erlang, interned.loadNif⟩

end BeamcProofs.Top
