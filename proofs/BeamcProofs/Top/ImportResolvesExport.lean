import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-!
# `ImportResolvesExport`: the single definition of export resolution

An external call `m:f/n` (`call_ext` / `call_ext_only`) whose import the lifter resolves to a
function of the program (`Callee::Direct callee`) reaches that function through the export table.
Export resolution has one definition, the link's `exportId` (`CoreToFullSsa.programLink`, V5's
link contract): the export row `m:f/n` names `callee`, a function named `m:f`, and both export
tables of the lift hop take it as that function, the source at `sourcePc`, the target at the
callee's entry `targetPc`.

Shared by the export branch of `IMPORT-RESOLVES-F0` (G4-try, `call_ext_only`, same module or
another) and the link half of `EXTCALL-CALLEE-L10` (Front B, `call_ext` to another module, which
adds the cross-module condition). The call site's `CalleeEntry` (its arguments and width) is the
site's own.
-/

namespace BeamcProofs.Top

open BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **An import resolves to the program's export `m:f/n`**: `programLink.exportId` names `callee`,
whose function is `m:f` at entry `targetPc`, and the source and target export tables take `m:f/n`
as that function (at `sourcePc` and `targetPc`). -/
def ImportResolvesExport (core : ssa.SsaProgram) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (m f n : Nat) (callee : ssa.FuncId) (sourcePc targetPc : Nat) :
    Prop :=
  (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m f n = some callee ∧
  (∃ g, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).callee callee = some (g, targetPc) ∧
    g.mod_atom.val = m ∧ g.fun_atom.val = f) ∧
  source.tables.exports m f n = .function sourcePc ∧ program.tables.exports m f n = .function targetPc

end BeamcProofs.Top
