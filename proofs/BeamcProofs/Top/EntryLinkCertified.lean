import BeamcProofs.Top.EntryLink
import BeamcProofs.Top.FunctionIds
import BeamcProofs.Top.ProgCheckedStrict
import BeamcProofs.Sim.F0.CertBridgeAssemble

/-! # ENTRY-LINK for a certified build

`entryLink_of_compileSpec` with all three of its named inputs discharged by the certified run itself:
`ids` by E1's `CompileSpec.functionIds` (lift numbers rows by index, no optimizer, lowering keeps
headers), `selId` by P1's `selId_of_compileSpec` (`check_func_cert`, reason 52) and `exportArity`
by E1's fail-closed code 68 (`CertBridge.exportArity_of_strict`) on the run's strict check. -/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top

/-- An export of a certified run calls its function with that function's entry-block arity
(code 68 on the run's strict check). -/
theorem exportArity_of_compileSpec {mode : U64} {raw : List (Slice U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false) :
    ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      st.low.functions.val[g]? = some lf →
      lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length := by
  obtain ⟨_mc, -, strict⟩ := compiled.strictChecked cert linear
  exact BeamcProofs.Sim.F0.CertBridge.exportArity_of_strict strict

/-- **ENTRY-LINK for a certified run**, with no named premise: `ids`, `selId` and `exportArity`
all from the run. -/
theorem entryLink_of_certified {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {raw : List (Slice U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages} {i : MachEvInst}
    (compiled : CompileSpec certifiedMode raw target witness extra st)
    (mirror : StrictMirror target st i)
    {lowered : FullSsa.Program} (hlow : ∃ e, programExt (lowOf st) e funIndex = some lowered)
    {call : ExportedCall} {point : Point} (entered : call.entry lowered = some point)
    {g : Nat} (hg : machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g)
    {fc : FuncCert} (hfc : (certOf mirror (lowOf st)).funcs g = some fc) :
    point = ⟨fc.modAtom, fc.base⟩ ∧ call.args.length = fc.entry.length :=
  entryLink_of_compileSpec compiled mirror compiled.functionIds
    (selId_of_compileSpec compiled certified_certifiedMode cutSwitch_certifiedMode)
    (exportArity_of_compileSpec compiled certified_certifiedMode cutSwitch_certifiedMode) hlow entered hg hfc

end BeamcProofs.Top.General
