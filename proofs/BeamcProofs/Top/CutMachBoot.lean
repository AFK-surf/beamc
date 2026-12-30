import BeamcProofs.Top.CutWholeBootOf
import BeamcProofs.Top.EntryLink
import BeamcProofs.Top.MachSimBoot

/-!
# The boot wiring of the CUT build (COMPOSE-CUT-TRACE, the boot part; G7)

`MachSimBoot.machBoot_wiring` takes a boot split point (`MachBoot`, K2) of a certified run to the
second hop's inputs: `Init`, the function's certificate, `BootOk` and the entry point. It reads
the strict checker's certificate (`certOf` of the strict mirror), which a CUT run does not have.
This file is the same wiring at the CUT build's certificate `certCut` (`Top/CutCtxOf`), whose
record of function `g` is its lowered function's by definition:

* `entryLink_cut`: ENTRY-LINK (`EntryLink.entryLink_of`) at `certCut`;
* `machBoot_wiring_cut`: the wiring, in the shape `machSimAtBoot_of_live` takes.

Named premises, facts of the run's stages that the strict wiring gets from `CompileSpec` at
`CERTIFIED_BUILD`, to be given at `CUT_SWITCH` (`CertifiedRunCut`):
* `ids` (function ids are positions), `lowExports` / `machExports` (the export table is copied:
  `lower_exports`, `select_exports`), `built` (`lowered` is the lowered program's image);
* `selId` / `sameLen`: the selected program has one function per lowered function, of the same id;
* `exportArity`: an export's arity is its function's entry parameter count;
* `ne`: a lowered function has a block; `terms`: its entry parameters are `Term`.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.CutMachBoot

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.Narrow
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programExt programLink_exportId)
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf (certCut cutFuncCert)

variable {W : Type}

/-- **ENTRY-LINK at the CUT certificate**: a call whose lowered entry is `point` and whose export
the selected program resolves to function `g` starts `g`'s record at its base, with as many
arguments as `g` has entry parameters. -/
theorem entryLink_cut
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {st : Stages}
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st))
    (selId : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf → mf.id = lf.ssa.id)
    (lowExports : st.low.exports = st.optimized.exports)
    (machExports : st.mach.exports = st.low.exports)
    (exportArity : ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      st.low.functions.val[g]? = some lf →
      lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length)
    (ne : ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.blocks.val ≠ [])
    {lowered : FullSsa.Program} (hlow : ∃ e, programExt (lowOf st) e funIndex = some lowered)
    {call : ExportedCall} {point : Point} (entered : call.entry lowered = some point)
    {g : Nat} (hg : machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g)
    {fc : FuncCert} (hfc : (certCut st.low (lowOf st)).funcs g = some fc) :
    point = ⟨fc.modAtom, fc.base⟩ ∧ call.args.length = fc.entry.length := by
  obtain ⟨e, built⟩ := hlow
  simp only [certCut, Option.map_eq_some_iff] at hfc
  obtain ⟨lf, hlf, rfl⟩ := hfc
  unfold ExportedCall.entry at entered
  split at entered
  · split at entered
    · rename_i pc exported
      cases entered
      simp only [machFuncOfExport, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨row, hfind, hidx⟩ := hg
      obtain ⟨hid, hm, hn, ha, hmem⟩ := exportId_of_find hfind
      have exportsEq : st.mach.exports.val = (lowOf st).exports.val := by
        rw [machExports, lowExports]; rfl
      rw [exportsEq] at hid
      have hid' : (programLink (funIndex := none) (lowOf st)).exportId call.modAtom call.funAtom
          call.args.length = some row.2.2.2 := by rw [programLink_exportId]; exact hid
      obtain ⟨f, frow, hcallee, hmod⟩ := programExt_export_callee built ids hid' exported
      obtain ⟨hgLen, hgId, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
      simp only [beq_iff_eq] at hgId
      have lowRow : (lowOf st).functions.val[g]? = some lf.ssa := by
        rw [lowOf_functions]
        simp only [fnsOf, List.getElem?_map, hlf, Option.map_some]
      have sameId := selId g _ lf (List.getElem?_eq_getElem hgLen) hlf
      have gIs : g = row.2.2.2.val := by
        rw [← ids g lf.ssa lowRow, ← sameId]; exact hgId
      rw [← gIs] at frow
      rw [lowRow] at frow
      cases frow
      have fxId : lf.ssa.id = row.2.2.2 := UScalar.eq_of_val_eq (by rw [ids g lf.ssa lowRow, gIs])
      have base := (baseOf_spec ids lowRow).1
      rw [fxId, hcallee] at base
      have pcIs : pc = baseOf (lowOf st) lf.ssa := (Prod.mk.inj (Option.some.inj base)).2
      refine ⟨?_, ?_⟩
      · simp only [cutFuncCert, Point.mk.injEq]
        exact ⟨hmod.symm, pcIs⟩
      · obtain ⟨b0, hb0⟩ : ∃ b0, lf.ssa.blocks.val[0]? = some b0 := by
          cases hbl : lf.ssa.blocks.val with
          | nil => exact absurd hbl (ne g lf hlf)
          | cons b bs => exact ⟨b, rfl⟩
        have arity := exportArity row (by rw [← machExports]; exact hmem) g lf b0 hlf fxId hb0
        simp only [cutFuncCert, BeamcProofs.Top.General.entryOf, hb0, Option.map_some, Option.getD_some]
        rw [← ha]; exact arity
    · cases entered
  · cases entered

/-- **The boot wiring of a CUT run** (`machBoot_wiring` at `certCut`): every boot split point and
export entry gives the hop's `Init`, certificate, `BootOk` and entry point. -/
theorem machBoot_wiring_cut
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {st : Stages}
    {i : MachEvInst} {link : Frontend.Linkage} {lowered : FullSsa.Program} {runtime : Runtime W}
    (built : programExt (lowOf st) (linkExternal link) funIndex = some lowered)
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st))
    (sameLen : st.mach.functions.val.length = st.low.functions.val.length)
    (selId : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf → mf.id = lf.ssa.id)
    (lowExports : st.low.exports = st.optimized.exports)
    (machExports : st.mach.exports = st.low.exports)
    (exportArity : ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      st.low.functions.val[g]? = some lf →
      lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length)
    (ne : ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.blocks.val ≠ [])
    (terms : ∀ (g : Nat) (fc : FuncCert), (certCut st.low (lowOf st)).funcs g = some fc →
      EntryParamsTerm fc) :
    ∀ call (process : Process W) s0, MachBoot i st call process s0 → ∀ point,
      call.entry lowered = some point →
      ∃ f fc, Init i.arch i.abi i.prog f s0 ∧
        (certCut st.low (lowOf st)).funcs s0.func = some fc ∧
        BootOk i.arch i.abi i.prog runtime s0 fc process call.args ∧ point = ⟨fc.modAtom, fc.base⟩ := by
  intro call process s0 boot point entered
  obtain ⟨g, hg, init⟩ := boot.init
  have hlt : g < st.low.functions.val.length := sameLen ▸ machFuncOfExport_lt hg
  obtain ⟨fc, hfc⟩ : ∃ fc, (certCut st.low (lowOf st)).funcs g = some fc := by
    simp only [certCut, List.getElem?_eq_getElem hlt, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨hpt, count⟩ := entryLink_cut ids selId lowExports machExports exportArity ne ⟨_, built⟩
    entered hg hfc
  refine ⟨g, fc, init, ?_,
    bootOk_of_entryParamsTerm (terms g fc hfc) count (accepted_of_entry entered) boot.argsRepr
      boot.world boot.mailbox, hpt⟩
  rw [init.1]; exact hfc

end BeamcProofs.Top.CutMachBoot
