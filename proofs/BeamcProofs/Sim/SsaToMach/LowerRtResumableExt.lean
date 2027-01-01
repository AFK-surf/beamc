/-
L2 / L3 as program-level stages on `programExt` (L-EXT, L6-2).

`LowerRtResumable.erased_stage` needs the reference translation (`CoreToFullSsa.program`) of both
programs, which no real whole program has once D1 adds extended rows. Here the same hop is built
on the full-form translation from:
* `keep_safe_ext`: the strip omits only erasable check rows of `programExt`;
* `compactExt_eq_of_layout`: the compactions of both sides coincide;
* `compactHop`: the stuttering simulations, which need only `WaitNextKept`.

The stages take `WaitNextKept` of the strip compaction on both sides as a hypothesis
(`ErasedExtPremises`); `LowerRtProgramExt.stripWaitNextKept` proves it for every program from C3's
`waitNextKept_strip_check`, so the hop has no open premise. The exception landings
are kept on both sides by `handlerAt_strip_check` (`afterReductionHeader` skips every runtime check).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtResumable
import BeamcProofs.Sim.SsaToMach.LowerRtKeepSafeExt
import BeamcProofs.Sim.SsaToMach.LowerRtReductionHandlers

namespace BeamcProofs.Sim.SsaToMach.LowerRtResumable

open Spec FullMachine FullSsa
open Opt.FullPassSound
open Opt.FullPassSound.Licm (withBudget)
open LowerRtReductionTrace (compact)
open BeamcProofs.Top (ResumableHop StageEntered SafeHop)
open Aeneas.Std BeamcCore.Opt
open Opt.Extracted
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.Extracted.CoreToFullSsa (programExt handlerAt)
open LowerRtPlacement (RuntimeCheck blockWithoutChecks functionHeader)
open LowerRtReductionLink (EntryAgreement ExternalOutside checkFilter keep_safe_ext
  compactExt_eq_of_layout replacement_at stripEdit strip)

variable {World : Type}

/-- The hypothesis of the ext hop stated here and discharged in `LowerRtProgramExt.stripWaitNextKept`
(from C3's `waitNextKept_strip_check`): the strip compaction keeps the row after every kept wait, on
both sides (`WaitNextKept`). The exception landings are kept by `handlerAt_strip_check`. -/
structure ErasedExtPremises (check : RuntimeCheck) {p : ssa.SsaProgram} {slot : Usize}
    {f : ssa.SsaFunction} (atSlot : p.functions.val[slot.val]? = some f)
    (output : ssa.SsaFunction) (source target : FullSsa.Program) : Prop where
  sourceWait : Compaction.WaitNextKept ((stripEdit (checkFilter check) atSlot).keepPc
    (stripEdit (checkFilter check) atSlot).referenceBase) source
  targetWait : Compaction.WaitNextKept
    ((stripEdit (checkFilter check) (replacement_at atSlot output)).keepPc
      (stripEdit (checkFilter check) (replacement_at atSlot output)).referenceBase) target

/-- `erasedHop` on `programExt`. -/
noncomputable def erasedHopExt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (check : RuntimeCheck) (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target)
    (premises : ErasedExtPremises check atSlot output source target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement check atSlot output s t) :
    ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t s :=
  compactHop runtime premises.sourceWait premises.targetWait
    (keep_safe_ext check atSlot before) (keep_safe_ext check (replacement_at atSlot output) after)
    (compactExt_eq_of_layout (checkFilter check) atSlot shape
      (LowerRtReductionLink.handlerAt_strip_check check f)
      (LowerRtReductionLink.handlerAt_strip_check check output) outside before after) initial

/-- `erasedHopExt` with `SyncStep` commutation (`ResumableHopSync`). -/
noncomputable def erasedHopExtSync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (check : RuntimeCheck) (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target)
    (premises : ErasedExtPremises check atSlot output source target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement check atSlot output s t) :
    BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime target) (FullSsa.step runtime source) t s :=
  compactHopSync runtime premises.sourceWait premises.targetWait
    (keep_safe_ext check atSlot before) (keep_safe_ext check (replacement_at atSlot output) after)
    (compactExt_eq_of_layout (checkFilter check) atSlot shape
      (LowerRtReductionLink.handlerAt_strip_check check f)
      (LowerRtReductionLink.handlerAt_strip_check check output) outside before after) initial

/-- `erased_stage` on `programExt`. -/
theorem erased_stage_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (check : RuntimeCheck) (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target)
    (premises : ErasedExtPremises check atSlot output source target) :
    StageEntered runtime external funIndex p (replaceFunction p slot output) := by
  have code := compactExt_eq_of_layout (checkFilter check) atSlot shape
    (LowerRtReductionLink.handlerAt_strip_check check f)
    (LowerRtReductionLink.handlerAt_strip_check check output) outside before after
  refine ⟨⟨source, target, before, after, ?_, ?_, ?_, ?_⟩, source, target, before, after, ?_, ?_⟩
  · simpa only [compact, Compaction.apply] using congrArg FullSsa.Program.atomTable code
  · have := congrArg (fun P : FullSsa.Program => funSignatures P.funs) code
    simpa only [compact_signatures] using this
  · intro call
    have := congrArg (fun P : FullSsa.Program => (call.entry P).isSome) code
    simpa only [compact_entry, Option.isSome_map] using this
  · intro call process s t _ _ hs ht _
    have same := congrArg call.entry code
    rw [compact_entry, compact_entry, ht, hs] at same
    simp only [Option.map_some, Option.some.injEq] at same
    refine ⟨erasedHopExt check runtime atSlot shape outside before after premises ?_⟩
    exact congrArg (fun pt => State.initial pt { process with reds := 0 } call.args) same
  · have := congrArg (fun P : FullSsa.Program => funSignatures P.funs) code
    simpa only [compact_signatures] using this
  · intro m i eS eT process args hs ht _
    have same := congrArg (fun P : FullSsa.Program => P.funs m i) code
    simp only [compact, Compaction.apply, PcLayout.closures, ht, hs, Option.map_some, Option.some.injEq] at same
    refine ⟨erasedHopExt check runtime atSlot shape outside before after premises ?_⟩
    exact congrArg (fun e : LocalFunEntry => State.initial ⟨m, e.pc⟩ { process with reds := 0 } args) same

/-- **L2** at the program level, on `programExt`. -/
theorem inserted_stage_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f withReds : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (inserted : BeamcCore.LowerRt.lower_rt.insert_cycle_reductions f = .ok withReds)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot withReds) external funIndex = some target)
    (premises : ErasedExtPremises .reductions atSlot withReds source target) :
    StageEntered runtime external funIndex p (replaceFunction p slot withReds) :=
  erased_stage_ext .reductions runtime atSlot (LowerRtPlacement.insert_cycle_reductions_layout inserted)
    outside before after premises

/-- **L3** at the program level, on `programExt`. -/
theorem rebuilt_stage_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f rebuilt : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (ran : LowerRtPlacement.rebuildHeapChecks f = .ok (.Ok rebuilt))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot rebuilt) external funIndex = some target)
    (premises : ErasedExtPremises .heap atSlot rebuilt source target) :
    StageEntered runtime external funIndex p (replaceFunction p slot rebuilt) :=
  erased_stage_ext .heap runtime atSlot (LowerRtPlacement.rebuild_heap_checks_layout ran)
    outside before after premises

/-- `erased_stage_ext` with `SyncStep` commutation (`StageResumableSync`). -/
theorem erased_stage_ext_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (check : RuntimeCheck) (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target)
    (premises : ErasedExtPremises check atSlot output source target) :
    BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex p
      (replaceFunction p slot output) := by
  have code := compactExt_eq_of_layout (checkFilter check) atSlot shape
    (LowerRtReductionLink.handlerAt_strip_check check f)
    (LowerRtReductionLink.handlerAt_strip_check check output) outside before after
  refine ⟨source, target, before, after, ?_, ?_, ?_, ?_⟩
  · simpa only [compact, Compaction.apply] using congrArg FullSsa.Program.atomTable code
  · have := congrArg (fun P : FullSsa.Program => funSignatures P.funs) code
    simpa only [compact_signatures] using this
  · intro call
    have := congrArg (fun P : FullSsa.Program => (call.entry P).isSome) code
    simpa only [compact_entry, Option.isSome_map] using this
  · intro call process s t _ _ hs ht _
    have same := congrArg call.entry code
    rw [compact_entry, compact_entry, ht, hs] at same
    simp only [Option.map_some, Option.some.injEq] at same
    refine ⟨erasedHopExtSync check runtime atSlot shape outside before after premises ?_⟩
    exact congrArg (fun pt => State.initial pt { process with reds := 0 } call.args) same

/-- **L2** with `SyncStep` commutation, on `programExt`. -/
theorem inserted_stage_ext_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f withReds : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (inserted : BeamcCore.LowerRt.lower_rt.insert_cycle_reductions f = .ok withReds)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot withReds) external funIndex = some target)
    (premises : ErasedExtPremises .reductions atSlot withReds source target) :
    BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex p
      (replaceFunction p slot withReds) :=
  erased_stage_ext_sync .reductions runtime atSlot (LowerRtPlacement.insert_cycle_reductions_layout inserted)
    outside before after premises

/-- **L3** with `SyncStep` commutation, on `programExt`. -/
theorem rebuilt_stage_ext_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f rebuilt : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (ran : LowerRtPlacement.rebuildHeapChecks f = .ok (.Ok rebuilt))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot rebuilt) external funIndex = some target)
    (premises : ErasedExtPremises .heap atSlot rebuilt source target) :
    BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex p
      (replaceFunction p slot rebuilt) :=
  erased_stage_ext_sync .heap runtime atSlot (LowerRtPlacement.rebuild_heap_checks_layout ran)
    outside before after premises

/-- `erasedHopExtSync` paired with `AtSyncChainOf ErasableCheck` preservation. -/
theorem erasedHopExtSyncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (check : RuntimeCheck) (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target)
    (premises : ErasedExtPremises check atSlot output source target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement check atSlot output s t) :
    ∃ low : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime target) (FullSsa.step runtime source) t s,
      ∀ {u v}, low.hop.sim.related u v →
        BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck target u.currentModule u.frame.point.pc →
        BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck source v.currentModule v.frame.point.pc :=
  compactHopSyncAt runtime premises.sourceWait premises.targetWait
    (keep_safe_ext check atSlot before) (keep_safe_ext check (replacement_at atSlot output) after)
    (compactExt_eq_of_layout (checkFilter check) atSlot shape
      (LowerRtReductionLink.handlerAt_strip_check check f)
      (LowerRtReductionLink.handlerAt_strip_check check output) outside before after) initial

/-- `erased_stage_ext_sync` preserving `AtSyncChainOf ErasableCheck`. -/
theorem erased_stage_ext_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (check : RuntimeCheck) (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target)
    (premises : ErasedExtPremises check atSlot output source target) :
    BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
      external funIndex p (replaceFunction p slot output) := by
  have code := compactExt_eq_of_layout (checkFilter check) atSlot shape
    (LowerRtReductionLink.handlerAt_strip_check check f)
    (LowerRtReductionLink.handlerAt_strip_check check output) outside before after
  refine ⟨source, target, before, after, ?_, ?_, ?_, ?_⟩
  · simpa only [compact, Compaction.apply] using congrArg FullSsa.Program.atomTable code
  · have := congrArg (fun P : FullSsa.Program => funSignatures P.funs) code
    simpa only [compact_signatures] using this
  · intro call
    have := congrArg (fun P : FullSsa.Program => (call.entry P).isSome) code
    simpa only [compact_entry, Option.isSome_map] using this
  · intro call process s t _ _ hs ht _
    have same := congrArg call.entry code
    rw [compact_entry, compact_entry, ht, hs] at same
    simp only [Option.map_some, Option.some.injEq] at same
    exact erasedHopExtSyncAt check runtime atSlot shape outside before after premises
      (congrArg (fun pt => State.initial pt { process with reds := 0 } call.args) same)

/-- **L2** with `SyncStep` commutation + `AtSyncChainOf ErasableCheck` preservation, on `programExt`. -/
theorem inserted_stage_ext_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f withReds : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (inserted : BeamcCore.LowerRt.lower_rt.insert_cycle_reductions f = .ok withReds)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot withReds) external funIndex = some target)
    (premises : ErasedExtPremises .reductions atSlot withReds source target) :
    BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
      external funIndex p (replaceFunction p slot withReds) :=
  erased_stage_ext_syncAt .reductions runtime atSlot (LowerRtPlacement.insert_cycle_reductions_layout inserted)
    outside before after premises

/-- **L3** with `SyncStep` commutation + `AtSyncChainOf ErasableCheck` preservation, on `programExt`. -/
theorem rebuilt_stage_ext_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {slot : Usize} {f rebuilt : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (ran : LowerRtPlacement.rebuildHeapChecks f = .ok (.Ok rebuilt))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot rebuilt) external funIndex = some target)
    (premises : ErasedExtPremises .heap atSlot rebuilt source target) :
    BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
      external funIndex p (replaceFunction p slot rebuilt) :=
  erased_stage_ext_syncAt .heap runtime atSlot (LowerRtPlacement.rebuild_heap_checks_layout ran)
    outside before after premises

end BeamcProofs.Sim.SsaToMach.LowerRtResumable
