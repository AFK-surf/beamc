/-
**`lowHop` for every program** (workstream D): the certified build's `lower_rt` is one
`StageResumable` stage from `p` to `loweredProgram p low` whenever `lower_program_mode` succeeds in a
certified mode, `p` is in the domain of `programExt` under a FunT index table (the same on both sides), every function of `p` sits at its own row
(`FunctionIds`, from the lift: `CompileSpec.optimizedIds`), and no function of `p` sits in a module the
link layer's external table names (`ExternalOutside`). No per-program premise.
-/
import BeamcProofs.Top.FunctionIds

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)

/-- **`lowHop` for every program in the domain** (`DomainShape.lowHop_certified_ext`). -/
theorem lowHop_generic {World : Type}
    (runtime : Runtime World) {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val,
      Sim.SsaToMach.LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    StageResumable runtime external funIndex p (loweredProgram p low) :=
  Sim.SsaToMach.LowerRtProgram.DomainShape.lowHop_certified_ext runtime cert run before outside ids

/-- **`lowHop` from every local fun** (`BOOT-CLOSURE`): the same stage, entered through the fun table. -/
theorem lowHop_local {World : Type}
    (runtime : Runtime World) {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val,
      Sim.SsaToMach.LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    StageLocalResumable runtime external funIndex p (loweredProgram p low) :=
  (Sim.SsaToMach.LowerRtProgram.DomainShape.lowHop_entered_ext runtime cert run before outside ids).2

/-- **`lowHop` preserving explicit `SyncStep`** (`Wall 1 A2`, Lead Option 1). -/
theorem lowHop_generic_sync {World : Type}
    (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val,
      Sim.SsaToMach.LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    StageResumableSync runtime commutes drainPrefix external funIndex p (loweredProgram p low) :=
  Sim.SsaToMach.LowerRtProgram.DomainShape.lowHop_certified_ext_sync runtime cert run before outside ids

/-- **`lowHop` preserving explicit `SyncStep` and `AtSyncChainOf ErasableCheck`** (`Wall 1 A2`). -/
theorem lowHop_generic_syncAt {World : Type}
    (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val,
      Sim.SsaToMach.LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck P
        x.currentModule x.frame.point.pc)
      external funIndex p (loweredProgram p low) :=
  Sim.SsaToMach.LowerRtProgram.DomainShape.lowHop_certified_ext_syncAt runtime cert run before outside ids

end BeamcProofs.Top
