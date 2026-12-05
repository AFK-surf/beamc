import BeamcProofs.Sim.SsaToMach.MachLowerInterference

namespace BeamcProofs.Sim.SsaToMach.MachLowerLiveness

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec.Mach
open MachLowerLocations MachLowerInterference PhysMachRegAlloc RegAllocSound

private abbrev Table := alloc.vec.Vec (Option witness.PhysLoc)

/-- Value agreement on the actual table returned by the Mach validator. -/
def PhysLive (locs : Table) (values : List ssa.ValId) (env : SsaEnv UInt64)
    (m : PhysMach) : Prop :=
  ∀ id ∈ values, ∃ loc, locs.val[id.val]? = some (some loc) ∧
    some (m.read (physLocToMachLoc loc)) = env id.val

theorem phys_live_iff_env {f : ssa.SsaFunction} {t : Target} {frame : U32}
    {locs : Table} (locations : LocationsOK t frame f.val_types locs)
    {values : List ssa.ValId} {env : SsaEnv UInt64} {m : PhysMach} :
    PhysLive locs values env m ↔
      ∀ id ∈ values, ∃ loc, locs.val[id.val]? = some (some loc) ∧
        (physMachToMachEnv m).read loc = env id.val := by
  constructor <;> intro agree id member <;>
    obtain ⟨loc, found, same⟩ := agree id member <;>
    obtain ⟨_, _, valid⟩ := locations id.val loc found
  · exact ⟨loc, found, (physMachToMachEnv_read m valid).trans same⟩
  · exact ⟨loc, found, (physMachToMachEnv_read m valid).symm.trans same⟩

/-- The across-set locations remain readable after the call clobbers both
physical register banks. The caller supplies the pre-call value agreement. -/
theorem across_phys_clobber {locs : Table} {values : List ssa.ValId}
    (spilled : ∀ id ∈ values, InSpillSlot locs id)
    {env : SsaEnv UInt64} {m : PhysMach} (before : PhysLive locs values env m)
    (newGpr newFpr : Nat → UInt64) :
    PhysLive locs values env (physMachClobberRegs m newGpr newFpr) := by
  intro id member
  obtain ⟨off, slot⟩ := spilled id member
  obtain ⟨loc, atLoc, same⟩ := before id member
  have exactSlot : loc = .SpillSlot off := Option.some.inj (Option.some.inj (atLoc.symm.trans slot))
  subst loc
  exact ⟨_, slot, same⟩

/-- Use the extracted LowerRt classifier and the cached analyses used by
native selection. A safepoint may save registers itself. The spill guarantee
applies at a point where production also requests a call-style spill. -/
theorem validated_lower_rt_point {low : BeamcCore.Mach.lower_rt.LowFunction}
    {live : lower_rt.Liveness} {webs : lower_rt.BsWebs} {consts : alloc.vec.Vec (Option U64)}
    {t : Target} {w : witness.FuncRegAllocWitness} {locs : Table}
    (liveness : lower_rt.compute_liveness low.ssa = ok live)
    (matchedWebs : lower_rt.bs_webs_impl low.ssa (some live) = ok webs)
    (constants : lower_rt.const_table low.ssa = ok consts)
    (accepted : mach.validate_regalloc_w low.ssa live webs t w = ok (.Ok locs))
    {b i : Usize} {body : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (atBlock : low.ssa.blocks.val[b.val]? = some body) (atInstr : body.instrs.val[i.val]? = some ins) :
    ∃ detail entry, lower_rt.block_live_detail low.ssa live b = ok detail ∧
      lower_rt.Liveness.live_in live b = ok entry ∧ Noninterfering locs (entry.val ++ body.params.val) ∧
      InstructionAllocation low.ssa webs locs detail b i ins ∧
      (do
        let lv ← lower_rt.compute_liveness low.ssa
        let ws ← lower_rt.bs_webs_impl low.ssa (some lv)
        let cs ← lower_rt.const_table low.ssa
        BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w low.ssa cs.deref ws ins) =
        BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w low.ssa consts.deref webs ins ∧
      (∀ (env : SsaEnv UInt64) (m : PhysMach),
        PhysLive locs (entry.val ++ body.params.val) env m ↔
          ∀ id ∈ entry.val ++ body.params.val, ∃ loc,
            locs.val[id.val]? = some (some loc) ∧ (physMachToMachEnv m).read loc = env id.val) ∧
      (lower_rt.instr_forces_spill_w low.ssa webs ins = ok true →
        ∃ across, lower_rt.across_set low.ssa detail b i = ok across ∧
          ∀ (env : SsaEnv UInt64) (m : PhysMach), PhysLive locs across.val env m →
            ∀ gpr fpr, PhysLive locs across.val env (physMachClobberRegs m gpr fpr)) := by
  obtain ⟨_, _, _, locations, _, blocks⟩ := validate_regalloc_w_sound accepted
  have inside := (List.getElem?_eq_some_iff.mp atBlock).1
  obtain ⟨actual, detail, entry, indexed, computed, liveIn, independent, instructions⟩ :=
    blocks b inside
  have identity : actual = body := Option.some.inj (indexed.symm.trans atBlock)
  subst actual
  have instruction := instructions i ins atInstr
  refine ⟨detail, entry, computed, liveIn, independent, instruction, ?_, fun _ _ => phys_live_iff_env locations, ?_⟩
  · simp only [liveness, matchedWebs, constants, bind_ok]
  · intro forces
    obtain ⟨across, crossed, spilled⟩ := instruction.2 forces
    exact ⟨across, crossed, fun _ _ m gpr fpr => across_phys_clobber spilled m gpr fpr⟩

/-- The count used by the LowerRt stack-map scan and the shared classifier used
by the Mach save-area scan agree at their common instruction. -/
theorem safepoint_count_positive {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {ins : ssa.SsaInstr} {n : U32}
    (counted : BeamcCore.LowerRt.lower_rt.instr_safepoint_count_w f consts webs ins = ok n) :
    BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w f consts webs ins = ok true ↔ 0 < n.val := by
  simp [BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w, counted, UScalar.lt_equiv]

end BeamcProofs.Sim.SsaToMach.MachLowerLiveness
