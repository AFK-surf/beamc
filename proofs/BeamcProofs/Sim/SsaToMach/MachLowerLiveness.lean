import BeamcProofs.Sim.SsaToMach.MachLowerInterference
import BeamcProofs.Sim.SsaToMach.MachLowerStackMap
import BeamcProofs.Sim.MachToIsa.Effects

namespace BeamcProofs.Sim.SsaToMach.MachLowerLiveness

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec.Mach
open MachLowerLocations MachLowerInterference PhysMachRegAlloc RegAllocSound MachLowerFrame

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

/-- The register list used by the cold stub must cover the actual across-set
registers. Each planned store and load uses the same save table entry. -/
structure ColdSavePlan (locs : Table) (values : List ssa.ValId) (saved : Slice I32)
    (copies : List (U8 × I32)) : Prop where
  fromTable : ∀ (r : U8) (off : I32), (r, off) ∈ copies →
    saved.val[r.val]? = some off ∧ 0 ≤ off.val
  covers : ∀ id ∈ values, ∀ r, locs.val[id.val]? = some (some (.Reg r)) →
    ∃ off, (r, off) ∈ copies

def saveLiveRegisters (copies : List (U8 × I32)) (m : PhysMach) : PhysMach :=
  physMachWriteMany m (copies.map fun (reg, off) =>
    (.slot off.val.toNat, m.read (physLocToMachLoc (.Reg reg))))

def restoreLiveRegisters (copies : List (U8 × I32)) (m : PhysMach) : PhysMach :=
  physMachWriteMany m (copies.map fun (reg, off) =>
    (physLocToMachLoc (.Reg reg), m.read (.slot off.val.toNat)))

inductive ColdLocation (saved : Slice I32) : witness.PhysLoc → Loc → Prop where
  | spill (off : I32) : ColdLocation saved (.SpillSlot off) (.slot off.val.toNat)
  | register {reg : U8} {off : I32} (lookup : saved.val[reg.val]? = some off)
      (nonnegative : 0 ≤ off.val) : ColdLocation saved (.Reg reg) (.slot off.val.toNat)

/-- The stack-map lookup uses the same slot as the cold save/restore path. -/
theorem cold_stackmap_slot {input : MachLowerStackMap.StackMapInputs} {t : Target}
    {frame : U32} {types : alloc.vec.Vec ssa.ValType}
    (accepted : LocationsOK t frame types input.locations) {id : ssa.ValId} {off : I32}
    (value : MachLowerStackMap.ValueRoot input true id off) :
    ∃ loc, input.locations.val[id.val]? = some (some loc) ∧
      ColdLocation input.saved loc (.slot off.val.toNat) := by
  rcases value with spilled | ⟨reg, located, _, nonnegative, saved⟩
  · exact ⟨_, spilled, .spill off⟩
  · obtain ⟨_, _, valid⟩ := accepted id.val _ located
    rw [saved_register_index (machLocOK_reg_lt_64 valid)] at saved
    exact ⟨_, located, .register saved nonnegative⟩

/-- While the helper or collector owns the registers, each across-set value
is represented in its spill word or its assigned register save word. -/
def ColdPhysLive (locs : Table) (values : List ssa.ValId) (saved : Slice I32)
    (env : SsaEnv UInt64) (m : PhysMach) : Prop :=
  ∀ id ∈ values, ∃ loc slot, locs.val[id.val]? = some (some loc) ∧
    ColdLocation saved loc slot ∧ some (m.read slot) = env id.val

theorem ColdPhysLive.clobber {locs : Table} {values : List ssa.ValId} {saved : Slice I32}
    {env : SsaEnv UInt64} {m : PhysMach} (matching : ColdPhysLive locs values saved env m)
    (newGpr newFpr : Nat → UInt64) :
    ColdPhysLive locs values saved env (physMachClobberRegs m newGpr newFpr) := by
  intro id live
  obtain ⟨loc, slot, atLoc, located, agree⟩ := matching id live
  exact ⟨loc, slot, atLoc, located, by cases located <;> exact agree⟩

private theorem read_write_many {m : PhysMach} {copies : List (Loc × UInt64)}
    {loc : Loc} {value : UInt64}
    (uniform : ∀ v, (loc, v) ∈ copies → v = value)
    (stored : m.read loc = value ∨ ∃ v, (loc, v) ∈ copies) :
    (physMachWriteMany m copies).read loc = value := by
  induction copies generalizing m with
  | nil => simpa [physMachWriteMany] using stored
  | cons copy rest ih =>
    obtain ⟨dest, written⟩ := copy
    change (physMachWriteMany (physMachWriteLoc m dest written) rest).read loc = value
    apply ih (fun v h => uniform v (List.mem_cons_of_mem _ h))
    by_cases same : dest = loc
    · subst dest
      have wrote := uniform written List.mem_cons_self
      left
      cases loc <;> simp [physMachWriteLoc, PhysMach.read, wrote]
    · have keep : (physMachWriteLoc m dest written).read loc = m.read loc := by
        clear uniform stored ih
        have different := Ne.symm same
        cases dest <;> cases loc <;> simp_all [physMachWriteLoc, PhysMach.read]
      rcases stored with old | ⟨v, found⟩
      · exact .inl (keep.trans old)
      · rcases List.mem_cons.mp found with pair | tail
        · exact (same (congrArg Prod.fst pair).symm).elim
        · exact .inr ⟨v, tail⟩

private theorem phys_reg_injective {r q : U8}
    (rFits : r.val < 64) (qFits : q.val < 64)
    (same : physLocToMachLoc (.Reg r) = physLocToMachLoc (.Reg q)) : r = q := by
  simp only [physLocToMachLoc] at same
  split at same <;> split at same <;> simp_all <;> apply UScalar.eq_of_val_eq <;> omega

private theorem save_read_spill {saved : Slice I32} {copies : List (U8 × I32)}
    {layout : MachFrameLayout} (area : RegisterSaveArea layout saved)
    (fromTable : ∀ r off, (r, off) ∈ copies → saved.val[r.val]? = some off ∧ 0 ≤ off.val)
    {off : I32} (below : off.val.toNat + 8 ≤ layout.spillBytes) (m : PhysMach) :
    (saveLiveRegisters copies m).read (.slot off.val.toNat) = m.read (.slot off.val.toNat) := by
  apply read_write_many _ (.inl rfl)
  intro v written
  obtain ⟨⟨reg, slot⟩, member, atSlot⟩ := List.mem_map.mp written
  have ⟨indexed, nonnegative⟩ := fromTable reg slot member
  have range := (area.fits reg.val slot indexed nonnegative).1
  have equals := congrArg Prod.fst atSlot
  simp only [Loc.slot.injEq] at equals
  omega

private theorem save_read_reg (copies : List (U8 × I32)) (m : PhysMach) (reg : U8) :
    (saveLiveRegisters copies m).read (physLocToMachLoc (.Reg reg)) =
      m.read (physLocToMachLoc (.Reg reg)) := by
  apply read_write_many _ (.inl rfl)
  intro v written
  obtain ⟨⟨other, off⟩, _, written⟩ := List.mem_map.mp written
  have same := congrArg Prod.fst written
  simp only [physLocToMachLoc] at same
  split at same <;> cases same

private theorem restore_read_other {copies : List (U8 × I32)} {loc : Loc}
    (untouched : ∀ r off, (r, off) ∈ copies → physLocToMachLoc (.Reg r) ≠ loc)
    (m : PhysMach) :
    (restoreLiveRegisters copies m).read loc = m.read loc := by
  apply read_write_many _ (.inl rfl)
  intro v written
  obtain ⟨⟨reg, off⟩, member, atLoc⟩ := List.mem_map.mp written
  exact (untouched reg off member (congrArg Prod.fst atLoc)).elim

theorem cold_save_live {f : ssa.SsaFunction} {t : Target} {frame : U32} {locs : Table}
    {values : List ssa.ValId} {saved : Slice I32} {copies : List (U8 × I32)}
    {layout : MachFrameLayout} (area : RegisterSaveArea layout saved) (spill : frame.val ≤ layout.spillBytes)
    (locations : LocationsOK t frame f.val_types locs) (plan : ColdSavePlan locs values saved copies)
    {env : SsaEnv UInt64} {m : PhysMach} (before : PhysLive locs values env m) :
    ColdPhysLive locs values saved env (saveLiveRegisters copies m) := by
  intro id live
  obtain ⟨loc, found, matching⟩ := before id live
  cases loc with
  | SpillSlot off =>
    obtain ⟨_, _, accepted⟩ := locations id.val _ found
    have below := spill_disjoint_saveArea spill accepted
    refine ⟨_, _, found, .spill off, ?_⟩
    rw [show physLocToMachLoc (.SpillSlot off) = .slot off.val.toNat from rfl] at matching
    rwa [save_read_spill area plan.fromTable below]
  | Reg reg =>
    obtain ⟨off, written⟩ := plan.covers id live reg found
    obtain ⟨indexed, nonnegative⟩ := plan.fromTable reg off written
    refine ⟨_, _, found, .register indexed nonnegative, ?_⟩
    rw [← matching]
    congr 1
    apply read_write_many
    · intro v member
      obtain ⟨⟨other, slot⟩, savedOther, wrote⟩ := List.mem_map.mp member
      obtain ⟨atOther, otherNonnegative⟩ := plan.fromTable other slot savedOther
      have sameSlot := congrArg Prod.fst wrote
      simp only [Loc.slot.injEq] at sameSlot
      have offsetEq : slot = off := IScalar.eq_of_val_eq (by omega)
      subst slot
      obtain rfl : other = reg := UScalar.eq_of_val_eq (area.unique _ _ off atOther indexed nonnegative)
      exact (congrArg Prod.snd wrote).symm
    · exact .inr ⟨_, List.mem_map_of_mem written⟩

/-- Restore from the actual post-helper save words. This also works when a
collector updated a saved pointer and the SSA environment uses its relocated
value. The restore proof makes no assumption about the clobbered registers. -/
theorem cold_restore_live {locs : Table} {values : List ssa.ValId} {saved : Slice I32}
    {copies : List (U8 × I32)} (plan : ColdSavePlan locs values saved copies)
    (validRegs : ∀ r off, (r, off) ∈ copies → r.val < 64)
    {env : SsaEnv UInt64} {m : PhysMach} (afterGC : ColdPhysLive locs values saved env m) :
    PhysLive locs values env (restoreLiveRegisters copies m) := by
  intro id live
  obtain ⟨loc, slot, found, savedAt, value⟩ := afterGC id live
  refine ⟨loc, found, ?_⟩
  cases savedAt with
  | spill off =>
    change some ((restoreLiveRegisters copies m).read (.slot off.val.toNat)) = env id.val
    rw [restore_read_other _ m]
    · exact value
    · intro r pos _ eq
      simp only [physLocToMachLoc] at eq
      split at eq <;> cases eq
  | @register reg off lookup nonnegative =>
    rw [← value]
    congr 1
    obtain ⟨source, member⟩ := plan.covers id live reg found
    have actual : source = off := Option.some.inj ((plan.fromTable reg source member).1.symm.trans lookup)
    subst source
    apply read_write_many
    · intro v other
      obtain ⟨⟨q, pos⟩, atQ, written⟩ := List.mem_map.mp other
      have same : q = reg := phys_reg_injective (validRegs _ _ atQ) (validRegs _ _ member)
        (congrArg Prod.fst written)
      subst q
      have sameOffset : pos = off := Option.some.inj ((plan.fromTable reg pos atQ).1.symm.trans lookup)
      subst pos
      exact (congrArg Prod.snd written).symm
    · exact .inr ⟨_, List.mem_map_of_mem member⟩

theorem cold_safepoint_classification {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {b i : Usize} {body : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (atBlock : f.blocks.val[b.val]? = some body) (atInstr : body.instrs.val[i.val]? = some ins)
    (cold : mach.is_cold_safepoint f consts webs b i = ok true) :
    BeamcCore.LowerRt.lower_rt.instr_is_safepoint_w f consts webs ins = ok true ∧
      lower_rt.instr_forces_spill_w f webs ins = ok false := by
  have inside : ¬i ≥ body.instrs.len := not_le_of_gt ((List.getElem?_eq_some_iff.mp atInstr).1)
  simp only [mach.is_cold_safepoint, vec_index_at _ _ _ atBlock, bind_ok, ite_eq_right inside,
    vec_index_at _ _ _ atInstr] at cold
  obtain ⟨safe, safeRun, branch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp cold
  cases safe
  · simp at branch
  · have step : (do
        let spills ← lower_rt.instr_forces_spill_w f webs ins
        ok (!spills)) = ok true := by simpa using branch
    obtain ⟨spills, run, accepted⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    cases spills
    · exact ⟨safeRun, run⟩
    · simp at accepted

/-- The real cold point and across set select the save/restore contract.
The frozen selector supplies the register list and its save table. -/
theorem validated_lower_rt_cold_point {low : BeamcCore.Mach.lower_rt.LowFunction}
    {live : lower_rt.Liveness} {webs : lower_rt.BsWebs} {consts : alloc.vec.Vec (Option U64)}
    {t : Target} {w : witness.FuncRegAllocWitness} {locs : Table}
    (liveness : lower_rt.compute_liveness low.ssa = ok live)
    (matchedWebs : lower_rt.bs_webs_impl low.ssa (some live) = ok webs)
    (constants : lower_rt.const_table low.ssa = ok consts)
    (accepted : mach.validate_regalloc_w low.ssa live webs t w = ok (.Ok locs))
    {b i : Usize} {body : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (atBlock : low.ssa.blocks.val[b.val]? = some body) (atInstr : body.instrs.val[i.val]? = some ins)
    (cold : mach.is_cold_safepoint low.ssa consts.deref webs b i = ok true)
    {detail : lower_rt.BlockLive} {across : alloc.vec.Vec ssa.ValId}
    (computed : lower_rt.block_live_detail low.ssa live b = ok detail)
    (liveAcross : lower_rt.across_set low.ssa detail b i = ok across)
    {layout : MachFrameLayout} {saved : Slice I32} {copies : List (U8 × I32)}
    (area : RegisterSaveArea layout saved) (spill : w.frame_size.val ≤ layout.spillBytes)
    (plan : ColdSavePlan locs across.val saved copies)
    (used : ∀ r off, (r, off) ∈ copies → ∃ id ∈ across.val,
      locs.val[id.val]? = some (some (.Reg r))) :
    lower_rt.instr_forces_spill_w low.ssa webs ins = ok false ∧
      lower_rt.across_set low.ssa detail b i = ok across ∧
      InstructionAllocation low.ssa webs locs detail b i ins ∧
      (∀ env m, PhysLive locs across.val env m →
        ColdPhysLive locs across.val saved env (saveLiveRegisters copies m)) ∧
      (∀ env m, ColdPhysLive locs across.val saved env m →
        PhysLive locs across.val env (restoreLiveRegisters copies m)) := by
  obtain ⟨checked, _, detailRun, _, _, instruction, _, _, _⟩ :=
    validated_lower_rt_point liveness matchedWebs constants accepted atBlock atInstr
  cases Result.ok_injective (computed.symm.trans detailRun)
  obtain ⟨_, _, _, locations, _, _⟩ := validate_regalloc_w_sound accepted
  refine ⟨(cold_safepoint_classification atBlock atInstr cold).2, liveAcross, instruction,
    fun _ _ before => cold_save_live area spill locations plan before, ?_⟩
  intro env m savedValues
  apply cold_restore_live plan _ savedValues
  intro reg off member
  obtain ⟨id, _, whereReg⟩ := used reg off member
  obtain ⟨_, _, valid⟩ := locations id.val _ whereReg
  exact machLocOK_reg_lt_64 valid


/-- A cold helper may overwrite both register banks before restoring. A
collecting helper instead supplies the relocated words to cold_restore_live. -/
theorem cold_save_clobber_restore {f : ssa.SsaFunction} {t : Target} {frame : U32}
    {locs : Table} {values : List ssa.ValId} {saved : Slice I32} {copies : List (U8 × I32)}
    {layout : MachFrameLayout} (area : RegisterSaveArea layout saved) (spill : frame.val ≤ layout.spillBytes)
    (accepted : LocationsOK t frame f.val_types locs) (plan : ColdSavePlan locs values saved copies)
    (validRegs : ∀ r off, (r, off) ∈ copies → r.val < 64)
    {env : SsaEnv UInt64} {m : PhysMach} (before : PhysLive locs values env m)
    (newGpr newFpr : Nat → UInt64) :
    PhysLive locs values env (restoreLiveRegisters copies
      (physMachClobberRegs (saveLiveRegisters copies m) newGpr newFpr)) :=
  cold_restore_live plan validRegs ((cold_save_live area spill accepted plan before).clobber newGpr newFpr)


/-- The compare thunk can overwrite its first four argument registers and
its C return register. This is the filter used by `cold_live_bif_cmp_regs`. -/
def bifCmpClobbers (ri : beamc_core.mach.RegInfo) : List U8 :=
  ri.cret :: ri.args.val.take 4

/-- Save exactly the live subset selected by the helper's clobber set. Stores
and reloads use the same offsets as the full cold-save path. -/
structure PartialColdSavePlan (locs : Table) (values : List ssa.ValId) (saved : Slice I32)
    (clobbers : List U8) (copies : List (U8 × I32)) : Prop where
  fromTable : ∀ r off, (r, off) ∈ copies → saved.val[r.val]? = some off ∧ 0 ≤ off.val
  selected : ∀ r off, (r, off) ∈ copies →
    r ∈ clobbers ∧ ∃ id ∈ values, locs.val[id.val]? = some (some (.Reg r))
  covers : ∀ id ∈ values, ∀ r ∈ clobbers, locs.val[id.val]? = some (some (.Reg r)) →
    ∃ off, (r, off) ∈ copies

/-- Non-collecting helpers preserve all frame slots and all registers outside
their clobber set. These are exactly the reads the restore sequence relies on. -/
def PreservesOutsideClobbers (clobbers : List U8) (before after : PhysMach) : Prop :=
  ∀ loc, (∀ r ∈ clobbers, physLocToMachLoc (.Reg r) ≠ loc) →
    after.read loc = before.read loc

theorem cold_partial_save_restore {f : ssa.SsaFunction} {t : Target} {frame : U32}
    {locs : Table} {values : List ssa.ValId} {saved : Slice I32} {copies : List (U8 × I32)}
    {clobbers : List U8} {layout : MachFrameLayout}
    (area : RegisterSaveArea layout saved) (spill : frame.val ≤ layout.spillBytes)
    (accepted : LocationsOK t frame f.val_types locs)
    (plan : PartialColdSavePlan locs values saved clobbers copies)
    (boundedClobbers : ∀ reg ∈ clobbers, reg.val < 64)
    {env : SsaEnv UInt64} {before returned : PhysMach} (live : PhysLive locs values env before)
    (helper : PreservesOutsideClobbers clobbers (saveLiveRegisters copies before) returned) :
    PhysLive locs values env (restoreLiveRegisters copies returned) := by
  have noSlot (off : Nat) (reg : U8) : physLocToMachLoc (.Reg reg) ≠ .slot off := by
    simp only [physLocToMachLoc]
    split <;> simp
  have readSlot (off : Nat) : returned.read (.slot off) = (saveLiveRegisters copies before).read (.slot off) :=
    helper _ (fun r _ => noSlot off r)
  have regFits {id : ssa.ValId} {r : U8} (row : locs.val[id.val]? = some (some (.Reg r))) : r.val < 64 := by
    obtain ⟨_, _, valid⟩ := accepted id.val _ row
    exact machLocOK_reg_lt_64 valid
  have copiesFit (r : U8) (off : I32) (member : (r, off) ∈ copies) : r.val < 64 := by
    obtain ⟨_, id, _, atLoc⟩ := plan.selected r off member
    exact regFits atLoc
  intro id member
  obtain ⟨loc, atLoc, original⟩ := live id member
  cases loc with
  | SpillSlot off =>
    obtain ⟨_, _, valid⟩ := accepted id.val _ atLoc
    have below := spill_disjoint_saveArea spill valid
    refine ⟨_, atLoc, ?_⟩
    change some ((restoreLiveRegisters copies returned).read (.slot off.val.toNat)) = env id.val
    rw [restore_read_other (fun r _ _ => noSlot _ r), readSlot, save_read_spill area plan.fromTable below]
    exact original
  | Reg r =>
    by_cases changed : r ∈ clobbers
    · have single : ColdSavePlan locs [id] saved copies := by
        refine ⟨plan.fromTable, ?_⟩
        intro val selected reg row
        have equal : val = id := List.mem_singleton.mp selected
        subst val
        have equal : reg = r := by
          have same := Option.some.inj (Option.some.inj (row.symm.trans atLoc))
          cases same
          rfl
        subst reg
        exact plan.covers id member r changed atLoc
      have one : PhysLive locs [id] env before := by
        intro other selected
        obtain rfl := List.mem_singleton.mp selected
        exact ⟨_, atLoc, original⟩
      have savedLive := cold_save_live area spill accepted single one
      have afterCall : ColdPhysLive locs [id] saved env returned := by
        intro other selected
        obtain ⟨where_, slot, row, savedAt, sameValue⟩ := savedLive other selected
        refine ⟨where_, slot, row, savedAt, ?_⟩
        cases savedAt <;> rwa [readSlot]
      exact cold_restore_live single copiesFit afterCall id List.mem_cons_self
    · have untouched (reg : U8) (marked : reg ∈ clobbers) (bounded : reg.val < 64) :
          physLocToMachLoc (.Reg reg) ≠ physLocToMachLoc (.Reg r) :=
        fun same => changed (phys_reg_injective bounded (regFits atLoc) same ▸ marked)
      refine ⟨_, atLoc, ?_⟩
      rw [restore_read_other (fun reg off inCopies =>
        untouched reg (plan.selected reg off inCopies).1 (copiesFit reg off inCopies)),
        helper _ (fun reg marked => untouched reg marked (boundedClobbers reg marked)), save_read_reg]
      exact original


theorem bif_cmp_clobbers_bounded {t : Target} {ri : beamc_core.mach.RegInfo}
    (regInfo : mach.reg_info t = ok ri) : ∀ r ∈ bifCmpClobbers ri, r.val < 64 := by
  intro r member
  have inIndices := List.mem_map_of_mem (f := UScalar.val) member
  cases t <;> simp only [mach.reg_info] at regInfo <;> cases Result.ok_injective regInfo <;>
    simp [bifCmpClobbers, beamc_core.mach.X86_REGS, beamc_core.mach.A64_REGS,
      beamc_core.mach.X86_ARGS, beamc_core.mach.A64_ARGS, Array.make, Array.to_slice] at inIndices <;> omega

/-- The production cold point uses its actual across set and the compare
thunk's ABI subset. The non-GC helper preserves unselected locations. -/
theorem validated_lower_rt_bif_cmp_point {low : BeamcCore.Mach.lower_rt.LowFunction}
    {live : lower_rt.Liveness} {webs : lower_rt.BsWebs} {consts : alloc.vec.Vec (Option U64)}
    {t : Target} {w : witness.FuncRegAllocWitness} {locs : Table} {ri : beamc_core.mach.RegInfo}
    (liveness : lower_rt.compute_liveness low.ssa = ok live)
    (matchedWebs : lower_rt.bs_webs_impl low.ssa (some live) = ok webs)
    (constants : lower_rt.const_table low.ssa = ok consts)
    (accepted : mach.validate_regalloc_w low.ssa live webs t w = ok (.Ok locs))
    (regInfo : mach.reg_info t = ok ri)
    {b i : Usize} {body : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (atBlock : low.ssa.blocks.val[b.val]? = some body) (atInstr : body.instrs.val[i.val]? = some ins)
    (cold : mach.is_cold_safepoint low.ssa consts.deref webs b i = ok true)
    {detail : lower_rt.BlockLive} {across : alloc.vec.Vec ssa.ValId}
    (computed : lower_rt.block_live_detail low.ssa live b = ok detail)
    (liveAcross : lower_rt.across_set low.ssa detail b i = ok across)
    {layout : MachFrameLayout} {saved : Slice I32} {copies : List (U8 × I32)}
    (area : RegisterSaveArea layout saved) (spill : w.frame_size.val ≤ layout.spillBytes)
    (plan : PartialColdSavePlan locs across.val saved (bifCmpClobbers ri) copies) :
    lower_rt.instr_forces_spill_w low.ssa webs ins = ok false ∧
      lower_rt.across_set low.ssa detail b i = ok across ∧
      InstructionAllocation low.ssa webs locs detail b i ins ∧
      ∀ env before returned, PhysLive locs across.val env before →
        PreservesOutsideClobbers (bifCmpClobbers ri) (saveLiveRegisters copies before) returned →
        PhysLive locs across.val env (restoreLiveRegisters copies returned) := by
  obtain ⟨_, _, detailRun, _, _, instruction, _, _, _⟩ :=
    validated_lower_rt_point liveness matchedWebs constants accepted atBlock atInstr
  cases Result.ok_injective (computed.symm.trans detailRun)
  obtain ⟨_, _, _, locations, _, _⟩ := validate_regalloc_w_sound accepted
  exact ⟨(cold_safepoint_classification atBlock atInstr cold).2, liveAcross, instruction,
    fun _ _ _ => cold_partial_save_restore area spill locations plan (bif_cmp_clobbers_bounded regInfo)⟩

end BeamcProofs.Sim.SsaToMach.MachLowerLiveness
