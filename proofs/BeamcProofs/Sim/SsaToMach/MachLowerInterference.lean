import BeamcProofs.Sim.SsaToMach.MachLowerDefinitions
import BeamcProofs.Sim.SsaToMach.MachLowerStamps

namespace BeamcProofs.Sim.SsaToMach.MachLowerInterference

open Aeneas Aeneas.Std Result ControlFlow WP
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success)
open MachLowerStamps

private abbrev Table := alloc.vec.Vec (Option witness.PhysLoc)

def InSpillSlot (locs : Table) (id : ssa.ValId) : Prop :=
  ∃ offset, locs.val[id.val]? = some (some (.SpillSlot offset))

/-- A live value can survive a call in a spill slot or in a callee-saved
register. Bit-syntax match-state webs still require a spill slot. -/
def CallPreserved (target : Target) (webs : lower_rt.BsWebs) (locs : Table)
    (id : ssa.ValId) : Prop :=
  InSpillSlot locs id ∨ ∃ r, locs.val[id.val]? = some (some (.Reg r)) ∧
    mach.is_csr target r = ok true ∧ lower_rt.BsWebs.of webs id = ok lower_rt.BS_WEB_NONE

private theorem call_preserved_location_sound {target : Target} {webs : lower_rt.BsWebs}
    {locs : Table} {id : ssa.ValId} {loc : Option witness.PhysLoc}
    (assigned : locs.val[id.val]? = some loc)
    (accepted : mach.call_preserved_location target webs id loc = ok true) :
    CallPreserved target webs locs id := by
  cases loc with
  | none => cases Result.ok_injective accepted
  | some loc =>
    cases loc with
    | SpillSlot off => exact Or.inl ⟨off, assigned⟩
    | Reg r =>
      simp only [mach.call_preserved_location] at accepted
      obtain ⟨csr, saved, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
      cases csr
      · cases Result.ok_injective accepted
      · simp only [eq_self, ite_true] at accepted
        obtain ⟨web, read, accepted⟩ := (bind_eq_ok _ _ _).mp accepted
        have noWeb : web = lower_rt.BS_WEB_NONE := of_decide_eq_true (Result.ok_injective accepted)
        exact Or.inr ⟨r, assigned, saved, by simpa only [noWeb] using read⟩

theorem all_call_preserved_sound {target : Target} {webs : lower_rt.BsWebs}
    {locs : Table} {values : Slice ssa.ValId}
    (run : mach.all_call_preserved target webs locs values = ok true) :
    ∀ id ∈ values.val, CallPreserved target webs locs id := by
  unfold mach.all_call_preserved mach.all_call_preserved_loop at run
  refine loop_success _
    (fun (flag, k) => flag = true → ∀ i < k.val, ∀ id,
      values.val[i]? = some id → CallPreserved target webs locs id)
    (fun flag => flag = true → ∀ id ∈ values.val, CallPreserved target webs locs id)
    ?_ ?_ _ _ (by simp) run rfl
  · rintro ⟨flag, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.all_call_preserved_loop.body, lift, bind_ok] at step
    split at step
    · obtain ⟨id, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨loc, assigned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, accepted, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      obtain ⟨prior, acceptedTrue⟩ := Bool.and_eq_true_iff.mp good
      intro i latest v read
      have inc := add1_ok _ _ advance
      change i < nextIndex.val at latest
      by_cases old : i < k.val
      · exact invariant prior i old v read
      · have equal : i = k.val := by omega
        subst i
        obtain ⟨inside, found⟩ := sidx_ok _ _ _ atIndex
        rw [List.getElem?_eq_getElem inside, ← found] at read
        cases Option.some.inj read
        obtain ⟨inside, atSlot⟩ := vidx_ok _ _ _ assigned
        apply call_preserved_location_sound _ (acceptedTrue ▸ accepted)
        rw [← cast_usize id, List.getElem?_eq_getElem inside, ← atSlot]
    · cases Result.ok_injective step
  · rintro ⟨flag, k⟩ final invariant step
    simp only [mach.all_call_preserved_loop.body, lift, bind_ok] at step
    split at step
    · iterate 4
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < values.val.length at outside
      intro good id included
      obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp included
      have inside := (List.getElem?_eq_some_iff.mp read).1
      exact invariant good i (by omega) id read

private def CheckedBlock (f : ssa.SsaFunction) (live : lower_rt.Liveness) (webs : lower_rt.BsWebs)
    (target : Target) (locs : Table) (b : Usize) : Prop :=
  ∃ before after, mach.validate_block f live webs target locs before b = ok (true, after)

theorem validate_loop_calls {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {target : Target} {locs : Table} {stamp : mach.Stamp}
    (run : mach.validate_regalloc_w_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types live webs target locs true 0#usize stamp = ok true) :
    ∀ b : Usize, b.val < f.blocks.val.length → CheckedBlock f live webs target locs b := by
  unfold mach.validate_regalloc_w_loop2 at run
  refine loop_success _
    (fun (flag, k, _) => flag = true → ∀ b : Usize, b.val < k.val →
      CheckedBlock f live webs target locs b)
    (fun flag => flag = true → ∀ b : Usize, b.val < f.blocks.val.length →
      CheckedBlock f live webs target locs b)
    ?_ ?_ _ _ (by simp) run rfl
  · rintro ⟨flag, k, priorStamp⟩ ⟨next, nextIndex, nextStamp⟩ invariant step
    simp only [mach.validate_regalloc_w_loop2.body] at step
    split at step
    · obtain ⟨⟨blockOk, afterStamp⟩, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      change (if blockOk then ok flag else ok false) >>= _ = _ at step
      obtain ⟨_, joined, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change next = true at good
      by_cases accepted : blockOk = true
      · simp only [ite_eq_left accepted] at joined
        have prior := (Result.ok_injective joined).trans good
        intro b latest
        have inc := add1_ok _ _ advance
        change b.val < nextIndex.val at latest
        by_cases old : b.val < k.val
        · exact invariant prior b old
        · have equal : b = k := UScalar.eq_of_val_eq (by omega)
          subst b
          cases f
          exact ⟨priorStamp, nextStamp, accepted ▸ checked⟩
      · simp only [ite_eq_right accepted] at joined
        exact False.elim (Bool.false_ne_true ((Result.ok_injective joined).trans good))
    · cases Result.ok_injective step
  · rintro ⟨flag, k, priorStamp⟩ final invariant step
    simp only [mach.validate_regalloc_w_loop2.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < f.blocks.val.length at outside
      exact fun good b inside => invariant good b (by omega)

/-- All values in a list have locations and each pair uses different locations. -/
def Noninterfering (locs : Table) (values : List ssa.ValId) : Prop :=
  (∀ id ∈ values, MachLowerDefinitions.HasLocation locs id) ∧
    values.Pairwise (fun a b => locationOf locs a ≠ locationOf locs b)

private theorem StampScan.noninterfering {locs : Table} {values : List ssa.ValId}
    {before after : mach.Stamp} (scanned : StampScan locs values before after) :
    Noninterfering locs values := by
  refine ⟨?_, scanned.distinct⟩
  intro id member
  obtain ⟨loc, found, _, _⟩ := scanned.added id member
  unfold locationOf at found
  cases read : locs.val[id.val]? with
  | none => rw [read] at found; cases found
  | some row => exact ⟨loc, congrArg some (by simpa [read] using found) ▸ read⟩

def InstructionAllocation (f : ssa.SsaFunction) (webs : lower_rt.BsWebs) (target : Target) (locs : Table)
    (detail : lower_rt.BlockLive) (block column : Usize) (ins : ssa.SsaInstr) : Prop :=
  (∃ defs, lower_rt.instr_defs ins (alloc.vec.Vec.new _) = ok defs ∧
    (defs.val ≠ [] → ∃ fallThrough side liveAcross,
      lower_rt.BlockLive.after detail column = ok fallThrough ∧
      lower_rt.BlockLive.side detail column = ok side ∧
      lower_rt.union_sorted fallThrough side = ok liveAcross ∧
      Noninterfering locs (nondefinitions liveAcross.val defs.val ++ defs.val))) ∧
  (lower_rt.instr_forces_spill_w f webs ins = ok true →
    ∃ across, lower_rt.across_set f detail block column = ok across ∧
      ∀ id ∈ across.val, CallPreserved target webs locs id)

private theorem validate_instruction_scan {f : ssa.SsaFunction} {webs : lower_rt.BsWebs}
    {target : Target} {locs : Table} {detail : lower_rt.BlockLive} {b : Usize} {initial final : mach.Stamp}
    {body : alloc.vec.Vec ssa.SsaInstr} {entryOk : Bool}
    (run : mach.validate_block_loop f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types webs target locs initial b body detail
      entryOk 0#usize = ok (true, final)) :
    entryOk = true ∧ ∀ (i : Usize) ins, body.val[i.val]? = some ins →
      InstructionAllocation f webs target locs detail b i ins := by
  unfold mach.validate_block_loop at run
  refine loop_success _
    (fun (_, flag, k) => flag = true → entryOk = true ∧
      ∀ (i : Usize), i.val < k.val → ∀ ins, body.val[i.val]? = some ins →
        InstructionAllocation f webs target locs detail b i ins)
    (fun (flag, _) => flag = true → entryOk = true ∧
      ∀ (i : Usize) ins, body.val[i.val]? = some ins →
        InstructionAllocation f webs target locs detail b i ins)
    ?_ ?_ _ _ (fun good => ⟨good, by simp⟩) run rfl
  · rintro ⟨stamp, flag, k⟩ ⟨next, nextFlag, nextIndex⟩ invariant step
    simp only [mach.validate_block_loop.body] at step
    split at step
    · obtain ⟨ins, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨defs, collected, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨empty, isEmpty, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨outStamp, liveOk⟩, tested, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨requiresSpill, requirement, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, spillCheck, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change nextFlag = true at good
      subst nextFlag
      have requirement' : lower_rt.instr_forces_spill_w f webs ins = ok requiresSpill := by
        cases f
        exact requirement
      have spillEvidence : liveOk = true ∧ (lower_rt.instr_forces_spill_w f webs ins = ok true →
          ∃ across, lower_rt.across_set f detail b k = ok across ∧
            ∀ id ∈ across.val, CallPreserved target webs locs id) := by
        by_cases required : requiresSpill = true
        · simp only [ite_eq_left required] at spillCheck
          obtain ⟨across, tracked, spillCheck⟩ := (bind_eq_ok _ _ _).mp spillCheck
          obtain ⟨stored, checked, spillCheck⟩ := (bind_eq_ok _ _ _).mp spillCheck
          by_cases goodSlots : stored = true
          · simp only [ite_eq_left goodSlots] at spillCheck
            refine ⟨Result.ok_injective spillCheck, fun _ => ⟨across, ?_, ?_⟩⟩
            · cases f
              exact tracked
            · simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using
                all_call_preserved_sound (values := across.deref) (goodSlots ▸ checked)
          · simp only [ite_eq_right goodSlots] at spillCheck
            cases Result.ok_injective spillCheck
        · simp only [ite_eq_right required] at spillCheck
          exact ⟨Result.ok_injective spillCheck, fun actual =>
            False.elim (required (Result.ok_injective (requirement'.symm.trans actual)))⟩
      have interference : flag = true ∧
          (defs.val ≠ [] → ∃ fallThrough side liveAcross,
            lower_rt.BlockLive.after detail k = ok fallThrough ∧
            lower_rt.BlockLive.side detail k = ok side ∧
            lower_rt.union_sorted fallThrough side = ok liveAcross ∧
            Noninterfering locs (nondefinitions liveAcross.val defs.val ++ defs.val)) := by
        by_cases noDefs : empty = true
        · simp only [ite_eq_left noDefs] at tested
          have join := Prod.mk.inj (Result.ok_injective tested)
          refine ⟨join.2.trans spillEvidence.1, fun nonempty => False.elim (nonempty ?_)⟩
          rw [noDefs] at isEmpty
          simpa [alloc.vec.Vec.is_empty] using isEmpty
        · simp only [ite_eq_right noDefs] at tested
          obtain ⟨fall, fallThrough, tested⟩ := (bind_eq_ok _ _ _).mp tested
          obtain ⟨side, sideExit, tested⟩ := (bind_eq_ok _ _ _).mp tested
          obtain ⟨across, union, tested⟩ := (bind_eq_ok _ _ _).mp tested
          obtain ⟨_, _, tested⟩ := (bind_eq_ok _ _ _).mp tested
          obtain ⟨⟨passed, middle⟩, stampedLive, tested⟩ := (bind_eq_ok _ _ _).mp tested
          obtain ⟨⟨passedDefs, _⟩, stampedDefs, tested⟩ := (bind_eq_ok _ _ _).mp tested
          have passedAll := (Prod.mk.inj (Result.ok_injective tested)).2.trans spillEvidence.1
          obtain ⟨prior, both⟩ := Bool.and_eq_true_iff.mp passedAll
          obtain ⟨goodLive, goodDefs⟩ := Bool.and_eq_true_iff.mp both
          have liveScan := stamp_set_sound (goodLive ▸ stampedLive)
          have defScan := stamp_vals_sound (goodDefs ▸ stampedDefs)
          have distinct := StampScan.noninterfering (liveScan.append defScan)
          exact ⟨prior, fun _ => ⟨fall, side, across, fallThrough, sideExit, union, by
            simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using distinct⟩⟩
      obtain ⟨original, earlier⟩ := invariant interference.1
      refine ⟨original, ?_⟩
      intro i latest atIns read
      have inc := add1_ok _ _ advance
      change i.val < nextIndex.val at latest
      by_cases prior : i.val < k.val
      · exact earlier i prior atIns read
      · have equal : i = k := UScalar.eq_of_val_eq (by omega)
        subst i
        obtain ⟨inside, chosen⟩ := vidx_ok _ _ _ selected
        rw [List.getElem?_eq_getElem inside, ← chosen] at read
        cases Option.some.inj read
        exact ⟨⟨defs, collected, interference.2⟩, spillEvidence.2⟩
    · cases Result.ok_injective step
  · rintro ⟨stamp, flag, k⟩ ⟨flag', after⟩ invariant step
    simp only [mach.validate_block_loop.body] at step
    split at step
    · iterate 7
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < body.val.length at outside
      intro good
      obtain ⟨original, earlier⟩ := invariant good
      refine ⟨original, fun i ins read => earlier i ?_ ins read⟩
      have inside := (List.getElem?_eq_some_iff.mp read).1
      omega

/-- For the actual block liveness data, entry parameters do not overlap
live-in values, instruction definitions do not overlap live-after or
side-exit values, and across-call values use call-preserved locations. -/
def BlockAllocation (f : ssa.SsaFunction) (live : lower_rt.Liveness) (webs : lower_rt.BsWebs)
    (target : Target) (locs : Table) (b : Usize) : Prop :=
  ∃ body detail onEntry,
    f.blocks.val[b.val]? = some body ∧
    lower_rt.block_live_detail f live b = ok detail ∧ lower_rt.Liveness.live_in live b = ok onEntry ∧
    Noninterfering locs (onEntry.val ++ body.params.val) ∧
    ∀ (i : Usize) ins, body.instrs.val[i.val]? = some ins →
      InstructionAllocation f webs target locs detail b i ins

theorem validate_block_sound {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {target : Target} {locs : Table} {b : Usize} {before after : mach.Stamp}
    (run : mach.validate_block f live webs target locs before b = ok (true, after)) :
    BlockAllocation f live webs target locs b := by
  simp only [mach.validate_block, lift, bind_ok] at run
  obtain ⟨body, readBlock, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨detail, blockLive, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨onEntry, inBlock, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨liveOk, _⟩, stampedLive, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨paramsOk, _⟩, stampedParams, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨entryOk, instructions⟩ := validate_instruction_scan run
  obtain ⟨acceptedLive, acceptedParams⟩ := Bool.and_eq_true_iff.mp entryOk
  have entry := (stamp_set_sound (acceptedLive ▸ stampedLive)).append
    (stamp_vals_sound (acceptedParams ▸ stampedParams))
  obtain ⟨inside, actual⟩ := vidx_ok _ _ _ readBlock
  have empty : (Std.Array.empty ssa.ValId).val = [] := rfl
  exact ⟨body, detail, onEntry, by rw [List.getElem?_eq_getElem inside, ← actual],
    blockLive, inBlock, by
      simpa [nondefinitions, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val,
        Array.to_slice, empty] using StampScan.noninterfering entry,
    instructions⟩

/-- Success of the production validator discharges location, definition,
interference, and across-safepoint obligations on the checked liveness sets. -/
theorem validate_regalloc_w_sound {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : Table} (run : mach.validate_regalloc_w f live webs t w = ok (.Ok locs)) :
    w.func = f.id ∧ w.frame_size.val % 8 = 0 ∧ w.frame_size ≤ mach.MAX_SPILL_BYTES ∧
    MachLowerLocations.LocationsOK t w.frame_size f.val_types locs ∧
    (∀ (b : Nat) body, f.blocks.val[b]? = some body →
      MachLowerDefinitions.BlockDefinitionsLocated locs body) ∧
    ∀ b : Usize, b.val < f.blocks.val.length → BlockAllocation f live webs t locs b := by
  obtain ⟨same, aligned, frame, _, _, _, _, _, _, _, blocks⟩ :=
    MachLowerLocations.validate_regalloc_w_checks run
  refine ⟨same, aligned, frame, MachLowerLocations.validate_regalloc_w_locations run,
    MachLowerDefinitions.validate_regalloc_w_definitions run, fun b inside => ?_⟩
  obtain ⟨_, _, checked⟩ := validate_loop_calls blocks b inside
  exact validate_block_sound checked

end BeamcProofs.Sim.SsaToMach.MachLowerInterference
