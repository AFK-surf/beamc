import BeamcCore.Mach.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc

namespace BeamcProofs.Sim.SsaToMach.MachLowerSafepoints

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach beamc_core
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Ssa (cast_usize)
open BeamcProofs.Opt.Escape (loop_success)

/-- The first visit to a match-state web records its frame slot. Later visits
keep the roots already emitted and leave its seen bit set. -/
theorem record_match_root_location {before after : alloc.vec.Vec abi.StackMapRoot}
    {seen seen' : Slice Bool} {webBase web : U32}
    (run : mach.record_match_root before seen webBase web = ok (after, seen')) :
    if web = lower_rt.BS_WEB_NONE then after = before ∧ seen' = seen else
      ∃ previous, seen.val[web.val]? = some previous ∧
        seen'.val = seen.val.set web.val true ∧
        if previous then after = before else
          ∃ offset : U32, offset.val = webBase.val + 32 * web.val ∧
            after.val = before.val ++
              [⟨.StackSlot, .BinaryMatchBase, UScalar.hcast .I16 offset⟩] := by
  simp only [mach.record_match_root, lift, bind_ok] at run
  by_cases sentinel : web = lower_rt.BS_WEB_NONE
  · simp only [ite_eq_left sentinel] at run ⊢
    cases Result.ok_injective run
    exact ⟨rfl, rfl⟩
  · simp only [ite_eq_right sentinel] at run ⊢
    obtain ⟨previous, read, rest⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, previousAt⟩ := sidx_ok _ _ _ read
    have found : seen.val[web.val]? = some previous := by
      rw [← cast_usize web, List.getElem?_eq_getElem inside, ← previousAt]
    have update : seen.index_mut_usize (UScalar.cast .Usize web) =
        ok (previous, seen.set (UScalar.cast .Usize web)) := by
      simp [Slice.index_mut_usize, read]
    rw [update, bind_ok] at rest
    refine ⟨previous, found, ?_⟩
    by_cases recorded : previous = true
    · simp only [ite_eq_left recorded] at rest ⊢
      cases Result.ok_injective rest
      exact ⟨by simp [Slice.set_val_eq], rfl⟩
    · simp only [ite_eq_right recorded] at rest ⊢
      obtain ⟨delta, multiplied, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨offset, added, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, pushed, finished⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective finished
      have mulVal := UScalar.mul_equiv 32#u32 web
      have addVal := UScalar.add_equiv webBase delta
      change (32#u32).mul web = ok delta at multiplied
      rw [multiplied] at mulVal
      rw [added] at addVal
      simp at mulVal addVal
      exact ⟨by simp [Slice.set_val_eq], offset, by omega, push_ok _ _ _ pushed⟩

/-- A newly recorded match root is at its 32-byte layout slot, within the frame. -/
theorem record_match_root_frame {before after : alloc.vec.Vec abi.StackMapRoot}
    {seen seen' : Slice Bool} {webBase web : U32}
    (layout : PhysMachRegAlloc.MachFrameLayout) (base : webBase.val = layout.webBase)
    (inLayout : web.val < layout.webCount) (real : web ≠ lower_rt.BS_WEB_NONE)
    (first : seen.val[web.val]? = some false)
    (run : mach.record_match_root before seen webBase web = ok (after, seen')) :
    ∃ offset : U32, offset.val = layout.webSlotOff web.val ∧
      offset.val + 32 ≤ layout.totalFrame ∧
      after.val = before.val ++ [⟨.StackSlot, .BinaryMatchBase, UScalar.hcast .I16 offset⟩] := by
  have specified := record_match_root_location run
  rw [ite_eq_right real] at specified
  obtain ⟨previous, found, _, specified⟩ := specified
  have previousEq := Option.some.inj (found.symm.trans first)
  subst previous
  obtain ⟨offset, atSlot, appended⟩ := specified
  have bound := layout.fits
  simp only [PhysMachRegAlloc.MachFrameLayout.webBase,
    PhysMachRegAlloc.MachFrameLayout.stackBase] at base
  exact ⟨offset, by simp [PhysMachRegAlloc.MachFrameLayout.webSlotOff,
    PhysMachRegAlloc.MachFrameLayout.webBase, PhysMachRegAlloc.MachFrameLayout.stackBase, atSlot, base],
    by omega, appended⟩

/-- Without a callee-saved register at this input location, a retained root
is written at its spill offset or at a cold-path register save offset. -/
theorem record_value_root_location {before after : alloc.vec.Vec abi.StackMapRoot}
    {locs : Slice (Option witness.PhysLoc)} {saveOff : Slice I32} {index : Usize}
    {target : Target} {kind : abi.GcRootKind} {skip cold : Bool}
    (withoutCsr : ∀ reg, locs.val[index.val]? = some (some (.Reg reg)) →
      mach.csr_index target reg = ok none)
    (run : mach.record_value_root before target locs saveOff index kind skip cold = ok (true, after)) :
    if skip then after = before else
      ∃ offset : I32, after.val =
        before.val ++ [⟨.StackSlot, kind, IScalar.cast .I16 offset⟩] ∧
        (locs.val[index.val]? = some (some (.SpillSlot offset)) ∨
          ∃ reg, locs.val[index.val]? = some (some (.Reg reg)) ∧ cold = true ∧
            0 ≤ offset.val ∧ saveOff.val[(UScalar.cast .Usize (reg &&& 63#u8)).val]? = some offset) := by
  simp only [mach.record_value_root, lift, bind_ok] at run
  by_cases skipped : skip = true
  · simp only [ite_eq_left skipped] at run ⊢
    have fields := Result.ok_injective run
    exact (congrArg Prod.snd fields).symm
  · simp only [ite_eq_right skipped] at run ⊢
    obtain ⟨location, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, atIndex⟩ := sidx_ok _ _ _ read
    have found : locs.val[index.val]? = some location := by
      rw [List.getElem?_eq_getElem inside, ← atIndex]
    cases location with
    | none => cases Result.ok_injective run
    | some loc =>
      cases loc with
      | SpillSlot offset =>
        obtain ⟨_, pushed, finished⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective finished
        exact ⟨offset, push_ok _ _ _ pushed, .inl found⟩
      | Reg reg =>
        simp only [withoutCsr reg found, bind_ok] at run
        obtain ⟨offset, saved, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · rename_i coldPath
          split at run
          · cases Result.ok_injective run
          · rename_i nonnegative
            obtain ⟨_, pushed, finished⟩ := (bind_eq_ok _ _ _).mp run
            cases Result.ok_injective finished
            obtain ⟨valid, lookup⟩ := sidx_ok _ _ _ saved
            exact ⟨offset, push_ok _ _ _ pushed, .inr
              ⟨reg, found, coldPath, by scalar_tac, by rw [List.getElem?_eq_getElem valid, ← lookup]⟩⟩
        · cases Result.ok_injective run

/-- A callee-saved register root records the ABI save index. Match-state
roots use their dedicated stack representation. -/
theorem record_value_root_csr {before after : alloc.vec.Vec abi.StackMapRoot}
    {target : Target} {locs : Slice (Option witness.PhysLoc)} {saveOff : Slice I32} {index : Usize}
    {kind : abi.GcRootKind} {cold : Bool} {reg csrIndex : U8}
    (assigned : locs.index_usize index = ok (some (.Reg reg)))
    (saved : mach.csr_index target reg = ok (some csrIndex))
    (run : mach.record_value_root before target locs saveOff index kind false cold = ok (true, after)) :
    kind ≠ .BinaryMatchBase ∧
      after.val = before.val ++ [⟨.PhysReg, kind, UScalar.hcast .I16 csrIndex⟩] := by
  simp only [mach.record_value_root, Bool.false_eq_true, ite_false, assigned, bind_ok, saved,
    abi.GcRootKind.Insts.CoreCmpPartialEqGcRootKind.eq, lift] at run
  cases kind
  all_goals
    first
    | cases Result.ok_injective run
    | change Std.bind (alloc.vec.Vec.push before _) _ = _ at run
      obtain ⟨_, push, done⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective done
      exact ⟨(fun no => nomatch no), push_ok _ _ _ push⟩

/-- A nonzero CSR mask is the first metadata entry in the safepoint table. -/
theorem safepoint_roots_mask {size : Usize} {mask : U8} {out : alloc.vec.Vec abi.StackMapRoot}
    (nonzero : mask ≠ 0#u8) (run : mach.safepoint_roots size mask = ok out) :
    out.val = [⟨.SavedCsrMask, .TaggedTerm, UScalar.hcast .I16 mask⟩] := by
  simp only [mach.safepoint_roots, ite_eq_right nonzero, lift, bind_ok] at run
  obtain ⟨_, _, pushed⟩ := (bind_eq_ok _ _ _).mp run
  exact push_ok _ _ _ pushed

private theorem map_loop_lines {low : lower_rt.LowFunction}
    {consts : Slice (Option U64)} {rawPos phantom : Slice Bool} {webs : lower_rt.BsWebs} {webBase : U32}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)} {saveOff : Slice I32}
    {seen : alloc.vec.Vec Bool} {maps : alloc.vec.Vec mach.MachSafepoint} {valid elideReds : Bool}
    {target : Target} {mask : U8}
    (run : mach.map_safepoints_loop0 low.safepoints target consts rawPos phantom webs.web webs.count webBase
      locs saveOff mask elideReds low.ssa (alloc.vec.Vec.with_capacity _ low.safepoints.len)
      0#usize true seen = ok (maps, valid)) :
    maps.val.map mach.MachSafepoint.line = low.safepoints.val.map lower_rt.Safepoint.line := by
  unfold mach.map_safepoints_loop0 at run
  refine loop_success _
    (fun (out, index, _, _) => index.val ≤ low.safepoints.val.length ∧
      out.val.map mach.MachSafepoint.line =
        (low.safepoints.val.take index.val).map lower_rt.Safepoint.line)
    (fun (out, _) => out.val.map mach.MachSafepoint.line =
      low.safepoints.val.map lower_rt.Safepoint.line)
    ?_ ?_ _ _ ⟨by simp, rfl⟩ run
  · rintro ⟨out, index, flag, seen⟩ next ⟨bounded, copied⟩ step
    simp only [mach.map_safepoints_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨entry, read, rest⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ read
      split at rest
      all_goals
        first
        | change Std.bind (mach.is_cold_safepoint _ _ _ _ _) _ = _ at rest
        | split at rest
      all_goals
        first
        | change Std.bind (mach.is_cold_safepoint _ _ _ _ _) _ = _ at rest
        | split at rest
      all_goals
        first
        | change Std.bind (alloc.vec.Vec.push out _) _ = _ at rest
        | iterate 4
            obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      all_goals
        obtain ⟨nextOut, pushed, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨nextIndex, advanced, rest⟩ := (bind_eq_ok _ _ _).mp rest
        cases Result.ok_injective rest
        have successor := add1_ok _ _ advanced
        refine ⟨by omega, ?_⟩
        rw [push_ok _ _ _ pushed, List.map_append, copied, successor,
          List.take_succ_eq_append_getElem inside, List.map_append, ← selected]
        rfl
    · cases Result.ok_injective step
  · rintro ⟨out, index, flag, seen⟩ final ⟨bounded, copied⟩ step
    simp only [mach.map_safepoints_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      all_goals
        first
        | change Std.bind (mach.is_cold_safepoint _ _ _ _ _) _ = _ at step
        | split at step
      all_goals
        first
        | change Std.bind (mach.is_cold_safepoint _ _ _ _ _) _ = _ at step
        | split at step
      all_goals
        first
        | change Std.bind (alloc.vec.Vec.push out _) _ = _ at step
        | iterate 4
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      all_goals
        iterate 2
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i outside
      change ¬ index.val < low.safepoints.val.length at outside
      cases Result.ok_injective step
      have endIndex : index.val = low.safepoints.val.length := by omega
      simpa only [endIndex, List.take_length] using copied

/-- The production map conversion preserves safepoint numbering and source lines,
and a successful conversion admits the frame only within the emitter's limit. -/
theorem map_safepoints_lines {low : lower_rt.LowFunction}
    {consts : Slice (Option U64)} {rawPos phantom : Slice Bool} {webs : lower_rt.BsWebs} {webBase : U32}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)} {saveOff : Slice I32} {frame : U32}
    {maps : alloc.vec.Vec mach.MachSafepoint} {target : Target} {mask : U8} {elideReds : Bool}
    (run : mach.map_safepoints low target consts rawPos phantom webs webBase locs saveOff frame
      mask elideReds = ok (.Ok maps)) :
    maps.val.map mach.MachSafepoint.line = low.safepoints.val.map lower_rt.Safepoint.line ∧
      frame ≤ mach.MAX_FRAME_BYTES := by
  simp only [mach.map_safepoints, lift, bind_ok] at run
  obtain ⟨seen, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨out, flag⟩, mapped, rest⟩ := (bind_eq_ok _ _ _).mp rest
  change (if flag then _ else _) = _ at rest
  by_cases accepted : flag = true
  · simp only [ite_eq_left accepted] at rest
    split at rest
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective rest
    · rename_i bounded
      have outEq := Result.ok_injective rest
      cases outEq
      exact ⟨map_loop_lines mapped, le_of_not_gt bounded⟩
  · simp only [ite_eq_right accepted] at rest
    obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
    cases Result.ok_injective rest

end BeamcProofs.Sim.SsaToMach.MachLowerSafepoints
