import BeamcProofs.Sim.SsaToMach.MachLowerLocations

namespace BeamcProofs.Sim.SsaToMach.MachLowerDefinitions

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok push_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success)

private abbrev Values := alloc.vec.Vec ssa.ValId
private abbrev Table := alloc.vec.Vec (Option witness.PhysLoc)

/-- The location table contains an assignment for this SSA value. -/
def HasLocation (locs : Table) (id : ssa.ValId) : Prop :=
  ∃ loc, locs.val[id.val]? = some (some loc)

private theorem push_all_contents {initial output : Values} {values : Slice ssa.ValId}
    (run : lower_rt.push_all initial values = ok output) :
    output.val = initial.val ++ values.val := by
  unfold lower_rt.push_all lower_rt.push_all_loop at run
  refine loop_success _
    (fun (out, k) => out.val ++ values.val.drop k.val = initial.val ++ values.val)
    (fun out => out.val = initial.val ++ values.val) ?_ ?_ _ _ (by simp) run
  · rintro ⟨out, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [lower_rt.push_all_loop.body] at step
    split at step
    · obtain ⟨item, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨inside, found⟩ := sidx_ok _ _ _ read
      change next.val ++ values.val.drop nextIndex.val = _
      rw [push_ok _ _ _ pushed, add1_ok _ _ advance, List.append_assoc, List.singleton_append,
        found, ← List.drop_eq_getElem_cons inside]
      exact invariant
    · cases Result.ok_injective step
  · rintro ⟨out, k⟩ final invariant step
    simp only [lower_rt.push_all_loop.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < values.val.length at outside
      simpa only [List.drop_of_length_le (le_of_not_gt outside), List.append_nil] using invariant

/-- Definitions added by the production collector are independent of its
input buffer. Previously collected values keep their order. -/
theorem instr_defs_append {ins : ssa.SsaInstr} {initial output defs : Values}
    (run : lower_rt.instr_defs ins initial = ok output)
    (standalone : lower_rt.instr_defs ins (alloc.vec.Vec.new _) = ok defs) :
    output.val = initial.val ++ defs.val := by
  cases ins <;> simp only [lower_rt.instr_defs] at run standalone
  all_goals
    first
    | rw [push_ok _ _ _ run, push_ok _ _ _ standalone]
      rfl
    | rw [push_all_contents run, push_all_contents standalone]
      rfl
    | cases Result.ok_injective run
      cases Result.ok_injective standalone
      simp
    | obtain ⟨_, firstWrite, secondWrite⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, firstDef, secondDef⟩ := (bind_eq_ok _ _ _).mp standalone
      rw [push_ok _ _ _ secondWrite, push_ok _ _ _ firstWrite,
        push_ok _ _ _ secondDef, push_ok _ _ _ firstDef, List.append_assoc]
      rfl

private theorem instr_defs_preserve {ins : ssa.SsaInstr} {initial output : Values}
    (run : lower_rt.instr_defs ins initial = ok output) :
    ∀ id ∈ initial.val, id ∈ output.val := by
  cases ins <;> simp only [lower_rt.instr_defs] at run
  all_goals
    first
    | rw [push_ok _ _ _ run]
      exact fun _ => List.mem_append_left _
    | rw [push_all_contents run]
      exact fun _ => List.mem_append_left _
    | cases Result.ok_injective run
      exact fun _ member => member
    | obtain ⟨_, a, b⟩ := (bind_eq_ok _ _ _).mp run
      rw [push_ok _ _ _ b, push_ok _ _ _ a, List.append_assoc]
      exact fun _ => List.mem_append_left _

private theorem collect_params {blk : ssa.SsaBlock} {instrs : alloc.vec.Vec ssa.SsaInstr}
    {defs : Values}
    (run : mach.validate_regalloc_w_loop1_loop0 blk (alloc.vec.Vec.new _) 0#usize =
      ok (instrs, defs)) :
    instrs = blk.instrs ∧ defs.val = blk.params.val := by
  unfold mach.validate_regalloc_w_loop1_loop0 at run
  refine loop_success _
    (fun (out, k) => out.val = blk.params.val.take k.val)
    (fun (body, out) => body = blk.instrs ∧ out.val = blk.params.val) ?_ ?_ _ _ (by simp) run
  · rintro ⟨out, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.validate_regalloc_w_loop1_loop0.body] at step
    split at step
    · obtain ⟨item, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
      change next.val = blk.params.val.take nextIndex.val
      rw [push_ok _ _ _ pushed, invariant, add1_ok _ _ advance,
        List.take_succ_eq_append_getElem inside, found]
    · cases Result.ok_injective step
  · rintro ⟨out, k⟩ ⟨body, defs⟩ invariant step
    simp only [mach.validate_regalloc_w_loop1_loop0.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < blk.params.val.length at outside
      exact ⟨rfl, by simpa only [List.take_of_length_le (le_of_not_gt outside)] using invariant⟩

/-- This destination list is the one collected by the production LowerRt
instruction table. -/
def Defines (ins : ssa.SsaInstr) (id : ssa.ValId) : Prop :=
  ∃ defs, lower_rt.instr_defs ins (alloc.vec.Vec.new _) = ok defs ∧ id ∈ defs.val

private theorem collect_instrs {instrs : alloc.vec.Vec ssa.SsaInstr} {initial output : Values}
    (run : mach.validate_regalloc_w_loop1_loop1 instrs initial 0#usize = ok output) :
    (∀ id ∈ initial.val, id ∈ output.val) ∧
      ∀ (i : Nat) ins, instrs.val[i]? = some ins → ∀ id, Defines ins id → id ∈ output.val := by
  unfold mach.validate_regalloc_w_loop1_loop1 at run
  refine loop_success _
    (fun (out, k) => (∀ id ∈ initial.val, id ∈ out.val) ∧
      ∀ i < k.val, ∀ ins, instrs.val[i]? = some ins → ∀ id, Defines ins id → id ∈ out.val)
    (fun out => (∀ id ∈ initial.val, id ∈ out.val) ∧
      ∀ (i : Nat) ins, instrs.val[i]? = some ins → ∀ id, Defines ins id → id ∈ out.val)
    ?_ ?_ _ _ ⟨fun _ member => member, by simp⟩ run
  · rintro ⟨out, k⟩ ⟨next, nextIndex⟩ ⟨prior, covered⟩ step
    simp only [mach.validate_regalloc_w_loop1_loop1.body] at step
    split at step
    · obtain ⟨ins, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, written, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have inc := add1_ok _ _ advance
      refine ⟨fun id h => instr_defs_preserve written id (prior id h), ?_⟩
      intro i latest actual read id defined
      change i < nextIndex.val at latest
      by_cases old : i < k.val
      · exact instr_defs_preserve written id (covered i old actual read id defined)
      · have equal : i = k.val := by omega
        subst i
        obtain ⟨inside, selected⟩ := vidx_ok _ _ _ atIndex
        rw [List.getElem?_eq_getElem inside, ← selected] at read
        cases Option.some.inj read
        obtain ⟨defs, standalone, member⟩ := defined
        change id ∈ next.val
        rw [instr_defs_append written standalone]
        exact List.mem_append_right _ member
    · cases Result.ok_injective step
  · rintro ⟨out, k⟩ final ⟨prior, covered⟩ step
    simp only [mach.validate_regalloc_w_loop1_loop1.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < instrs.val.length at outside
      refine ⟨prior, fun i ins read id defined => covered i ?_ ins read id defined⟩
      have inside := (List.getElem?_eq_some_iff.mp read).1
      omega

private theorem checked_definitions {locs : Table} {defs : Values} {flag : Bool}
    (run : mach.validate_regalloc_w_loop1_loop2 locs flag defs 0#usize = ok true) :
    flag = true ∧ ∀ id ∈ defs.val, HasLocation locs id := by
  unfold mach.validate_regalloc_w_loop1_loop2 at run
  refine loop_success _
    (fun (accepted, k) => accepted = true → flag = true ∧
      ∀ i < k.val, ∀ id, defs.val[i]? = some id → HasLocation locs id)
    (fun accepted => accepted = true → flag = true ∧ ∀ id ∈ defs.val, HasLocation locs id)
    ?_ ?_ _ _ (fun h => ⟨h, by simp⟩) run rfl
  · rintro ⟨accepted, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.validate_regalloc_w_loop1_loop2.body, lift, bind_ok] at step
    split at step
    · obtain ⟨id, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨loc, assigned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨accepted', checked, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change next = true at good
      cases loc with
      | none =>
        simp [core.option.Option.is_none] at checked
        cases good.symm.trans checked
      | some loc =>
        simp [core.option.Option.is_none] at checked
        obtain ⟨original, covered⟩ := invariant (checked.trans good)
        refine ⟨original, ?_⟩
        intro i latest v read
        have inc := add1_ok _ _ advance
        change i < nextIndex.val at latest
        by_cases old : i < k.val
        · exact covered i old v read
        · have equal : i = k.val := by omega
          subst i
          obtain ⟨inside, selected⟩ := vidx_ok _ _ _ atIndex
          rw [List.getElem?_eq_getElem inside, ← selected] at read
          cases Option.some.inj read
          obtain ⟨inside, atValue⟩ := vidx_ok _ _ _ assigned
          refine ⟨loc, ?_⟩
          rw [← cast_usize id, List.getElem?_eq_getElem inside, ← atValue]
    · cases Result.ok_injective step
  · rintro ⟨accepted, k⟩ final invariant step
    simp only [mach.validate_regalloc_w_loop1_loop2.body, lift, bind_ok] at step
    split at step
    · iterate 4
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < defs.val.length at outside
      intro good
      obtain ⟨original, checked⟩ := invariant good
      refine ⟨original, fun id present => ?_⟩
      obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp present
      have inside := (List.getElem?_eq_some_iff.mp read).1
      exact checked i (by omega) id read

/-- Every parameter and every destination in a checked block has a location. -/
def BlockDefinitionsLocated (locs : Table) (body : ssa.SsaBlock) : Prop :=
  (∀ id ∈ body.params.val, HasLocation locs id) ∧
    ∀ (i : Nat) ins, body.instrs.val[i]? = some ins → ∀ id, Defines ins id → HasLocation locs id

theorem checked_blocks {blocks : alloc.vec.Vec ssa.SsaBlock} {locs : Table}
    (run : mach.validate_regalloc_w_loop1 blocks locs true 0#usize = ok true) :
    ∀ (i : Nat) body, blocks.val[i]? = some body → BlockDefinitionsLocated locs body := by
  unfold mach.validate_regalloc_w_loop1 at run
  refine loop_success _
    (fun (flag, k) => flag = true →
      ∀ i < k.val, ∀ body, blocks.val[i]? = some body → BlockDefinitionsLocated locs body)
    (fun flag => flag = true →
      ∀ (i : Nat) body, blocks.val[i]? = some body → BlockDefinitionsLocated locs body)
    ?_ ?_ _ _ (by simp) run rfl
  · rintro ⟨flag, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.validate_regalloc_w_loop1.body] at step
    split at step
    · obtain ⟨body, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨instrs, params⟩, copied, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨defs, collected, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change next = true at good
      subst next
      obtain ⟨prior, allLocated⟩ := checked_definitions checked
      intro i latest blk atIndex
      have inc := add1_ok _ _ advance
      change i < nextIndex.val at latest
      by_cases old : i < k.val
      · exact invariant prior i old blk atIndex
      · have equal : i = k.val := by omega
        subst i
        obtain ⟨inside, selected⟩ := vidx_ok _ _ _ read
        rw [List.getElem?_eq_getElem inside, ← selected] at atIndex
        cases Option.some.inj atIndex
        obtain ⟨rfl, paramList⟩ := collect_params copied
        obtain ⟨paramsIn, defsIn⟩ := collect_instrs collected
        exact ⟨fun id present => allLocated id (paramsIn id (by simpa only [paramList] using present)),
          fun j ins found id defined => allLocated id (defsIn j ins found id defined)⟩
    · cases Result.ok_injective step
  · rintro ⟨flag, k⟩ final invariant step
    simp only [mach.validate_regalloc_w_loop1.body] at step
    split at step
    · iterate 5
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < blocks.val.length at outside
      intro good i blk read
      have inside := (List.getElem?_eq_some_iff.mp read).1
      exact invariant good i (by omega) blk read

theorem validate_regalloc_w_definitions {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : Table} (run : mach.validate_regalloc_w f live webs t w = ok (.Ok locs)) :
    ∀ (i : Nat) body, f.blocks.val[i]? = some body → BlockDefinitionsLocated locs body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, definitions, _⟩ :=
    MachLowerLocations.validate_regalloc_w_checks run
  exact checked_blocks definitions

end BeamcProofs.Sim.SsaToMach.MachLowerDefinitions
