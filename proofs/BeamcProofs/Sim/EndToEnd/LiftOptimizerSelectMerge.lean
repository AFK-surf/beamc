import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.MergeBlocksAbsorbed
import BeamcProofs.Opt.Extracted.FactSegments
import BeamcProofs.Sim.EndToEnd.LiftOptimizerSelectCompaction

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open MergeBlocksEntry MergeBlocksPreds
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open RewriteSubst (lookup operand_rows)
open BeamcProofs.Opt.FullPassSound.Gvn (production_apply_substitution)
open LiftCfgSimulation (switchChoice)

open private Prefix Prefix.initial Prefix.next Prefix.complete from BeamcProofs.Opt.Extracted.RewriteSubst
open private linked_switch_projection lowered_switch_destination switch_choice_find
  from BeamcProofs.Sim.EndToEnd.LiftOptimizerSelectCompaction

/-- The resolved substitution changes only the argument vector of a switch arm. -/
private noncomputable def substituteSwitchArm (aliases : Slice ssa.ValId) (arm : ssa.SwitchCase) :
    ssa.SwitchCase :=
  { arm with args := ⟨RewriteSubst.rAll arm.args.slice aliases⟩ }

private theorem substituted_switch_arms (aliases : Slice ssa.ValId)
    {cases output : alloc.vec.Vec ssa.SwitchCase}
    (run : opt.ir.term_subst_uses_loop aliases cases 0#usize = ok output) :
    output.val = cases.val.map (substituteSwitchArm aliases) := by
  let rewrite (old new : ssa.SwitchCase) := new = substituteSwitchArm aliases old
  unfold opt.ir.term_subst_uses_loop at run
  refine loop_partial _ (fun (current, k) => Prefix rewrite cases.val current.val k.val)
    (fun out => out.val = cases.val.map (substituteSwitchArm aliases))
    ?_ (cases, 0#usize) (Prefix.initial _ _) output run
  rintro ⟨current, cursor⟩ visited
  constructor
  · intro final stopped
    simp only [opt.ir.term_subst_uses_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok, alloc.vec.Vec.deref_mut] at stopped
    · rename_i exhausted
      cases Result.ok_injective stopped
      change ¬cursor.val < current.val.length at exhausted
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_map]
      cases located : cases.val[k]? with
      | none =>
        exact List.getElem?_eq_none (visited.1 ▸ List.getElem?_eq_none_iff.mp located)
      | some arm =>
        obtain ⟨newArm, atArm, same⟩ := Prefix.complete visited (Nat.le_of_not_gt exhausted) k arm located
        rw [atArm, Option.map_some, same]
  · rintro ⟨next, later⟩ more
    simp only [opt.ir.term_subst_uses_loop.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨⟨arm, restore⟩, read, more⟩ := more
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at more
      change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at more
      obtain ⟨args, changed, more⟩ := (bind_eq_ok _ _ _).mp more
      change Std.bind (cursor + 1#usize) _ = _ at more
      obtain ⟨following, incremented, more⟩ := (bind_eq_ok _ _ _).mp more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have replacement := Result.ok_injective (changed.symm.trans
        (Classical.choose_spec (RewriteSubst.r_all_total arm.args.slice aliases)))
      subst args
      change Prefix rewrite cases.val (current.set cursor (substituteSwitchArm aliases arm)).val following.val
      rw [alloc.vec.Vec.set_val_eq, add1_ok _ _ incremented]
      exact Prefix.next visited (by simp [List.getElem?_eq_getElem inside, atCursor]) rfl
    · cases Result.ok_injective more

/-- The selected CoreSSA edge preserves its block ID and substitutes its
arguments through precisely the resolver table used by production. -/
theorem substituted_switch_choice {aliases : Slice ssa.ValId} {selector : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {control : ssa.SsaTerm}
    (run : opt.ir.term_subst_uses (.Switch selector kind cases fallback args) aliases = ok control) :
    ∃ newCases newArgs,
      control = .Switch (aliases.val[selector.val]?.getD selector) kind newCases fallback newArgs ∧
      ∀ value destination values, switchChoice kind value cases fallback args = some (destination, values) →
        switchChoice kind value newCases fallback newArgs =
          some (destination, values.map (fun id => aliases.val[id.val]?.getD id)) := by
  simp only [opt.ir.term_subst_uses, bind_eq_ok, lift, bind_ok, alloc.vec.Vec.deref_mut] at run
  obtain ⟨selected, read, newCases, rewrote, run⟩ := run
  change Std.bind (opt.ir.r_all args.slice aliases) _ = _ at run
  obtain ⟨newArgs, defaults, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [lookup] at read
  obtain rfl := Result.ok_injective read.symm
  refine ⟨newCases, ⟨newArgs⟩, (Result.ok_injective run).symm, ?_⟩
  have casesEq := substituted_switch_arms aliases rewrote
  have keys : newCases.val.map ssa.SwitchCase.key = cases.val.map ssa.SwitchCase.key := by
    rw [casesEq, List.map_map]
    rfl
  intro value destination values chosen
  unfold switchChoice at chosen ⊢
  rw [keys]
  cases picked : (cases.val.map ssa.SwitchCase.key).findIdx? (LiftCfgSimulation.switchMatches kind value) with
  | some i =>
    simp only [picked] at chosen
    simp only [casesEq, List.getElem?_map]
    cases atIndex : cases.val[i]? with
    | none => simp [atIndex] at chosen
    | some arm =>
      simp only [atIndex, Option.map_some, Option.some.injEq] at chosen ⊢
      obtain ⟨rfl, rfl⟩ := chosen
      congr 1
      exact operand_rows (Classical.choose_spec (RewriteSubst.r_all_total arm.args.slice aliases))
  | none =>
    simp only [picked, Option.some.injEq, Prod.mk.injEq] at chosen
    obtain ⟨rfl, rfl⟩ := chosen
    simp only [alloc.vec.Vec.val, operand_rows defaults]

/-- A switch ends its splice chain, since every earlier block ends with a
single-incoming jump. The last block dictates the merged terminator. -/
theorem merge_blocks_switch_site {source target : ssa.SsaFunction} {count : U32}
    {row : Nat} {site : ssa.SsaBlock} {selector : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.merge_blocks source = ok (count, target)) (merged : 0#u32 < count)
    (atSite : source.blocks.val[row]? = some site)
    (control : site.term = .Switch selector kind cases fallback args) :
    ∃ (plan : MergeBlocks.Output source target count) (chain : List Nat) (newRow : Nat)
      (out : ssa.SsaBlock) (aliases : Slice ssa.ValId),
      chain.getLast? = some row ∧ chain.head? = some newRow ∧
      target.blocks.val[newRow]? = some out ∧
      opt.rewrite.apply_subst { source with blocks := plan.rows } plan.table.slice = ok (target, aliases) ∧
      opt.ir.term_subst_uses site.term aliases = ok out.term ∧
      (row ≠ newRow → ∃ removed, target.blocks.val[row]? = some removed ∧ Emptied removed) ∧
      ∀ (dest : Nat) (block : ssa.SsaBlock), source.blocks.val[dest]? = some block →
        (dest = 0 ∨ dest ∈ armTargets site.term) →
        ∃ retained, target.blocks.val[dest]? = some retained ∧ retained.params = block.params := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, spliced⟩ := MergeBlocksEntry.MergeBlocks.Output.spliced plan
  obtain ⟨newRow, member⟩ := spliced.cover row (List.getElem?_eq_some_iff.mp atSite).1
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  have last : (chains newRow).getLast? = some row := by
    cases after with
    | nil => rw [split]; simp
    | cons successor rest =>
      obtain ⟨block, _, _, atBlock, jump, _⟩ :=
        List.isChain_iff_forall_rel_of_append_cons_cons.mp (spliced.links newRow) split
      cases Option.some.inj (atBlock.symm.trans atSite)
      simp [control] at jump
  have inside := (spliced.inside newRow row member).1
  obtain ⟨mergedRow, atMerged⟩ : ∃ mergedRow, plan.rows.val[newRow]? = some mergedRow :=
    ⟨_, List.getElem?_eq_getElem (spliced.length ▸ inside)⟩
  rcases spliced.shape newRow mergedRow atMerged with ⟨empty, _⟩ |
      ⟨rest, lastRow, tail, _, chain, lastOf, atTail, term, _⟩
  · simp [empty] at member
  rw [chain, lastOf] at last
  cases Option.some.inj last
  cases Option.some.inj (atTail.symm.trans atSite)
  rcases plan.finish with ⟨_, aliases, production⟩ | ⟨unchanged, _⟩
  · obtain ⟨_, rewritten⟩ := production_apply_substitution production
    obtain ⟨out, atOut, same⟩ := rewritten.2 newRow mergedRow atMerged
    refine ⟨plan, chains newRow, newRow, out, aliases, chain ▸ lastOf, by simp [chain],
      atOut, production, term ▸ same.term, ?_, ?_⟩
    · intro moved
      have rowInside := (List.getElem?_eq_some_iff.mp atSite).1
      obtain ⟨oldSlot, atOldSlot⟩ : ∃ b, plan.rows.val[row]? = some b :=
        ⟨_, List.getElem?_eq_getElem (spliced.length ▸ rowInside)⟩
      have emptied : Emptied oldSlot := by
        rcases spliced.shape row oldSlot atOldSlot with ⟨_, empty⟩ | ⟨_, _, _, _, stillHead, _⟩
        · exact empty
        · exact (moved (spliced.unique row row newRow (by simp [stillHead]) member)).elim
      obtain ⟨removed, found, sameSlot⟩ := rewritten.2 row oldSlot atOldSlot
      refine ⟨removed, found, (congrArg alloc.vec.Vec.val sameSlot.params).trans emptied.1, ?_⟩
      have unchanged := sameSlot.term
      rw [emptied.2] at unchanged
      exact (Result.ok_injective unchanged).symm
    · intro dest block atDest reached
      have inRange := (List.getElem?_eq_some_iff.mp atDest).1
      have nonempty : chains dest ≠ [] := by
        intro empty
        have gone : absorbed chains dest = true := by simp [absorbed, empty]
        rcases reached with rfl | arm
        · have kept := spliced.entry_kept plan.predCounts inRange
          simp [gone] at kept
        · obtain ⟨_, _, jump, _⟩ := spliced.arm_absorbed plan.predCounts atSite arm inRange gone
          simp [control] at jump
      obtain ⟨unsubstituted, atUnsubstituted⟩ : ∃ b, plan.rows.val[dest]? = some b :=
        ⟨_, List.getElem?_eq_getElem (spliced.length ▸ inRange)⟩
      rcases spliced.shape dest unsubstituted atUnsubstituted with ⟨empty, _⟩ |
          ⟨_, _, _, original, _, _, _, _, atOriginal, params, _⟩
      · exact (nonempty empty).elim
      · cases Option.some.inj (atOriginal.symm.trans atDest)
        obtain ⟨retained, atRetained, preserves⟩ := rewritten.2 dest _ atUnsubstituted
        exact ⟨retained, atRetained, preserves.params.trans params⟩
  · exact (unchanged merged).elim


private theorem selected_switch_target {kind : ssa.SwitchKind} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {value : FullVal} {destination : ssa.BlockId} {values : List ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (enumerated : opt.ir.term_arms (.Switch selector kind cases fallback args) (alloc.vec.Vec.new _) = ok arms)
    (chosen : switchChoice kind value cases fallback args = some (destination, values)) :
    destination.val ∈ armTargets (.Switch selector kind cases fallback args) := by
  rw [armTargets_eq enumerated]
  change destination.val ∈ arms.val.map (UScalar.val ∘ Prod.snd)
  rw [← List.map_map, FactSegments.arm_targets enumerated]
  apply List.mem_map_of_mem
  rw [switch_choice_find] at chosen
  cases picked : cases.val.find? (fun row => LiftCfgSimulation.switchMatches kind value row.key) with
  | none =>
    simp [picked] at chosen
    simp [Ssa.termTargets, ← chosen.1]
  | some arm =>
    simp [picked] at chosen
    rw [← chosen.1]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some picked))

def readSwitchBindings (entry params args : List ssa.ValId) (regs : RegFile) :
    Option (List (Nat × FullVal)) :=
  (params.zip args).mapM fun (dst, arg) =>
    ((CoreToFullSsa.operand entry arg).read regs).map (CoreToFullSsa.slot entry dst, ·)

private theorem read_switch_substitution {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {before after : RegFile} (agree : RewriteSubst.Values aliases entry entry before after)
    (params args : List ssa.ValId) :
    readSwitchBindings entry params args before =
      readSwitchBindings entry params (args.map (fun id => aliases.val[id.val]?.getD id)) after := by
  induction params generalizing args with
  | nil => rfl
  | cons param params ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      have tail := ih args
      simp only [readSwitchBindings] at tail
      simp only [readSwitchBindings, List.map_cons, List.zip_cons_cons, List.mapM_cons, agree arg, tail]

private theorem exec_switch_edge {World : Type} (runtime : Runtime World) (state : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry args : List ssa.ValId} {destination : ssa.BlockId}
    {block : ssa.SsaBlock} {edge : FullSsa.Edge}
    (found : f.blocks.val[destination.val]? = some block)
    (arity : block.params.val.length = args.length)
    (lowered : CoreToFullSsa.edge f base entry destination args = some edge) :
    FullSsa.execEdge runtime state edge =
    match readSwitchBindings entry block.params.val args state.frame.regs with
    | none => .stuck
    | some bindings => jump runtime
        (state.withRegs (bindings.foldl (fun regs (slot, value) => regs.write slot value) state.frame.regs))
        (CoreToFullSsa.blockPc f base destination.val) := by
  simp [CoreToFullSsa.edge, found, arity] at lowered
  subst edge
  simp only [FullSsa.execEdge, readSwitchBindings, List.mapM_map, Function.comp_def]
  rfl

/-- The actual merged switch uses the same matching edge and parallel
bindings when its operands agree through the resolved substitution.
Each linked jump charges reductions using its own source and target PC. -/
theorem merge_blocks_linked_switch {World : Type} (runtime : Runtime World)
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {source target : ssa.SsaFunction} {count : U32} {base row : Nat} {index : Usize}
    {entry site destBlock : ssa.SsaBlock} {selector : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback destination : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {values : List ssa.ValId} {value : FullVal}
    {enumeration : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.rewrite.merge_blocks source = ok (count, target)) (merged : 0#u32 < count)
    (beforeLinked : program (funIndex := none) beforeCore external = some (.extended beforeTables beforeRows))
    (afterLinked : program (funIndex := none) afterCore external = some (.extended afterTables afterRows))
    (selected : beforeCore.functions.val[index.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set index target })
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt beforeCore source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt afterCore target base)
    (entryAt : source.blocks.val[0]? = some entry) (atSite : source.blocks.val[row]? = some site)
    (control : site.term = .Switch selector kind cases fallback args)
    (enumerated : opt.ir.term_arms (.Switch selector kind cases fallback args) (alloc.vec.Vec.new _) = ok enumeration)
    (chosen : switchChoice kind value cases fallback args = some (destination, values))
    (destAt : source.blocks.val[destination.val]? = some destBlock)
    (arity : destBlock.params.val.length = values.length)
    (before after : State World)
    (modBefore : before.currentModule = source.mod_atom.val)
    (modAfter : after.currentModule = target.mod_atom.val)
    (read : (CoreToFullSsa.operand entry.params.val selector).read before.frame.regs = some value)
    (agree : ∀ (plan : MergeBlocks.Output source target count) aliases,
      opt.rewrite.apply_subst { source with blocks := plan.rows } plan.table.slice = ok (target, aliases) →
      RewriteSubst.Values aliases entry.params.val entry.params.val before.frame.regs after.frame.regs) :
    ∃ (newRow : Nat) (out outDestination : ssa.SsaBlock),
      target.blocks.val[newRow]? = some out ∧
      target.blocks.val[destination.val]? = some outDestination ∧
      outDestination.params = destBlock.params ∧
      let readBindings := readSwitchBindings entry.params.val destBlock.params.val values before.frame.regs
      let beforePc := CoreToFullSsa.blockPc source base row + site.instrs.val.length
      let afterPc := CoreToFullSsa.blockPc target base newRow + out.instrs.val.length
      (step runtime (.extended beforeTables beforeRows) (before.atPc beforePc) =
        match readBindings with
        | none => .stuck
        | some bindings => jump runtime
            ((before.atPc beforePc).withRegs (bindings.foldl (fun regs (slot, value) => regs.write slot value)
              before.frame.regs)) (CoreToFullSsa.blockPc source base destination.val)) ∧
      (step runtime (.extended afterTables afterRows) (after.atPc afterPc) =
        match readBindings with
        | none => .stuck
        | some bindings => jump runtime
            ((after.atPc afterPc).withRegs (bindings.foldl (fun regs (slot, value) => regs.write slot value)
              after.frame.regs)) (CoreToFullSsa.blockPc target base destination.val)) := by
  obtain ⟨plan, _, newRow, out, aliases, _, _, outAt, applied, substituted, _, retained⟩ :=
    merge_blocks_switch_site run merged atSite control
  have targetIsArm := selected_switch_target enumerated chosen
  rw [← control] at targetIsArm
  obtain ⟨outDest, outDestAt, sameDest⟩ := retained _ _ destAt (.inr targetIsArm)
  obtain ⟨outEntry, outEntryAt, sameEntry⟩ := retained 0 entry entryAt (.inl rfl)
  rw [control] at substituted
  obtain ⟨newCases, newArgs, outControl, dispatch⟩ := substituted_switch_choice substituted
  have afterAt : afterCore.functions.val[index.val]? = some target := by
    rw [writeback]
    exact alloc.vec.Vec.set_val_eq .. ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1
  have beforeMember := List.mem_of_getElem? selected
  have afterMember := List.mem_of_getElem? afterAt
  have leftHead : source.blocks.val.head? = some entry := by rwa [List.head?_eq_getElem?]
  have rightHead : target.blocks.val.head? = some outEntry := by rwa [List.head?_eq_getElem?]
  obtain ⟨leftArms, leftDefault, leftRows, leftFallback, fetchedBefore⟩ :=
    linked_switch_projection beforeLinked beforeMember beforePlaced leftHead atSite control
  obtain ⟨rightArms, rightDefault, rightRows, rightFallback, fetchedAfter⟩ :=
    linked_switch_projection afterLinked afterMember afterPlaced rightHead outAt outControl
  rw [sameEntry] at rightRows rightFallback fetchedAfter
  let beforePc := CoreToFullSsa.blockPc source base row + site.instrs.val.length
  let afterPc := CoreToFullSsa.blockPc target base newRow + out.instrs.val.length
  let newSelector := aliases.val[selector.val]?.getD selector
  let newValues := values.map (fun id => aliases.val[id.val]?.getD id)
  have rightChosen : switchChoice kind value newCases fallback newArgs = some (destination, newValues) :=
    dispatch value destination values chosen
  let leftEdge : FullSsa.Edge := ⟨CoreToFullSsa.blockPc source base destination.val,
    (destBlock.params.val.zip values).map fun (dst, arg) =>
      (CoreToFullSsa.slot entry.params.val dst, CoreToFullSsa.operand entry.params.val arg)⟩
  let rightEdge : FullSsa.Edge := ⟨CoreToFullSsa.blockPc target base destination.val,
    (destBlock.params.val.zip newValues).map fun (dst, arg) =>
      (CoreToFullSsa.slot entry.params.val dst, CoreToFullSsa.operand entry.params.val arg)⟩
  have leftLower : CoreToFullSsa.edge source base entry.params.val destination values = some leftEdge := by
    simp [CoreToFullSsa.edge, destAt, arity, leftEdge]
  have rightArity : outDest.params.val.length = newValues.length := by simp [sameDest, newValues, arity]
  have rightLower : CoreToFullSsa.edge target base entry.params.val destination newValues = some rightEdge := by
    simp [CoreToFullSsa.edge, outDestAt, sameDest, rightEdge, newValues, arity]
  have beforeFetch : (Program.extended beforeTables beforeRows).fetch (before.atPc beforePc).frame.point =
      some (.select kind (CoreToFullSsa.operand entry.params.val selector) leftArms leftDefault) := by
    simpa [State.atPc, beforePc, show before.frame.point.modAtom = source.mod_atom.val from modBefore] using fetchedBefore
  have afterFetch : (Program.extended afterTables afterRows).fetch (after.atPc afterPc).frame.point =
      some (.select kind (CoreToFullSsa.operand entry.params.val newSelector) rightArms rightDefault) := by
    simpa [State.atPc, afterPc, newSelector,
      show after.frame.point.modAtom = target.mod_atom.val from modAfter] using fetchedAfter
  have valuesAgree := agree plan aliases applied
  have readAfter : (CoreToFullSsa.operand entry.params.val newSelector).read after.frame.regs = some value :=
    (valuesAgree selector).symm.trans read
  have leftStep := select_step_of_fetch runtime _ (before.atPc beforePc) beforeFetch read
  have rightStep := select_step_of_fetch runtime _ (after.atPc afterPc) afterFetch readAfter
  rw [lowered_switch_destination leftRows leftFallback chosen leftLower] at leftStep
  rw [lowered_switch_destination rightRows rightFallback rightChosen rightLower] at rightStep
  refine ⟨newRow, out, outDest, outAt, outDestAt, sameDest, ?_, ?_⟩
  · exact leftStep.trans (exec_switch_edge runtime _ destAt arity leftLower)
  · rw [rightStep, exec_switch_edge runtime _ outDestAt rightArity rightLower, sameDest]
    have evaluated := read_switch_substitution valuesAgree destBlock.params.val values
    change readSwitchBindings _ _ values before.frame.regs =
      readSwitchBindings _ _ newValues after.frame.regs at evaluated
    change (match readSwitchBindings _ _ newValues after.frame.regs with
      | none => TracedStep.stuck
      | some bindings => jump runtime
          ((after.atPc afterPc).withRegs (bindings.foldl (fun regs (slot, value) => regs.write slot value)
            after.frame.regs)) (CoreToFullSsa.blockPc target base destination.val)) = _
    rw [← evaluated]

end BeamcProofs.Sim.EndToEnd
