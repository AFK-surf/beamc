import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSelect

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open LiftCfgSimulation (switchMatches switchChoice)

private theorem switch_matches_linked_key (kind : ssa.SwitchKind) (value : FullVal)
    (key : ssa.SwitchKey) : selectMatches kind value (switchKey key) = switchMatches kind value key := by
  cases kind <;> cases key <;> cases value <;>
    simp [selectMatches, switchKey, switchMatches, FullVal.exactEq, Bool.beq_eq_decide_eq]

private theorem switch_choice_find (kind : ssa.SwitchKind) (value : FullVal)
    (cases : alloc.vec.Vec ssa.SwitchCase) (fallback : U32) (args : alloc.vec.Vec ssa.ValId) :
    switchChoice kind value cases fallback args =
      some (((cases.val.find? (fun row => switchMatches kind value row.key)).map
        (fun row => (row.target, row.args.val))).getD (fallback, args.val)) := by
  rw [List.find?_eq_bind_findIdx?_getElem?]
  unfold switchChoice
  simp only [List.findIdx?_map, Function.comp_def]
  cases found : cases.val.findIdx? (fun row => switchMatches kind value row.key) with
  | none => rfl
  | some index =>
    obtain ⟨inside, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    simp [List.getElem?_eq_getElem inside]

private theorem find_lowered_switch_arm (kind : ssa.SwitchKind) (value : FullVal)
    (lower : ssa.SwitchCase → Option FullSsa.Edge) {cases : List ssa.SwitchCase}
    {arms : List (FullVal × FullSsa.Edge)}
    (lowered : cases.mapM (fun row => (lower row).map (switchKey row.key, ·)) = some arms) :
    arms.find? (fun pair => selectMatches kind value pair.1) =
      (cases.find? (fun row => switchMatches kind value row.key)).bind
        (fun row => (lower row).map (switchKey row.key, ·)) := by
  induction cases generalizing arms with
  | nil =>
    simp at lowered
    subst arms
    rfl
  | cons row rest ih =>
    cases head : lower row with
    | none => simp [List.mapM_cons, head] at lowered
    | some edge =>
      cases tail : rest.mapM (fun row => (lower row).map (switchKey row.key, ·)) with
      | none => simp [List.mapM_cons, head, tail] at lowered
      | some remaining =>
        simp [List.mapM_cons, head, tail] at lowered
        subst arms
        simp only [List.find?_cons, switch_matches_linked_key, ih tail]
        split <;> simp [head]

private theorem lowered_switch_destination {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {cases : alloc.vec.Vec ssa.SwitchCase}
    {fallback dest : U32} {args : alloc.vec.Vec ssa.ValId} {values : List ssa.ValId}
    {kind : ssa.SwitchKind} {value : FullVal} {arms : List (FullVal × FullSsa.Edge)}
    {otherwise chosen : FullSsa.Edge}
    (loweredArms : cases.val.mapM (fun row =>
      (CoreToFullSsa.edge f base entry row.target row.args.val).map (switchKey row.key, ·)) = some arms)
    (loweredDefault : CoreToFullSsa.edge f base entry fallback args.val = some otherwise)
    (selected : switchChoice kind value cases fallback args = some (dest, values))
    (lowered : CoreToFullSsa.edge f base entry dest values = some chosen) :
    selectDestination kind value arms otherwise = chosen := by
  unfold selectDestination
  rw [find_lowered_switch_arm kind value
    (fun row => CoreToFullSsa.edge f base entry row.target row.args.val) loweredArms]
  rw [switch_choice_find] at selected
  cases h : cases.val.find? (fun row => switchMatches kind value row.key) with
  | none =>
    simp [h] at selected
    obtain ⟨rfl, rfl⟩ := selected
    simpa [h, loweredDefault] using (Option.some.inj (loweredDefault.symm.trans lowered))
  | some arm =>
    simp [h] at selected
    obtain ⟨rfl, rfl⟩ := selected
    simp [lowered]

private theorem linked_switch_projection {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {rows : Nat → Array Block} {f : ssa.SsaFunction} {base i : Nat}
    {entry source : ssa.SsaBlock} {selector : ssa.ValId} {kind : ssa.SwitchKind}
    {arms : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (linked : program (funIndex := none) core external = some (.extended tables rows))
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (entryAt : f.blocks.val.head? = some entry) (atBlock : f.blocks.val[i]? = some source)
    (control : source.term = .Switch selector kind arms fallback args) :
    ∃ lowered otherwise,
      arms.val.mapM (fun row => (CoreToFullSsa.edge f base entry.params.val row.target row.args.val).map
        (switchKey row.key, ·)) = some lowered ∧
      CoreToFullSsa.edge f base entry.params.val fallback args.val = some otherwise ∧
      (Program.extended tables rows).fetch ⟨f.mod_atom.val,
        CoreToFullSsa.blockPc f base i + source.instrs.val.length⟩ =
        some (.select kind (CoreToFullSsa.operand entry.params.val selector) lowered otherwise) := by
  obtain ⟨_, _, head, compiled, fetched, _⟩ := linked_rows_at linked member placed _ _ atBlock
  obtain rfl := Option.some.inj (entryAt.symm.trans head)
  rw [control] at compiled
  cases casesAt : arms.val.mapM (fun row => (CoreToFullSsa.edge f base entry.params.val row.target row.args.val).map
      (switchKey row.key, ·)) with
  | none => simp [termBlock, casesAt] at compiled
  | some lowered =>
    cases defaultAt : CoreToFullSsa.edge f base entry.params.val fallback args.val with
    | none => simp [termBlock, casesAt, defaultAt] at compiled
    | some otherwise =>
      simp only [termBlock, casesAt, defaultAt] at compiled
      cases compiled
      exact ⟨lowered, otherwise, rfl, rfl, fetched⟩

/-- Starting from the actual optimizer invocation and both production
links, a retained dynamic switch takes the same first match or default
with its parallel bindings and reduction charge at the relocated PC. -/
theorem remove_unreachable_linked_switch {World : Type} (runtime : Runtime World)
    {beforeCore afterCore : ssa.SsaProgram} {externalBefore externalAfter : Exports}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {source target : ssa.SsaFunction} {base row : Nat} {entry old destination : ssa.SsaBlock}
    {selector : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {fallback dest : U32} {args : alloc.vec.Vec ssa.ValId} {values : List ssa.ValId} {value : FullVal}
    (rewritten : opt.rewrite.remove_unreachable source = ok target) (changed : target ≠ source)
    (beforeLinked : program (funIndex := none) beforeCore externalBefore = some (.extended beforeTables beforeRows))
    (afterLinked : program (funIndex := none) afterCore externalAfter = some (.extended afterTables afterRows))
    (beforeMember : source ∈ beforeCore.functions.val) (afterMember : target ∈ afterCore.functions.val)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt beforeCore source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt afterCore target base)
    (entryAt : source.blocks.val[0]? = some entry) (oldAt : source.blocks.val[row]? = some old)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (control : old.term = .Switch selector kind cases fallback args)
    (selected : switchChoice kind value cases fallback args = some (dest, values))
    (destAt : source.blocks.val[dest.val]? = some destination)
    (destInRange : dest < UScalar.cast .U32 source.blocks.len)
    (arity : destination.params.val.length = values.length)
    (state : State World)
    (point : state.frame.point = ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + old.instrs.val.length⟩)
    (read : (CoreToFullSsa.operand entry.params.val selector).read state.frame.regs = some value) :
    ∃ (newRow newDest newDefault : U32) (out : ssa.SsaBlock) (newCases : alloc.vec.Vec ssa.SwitchCase),
      target.blocks.val[newRow.val]? = some out ∧ out.term = .Switch selector kind newCases newDefault args ∧
      switchChoice kind value newCases newDefault args = some (newDest, values) ∧
      let pc := CoreToFullSsa.blockPc target base newRow.val + out.instrs.val.length
      step runtime (.extended afterTables afterRows) (state.atPc pc) =
        match step runtime (.extended beforeTables beforeRows) state with
        | .next events next => .next events (next.atPc (CoreToFullSsa.blockPc target base newDest.val))
        | other => other := by
  rcases RemoveUnreachable.production_layout rewritten with same | hLayout
  · exact (changed same).elim
  obtain ⟨layout⟩ := hLayout
  have oldReach := reachable layout.graph layout.graphRun
  obtain ⟨newRow, out, _, outAt, remapped, edgeAt⟩ := layout.control_site base entry.params.val oldAt oldReach
  have member : dest ∈ Ssa.termTargets old.term := by
    rw [control]
    simp only [Ssa.termTargets, List.mem_append, List.mem_map, List.mem_singleton]
    rw [switch_choice_find] at selected
    cases found : cases.val.find? (fun arm => switchMatches kind value arm.key) with
    | none =>
      have same : fallback = dest ∧ args.val = values := by simpa [found] using selected
      exact .inr same.1.symm
    | some arm =>
      have same : (arm.target, arm.args.val) = (dest, values) := by simpa [found] using selected
      exact .inl ⟨arm, List.mem_of_find?_eq_some found, congrArg Prod.fst same⟩
  have destReach := layout.edge_reachable oldAt oldReach destInRange (.inr member)
  obtain ⟨newDest, left, right, targetId, leftAt, rightAt, binds, destPc, direction⟩ :=
    edgeAt dest destination values destAt destReach arity
  rw [control] at remapped
  obtain ⟨newCases, newDefault, chosen, output, chosenAfter, mapped⟩ :=
    LiftCfgSimulation.remapped_switch_choice remapped value selected
  have equal : chosen = newDest := Option.some.inj
    ((show layout.ids.val[dest.val]? = some chosen by simpa using mapped).symm.trans targetId)
  subst chosen
  obtain ⟨targetEntry, targetEntryAt, _, targetParams⟩ := layout.entry entryAt
  have sourceHead : source.blocks.val.head? = some entry := by
    rwa [List.head?_eq_getElem?]
  have targetHead : target.blocks.val.head? = some targetEntry := by
    rwa [List.head?_eq_getElem?]
  obtain ⟨leftCases, leftElse, leftRows, leftDefault, leftFetch⟩ :=
    linked_switch_projection beforeLinked beforeMember beforePlaced sourceHead oldAt control
  obtain ⟨rightCases, rightElse, rightRows, rightDefault, rightFetch⟩ :=
    linked_switch_projection afterLinked afterMember afterPlaced targetHead outAt output
  have sameModule : target.mod_atom = source.mod_atom := by
    have projected := congrArg ssa.SsaFunction.mod_atom layout.shape
    exact projected
  rw [targetParams] at rightRows rightDefault rightFetch
  rw [sameModule] at rightFetch
  let pc := CoreToFullSsa.blockPc target base newRow.val + out.instrs.val.length
  have atBefore := leftFetch
  rw [← point] at atBefore
  have atAfter : (Program.extended afterTables afterRows).fetch (state.atPc pc).frame.point =
      some (.select kind (CoreToFullSsa.operand entry.params.val selector) rightCases rightElse) := by
    simpa [State.atPc, point, pc] using rightFetch
  have branchBefore := lowered_switch_destination leftRows leftDefault selected leftAt
  have branchAfter := lowered_switch_destination rightRows rightDefault chosenAfter rightAt
  have executesBefore := select_step_of_fetch runtime (.extended beforeTables beforeRows) state atBefore read
  have executesAfter := select_step_of_fetch runtime (.extended afterTables afterRows) (state.atPc pc) atAfter read
  refine ⟨newRow, newDest, newDefault, out, newCases, outAt, output, chosenAfter, ?_⟩
  change step runtime (.extended afterTables afterRows) (state.atPc pc) = _
  rw [executesBefore, executesAfter, branchBefore, branchAfter, ← destPc]
  exact LiftEdges.exec_remapped_edge runtime state pc left right binds (by simpa [point, pc] using direction)

end BeamcProofs.Sim.EndToEnd
