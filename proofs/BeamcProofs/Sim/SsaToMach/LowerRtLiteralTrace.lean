import BeamcProofs.Sim.SsaToMach.LowerRtLiteralRelocation
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution
import BeamcProofs.Refine.Stage

namespace BeamcProofs.Sim.SsaToMach.LowerRtLiteralTrace

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (blockPc operand slot)
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.FullPassSound Gvn
open BeamcCore.LowerRt.LiteralPlacementModel (Move)
open LowerRtReductionLink (strip stripEdit strip_closures relocated_read)
open LowerRtLiteralWriteback (literalFilter)
open LowerRtLiteralRelocation (omitted_literal_step keepAt paramsAtEntry)

private def moveAt (moves : List Move) (params : List ssa.ValId) (i : Nat) : Option Move :=
  moves.find? (fun m => slot params m.2.2.1 == i)

private def moveMask (moves : List Move) (params : List ssa.ValId) (i : Nat) : Bool :=
  (moveAt moves params i).isSome

private def maskAt (m base : Nat) (moves : List Move) (params : List ssa.ValId)
    (point : FullMachine.Point) (register : Nat) : Bool :=
  if point = ⟨m, base⟩ then moveMask moves params register else false

/-- The common compacted program can read a planned constant from its
literal table. Its saved frames still hold their own register files. -/
private def restore (m base limit : Nat) (moves : List Move) (params : List ssa.ValId)
    (literals : Nat → Option FullVal) (state : FullMachine.State World) : FullMachine.State World :=
  if state.currentModule = m ∧ base ≤ state.frame.point.pc ∧ state.frame.point.pc < limit then
    state.withRegs (fun i => ((moveAt moves params i).bind (fun move => literals move.2.2.2.val)).or
      (state.frame.regs i))
  else state

private def restoreFor {input normalized : ssa.SsaProgram} {index : Usize}
    (edit : FunctionEdit input normalized index) (moves : List Move) (state : FullMachine.State World) :
    FullMachine.State World :=
  restore edit.original.mod_atom.val edit.referenceBase
    (blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length)
    moves (paramsAtEntry edit.updated) (CoreToFullSsa.programLink (funIndex := none) normalized).literal state

private def takeRestored {input normalized : ssa.SsaProgram} {index : Usize}
    (edit : FunctionEdit input normalized index) (moves : List Move)
    (runtime : Runtime World) (program : FullSsa.Program) (s : FullMachine.State World) :
    TracedStep (FullMachine.State World) :=
  FullSsa.step runtime program (restoreFor edit moves s)

private theorem params_eq_of_layout {f g : ssa.SsaFunction} {flags : List Bool}
    (same : g.blocks.val.map (literalFilter flags).block = f.blocks.val.map (literalFilter flags).block) :
    paramsAtEntry g = paramsAtEntry f := by
  have rows := congrArg (List.map (fun b : LowerRtLiteralWriteback.WrittenBlock => b.2.1.val)) same
  simp only [List.map_map] at rows
  have eq : g.blocks.val.map (fun b => b.params.val) = f.blocks.val.map (fun b => b.params.val) := rows
  have heads := congrArg (fun l : List (List ssa.ValId) => l.head?.getD []) eq
  simpa only [List.head?_map, paramsAtEntry] using heads

private theorem params_strip {f : ssa.SsaFunction} {flags : List Bool} :
    paramsAtEntry (strip (literalFilter flags) f) = paramsAtEntry f := by
  unfold paramsAtEntry
  rw [show (strip (literalFilter flags) f).blocks.val = _ from LowerRtReductionLink.strip_rows _ _,
    List.head?_map, Option.map_map]
  rfl

private theorem move_mask_of_member {moves : List Move} {params : List ssa.ValId}
    {i : Nat} {m : Move} (member : m ∈ moves) (site : slot params m.2.2.1 = i) :
    moveMask moves params i = true := by
  unfold moveMask
  cases matchAt : moveAt moves params i
  · have misses := List.find?_eq_none.mp matchAt m member
    simp [site] at misses
  · rfl

private theorem selected_interval {input normalized : ssa.SsaProgram} {index : Usize}
    {edit : FunctionEdit input normalized index} {source normal : FullSsa.Program}
    {linked : LinkedReference edit source normal} {runtime : Runtime World} {before : FullMachine.State World}
    (activation : ActivationHistory linked runtime before) (m pc : Nat)
    (moduleAt : m = before.currentModule) (address : pc = edit.pcLayout before.currentModule before.frame.point.pc)
    (kept : edit.keepPc edit.referenceBase before.currentModule before.frame.point.pc = true) :
    (m = edit.original.mod_atom.val ∧ edit.referenceBase ≤ pc ∧
      pc < blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length) ↔
      activation.start = ⟨edit.original.mod_atom.val, edit.referenceBase⟩ := by
  have inActivation := activation.history.functionRun.inFunction activation.before.closed
  change activation.base ≤ before.frame.point.pc ∧ before.frame.point.pc <
    activation.base + activation.before.compiled.size at inActivation
  rw [← activation.before.end_pc] at inActivation
  have current : before.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  generalize hOrig : activation.originalFunction = orig at current inActivation
  generalize hBase : activation.base = base at inActivation
  have start : activation.start = ⟨orig.mod_atom.val, base⟩ := by
    simp only [ActivationHistory.start, hOrig, hBase]
  have paired := activation.paired
  rw [hOrig, hBase] at paired
  generalize activation.optimizedFunction = optimized at paired
  generalize activation.relocated = relocated at paired
  rw [start]
  cases paired with
  | otherModule other =>
    rw [moduleAt, current]
    simp [other]
  | before prior =>
    have below : before.frame.point.pc < edit.referenceBase := inActivation.2.trans_le prior
    have pcEq : pc = before.frame.point.pc :=
      address.trans (edit.position_before _ _ _ below.le)
    have baseBefore := inActivation.1.trans_lt below
    simp [pcEq, Nat.not_le_of_gt below, Nat.ne_of_lt baseBefore]
  | after sameModule later =>
    have after : blockPc edit.original edit.referenceBase edit.original.blocks.val.length ≤
        before.frame.point.pc := later.trans inActivation.1
    have moved := edit.position_after edit.referenceBase before.frame.point.pc after
    have pcAfter : blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length ≤ pc := by
      rw [address]
      change _ ≤ Compaction.position (edit.keepPc edit.referenceBase before.currentModule) before.frame.point.pc
      rw [current, sameModule, moved]
      exact Nat.le_add_right _ _
    have originalEnd : edit.referenceBase < blockPc edit.original edit.referenceBase edit.original.blocks.val.length := by
      have original := edit.selected_locations.1
      obtain ⟨code, _, _⟩ := linked_reference_function_at linked.sourceTranslation
        (List.mem_of_getElem? edit.sourceAt) original
      rw [code.end_pc]
      exact code.closed.entry
    have baseAfter := originalEnd.trans_le later
    simp [Nat.not_lt_of_ge pcAfter, Nat.ne_of_gt baseAfter]
  | selected =>
    rw [moduleAt, current]
    have low : edit.referenceBase ≤ pc := by
      rw [address, current]
      change _ ≤ Compaction.position (edit.keepPc edit.referenceBase edit.original.mod_atom.val) before.frame.point.pc
      simpa only [edit.position_before _ _ _ le_rfl] using
        Compaction.position_mono (edit.keepPc edit.referenceBase edit.original.mod_atom.val) inActivation.1
    have far := edit.position_after edit.referenceBase
      (blockPc edit.original edit.referenceBase edit.original.blocks.val.length) le_rfl
    rw [Nat.sub_self, Nat.add_zero] at far
    have high : pc < blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length := by
      rw [address, current]
      rw [current] at kept
      have advance := Compaction.position_next (edit.keepPc edit.referenceBase edit.original.mod_atom.val)
        before.frame.point.pc
      simp only [kept, ite_true] at advance
      change Compaction.position (edit.keepPc edit.referenceBase edit.original.mod_atom.val)
        before.frame.point.pc < _
      have successor : before.frame.point.pc + 1 ≤
          blockPc edit.original edit.referenceBase edit.original.blocks.val.length := inActivation.2
      have bound := Compaction.position_mono (edit.keepPc edit.referenceBase edit.original.mod_atom.val)
        successor
      rw [advance, far] at bound
      omega
    exact ⟨fun _ => rfl, fun _ => ⟨rfl, low, high⟩⟩


private def literalLink {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some f) (moves : List Move) (flags : List Bool)
    {external : Exports} {source normal : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p index (strip (literalFilter flags) f))
      ((stripEdit (literalFilter flags) atSlot).pcLayout.exports external) = some normal)
    (entries : ReferenceExternalEntries p external) :
    LinkedReference (stripEdit (literalFilter flags) atSlot) source normal :=
  ⟨external, before, after, entries, strip_closures _ atSlot,
    maskAt f.mod_atom.val (stripEdit (literalFilter flags) atSlot).referenceBase moves (paramsAtEntry f)⟩

private theorem omitted_literal_preserves {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some f) {moves : List Move} {flags : List Bool}
    (bitmap : LowerRtLiteralPlan.MoveFlags moves flags)
    {external : Exports} {source normal : FullSsa.Program} {runtime : Runtime World}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p index (strip (literalFilter flags) f))
      ((stripEdit (literalFilter flags) atSlot).pcLayout.exports external) = some normal)
    (entries : ReferenceExternalEntries p external)
    {a b : FullMachine.State World}
    (related : RelatedExecution (literalLink atSlot moves flags before after entries) runtime a b)
    (omitted : keepAt flags atSlot a.currentModule a.frame.point.pc = false) :
    ∃ next, FullSsa.step runtime source a = .next [] next ∧
      RelatedExecution (literalLink atSlot moves flags before after entries) runtime next b ∧
      next.currentModule = a.currentModule ∧ next.frame.point.pc = a.frame.point.pc + 1 := by
  let edit := stripEdit (literalFilter flags) atSlot
  obtain ⟨reached, activation, masks, saved, agreement⟩ := related
  have selected : activation.start = ⟨f.mod_atom.val, edit.referenceBase⟩ := by
    by_contra different
    obtain ⟨_, _, located⟩ := activation.location
    have remains := (activation.unchanged_code different located).1
    exact Bool.noConfusion (omitted.symm.trans remains)
  obtain ⟨dst, _, value, flagged, _, takes⟩ := omitted_literal_step atSlot before runtime omitted
  let next := a.advance.withRegs (a.frame.regs.write (slot (paramsAtEntry f) dst) value)
  have forgotten : activation.mask (slot (paramsAtEntry f) dst) = true := by
    change maskAt f.mod_atom.val edit.referenceBase moves (paramsAtEntry f)
      activation.start (slot (paramsAtEntry f) dst) = true
    rw [maskAt, ite_eq_left selected]
    obtain ⟨move, mem, valEq⟩ := (bitmap _).mp flagged
    exact move_mask_of_member mem (congrArg (slot (paramsAtEntry f)) (UScalar.eq_of_val_eq valEq))
  have localStep : ssaLocalStep runtime source a = .next [] next := by
    apply scopedStep_next.mpr
    refine ⟨takes, ?_, rfl, rfl⟩
    obtain ⟨_, _, instruction, block, loaded, decoded, dropped, _⟩ :=
      LowerRtReductionLink.omitted_instruction (literalFilter flags) atSlot before omitted
    cases instruction <;> try contradiction
    case ConstLiteral =>
      obtain ⟨_, _, rfl⟩ := LowerRtLiteralEntry.linked_literal_translation decoded
      simp [ssaLocalPoint, loaded, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  obtain ⟨continued, sameMask⟩ := activation.localStep reached
    (empty_reference_handlers before reached).1 localStep
  have registers : forgetRegisters activation.mask next.frame.regs =
      forgetRegisters activation.mask a.frame.regs := by
    funext i
    by_cases equal : i = slot (paramsAtEntry f) dst
    · simp [forgetRegisters, equal, forgotten]
    · simp [forgetRegisters, next, FullMachine.State.withRegs, RegFile.write, Ne.symm equal]
  have image : projectDuplicateFrame edit.pcLayout activation.mask next =
      projectDuplicateFrame edit.pcLayout activation.mask a := by
    have pc := Compaction.omitted_advance (keepAt flags atSlot)
      (a.withRegs (forgetRegisters activation.mask a.frame.regs)) omitted
    change edit.pcLayout.state ((a.withRegs (forgetRegisters activation.mask a.frame.regs)).advance) = _ at pc
    unfold projectDuplicateFrame
    rw [registers]
    exact pc
  have nextAgreement := agreement.eraseSource (after := next) rfl rfl image
  rw [← sameMask] at nextAgreement
  exact ⟨next, takes, ⟨.next reached takes, continued, masks, saved, nextAgreement⟩, rfl, rfl⟩

private def PlannedReads (runtime : Runtime World) (program : FullSsa.Program)
    (f : ssa.SsaFunction) (moves : List Move) : Prop :=
  ∀ {base} (code : ReferenceFunctionCode program f base) {process args callers state block}
    (_reached : ReachableReferenceRun code.cfg runtime program process args callers state)
    (_read : (program.blocks state.currentModule)[state.frame.point.pc]? = some block)
    {move : Move}, move ∈ moves →
    operand code.entry.params.val move.2.2.1 ∈ Compaction.blockOperands block →
    ∃ value, code.link.literal move.2.2.2.val = some value ∧
      (operand code.entry.params.val move.2.2.1).read state.frame.regs = some value

private theorem retained_literals_match {p : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some f) {moves : List Move} {flags : List Bool}
    {external : Exports} {source normal : FullSsa.Program} {runtime : Runtime World}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p index (strip (literalFilter flags) f))
      ((stripEdit (literalFilter flags) atSlot).pcLayout.exports external) = some normal)
    (entries : ReferenceExternalEntries p external)
    (sound : PlannedReads runtime source f moves)
    {a b : FullMachine.State World}
    (related : RelatedExecution (literalLink atSlot moves flags before after entries) runtime a b)
    (kept : keepAt flags atSlot a.currentModule a.frame.point.pc = true) :
    MatchedMachineResult (ActivationAgreement (literalLink atSlot moves flags before after entries) runtime)
      (FullSsa.step runtime source a)
      (takeRestored (stripEdit (literalFilter flags) atSlot) moves runtime normal b) := by
  let edit := stripEdit (literalFilter flags) atSlot
  let linked := literalLink atSlot moves flags before after entries
  obtain ⟨reachable, activation, masks, saved, same⟩ := related
  obtain ⟨block, read, atBlock⟩ := activation.location
  have post := relocated_read (literalFilter flags) atSlot before after read kept
  have moduleAt : b.currentModule = a.currentModule := same.moduleAtom
  have address : b.frame.point.pc = edit.pcLayout a.currentModule a.frame.point.pc :=
    congrArg FullMachine.Point.pc same.point
  have location : (b.currentModule = edit.original.mod_atom.val ∧ edit.referenceBase ≤ b.frame.point.pc ∧
      b.frame.point.pc < blockPc edit.updated edit.referenceBase edit.updated.blocks.val.length) ↔
      activation.start = ⟨f.mod_atom.val, edit.referenceBase⟩ :=
    selected_interval activation b.currentModule b.frame.point.pc moduleAt address kept
  let restored := restoreFor edit moves b
  have pointEq : restored.currentModule = b.currentModule ∧ restored.frame.point.pc = b.frame.point.pc := by
    unfold restored restoreFor restore
    split <;> exact ⟨rfl, rfl⟩
  obtain ⟨known, resolver, linkEq⟩ := linked_reference_function_at before
    (List.mem_of_getElem? atSlot) edit.selected_locations.1
  have params : paramsAtEntry f = known.entry.params.val := by
    simp [paramsAtEntry, known.entryRead]
  have eqParams : paramsAtEntry edit.updated = paramsAtEntry f := params_strip
  have shape : StateAgreement edit.pcLayout activation.mask masks a restored := by
    have old : StateAgreement edit.pcLayout activation.mask masks a b := same
    unfold restored restoreFor restore
    split
    · rename_i inside
      have selected := location.mp inside
      refine ⟨⟨old.frame.control, ?_⟩, old.callers, old.process⟩
      intro i live
      change maskAt _ _ moves (paramsAtEntry f) activation.start i = false at live
      rw [maskAt, ite_eq_left selected] at live
      cases value : moveAt moves (paramsAtEntry f) i with
      | none =>
        have sameReg := old.frame.registers i (by
          change maskAt _ _ moves (paramsAtEntry f) activation.start i = false
          rw [maskAt, ite_eq_left selected]
          exact live)
        simpa only [eqParams, FullMachine.State.withRegs, value, Option.bind_none, Option.none_or] using sameReg
      | some _ => simp [moveMask, value] at live
    · exact old
  have reads : ∀ arg ∈ Compaction.blockOperands block,
      arg.read restored.frame.regs = arg.read a.frame.regs := by
    intro arg used
    cases arg with
    | constant value => rfl
    | param register =>
      cases register with
      | zero => rfl
      | succ i =>
        by_cases selected : activation.start = ⟨f.mod_atom.val, edit.referenceBase⟩
        · have inside := location.mpr selected
          change (FullSsa.Operand.param (i + 1)).read restored.frame.regs = _
          simp only [restored, restoreFor, restore, ite_eq_left inside, FullMachine.State.withRegs,
            eqParams, FullSsa.Operand.read]
          cases found : moveAt moves (paramsAtEntry f) i with
          | none =>
            simp only [Option.bind_none, Option.none_or]
            exact (same.frame.registers i (by
              change maskAt _ _ moves (paramsAtEntry f) activation.start i = false
              simp [maskAt, selected, moveMask, found])).symm
          | some move =>
            have member := List.mem_of_find?_eq_some found
            have registerAt : slot (paramsAtEntry f) move.2.2.1 = i :=
              beq_iff_eq.mp (List.find?_some (p := fun candidate : Move => slot (paramsAtEntry f) candidate.2.2.1 == i) found)
            obtain ⟨initial, args, history⟩ :=
              activation.selected_reachable_run known resolver linkEq selected
            have usedAt : operand known.entry.params.val move.2.2.1 ∈ Compaction.blockOperands block := by
              simpa only [CoreToFullSsa.operand, ← params, registerAt] using used
            obtain ⟨value, literal, readValue⟩ := sound known history read member usedAt
            simp only [CoreToFullSsa.operand, ← params, registerAt, FullSsa.Operand.read] at readValue
            rw [edit.linked_literals, ← linkEq]
            simp [literal, readValue]
        · have noRestore := mt location.mp selected
          have sameReg := (same.frame.registers i (by
            change maskAt f.mod_atom.val edit.referenceBase moves (paramsAtEntry f) activation.start i = false
            rw [maskAt, ite_eq_right selected])).symm
          simpa only [restored, restoreFor, restore, ite_eq_right noRestore, FullSsa.Operand.read] using sameReg
  have noHandlers := empty_reference_handlers before reachable
  have adequacy := reference_code_shape before read
  have direct := atBlock.direct_entry activation.originalLink activation.originalResolve
  have sourceModule : a.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  rw [← sourceModule] at direct
  rw [FullSsa.step, read, takeRestored]
  change MatchedMachineResult _ _ (FullSsa.step runtime normal restored)
  rw [FullSsa.step, pointEq.1, pointEq.2, moduleAt, address, post]
  exact retained_exec_matches activation reachable saved shape noHandlers read adequacy direct kept id reads


section Simulations

variable {p normalized : ssa.SsaProgram} {index : Usize} {edit : FunctionEdit p normalized index}
  {source normal : FullSsa.Program} {runtime : Runtime World}
  {linked : LinkedReference edit source normal} {moves : List Move}

private abbrev compactor (edit : FunctionEdit p normalized index) := edit.keepPc edit.referenceBase

private def EraseStep (linked : LinkedReference edit source normal) (runtime : Runtime World) : Prop :=
  ∀ {a b}, RelatedExecution linked runtime a b →
    compactor edit a.currentModule a.frame.point.pc = false →
    ∃ next, FullSsa.step runtime source a = .next [] next ∧ RelatedExecution linked runtime next b ∧
      next.currentModule = a.currentModule ∧ next.frame.point.pc = a.frame.point.pc + 1

private def RetainedStep (linked : LinkedReference edit source normal) (runtime : Runtime World)
    (moves : List Move) : Prop :=
  ∀ {a b}, RelatedExecution linked runtime a b →
    compactor edit a.currentModule a.frame.point.pc = true →
    MatchedMachineResult (ActivationAgreement linked runtime)
      (FullSsa.step runtime source a) (takeRestored edit moves runtime normal b)

private def toCompacted (erase : EraseStep linked runtime) (retain : RetainedStep linked runtime moves) :
    StutteringSimulation (FullSsa.step runtime source) (takeRestored edit moves runtime normal) where
  related := RelatedExecution linked runtime
  rank := fun a _ => (source.blocks a.currentModule).size - a.frame.point.pc
  continuing := by
    intro a b related trace next takes
    cases flag : compactor edit a.currentModule a.frame.point.pc with
    | false =>
      obtain ⟨advanced, silent, still, sameModule, inc⟩ := erase related flag
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic silent takes
      refine ⟨0, [], b, .nil b, still, rfl, fun _ => ?_⟩
      obtain ⟨_, activation, _, _, _⟩ := related
      obtain ⟨_, loaded, _⟩ := activation.location
      have inside := (Array.getElem?_eq_some_iff.mp loaded).1
      rw [sameModule, inc]
      omega
    | true =>
      have pairedStep := retain related flag
      rw [takes] at pairedStep
      generalize ran : takeRestored edit moves runtime normal b = result at pairedStep
      cases pairedStep with
      | next preserves =>
        refine ⟨1, trace, _, ?_, ⟨.next related.1 takes, preserves⟩, rfl, by omega⟩
        simpa only [List.append_nil] using Segment.cons ran (.nil _)
  finished := by
    intro a b related trace final takes
    cases flag : compactor edit a.currentModule a.frame.point.pc with
    | false =>
      obtain ⟨_, silent, _⟩ := erase related flag
      rw [takes] at silent
      contradiction
    | true =>
      have pairedStep := retain related flag
      rw [takes] at pairedStep
      generalize ran : takeRestored edit moves runtime normal b = result at pairedStep
      cases pairedStep
      exact ⟨0, [], trace, b, .nil b, ran, rfl⟩
  suspended := by
    intro a b related trace next takes
    cases flag : compactor edit a.currentModule a.frame.point.pc with
    | false =>
      obtain ⟨_, silent, _⟩ := erase related flag
      rw [takes] at silent
      contradiction
    | true =>
      have pairedStep := retain related flag
      rw [takes] at pairedStep
      generalize ran : takeRestored edit moves runtime normal b = result at pairedStep
      cases pairedStep with
      | blocked preserves =>
        exact ⟨0, [], trace, b, _, .nil b, ran, ⟨.blocked related.1 takes, preserves⟩, rfl⟩

private def fromCompacted (erase : EraseStep linked runtime) (retain : RetainedStep linked runtime moves) :
    StutteringSimulation (takeRestored edit moves runtime normal) (FullSsa.step runtime source) where
  related := fun b a => RelatedExecution linked runtime a b
  rank := fun _ _ => 0
  continuing := by
    intro b a related trace next takes
    obtain ⟨steps, ready, path, still, kept⟩ := replay_to_kept erase related
    have pairedStep := retain still kept
    rw [takes] at pairedStep
    generalize stepAt : FullSsa.step runtime source ready = result at pairedStep
    cases pairedStep with
    | next preserves =>
      rename_i advanced
      have advance : Segment (FullSsa.step runtime source) ready 1 trace advanced := by
        simpa only [List.append_nil] using Segment.cons stepAt (.nil _)
      exact ⟨steps + 1, trace, _, path.append advance, ⟨.next still.1 stepAt, preserves⟩, rfl, by omega⟩
  finished := by
    intro b a related trace final takes
    obtain ⟨steps, ready, path, still, kept⟩ := replay_to_kept erase related
    have pairedStep := retain still kept
    rw [takes] at pairedStep
    generalize stepAt : FullSsa.step runtime source ready = result at pairedStep
    cases pairedStep
    exact ⟨steps, [], trace, ready, path, stepAt, rfl⟩
  suspended := by
    intro b a related trace next takes
    obtain ⟨steps, ready, path, still, kept⟩ := replay_to_kept erase related
    have pairedStep := retain still kept
    rw [takes] at pairedStep
    generalize stepAt : FullSsa.step runtime source ready = result at pairedStep
    cases pairedStep with
    | blocked preserves =>
      exact ⟨steps, [], trace, ready, _, path, stepAt, ⟨.blocked still.1 stepAt, preserves⟩, rfl⟩

end Simulations


open LowerRtReductionLink (ExternalOutside replacement_at replace_twice fixed_externals
  strip_reference strip_of_layout)
open LowerRtPlacement (functionHeader)

private theorem replacement_reference_base {p : ssa.SsaProgram} {index : Usize} {f g : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some f) (moduleEq : g.mod_atom = f.mod_atom)
    (flags : List Bool) :
    (stripEdit (literalFilter flags) (replacement_at atSlot g)).referenceBase =
      (stripEdit (literalFilter flags) atSlot).referenceBase := by
  unfold FunctionEdit.referenceBase FunctionReplacement.referenceBase
  simp only [stripEdit, replaceFunction, alloc.vec.Vec.set_val_eq,
    List.take_set_of_le (Nat.le_refl _), moduleEq]

/-- Production literal placement preserves the finite observations of any
call started at its linked function entry. Both linked executions use the
same compacted program, including after saving or returning to a caller. -/
theorem apply_moves_finite (runtime : Runtime World)
    {p : ssa.SsaProgram} {index : Usize} {input output : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some input)
    {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool input = ok true)
    (plan : BeamcCore.LowerRt.lower_rt.literal_placement.plan input = ok (moves, flags))
    (applied : BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves input moves.deref flags.deref = ok output)
    (checked : ssa.verify.verify_code input = ok 0#u8)
    (rowsFit : input.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount input.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments input = ok graph → graph.slist.val.length < 2 ^ 32)
    {external : Exports} (outside : ExternalOutside external input.mod_atom.val)
    (sourceEntries : ReferenceExternalEntries p external)
    (targetEntries : ReferenceExternalEntries (replaceFunction p index output) external)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p index output) external = some target)
    (call : ExportedCall) (process : Process World)
    {original placed : FullMachine.Point}
    (validSource : call.ValidFor source) (validTarget : call.ValidFor target)
    (sourceEntry : call.entry source = some original) (targetEntry : call.entry target = some placed) :
    ObservableTraceRefines
      (executionTraces runtime target (FullMachine.State.initial placed process call.args))
      (executionTraces runtime source (FullMachine.State.initial original process call.args)) := by
  obtain ⟨_, _, _, bitmap, _⟩ := LowerRtLiteralPlan.plan_moves large plan
  let policy := literalFilter flags.val
  have layout : functionHeader output = functionHeader input ∧
      output.blocks.val.map policy.block = input.blocks.val.map policy.block := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using LowerRtLiteralWriteback.apply_moves_erased_layout
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using bitmap) applied
  have modEq := congrArg ssa.SsaFunction.mod_atom layout.1
  change output.mod_atom = input.mod_atom at modEq
  have finalOutside : ExternalOutside external output.mod_atom.val := by rwa [modEq]
  have newSlot := replacement_at atSlot output
  let edit := stripEdit policy atSlot
  let finalEdit := stripEdit policy newSlot
  have sameFunc := strip_of_layout policy layout
  have sameCore : replaceFunction (replaceFunction p index output) index (strip policy output) =
      replaceFunction p index (strip policy input) := by
    rw [replace_twice, sameFunc]
  obtain ⟨normal, sourceRun⟩ := strip_reference policy atSlot before
  have targetRun : CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p index output) index
      (strip policy output)) (finalEdit.pcLayout.exports external) = some normal := by
    have finalExternal : finalEdit.pcLayout.exports external = external :=
      fixed_externals policy newSlot finalOutside
    rw [finalExternal, sameCore, ← fixed_externals policy atSlot outside]
    exact sourceRun
  let fromSource := literalLink atSlot moves.val flags.val before sourceRun sourceEntries
  let fromTarget := literalLink newSlot moves.val flags.val after targetRun targetEntries
  have sourceSound : PlannedReads runtime source input moves.val := by
    intro _ code _ _ _ _ _ reached read move present used
    exact LowerRtLiteralEntry.planned_literal_at_linked_read code checked rowsFit fits edgesFit
      large plan present reached read used
  have targetSound : PlannedReads runtime target output moves.val := by
    intro _ code _ _ _ _ _ reached read move present used
    exact LowerRtLiteralRelocation.placed_literal_at_linked_read code checked fits large plan applied present reached read used
  let sourceSim := fromCompacted (linked := fromSource)
    (omitted_literal_preserves atSlot bitmap before sourceRun sourceEntries)
    (retained_literals_match atSlot before sourceRun sourceEntries sourceSound)
  let targetSim := toCompacted (linked := fromTarget)
    (omitted_literal_preserves newSlot bitmap after targetRun targetEntries)
    (retained_literals_match newSlot after targetRun targetEntries targetSound)
  have commonStep : takeRestored finalEdit moves.val runtime normal = takeRestored edit moves.val runtime normal := by
    funext state
    unfold takeRestored restoreFor
    change FullSsa.step runtime normal
      (restore output.mod_atom.val finalEdit.referenceBase
        (blockPc (strip policy output) finalEdit.referenceBase (strip policy output).blocks.val.length)
        moves.val (paramsAtEntry (strip policy output))
        (CoreToFullSsa.programLink (funIndex := none) (replaceFunction (replaceFunction p index output) index (strip policy output))).literal
        state) = _
    rw [modEq, replacement_reference_base atSlot modEq flags.val, sameCore, sameFunc]
    rfl
  have sourceExports := (edit.reference_tables fromSource.closureRelocation before sourceRun).1
  have targetExports := (finalEdit.reference_tables fromTarget.closureRelocation after targetRun).1
  have normalSource := edit.pcLayout.exportedCall_entry call sourceExports
  have normalTarget := finalEdit.pcLayout.exportedCall_entry call targetExports
  rw [sourceEntry] at normalSource
  rw [targetEntry] at normalTarget
  have sourceStart : sourceSim.related
      (FullMachine.State.initial (edit.pcLayout.point original) process call.args)
      (FullMachine.State.initial original process call.args) :=
    fromSource.initial call process validSource sourceEntry normalSource
  have targetStart : targetSim.related
      (FullMachine.State.initial placed process call.args)
      (FullMachine.State.initial (edit.pcLayout.point original) process call.args) := by
    have relocated : finalEdit.pcLayout.point placed = edit.pcLayout.point original :=
      Option.some.inj (normalTarget.symm.trans normalSource)
    rw [← relocated]
    exact fromTarget.initial call process validTarget targetEntry normalTarget
  have lowered := targetSim.finite targetStart
  change ObservableTraceRefines (executionTraces runtime target _)
    (fun trace => ∃ fuel, (TracedStep.run (takeRestored finalEdit moves.val runtime normal) fuel _).1 = trace) at lowered
  rw [commonStep] at lowered
  exact fun _ trace => sourceSim.finite sourceStart _ (lowered _ trace)


/-! ### Resumable hops (`P-LOWSEM` L5) -/

section Hops

open BeamcProofs.Top (ResumableHop resumeStep StageResumable SafeHop)

variable {p normalized : ssa.SsaProgram} {index : Usize} {edit : FunctionEdit p normalized index}
  {source normal : FullSsa.Program} {runtime : Runtime World}
  {linked : LinkedReference edit source normal} {moves : List Move}

private theorem to_stuck (erase : EraseStep linked runtime) (retain : RetainedStep linked runtime moves)
    {a b : FullMachine.State World} (rel : RelatedExecution linked runtime a b)
    (stuck : FullSsa.step runtime source a = .stuck) :
    takeRestored edit moves runtime normal b = .stuck := by
  cases flag : compactor edit a.currentModule a.frame.point.pc with
  | false =>
    obtain ⟨_, silent, _⟩ := erase rel flag
    rw [stuck] at silent
    cases silent
  | true =>
    have m := retain rel flag
    rw [stuck] at m
    generalize ran : takeRestored edit moves runtime normal b = r at m
    cases m
    rfl

private theorem from_stuck (erase : EraseStep linked runtime) (retain : RetainedStep linked runtime moves)
    {a b : FullMachine.State World} (rel : RelatedExecution linked runtime a b)
    (stuck : takeRestored edit moves runtime normal b = .stuck) :
    ∃ n trace s', Segment (resumeStep (FullSsa.step runtime source)) a n trace s' ∧
      FullSsa.step runtime source s' = .stuck := by
  obtain ⟨steps, ready, path, still, kept⟩ := replay_to_kept erase rel
  have m := retain still kept
  rw [stuck] at m
  generalize stepAt : FullSsa.step runtime source ready = r at m
  cases m
  exact ⟨steps, [], ready, path.resume, stepAt⟩

end Hops

open BeamcProofs.Top (ResumableHop StageResumable SafeHop)

/-- **L5.** Production literal placement refines the function it rewrites, resumably, from the
two linked entries of any exported call. -/
theorem apply_moves_hop (runtime : Runtime World)
    {p : ssa.SsaProgram} {index : Usize} {input output : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some input)
    {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool input = ok true)
    (plan : BeamcCore.LowerRt.lower_rt.literal_placement.plan input = ok (moves, flags))
    (applied : BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves input moves.deref flags.deref = ok output)
    (checked : ssa.verify.verify_code input = ok 0#u8)
    (rowsFit : input.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount input.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments input = ok graph → graph.slist.val.length < 2 ^ 32)
    {external : Exports} (outside : ExternalOutside external input.mod_atom.val)
    (sourceEntries : ReferenceExternalEntries p external)
    (targetEntries : ReferenceExternalEntries (replaceFunction p index output) external)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p index output) external = some target)
    (call : ExportedCall) (process : Process World)
    {original placed : FullMachine.Point}
    (validSource : call.ValidFor source) (validTarget : call.ValidFor target)
    (sourceEntry : call.entry source = some original) (targetEntry : call.entry target = some placed) :
    Nonempty (ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source)
      (FullMachine.State.initial placed process call.args)
      (FullMachine.State.initial original process call.args)) := by
  obtain ⟨_, _, _, bitmap, _⟩ := LowerRtLiteralPlan.plan_moves large plan
  let policy := literalFilter flags.val
  have layout : functionHeader output = functionHeader input ∧
      output.blocks.val.map policy.block = input.blocks.val.map policy.block := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using LowerRtLiteralWriteback.apply_moves_erased_layout
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using bitmap) applied
  have modEq := congrArg ssa.SsaFunction.mod_atom layout.1
  change output.mod_atom = input.mod_atom at modEq
  have finalOutside : ExternalOutside external output.mod_atom.val := by rwa [modEq]
  have newSlot := replacement_at atSlot output
  let edit := stripEdit policy atSlot
  let finalEdit := stripEdit policy newSlot
  have sameFunc := strip_of_layout policy layout
  have sameCore : replaceFunction (replaceFunction p index output) index (strip policy output) =
      replaceFunction p index (strip policy input) := by
    rw [replace_twice, sameFunc]
  obtain ⟨normal, sourceRun⟩ := strip_reference policy atSlot before
  have targetRun : CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p index output) index
      (strip policy output)) (finalEdit.pcLayout.exports external) = some normal := by
    have finalExternal : finalEdit.pcLayout.exports external = external :=
      fixed_externals policy newSlot finalOutside
    rw [finalExternal, sameCore, ← fixed_externals policy atSlot outside]
    exact sourceRun
  let fromSource := literalLink atSlot moves.val flags.val before sourceRun sourceEntries
  let fromTarget := literalLink newSlot moves.val flags.val after targetRun targetEntries
  have sourceSound : PlannedReads runtime source input moves.val := by
    intro _ code _ _ _ _ _ reached read move present used
    exact LowerRtLiteralEntry.planned_literal_at_linked_read code checked rowsFit fits edgesFit
      large plan present reached read used
  have targetSound : PlannedReads runtime target output moves.val := by
    intro _ code _ _ _ _ _ reached read move present used
    exact LowerRtLiteralRelocation.placed_literal_at_linked_read code checked fits large plan applied present reached read used
  let sourceSim := fromCompacted (linked := fromSource)
    (omitted_literal_preserves atSlot bitmap before sourceRun sourceEntries)
    (retained_literals_match atSlot before sourceRun sourceEntries sourceSound)
  let targetSim := toCompacted (linked := fromTarget)
    (omitted_literal_preserves newSlot bitmap after targetRun targetEntries)
    (retained_literals_match newSlot after targetRun targetEntries targetSound)
  have commonStep : takeRestored finalEdit moves.val runtime normal = takeRestored edit moves.val runtime normal := by
    funext state
    unfold takeRestored restoreFor
    change FullSsa.step runtime normal
      (restore output.mod_atom.val finalEdit.referenceBase
        (blockPc (strip policy output) finalEdit.referenceBase (strip policy output).blocks.val.length)
        moves.val (paramsAtEntry (strip policy output))
        (CoreToFullSsa.programLink (funIndex := none) (replaceFunction (replaceFunction p index output) index (strip policy output))).literal
        state) = _
    rw [modEq, replacement_reference_base atSlot modEq flags.val, sameCore, sameFunc]
    rfl
  have sourceExports := (edit.reference_tables fromSource.closureRelocation before sourceRun).1
  have targetExports := (finalEdit.reference_tables fromTarget.closureRelocation after targetRun).1
  have normalSource := edit.pcLayout.exportedCall_entry call sourceExports
  have normalTarget := finalEdit.pcLayout.exportedCall_entry call targetExports
  rw [sourceEntry] at normalSource
  rw [targetEntry] at normalTarget
  have sourceStart : sourceSim.related
      (FullMachine.State.initial (edit.pcLayout.point original) process call.args)
      (FullMachine.State.initial original process call.args) :=
    fromSource.initial call process validSource sourceEntry normalSource
  have targetStart : targetSim.related
      (FullMachine.State.initial placed process call.args)
      (FullMachine.State.initial (edit.pcLayout.point original) process call.args) := by
    have relocated : finalEdit.pcLayout.point placed = edit.pcLayout.point original :=
      Option.some.inj (normalTarget.symm.trans normalSource)
    rw [← relocated]
    exact fromTarget.initial call process validTarget targetEntry normalTarget
  have targetHop := ResumableHop.ofStuttering targetSim targetStart
    (fun rel stuck => ⟨0, [], _, .nil _, to_stuck
      (omitted_literal_preserves newSlot bitmap after targetRun targetEntries)
      (retained_literals_match newSlot after targetRun targetEntries targetSound) rel stuck⟩)
  rw [commonStep] at targetHop
  have sourceHop := ResumableHop.ofStuttering sourceSim sourceStart
    (fun rel stuck => from_stuck
      (omitted_literal_preserves atSlot bitmap before sourceRun sourceEntries)
      (retained_literals_match atSlot before sourceRun sourceEntries sourceSound) rel stuck)
  exact ⟨ResumableHop.trans sourceHop targetHop⟩

private theorem closures_signatures (layout : PcLayout) (funs : FunEntries) :
    funSignatures (layout.closures funs) = funSignatures funs := by
  funext m i
  simp only [funSignatures, PcLayout.closures]
  cases funs m i <;> rfl

/-- **L5** at the program level: production literal placement on one function is a resumable
stage of the linked program (`StageResumable`). -/
theorem apply_moves_stage (runtime : Runtime World)
    {p : ssa.SsaProgram} {index : Usize} {input output : ssa.SsaFunction}
    (atSlot : p.functions.val[index.val]? = some input)
    {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : BeamcCore.LowerRt.lower_rt.literal_placement.has_large_pool input = ok true)
    (plan : BeamcCore.LowerRt.lower_rt.literal_placement.plan input = ok (moves, flags))
    (applied : BeamcCore.LowerRt.lower_rt.literal_placement.apply_moves input moves.deref flags.deref = ok output)
    (checked : ssa.verify.verify_code input = ok 0#u8)
    (rowsFit : input.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount input.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments input = ok graph → graph.slist.val.length < 2 ^ 32)
    {external : Exports} (outside : ExternalOutside external input.mod_atom.val)
    (sourceEntries : ReferenceExternalEntries p external)
    (targetEntries : ReferenceExternalEntries (replaceFunction p index output) external)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p index output) external = some target) :
    StageResumable runtime external none p (replaceFunction p index output) := by
  obtain ⟨_, _, _, bitmap, _⟩ := LowerRtLiteralPlan.plan_moves large plan
  let policy := literalFilter flags.val
  have layout : functionHeader output = functionHeader input ∧
      output.blocks.val.map policy.block = input.blocks.val.map policy.block := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using LowerRtLiteralWriteback.apply_moves_erased_layout
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using bitmap) applied
  have modEq := congrArg ssa.SsaFunction.mod_atom layout.1
  change output.mod_atom = input.mod_atom at modEq
  have finalOutside : ExternalOutside external output.mod_atom.val := by rwa [modEq]
  have newSlot := replacement_at atSlot output
  let edit := stripEdit policy atSlot
  let finalEdit := stripEdit policy newSlot
  have sameFunc := strip_of_layout policy layout
  have sameCore : replaceFunction (replaceFunction p index output) index (strip policy output) =
      replaceFunction p index (strip policy input) := by
    rw [replace_twice, sameFunc]
  obtain ⟨normal, sourceRun⟩ := strip_reference policy atSlot before
  have targetRun : CoreToFullSsa.program (funIndex := none) (replaceFunction (replaceFunction p index output) index
      (strip policy output)) (finalEdit.pcLayout.exports external) = some normal := by
    have finalExternal : finalEdit.pcLayout.exports external = external :=
      fixed_externals policy newSlot finalOutside
    rw [finalExternal, sameCore, ← fixed_externals policy atSlot outside]
    exact sourceRun
  let fromSource := literalLink atSlot moves.val flags.val before sourceRun sourceEntries
  let fromTarget := literalLink newSlot moves.val flags.val after targetRun targetEntries
  have srcT := edit.reference_tables fromSource.closureRelocation before sourceRun
  have tgtT := finalEdit.reference_tables fromTarget.closureRelocation after targetRun
  have sigs : funSignatures target.funs = funSignatures source.funs := by
    have h := congrArg funSignatures (tgtT.2.1.symm.trans srcT.2.1)
    simpa only [closures_signatures] using h
  refine ⟨source, target, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_of_program before,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_of_program after, tgtT.2.2.symm.trans srcT.2.2, sigs, ?_, ?_⟩
  · intro call
    have h := congrArg Option.isSome
      ((finalEdit.pcLayout.exportedCall_entry call tgtT.1).symm.trans
        (edit.pcLayout.exportedCall_entry call srcT.1))
    simpa only [Option.isSome_map] using h
  · intro call process s t _ valid hs ht _
    have validT : call.ValidFor target := by
      intro v mem
      rw [sigs]
      exact valid v mem
    exact apply_moves_hop runtime atSlot large plan applied checked rowsFit fits edgesFit outside
      sourceEntries targetEntries before after call process valid validT hs ht

end BeamcProofs.Sim.SsaToMach.LowerRtLiteralTrace
