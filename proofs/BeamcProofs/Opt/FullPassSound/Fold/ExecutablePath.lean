import BeamcProofs.Opt.FullPassSound.Fold.Executable
import BeamcProofs.Opt.FullPassSound.Fold.ReachableBranch
import BeamcProofs.Opt.FullPassSound.Fold.TerminatorExecution
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceEdges
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Gvn.ReachableHistory
import BeamcProofs.Opt.FactsCheckSound

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (EdgesOK check_function_sound)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (bind_eq_ok push_ok termTargets)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand edge term)
open Licm (SourcePoint SourceTransfer reference_edge_exists)

private theorem jump_lands {runtime : Runtime World} {before after : State World}
    {trace : Trace} {target : Nat}
    (actual : FullMachine.jump runtime before target = .next trace after) :
    after.frame.point.pc = target := by
  unfold FullMachine.jump at actual
  split at actual
  · generalize charged : before.charge runtime 1 = pair at actual
    cases pair with
    | mk events state =>
      exact congrArg (fun s : State World => s.frame.point.pc) (TracedStep.next.inj actual).2.symm
  · exact congrArg (fun s : State World => s.frame.point.pc) (TracedStep.next.inj actual).2.symm

theorem exec_edge_lands {runtime : Runtime World} {before after : State World}
    {trace : Trace} {selected : Edge}
    (actual : execEdge runtime before selected = .next trace after) :
    after.frame.point.pc = selected.target := by
  unfold execEdge at actual
  split at actual
  · cases actual
  · exact jump_lands actual

private theorem conditional_lands {program : Program} {runtime : Runtime World}
    {before after : State World} {trace : Trace}
    {condition : Operand} {left right : Edge} {value : Bool}
    (read : condition.read before.frame.regs = some (.bool value))
    (actual : execTerm runtime program before (.condBr condition left right) = .next trace after) :
    after.frame.point.pc = (if value then left else right).target :=
  exec_edge_lands (by simpa only [execTerm, read] using actual)

private theorem produced_branch_arms {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (result : opt.ir.term_arms (.Branch cond yes ys no ns) (alloc.vec.Vec.new _) = ok arms) :
    arms.val = [(opt.ir.ARM_THEN, yes), (opt.ir.ARM_ELSE, no)] := by
  simp only [opt.ir.term_arms, bind_eq_ok] at result
  obtain ⟨first, pushed, added⟩ := result
  rw [push_ok _ _ _ added, push_ok _ _ _ pushed]
  unfold opt.ir.ARM_THEN opt.ir.ARM_ELSE
  rfl

private theorem checked_arm {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {values : Slice witness.ValFact} {term : ssa.SsaTerm} {arm : U32} {dest : ssa.BlockId}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (enumerated : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms)
    (checked : EdgesOK f defs values term)
    (selected : (arm, dest) ∈ arms.val) :
    ∃ refined, opt.facts.refine_arm f defs values term arm = ok refined := by
  obtain ⟨parsed, produced, required⟩ := checked
  cases Result.ok_injective (produced.symm.trans enumerated)
  obtain ⟨index, located⟩ := List.mem_iff_getElem?.mp selected
  obtain ⟨inside, indexAt⟩ := List.getElem?_eq_some_iff.mp located
  obtain ⟨actual, computed, obligations⟩ := required index inside
  rw [indexAt] at computed
  exact ⟨actual, computed⟩

/-- Only an arm actually taken by the reference execution needs to
preserve executability. A state stuck while reading the condition never
contributes a successor to its activation history. -/
def TakenArmFeasible (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite)
    (values : Slice witness.ValFact) (entry : List ssa.ValId) (regs : RegFile)
    (original : ssa.SsaTerm) : Prop :=
  ∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
    original = .Branch cond yes ys no ns →
    ∀ value : Bool, (operand entry cond).read regs = some (.bool value) →
      ∀ refined, opt.facts.refine_arm f defs values original
        (if value then opt.ir.ARM_THEN else opt.ir.ARM_ELSE) = ok refined →
      refined.feasible = true

/-- The taken arm uses the facts of the condition and the verified
operands of the comparison that produced it. -/
theorem reference_taken_arm_feasible {program : Program} {runtime : Runtime World}
    {original staged : ssa.SsaFunction} {base : Nat} {process : Process World}
    {args : List FullVal} {callers : List Continuation} {state : State World}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {values : Slice witness.ValFact}
    (code : ReferenceFunctionCode program original base) (point : SourcePoint original)
    (verified : ssa.verify.verify_code original = ok 0#u8)
    (rowFit : original.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments original = ok g → g.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites original = ok defs)
    (origins : ComparisonOrigins original staged)
    (pc : state.frame.point.pc = point.pc base)
    (terminal : point.column = point.block.instrs.val.length)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    (known : ∀ {id fact value}, ReferenceValueInScope code id state.frame.point.pc →
      (operand code.entry.params.val id).read state.frame.regs = some value →
      opt.facts.get values id = ok fact → FactsProofs.gamma fact (factValue value)) :
    TakenArmFeasible staged defs.deref values code.entry.params.val state.frame.regs point.block.term := by
  intro cond yes no ys ns branch value read refined computed
  rw [branch, refine_branch_arm] at computed
  have location : state.frame.point.pc =
      blockPc original base point.row.val + point.block.instrs.val.length := by
    simpa only [SourcePoint.pc, terminal] using pc
  exact (reference_taken_branch_facts code verified rowFit codeFit edgesFit definitions origins
    point.atRow location history known branch read computed).1

/-- A normal transition observed inside an activation selects the
production arm of the exact original terminator, including when both
arms lead to the same row. Its refinement comes from the extracted checker. -/
theorem reference_executable_term {program : Program} {runtime : Runtime World} {f : ssa.SsaFunction}
    {base : Nat} {before after : State World} {writes : List Nat}
    {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    (code : ReferenceFunctionCode program f base) (here next : SourcePoint f)
    (sourceMod : before.currentModule = f.mod_atom.val)
    (atSource : before.frame.point.pc = here.pc base)
    (atTarget : after.frame.point.pc = next.pc base)
    (terminal : here.column = here.block.instrs.val.length)
    (normal : next.row ∈ termTargets here.block.term)
    (transfer : ReferenceTransfer runtime program before after writes)
    (checked : EdgesOK f defs values here.block.term)
    (feasible : TakenArmFeasible f defs values code.entry.params.val before.frame.regs here.block.term) :
    ExecutableEdge f defs values here.row.val next.row.val := by
  obtain ⟨actual, loaded, compiled⟩ := code.terminator_at here.atRow
  have atBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control actual) := by
    rw [sourceMod, atSource, SourcePoint.pc, terminal]
    exact loaded
  cases terminatorEq : here.block.term
  case Jump destination args =>
    have same : next.row = destination := by simpa [terminatorEq, termTargets] using normal
    obtain ⟨arms, computed, validated⟩ := checked
    have onlyJump : arms.val = [(opt.ir.ARM_JUMP, destination)] := by
      rw [terminatorEq] at computed
      unfold opt.ir.ARM_JUMP
      exact push_ok _ _ _ computed
    have arm : (opt.ir.ARM_JUMP, destination) ∈ arms.val := by simp [onlyJump]
    obtain ⟨refined, checkedRefinement⟩ := checked_arm computed ⟨arms, computed, validated⟩ arm
    have holds : refined.feasible = true := by
      rw [terminatorEq] at checkedRefinement
      simp only [opt.facts.refine_arm, opt.facts.EdgeRefine.new] at checkedRefinement
      cases Result.ok_injective checkedRefinement
      rfl
    exact ⟨(List.getElem?_eq_some_iff.mp next.atRow).1, here.block, here.atRow,
      .inr ⟨opt.ir.ARM_JUMP, destination, arms, refined, congrArg UScalar.val same.symm,
        computed, arm, checkedRefinement, holds⟩⟩
  case Branch cond yes ys no ns =>
    rw [terminatorEq] at compiled
    obtain ⟨left, right, yesEdge, noEdge, shape⟩ := lower_reference_branch compiled
    have near : ssaLocalBlock (.control actual) = true := by rw [shape]; rfl
    obtain ⟨trace, _, executed⟩ := transfer.localStepAt atBlock near
    have actualStep := (scopedStep_next.mp executed).1
    rw [FullSsa.step, atBlock] at actualStep
    change execTerm runtime program before actual = .next trace after at actualStep
    rw [shape] at actualStep
    have observed : ∃ value : Bool,
        (operand code.entry.params.val cond).read before.frame.regs = some (.bool value) := by
      cases tested : (operand code.entry.params.val cond).read before.frame.regs with
      | none => simp [execTerm, tested] at actualStep
      | some result =>
        cases result <;> try (simp [execTerm, tested] at actualStep; done)
        exact ⟨_, rfl⟩
    obtain ⟨value, read⟩ := observed
    have landed := conditional_lands read actualStep
    let destination : ssa.BlockId := if value then yes else no
    let selected : U32 := if value then opt.ir.ARM_THEN else opt.ir.ARM_ELSE
    let arguments := if value then ys.val else ns.val
    have translates : edge f base code.entry.params.val destination arguments =
        some (if value then left else right) := by
      cases value <;> first | exact noEdge | exact yesEdge
    obtain ⟨row, atRow, _, geometry⟩ := reference_edge_exists translates
    have destinationPc :
        (if value then left else right).target = blockPc f base destination.val :=
      congrArg Edge.target geometry
    have sameRow : next.row = destination := by
      let entry : SourcePoint f := ⟨destination, row, atRow, 0, Nat.zero_le _⟩
      have same : next.pc base = entry.pc base := by
        rw [atTarget.symm, landed, destinationPc]
        simp [entry, SourcePoint.pc]
      exact congrArg SourcePoint.row (SourcePoint.pc_injective same)
    obtain ⟨arms, enumerated, validated⟩ := checked
    have contents := produced_branch_arms (terminatorEq ▸ enumerated)
    have member : (selected, destination) ∈ arms.val := by
      rw [contents]
      cases value <;> simp [selected, destination]
    obtain ⟨refined, result⟩ := checked_arm enumerated ⟨arms, enumerated, validated⟩ member
    exact ⟨(List.getElem?_eq_some_iff.mp next.atRow).1, here.block, here.atRow,
      .inr ⟨selected, destination, arms, refined, congrArg UScalar.val sameRow.symm,
        enumerated, member, result, feasible terminatorEq value read refined result⟩⟩
  case Switch => rw [terminatorEq] at compiled; cases compiled
  all_goals simp [terminatorEq, termTargets] at normal

/-- Actual reference activation history is covered by the completed
production executable walk. The checker is queried only for rows already
proved active. -/
theorem reference_executable_path {program : Program} {runtime : Runtime World} {f : ssa.SsaFunction}
    {base : Nat} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact} {seen : Nat → Prop}
    (code : ReferenceFunctionCode program f base)
    (walked : ExecutableRun f defs values seen [])
    (checked : ∀ point : SourcePoint f, seen point.row.val → EdgesOK f defs values point.block.term)
    (safeBranches : ∀ {state : State World} (point : SourcePoint f),
      ProgramReachable runtime program state →
      ReachableReferenceRun code.cfg runtime program process args callers state →
      state.frame.point.pc = point.pc base →
      point.column = point.block.instrs.val.length →
      TakenArmFeasible f defs values code.entry.params.val state.frame.regs point.block.term)
    {state : State World} (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    ∃ point : SourcePoint f, point.pc base = state.frame.point.pc ∧
      Relation.ReflTransGen (ExecutableEdge f defs values) 0 point.row.val := by
  have root : f.blocks.val[0]? = some code.entry := by
    simpa only [List.head?_eq_getElem?] using code.entryRead
  have nonempty := (List.getElem?_eq_some_iff.mp root).1
  induction history with
  | entry =>
    exact ⟨⟨0#u32, code.entry, root, 0, Nat.zero_le _⟩, rfl, .refl⟩
  | @take before after writes earlier reachable transfer _ edgeAt ih =>
    obtain ⟨prior, originalPc, path⟩ := ih
    have atEdge := edgeAt
    rw [← originalPc] at atEdge
    obtain ⟨following, reachedPc, moved⟩ := Licm.ReferenceFunctionCode.source_transfer code prior atEdge
    refine ⟨following, reachedPc, ?_⟩
    rcases moved with ⟨row, _⟩ | ⟨_, _, instruction, atInstruction, escaped, _⟩ |
      ⟨_, atTerminator, normal, _⟩
    · rw [row]
      exact path
    · have failed : opt.ir.instr_side_exit instruction = ok (some following.row) := by
        rw [← escaped]
        cases instruction <;> rfl
      exact path.tail ⟨(List.getElem?_eq_some_iff.mp following.atRow).1, prior.block, prior.atRow,
        .inl ⟨instruction, List.mem_of_getElem? atInstruction, following.row, rfl, failed⟩⟩
    · have active := walked.covers nonempty path
      exact path.tail (reference_executable_term code prior following earlier.run.functionRun.inModule
        originalPc.symm reachedPc.symm atTerminator normal transfer (checked prior active)
        (safeBranches prior reachable earlier originalPc.symm atTerminator))

/-- The bitmap computed in an accepting round covers the current row of
the reference activation. This uses only facts and checks from that round,
before the production cleanup or later instruction rederivation. -/
theorem reference_checked_executable {input : ssa.SsaProgram} {program : Program} {runtime : Runtime World}
    {f : ssa.SsaFunction} {base : Nat} {fi row : Usize} {block : ssa.SsaBlock} {column : Nat}
    {process : Process World} {args : List FullVal} {state : State World}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {round : opt.facts.Facts}
    {values : alloc.vec.Vec witness.ValFact} {bits : opt.util.BitSet} {seen : Nat → Prop}
    {bad bad' : opt.facts.Marks}
    (code : ReferenceFunctionCode program f base)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rowFit : f.blocks.val.length ≤ 2 ^ 32)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (selected : input.functions.val[fi.val]? = some f)
    (stored : round.vals.val[fi.val]? = some values)
    (bitmap : round.exec.val[fi.val]? = some bits)
    (walked : ExecutableRun f defs.deref values.deref seen [])
    (marks : ∀ b, seen b ↔ bmem bits b = true)
    (accepted : bmem round.accepted fi.val = true)
    (checked : opt.facts.check_function input fi defs.deref round bad = ok (false, bad'))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) round.vals)
    (history : ReachableReferenceRun code.cfg runtime program process args state.stack state)
    (atRow : f.blocks.val[row.val]? = some block)
    (pc : state.frame.point.pc = blockPc f base row.val + column)
    (inRow : column ≤ block.instrs.val.length) :
    execContains round fi row true := by
  obtain ⟨checkedFunction, atFunction, checkRows⟩ :=
    check_function_sound input fi defs.deref round bad bad' checked accepted
  cases Option.some.inj (atFunction.symm.trans selected)
  have checkedEdges (point : SourcePoint f) (marked : seen point.row.val) :
      EdgesOK f defs.deref values.deref point.block.term := by
    obtain ⟨inside, pointAt⟩ := List.getElem?_eq_some_iff.mp point.atRow
    have rowChecked := checkRows point.row.val inside ⟨bits, bitmap, (marks _).mp marked⟩
    rw [pointAt] at rowChecked
    obtain ⟨selectedFunction, checkedValues, origin, atValues, safe⟩ := rowChecked.2.1 accepted
    cases Option.some.inj (selected.symm.trans origin)
    cases Option.some.inj (stored.symm.trans atValues)
    exact safe
  have origins : ComparisonOrigins f f := fun atBlock atInstruction _ => ⟨_, atBlock, atInstruction⟩
  obtain ⟨point, atPoint, path⟩ := reference_executable_path code walked checkedEdges
    (fun p reachable run located terminal =>
      reference_taken_arm_feasible code p verified rowFit codeFit edgesFit definitions origins located
        terminal run.run (fun scope read gets =>
          reference_slot_fact (initial := process) (args := args) known stored reachable run scope read gets))
    history
  have inside := (List.getElem?_eq_some_iff.mp atRow).1
  have rowU32 : row.val < 2 ^ 32 := inside.trans_le rowFit
  let rowId : U32 := UScalar.ofNatCore row.val rowU32
  have rowValue : rowId.val = row.val := UScalar.ofNatCore_val_eq ..
  let current : SourcePoint f :=
    ⟨rowId, block, by rwa [rowValue], column, inRow⟩
  have same : point = current := by
    apply SourcePoint.pc_injective (base := base)
    rw [atPoint, pc]
    simp only [SourcePoint.pc, current, rowValue]
  have pathToRow : Relation.ReflTransGen (ExecutableEdge f defs.deref values.deref) 0 row.val := by
    rw [same] at path
    simpa only [current, rowValue] using path
  exact walked.execContains (by omega) bitmap marks pathToRow

end BeamcProofs.Opt.FullPassSound.Fold
