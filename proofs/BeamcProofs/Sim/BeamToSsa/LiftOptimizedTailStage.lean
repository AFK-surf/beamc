import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.TailCall
open LiftOptimized (reachable_index single_merge_history)

def external : Exports := fun _ _ _ => .undefined

def mergedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [caller, mergedCallee] }

def compactedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [caller, compactedCallee] }

private theorem beforeExists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (core atoms) external).isSome = true := by with_unfolding_all rfl

private theorem mergedExists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (mergedCore atoms) external).isSome = true := by with_unfolding_all rfl

private theorem compactedExists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (compactedCore atoms) external).isSome = true := by with_unfolding_all rfl

def before (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (core atoms) external).get (beforeExists atoms)

def merged (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (mergedCore atoms) external).get (mergedExists atoms)

def compacted (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (compactedCore atoms) external).get (compactedExists atoms)

theorem before_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (core atoms) external = some (before atoms) := (Option.some_get _).symm

theorem merged_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (mergedCore atoms) external = some (merged atoms) := (Option.some_get _).symm

theorem compacted_projected (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (compactedCore atoms) external = some (compacted atoms) := (Option.some_get _).symm

private theorem outsideExport {p : ssa.SsaProgram} {code : FullSsa.Program}
    (projected : CoreToFullSsa.program p external = some code) {m n arity : Nat}
    (absent : (CoreToFullSsa.programLink p).exportId m n arity = none) :
    code.exports m n arity = .undefined := by
  unfold CoreToFullSsa.program at projected
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp projected
  obtain rfl := Option.some.inj result.symm
  simp only [absent, external]

private theorem exports_shape (atoms : alloc.vec.Vec String) (m n arity : Nat) :
    let entry : Export := if m = 31 ∧ n = 32 ∧ arity = 1 then .function 0 else .undefined
    (before atoms).exports m n arity = entry ∧ (merged atoms).exports m n arity = entry ∧
      (compacted atoms).exports m n arity = entry := by
  dsimp only
  by_cases key : m = 31 ∧ n = 32 ∧ arity = 1
  · obtain ⟨rfl, rfl, rfl⟩ := key
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · have missing : ¬ ((31#u32).val = m ∧ (32#u32).val = n ∧ (1#u32).val = arity) :=
      fun ⟨hm, hn, ha⟩ => key ⟨hm.symm, hn.symm, ha.symm⟩
    have absent : (CoreToFullSsa.programLink (core atoms)).exportId m n arity = none := by
      rw [CoreToFullSsa.programLink_exportId]
      rw [show (core atoms).exports.val = [(31#u32, 32#u32, 1#u32, 0#u32)] from rfl]
      simp only [List.findSome?_cons, ite_eq_right missing, List.findSome?_nil]
    have mergedAbsent : (CoreToFullSsa.programLink (mergedCore atoms)).exportId m n arity = none := absent
    have compactedAbsent : (CoreToFullSsa.programLink (compactedCore atoms)).exportId m n arity = none := absent
    simp only [key, ↓reduceIte]
    exact ⟨outsideExport (before_projected atoms) absent, outsideExport (merged_projected atoms) mergedAbsent,
      outsideExport (compacted_projected atoms) compactedAbsent⟩

private theorem call_entry (atoms : alloc.vec.Vec String) (call : ExportedCall) :
    call.entry (merged atoms) = call.entry (before atoms) ∧
      call.entry (compacted atoms) = call.entry (merged atoms) := by
  obtain ⟨b, m, c⟩ := exports_shape atoms call.modAtom call.funAtom call.args.length
  simp only [ExportedCall.entry, b, m, c, and_self]

private theorem entry_shape (atoms : alloc.vec.Vec String) {call : ExportedCall} {p : Point}
    (entry : call.entry (before atoms) = some p) :
    ∃ value, p = ⟨31, 0⟩ ∧ call.args = [value] := by
  unfold ExportedCall.entry at entry
  rw [(exports_shape atoms call.modAtom call.funAtom call.args.length).1] at entry
  split at entry
  · by_cases key : call.modAtom = 31 ∧ call.funAtom = 32 ∧ call.args.length = 1
    · rw [ite_eq_left key] at entry
      obtain ⟨value, args⟩ := List.length_eq_one_iff.mp key.2.2
      obtain rfl := Option.some.inj entry.symm
      exact ⟨value, by rw [key.1], args⟩
    · rw [ite_eq_right key] at entry
      cases entry
  · cases entry

def start {World} (process : Process World) (value : FullVal) : State World :=
  State.initial ⟨31, 0⟩ process [value]

def callerChecked {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  ((start process value).charge runtime 1).2.advance

private def pass (s : State World) (value : FullVal) (pc : Nat) : State World :=
  (s.withRegs (s.frame.regs.write 2 value)).atPc pc

def callerBody {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  pass (callerChecked runtime process value) value 2

def calleeStart {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  State.initial ⟨31, 3⟩ ((callerBody runtime process value).charge runtime 1).2.process [value]

def calleeChecked {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  ((calleeStart runtime process value).charge runtime 1).2.advance

def calleeBody {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :=
  pass (calleeChecked runtime process value) value 5

def pathState {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :
    Nat → State World
  | 0 => start process value
  | 1 => callerChecked runtime process value
  | 2 => callerBody runtime process value
  | 3 => calleeStart runtime process value
  | 4 => calleeChecked runtime process value
  | _ => calleeBody runtime process value

def pathEvents {World} (runtime : Runtime World) (process : Process World) (value : FullVal) :
    Nat → Trace
  | 0 => ((start process value).charge runtime 1).1
  | 2 => ((callerBody runtime process value).charge runtime 1).1
  | 3 => ((calleeStart runtime process value).charge runtime 1).1
  | _ => []

private def inputEdge : FullSsa.Edge := ⟨2, [(2, .param 1)]⟩

private def codeRow : Nat → FullSsa.Block
  | 0 => .control (.checkReductions 1)
  | 1 => .control (.condBr (.constant (.bool true)) inputEdge inputEdge)
  | 2 => .control (.callDirect 3 [.param 3] .tail)
  | _ => .control (.checkReductions 1)

private def prologue (program : FullSsa.Program) : Prop :=
  ∀ i < 4, (program.blocks 31)[i]? = some (codeRow i)

private theorem beforePrologue (atoms : alloc.vec.Vec String) : prologue (before atoms) := by
  intro i inside
  interval_cases i <;> with_unfolding_all rfl
private theorem mergedPrologue (atoms : alloc.vec.Vec String) : prologue (merged atoms) := by
  intro i inside
  interval_cases i <;> with_unfolding_all rfl
private theorem compactedPrologue (atoms : alloc.vec.Vec String) : prologue (compacted atoms) := by
  intro i inside
  interval_cases i <;> with_unfolding_all rfl

private theorem path_prefix {program : FullSsa.Program} (rows : prologue program)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ∀ i < 4, FullSsa.step runtime program (pathState runtime process value i) =
      .next (pathEvents runtime process value i) (pathState runtime process value (i + 1)) := by
  intro i inside
  have atModule : (pathState runtime process value i).currentModule = 31 := by
    interval_cases i <;> with_unfolding_all rfl
  have atPc : (pathState runtime process value i).frame.point.pc = i := by
    interval_cases i <;> with_unfolding_all rfl
  unfold FullSsa.step
  rw [atModule, atPc, rows i inside]
  interval_cases i
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · change TracedStep.next (pathEvents runtime process value 2 ++ [])
        (calleeStart runtime process value) = _
    rw [List.append_nil]
    rfl
  · with_unfolding_all rfl

theorem before_steps (atoms : alloc.vec.Vec String) (runtime : Runtime World) (process : Process World)
    (value : FullVal) :
    (∀ i < 5, FullSsa.step runtime (before atoms) (pathState runtime process value i) =
      .next (pathEvents runtime process value i) (pathState runtime process value (i + 1))) ∧
      FullSsa.step runtime (before atoms) (pathState runtime process value 5) =
        .done [.evReturn value] (.returned value) := by
  refine ⟨?_, by with_unfolding_all rfl⟩
  intro i bound
  by_cases h : i < 4
  · exact path_prefix (beforePrologue atoms) runtime process value i h
  · obtain rfl : i = 4 := by omega
    with_unfolding_all rfl

theorem merged_steps (atoms : alloc.vec.Vec String) (runtime : Runtime World) (process : Process World)
    (value : FullVal) :
    (∀ i < 4, FullSsa.step runtime (merged atoms) (pathState runtime process value i) =
      .next (pathEvents runtime process value i) (pathState runtime process value (i + 1))) ∧
      FullSsa.step runtime (merged atoms) (pathState runtime process value 4) =
        .done [.evReturn value] (.returned value) :=
  ⟨path_prefix (mergedPrologue atoms) runtime process value, by with_unfolding_all rfl⟩

theorem compacted_steps (atoms : alloc.vec.Vec String) (runtime : Runtime World) (process : Process World)
    (value : FullVal) :
    (∀ i < 4, FullSsa.step runtime (compacted atoms) (pathState runtime process value i) =
      .next (pathEvents runtime process value i) (pathState runtime process value (i + 1))) ∧
      FullSsa.step runtime (compacted atoms) (pathState runtime process value 4) =
        .done [.evReturn value] (.returned value) :=
  ⟨path_prefix (compactedPrologue atoms) runtime process value, by with_unfolding_all rfl⟩

private def relocation (joined : Bool) : ProgramSimulation.Relocation where
  points p q := p.modAtom = q.modAtom ∧ q.pc = if joined && p.pc == 5 then 4 else p.pc
  slots p _ slot := if joined && p.pc == 5 then (if slot = 2 then some 0 else none) else some slot
  injective := by
    intro p _ x y dst h₁ h₂
    change (if joined && p.pc == 5 then (if x = 2 then some 0 else none) else some x) = some dst at h₁
    change (if joined && p.pc == 5 then (if y = 2 then some 0 else none) else some y) = some dst at h₂
    by_cases moved : (joined && p.pc == 5) = true
    · rw [ite_eq_left moved] at h₁ h₂
      split at h₁ <;> split at h₂ <;> simp_all
    · rw [ite_eq_right moved] at h₁ h₂
      exact Option.some.inj (h₁.trans h₂.symm)

private theorem registerRefl {pc : Nat} (joined : Bool) (outside : pc ≠ 5) (regs : RegFile) :
    ProgramSimulation.Registers ((relocation joined).slots ⟨31, pc⟩ ⟨31, pc⟩) regs regs := by
  intro l r bound
  have equal : l = r := by
    cases joined <;> simpa [relocation, outside] using bound
  rw [equal]

private theorem same_entry (joined : Bool) (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement (relocation joined) (start process value) (start process value) :=
  ⟨⟨⟨rfl, by cases joined <;> rfl⟩, registerRefl joined (by decide : 0 ≠ 5) _, rfl, rfl, rfl, rfl⟩,
    .nil, rfl⟩

private theorem common_site {source target : FullSsa.Program} (sourceRows : prologue source) (targetRows : prologue target)
    (joined : Bool) (runtime : Runtime World) (process : Process World) (value : FullVal)
    (i : Nat) (inside : i < 4) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (pathState runtime process value i) (pathState runtime process value i) := by
  have atFrom : CoreToFullSsa.codeAt source (pathState runtime process value i) = some (codeRow i) := by
    have atEntry : (pathState runtime process value i).currentModule = 31 ∧
        (pathState runtime process value i).frame.point.pc = i := by
      interval_cases i <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
    rw [CoreToFullSsa.codeAt, atEntry.1, atEntry.2]
    exact sourceRows i inside
  have atTo : CoreToFullSsa.codeAt target (pathState runtime process value i) = some (codeRow i) := by
    have atEntry : (pathState runtime process value i).currentModule = 31 ∧
        (pathState runtime process value i).frame.point.pc = i := by
      interval_cases i <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
    rw [CoreToFullSsa.codeAt, atEntry.1, atEntry.2]
    exact targetRows i inside
  interval_cases i
  · exact .reductions atFrom atTo ⟨rfl, by cases joined <;> with_unfolding_all rfl⟩
      (registerRefl joined (by decide : 1 ≠ 5) _)
  · refine .conditional (choose := true) (read := [(2, value)]) atFrom atTo (.constant _) rfl ?_
    exact ⟨by with_unfolding_all rfl, .cons
      ⟨by cases joined <;> with_unfolding_all rfl, .register (by cases joined <;> with_unfolding_all rfl)⟩ .nil,
      ⟨rfl, by cases joined <;> with_unfolding_all rfl⟩, registerRefl joined (by decide : 2 ≠ 5) _⟩
  · exact .localCall (before := [.param 3]) (after := [.param 3]) (reps := none) (sm := .tail) (tm := .tail)
      atFrom atTo (.cons (.register (by cases joined <;> with_unfolding_all rfl)) .nil)
      (fun _ => ⟨⟨rfl, by cases joined <;> with_unfolding_all rfl⟩,
        registerRefl joined (by decide : 3 ≠ 5) _, rfl, rfl, rfl, rfl⟩) .nil
  · exact .reductions atFrom atTo ⟨rfl, by cases joined <;> with_unfolding_all rfl⟩
      (registerRefl joined (by decide : 4 ≠ 5) _)

private theorem state_pc (runtime : Runtime World) (process : Process World) (value : FullVal)
    (i : Nat) (inside : i ≤ 5) : (pathState runtime process value i).frame.point.pc = i := by
  interval_cases i <;> with_unfolding_all rfl

private theorem callee_join (plan : MergeBlocks.Output callee mergedCallee 1#u32) :
    ∃ edit : MergeBlocks.Join callee.blocks plan.rows 0#usize plan.initial plan.table,
      edit.b = 1#usize ∧ edit.predecessor = callee.blocks.val[0] ∧
      edit.successor = callee.blocks.val[1] ∧ plan.preds.val[edit.b.val]? = some 1#u32 := by
  obtain ⟨a, edit, incoming⟩ := single_merge_history plan.history rfl
  have inside := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  change a.val < 2 at inside
  have first : a.val = 0 := by
    by_contra nonzero
    have index : a.val = 1 := by omega
    have row := edit.beforePred
    rw [index] at row
    have jumped := edit.jump
    rw [← Option.some.inj row] at jumped
    cases jumped
  obtain rfl : a = 0#usize := UScalar.eq_of_val_eq first
  have predecessor : edit.predecessor = callee.blocks.val[0] := (Option.some.inj edit.beforePred).symm
  have jumped := edit.jump
  rw [predecessor] at jumped
  have index := congrArg UScalar.val (ssa.SsaTerm.Jump.inj jumped).1
  rw [edit.indexVal] at index
  have successor : edit.b = 1#usize := UScalar.eq_of_val_eq index.symm
  have row := edit.beforeSucc
  rw [successor] at row
  exact ⟨edit, successor, predecessor, (Option.some.inj row).symm, incoming⟩

private def removedEdge (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output callee mergedCallee 1#u32)
    (edit : MergeBlocks.Join callee.blocks plan.rows 0#usize plan.initial plan.table)
    (b : edit.b = 1#usize) (pred : edit.predecessor = callee.blocks.val[0])
    (succ : edit.successor = callee.blocks.val[1]) (incoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    MergeBlocks.RemovedEdge plan (before atoms) (calleeChecked runtime process value) := by
  have args : edit.args = vec [0#u32] := by
    have jumped := edit.jump
    rw [pred] at jumped
    have exactJump : ssa.SsaTerm.Jump 1#u32 (vec [0#u32]) = .Jump (UScalar.cast .U32 edit.b) edit.args := jumped
    exact (ssa.SsaTerm.Jump.inj exactJump).2.symm
  have params : edit.successor.params = vec [1#u32] :=
    (congrArg ssa.SsaBlock.params succ).trans (by with_unfolding_all rfl)
  exact
    { before := callee.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
      oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
      prefixPlan := .refl _, suffixPlan := .refl _
      nonEntry := by rw [b]; decide
      oneIncoming := incoming, increment := by with_unfolding_all rfl
      f := callee, rows := rfl, base := 3, entry := [0#u32], localEntry := fun _ => none
      point := by rw [pred]; with_unfolding_all rfl
      arity := by rw [args, params]; rfl
      code := by rw [pred]; with_unfolding_all rfl
      values := [(2, value)]
      read := by rw [args, params]; with_unfolding_all rfl }

private theorem merge_cover (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output callee mergedCallee 1#u32)
    (s t : State World)
    (reached : ProgramSimulation.PairedReachable (FullSsa.step runtime (before atoms))
      (FullSsa.step runtime (merged atoms)) (start process value) (start process value) s t)
    (related : ProgramSimulation.StateAgreement (relocation true) s t) :
    MergeBlocks.Site runtime (before atoms) (merged atoms) (relocation true) plan s t := by
  obtain ⟨beforeNext, beforeEnd⟩ := before_steps atoms runtime process value
  obtain ⟨mergedNext, mergedEnd⟩ := merged_steps atoms runtime process value
  obtain ⟨i, _, hi, rfl⟩ := reachable_index (fun i h => ⟨_, beforeNext i h⟩) ⟨_, _, beforeEnd⟩
    (Nat.zero_le _) reached.reachable.1
  obtain ⟨j, _, hj, rfl⟩ := reachable_index (fun j h => ⟨_, mergedNext j h⟩) ⟨_, _, mergedEnd⟩
    (Nat.zero_le _) reached.reachable.2
  have points := related.frame.location.2
  change (pathState runtime process value j).frame.point.pc =
    (if true && (pathState runtime process value i).frame.point.pc == 5 then 4
      else (pathState runtime process value i).frame.point.pc) at points
  rw [state_pc runtime process value i hi, state_pc runtime process value j (by omega)] at points
  subst j
  by_cases early : i < 4
  · have same : (if true && i == 5 then 4 else i) = i := by
      simp [show i ≠ 5 by omega]
    rw [same]
    exact .unchanged (common_site (beforePrologue atoms) (mergedPrologue atoms) true runtime process value i early)
  · have returns : ProgramSimulation.Site runtime (before atoms) (merged atoms) (relocation true)
        (calleeBody runtime process value) (calleeChecked runtime process value) :=
      .returns (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil)
    have arrived : ProgramSimulation.StateAgreement (relocation true)
        (calleeBody runtime process value) (calleeChecked runtime process value) := by
      refine ⟨⟨⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
      intro l r connected
      change (if l = 2 then some 0 else none) = some r at connected
      split at connected
      · rename_i left
        obtain rfl := Option.some.inj connected.symm
        subst l
        with_unfolding_all rfl
      · cases connected
    by_cases isBody : i = 5
    · subst i
      exact .unchanged returns
    · obtain rfl : i = 4 := by omega
      obtain ⟨edit, b, pred, succ, inc⟩ := callee_join plan
      let removed := removedEdge atoms runtime process value plan edit b pred succ inc
      have transfer : (removed.transfer runtime).2 = calleeBody runtime process value := by
        have destination : removed.edit.b.val = 1 := congrArg UScalar.val b
        simp only [MergeBlocks.RemovedEdge.transfer, destination]
        with_unfolding_all rfl
      exact .merged removed
        (Eq.mpr (congrArg (fun s => MergeBlocks.Site runtime (before atoms) (merged atoms)
          (relocation true) plan s (calleeChecked runtime process value)) transfer) (.unchanged returns))
        (Eq.mpr (congrArg (fun s => ProgramSimulation.StateAgreement (relocation true) s
          (calleeChecked runtime process value)) transfer) arrived)

private theorem compact_cover (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (s t : State World)
    (reached : ProgramSimulation.PairedReachable (FullSsa.step runtime (merged atoms))
      (FullSsa.step runtime (compacted atoms)) (start process value) (start process value) s t)
    (related : ProgramSimulation.StateAgreement (relocation false) s t) :
    ProgramSimulation.Site runtime (merged atoms) (compacted atoms) (relocation false) s t := by
  obtain ⟨beforeNext, beforeEnd⟩ := merged_steps atoms runtime process value
  obtain ⟨afterNext, afterEnd⟩ := compacted_steps atoms runtime process value
  obtain ⟨i, _, hi, rfl⟩ := reachable_index (fun i h => ⟨_, beforeNext i h⟩) ⟨_, _, beforeEnd⟩
    (Nat.zero_le _) reached.reachable.1
  obtain ⟨j, _, hj, rfl⟩ := reachable_index (fun j h => ⟨_, afterNext j h⟩) ⟨_, _, afterEnd⟩
    (Nat.zero_le _) reached.reachable.2
  have points := related.frame.location.2
  change (pathState runtime process value j).frame.point.pc =
    (pathState runtime process value i).frame.point.pc at points
  rw [state_pc runtime process value i (by omega), state_pc runtime process value j (by omega)] at points
  subst j
  by_cases early : i < 4
  · exact common_site (mergedPrologue atoms) (compactedPrologue atoms) false runtime process value i early
  · obtain rfl : i = 4 := by omega
    exact .returns (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil)

private theorem noClosures (atoms : alloc.vec.Vec String) :
    (before atoms).funs = (fun _ _ => none) ∧ (merged atoms).funs = (fun _ _ => none) ∧
      (compacted atoms).funs = (fun _ _ => none) := by
  rw [(CoreToFullSsa.program_tables (before_projected atoms)).2,
    (CoreToFullSsa.program_tables (merged_projected atoms)).2,
    (CoreToFullSsa.program_tables (compacted_projected atoms)).2]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext m i
    rcases i with _ | _ | i
    · with_unfolding_all change (if (0 : Nat) ≠ 0 ∨ 31 ≠ m then none else none) = _
      split <;> rfl
    · with_unfolding_all change (if (1 : Nat) ≠ 1 ∨ 31 ≠ m then none else none) = _
      split <;> rfl
    · with_unfolding_all rfl

private theorem boundaries (atoms : alloc.vec.Vec String) :
    StageBoundary (before atoms) (merged atoms) ∧ StageBoundary (merged atoms) (compacted atoms) := by
  obtain ⟨fBefore, fMerged, fCompacted⟩ := noClosures atoms
  exact ⟨⟨fun call => congrArg Option.isSome (call_entry atoms call).1,
    congrArg funSignatures (fMerged.trans fBefore.symm), by with_unfolding_all rfl⟩,
    ⟨fun call => congrArg Option.isSome (call_entry atoms call).2,
    congrArg funSignatures (fCompacted.trans fMerged.symm), by with_unfolding_all rfl⟩⟩

/-- Evaluate each extracted rewrite and connect it through the standard
production stage interface. The intermediate program has the dead row
produced by the merge, and compaction then removes that row. -/
theorem pipeline (atoms : alloc.vec.Vec String) :
    ProductionPipeline (fun _ => True) (before atoms) (compacted atoms) := by
  obtain ⟨hMerge, hCompact⟩ := boundaries atoms
  refine .cons (.ofMergeBlocksClosed merge_callee (merged_projected atoms) hMerge ?_)
    (.single (.ofRemoveUnreachableClosed compact_callee (compacted_projected atoms) hCompact ?_))
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((call_entry atoms call).1.trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := entry_shape atoms hs
    rw [args]
    exact ⟨relocation true, same_entry true process value, merge_cover atoms runtime process value⟩
  · intro World runtime _ _ call process t s _ ht hs
    have same := Option.some.inj (ht.symm.trans ((call_entry atoms call).2.trans hs))
    subst t
    obtain ⟨value, rfl, args⟩ := entry_shape atoms ((call_entry atoms call).1.symm.trans hs)
    rw [args]
    refine ⟨relocation false, same_entry false process value, ?_, fun _ => compact_cover atoms runtime process value⟩
    intro equal
    have lengths := congrArg (fun f : ssa.SsaFunction => f.blocks.val.length) equal
    cases lengths

theorem tombstone (atoms : alloc.vec.Vec String) :
    ((merged atoms).blocks 31)[5]? = some (.control (.ret (.param 0))) ∧
      ((compacted atoms).blocks 31)[5]? = none := by
  constructor <;> with_unfolding_all rfl

theorem optimized_differs (atoms : alloc.vec.Vec String) : compacted atoms ≠ before atoms := by
  intro equal
  have rows := congrArg (fun code : FullSsa.Program => (code.blocks 31).size) equal
  change 5 = 6 at rows
  cases rows

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage
