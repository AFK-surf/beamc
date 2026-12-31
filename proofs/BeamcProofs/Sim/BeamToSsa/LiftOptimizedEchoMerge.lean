import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoAlignment

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard Fixture
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open LiftReverse LiftOptimized
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std BeamcCore.Opt Result beamc_core
open BeamcCore.Lift.ssa.program

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedEchoMerge (n) : LiftMixed.ProgOf (echoCore n) := ⟨none⟩

def echoMergedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [echoMergedFn] }

private theorem mergedProjectionExists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (funIndex := none) (echoMergedCore atoms) external).isSome = true := by
  with_unfolding_all rfl

def echoMerged (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) (echoMergedCore atoms) external).get (mergedProjectionExists atoms)

theorem projectMerged (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (funIndex := none) (echoMergedCore atoms) external = some (echoMerged atoms) :=
  (Option.some_get _).symm

private theorem noProjectedExport {core : ssa.SsaProgram} {program : FullSsa.Program}
    (projected : CoreToFullSsa.program (funIndex := none) core external = some program) {m n a : Nat}
    (absent : (CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = none) :
    program.exports m n a = .undefined := by
  unfold CoreToFullSsa.program at projected
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp projected
  obtain rfl := Option.some.inj result.symm
  simp only [absent, external]

private theorem echoExports (atoms : alloc.vec.Vec String) (m n a : Nat) :
    (echoProgram atoms).exports m n a =
      (if m = 31 ∧ n = 32 ∧ a = 1 then .function 0 else .undefined) ∧
    (echoMerged atoms).exports m n a =
      (if m = 31 ∧ n = 32 ∧ a = 1 then .function 0 else .undefined) := by
  by_cases matching : m = 31 ∧ n = 32 ∧ a = 1
  · obtain ⟨rfl, rfl, rfl⟩ := matching
    exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩
  · have missing : ¬ ((31#u32).val = m ∧ (32#u32).val = n ∧ (1#u32).val = a) :=
      fun ⟨hm, hn, ha⟩ => matching ⟨hm.symm, hn.symm, ha.symm⟩
    have absent : (CoreToFullSsa.programLink (funIndex := none) (echoCore atoms)).exportId m n a = none := by
      rw [CoreToFullSsa.programLink_exportId]
      rw [show (echoCore atoms).exports.val = [(31#u32, 32#u32, 1#u32, 0#u32)] from rfl]
      simp only [List.findSome?_cons, ite_eq_right missing, List.findSome?_nil]
    have absentMerged : (CoreToFullSsa.programLink (funIndex := none) (echoMergedCore atoms)).exportId m n a = none := by
      rw [CoreToFullSsa.programLink_exportId] at absent ⊢
      exact absent
    simp only [matching, ↓reduceIte]
    exact ⟨noProjectedExport (projectEcho atoms) absent, noProjectedExport (projectMerged atoms) absentMerged⟩

theorem mergedEntry (atoms : alloc.vec.Vec String) (call : ExportedCall) :
    call.entry (echoMerged atoms) = call.entry (echoProgram atoms) := by
  obtain ⟨source, target⟩ := echoExports atoms call.modAtom call.funAtom call.args.length
  simp only [ExportedCall.entry, source, target]

theorem echoEntryShape (atoms : alloc.vec.Vec String) {call : ExportedCall} {p : Point}
    (entry : call.entry (echoProgram atoms) = some p) :
    ∃ v, p = ⟨31, 0⟩ ∧ call.args = [v] := by
  unfold ExportedCall.entry at entry
  rw [(echoExports atoms call.modAtom call.funAtom call.args.length).1] at entry
  split at entry
  · by_cases key : call.modAtom = 31 ∧ call.funAtom = 32 ∧ call.args.length = 1
    · rw [ite_eq_left key] at entry
      obtain ⟨v, args⟩ := List.length_eq_one_iff.mp key.2.2
      cases entry
      exact ⟨v, by rw [key.1], args⟩
    · rw [ite_eq_right key] at entry
      cases entry
  · cases entry

theorem echoMergedSteps (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    let start := State.initial ⟨31, 0⟩ process [v]
    let charged := start.charge runtime 1
    let checked := charged.2.advance
    let body := (checked.withRegs (checked.frame.regs.write 2 v)).atPc 2
    FullSsa.step runtime (echoMerged atoms) start = .next charged.1 checked ∧
    FullSsa.step runtime (echoMerged atoms) checked = .done [.evReturn v] (.returned v) ∧
    FullSsa.step runtime (echoProgram atoms) start = .next charged.1 checked ∧
    FullSsa.step runtime (echoProgram atoms) checked = .next [] body ∧
    FullSsa.step runtime (echoProgram atoms) body = .done [.evReturn v] (.returned v) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem echoMergeInfinite (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    let start := State.initial ⟨31, 0⟩ process [v]
    InfiniteTraceRefinesAt (FullSsa.step runtime (echoMerged atoms))
      (FullSsa.step runtime (echoProgram atoms)) start start := by
  dsimp only
  intro states events run
  obtain ⟨debit, returned, _⟩ := echoMergedSteps atoms runtime process v
  have first := (run.1 ▸ run.2 0)
  have checked := (TracedStep.next_deterministic first debit).2
  have second := run.2 1
  rw [checked, returned] at second
  cases second

private theorem echoJoinHistory {preds : alloc.vec.Vec U32} {initial : alloc.vec.Vec ssa.ValId}
    {finish : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds (echoFn.blocks, 0#u32, initial) finish)
    (one : finish.2.1.val = 1) :
    ∃ edit : MergeBlocks.Join echoFn.blocks finish.1 0#usize initial finish.2.2,
      edit.b = 1#usize ∧ edit.predecessor = echoFn.blocks.val[0] ∧
      edit.successor = echoFn.blocks.val[1] ∧ preds.val[edit.b.val]? = some 1#u32 := by
  obtain ⟨a, edit, oneIncoming⟩ := LiftOptimized.single_merge_history history one
  have aRange := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  change a.val < 2 at aRange
  have aZero : a.val = 0 := by
    by_contra different
    have one : a.val = 1 := by omega
    have pred := edit.beforePred
    rw [one] at pred
    change some echoFn.blocks.val[1] = some edit.predecessor at pred
    have term := edit.jump
    rw [← Option.some.inj pred] at term
    cases term
  obtain rfl : a = 0#usize := UScalar.eq_of_val_eq aZero
  have pred : edit.predecessor = echoFn.blocks.val[0] := (Option.some.inj edit.beforePred).symm
  have jump := edit.jump
  rw [pred] at jump
  have dest := congrArg UScalar.val (ssa.SsaTerm.Jump.inj jump).1
  rw [edit.indexVal] at dest
  have bOne : edit.b = 1#usize := UScalar.eq_of_val_eq dest.symm
  refine ⟨edit, bOne, pred, ?_, oneIncoming⟩
  have succ := edit.beforeSucc
  rw [bOne] at succ
  exact (Option.some.inj succ).symm

def echoMergeLayout : ProgramSimulation.Relocation where
  points left right := left.modAtom = right.modAtom ∧
    ((left.pc = 0 ∧ right.pc = 0) ∨ (left.pc = 1 ∧ right.pc = 1) ∨
      (left.pc = 2 ∧ right.pc = 1))
  slots left _ slot := if slot = (if left.pc = 2 then 2 else 0) then some 0 else none
  injective := by
    intro left right a b dst ma mb
    split at ma <;> split at mb <;> simp_all

private theorem reachable_begin_or_after {World : Type} {step : State World → TracedStep (State World)}
    {start next s : State World} {events : Trace}
    (first : step start = .next events next) (reached : Reachable step start s) :
    s = start ∨ Reachable step next s := by
  obtain ⟨_, path⟩ := reached
  cases path with
  | refl => exact .inl rfl
  | next taken suffix =>
    obtain ⟨_, rfl⟩ := TracedStep.next_deterministic taken first
    exact .inr ⟨_, suffix⟩

theorem echoMergeLinks (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    let start := State.initial ⟨31, 0⟩ process [v]
    ProgramSimulation.StateAgreement echoMergeLayout start start ∧
    ∀ (plan : MergeBlocks.Output echoFn echoMergedFn 1#u32) s t,
      ProgramSimulation.PairedReachable (FullSsa.step runtime (echoProgram atoms))
        (FullSsa.step runtime (echoMerged atoms)) start start s t →
      ProgramSimulation.StateAgreement echoMergeLayout s t →
      MergeBlocks.Site runtime (echoProgram atoms) (echoMerged atoms) echoMergeLayout plan s t := by
  let start := State.initial ⟨31, 0⟩ process [v]
  let checked := (start.charge runtime 1).2.advance
  let body := (checked.withRegs (checked.frame.regs.write 2 v)).atPc 2
  obtain ⟨debitTarget, returnTarget, debitSource, jumpSource, returnSource⟩ :=
    echoMergedSteps atoms runtime process v
  change FullSsa.step runtime (echoProgram atoms) start = .next _ checked at debitSource
  change FullSsa.step runtime (echoMerged atoms) start = .next _ checked at debitTarget
  change FullSsa.step runtime (echoProgram atoms) checked = .next [] body at jumpSource
  change FullSsa.step runtime (echoProgram atoms) body = _ at returnSource
  change FullSsa.step runtime (echoMerged atoms) checked = _ at returnTarget
  have initialRegs : ProgramSimulation.Registers (echoMergeLayout.slots start.frame.point start.frame.point)
      start.frame.regs start.frame.regs := by
    intro left right linked
    change (if left = 0 then some 0 else none) = some right at linked
    split at linked <;> simp_all
  refine ⟨⟨⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, initialRegs, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩, ?_⟩
  intro plan s t reachable related
  have returns : MergeBlocks.Site runtime (echoProgram atoms) (echoMerged atoms)
      echoMergeLayout plan body checked :=
    .unchanged (.returns (before := [.param 3]) (after := [.param 1])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil))
  rcases reachable_begin_or_after debitSource reachable.reachable.1 with rfl | sourceTail
  · rcases reachable_begin_or_after debitTarget reachable.reachable.2 with rfl | targetTail
    · exact .unchanged (.reductions (by with_unfolding_all rfl) (by with_unfolding_all rfl)
        ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩ initialRegs)
    · obtain rfl := reachable_done returnTarget targetTail
      exact False.elim (by have location := related.frame.location; simp [echoMergeLayout, start, checked,
        State.initial, State.charge, State.advance, State.atPc] at location)
  · rcases reachable_begin_or_after debitTarget reachable.reachable.2 with rfl | targetTail
    · rcases reachable_begin_or_after jumpSource sourceTail with rfl | postJump
      · exact False.elim (by have location := related.frame.location; simp [echoMergeLayout, start, checked,
          State.initial, State.charge, State.advance, State.atPc] at location)
      · obtain rfl := reachable_done returnSource postJump
        exact False.elim (by have location := related.frame.location; simp [echoMergeLayout, start, body, checked,
          State.initial, State.charge, State.advance, State.atPc, State.withRegs] at location)
    · obtain rfl := reachable_done returnTarget targetTail
      rcases reachable_begin_or_after jumpSource sourceTail with rfl | postJump
      · obtain ⟨edit, successor, predecessor, successorRow, oneIncoming⟩ := echoJoinHistory plan.history rfl
        let removed : MergeBlocks.RemovedEdge plan (echoProgram atoms) checked :=
          { before := echoFn.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
            oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
            prefixPlan := .refl _, suffixPlan := .refl _
            nonEntry := by rw [successor]; decide
            oneIncoming := oneIncoming, increment := by with_unfolding_all rfl
            f := echoFn, rows := rfl, base := 0, entry := [0#u32], localEntry := fun _ => none
            point := by rw [predecessor]; with_unfolding_all rfl
            arity := by
              rw [successorRow]
              have args := (ssa.SsaTerm.Jump.inj (predecessor ▸ edit.jump)).2
              rw [← args]
              rfl
            code := by rw [predecessor]; with_unfolding_all rfl
            values := [(2, v)]
            read := by
              rw [successorRow]
              have args := (ssa.SsaTerm.Jump.inj (predecessor ▸ edit.jump)).2
              rw [← args]
              with_unfolding_all rfl }
        have bodyAt : (removed.transfer runtime).2 = body := by
          unfold MergeBlocks.RemovedEdge.transfer
          simp [removed, successor]
          rfl
        apply MergeBlocks.Site.merged removed
        · rw [bodyAt]
          exact returns
        · rw [bodyAt]
          refine ⟨⟨⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩, ?_, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
          intro left right linked
          change (if left = 2 then some 0 else none) = some right at linked
          split at linked
          · rename_i atLeft
            obtain rfl := Option.some.inj linked.symm
            subst left
            with_unfolding_all rfl
          · cases linked
      · obtain rfl := reachable_done returnSource postJump
        exact returns

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
