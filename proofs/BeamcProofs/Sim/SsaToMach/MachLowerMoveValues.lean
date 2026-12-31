import BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
import BeamcProofs.Sim.SsaToMach.MachLowerMoveInit

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveValues

open Aeneas.Std Aeneas.Std.Result
open BeamcCore.Mach
open MachLowerMoves MachLowerMoveEffects

abbrev Ops := alloc.vec.Vec beamc_core.mach.MachOp

structure BatchLayout (regs : mach.MoveRegs) (base : MoveBases)
    (srcs dsts : List mach.MLoc) : Prop where
  sameLength : dsts.length = srcs.length
  distinct : dsts.Nodup
  scratch : MoveScratchSeparate regs
  noScratch : ∀ loc ∈ srcs ++ dsts,
    CellsDisjoint (cellOf base loc) (.reg regs.s0.val) ∧
    CellsDisjoint (cellOf base loc) (.reg regs.s1.val)
  bases : ∀ loc ∈ dsts ++ [.Reg regs.s1],
    CellsDisjoint (.reg regs.sp.val) (cellOf base loc) ∧
    CellsDisjoint (.reg regs.ctx.val) (cellOf base loc) ∧
    CellsDisjoint (.word (base.context + 232#64)) (cellOf base loc)
  separated : ∀ loc ∈ srcs ++ dsts ++ [.Reg regs.s1],
    ∀ dst ∈ dsts ++ [.Reg regs.s1], loc ≠ dst →
      CellsDisjoint (cellOf base loc) (cellOf base dst)
  extraDirection : ∀ src ∈ srcs, IsExtra src → ∀ dst ∈ dsts, ¬ IsExtra dst

def ProtectedCell (regs : mach.MoveRegs) (base : MoveBases)
    (dsts : List mach.MLoc) (cell : MoveCell) : Prop :=
  CellsDisjoint cell (.reg regs.s0.val) ∧ CellsDisjoint cell (.reg regs.s1.val) ∧
    ∀ dst ∈ dsts, CellsDisjoint cell (cellOf base dst)

noncomputable def rowLocation (dsts current : List mach.MLoc) (finished : List Bool)
    (deferred : List Usize) (j : Nat) : Option mach.MLoc :=
  open Classical in
  if finished[j]? = some true ∧ j ∉ deferred.map UScalar.val then dsts[j]?
  else current[j]?

/-- Each emitted operation comes from a copy between original operands or
the cycle-breaking temporary. -/
def CopyOperands (regs : mach.MoveRegs) (srcs dsts : List mach.MLoc) (op : beamc_core.mach.MachOp) : Prop :=
  ∃ src ∈ srcs ++ dsts ++ [.Reg regs.s1], ∃ dst ∈ dsts ++ [.Reg regs.s1],
    op ∈ moveOps regs src dst

/-- Each row still denotes its original source word. A completed row denotes
it through the destination, while a deferred or pending row denotes it via
the source, which can have been redirected to S1. -/
structure BatchValues (regs : mach.MoveRegs) (base : MoveBases)
    (srcs dsts : List mach.MLoc) (origin : MState) (prefixOps currentOps : Ops)
    (atRow : Nat → Option mach.MLoc) : Prop where
  extended : ∃ suffix, currentOps.val = prefixOps.val ++ suffix
  bases : MoveBaseAgreement regs base (applyMoveOps origin (currentOps.val.drop prefixOps.val.length))
  readRow : ∀ j src loc, srcs[j]? = some src → atRow j = some loc →
    readMoveLoc base (applyMoveOps origin (currentOps.val.drop prefixOps.val.length)) loc =
      readMoveLoc base origin src
  untouched : ∀ cell, ProtectedCell regs base dsts cell →
    readCell (applyMoveOps origin (currentOps.val.drop prefixOps.val.length)) cell =
      readCell origin cell
  operands : ∀ op ∈ currentOps.val.drop prefixOps.val.length, CopyOperands regs srcs dsts op

private theorem drop_prefix (start suffix : List beamc_core.mach.MachOp) :
    (start ++ suffix).drop start.length = suffix := List.drop_left

theorem initial_values {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List mach.MLoc} {m : MState} {ops : Ops}
    (bases : MoveBaseAgreement regs base m) {atRow : Nat → Option mach.MLoc}
    (identity : ∀ j src loc, srcs[j]? = some src → atRow j = some loc → loc = src) :
    BatchValues regs base srcs dsts m ops ops atRow := by
  refine ⟨⟨[], List.append_nil _ |>.symm⟩, ?_, ?_, ?_, by simp⟩
  · simpa only [List.drop_length, applyMoveOps, List.foldl_nil] using bases
  · intro j src loc original located
    rw [identity j src loc original located, List.drop_length]
    rfl
  · intro cell _
    rw [List.drop_length]
    rfl

private theorem temp_disjoint {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List mach.MLoc} (layout : BatchLayout regs base srcs dsts)
    {loc : mach.MLoc} (member : loc ∈ srcs ++ dsts ++ [.Reg regs.s1]) :
    CellsDisjoint (cellOf base loc) (.reg regs.s0.val) := by
  rcases List.mem_append.mp member with original | temporary
  · exact (layout.noScratch loc original).1
  · obtain rfl := List.mem_singleton.mp temporary
    exact layout.scratch.scratches.symm

theorem extra_source_safe {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List mach.MLoc} (layout : BatchLayout regs base srcs dsts)
    {src dst : mach.MLoc} (fromOriginal : src ∈ srcs ++ dsts) :
    XExtraSourceOK regs src dst := by
  cases dst <;> try trivial
  intro reg exactReg
  obtain rfl := exactReg
  exact (layout.noScratch _ fromOriginal).2

/-- A production copy advances the row interpretation by routing every
overwritten word from the old source to the new destination. -/
theorem copy_values {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List mach.MLoc} {m : MState} {prefixOps currentOps nextOps : Ops}
    {before after : Nat → Option mach.MLoc}
    (layout : BatchLayout regs base srcs dsts)
    (values : BatchValues regs base srcs dsts m prefixOps currentOps before)
    {src dst : mach.MLoc} (run : mach.emit_move_into currentOps regs src dst = ok nextOps)
    (srcMember : src ∈ srcs ++ dsts ++ [.Reg regs.s1])
    (dstMember : dst ∈ dsts ++ [.Reg regs.s1])
    (safe : XExtraSourceOK regs src dst)
    (routing : ∀ j original loc, srcs[j]? = some original → after j = some loc →
      (loc = dst ∧ before j = some src) ∨
      (before j = some loc ∧ loc ∈ srcs ++ dsts ++ [.Reg regs.s1] ∧
        loc ≠ dst ∧ (IsExtra dst → loc ≠ .Reg regs.s1))) :
    BatchValues regs base srcs dsts m prefixOps nextOps after := by
  obtain ⟨oldSuffix, appended⟩ := values.extended
  have added := emit_move_into_ops run
  have eq : nextOps.val = prefixOps.val ++ (oldSuffix ++ moveOps regs src dst) := by
    rw [added, appended, List.append_assoc]
  have stateEq :
      applyMoveOps m (nextOps.val.drop prefixOps.val.length) =
      applyMoveOps (applyMoveOps m (currentOps.val.drop prefixOps.val.length)) (moveOps regs src dst) := by
    rw [eq, drop_prefix, applyMoveOps_append, appended, drop_prefix]
  obtain ⟨stack, context, extra⟩ := layout.bases dst dstMember
  refine ⟨⟨_, eq⟩, ?_, ?_, ?_, ?_⟩
  · rw [stateEq]
    exact move_ops_bases regs base _ values.bases layout.scratch src dst stack context extra
  · intro j original loc atSrc atLoc
    rw [stateEq]
    rcases routing j original loc atSrc atLoc with ⟨rfl, cameFrom⟩ |
      ⟨same, member, different, nonTemp⟩
    · rw [move_ops_value regs base _ values.bases layout.scratch _ _ safe]
      exact values.readRow j original src atSrc cameFrom
    · have disjoint := layout.separated _ member _ dstMember different
      have s1 : IsExtra dst → CellsDisjoint (cellOf base loc) (.reg regs.s1.val) := by
        intro extra
        exact layout.separated _ member _ (by simp) (nonTemp extra)
      unfold readMoveLoc
      rw [move_ops_preserves regs base _ values.bases layout.scratch _ _ _ disjoint
        (temp_disjoint layout member) s1]
      exact values.readRow j original loc atSrc same
  · intro cell untouched
    rw [stateEq]
    have disjoint : CellsDisjoint cell (cellOf base dst) := by
      rcases List.mem_append.mp dstMember with located | temp
      · exact untouched.2.2 dst located
      · obtain rfl := List.mem_singleton.mp temp
        exact untouched.2.1
    rw [move_ops_preserves regs base _ values.bases layout.scratch _ _ _ disjoint
      untouched.1 (fun _ => untouched.2.1)]
    exact values.untouched cell untouched
  · intro op member
    rw [eq, drop_prefix] at member
    rcases List.mem_append.mp member with previous | emitted
    · apply values.operands op
      rwa [appended, drop_prefix]
    · exact ⟨src, srcMember, dst, dstMember, emitted⟩

theorem unchanged_values {regs : mach.MoveRegs} {base : MoveBases}
    {srcs dsts : List mach.MLoc} {m : MState} {prefixOps currentOps : Ops}
    {before after : Nat → Option mach.MLoc}
    (values : BatchValues regs base srcs dsts m prefixOps currentOps before)
    (same : ∀ j, srcs[j]?.isSome → after j = before j) :
    BatchValues regs base srcs dsts m prefixOps currentOps after := by
  refine ⟨values.extended, values.bases, ?_, values.untouched, values.operands⟩
  intro j src loc selected atRow
  exact values.readRow j src loc selected ((same j (by simp [selected])).symm.trans atRow)

end BeamcProofs.Sim.SsaToMach.MachLowerMoveValues
