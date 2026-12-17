import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksMotionStep
/-
  Every pair of moved states is a simulation site of the merge.

  Outside `f_A` both programs run the same code. Inside `f_A` an instruction
  runs moved, the last block of a chain ends in its moved terminator, and
  the `Jump` that ends any other chain block is a hidden source step to the
  next chain block, whose code the target runs at the same PC. Several
  hidden steps follow each other through empty chain blocks; a chain has no
  repeated block, so their number is bounded by its length.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append Segment)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceBlock)
open BeamcProofs.Opt.Extracted.ProgramSimulation (MatchStep Steps)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open Aeneas Aeneas.Std Result
open BeamcProofs.Opt.FullPassSound.Gvn (rewriteInstructionExits)
open BeamcProofs.Opt.FullPassSound (rewriteBlock)

section Site

variable {World : Type} (runtime : Runtime World) (source target : Program) (move : Nat → Nat → Nat)

/-- A pair of moved states is matched in lockstep, possibly after hidden
source steps. -/
inductive MotionSite : State World → State World → Prop
  | lock {s t : State World} :
      LockStep move (step runtime source s) (step runtime target t) → MotionSite s t
  | hidden {s s' t : State World} {trace : Trace} :
      step runtime source s = .next trace s' → eraseInternalEvents trace = [] → MotionSite s' t → MotionSite s t

variable {runtime source target move}

theorem prepend_silent {next : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {s t : State World} {tr : Trace}
    {target : TracedStep (State World)}
    (taken : next s = .next tr t) (hidden : eraseInternalEvents tr = []) (matchRest : MatchStep next related t target) :
    MatchStep next related s target := by
  cases target with
  | stuck => trivial
  | next =>
    obtain ⟨events, finish, path, observed, agrees⟩ := matchRest
    exact ⟨tr ++ events, finish, Steps.next taken path,
      by simp only [eraseInternalEvents_append, hidden, List.nil_append, observed], agrees⟩
  | done =>
    obtain ⟨events, last, finish, path, done, observed⟩ := matchRest
    exact ⟨tr ++ events, last, finish, Steps.next taken path, done,
      by rw [List.append_assoc, eraseInternalEvents_append, hidden, List.nil_append, observed]⟩
  | blocked =>
    obtain ⟨events, last, finish, suspended, path, blocked, observed, agrees⟩ := matchRest
    exact ⟨tr ++ events, last, finish, suspended, Steps.next taken path, blocked,
      by rw [List.append_assoc, eraseInternalEvents_append, hidden, List.nil_append, observed], agrees⟩

theorem MotionSite.match {s t : State World} (site : MotionSite runtime source target move s t) :
    MatchStep (step runtime source) (Moved move) s (step runtime target t) := by
  induction site with
  | @lock s t lock =>
    cases left : step runtime source s <;> cases right : step runtime target t <;>
      rw [left, right] at lock <;> simp only [LockStep] at lock <;> simp only [MatchStep]
    all_goals try exact lock.elim
    all_goals try trivial
    · rename_i a s' b t'
      exact ⟨a, s', by simpa using Steps.next left (.refl s'), lock.1, lock.2⟩
    · rename_i a f b g
      exact ⟨[], a, s, .refl s, by rw [left, lock.2], by simpa using lock.1⟩
    · rename_i a s' b t'
      exact ⟨[], a, s, s', .refl s, left, by simpa using lock.1, lock.2⟩
  | hidden taken silent _ ih => exact prepend_silent taken silent ih

/-- Each continuing target step is matched by at least one source step. -/
theorem MotionSite.progress {s t : State World} (site : MotionSite runtime source target move s t)
    {output : Trace} {t' : State World} (targetStep : step runtime target t = .next output t') :
    ∃ n trace s', Segment (step runtime source) s n trace s' ∧ Moved move s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧ n ≠ 0 := by
  induction site with
  | @lock s t lock =>
    rw [targetStep] at lock
    cases left : step runtime source s <;> rw [left] at lock <;> simp only [LockStep] at lock
    rename_i a s'
    exact ⟨1, a, s', by simpa using Segment.cons left (.nil s'), lock.2, lock.1, by omega⟩
  | hidden taken silent _ ih =>
    obtain ⟨n, trace, s', path, moved, observed, _⟩ := ih targetStep
    refine ⟨n + 1, _, s', Segment.cons taken path, moved, ?_, by omega⟩
    rw [eraseInternalEvents_append, silent, List.nil_append, observed]

/-- A stuck target is matched by a source that gets stuck after its hidden steps. -/
theorem MotionSite.stuck {s t : State World} (site : MotionSite runtime source target move s t)
    (targetStuck : step runtime target t = .stuck) :
    ∃ n trace s', Segment (step runtime source) s n trace s' ∧ step runtime source s' = .stuck := by
  induction site with
  | @lock s t lock =>
    rw [targetStuck] at lock
    exact ⟨0, [], s, .nil _, LockStep.stuck_left lock⟩
  | hidden taken _ _ ih =>
    obtain ⟨n, trace, s', path, stuck⟩ := ih targetStuck
    exact ⟨n + 1, _, s', Segment.cons taken path, stuck⟩

theorem step_read {program : Program} {s : State World} {blk : Block}
    (read : (program.blocks s.currentModule)[s.frame.point.pc]? = some blk) :
    step runtime program s = exec runtime program s blk := by
  unfold step
  rw [read]

theorem step_missing {program : Program} {s : State World}
    (read : (program.blocks s.currentModule)[s.frame.point.pc]? = none) : step runtime program s = .stuck := by
  unfold step
  rw [read]

end Site

section Cover

variable {World : Type} {runtime : Runtime World} {source target : Program} {fA out : ssa.SsaFunction}
  {chains : Nat → List Nat} {base : Nat}

/-- Outside the PCs of `f_A`, a PC and its successor stay where they are. -/
theorem motionPoint_outside (fixedBase : motionPc fA out chains base base = base) {m pc : Nat}
    (outside : ¬ (m = fA.mod_atom.val ∧ base ≤ pc ∧ pc < blockPc fA base fA.blocks.val.length)) :
    motionPoint fA.mod_atom.val (motionPc fA out chains base) m pc = pc ∧
      motionPoint fA.mod_atom.val (motionPc fA out chains base) m (pc + 1) = pc + 1 := by
  unfold motionPoint
  split
  · rename_i sameModule
    have away : pc < base ∨ blockPc fA base fA.blocks.val.length ≤ pc := by
      by_contra inside
      exact outside ⟨sameModule, by omega, by omega⟩
    refine ⟨motionPc_outside away, ?_⟩
    rcases away with before | after
    · rcases Nat.lt_or_ge (pc + 1) base with early | last
      · exact motionPc_outside (.inl early)
      · have : pc + 1 = base := by omega
        rw [this]
        exact fixedBase
    · exact motionPc_outside (.inr (by omega))
  · exact ⟨rfl, rfl⟩

theorem MotionProgram.tables (program : MotionProgram source target fA out chains base) :
    MovedTables (motionPoint fA.mod_atom.val (motionPc fA out chains base)) source target :=
  ⟨program.sameExports, program.sameFuns, program.exports, program.closures⟩

/-- The moved PC of the next instruction of a chain block is one past the
moved PC of the current one. -/
theorem MotionProgram.next (program : MotionProgram source target fA out chains base) {r c i : Nat}
    {blkA : ssa.SsaBlock} (member : c ∈ chains r) (atC : fA.blocks.val[c]? = some blkA)
    (within : i < blkA.instrs.val.length) :
    motionPc fA out chains base (blockPc fA base c + i + 1) =
      motionPc fA out chains base (blockPc fA base c + i) + 1 := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atC
  rw [Nat.add_assoc, motionPc_at program.unique inside (by rw [same]; omega) member,
    motionPc_at program.unique inside (by rw [same]; omega) member]
  omega

/-- A block run at moved PCs, with moved failure exits and the same calls. -/
theorem moved_instruction (program : MotionProgram source target fA out chains base) {s t : State World}
    (moved : Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t)
    (inModule : s.currentModule = fA.mod_atom.val) {actual : Block} (shape : InstructionBlock actual)
    (sourceRead : (source.blocks s.currentModule)[s.frame.point.pc]? = some actual)
    (targetRead : (target.blocks t.currentModule)[t.frame.point.pc]? =
      some (rewriteInstructionExits id (motionPc fA out chains base) actual))
    (next : motionPc fA out chains base (s.frame.point.pc + 1) = t.frame.point.pc + 1) :
    LockStep (motionPoint fA.mod_atom.val (motionPc fA out chains base)) (step runtime source s)
      (step runtime target t) := by
  have pointed : motionPoint fA.mod_atom.val (motionPc fA out chains base) s.currentModule =
      motionPc fA out chains base := by
    funext pc; simp [motionPoint, inModule]
  have advanced := moved.advanceMoved (by rw [pointed]; exact next)
  rw [step_read sourceRead, step_read targetRead]
  cases actual with
  | ext _ => exact (program.calls _ _ _ sourceRead).elim
  | prim body =>
    exact moved.primitive runtime rfl (List.map_id _) rfl (by rw [pointed]) advanced
  | control term =>
    simp only [rewriteInstructionExits, rewriteBlock_identity, exec]
    exact moved.plainTerm runtime program.tables term (program.shape _ _ _ sourceRead)
      (by intro c y n same; subst same; exact shape) (program.calls _ _ _ sourceRead) (fun _ => advanced)

theorem ExitTerm.not_resumes {term : Term} (exit : ExitTerm term) : ¬ ResumesNext term := by
  cases term <;> simp only [ExitTerm] at exit <;> simp only [ResumesNext, not_false_eq_true]
  all_goals
    rename_i mode
    cases mode <;> simp_all

theorem ExitTerm.not_conditional {term : Term} (exit : ExitTerm term) : ∀ c y n, term ≠ .condBr c y n := by
  intro c y n same
  subst same
  exact exit

theorem ExitTerm.move {term : Term} (exit : ExitTerm term) (pc : Nat → Nat) : moveTerm pc term = term := by
  cases term <;> simp only [ExitTerm] at exit <;> rfl

/-- The last block of a chain ends in its terminator with moved edges. -/
theorem moved_last (program : MotionProgram source target fA out chains base) {s t : State World}
    (moved : Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t)
    (inModule : s.currentModule = fA.mod_atom.val) {actual : Term} {rowTerm : ssa.SsaTerm}
    (tail : TailTerm actual) (exit : BeamcProofs.Ssa.termTargets rowTerm = [] → ExitTerm actual)
    (sourceRead : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control actual))
    (targetRead : (target.blocks t.currentModule)[t.frame.point.pc]? =
      some (.control (motionTermFor (motionPc fA out chains base) rowTerm actual))) :
    LockStep (motionPoint fA.mod_atom.val (motionPc fA out chains base)) (step runtime source s)
      (step runtime target t) := by
  have pointed : motionPoint fA.mod_atom.val (motionPc fA out chains base) s.currentModule =
      motionPc fA out chains base := by
    funext pc; simp [motionPoint, inModule]
  rw [step_read sourceRead, step_read targetRead]
  simp only [exec]
  have plain (exits : ExitTerm actual) := moved.plainTerm runtime program.tables actual
    (program.shape _ _ _ sourceRead) exits.not_conditional (program.calls _ _ _ sourceRead)
    (fun resumes => (exits.not_resumes resumes).elim)
  by_cases none : BeamcProofs.Ssa.termTargets rowTerm = []
  · simp only [motionTermFor, none, ite_true, id_eq]
    exact plain (exit none)
  · simp only [motionTermFor, none, ite_false]
    rcases tail with ⟨c, y, n, rfl⟩ | exits
    · exact moved.conditional runtime c ⟨rfl, by rw [pointed]; rfl⟩ ⟨rfl, by rw [pointed]; rfl⟩
    · rw [exits.move]
      exact plain exits

/-- A state whose next PC lands where its current PC moved stays related. -/
theorem Moved.retarget {move : Nat → Nat → Nat} {s s' t : State World} (moved : Moved move s t) {pc : Nat}
    (frame : s'.frame = (s.atPc pc).frame) (stack : s'.stack = s.stack)
    (process : ProgramSimulation.SameProcess s'.process s.process)
    (landed : move s.currentModule pc = move s.currentModule s.frame.point.pc) : Moved move s' t := by
  refine ⟨?_, by rw [stack]; exact moved.stack, process.trans moved.process,
    by rw [frame]; exact moved.handlers, by rw [stack]; exact moved.saved⟩
  rw [moved.frame, frame]
  simp only [State.currentModule] at landed
  simp only [moveFrame, State.atPc, landed]

/-- The hidden `Jump` of a chain block is one silent source step. -/
theorem hidden_step {program : Program} {s : State World} {pc : Nat}
    (read : (program.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) ⟨pc, []⟩ ⟨pc, []⟩))) :
    ∃ trace s', step runtime program s = .next trace s' ∧ eraseInternalEvents trace = [] ∧
      s'.frame = (s.atPc pc).frame ∧ s'.stack = s.stack ∧ ProgramSimulation.SameProcess s'.process s.process := by
  rw [step_read read]
  simp only [exec, execTerm, Operand.read, ite_true, execEdge, List.mapM_nil]
  change ∃ trace s', FullMachine.jump runtime (s.withRegs s.frame.regs) pc = _ ∧ _
  rw [jump_eq]
  split
  · exact ⟨_, _, rfl, charge_erased runtime _ 1, rfl, rfl, by
      unfold ProgramSimulation.SameProcess; simp [State.charge, State.withRegs, State.atPc]⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem moved_inside_pc {s t : State World}
    (moved : Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t)
    (inModule : s.currentModule = fA.mod_atom.val) :
    t.currentModule = fA.mod_atom.val ∧ t.frame.point.pc = motionPc fA out chains base s.frame.point.pc := by
  refine ⟨moved.module.trans inModule, ?_⟩
  rw [moved.pc]
  simp [motionPoint, inModule]

/-- An instruction of a chain block runs moved. -/
theorem motion_instruction_site (program : MotionProgram source target fA out chains base) {r c i : Nat}
    {blkA : ssa.SsaBlock} {s t : State World} (member : c ∈ chains r) (atC : fA.blocks.val[c]? = some blkA)
    (within : i < blkA.instrs.val.length) (inModule : s.currentModule = fA.mod_atom.val)
    (position : s.frame.point.pc = blockPc fA base c + i)
    (moved : Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t) :
    MotionSite runtime source target (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t := by
  obtain ⟨targetModule, targetPc⟩ := moved_inside_pc moved inModule
  obtain ⟨x, atI⟩ : ∃ x, blkA.instrs.val[i]? = some x := ⟨_, List.getElem?_eq_getElem within⟩
  obtain ⟨actual, shape, sourceRead, targetRead⟩ := program.code.instruction member atC atI
  apply MotionSite.lock
  apply moved_instruction program moved inModule shape (by rw [inModule, position]; exact sourceRead)
    (by rw [targetModule, targetPc, position]; exact targetRead)
  rw [targetPc, position]
  exact program.next member atC within

/-- Inside `f_A`: induction on the rest of the chain, through the hidden
`Jump`s of its blocks. -/
theorem motion_inside_site (program : MotionProgram source target fA out chains base) {r : Nat} :
    ∀ (rest before : List Nat) (c i : Nat) (blkA : ssa.SsaBlock) (s t : State World),
      chains r = before ++ c :: rest → fA.blocks.val[c]? = some blkA → i ≤ blkA.instrs.val.length →
      s.currentModule = fA.mod_atom.val → s.frame.point.pc = blockPc fA base c + i →
      Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t →
      MotionSite runtime source target (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t := by
  intro rest
  induction rest with
  | nil =>
    intro before c i blkA s t split atC within inModule position moved
    have member : c ∈ chains r := by rw [split]; simp
    rcases Nat.lt_or_ge i blkA.instrs.val.length with early | late
    · exact motion_instruction_site program member atC early inModule position moved
    have ends : i = blkA.instrs.val.length := by omega
    subst ends
    obtain ⟨targetModule, targetPc⟩ := moved_inside_pc moved inModule
    obtain ⟨row, atRow⟩ := program.rows r c member
    have live : chains r ≠ [] := by rw [split]; simp
    have lastOf : (chains r).getLast? = some c := by rw [split]; simp
    obtain ⟨last, blkA', actual, lastOf', atA', sourceRead, targetRead, tail, exit⟩ :=
      program.code.terminator atRow live
    cases Option.some.inj (lastOf'.symm.trans lastOf)
    cases Option.some.inj (atA'.symm.trans atC)
    apply MotionSite.lock
    exact moved_last program moved inModule tail exit (by rw [inModule, position]; exact sourceRead)
      (by rw [targetModule, targetPc, position]; exact targetRead)
  | cons d rest ih =>
    intro before c i blkA s t split atC within inModule position moved
    have member : c ∈ chains r := by rw [split]; simp
    rcases Nat.lt_or_ge i blkA.instrs.val.length with early | late
    · exact motion_instruction_site program member atC early inModule position moved
    have ends : i = blkA.instrs.val.length := by omega
    subst ends
    obtain ⟨blkA', atC', sourceRead, landed⟩ := program.code.hidden split
    cases Option.some.inj (atC'.symm.trans atC)
    obtain ⟨trace, s', taken, silent, frame, stack, process⟩ :=
      hidden_step (runtime := runtime) (program := source) (s := s)
        (by rw [inModule, position]; exact sourceRead)
    have pointed : motionPoint fA.mod_atom.val (motionPc fA out chains base) s.currentModule =
        motionPc fA out chains base := by
      funext pc; simp [motionPoint, inModule]
    have moved' := moved.retarget frame stack process (by rw [pointed, position, landed])
    have memberD : d ∈ chains r := by rw [split]; simp
    obtain ⟨blkD, atD⟩ : ∃ blkD, fA.blocks.val[d]? = some blkD :=
      ⟨_, List.getElem?_eq_getElem (program.members r d memberD)⟩
    have module' : s'.currentModule = fA.mod_atom.val := by
      change s'.frame.point.modAtom = _
      rw [frame]
      exact inModule
    have position' : s'.frame.point.pc = blockPc fA base d + 0 := by rw [frame]; rfl
    exact MotionSite.hidden taken silent
      (ih (before ++ [c]) d 0 blkD s' t (by rw [split]; simp) atD (Nat.zero_le _) module' position' moved')

/-- **Every moved pair is a site.** Two programs related by `MotionProgram`
match every step of states whose PCs moved, possibly after hidden source
steps. -/
theorem motion_site (program : MotionProgram source target fA out chains base) {s t : State World}
    (moved : Moved (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t) :
    MotionSite runtime source target (motionPoint fA.mod_atom.val (motionPc fA out chains base)) s t := by
  by_cases inside : s.currentModule = fA.mod_atom.val ∧ base ≤ s.frame.point.pc ∧
      s.frame.point.pc < blockPc fA base fA.blocks.val.length
  · obtain ⟨c, i, blkA, atC, within, position⟩ := program.inside s.frame.point.pc inside.2.1 inside.2.2
    obtain ⟨r, member⟩ := program.cover c (List.getElem?_eq_some_iff.mp atC).1
    obtain ⟨before, rest, split⟩ := List.append_of_mem member
    exact motion_inside_site program rest before c i blkA s t split atC within inside.1 position moved
  · obtain ⟨still, stillNext⟩ := motionPoint_outside program.baseFixed inside
    have targetPc : t.frame.point.pc = s.frame.point.pc := by rw [moved.pc, still]
    have sameRead : (target.blocks t.currentModule)[t.frame.point.pc]? =
        (source.blocks s.currentModule)[s.frame.point.pc]? := by
      rw [moved.module, targetPc]
      exact program.outside _ _ inside
    apply MotionSite.lock
    cases read : (source.blocks s.currentModule)[s.frame.point.pc]? with
    | none =>
      rw [step_missing (program := target) (s := t) (by rw [sameRead, read]),
        step_missing (program := source) (s := s) read]
      exact LockStep.stuck
    | some blk =>
      rw [step_read read, step_read (program := target) (s := t) (by rw [sameRead, read])]
      have advanced := moved.advanceMoved (by rw [stillNext, targetPc])
      have targets := program.targets _ _ _ inside read
      cases blk with
      | ext _ => exact (program.calls _ _ _ read).elim
      | prim body =>
        refine moved.primitive runtime rfl rfl rfl ?_ advanced
        cases exit : body.failBlock with
        | none => rfl
        | some pc => simp [targets pc exit]
      | control term =>
        simp only [exec]
        by_cases conditional : ∃ c y n, term = .condBr c y n
        · obtain ⟨c, y, n, rfl⟩ := conditional
          exact moved.conditional runtime c ⟨rfl, targets.1⟩ ⟨rfl, targets.2⟩
        · exact moved.plainTerm runtime program.tables term (program.shape _ _ _ read)
            (fun c y n same => conditional ⟨c, y, n, same⟩) (program.calls _ _ _ read) (fun _ => advanced)

end Cover

/-- **Code motion of a merge, simulated.** For a splicing production run of
`merge_blocks` on a verified function of a lowered program, every pair of
states of the `f_A` program and the output program whose PCs moved is
matched step by step: each step of the output program is matched by at
least one step of the `f_A` program with the same observable trace. -/
theorem merge_blocks_motion_cover {World : Type} {input : ssa.SsaProgram} {fi : Usize}
    {f output : ssa.SsaFunction} {count : U32} {external : Exports} {source : Program}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (sourceAt : input.functions.val[fi.val]? = some f)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : FullPassSound.Gvn.ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (runtime : Runtime World) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (resolved : Slice ssa.ValId) (targetA targetOut : Program) (base : Nat),
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      Spliced fs plan.preds output.blocks chains ∧
      CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some targetA ∧
      CoreToFullSsa.program (funIndex := none) (mergedProgram input fi output) external = some targetOut ∧
      let move := motionPoint (absorbedFunction chains fs).mod_atom.val
        (motionPc (absorbedFunction chains fs) output chains base)
      ∀ s t, Moved move s t →
        MatchStep (step runtime targetA) (Moved move) s (step runtime targetOut t) ∧
        ∀ {observed : Trace} {t' : State World}, step runtime targetOut t = .next observed t' →
          ∃ n trace s', Segment (step runtime targetA) s n trace s' ∧ Moved move s' t' ∧
            eraseInternalEvents trace = eraseInternalEvents observed ∧ n ≠ 0 := by
  obtain ⟨plan, chains, fs, resolved, targetA, targetOut, base, applied, spliced, afterA, afterOut, program⟩ :=
    merge_blocks_motion run merged sourceAt before entries accepted fits edgesFit runtime
  refine ⟨plan, chains, fs, resolved, targetA, targetOut, base, applied, spliced, afterA, afterOut, ?_⟩
  intro move s t moved
  have site := motion_site (runtime := runtime) program moved
  exact ⟨site.match, fun targetStep => site.progress targetStep⟩

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
