import BeamcProofs.Opt.FullPassSound.Licm.Silent

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa

/-- The site condition covers only instructions actually inserted into the
preheader and machine states that reach the resulting code. -/
def SilentInsertion (runtime : Runtime World) (program : Program) (modAtom start : Nat)
    (bodies : List PrimBlock) : Prop :=
  ∀ index body, bodies[index]? = some body →
    ∀ state, ProgramReachable runtime program state → state.currentModule = modAtom →
      state.frame.point.pc = start + index → SilentHoist runtime state body

/-- Records an actual insertion evaluation and identifies the registers
written before and after it within the same preheader. -/
def InsertedEvaluations (runtime : Runtime World) (bodies : List PrimBlock)
    (start finish : State World) : Prop :=
  ∀ index body, bodies[index]? = some body →
    ∃ early : State World, ∃ dst args value,
      early.currentModule = start.currentModule ∧
      body.replacements = [dst] ∧
      body.args.mapM (Operand.read early.frame.regs) = some args ∧
      body.op.eval runtime early.currentModule early.process args = .values [value] early.process [] ∧
      (∀ slot, slot ∉ (bodies.take index).flatMap PrimBlock.replacements →
        early.frame.regs slot = start.frame.regs slot) ∧
      (∀ slot, slot ∉ (bodies.drop index).flatMap PrimBlock.replacements →
        finish.frame.regs slot = early.frame.regs slot) ∧
      (dst ∉ (bodies.drop (index + 1)).flatMap PrimBlock.replacements →
        finish.frame.regs dst = some value)

/-- Execute the inserted prefix in the actual linked machine. No existing
register outside the hoist destinations is touched, including temporary
registers forwarding the header arguments. -/
theorem execute_inserted_prefix (runtime : Runtime World) (program : Program)
    (bodies : List PrimBlock) (state : State World)
    (reachable : ProgramReachable runtime program state)
    (located : ∀ index body, bodies[index]? = some body →
      (program.blocks state.currentModule)[state.frame.point.pc + index]? = some (.prim body))
    (silent : SilentInsertion runtime program state.currentModule state.frame.point.pc bodies) :
    ∃ finish,
      Segment (FullSsa.step runtime program) state bodies.length [] finish ∧
      finish.currentModule = state.currentModule ∧
      finish.frame.point.pc = state.frame.point.pc + bodies.length ∧
      finish.process = state.process ∧ finish.stack = state.stack ∧
      finish.frame.handlers = state.frame.handlers ∧ finish.frame.caught = state.frame.caught ∧
      (∀ slot, slot ∉ bodies.flatMap PrimBlock.replacements →
        finish.frame.regs slot = state.frame.regs slot) ∧
      InsertedEvaluations runtime bodies state finish := by
  induction bodies generalizing state with
  | nil =>
    exact ⟨state, .nil state, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ _ read => by simp at read⟩
  | cons body rest ih =>
    have code := located 0 body rfl
    have quiet := silent 0 body rfl state reachable rfl rfl
    obtain ⟨dst, args, value, writes, operands, result⟩ := quiet
    let next := state.advance.withRegs (state.frame.regs.write dst value)
    have goes : FullSsa.step runtime program state = .next [] next := by
      unfold FullSsa.step
      rw [Nat.add_zero] at code
      rw [code]
      change execPrim runtime state body = _
      simp only [execPrim, operands, result, bindResults, writes]
      rfl
    have nextModule : next.currentModule = state.currentModule := rfl
    have nextPc : next.frame.point.pc = state.frame.point.pc + 1 := rfl
    have offset (index : Nat) :
        next.frame.point.pc + index = state.frame.point.pc + (index + 1) := by
      rw [nextPc]
      omega
    have nextLocated i op (found : rest[i]? = some op) :
        (program.blocks next.currentModule)[next.frame.point.pc + i]? = some (.prim op) := by
      rw [nextModule, offset]
      exact located (i + 1) op found
    have nextSilent : SilentInsertion runtime program next.currentModule next.frame.point.pc rest := by
      intro i op found current canReach sameModule pc
      exact silent (i + 1) op found current canReach (sameModule.trans nextModule) (pc.trans (offset i))
    obtain ⟨finish, trace, modEq, nextAt, process, stack, handlers, caught, preserves, evaluated⟩ :=
      ih next (.next reachable goes) nextLocated nextSilent
    refine ⟨finish, .cons goes trace, modEq.trans nextModule, ?_, process, stack, handlers, caught, ?_, ?_⟩
    · rw [nextAt, nextPc, List.length_cons]
      omega
    · intro slot untouched
      simp only [List.flatMap_cons, writes, List.mem_append, List.mem_singleton, not_or] at untouched
      rw [preserves slot untouched.2]
      change state.frame.regs.write dst value slot = _
      unfold RegFile.write
      split
      · rename_i atDst
        exact False.elim (untouched.1 (Eq.symm atDst))
      · rfl
    · intro index op found
      cases index with
      | zero =>
        have same : body = op := Option.some.inj found
        subst op
        refine ⟨state, dst, args, value, rfl, writes, operands, result, fun _ _ => rfl, ?_, ?_⟩
        · intro slot unaffected
          simp only [List.drop_zero, List.flatMap_cons, writes, List.mem_append, List.mem_singleton,
            not_or] at unaffected
          rw [preserves slot unaffected.2]
          change (state.frame.regs.write dst value) slot = state.frame.regs slot
          simp [RegFile.write, Ne.symm unaffected.1]
        · intro untouched
          rw [preserves dst untouched]
          change (state.frame.regs.write dst value) dst = some value
          simp [RegFile.write]
      | succ i =>
        obtain ⟨early, out, operands, answer, earlyModule, commits, reads, runs, before, persists, after⟩ :=
          evaluated i op found
        refine ⟨early, out, operands, answer, earlyModule.trans nextModule, commits, reads, runs, ?_, persists, after⟩
        intro slot untouched
        simp only [List.take_succ_cons, List.flatMap_cons, writes, List.mem_append,
          List.mem_singleton, not_or] at untouched
        rw [before slot untouched.2]
        change (state.frame.regs.write dst value) slot = _
        simp [RegFile.write, Ne.symm untouched.1]

end BeamcProofs.Opt.FullPassSound.Licm
