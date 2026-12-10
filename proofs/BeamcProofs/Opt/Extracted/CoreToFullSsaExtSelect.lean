import BeamcProofs.Opt.Extracted.CoreToFullSsaExtReceive

/-!
# Rows of `programExt`: switches and arity tests

A `Switch` becomes a select row. Like `LiftVertical.lowerBlock`, a select
whose selector is a constant becomes an unconditional edge, and an exact test
with one key whose edges carry no arguments and one of which falls through
becomes a guard primitive. In every case the row takes the edge that
`selectDestination` chooses (`exec_lowerSelect`). `TestArity` becomes an
extended `tupleArity` primitive.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

theorem termBlockExt_switch {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {pc : Nat} {value : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {lowered : List (FullVal × Edge)} {fallback : Edge}
    (arms : cases.val.mapM (fun c => (edge f base entry c.target c.args.val).map (switchKey c.key, ·)) =
      some lowered)
    (otherwise : edge f base entry target args.val = some fallback) :
    termBlockExt f base entry (.Switch value kind cases target args) link pc =
      some (lowerSelect (selectKind kind) (operand entry value) lowered fallback pc) := by
  simp [termBlockExt, arms, otherwise]

theorem lowerSelect_ext {kind : SelectKind} {value : Operand} {cases : List (FullVal × Edge)}
    {fallback : Edge} {pc : Nat} {body : ExtBlock}
    (h : lowerSelect kind value cases fallback pc = .ext body) :
    body = .select kind value cases fallback := by
  unfold lowerSelect at h
  repeat' split at h
  all_goals (cases h <;> rfl)

/-- Every target of an extended row ending a block is the first row of a
block of the function. -/
theorem termBlockExt_ext_targets {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {pc pc' : Nat} {control : ssa.SsaTerm} {body : ExtBlock}
    (h : termBlockExt f base entry control link pc = some (.ext body)) :
    ∀ t ∈ body.targets pc', ∃ b blk, f.blocks.val[b]? = some blk ∧ t = blockPc f base b := by
  cases control with
  | Switch value kind cases target args =>
    simp only [termBlockExt, Option.bind_eq_bind] at h
    obtain ⟨lowered, arms, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fallback, otherwise, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    have shape := lowerSelect_ext h
    subst shape
    intro t ht
    simp only [ExtBlock.targets, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨⟨key, e⟩, member, rfl⟩
    · obtain ⟨blk, hblk, hpc⟩ := edge_in_func otherwise
      exact ⟨_, blk, hblk, hpc⟩
    · obtain ⟨c, _, hc⟩ := mem_of_mapM_some arms _ member
      obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp hc
      cases heq
      obtain ⟨blk, hblk, hpc⟩ := edge_in_func he'
      exact ⟨_, blk, hblk, hpc⟩
  | _ =>
    simp only [termBlockExt, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h

/-- A lowered select takes the edge chosen by `selectDestination`. -/
theorem exec_lowerSelect (runtime : Runtime World) (p : Program) (s : State World)
    (kind : SelectKind) (value : Operand) (cases : List (FullVal × Edge)) (fallback : Edge)
    (v : FullVal) (read : value.read s.frame.regs = some v) :
    exec runtime p s (lowerSelect kind value cases fallback s.frame.point.pc) =
      execEdge runtime s (selectDestination kind v cases fallback) := by
  have forward : ¬ s.frame.point.pc + 1 ≤ s.frame.point.pc := by omega
  unfold lowerSelect
  split
  · simp only [Operand.read, Option.some.injEq] at read
    subst read
    simp [exec, execTerm, Operand.read]
  · rename_i key yes _
    have keyRead : (Operand.constant key).read s.frame.regs = some key := rfl
    split
    · rename_i noArgs
      obtain ⟨ya, fa⟩ := noArgs
      split
      · rename_i fallthrough
        cases hit : v.exactEq key
        · simp [exec, execEdge, execPrim, selectDestination, SelectKind.matches, read, keyRead,
            hit, Prim.eval, fa, State.withRegs]
          cases h : jump runtime s fallback.target <;> rfl
        · simp [exec, execEdge, execPrim, selectDestination, SelectKind.matches, read, keyRead,
            hit, Prim.eval, ya, bindResults, jump, fallthrough, State.advance, State.withRegs, forward]
          rfl
      · split
        · rename_i _ fallthrough
          cases hit : v.exactEq key
          · simp [exec, execEdge, execPrim, selectDestination, SelectKind.matches, read, keyRead,
              hit, Prim.eval, Spec.Comparison.test, fa, bindResults, jump, fallthrough,
              State.advance, State.withRegs, forward]
            rfl
          · simp [exec, execEdge, execPrim, selectDestination, SelectKind.matches, read, keyRead,
              hit, Prim.eval, Spec.Comparison.test, ya, State.withRegs]
            cases jump runtime s yes.target <;> rfl
        · simp [exec, execExt, read]
    · simp [exec, execExt, read]
  · simp [exec, execExt, read]

/-! ## Arity test -/

theorem primExt_testArity {names : List String} {n : U32} :
    primExt names (.TestArity n) = some (.tupleArity n.val) := rfl

/-- An uncaught arity test is an extended primitive row. -/
theorem instrExt_testArity {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {n : U32}
    {dsts args : alloc.vec.Vec ssa.ValId} :
    instrExt names f base entry (.Prim dsts (.TestArity n) args none) link resume =
      some (.ext (.primitive (boxResult f dsts.val (.tupleArity n.val)) (args.val.map (operand entry))
        (dsts.val.map (slot entry)) none)) := by
  by_cases boxed : boxedFor f dsts.val = true <;>
    simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
      CoreToFullSsa.Internal.continuation, primitiveBlock, lowerPrimitive, boxed]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
