import BeamcProofs.Opt.Extracted.CoreToFullSsaExtAgree

/-!
# Rows of `programExt`: handlers, landings and raises

For each form that `programExt` adds, these lemmas give the row it produces,
how that row executes in `FullSsa`, and where its targets lie. The forms are
calls with an exception edge, caught primitives, landings and `Raise`. Every
target other than the next row is the first row of a block of the same
function.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (continuation)

/-! ## Layout -/

/-- A handler edge enters the first row of an existing block. -/
theorem exceptionTarget_in_func {f : ssa.SsaFunction} {base : Nat} {e : ssa.BlockId}
    {t : ExceptionTarget} (h : exceptionTarget f base e = some t) :
    ∃ blk, f.blocks.val[e.val]? = some blk ∧ t.pc = blockPc f base e.val := by
  unfold exceptionTarget at h
  cases hk : handlerAt f e with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    unfold handlerAt at hk
    cases hrow : f.blocks.val[e.val]? with
    | none => simp [hrow] at hk
    | some blk => exact ⟨blk, rfl, rfl⟩

theorem continuation_in_func {f : ssa.SsaFunction} {base : Nat} {o : Option ssa.BlockId}
    {ot : Option Nat} {tgt : Nat} (h : continuation f base o = some ot) (hot : ot = some tgt) :
    ∃ b blk, f.blocks.val[b]? = some blk ∧ tgt = blockPc f base b := by
  cases o with
  | none => cases h; cases hot
  | some bid =>
    unfold CoreToFullSsa.Internal.continuation at h
    cases hb : f.blocks.val[bid.val]? with
    | none => simp [hb] at h
    | some blk =>
      simp only [hb, Bind.bind, Option.bind] at h
      split at h
      · simp only [Option.some.injEq] at h
        exact ⟨bid.val, blk, hb, (Option.some.inj (h.trans hot)).symm⟩
      · cases h

/-- A block edge enters the first row of an existing block. -/
theorem edge_in_func {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    (h : edge f base entry target args = some e) :
    ∃ blk, f.blocks.val[target.val]? = some blk ∧ e.target = blockPc f base target.val := by
  unfold edge at h
  cases hb : f.blocks.val[target.val]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨blk, rfl, rfl⟩
    · cases h

/-- The resume edge of a block enters an existing block. -/
theorem resumeEdge_in_func {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {r : Edge} (h : resumeEdge f base entry control = some r) :
    ∃ b blk, f.blocks.val[b]? = some blk ∧ r.target = blockPc f base b := by
  cases control <;> simp only [resumeEdge, reduceCtorEq] at h
  obtain ⟨blk, hblk, hpc⟩ := edge_in_func h
  exact ⟨_, blk, hblk, hpc⟩

/-- A row target inside the function: the next row or the first row of a block. -/
def InFunc (f : ssa.SsaFunction) (base pc t : Nat) : Prop :=
  t = pc + 1 ∨ ∃ b blk, f.blocks.val[b]? = some blk ∧ t = blockPc f base b

theorem lowerPrimitive_ext {op : ExtPrim} {args : List Operand} {writes : List Nat}
    {failure : Option Nat} {body : ExtBlock}
    (h : lowerPrimitive op args writes failure = .ext body) :
    body = .primitive op args writes failure := by
  unfold lowerPrimitive at h
  split at h <;> (cases h <;> rfl)

private theorem primitiveBlock_ext_targets {f : ssa.SsaFunction} {base pc : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat}
    (failureIn : ∀ t, lowered = some t → ∃ b blk, f.blocks.val[b]? = some blk ∧ t = blockPc f base b)
    {body : ExtBlock} (h : primitiveBlock f base op args writes raw lowered = .ext body) :
    ∀ t ∈ body.targets pc, InFunc f base pc t := by
  unfold primitiveBlock at h
  split at h
  · rename_i handler caught
    cases h
    obtain ⟨e, _, he⟩ := Option.bind_eq_some_iff.mp caught
    obtain ⟨blk, hblk, hpc⟩ := exceptionTarget_in_func he
    intro t ht
    simp only [ExtBlock.targets, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨e.val, blk, hblk, hpc⟩
  · have shape := lowerPrimitive_ext h
    subst shape
    intro t ht
    simp only [ExtBlock.targets, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Or.inl rfl
    · cases hl : lowered with
      | none => simp [hl] at ht
      | some target =>
        simp only [hl, Option.toList_some, List.mem_singleton] at ht
        subst ht
        exact Or.inr (failureIn _ hl)

/-- Every target of an extended row produced by `instrExt` lies in the function. -/
theorem instrExt_ext_targets {names : ExtCtx} {f : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr}
    {body : ExtBlock}
    (resumeIn : ∀ r, resume = some r → ∃ b blk, f.blocks.val[b]? = some blk ∧ r.target = blockPc f base b)
    (h : instrExt names f base entry i link resume = some (.ext body)) :
    ∀ t ∈ body.targets pc, InFunc f base pc t := by
  unfold instrExt at h
  split at h
  · rename_i ordinary e _
    split at h
    · rename_i handler he
      simp only [Option.bind_eq_bind] at h
      obtain ⟨row, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp only [Option.pure_def, Option.some.injEq, Block.ext.injEq] at h
        subst h
        obtain ⟨blk, hblk, hpc⟩ := exceptionTarget_in_func he
        intro t ht
        simp only [ExtBlock.targets, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨e.val, blk, hblk, hpc⟩
      · cases h
    · -- A fail-label BIF row is a primitive row, never an extended one.
      exfalso
      unfold bifFailure at h
      repeat' split at h
      all_goals simp [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  · split at h
    · rename_i pb translated
      exact primitiveBlock_ext_targets
        (fun t ht => instr_prim_failBlock_in_func translated ht) (Option.some.inj h)
    · cases Option.some.inj h
      exact (instr_not_ext (by assumption)).elim
    · split at h
      · rename_i dsts op args fail
        simp only [Option.bind_eq_bind] at h
        split at h
        · cases h; intro t ht; simp [ExtBlock.targets] at ht; exact Or.inl ht
        · cases h; intro t ht; simp [ExtBlock.targets] at ht; exact Or.inl ht
        · split at h <;> cases h
        all_goals first
          | (obtain ⟨test, _, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨boxed, _, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨failure, hfail, h⟩ := Option.bind_eq_some_iff.mp h
             exact primitiveBlock_ext_targets
               (fun t ht => continuation_in_func hfail ht) (Option.some.inj h))
          | (obtain ⟨⟨translated, operands⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
             try dsimp only at h
             obtain ⟨failure, hfail, h⟩ := Option.bind_eq_some_iff.mp h
             exact primitiveBlock_ext_targets
               (fun t ht => continuation_in_func hfail ht) (Option.some.inj h))
          | (simp only [pure, Option.some.injEq, Block.ext.injEq] at h
             subst h; intro t ht; simp [ExtBlock.targets] at ht; exact Or.inl ht)
          | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [pure, Option.some.injEq, Block.ext.injEq] at h
             subst h; intro t ht; simp [ExtBlock.targets] at ht; exact Or.inl ht)
      · cases h; intro t ht; simp [ExtBlock.targets] at ht; exact Or.inl ht
      · split at h
        · cases h; intro t ht; simp [ExtBlock.targets] at ht; exact Or.inl ht
        · cases h
      · simp only [Option.bind_eq_bind] at h
        obtain ⟨expired, hexpired, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨next, hnext, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq, Block.ext.injEq] at h
        subst h
        obtain ⟨blk, hblk, hpc⟩ := edge_in_func hexpired
        intro t ht
        simp only [ExtBlock.targets, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨_, blk, hblk, hpc⟩
        · exact Or.inr (resumeIn _ hnext)
      · obtain ⟨next, hnext, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Block.ext.injEq] at h
        subst h
        intro t ht
        simp only [ExtBlock.targets, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (resumeIn _ hnext)
      · cases h

/-! ## Calls with an exception edge -/

/-- The calls `instr` produces on a success path return to their caller. -/
theorem instr_call_protectable {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {i ordinary : ssa.SsaInstr} {e : ssa.BlockId} {call : Term}
    (edge : callEdge i = some (ordinary, e))
    (h : instr f base entry ordinary link = some (.control call)) :
    call.protectable = true := by
  cases i with
  | CallDirect d id a e' =>
    cases e' with
    | none => simp [callEdge] at edge
    | some e' =>
      simp only [callEdge, Option.some.injEq, Prod.mk.injEq] at edge
      obtain ⟨rfl, rfl⟩ := edge
      obtain ⟨t, ht, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
      rcases CoreToFullSsa.directCall_relocate_entry_info ht ht (Rel := fun _ _ _ _ => True)
          (fun _ fS pcS found => ⟨fS, pcS, found, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
          (fun _ _ _ => rfl) with ⟨_, _, reps, shape, _, _⟩ | ⟨_, _, shape, _⟩
      · subst shape
        cases reps <;> rfl
      · subst shape
        rfl
  | CallBif d m n a e' =>
    cases e' with
    | none => simp [callEdge] at edge
    | some e' =>
      simp only [callEdge, Option.some.injEq, Prod.mk.injEq] at edge
      obtain ⟨rfl, rfl⟩ := edge
      simp only [instr, Option.some.injEq, Block.control.injEq] at h
      subst h
      rfl
  | CallApply d m n a e' =>
    cases e' with
    | none => simp [callEdge] at edge
    | some e' =>
      simp only [callEdge, Option.some.injEq, Prod.mk.injEq] at edge
      obtain ⟨rfl, rfl⟩ := edge
      simp only [instr, Option.some.injEq, Block.control.injEq] at h
      subst h
      rfl
  | CallFun d fn a e' =>
    cases e' with
    | none => simp [callEdge] at edge
    | some e' =>
      simp only [callEdge, Option.some.injEq, Prod.mk.injEq] at edge
      obtain ⟨rfl, rfl⟩ := edge
      simp only [instr, Option.some.injEq, Block.control.injEq] at h
      subst h
      rfl
  | Prim d op a e' =>
    cases e' with
    | none => cases op <;> simp [callEdge] at edge
    | some e' =>
      cases op <;> simp only [callEdge, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at edge
      obtain ⟨rfl, rfl⟩ := edge
      simp only [instr] at h
      split at h
      · simp only [Option.some.injEq, Block.control.injEq] at h
        subst h
        rfl
      · cases h
  | _ => simp [callEdge] at edge

/-- A call with an exception edge becomes a caught call on its success path. -/
theorem instrExt_caughtCall {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i ordinary : ssa.SsaInstr}
    {e : ssa.BlockId} {call : Term} {handler : ExceptionTarget}
    (edge : callEdge i = some (ordinary, e))
    (success : instr f base entry ordinary link = some (.control call))
    (target : exceptionTarget f base e = some handler) :
    instrExt names f base entry i link resume = some (.ext (.caughtCall call handler)) := by
  simp [instrExt, edge, success, target]

/-- A caught call runs its call under the single handler of the row. -/
theorem exec_caughtCall (runtime : Runtime World) (p : Program) (s : State World)
    (call : Term) (handler : ExceptionTarget) (protectable : call.protectable = true)
    (clean : s.frame.handlers = []) :
    exec runtime p s (.ext (.caughtCall call handler)) =
      finishCaughtCall s handler.handler (execTerm runtime p
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call) := by
  simp [exec, execExt, protectable, clean]

/-! ## Landings -/

theorem instrExt_landing {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} (kind : HandlerKind)
    (dsts args : alloc.vec.Vec ssa.ValId) (empty : args.val = []) :
    instrExt names f base entry (.Prim dsts (match kind with
      | .tryHandler => .GetException
      | .catchHandler => .CatchValue) args none) link resume =
      some (.ext (.landing kind (dsts.val.map (slot entry)))) := by
  cases kind <;> simp [instrExt, callEdge, instr, prim, empty]

/-- A landing binds the values of the exception it was entered with and
clears the pending exception. -/
theorem exec_landing (runtime : Runtime World) (p : Program) (s : State World)
    (kind : HandlerKind) (writes : List Nat) (handler : Handler) (exc : Exception)
    (caught : s.frame.caught = some (handler, exc)) (sameKind : handler.kind = kind)
    (arity : writes.length = (landingValues runtime kind exc).length) :
    exec runtime p s (.ext (.landing kind writes)) =
      .next [] { s.advance with frame := { s.advance.frame with
        regs := (writes.zip (landingValues runtime kind exc)).foldl
          (fun vector (slot, value) => vector.write slot value) s.frame.regs,
        caught := none } } := by
  simp [exec, execExt, caught, sameKind, bindResults, arity]

/-! ## Raise -/

theorem primExt_raise {names : ExtCtx} {tag : U64} {cls : ExcClass}
    (decoded : exceptionClass tag = some cls) : primExt names (.Raise tag) = some (.raise cls) := by
  simp [primExt, prim, decoded]

/-- A fixed-class raise with a handler edge becomes a caught primitive. -/
theorem instrExt_raise_caught {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {tag : U64} {cls : ExcClass}
    {e : ssa.BlockId} {row : ssa.SsaBlock} {handler : ExceptionTarget}
    {dsts args : alloc.vec.Vec ssa.ValId}
    (decoded : exceptionClass tag = some cls)
    (found : f.blocks.val[e.val]? = some row) (empty : row.params.val = [])
    (target : exceptionTarget f base e = some handler) :
    instrExt names f base entry (.Prim dsts (.Raise tag) args (some e)) link resume =
      some (.ext (.caughtPrimitive (.raise cls) (args.val.map (operand entry))
        (dsts.val.map (slot entry)) handler)) := by
  simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands, decoded, CoreToFullSsa.Internal.continuation,
    found, empty, primitiveBlock, target]

/-- A fixed-class raise without a failure edge throws. -/
theorem instrExt_raise_uncaught {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {tag : U64} {cls : ExcClass}
    {reason : ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId}
    (decoded : exceptionClass tag = some cls) (one : args.val = [reason]) :
    instrExt names f base entry (.Prim dsts (.Raise tag) args none) link resume =
      some (.control (.throwException cls (operand entry reason) (.constant .nil))) := by
  simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands, decoded, CoreToFullSsa.Internal.continuation,
    primitiveBlock, lowerPrimitive, one]

/-- A caught raise enters its handler with the raised exception pending. -/
theorem exec_raise_caught (runtime : Runtime World) (p : Program) (s : State World)
    (cls : ExcClass) (arg : Operand) (writes : List Nat) (handler : ExceptionTarget)
    (reason : FullVal) (read : arg.read s.frame.regs = some reason) :
    exec runtime p s (.ext (.caughtPrimitive (.raise cls) [arg] writes handler)) =
      exceptionEdge s handler.pc handler.handler ⟨cls, reason, .nil⟩ := by
  simp [exec, execExt, execExtPrimitive, read, ExtPrim.eval, TracedStep.prepend]
  rfl

/-- A raise terminator throws with an empty stack trace. -/
theorem termBlockExt_raise {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {pc : Nat} {tag : U64} {cls : ExcClass} {reason : ssa.ValId}
    (decoded : exceptionClass tag = some cls) :
    termBlockExt f base entry (.Raise tag reason) link pc =
      some (.control (.throwException cls (operand entry reason) (.constant .nil))) := by
  simp [termBlockExt, termExt, decoded]

theorem exec_throw (runtime : Runtime World) (p : Program) (s : State World)
    (cls : ExcClass) (arg : Operand) (reason : FullVal) (read : arg.read s.frame.regs = some reason) :
    exec runtime p s (.control (.throwException cls arg (.constant .nil))) =
      s.raise ⟨cls, reason, .nil⟩ := by
  simp only [exec, execTerm, read]
  rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsa
