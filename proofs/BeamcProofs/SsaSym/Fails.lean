import BeamcProofs.SsaSym.Pure

/-!
# Group 3: `Fails(op, a, b)` holds iff the primitive's outcome is `.failed`
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

theorem failsOp_true_iff (o : Nat) (a : FullVal) (b : Option FullVal) :
    failsOp o a b = some true ↔
      ∃ p args exc, opRow o a b = some (p, args) ∧ pureEval p args = .failed exc := by
  unfold failsOp
  constructor
  · intro h
    split at h
    · rename_i p args row
      split at h
      · cases h
      · rename_i exc _
        exact ⟨p, args, exc, row, by assumption⟩
      · cases h
    · cases h
  · rintro ⟨p, args, exc, row, failed⟩
    simp [row, failed]

theorem failsOp_false_iff (o : Nat) (a : FullVal) (b : Option FullVal) :
    failsOp o a b = some false ↔
      ∃ p args v, opRow o a b = some (p, args) ∧ pureEval p args = .values [v] ∧
        evalOp o a b = some v := by
  constructor
  · intro h
    unfold failsOp at h
    split at h
    · rename_i p args row
      split at h
      · rename_i v ev
        exact ⟨p, args, v, row, ev, by simp [evalOp, row, ev]⟩
      · cases h
      · cases h
    · cases h
  · rintro ⟨p, args, v, row, ev, _⟩
    simp [failsOp, row, ev]

theorem failsOp_true_eval {o : Nat} {a : FullVal} {b : Option FullVal}
    (fails : failsOp o a b = some true) :
    ∃ p args exc, opRow o a b = some (p, args) ∧
      ∀ (runtime : Runtime World) caller process,
        p.eval runtime caller process args = .failed exc process [] := by
  obtain ⟨p, args, exc, row, failed⟩ := (failsOp_true_iff o a b).mp fails
  refine ⟨p, args, exc, row, fun runtime caller process => ?_⟩
  rw [eval_pure p (opRow_pure row), failed]
  rfl

theorem failsOp_false_eval {o : Nat} {a : FullVal} {b : Option FullVal}
    (fails : failsOp o a b = some false) :
    ∃ p args v, opRow o a b = some (p, args) ∧ evalOp o a b = some v ∧
      ∀ (runtime : Runtime World) caller process,
        p.eval runtime caller process args = .values [v] process [] := by
  obtain ⟨p, args, v, row, ev, value⟩ := (failsOp_false_iff o a b).mp fails
  refine ⟨p, args, v, row, value, fun runtime caller process => ?_⟩
  rw [eval_pure p (opRow_pure row), ev]
  rfl

theorem failsOp_false_iff_isSome (o : Nat) (a : FullVal) (b : Option FullVal) :
    failsOp o a b = some false ↔ (evalOp o a b).isSome := by
  unfold failsOp evalOp
  cases opRow o a b with
  | none => simp
  | some r =>
    obtain ⟨p, args⟩ := r
    dsimp only
    cases pureEval p args with
    | values vs => rcases vs with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> simp
    | failed e => simp
    | malformed => simp

/-- On the arena: `Fails(o, a, b)` is false exactly when `Op(o, a, b)` has a value. -/
theorem denoteFails_false_iff {ar : Arena} (E : Env) (wf : ar.WF) {i j o a b : Nat}
    (opNode : ar[i]? = some (.op o a b)) (failsNode : ar[j]? = some (.fails o a b)) :
    denoteFails ar E j = some false ↔ (denote ar E i).isSome := by
  obtain ⟨ai, bi⟩ := wf i o a b (Or.inl opNode)
  obtain ⟨aj, bj⟩ := wf j o a b (Or.inr failsNode)
  rw [denote.eq_def ar E i]
  unfold denoteFails
  rw [opNode, failsNode]
  dsimp only
  rw [if_pos ai, if_pos aj]
  cases denote ar E a with
  | none => simp
  | some va =>
    dsimp only
    by_cases hn : b = NONE
    · rw [if_pos hn, if_pos hn]
      exact failsOp_false_iff_isSome o va none
    · rw [if_neg hn, if_neg hn, if_pos (bi.resolve_left hn), if_pos (bj.resolve_left hn)]
      cases denote ar E b with
      | none => simp
      | some vb => exact failsOp_false_iff_isSome o va (some vb)

private theorem failed_add {args : List FullVal} {exc : Exception}
    (h : pureEval .add args = .failed exc) : exc = badarithExc := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h <;> rfl)

private theorem failed_sub {args : List FullVal} {exc : Exception}
    (h : pureEval .sub args = .failed exc) : exc = badarithExc := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h <;> rfl)

private theorem failed_mul {args : List FullVal} {exc : Exception}
    (h : pureEval .mul args = .failed exc) : exc = badarithExc := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h <;> rfl)

private theorem failed_checked (op : I64Op) {args : List FullVal} {exc : Exception}
    (h : pureEval (.checkedI64 op) args = .failed exc) : exc = badarithExc := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h <;> rfl)

private theorem failed_wrap {op : I64Op} {args : List FullVal} {exc : Exception}
    (h : pureEval (.wrapI64 op) args = .failed exc) : False := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval] at h)
  all_goals (try split at h)
  all_goals (cases h)

private theorem failed_cmpEq {args : List FullVal} {exc : Exception}
    (h : pureEval .cmpI64Eq args = .failed exc) : False := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h)

private theorem failed_cmpLt {args : List FullVal} {exc : Exception}
    (h : pureEval .cmpI64Lt args = .failed exc) : False := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h)

private theorem failed_tupleGet (i : Nat) {args : List FullVal} {exc : Exception}
    (h : pureEval (.tupleGet i) args = .failed exc) : False := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h)

private theorem failed_consHead {args : List FullVal} {exc : Exception}
    (h : pureEval .consHead args = .failed exc) : False := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h)

private theorem failed_consTail {args : List FullVal} {exc : Exception}
    (h : pureEval .consTail args = .failed exc) : False := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals (try (cases h; done))
  all_goals (try (cases a <;> (try (cases h; done))))
  all_goals (try (cases b <;> (try (cases h; done))))
  all_goals (simp only [pureEval, pureArith] at h)
  all_goals (try split_ifs at h)
  all_goals (try split at h)
  all_goals (cases h)

/-- The partial `Op` codes (`OP_ADD_*`, `OP_SUB_*`, `OP_MUL_*`) fail only with `badarith`, whatever the operands; the others
never fail. -/
theorem failsOp_exception {o : Nat} {a : FullVal} {b : Option FullVal} {p : Prim}
    {args : List FullVal} {exc : Exception}
    (row : opRow o a b = some (p, args)) (failed : pureEval p args = .failed exc) :
    exc = badarithExc ∧ o ∈ [OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_MUL_I64, OP_MUL_TERM] := by
  unfold opRow at row
  split at row <;> (try split_ifs at row)
  all_goals
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at row
       obtain ⟨rfl, rfl⟩ := row)
    | (simp at row)
  all_goals
    first
    | exact ⟨failed_add failed, by decide⟩
    | exact ⟨failed_sub failed, by decide⟩
    | exact ⟨failed_mul failed, by decide⟩
    | exact ⟨failed_checked _ failed, by decide⟩
    | exact (failed_cmpEq failed).elim
    | exact (failed_wrap failed).elim
    | exact (failed_cmpLt failed).elim
    | exact (failed_tupleGet _ failed).elim
    | exact (failed_consHead failed).elim
    | exact (failed_consTail failed).elim

end BeamcProofs.SsaSym
