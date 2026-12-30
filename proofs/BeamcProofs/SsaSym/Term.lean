import BeamcProofs.SsaSym.Instr

/-!
# Group 1: soundness of `term_sym` against the `CoreToFullSsa` terminators
-/

namespace BeamcProofs.SsaSym

open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc operand edge term Link)

theorem take_eq_drop_take {ops : List Nat} {start n : Nat} (h : start + n ≤ ops.length) :
    take ops start n = (ops.drop start).take n := by
  apply List.ext_getElem
  · simp [take]
    omega
  · intro i h₁ h₂
    simp only [take, List.getElem_map, List.getElem_range, arg, List.getElem_take,
      List.getElem_drop]
    rw [List.getElem?_eq_getElem (by simp [take] at h₁; omega)]
    rfl

/-- The edge arguments read exactly the denotations of their symbols. -/
theorem mapM_edge {ar : Arena} {E : Env} {entry : List ssa.ValId} {regs : RegFile}
    (params : List ssa.ValId) {args : List ssa.ValId} {syms : List Nat}
    (hlen : params.length = args.length) (h : ArgsDenote ar E entry regs args syms) :
    ((params.zip args).map (fun (dst, arg) => (slot entry dst, operand entry arg))).mapM
        (fun (dst, o) => (o.read regs).map (dst, ·)) =
      (denoteAll ar E syms).map (fun vals => (params.map (slot entry)).zip vals) := by
  induction params generalizing args syms with
  | nil =>
    cases args with
    | nil => cases h; rfl
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases h with
      | cons head tail =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have rest := ih hlen tail
        simp only [List.zip_cons_cons, List.map_cons, List.mapM_cons, denoteAll] at rest ⊢
        rw [rest]
        simp only [operand, Operand.read]
        rw [← head]
        cases denote ar E _ <;> cases List.mapM (denote ar E) _ <;> rfl

/-- Taking a lowered edge. -/
theorem execEdge_edge (runtime : Runtime World) (s : State World) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {target : ssa.BlockId} {args : List ssa.ValId}
    {e : Edge} {ar : Arena} {E : Env} {syms : List Nat}
    (lowered : edge f base entry target args = some e)
    (h : ArgsDenote ar E entry s.frame.regs args syms) :
    execEdge runtime s e =
      match denoteAll ar E syms, f.blocks.val[target.val]? with
      | some vals, some b =>
        jump runtime
          (s.withRegs (((b.params.val.map (slot entry)).zip vals).foldl
            (fun regs (d, v) => regs.write d v) s.frame.regs))
          (blockPc f base target.val)
      | _, _ => .stuck := by
  unfold edge at lowered
  cases hb : f.blocks.val[target.val]? with
  | none => simp [hb] at lowered
  | some b =>
    by_cases hlen : b.params.val.length = args.length
    · simp only [hb, hlen, Option.bind_eq_bind, Option.bind_some, if_true, Option.pure_def,
        Option.some.injEq] at lowered
      subst lowered
      unfold execEdge
      dsimp only
      rw [mapM_edge b.params.val hlen h]
      cases denoteAll ar E syms <;> rfl
    · simp [hb, hlen] at lowered

theorem argsDenote_split {ar : Arena} {E : Env} {entry : List ssa.ValId} {regs : RegFile}
    {xs ys : List ssa.ValId} {ops : List Nat} (h : ArgsDenote ar E entry regs (xs ++ ys) ops) :
    ops.length = xs.length + ys.length ∧
      ArgsDenote ar E entry regs xs (ops.take xs.length) ∧
      ArgsDenote ar E entry regs ys (ops.drop xs.length) := by
  unfold ArgsDenote at h ⊢
  have hl := h.length_eq
  refine ⟨by simpa using hl.symm, ?_, ?_⟩
  · have := List.forall₂_take xs.length h
    simpa using this
  · have := List.forall₂_drop xs.length h
    simpa using this

theorem take_all {ops : List Nat} {n : Nat} (h : ops.length = n) : take ops 0 n = ops := by
  rw [take_eq_drop_take (by omega), List.drop_zero, List.take_of_length_le (by omega)]

/-- **Group 1 (terminators).** Soundness of `term_sym` against the `CoreToFullSsa`
terminator, at any state whose operand registers the operand symbols denote.
`bound` as in `instrSym_sound` (Rust `MAX_NODES`, rule R3); `.unsupported` gives `True`
and relies on the validators rejecting it. -/
theorem termSym_sound (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {t : ssa.SsaTerm} {lt : Term}
    {ar : Arena} {E : Env} {ops : List Nat}
    (bound : ar.length < NONE) (inArena : ∀ a ∈ ops, a < ar.length)
    (lowered : term f base entry localEntry t link = some lt)
    (operands : ArgsDenote ar E entry s.frame.regs (termOperands t) ops) :
    TermSound runtime p s f base entry ar E (termSym t ops) lt := by
  cases t
  case Return vs =>
    simp only [term, Option.some.injEq] at lowered
    subst lowered
    simp only [termOperands] at operands
    have hlen : ops.length = vs.val.length := by
      unfold ArgsDenote at operands
      exact operands.length_eq.symm
    simp only [termSym, take_all hlen]
    unfold TermSound
    simp only [execTerm]
    rw [mapM_read_of_argsDenote operands]
    cases denoteAll ar E ops <;> rfl
  case Jump dst args =>
    simp only [term, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at lowered
    obtain ⟨e, he, rfl⟩ := lowered
    simp only [termOperands] at operands
    have hlen : ops.length = args.val.length := by
      unfold ArgsDenote at operands
      exact operands.length_eq.symm
    simp only [termSym, take_all hlen]
    unfold TermSound
    simp only [if_true, TermSym.pick, execTerm, Operand.read, Bool.if_true_right]
    exact execEdge_edge runtime s he operands
  case Branch cond yes ys no ns =>
    simp only [term, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at lowered
    obtain ⟨ey, hy, en, hn, rfl⟩ := lowered
    simp only [termOperands] at operands
    cases operands with
    | cons head tail =>
      rename_i sc rest
      obtain ⟨hlen, dys, dns⟩ := argsDenote_split tail
      have nsc : sc ≠ NONE := by
        have := inArena sc (by simp)
        omega
      have t1 : take (sc :: rest) 1 ys.val.length = rest.take ys.val.length := by
        rw [take_eq_drop_take (by simp; omega)]
        rfl
      have t2 : take (sc :: rest) (1 + ys.val.length) ns.val.length = rest.drop ys.val.length := by
        rw [take_eq_drop_take (by simp; omega)]
        simp only [Nat.add_comm 1, List.drop_succ_cons]
        exact List.take_of_length_le (by simp; omega)
      simp only [termSym, arg, List.getElem?_cons_zero, Option.getD_some, t1, t2]
      unfold TermSound
      simp only [nsc, if_false, execTerm, operand, Operand.read]
      rw [head]
      cases hv : s.frame.regs (slot entry cond) with
      | none => rfl
      | some v =>
        cases v
        case bool c =>
          cases c
          · exact execEdge_edge runtime s hn dns
          · exact execEdge_edge runtime s hy dys
        all_goals rfl
  case TailCallDirect callee args =>
    simp only [termOperands] at operands
    have hlen : ops.length = args.val.length := by
      unfold ArgsDenote at operands
      exact operands.length_eq.symm
    simp only [termSym, take_all hlen]
    unfold TermSound
    refine ⟨args.val.map (operand entry), ?_, mapM_read_of_argsDenote operands⟩
    simp only [term] at lowered
    split at lowered
    · have shape := BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
        (Rel := fun _ _ _ _ => True) lowered lowered
        (fun cid fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
        (fun _ _ _ => rfl)
      rcases shape with ⟨sp, tp, reps, hs, _, _⟩ | ⟨m, n, hs, _⟩
      · rw [hs]
        cases reps <;> rfl
      · rw [hs]
        rfl
    · obtain ⟨target, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      rfl
  case Unreachable =>
    simp only [term, Option.some.injEq] at lowered
    subst lowered
    rfl
  all_goals simp [termSym, TermSound]

end BeamcProofs.SsaSym
