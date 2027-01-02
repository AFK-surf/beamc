import BeamcProofs.SsaSym.Intern
import BeamcProofs.SsaSym.Fails
import BeamcProofs.SsaSym.Sound

/-!
# Group 1: soundness of `instr_sym` against the `CoreToFullSsa` rows
-/

namespace BeamcProofs.SsaSym

open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc instrOperands instr Link)

/-- A primitive row standing for `Op(o, a, b)` on operand values `va`, `vb`: it succeeds with
`evalOp` when `failsOp` is false, and takes its failure transition with `badarith` when it
is true. -/
theorem execPrim_op (runtime : Runtime World) (s : State World) (body : PrimBlock)
    {d o : Nat} {va : FullVal} {vb : Option FullVal} {args : List FullVal}
    (single : body.replacements = [d])
    (reads : body.args.mapM (Operand.read s.frame.regs) = some args)
    (row : opRow o va vb = some (body.op, args)) :
    execPrim runtime s body =
      match failsOp o va vb, evalOp o va vb with
      | some false, some v => .next [] (s.advance.withRegs (s.frame.regs.write d v))
      | some true, _ =>
        match body.failBlock with
        | some target => jump runtime s target
        | none => s.raise (failExc o va vb)
      | _, _ => .stuck := by
  rw [execPrim_pure runtime s body (opRow_pure row) single, reads]
  dsimp only
  unfold failsOp evalOp failExc
  rw [row]
  dsimp only
  cases ev : pureEval body.op args with
  | values vs =>
    rcases vs with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> rfl
  | failed exc =>
    rfl
  | malformed => rfl

/-- Unfold a private definition of `Opt/Extracted/CoreToFullSsa.lean` in a hypothesis. -/
local elab "unfold_c2f " helper:ident " at " h:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (Lean.Name.append `BeamcProofs.Opt.Extracted.CoreToFullSsa helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId h)

/-- A never-failing `Op` row: success with `evalOp`, otherwise stuck. -/
theorem execPrim_op_total (runtime : Runtime World) (s : State World) (body : PrimBlock)
    {d o : Nat} {va : FullVal} {vb : Option FullVal} {args : List FullVal}
    (single : body.replacements = [d])
    (reads : body.args.mapM (Operand.read s.frame.regs) = some args)
    (row : opRow o va vb = some (body.op, args)) (total : failsOp o va vb ≠ some true) :
    execPrim runtime s body =
      match evalOp o va vb with
      | some v => .next [] (s.advance.withRegs (s.frame.regs.write d v))
      | none => .stuck := by
  rw [execPrim_op runtime s body single reads row]
  cases hf : failsOp o va vb with
  | none =>
    have : evalOp o va vb = none := by
      cases he : evalOp o va vb with
      | none => rfl
      | some v =>
        have := (failsOp_false_iff_isSome o va vb).mpr (by simp [he])
        rw [hf] at this
        cases this
    rw [this]
  | some b =>
    cases b with
    | true => exact absurd hf total
    | false =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((failsOp_false_iff_isSome o va vb).mp hf)
      rw [hv]

/-- Operand symbols denote exactly what the lowered operands read. -/
theorem mapM_read_of_argsDenote {ar : Arena} {E : Env} {entry : List ssa.ValId}
    {regs : RegFile} {uses : List ssa.ValId} {syms : List Nat}
    (h : ArgsDenote ar E entry regs uses syms) :
    (uses.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry)).mapM
      (Operand.read regs) = denoteAll ar E syms := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons, List.mapM_cons, denoteAll, ih] at *
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, Operand.read, head]

theorem argsDenote_prefix {ar ar' : Arena} {E : Env} {entry : List ssa.ValId}
    {regs : RegFile} {uses : List ssa.ValId} {syms : List Nat} (pre : ar <+: ar')
    (inArena : ∀ a ∈ syms, a < ar.length) (h : ArgsDenote ar E entry regs uses syms) :
    ArgsDenote ar' E entry regs uses syms := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons head _ ih =>
    refine List.Forall₂.cons ?_ (ih fun a m => inArena a (List.mem_cons_of_mem _ m))
    rw [denote_prefix E pre _ (inArena _ List.mem_cons_self)]
    exact head

/-- A row that moves the constant `v` into `dst` is sound for a `pure` result whose symbol
denotes `v`. -/
theorem sound_move (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar : Arena} {E : Env}
    {syms : List Nat} {v : FullVal} {dst : ssa.ValId} {sym : Nat}
    (hden : denote ar E sym = some v) :
    InstrSound runtime p s f base entry ar E syms ⟨.pure, [(dst, sym)], NONE, none⟩
      (.prim ⟨.move, [.constant v], [slot entry dst], none⟩) := by
  unfold InstrSound
  dsimp only
  rw [hden, exec, execPrim_pure runtime s _ rfl rfl]
  rfl

/-- The constant node an intern returned denotes its constant. -/
theorem denote_intern_const (ar : Arena) (E : Env) (n : Node) (v : FullVal)
    (const : ∀ ar' i, ar'[i]? = some n → denote ar' E i = some v) :
    denote (ar.intern n).1 E (ar.intern n).2 = some v :=
  const _ _ (intern_get ar n)

/-- The denotations of the `Op` / `Fails` pair `instr_sym` interns for a partial binary
operation. -/
theorem denote_opPair {ar : Arena} (E : Env) (wf : ar.WF) {o sa sb : Nat}
    (ha : sa < ar.length) (hb : sb < ar.length) (bound : ar.length < NONE) :
    let r₁ := ar.intern (.op o sa sb)
    let r₂ := r₁.1.intern (.fails o sa sb)
    ar <+: r₂.1 ∧ r₂.1.WF ∧
      denote r₂.1 E r₁.2 =
        (match denote ar E sa, denote ar E sb with
          | some va, some vb => evalOpX E.names o va (some vb)
          | _, _ => none) ∧
      denoteFails r₂.1 E r₂.2 =
        (match denote ar E sa, denote ar E sb with
          | some va, some vb => failsOpX E.names o va (some vb)
          | _, _ => none) ∧
      denoteFailExc r₂.1 E r₂.2 =
        (match denote ar E sa, denote ar E sb with
          | some va, some vb => failExc o va (some vb)
          | _, _ => badarithExc) := by
  intro r₁ r₂
  have nb : sb ≠ NONE := by omega
  have pre₁ : ar <+: r₁.1 := intern_prefix ar _
  have pre₂ : r₁.1 <+: r₂.1 := intern_prefix r₁.1 _
  have len₁ : ar.length ≤ r₁.1.length := pre₁.length_le
  have wf₁ : r₁.1.WF := intern_wf wf ⟨ha, Or.inr hb⟩
  have wf₂ : r₂.1.WF := intern_wf wf₁ ⟨by omega, Or.inr (by omega)⟩
  have i₁ : r₁.2 < r₁.1.length := (intern_index ar _).1
  refine ⟨pre₁.trans pre₂, wf₂, ?_, ?_, ?_⟩
  · rw [denote_prefix E pre₂ _ i₁, denote_op E wf₁ (intern_get ar _),
      denote_prefix E pre₁ _ ha, denote_prefix E pre₁ _ hb]
    simp only [if_neg nb]
    rcases denote ar E sa with _ | va <;> rcases denote ar E sb with _ | vb <;> rfl
  · rw [denoteFails_fails E wf₂ (intern_get r₁.1 _),
      denote_prefix E (pre₁.trans pre₂) _ ha, denote_prefix E (pre₁.trans pre₂) _ hb]
    simp only [if_neg nb]
    rcases denote ar E sa with _ | va <;> rcases denote ar E sb with _ | vb <;> rfl
  · rw [denoteFailExc_fails E wf₂ (intern_get r₁.1 _),
      denote_prefix E (pre₁.trans pre₂) _ ha, denote_prefix E (pre₁.trans pre₂) _ hb]
    simp only [if_neg nb]
    rcases denote ar E sa with _ | va <;> rcases denote ar E sb with _ | vb <;> rfl

/-- Soundness of a partial binary operation row, given the denotations of its pair. -/
theorem sound_opRow (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar : Arena} {E : Env}
    {syms : List Nat} {ar' : Arena} {o sym fl : Nat} {dst lhs rhs : ssa.ValId} {sa sb : Nat}
    {P : Prim} {fb : Option Nat} {k : Kind} {exit : Option ssa.BlockId}
    (da : denote ar E sa = s.frame.regs (slot entry lhs))
    (db : denote ar E sb = s.frame.regs (slot entry rhs))
    (dsym : denote ar' E sym = (match denote ar E sa, denote ar E sb with
          | some va, some vb => evalOpX E.names o va (some vb)
          | _, _ => none))
    (dfl : denoteFails ar' E fl = (match denote ar E sa, denote ar E sb with
          | some va, some vb => failsOpX E.names o va (some vb)
          | _, _ => none))
    (dexc : denoteFailExc ar' E fl = (match denote ar E sa, denote ar E sb with
          | some va, some vb => failExc o va (some vb)
          | _, _ => badarithExc))
    (hrow : ∀ va vb, opRow o va (some vb) = some (P, [va, vb]))
    (hk : (k = .fallible ∧ ∃ t, exit = some t ∧ fb = some (blockPc f base t.val)) ∨
      (k = .raising ∧ exit = none ∧ fb = none)) :
    InstrSound runtime p s f base entry ar' E syms ⟨k, [(dst, sym)], fl, exit⟩
      (.prim ⟨P, [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry lhs,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry rhs], [slot entry dst], fb⟩) := by
  have reads : ∀ (va vb : FullVal), s.frame.regs (slot entry lhs) = some va →
      s.frame.regs (slot entry rhs) = some vb →
      [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry lhs,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry rhs].mapM
          (Operand.read s.frame.regs) = some [va, vb] := by
    intro va vb hva hvb
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, Operand.read, hva, hvb]
  have stuck_eq : (s.frame.regs (slot entry lhs) = none ∨ s.frame.regs (slot entry rhs) = none) →
      exec runtime p s (.prim ⟨P, [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry lhs,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry rhs], [slot entry dst], fb⟩) =
      .stuck := by
    intro none_read
    rw [exec]
    unfold execPrim
    rcases none_read with h | h <;>
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, Operand.read, h]
  rw [da, db] at dsym dfl dexc
  rcases hk with ⟨rfl, t, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · unfold InstrSound
    dsimp only
    refine ⟨t, rfl, ?_⟩
    rw [dsym, dfl]
    cases hva : s.frame.regs (slot entry lhs) with
    | none => exact stuck_eq (Or.inl hva)
    | some va =>
      cases hvb : s.frame.regs (slot entry rhs) with
      | none => exact stuck_eq (Or.inr hvb)
      | some vb =>
        rw [exec, execPrim_op runtime s ⟨P, [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry lhs,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry rhs], [slot entry dst], _⟩ rfl
          (reads va vb hva hvb) (hrow va vb)]
        dsimp only
        rw [evalOpX_of_opRow (hrow va vb), failsOpX_of_opRow (hrow va vb)]
        generalize failsOp o va (some vb) = x
        generalize evalOp o va (some vb) = y
        rcases x with _ | _ | _ <;> rcases y with _ | _ <;> rfl
  · unfold InstrSound
    dsimp only
    rw [dsym, dfl, dexc]
    cases hva : s.frame.regs (slot entry lhs) with
    | none => exact stuck_eq (Or.inl hva)
    | some va =>
      cases hvb : s.frame.regs (slot entry rhs) with
      | none => exact stuck_eq (Or.inr hvb)
      | some vb =>
        rw [exec, execPrim_op runtime s ⟨P, [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry lhs,
          BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry rhs], [slot entry dst], _⟩ rfl
          (reads va vb hva hvb) (hrow va vb)]
        dsimp only
        rw [evalOpX_of_opRow (hrow va vb), failsOpX_of_opRow (hrow va vb)]
        generalize failsOp o va (some vb) = x
        generalize evalOp o va (some vb) = y
        rcases x with _ | _ | _ <;> rcases y with _ | _ <;> rfl

theorem hasType_iff (f : ssa.SsaFunction) (v : ssa.ValId) (t : ssa.ValType) :
    hasType f v t = true ↔ f.val_types.val[v.val]? = some t := by
  unfold hasType valType
  rcases f.val_types.val[v.val]? with _ | t' <;> cases t <;> (try cases t') <;> simp [valTypeCode]

theorem two_syms {ar : Arena} {E : Env} {entry : List ssa.ValId} {regs : RegFile}
    {x y : ssa.ValId} {syms : List Nat} (h : ArgsDenote ar E entry regs [x, y] syms) :
    ∃ sa sb, syms = [sa, sb] ∧ denote ar E sa = regs (slot entry x) ∧
      denote ar E sb = regs (slot entry y) := by
  cases h with
  | cons h₁ t₁ =>
    cases t₁ with
    | cons h₂ t₂ =>
      cases t₂
      exact ⟨_, _, rfl, h₁, h₂⟩

theorem one_sym {ar : Arena} {E : Env} {entry : List ssa.ValId} {regs : RegFile}
    {x : ssa.ValId} {syms : List Nat} (h : ArgsDenote ar E entry regs [x] syms) :
    ∃ sa, syms = [sa] ∧ denote ar E sa = regs (slot entry x) := by
  cases h with
  | cons h₁ t₁ =>
    cases t₁
    exact ⟨_, rfl, h₁⟩

theorem failsOp_total {o : Nat} {a : FullVal} {b : Option FullVal}
    (h : o ∉ [OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_MUL_I64, OP_MUL_TERM]) :
    failsOp o a b ≠ some true := by
  intro fails
  obtain ⟨p, args, exc, row, failed⟩ := (failsOp_true_iff o a b).mp fails
  exact h (failsOp_partial row failed)

/-- Soundness of a never-failing operation row. -/
theorem sound_total (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar' : Arena} {E : Env}
    {syms : List Nat} {o sym : Nat} {dst : ssa.ValId} {P : Prim} {opnds : List Operand}
    (key : ∀ args, opnds.mapM (Operand.read s.frame.regs) = some args →
      ∃ va vb, opRow o va vb = some (P, args) ∧ denote ar' E sym = evalOpX E.names o va vb ∧
        failsOp o va vb ≠ some true)
    (none_case : opnds.mapM (Operand.read s.frame.regs) = none → denote ar' E sym = none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, sym)], NONE, none⟩
      (.prim ⟨P, opnds, [slot entry dst], none⟩) := by
  unfold InstrSound
  dsimp only
  rw [exec]
  cases hr : opnds.mapM (Operand.read s.frame.regs) with
  | none =>
    rw [none_case hr]
    unfold execPrim
    rw [hr]
  | some args =>
    obtain ⟨va, vb, row, dsym, total⟩ := key args hr
    rw [dsym, evalOpX_of_opRow row, execPrim_op_total runtime s ⟨P, opnds, [slot entry dst], none⟩ rfl hr row total]
    generalize evalOp o va vb = x
    cases x <;> rfl

/-- The denotation of the single `Op` node `instr_sym` interns for a total operation. -/
theorem denote_opSingle {ar : Arena} (E : Env) (wf : ar.WF) {o sa sb : Nat}
    (ha : sa < ar.length) (hb : sb = NONE ∨ sb < ar.length) :
    let r := ar.intern (.op o sa sb)
    ar <+: r.1 ∧ r.1.WF ∧
      denote r.1 E r.2 =
        (match denote ar E sa with
          | none => none
          | some va =>
            if sb = NONE then evalOpX E.names o va none
            else match denote ar E sb with
              | none => none
              | some vb => evalOpX E.names o va (some vb)) := by
  intro r
  have pre : ar <+: r.1 := intern_prefix ar _
  have wf₁ : r.1.WF := intern_wf wf ⟨ha, hb⟩
  refine ⟨pre, wf₁, ?_⟩
  rw [denote_op E wf₁ (intern_get ar _), denote_prefix E pre _ ha]
  cases denote ar E sa with
  | none => rfl
  | some va =>
    dsimp only
    by_cases hn : sb = NONE
    · simp only [hn, if_true]
    · simp only [hn, if_false]
      rw [denote_prefix E pre _ (hb.resolve_left hn)]
      cases denote ar E sb <;> rfl

open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand) in
/-- A never-failing binary operation row. -/
theorem sound_total2 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {o sym sa sb : Nat} {dst lhs rhs : ssa.ValId} {P : Prim}
    (da : denote ar E sa = s.frame.regs (slot entry lhs))
    (db : denote ar E sb = s.frame.regs (slot entry rhs))
    (dsym : denote ar' E sym = (match denote ar E sa, denote ar E sb with
      | some va, some vb => evalOpX E.names o va (some vb)
      | _, _ => none))
    (hrow : ∀ va vb, opRow o va (some vb) = some (P, [va, vb]))
    (total : ∀ va vb, failsOp o va (some vb) ≠ some true) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, sym)], NONE, none⟩
      (.prim ⟨P, [operand entry lhs, operand entry rhs], [slot entry dst], none⟩) := by
  rw [da, db] at dsym
  apply sound_total runtime p s
  · intro args hr
    cases hx : s.frame.regs (slot entry lhs) <;> cases hy : s.frame.regs (slot entry rhs) <;>
      simp [operand, Operand.read, hx, hy] at hr
    rename_i va vb
    subst hr
    exact ⟨va, some vb, hrow va vb, by rw [dsym, hx, hy], total va vb⟩
  · intro hr
    rw [dsym]
    cases hx : s.frame.regs (slot entry lhs) <;> cases hy : s.frame.regs (slot entry rhs) <;>
      simp [operand, Operand.read, hx, hy] at hr ⊢

open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand) in
/-- A never-failing operation row with one register operand (and possibly an immediate). -/
theorem sound_total1 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {o sym sa : Nat} {vb : Option FullVal} {dst src : ssa.ValId} {P : Prim}
    (da : denote ar E sa = s.frame.regs (slot entry src))
    (dsym : denote ar' E sym = (match denote ar E sa with
      | some va => evalOpX E.names o va vb
      | none => none))
    (hrow : ∀ va, opRow o va vb = some (P, [va]))
    (total : ∀ va, failsOp o va vb ≠ some true) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, sym)], NONE, none⟩
      (.prim ⟨P, [operand entry src], [slot entry dst], none⟩) := by
  rw [da] at dsym
  apply sound_total runtime p s
  · intro args hr
    cases hx : s.frame.regs (slot entry src) <;> simp [operand, Operand.read, hx] at hr
    rename_i va
    subst hr
    exact ⟨va, vb, hrow va, by rw [dsym, hx], total va⟩
  · intro hr
    rw [dsym]
    cases hx : s.frame.regs (slot entry src) <;> simp [operand, Operand.read, hx] at hr ⊢

section Cases

variable (runtime : Runtime World) (p : Program) (s : State World)
  {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
  {row : Block} {ar : Arena} {E : Env} {syms : List Nat}

theorem sound_constSmall {dst : ssa.ValId} {n : Aeneas.Std.I64}
    (lowered : instr f base entry (.ConstSmall dst n) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConstSmall dst n) syms).1 E syms
      (instrSym ar f (.ConstSmall dst n) syms).2 row := by
  unfold instr at lowered
  unfold_c2f smallValue at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, valType]
  cases ht : f.val_types.val[dst.val]? with
  | none => simp [ht] at lowered
  | some t =>
    cases t <;> simp only [ht] at lowered ⊢
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at lowered
      subst lowered
      exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
        rw [denote.eq_def, h])
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at lowered
      subst lowered
      exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
        rw [denote.eq_def, h])
    · simp at lowered
    · by_cases h0 : n.val = 0
      · rw [if_pos h0] at lowered ⊢
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at lowered
        subst lowered
        exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
          rw [denote.eq_def, h])
      · by_cases h1 : n.val = 1
        · rw [if_neg h0, if_pos h1] at lowered ⊢
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at lowered
          subst lowered
          exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
            rw [denote.eq_def, h])
        · simp [h0, h1] at lowered
    · simp at lowered

theorem sound_constAtom {dst : ssa.ValId} {atom : Aeneas.Std.U32}
    (lowered : instr f base entry (.ConstAtom dst atom) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConstAtom dst atom) syms).1 E syms
      (instrSym ar f (.ConstAtom dst atom) syms).2 row := by
  unfold instr at lowered
  unfold_c2f operation at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  simp only [instrSym]
  split
  · exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
      rw [denote.eq_def, h])
  · simp [InstrSound, InstrSym.other]

theorem sound_constNil {dst : ssa.ValId}
    (lowered : instr f base entry (.ConstNil dst) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConstNil dst) syms).1 E syms
      (instrSym ar f (.ConstNil dst) syms).2 row := by
  unfold instr at lowered
  unfold_c2f operation at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  simp only [instrSym]
  split
  · exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
      rw [denote.eq_def, h])
  · simp [InstrSound, InstrSym.other]

theorem sound_constFloatBits {dst : ssa.ValId} {bits : Aeneas.Std.U64}
    (lowered : instr f base entry (.ConstFloatBits dst bits) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConstFloatBits dst bits) syms).1 E syms
      (instrSym ar f (.ConstFloatBits dst bits) syms).2 row := by
  unfold instr at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, valType]
  cases ht : f.val_types.val[dst.val]? with
  | none => simp [ht] at lowered
  | some t =>
    cases t <;> simp only [ht, Option.some.injEq, reduceCtorEq] at lowered ⊢
    · subst lowered
      exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
        rw [denote.eq_def, h])
    · subst lowered
      exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
        rw [denote.eq_def, h])

theorem sound_constLiteral {dst : ssa.ValId} {lit : Aeneas.Std.U32}
    (literals : E.literal = link.literal)
    (lowered : instr f base entry (.ConstLiteral dst lit) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConstLiteral dst lit) syms).1 E syms
      (instrSym ar f (.ConstLiteral dst lit) syms).2 row := by
  unfold instr at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym]
  cases ht : f.val_types.val[dst.val]? with
  | none => simp [ht] at lowered
  | some t =>
    cases t <;> simp only [ht] at lowered
    all_goals try (simp at lowered; done)
    cases hl : link.literal lit.val with
    | none => simp [hl] at lowered
    | some v =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at lowered
      subst lowered
      split
      · exact sound_move runtime p s (denote_intern_const ar E _ _ fun ar' i h => by
          rw [denote.eq_def, h]
          simp [literals, hl])
      · simp [InstrSound, InstrSym.other]

theorem sound_Add {dst lhs rhs : ssa.ValId} {ov : Option ssa.BlockId}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.Add dst lhs rhs ov)) syms)
    (lowered : instr f base entry (.Add dst lhs rhs ov) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.Add dst lhs rhs ov) syms).1 E syms
      (instrSym ar f (.Add dst lhs rhs ov) syms).2 row := by
  obtain ⟨sa, sb, rfl, da, db⟩ := two_syms operands
  have ha := inArena sa (by simp)
  have hb := inArena sb (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f arith at lowered
  unfold_c2f isI64 at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  by_cases hI : (hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64) = true
  · rw [if_pos hI]
    have hd : f.val_types.val[dst.val]? = some .I64 := by
      simp only [Bool.and_eq_true] at hI
      exact (hasType_iff f dst .I64).mp hI.1.1
    rw [hd] at lowered
    obtain ⟨_, _, dsym, dfl, dexc⟩ := denote_opPair (o := OP_ADD_I64) E wf ha hb bound
    cases ov with
    | none =>
      unfold_c2f continuation at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_true,
        Option.isNone_none, Option.some.injEq] at lowered
      subst lowered
      unfold pureDef
      obtain ⟨_, _, wsym⟩ := denote_opSingle (o := OP_ADD_I64_WRAP) E wf ha (Or.inr hb)
      have nb : sb ≠ NONE := by omega
      simp only [nb, if_false] at wsym
      refine sound_total2 (o := OP_ADD_I64_WRAP) runtime p s da db ?_ (fun _ _ => rfl)
        (fun _ _ => failsOp_total (by decide))
      dsimp only
      try simp only [↓reduceIte, show ((1 : Nat) = 0) = False by simp,
        show ((2 : Nat) = 0) = False by simp, show ((2 : Nat) = 1) = False by simp, if_false]
      rw [wsym]
      cases denote ar E sa <;> cases denote ar E sb <;> rfl
    | some t =>
      unfold_c2f continuation at lowered
      cases hblk : f.blocks.val[t.val]? with
      | none => simp [hblk] at lowered
      | some blk =>
        by_cases hp : blk.params.val = []
        · simp only [hblk, hp, List.isEmpty_nil, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, if_true, Option.some.injEq] at lowered
          subst lowered
          exact sound_opRow runtime p s da db dsym dfl dexc (fun _ _ => rfl)
            (Or.inl ⟨rfl, t, rfl, rfl⟩)
        · simp [hblk, hp] at lowered
  · rw [if_neg hI]
    by_cases hT : (hasType f dst .Term && hasType f lhs .Term && hasType f rhs .Term &&
        ov.isNone) = true
    · rw [if_pos hT]
      have hd : f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true] at hT
        exact (hasType_iff f dst .Term).mp hT.1.1.1
      have hov : ov = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
        exact hT.2
      subst hov
      rw [hd] at lowered
      unfold_c2f continuation at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at lowered
      subst lowered
      obtain ⟨_, _, dsym, dfl, dexc⟩ := denote_opPair (o := OP_ADD_TERM) E wf ha hb bound
      exact sound_opRow runtime p s da db dsym dfl dexc (fun _ _ => rfl) (Or.inr ⟨rfl, rfl, rfl⟩)
    · rw [if_neg hT]
      simp [InstrSound, InstrSym.other]

theorem sound_Sub {dst lhs rhs : ssa.ValId} {ov : Option ssa.BlockId}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.Sub dst lhs rhs ov)) syms)
    (lowered : instr f base entry (.Sub dst lhs rhs ov) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.Sub dst lhs rhs ov) syms).1 E syms
      (instrSym ar f (.Sub dst lhs rhs ov) syms).2 row := by
  obtain ⟨sa, sb, rfl, da, db⟩ := two_syms operands
  have ha := inArena sa (by simp)
  have hb := inArena sb (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f arith at lowered
  unfold_c2f isI64 at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  by_cases hI : (hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64) = true
  · rw [if_pos hI]
    have hd : f.val_types.val[dst.val]? = some .I64 := by
      simp only [Bool.and_eq_true] at hI
      exact (hasType_iff f dst .I64).mp hI.1.1
    rw [hd] at lowered
    obtain ⟨_, _, dsym, dfl, dexc⟩ := denote_opPair (o := OP_SUB_I64) E wf ha hb bound
    cases ov with
    | none =>
      unfold_c2f continuation at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_true,
        Option.isNone_none, Option.some.injEq] at lowered
      subst lowered
      unfold pureDef
      obtain ⟨_, _, wsym⟩ := denote_opSingle (o := OP_SUB_I64_WRAP) E wf ha (Or.inr hb)
      have nb : sb ≠ NONE := by omega
      simp only [nb, if_false] at wsym
      refine sound_total2 (o := OP_SUB_I64_WRAP) runtime p s da db ?_ (fun _ _ => rfl)
        (fun _ _ => failsOp_total (by decide))
      dsimp only
      try simp only [↓reduceIte, show ((1 : Nat) = 0) = False by simp,
        show ((2 : Nat) = 0) = False by simp, show ((2 : Nat) = 1) = False by simp, if_false]
      rw [wsym]
      cases denote ar E sa <;> cases denote ar E sb <;> rfl
    | some t =>
      unfold_c2f continuation at lowered
      cases hblk : f.blocks.val[t.val]? with
      | none => simp [hblk] at lowered
      | some blk =>
        by_cases hp : blk.params.val = []
        · simp only [hblk, hp, List.isEmpty_nil, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, if_true, Option.some.injEq] at lowered
          subst lowered
          exact sound_opRow runtime p s da db dsym dfl dexc (fun _ _ => rfl)
            (Or.inl ⟨rfl, t, rfl, rfl⟩)
        · simp [hblk, hp] at lowered
  · rw [if_neg hI]
    by_cases hT : (hasType f dst .Term && hasType f lhs .Term && hasType f rhs .Term &&
        ov.isNone) = true
    · rw [if_pos hT]
      have hd : f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true] at hT
        exact (hasType_iff f dst .Term).mp hT.1.1.1
      have hov : ov = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
        exact hT.2
      subst hov
      rw [hd] at lowered
      unfold_c2f continuation at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at lowered
      subst lowered
      obtain ⟨_, _, dsym, dfl, dexc⟩ := denote_opPair (o := OP_SUB_TERM) E wf ha hb bound
      exact sound_opRow runtime p s da db dsym dfl dexc (fun _ _ => rfl) (Or.inr ⟨rfl, rfl, rfl⟩)
    · rw [if_neg hT]
      simp [InstrSound, InstrSym.other]

theorem sound_Mul {dst lhs rhs : ssa.ValId} {ov : Option ssa.BlockId}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.Mul dst lhs rhs ov)) syms)
    (lowered : instr f base entry (.Mul dst lhs rhs ov) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.Mul dst lhs rhs ov) syms).1 E syms
      (instrSym ar f (.Mul dst lhs rhs ov) syms).2 row := by
  obtain ⟨sa, sb, rfl, da, db⟩ := two_syms operands
  have ha := inArena sa (by simp)
  have hb := inArena sb (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f arith at lowered
  unfold_c2f isI64 at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  by_cases hI : (hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64) = true
  · rw [if_pos hI]
    have hd : f.val_types.val[dst.val]? = some .I64 := by
      simp only [Bool.and_eq_true] at hI
      exact (hasType_iff f dst .I64).mp hI.1.1
    rw [hd] at lowered
    obtain ⟨_, _, dsym, dfl, dexc⟩ := denote_opPair (o := OP_MUL_I64) E wf ha hb bound
    cases ov with
    | none =>
      unfold_c2f continuation at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_true,
        Option.isNone_none, Option.some.injEq] at lowered
      subst lowered
      unfold pureDef
      obtain ⟨_, _, wsym⟩ := denote_opSingle (o := OP_MUL_I64_WRAP) E wf ha (Or.inr hb)
      have nb : sb ≠ NONE := by omega
      simp only [nb, if_false] at wsym
      refine sound_total2 (o := OP_MUL_I64_WRAP) runtime p s da db ?_ (fun _ _ => rfl)
        (fun _ _ => failsOp_total (by decide))
      dsimp only
      try simp only [↓reduceIte, show ((1 : Nat) = 0) = False by simp,
        show ((2 : Nat) = 0) = False by simp, show ((2 : Nat) = 1) = False by simp, if_false]
      rw [wsym]
      cases denote ar E sa <;> cases denote ar E sb <;> rfl
    | some t =>
      unfold_c2f continuation at lowered
      cases hblk : f.blocks.val[t.val]? with
      | none => simp [hblk] at lowered
      | some blk =>
        by_cases hp : blk.params.val = []
        · simp only [hblk, hp, List.isEmpty_nil, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, if_true, Option.some.injEq] at lowered
          subst lowered
          exact sound_opRow runtime p s da db dsym dfl dexc (fun _ _ => rfl)
            (Or.inl ⟨rfl, t, rfl, rfl⟩)
        · simp [hblk, hp] at lowered
  · rw [if_neg hI]
    by_cases hT : (hasType f dst .Term && hasType f lhs .Term && hasType f rhs .Term &&
        ov.isNone) = true
    · rw [if_pos hT]
      have hd : f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true] at hT
        exact (hasType_iff f dst .Term).mp hT.1.1.1
      have hov : ov = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
        exact hT.2
      subst hov
      rw [hd] at lowered
      unfold_c2f continuation at lowered
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at lowered
      subst lowered
      obtain ⟨_, _, dsym, dfl, dexc⟩ := denote_opPair (o := OP_MUL_TERM) E wf ha hb bound
      exact sound_opRow runtime p s da db dsym dfl dexc (fun _ _ => rfl) (Or.inr ⟨rfl, rfl, rfl⟩)
    · rw [if_neg hT]
      simp [InstrSound, InstrSym.other]

theorem sound_CmpEq {dst lhs rhs : ssa.ValId}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.CmpEq dst lhs rhs)) syms)
    (lowered : instr f base entry (.CmpEq dst lhs rhs) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.CmpEq dst lhs rhs) syms).1 E syms
      (instrSym ar f (.CmpEq dst lhs rhs) syms).2 row := by
  obtain ⟨sa, sb, rfl, da, db⟩ := two_syms operands
  have ha := inArena sa (by simp)
  have hb := inArena sb (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f isI64 at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  by_cases hT : (hasType f lhs .I64 && hasType f rhs .I64 && hasType f dst .Bool) = true
  · rw [if_pos hT]
    simp only [Bool.and_eq_true] at hT
    rw [(hasType_iff f lhs .I64).mp hT.1.1, (hasType_iff f rhs .I64).mp hT.1.2,
      (hasType_iff f dst .Bool).mp hT.2] at lowered
    simp only [Bool.and_self, if_true, BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison,
      Option.map_some, Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true,
      if_false] at lowered
    subst lowered
    unfold pureDef
    obtain ⟨_, _, dsym⟩ := denote_opSingle (o := OP_EQ_I64) E wf ha (Or.inr hb)
    have nb : sb ≠ NONE := by omega
    simp only [nb, if_false] at dsym
    refine sound_total2 (o := OP_EQ_I64) runtime p s da db ?_ (fun _ _ => rfl)
      (fun _ _ => failsOp_total (by decide))
    rw [dsym]
    cases denote ar E sa <;> cases denote ar E sb <;> rfl
  · rw [if_neg hT]
    simp [InstrSound, InstrSym.other]

theorem sound_CmpLt {dst lhs rhs : ssa.ValId}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.CmpLt dst lhs rhs)) syms)
    (lowered : instr f base entry (.CmpLt dst lhs rhs) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.CmpLt dst lhs rhs) syms).1 E syms
      (instrSym ar f (.CmpLt dst lhs rhs) syms).2 row := by
  obtain ⟨sa, sb, rfl, da, db⟩ := two_syms operands
  have ha := inArena sa (by simp)
  have hb := inArena sb (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f isI64 at lowered
  unfold_c2f valueType at lowered
  unfold_c2f operation at lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  by_cases hT : (hasType f lhs .I64 && hasType f rhs .I64 && hasType f dst .Bool) = true
  · rw [if_pos hT]
    simp only [Bool.and_eq_true] at hT
    rw [(hasType_iff f lhs .I64).mp hT.1.1, (hasType_iff f rhs .I64).mp hT.1.2,
      (hasType_iff f dst .Bool).mp hT.2] at lowered
    simp only [Bool.and_self, if_true, BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison,
      Option.map_some, Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true,
      if_false] at lowered
    subst lowered
    unfold pureDef
    obtain ⟨_, _, dsym⟩ := denote_opSingle (o := OP_LT_I64) E wf ha (Or.inr hb)
    have nb : sb ≠ NONE := by omega
    simp only [nb, if_false] at dsym
    refine sound_total2 (o := OP_LT_I64) runtime p s da db ?_ (fun _ _ => rfl)
      (fun _ _ => failsOp_total (by decide))
    rw [dsym]
    cases denote ar E sa <;> cases denote ar E sb <;> rfl
  · rw [if_neg hT]
    simp [InstrSound, InstrSym.other]

theorem sound_tupleGet {dst src : ssa.ValId} {idx : Aeneas.Std.U32}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.TupleGet dst src idx)) syms)
    (lowered : instr f base entry (.TupleGet dst src idx) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.TupleGet dst src idx) syms).1 E syms
      (instrSym ar f (.TupleGet dst src idx) syms).2 row := by
  obtain ⟨sa, rfl, da⟩ := one_sym operands
  have ha := inArena sa (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f operation at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, Option.getD_some]
  split
  · unfold pureDef
    have pre : ar <+: (ar.intern (.int (idx.val : Int))).1 := intern_prefix ar _
    have wfi : (ar.intern (.int (idx.val : Int))).1.WF := intern_wf wf trivial
    have hi := intern_index ar (.int (idx.val : Int))
    have di : denote (ar.intern (.int (idx.val : Int))).1 E (ar.intern (.int (idx.val : Int))).2 =
        some (.int (idx.val : Int)) := by
      rw [denote.eq_def, intern_get]
    have ha' : sa < (ar.intern (.int (idx.val : Int))).1.length := by
      have := pre.length_le
      omega
    obtain ⟨_, _, dsym⟩ := denote_opSingle (o := OP_TUPLE_GET) E wfi ha' (Or.inr hi.1)
    have nb : (ar.intern (.int (idx.val : Int))).2 ≠ NONE := by omega
    rw [di, denote_prefix E pre _ ha] at dsym
    simp only [nb, if_false] at dsym
    refine sound_total1 (o := OP_TUPLE_GET) (vb := some (.int (idx.val : Int))) runtime p s da ?_ (fun va => ?_)
      (fun _ => failsOp_total (by decide))
    · rw [dsym]
      cases denote ar E sa <;> rfl
    · simp [opRow, OP_TUPLE_GET]
  · simp [InstrSound, InstrSym.other]

theorem sound_ConsHead {dst src : ssa.ValId}
    (wf : ar.WF) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.ConsHead dst src)) syms)
    (lowered : instr f base entry (.ConsHead dst src) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConsHead dst src) syms).1 E syms
      (instrSym ar f (.ConsHead dst src) syms).2 row := by
  obtain ⟨sa, rfl, da⟩ := one_sym operands
  have ha := inArena sa (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f operation at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, Option.getD_some]
  split
  · unfold pureDef
    obtain ⟨_, _, dsym⟩ := denote_opSingle (o := OP_CONS_HEAD) E wf ha (Or.inl rfl)
    simp only [if_true] at dsym
    refine sound_total1 (o := OP_CONS_HEAD) (vb := none) runtime p s da ?_ (fun va => rfl)
      (fun _ => failsOp_total (by decide))
    rw [dsym]
    cases denote ar E sa <;> rfl
  · simp [InstrSound, InstrSym.other]

theorem sound_ConsTail {dst src : ssa.ValId}
    (wf : ar.WF) (inArena : ∀ a ∈ syms, a < ar.length)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands (.ConsTail dst src)) syms)
    (lowered : instr f base entry (.ConsTail dst src) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.ConsTail dst src) syms).1 E syms
      (instrSym ar f (.ConsTail dst src) syms).2 row := by
  obtain ⟨sa, rfl, da⟩ := one_sym operands
  have ha := inArena sa (by simp)
  unfold instr at lowered
  dsimp only at lowered
  unfold_c2f operation at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  simp only [instrSym, arg, List.getElem?_cons_zero, Option.getD_some]
  split
  · unfold pureDef
    obtain ⟨_, _, dsym⟩ := denote_opSingle (o := OP_CONS_TAIL) E wf ha (Or.inl rfl)
    simp only [if_true] at dsym
    refine sound_total1 (o := OP_CONS_TAIL) (vb := none) runtime p s da ?_ (fun va => rfl)
      (fun _ => failsOp_total (by decide))
    rw [dsym]
    cases denote ar E sa <;> rfl
  · simp [InstrSound, InstrSym.other]

theorem sound_line {n : Aeneas.Std.U32}
    (lowered : instr f base entry (.Line n) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.Line n) syms).1 E syms
      (instrSym ar f (.Line n) syms).2 row := by
  unfold instr at lowered
  dsimp only at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  refine ⟨[], s.process, fun s' hp => ?_⟩
  rw [← hp]
  rfl

theorem sound_redsCheck {n : Aeneas.Std.U32}
    (lowered : instr f base entry (.RedsCheck n) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.RedsCheck n) syms).1 E syms
      (instrSym ar f (.RedsCheck n) syms).2 row := by
  unfold instr at lowered
  dsimp only at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  refine ⟨(s.charge runtime n.val).1, (s.charge runtime n.val).2.process, fun s' hp => ?_⟩
  rcases s with ⟨f₀, st₀, pr₀⟩
  rcases s' with ⟨f₁, st₁, pr₁⟩
  simp only at hp
  subst hp
  rfl

theorem sound_heapCheck {n : Aeneas.Std.U32}
    (lowered : instr f base entry (.HeapCheck n) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.HeapCheck n) syms).1 E syms
      (instrSym ar f (.HeapCheck n) syms).2 row := by
  unfold instr at lowered
  dsimp only at lowered
  simp only [Option.some.injEq] at lowered
  subst lowered
  refine ⟨[.evGcSafepoint n.val], s.process, fun s' hp => ?_⟩
  rw [← hp]
  rfl

theorem sound_callDirect {dsts id args exc}
    (operands : ArgsDenote ar E entry s.frame.regs
      (instrOperands (.CallDirect dsts id args exc)) syms)
    (lowered : instr f base entry (.CallDirect dsts id args exc) link = some row) :
    InstrSound runtime p s f base entry (instrSym ar f (.CallDirect dsts id args exc) syms).1 E
      syms (instrSym ar f (.CallDirect dsts id args exc) syms).2 row := by
  cases exc with
  | some _ => simp [instr] at lowered
  | none =>
    unfold instr at lowered
    dsimp only at lowered
    simp only [instrSym, Option.isSome_none, Bool.false_or]
    split
    · simp [InstrSound, InstrSym.other]
    · unfold InstrSound
      dsimp only
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp lowered
      refine ⟨args.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry), ?_,
        mapM_read_of_argsDenote operands⟩
      suffices hc : callArgs t = some (args.val.map
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry),
          .keepMany ((dsts.val.map fun d => (d, NONE)).map (fun d => slot entry d.1))) by
        simp only [effectArgs, hc]
        cases t <;> first | rfl | cases hc
      have shape := BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
        (Rel := fun _ _ _ _ => True) ht ht
        (fun cid fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
        (fun _ _ _ => rfl)
      have modes : (dsts.val.map fun d => (d, NONE)).map (fun d => slot entry d.1) =
          dsts.val.map (slot entry) := by
        simp [List.map_map, Function.comp_def]
      rw [modes]
      rcases shape with ⟨sp, tp, reps, hs, _, _⟩ | ⟨m, n, hs, _⟩
      · rw [hs]
        cases reps <;> rfl
      · rw [hs]
        rfl

end Cases

/-- **Group 1 (instructions).** Soundness of `instr_sym` against the `CoreToFullSsa` row of
the same instruction, at any state whose operand registers the operand symbols denote.

`bound : ar.length < NONE` is guaranteed by the Rust arena's `MAX_NODES` check (overflow
is reported as uncovered); the bridge lemma to the extracted `ssa_sym` must derive it from
that check (rule R3). A `.unsupported` result says nothing (`True`): soundness relies on
the Rust validators rejecting or falling back on every unsupported instruction. -/
theorem instrSym_sound (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {row : Block} {ar : Arena} {E : Env} {syms : List Nat}
    (wf : ar.WF) (bound : ar.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (lowered : instr f base entry ins link = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) syms)
    (literals : E.literal = link.literal) :
    InstrSound runtime p s f base entry (instrSym ar f ins syms).1 E syms
      (instrSym ar f ins syms).2 row := by
  cases ins
  case ConstSmall => exact sound_constSmall runtime p s lowered
  case ConstAtom => exact sound_constAtom runtime p s lowered
  case ConstNil => exact sound_constNil runtime p s lowered
  case ConstFloatBits => exact sound_constFloatBits runtime p s lowered
  case ConstLiteral => exact sound_constLiteral runtime p s literals lowered
  case Add => exact sound_Add runtime p s wf bound inArena operands lowered
  case Sub => exact sound_Sub runtime p s wf bound inArena operands lowered
  case Mul => exact sound_Mul runtime p s wf bound inArena operands lowered
  case CmpEq => exact sound_CmpEq runtime p s wf bound inArena operands lowered
  case CmpLt => exact sound_CmpLt runtime p s wf bound inArena operands lowered
  case TupleGet => exact sound_tupleGet runtime p s wf bound inArena operands lowered
  case ConsHead => exact sound_ConsHead runtime p s wf inArena operands lowered
  case ConsTail => exact sound_ConsTail runtime p s wf inArena operands lowered
  case Line => exact sound_line runtime p s lowered
  case RedsCheck => exact sound_redsCheck runtime p s lowered
  case HeapCheck => exact sound_heapCheck runtime p s lowered
  case CallDirect => exact sound_callDirect runtime p s operands lowered
  all_goals simp [instrSym, InstrSound, InstrSym.other]

end BeamcProofs.SsaSym
