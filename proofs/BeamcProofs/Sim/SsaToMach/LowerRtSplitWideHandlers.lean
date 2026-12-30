/-
L1 Ext port: **the split and the padded function have the same handler blocks** (`HandlerSame`).

A handler block is recognised by its first row after the leading runtime checks (`handlerAt`).
A split site never starts a handler: the chunk's first row and the wide row are map / record
primitives, and the padding rows are heap checks.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideExtCongr
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChains

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Handlers

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open Outer Pad Rows3 Check ExtCongr

/-- The kind of a block's first row after its runtime checks: a landing, no landing, or none. -/
def headKind (l : List ssa.SsaInstr) : Option (Option BeamcProofs.Spec.FullMachine.HandlerKind) :=
  match afterReductionHeader l with
  | .Prim _ .CatchValue _ none :: _ => some (some .catchHandler)
  | .Prim _ .GetException _ none :: _ => some (some .tryHandler)
  | [] => none
  | _ => some none

theorem headKind_none_iff (l : List ssa.SsaInstr) : headKind l = none ↔ afterReductionHeader l = [] := by
  unfold headKind
  split <;> simp_all

/-- `handlerAt` through `headKind`. -/
def handlerOf (f : ssa.SsaFunction) (e : ssa.BlockId) : Option BeamcProofs.Spec.FullMachine.HandlerKind :=
  match f.blocks.val[e.val]? with
  | none => none
  | some row =>
    match headKind row.instrs.val with
    | some k => k
    | none =>
      match row.term with
      | .Jump dst _ =>
        match f.blocks.val[dst.val]? with
        | none => none
        | some landing =>
          match headKind landing.instrs.val with
          | some (some .tryHandler) => some .tryHandler
          | _ => none
      | _ => none

theorem handlerAt_eq (f : ssa.SsaFunction) (e : ssa.BlockId) : handlerAt f e = handlerOf f e := by
  unfold handlerAt handlerOf
  cases f.blocks.val[e.val]? with
  | none => rfl
  | some row =>
    simp only [Option.bind_eq_bind, Option.bind_some, headKind]
    generalize afterReductionHeader row.instrs.val = L
    cases L with
    | nil =>
      dsimp only
      cases row.term <;> try rfl
      rename_i dst _
      dsimp only
      cases hl : f.blocks.val[dst.val]? with
      | none => simp only [hl, Option.bind_none]
      | some landing =>
        simp only [hl, Option.bind_some]
        generalize afterReductionHeader landing.instrs.val = M
        cases M with
        | nil => rfl
        | cons y ys =>
          cases y <;> try rfl
          rename_i d op a fl
          cases op <;> cases fl <;> rfl
    | cons x xs =>
      cases x <;> try rfl
      rename_i d op a fl
      cases op <;> cases fl <;> rfl

theorem afterReductionHeader_append (l m : List ssa.SsaInstr) :
    afterReductionHeader (l ++ m) =
      if afterReductionHeader l = [] then afterReductionHeader m else afterReductionHeader l ++ m := by
  unfold afterReductionHeader
  rw [List.dropWhile_append]
  simp [List.isEmpty_iff]

theorem headKind_append (l m : List ssa.SsaInstr) :
    headKind (l ++ m) = if headKind l = none then headKind m else headKind l := by
  have e := afterReductionHeader_append l m
  by_cases h : afterReductionHeader l = []
  · rw [if_pos ((headKind_none_iff l).mpr h)]
    unfold headKind
    rw [e, if_pos h]
  · rw [if_neg (fun h' => h ((headKind_none_iff l).mp h'))]
    unfold headKind
    rw [e, if_neg h]
    cases hl : afterReductionHeader l with
    | nil => exact absurd hl h
    | cons x xs =>
      simp only [List.cons_append]
      split <;> split <;> simp_all

/-- A row that starts no handler: a primitive that is neither a landing nor a check. -/
def Plain (r : ssa.SsaInstr) : Prop :=
  ∃ rd op ra fl, r = .Prim rd op ra fl ∧ op ≠ .CatchValue ∧ op ≠ .GetException

theorem headKind_plain {r : ssa.SsaInstr} (h : Plain r) (rest : List ssa.SsaInstr) :
    headKind (r :: rest) = some none := by
  obtain ⟨rd, op, ra, fl, rfl, h1, h2⟩ := h
  unfold headKind afterReductionHeader
  simp only [List.dropWhile_cons, isRuntimeCheck, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp_all <;> cases fl <;> simp_all

theorem map_put_kind_op {op : ssa.PrimOp} {kind : U8} (h : lower_rt.map_put_kind op = ok kind)
    (nz : kind.val ≠ 0) : op ≠ .CatchValue ∧ op ≠ .GetException := by
  constructor <;> intro e <;> subst e <;> simp [lower_rt.map_put_kind] at h <;> subst h <;> simp at nz

/-- **A split site's chunk starts with a plain row, and its wide row is plain.** -/
theorem site_plain {i : ssa.SsaInstr} {chunk : Slice ssa.SsaInstr} {n0 : Usize} {types : Slice ssa.ValType}
    (h : lower_rt.split_chunks_ok i chunk n0 types = ok true) :
    Plain i ∧ ∃ r rest, chunk.val = r :: rest ∧ Plain r := by
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := split_chunks_ok_cases h
  rcases kinds with ⟨kind, hk, nz, ok⟩ | ⟨size, idxs, inplace, rfl, ok⟩ | ⟨rfl, ok⟩
  · obtain ⟨n1, n2⟩ := map_put_kind_op hk nz
    obtain ⟨_, _, _, pos, ⟨P, _, _, rows⟩, _⟩ := map_put_chain_ok_spec hk nz ok
    obtain ⟨⟨rd, ra, e0, _⟩, _⟩ := rows 0 pos
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos pos)
    have ex : x = chunk.val[0] := by
      have := congrArg (fun l : List ssa.SsaInstr => l[0]?) hx
      simp only [List.getElem?_eq_getElem pos, List.getElem?_cons_zero, Option.some.injEq] at this
      exact this.symm
    refine ⟨⟨_, _, _, _, rfl, n1, n2⟩, x, xs, hx, ⟨rd, op, ra, fail, ex.trans e0, n1, n2⟩⟩
  · obtain ⟨_, _, _, pos, ⟨P, _, _, rows⟩, _⟩ := update_record_chain_ok_spec ok
    obtain ⟨rd, ri, inpl, ra, e0, _⟩ := rows 0 pos
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos pos)
    have ex : x = chunk.val[0] := by
      have := congrArg (fun l : List ssa.SsaInstr => l[0]?) hx
      simp only [List.getElem?_eq_getElem pos, List.getElem?_cons_zero, Option.some.injEq] at this
      exact this.symm
    refine ⟨⟨_, _, _, _, rfl, by simp, by simp⟩, x, xs, hx, ⟨rd, _, ra, fail, ex.trans e0, by simp, by simp⟩⟩
  · obtain ⟨odd, _, _, Q, _, leads, hL, row, _⟩ := map_get_chunks_ok_spec ok
    have pos : 0 < chunk.val.length := by omega
    have r0 : ∃ rd ra, chunk.val[0] = .Prim rd .MapGetElements ra fail := by
      by_cases z : chunk.val.length / 2 = 0
      · obtain ⟨rd, ra, e, _⟩ := row
        refine ⟨rd, ra, ?_⟩
        have : (chunk.val[chunk.val.length / 2]'hL) = chunk.val[0] := by simp only [z]
        rw [← this]; exact e
      · obtain ⟨_, _, ⟨rd, ra, e, _⟩, _⟩ := (leads 0 (by omega)).1
        exact ⟨rd, ra, e⟩
    obtain ⟨rd, ra, e0⟩ := r0
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos pos)
    have ex : x = chunk.val[0] := by
      have := congrArg (fun l : List ssa.SsaInstr => l[0]?) hx
      simp only [List.getElem?_eq_getElem pos, List.getElem?_cons_zero, Option.some.injEq] at this
      exact this.symm
    refine ⟨⟨_, _, _, _, rfl, by simp, by simp⟩, x, xs, hx, ⟨rd, _, ra, fail, ex.trans e0, by simp, by simp⟩⟩

theorem headKind_padOf {i : ssa.SsaInstr} (h : Plain i) (n : Nat) :
    headKind (padOf i n) = some none := by
  unfold padOf
  have hcs : ∀ a ∈ List.replicate (wideAt i n) hc, isRuntimeCheck a = true := by
    intro a m
    rw [List.eq_of_mem_replicate m]
    rfl
  unfold headKind afterReductionHeader
  rw [List.append_assoc, List.dropWhile_append_of_pos hcs]
  obtain ⟨rd, op, ra, fl, rfl, h1, h2⟩ := h
  simp only [List.singleton_append, List.dropWhile_cons, isRuntimeCheck, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp_all <;> cases fl <;> simp_all

/-- **The split rows and the padded rows have the same head kind.** -/
theorem Tri.headKind_eq {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : headKind new = headKind pad := by
  induction r with
  | nil => rfl
  | keep i _ ih =>
    rw [headKind_append, headKind_append, ih]
  | split i chunk types n0 _ _ _ _ ok ih =>
    rw [headKind_append, headKind_append, ih]
    obtain ⟨pi, r, rest, hc, pr⟩ := site_plain ok
    have hc' : chunk.val = r :: rest := by simpa using hc
    split
    · rw [headKind_padOf pi]
      show headKind chunk.val = _
      rw [hc', headKind_plain pr]
    · rfl

theorem headKind_def (l : List ssa.SsaInstr) : headKind l =
    (match afterReductionHeader l with
      | .Prim _ .CatchValue _ none :: _ => some (some .catchHandler)
      | .Prim _ .GetException _ none :: _ => some (some .tryHandler)
      | [] => none
      | _ => some none) := rfl

/-- Two functions whose blocks agree on head kind and terminator have the same handlers. -/
theorem handlerSame_of_rows {g u : ssa.SsaFunction}
    (rows : ∀ b : Nat, (u.blocks.val[b]?).map (fun r : ssa.SsaBlock => (headKind r.instrs.val, r.term)) =
      (g.blocks.val[b]?).map (fun r : ssa.SsaBlock => (headKind r.instrs.val, r.term))) :
    HandlerSame g u := by
  intro e
  rw [handlerAt_eq, handlerAt_eq]
  unfold handlerOf
  have re := rows e.val
  cases hg : g.blocks.val[e.val]? with
  | none =>
    rw [hg] at re
    cases hu : u.blocks.val[e.val]? with
    | none => rfl
    | some _ => rw [hu] at re; cases re
  | some rg =>
    rw [hg] at re
    cases hu : u.blocks.val[e.val]? with
    | none => rw [hu] at re; cases re
    | some ru =>
      rw [hu] at re
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at re
      obtain ⟨hk, ht⟩ := re
      dsimp only
      rw [hk, ht]
      cases headKind rg.instrs.val with
      | some k => rfl
      | none =>
        dsimp only
        cases rg.term <;> try rfl
        rename_i dst _
        have rd := rows dst.val
        cases hgd : g.blocks.val[dst.val]? with
        | none =>
          rw [hgd] at rd
          cases hud : u.blocks.val[dst.val]? with
          | none => simp only [hgd, hud]
          | some _ => rw [hud] at rd; cases rd
        | some lg =>
          rw [hgd] at rd
          cases hud : u.blocks.val[dst.val]? with
          | none => rw [hud] at rd; cases rd
          | some lu =>
            rw [hud] at rd
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at rd
            simp only [hgd, hud, rd.1]


/-- **`g` and `u` have the same handler blocks.** -/
theorem handler_same {p : ssa.SsaProgram} {slot : Usize} {f g u : ssa.SsaFunction}
    (s : ProgramLevel.Setup p slot f g u) : HandlerSame g u := by
  have rows : ∀ b : Nat, (u.blocks.val[b]?).map (fun r : ssa.SsaBlock => (headKind r.instrs.val, r.term)) =
      (g.blocks.val[b]?).map (fun r : ssa.SsaBlock => (headKind r.instrs.val, r.term)) := by
    intro b
    by_cases hb : b < f.blocks.val.length
    · have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
      have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
      rw [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hu]
      obtain ⟨-, ⟨-, -, ht⟩, -⟩ := s.blocks b hb hg hu
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨(Tri.headKind_eq (s.tri hb hg hu)).symm, ht⟩
    · rw [List.getElem?_eq_none (by rw [s.ulen, s.glen]; omega),
        List.getElem?_eq_none (by rw [s.glen]; omega)]
  exact handlerSame_of_rows rows

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Handlers
