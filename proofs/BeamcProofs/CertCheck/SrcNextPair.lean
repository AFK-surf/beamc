import BeamcProofs.CertCheck.CutInv
import BeamcProofs.RouteB.Checker.SrcSilent

/-!
# The src walk comes to the next barrier (EVENT-STEP's src side; LV)

At a sync point the src walk of a path has consumed the pairs recorded so far. If the path's whole
src walk consumes more, the walk runs silently (`Sil`) from there to a row, or a `TailCallBif`
terminator, that consumes the next pair (`next_pair`): the walk is deterministic, so what follows the
sync point is the rest of the accepted walk, and every row and edge of it before that pairing consumes
none (`SrcRowPair`, `SrcEdgePair`).

`RowFr` / `TermFr`: a row and a terminator only grow the arena, so every arena of the walk is a prefix
of its last one, whose bounds (`ArOK`) they all have.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Cut.Word (ArOK Sil EdgeTerm FinUnder)
open BeamcProofs.SsaSym (NONE)
open BeamcProofs.SsaSym.Ext (absArena ext_prefix src_row_pair src_row_taken_ne_next src_row_not_left
  src_taken_keep src_term_edge src_term_pair)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)

/-- The rest of a deterministic loop from a state it reached. -/
theorem rtg_to_last {α β : Type} {body : α → Result (ControlFlow α β)} {a b c : α}
    (h1 : Relation.ReflTransGen (ContStep body) a b) (h2 : Relation.ReflTransGen (ContStep body) a c)
    {y : β} (last : body c = ok (done y)) : Relation.ReflTransGen (ContStep body) b c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hs _ ih =>
    apply ih
    rcases Relation.ReflTransGen.cases_head h2 with e | ⟨d', h', r'⟩
    · subst e
      have e := (show body _ = _ from hs).symm.trans last
      simp at e
    · have e := (show body _ = _ from hs).symm.trans h'
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at e
      rw [e]; exact r'

/-- A smaller arena of the walk has the last one's bounds. -/
theorem arOK_down {a e : BeamcCore.Opt.ssa_sym.sym.Arena} (g : Fr a e) (h : ArOK e) : ArOK a := by
  obtain ⟨nov, bd, fu⟩ := h
  have pre := g.2 nov (by omega)
  refine ⟨?_, by have := pre.length_le; omega, FinUnder.of_prefix (ext_prefix pre) fu⟩
  cases ha : a.overflow
  · rfl
  · rw [g.1 ha] at nov; cases nov

/-- A src row only grows the arena. -/
def RowFr (f : BeamcCore.Opt.ssa.SsaFunction) (px : certfmt.PathExt) : Prop :=
  ∀ ar ps b k takes w r ar' ps' w', certcheck_mach.path_check.src_row ar f px ps b k takes w =
    ok (r, ar', ps', w') → Fr ar ar'

/-- A src terminator only grows the arena. -/
def TermFr (f : BeamcCore.Opt.ssa.SsaFunction) (px : certfmt.PathExt) : Prop :=
  ∀ ar ps b arm w o ar' ps' w', certcheck_mach.path_check.src_term ar f px ps b arm w =
    ok (o, ar', ps', w') → Fr ar ar'

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : certfmt.PathExt}

theorem rows_fr (gR : RowFr f px) {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y) : Fr x.1 y.1 := by
  induction ch with
  | refl => exact Fr.refl _
  | @tail u v _ hs ih =>
    obtain ⟨ar, ps, w, k, left⟩ := u
    obtain ⟨-, -, _, _, _, _, _, _, _, _, -, hrow, -, -, -, rfl⟩ := blk_cont hs
    exact ih.trans (gR _ _ _ _ _ _ _ _ _ _ hrow)

/-- The row index stays within the block. -/
theorem rows_k_le {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y) (h : x.2.2.2.1.val ≤ n.val) :
    y.2.2.2.1.val ≤ n.val := by
  induction ch with
  | refl => exact h
  | @tail u v _ hs ih =>
    obtain ⟨ar, ps, w, k, left⟩ := u
    obtain ⟨hk, -, _, _, _, _, _, _, _, k1, -, -, -, -, hk1, rfl⟩ := blk_cont hs
    have := UScalar.add_equiv k 1#usize
    rw [hk1] at this; simp at this
    have h2 := this.2.1
    have hk' : k.val < n.val := hk
    simp only
    omega

/-- The row loop is done at the block's end or once a row left. -/
theorem blk_stop {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {ar ps w k left}
    (h : n ≤ k ∨ left ≠ none) :
    blkBody f px b fr n (ar, ps, w, k, left) = ok (done (ar, ps, w, left)) := by
  unfold blkBody certcheck_mach.path_check.src_block_loop.body
  dsimp only
  by_cases hk : k < n
  · rw [if_pos hk]
    rcases h with h | h
    · exact absurd hk (by scalar_tac)
    · cases left with
      | none => exact absurd rfl h
      | some o => simp [core.option.Option.is_none]
  · rw [if_neg hk]

/-- **The rows of a block from a row on**: a row that consumes a pair is met silently; or the block's
end is, with no pair consumed; or the taken failure row is. -/
theorem rows_to_pair {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (lt : b.val < f.blocks.val.length)
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y) (gR : RowFr f px) (fin : ArOK y.1)
    (nb : ∀ e, y.2.2.2.2 ≠ some (.Bad e)) (hx : x.2.2.2.2 = none) :
    (∃ z z' : BState, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x z ∧
        ContStep (blkBody f px b fr n) z z' ∧ z.2.2.2.2 = none ∧ z'.2.2.2.2 = none ∧
        Sil f px b.val x.2.2.2.1.val (x.1, x.2.1, x.2.2.1) b.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) ∧
        z.2.1.next_pair = x.2.1.next_pair ∧ z'.2.1.next_pair.val = z.2.1.next_pair.val + 1) ∨
    (y.2.2.2.2 = none ∧ y.2.1.next_pair = x.2.1.next_pair ∧
      Sil f px b.val x.2.2.2.1.val (x.1, x.2.1, x.2.2.1) b.val y.2.2.2.1.val (y.1, y.2.1, y.2.2.1)) ∨
    ∃ (z : BState) (t : Std.U32) (a : alloc.vec.Vec Std.U32) (ps1 : certcheck_mach.path_check.P)
      (st1 : Std.U32), y.2.2.2.2 = some (.Edge t a) ∧ y.2.1 = { ps1 with step := st1 } ∧
      y.2.1.next_pair = x.2.1.next_pair ∧
      certcheck_mach.path_check.src_row z.1 f px z.2.1 b z.2.2.2.1 true z.2.2.1 =
        ok (.Left t a, y.1, ps1, y.2.2.1) ∧
      Sil f px b.val x.2.2.2.1.val (x.1, x.2.1, x.2.2.1) b.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr (.inl ⟨hx, rfl, .refl _ _ _⟩)
  | @head x c hs rest ih =>
    obtain ⟨ar, ps, w, k, left⟩ := x
    have hs0 := hs
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, hst, hk1, rfl⟩ := blk_cont hs
    simp only at hx
    subst hx
    have hk1v : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [hk1] at this; simp at this; simpa using this.2.1
    have stop : left1 ≠ none → y = (ar1, { ps1 with step := st1 }, w1, k1, left1) := by
      intro ne
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨d, h2, -⟩
      · exact e.symm
      · exact absurd (blk_cont h2).2.1 ne
    cases r with
    | Next =>
      cases takes with
      | true => exact absurd hrow src_row_taken_ne_next
      | false =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        rcases src_row_pair hrow with np | np
        · have ok1 : ArOK ar1 := arOK_down (rows_fr gR rest) fin
          have step : ∀ {k' : Nat} {st' : BeamcProofs.RouteB.Cut.Word.SSt},
              Sil f px b.val k1.val (ar1, { ps1 with step := st1 }, w1) b.val k' st' →
              Sil f px b.val k.val (ar, ps, w) b.val k' st' := fun h =>
            .row b k st1 lt hrow np ok1 (hk1v ▸ h)
          rcases ih rfl with ⟨z, z', c1, c2, l1, l2, hsil, e1, e2⟩ | ⟨l, e, hsil⟩ |
              ⟨z, t, a, p1, s1, e1, e2, e3, e4, hsil⟩
          · exact .inl ⟨z, z', .head hs0 c1, c2, l1, l2, step hsil, e1.trans np, e2⟩
          · exact .inr (.inl ⟨l, e.trans np, step hsil⟩)
          · exact .inr (.inr ⟨z, t, a, p1, s1, e1, e2, e3.trans np, e4, step hsil⟩)
        · exact .inl ⟨_, _, .refl, hs0, rfl, rfl, .refl _ _ _, rfl, np⟩
    | Left t a =>
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        have e := stop (by simp)
        subst e
        exact .inr (.inr ⟨(ar, ps, w, k, none), t, a, ps1, st1, rfl, rfl, src_taken_keep hrow, hrow,
          .refl _ _ _⟩)
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      have e := stop (by simp)
      subst e
      exact absurd rfl (nb _)

/-! ## Blocks -/

/-- A block goes on to the next one only along an edge, and not from a self tail call. -/
theorem src_block_more {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pc : opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {bi : Std.Usize} {w w' : Std.U64}
    {o : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w')) :
    ∃ t a, o = .Edge t a := by
  unfold certcheck_mach.path_check.src_block at h
  repeat' (first
    | (rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨x, -, h⟩ := h)
    | (split at h)
    | (dsimp only at h))
  all_goals first
    | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h; done)
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       exact ⟨_, _, e.1.1.symm⟩)

/-- The terminator a block goes on from: not a self tail call. -/
theorem src_block_term {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pc : opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {bi : Std.Usize} {w w' : Std.U64}
    {o : certcheck_mach.path_check.SrcOut} {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps1 : certcheck_mach.path_check.P} {w1 : Std.U64} {b : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {arm fr : Std.U32} (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w'))
    (hbi : (pc.f_blocks.val[bi.val]?).map (·.val) = some b.val) (hsb : f.blocks.val[b.val]? = some sb)
    (harm : pc.f_arms.val[bi.val]? = some arm) (hfr : opt_verify.cut.failure_row sb arm = ok fr)
    (hl : certcheck_mach.path_check.src_block_loop ar f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types px ps w b fr (alloc.vec.Vec.len sb.instrs) 0#usize none =
      ok (ar1, ps1, w1, none)) : ∀ args, sb.term ≠ .TailCallDirect f.id args := by
  intro args hterm
  unfold certcheck_mach.path_check.src_block at h
  peel_bind h as i with hi
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
  peel_bind h as b' with hb'
  have hbv := BeamcProofs.SsaSym.Ext.cast_usize_val hb'
  have ebb : b' = b := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hlt] at hbi
    simp only [Option.map_some, Option.some.injEq] at hbi
    rw [hbv]; exact hbi
  subst ebb
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; exact absurd h.1.2 (by simp)
  peel_bind h as arm' with harm'
  obtain ⟨harml, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
  peel_bind h as sb' with hsb'
  obtain ⟨hsbl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
  have es : f.blocks.val[b'.val] = sb := by
    rw [List.getElem?_eq_getElem hsbl] at hsb; exact Option.some.inj hsb
  have ea : pc.f_arms.val[bi.val] = arm := by
    rw [List.getElem?_eq_getElem harml] at harm; exact Option.some.inj harm
  rw [es, ea] at h
  peel_bind h as fr' with hfr'
  rw [hfr] at hfr'
  cases Result.ok_injective hfr'
  peel_bind h as nfail with hnf
  peel_bind h as ⟨ar1', ps1', w1', left⟩ with hloop
  have el := Result.ok_injective (hl.symm.trans hloop)
  simp only [Prod.mk.injEq] at el
  obtain ⟨rfl, rfl, rfl, rfl⟩ := el
  change (Std.bind _ _) = _ at h
  peel_bind h as byt with hbyt
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar2, ps2, w2, res⟩ with hmid
  change (Std.bind _ _) = _ at h
  peel_bind h as lastOnly with hlo
  simp only [core.option.Option.is_none, if_true, Result.ok.injEq] at hbyt
  subst hbyt
  change (ite _ _ _) = _ at hmid
  rw [ite_eq_iff] at hmid
  rcases hmid with ⟨-, hmid⟩ | ⟨hge, hmid⟩
  · ok_inj hmid
    obtain ⟨-, -, -, rfl⟩ := hmid
    change ok _ = _ at h
    ok_inj h
    exact absurd h.1.2 (by simp)
  have hlast : lastOnly = true := by
    have hc : decide (arm ≥ nfail) = true := by
      simp only [decide_eq_true_eq]
      have : ¬ arm < nfail := hge
      scalar_tac
    rw [if_pos hc] at hlo
    unfold certcheck_mach.path_check.ends_in_self_tail at hlo
    peel_bind hlo as sb2 with hsb2
    obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb2
    rw [es, hterm] at hlo
    simpa using (Result.ok_injective hlo).symm
  subst hlast
  obtain ⟨t, a, rfl⟩ : ∃ t a, res = .Edge t a := by
    cases res with
    | Edge t a => exact ⟨t, a, rfl⟩
    | _ => (change ok _ = _ at h; ok_inj h; exact absurd h.1.2 (by simp))
  change (Std.bind _ _) = _ at h
  peel_bind h as i2 with hi2
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hf, -⟩
    · ok_inj h; exact absurd h.1.2 (by simp)
    · exact absurd rfl hf
  · ok_inj h; exact absurd h.1.2 (by simp)

end BeamcProofs.CertCheck.CutWalk
