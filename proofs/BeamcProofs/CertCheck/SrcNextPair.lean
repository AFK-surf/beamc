import BeamcProofs.CertCheck.CutInv
import BeamcProofs.RouteB.Checker.SrcSilent
import BeamcProofs.RouteB.Checker.SrcFrame
import BeamcProofs.SsaSym.SrcReject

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
  src_taken_keep src_taken_cursors src_term_edge src_term_pair)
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
def RowFr (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) : Prop :=
  ∀ ar ps b k takes w r ar' ps' w', certcheck_mach.path_check.src_row ar f px ps b k takes w =
    ok (r, ar', ps', w') → Fr ar ar'

/-- A src terminator only grows the arena. -/
def TermFr (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) : Prop :=
  ∀ ar ps b arm w o ar' ps' w', certcheck_mach.path_check.src_term ar f px ps b arm w =
    ok (o, ar', ps', w') → Fr ar ar'

theorem rowFr (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) : RowFr f px :=
  fun _ _ _ _ _ _ _ _ _ _ h => BeamcProofs.RouteB.Checker.SrcFrame.gt_src_row _ h

theorem termFr (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) : TermFr f px :=
  fun _ _ _ _ _ _ _ _ _ h => BeamcProofs.RouteB.Checker.SrcFrame.gt_src_term _ h

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}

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
end is, with no pair consumed; or the taken failure row is, which consumes a pair only when it is a `CallBif`
decided raised. -/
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
      (st1 : Std.U32), Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x z ∧
      ContStep (blkBody f px b fr n) z y ∧ z.2.2.2.2 = none ∧ z.2.1.next_pair = x.2.1.next_pair ∧
      y.2.2.2.2 = some (.Edge t a) ∧ y.2.1 = { ps1 with step := st1 } ∧
      (y.2.1.next_pair = x.2.1.next_pair ∨ y.2.1.next_pair.val = x.2.1.next_pair.val + 1) ∧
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
        rcases (src_row_pair hrow).2 with ⟨np, -⟩ | ⟨np, -⟩
        · have ok1 : ArOK ar1 := arOK_down (rows_fr gR rest) fin
          have step : ∀ {k' : Nat} {st' : BeamcProofs.RouteB.Cut.Word.SSt},
              Sil f px b.val k1.val (ar1, { ps1 with step := st1 }, w1) b.val k' st' →
              Sil f px b.val k.val (ar, ps, w) b.val k' st' := fun h =>
            .row b k st1 lt hrow np ok1 (hk1v ▸ h)
          rcases ih rfl with ⟨z, z', c1, c2, l1, l2, hsil, e1, e2⟩ | ⟨l, e, hsil⟩ |
              ⟨z, t, a, p1, s1, c1, c2, l, hz, e1, e2, e3, e4, hsil⟩
          · exact .inl ⟨z, z', .head hs0 c1, c2, l1, l2, step hsil, e1.trans np, e2⟩
          · exact .inr (.inl ⟨l, e.trans np, step hsil⟩)
          · refine .inr (.inr ⟨z, t, a, p1, s1, .head hs0 c1, c2, l, hz.trans np, e1, e2,
              e3.imp (fun h => h.trans np) (fun h => ?_), e4, step hsil⟩)
            have np' : ps1.next_pair = ps.next_pair := np
            simp only at h ⊢
            rw [← np']; exact h
        · exact .inl ⟨_, _, .refl, hs0, rfl, rfl, .refl _ _ _, rfl, np⟩
    | Left t a =>
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        have e := stop (by simp)
        subst e
        exact .inr (.inr ⟨(ar, ps, w, k, none), t, a, ps1, st1, .refl, hs0, rfl, rfl, rfl, rfl,
          (src_taken_keep hrow).imp (fun h => (Prod.mk.inj h).1) (fun h => h.1), hrow,
          .refl _ _ _⟩)
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      have e := stop (by simp)
      subst e
      exact absurd rfl (nb _)

/-! ## Blocks -/

/-- A block goes on to the next one only along an edge, and not from a self tail call. -/
theorem src_block_more {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps ps' : certcheck_mach.path_check.P} {bi : Std.Usize} {w w' : Std.U64}
    {o : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w')) :
    ∃ t a, o = .Edge t a := by
  have key : BeamcProofs.SsaSym.Ext.Res (certcheck_mach.path_check.src_block ar f px pc ps bi w)
      (fun x => x.1.2 = true → ∃ t a, x.1.1 = .Edge t a) := by
    unfold certcheck_mach.path_check.src_block
    repeat' (first
      | (with_reducible refine BeamcProofs.SsaSym.Ext.res_ok ?_
         dsimp only
         intro hm
         first
           | (cases hm; done)
           | exact ⟨_, _, rfl⟩
           | exact ⟨_, _, by assumption⟩)
      | (with_reducible refine BeamcProofs.SsaSym.Ext.res_ite (fun _ => ?_) (fun _ => ?_))
      | (with_reducible refine BeamcProofs.SsaSym.Ext.res_uncurry (fun _ _ => ?_))
      | (with_reducible refine BeamcProofs.SsaSym.Ext.res_bind (fun _ _ => ?_))
      | split
      | dsimp only)
  exact key _ h rfl

/-- The terminator a block goes on from: not a self tail call. -/
theorem src_block_term {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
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
  have hbyt' : ok (decide (arm ≥ nfail)) = ok byt := hbyt
  rw [← Result.ok_injective hbyt'] at hlo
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

/-! ## The walk -/

/-- A loop's trace gives its result. -/
theorem loop_of_chain {α β : Type} {body : α → Result (ControlFlow α β)} {x xn : α} {y : β}
    (ch : Relation.ReflTransGen (ContStep body) x xn) (last : body xn = ok (done y)) :
    loop body x = ok y := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => rw [loop, last]; simp
  | head hs _ ih => rw [loop, show body _ = _ from hs]; simpa using ih

theorem bind_params_pair {p q : certcheck_mach.path_check.P} {t : Std.U32} {a : Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f p t a = ok (true, q)) : q.next_pair = p.next_pair := by
  unfold certcheck_mach.path_check.bind_params at h
  peel_bind h as i with hi
  peel_bind h as sb with hsb
  split at h
  · ok_inj h; exact absurd h.1 (by simp)
  peel_bind h as q1 with hl
  ok_inj h
  obtain ⟨-, rfl⟩ := h
  unfold certcheck_mach.path_check.bind_params_loop at hl
  exact BeamcProofs.SsaSym.Ext.loop_keeps_pair (β := certcheck_mach.path_check.P) _ (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change certcheck_mach.path_check.bind_params_loop.body a sb.params p1 d1 = ok rr at hs
    unfold certcheck_mach.path_check.bind_params_loop.body at hs
    dsimp only at hs
    split at hs
    · peel_bind hs
      peel_bind hs
      peel_bind hs
      peel_bind hs as ⟨z, back⟩
      peel_bind hs
      cases Result.ok_injective hs
      rfl
    · cases Result.ok_injective hs
      rfl) _ _ hl

/-- The block-loop state of the src walk. -/
abbrev WSt := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
  certcheck_mach.path_check.SrcOut × Std.Usize × Bool

variable {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- A block that did not fail only grows the arena. -/
theorem block_fr (gR : RowFr f px) (gT : TermFr f px) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {bi : Std.Usize} {w w' : Std.U64}
    {o : certcheck_mach.path_check.SrcOut} {more : Bool}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar', ps', w'))
    (nb : ∀ x, o ≠ .Bad x) : Fr ar ar' := by
  obtain ⟨b, ps2, ⟨hbi, arm, sb, fr, nfail, ar1, ps1, w1, left, k1, -, -, -, -, -, ch, -, tl⟩, -⟩ :=
    src_block_spec h nb
  have g1 := rows_fr gR ch
  rcases tl with ⟨-, rfl, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
  · exact g1
  · exact g1.trans (gT _ _ _ _ _ _ _ _ _ ht)

/-- Every block of a walk that did not fail did not fail. -/
theorem step_nb {x x1 xe : WSt} (hs : ContStep (walkBody f px pc) x x1)
    (rest : Relation.ReflTransGen (ContStep (walkBody f px pc)) x1 xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) : ∀ e, x1.2.2.2.1 ≠ .Bad e := by
  rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
  · rw [e]; exact nb
  · obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    obtain ⟨hg, -⟩ := walk_cont h2
    subst hg
    obtain ⟨t, a, rfl⟩ := src_block_more hblk
    intro e; simp

theorem walk_fr (gR : RowFr f px) (gT : TermFr f px) {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) : Fr x.1 xe.1 := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact Fr.refl _
  | @head x x1 hs rest ih =>
    have nb1 := step_nb hs rest nb
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    exact (block_fr gR gT hblk nb1).trans ih

/-- **Row state `z` is reached in the walk's current block** `b` (`sb`, taken arm's failure row
`fr`), from the block's start in walk state `x`. -/
structure RowAt (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert) (x : WSt) (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock)
    (bu : Std.Usize) (fr : Std.U32) (z : BState) : Prop where
  going : x.2.2.2.2.2 = true
  blk : (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some b
  hbu : bu.val = b
  hsb : f.blocks.val[b]? = some sb
  harm : ∃ arm, pc.f_arms.val[x.2.2.2.2.1.val]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr
  rows : Relation.ReflTransGen (ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)))
    (x.1, x.2.1, x.2.2.1, 0#usize, none) z
  left : z.2.2.2.2 = none

/-- **The row at `z` is a raised `CallBif`**: it leaves for its handler landing and consumes a pair
(`exc_decide` = `EXC_RAISED`; any other taken row consumes none, `src_taken_keep`). -/
def RaisedAt (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (bu : Std.Usize) (fr : Std.U32) (z : BState) : Prop :=
  ∃ (z' : BState) (t : Std.U32) (a : alloc.vec.Vec Std.U32),
    ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z' ∧
      z'.2.2.2.2 = some (.Edge t a) ∧ z'.2.1.next_pair.val = z.2.1.next_pair.val + 1

/-- **The next pairing**: the row after `z` consumes a pair, or `z` is at a `TailCallBif` whose
barrier does, or at a `CallBif` that raised (`RaisedAt`). -/
def PairsAt (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (sb : BeamcCore.Opt.ssa.SsaBlock) (bu : Std.Usize) (fr : Std.U32) (z : BState) : Prop :=
  (∃ z' : BState, ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z' ∧
      z'.2.2.2.2 = none ∧ z'.2.1.next_pair.val = z.2.1.next_pair.val + 1) ∨
  (z.2.2.2.1.val = sb.instrs.val.length ∧ ∃ arm ts ar' ps' w' m fn args,
      sb.term = .TailCallBif m fn args ∧
      certcheck_mach.path_check.src_term z.1 f px z.2.1 bu arm z.2.2.1 = ok (.Exit ts, ar', ps', w') ∧
      ps'.next_pair.val = z.2.1.next_pair.val + 1) ∨
  RaisedAt f px sb bu fr z

/-- **From a row of the src walk to the next pairing**, given that the accepted walk consumes another
pair after it. -/
theorem walk_to_pair (gR : RowFr f px) (gT : TermFr f px) {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (fin : ArOK xe.1)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) :
    ∀ (z : BState) (b : Nat), x.2.2.2.2.2 = true →
      (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some b →
      (z = (x.1, x.2.1, x.2.2.1, 0#usize, none) ∨ ∃ sb bu fr, RowAt f px pc x b sb bu fr z) →
      z.2.1.next_pair.val < xe.2.1.next_pair.val →
      ∃ x' b' sb bu fr z', Relation.ReflTransGen (ContStep (walkBody f px pc)) x x' ∧
        RowAt f px pc x' b' sb bu fr z' ∧
        Sil f px b z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' z'.2.2.2.1.val (z'.1, z'.2.1, z'.2.2.1) ∧
        z'.2.1.next_pair = z.2.1.next_pair ∧ PairsAt f px sb bu fr z' := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro z b hg hbk _ _
    exfalso
    obtain ⟨ar, ps, w, out, bi, going⟩ := xe
    simp only at hg hbk
    subst hg
    have hlt : bi < alloc.vec.Vec.len pc.f_blocks := by
      cases hq : pc.f_blocks.val[bi.val]? with
      | none => rw [hq] at hbk; simp at hbk
      | some v =>
        have := (List.getElem?_eq_some_iff.mp hq).1
        scalar_tac
    unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at last
    dsimp only at last
    rw [if_pos rfl, if_pos hlt] at last
    peel_bind last as ⟨⟨o, more⟩, ar1, ps1, w1⟩
    peel_bind last
    simp at last
  | @head x x1 hs rest ih =>
    intro z b hg hbk hz hlt
    have nb1 := step_nb hs rest nb
    have hs0 := hs
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
    simp only at hbk hz hg
    have hbi1v : bi1.val = bi.val + 1 := by
      have := UScalar.add_equiv bi 1#usize
      rw [hbi1] at this; simp at this; simpa using this.2.1
    have fin1 : ArOK ar1 := arOK_down (walk_fr gR gT rest nb) fin
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, hnf, chR,
      stop, tl⟩, after⟩ := src_block_spec hblk nb1
    have hbb : bu.val = b := by
      rw [List.getElem?_eq_getElem hbi] at hbk
      simp only [Option.map_some, Option.some.injEq] at hbk
      rw [hbu]; exact hbk
    subst hbb
    have ltb : bu.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb).1
    -- `z` is a row state of this block, with this block's data
    have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu fr z := by
      rcases hz with rfl | ⟨sb', bu', fr', h⟩
      · exact ⟨hg, hbk, rfl, hsb, ⟨arm, harm, hfr⟩, .refl, rfl⟩
      · have e1 : bu' = bu := UScalar.eq_of_val_eq h.hbu
        have e2 : sb' = sb := Option.some.inj (h.hsb.symm.trans hsb)
        subst e1 e2
        obtain ⟨arm', ha', hf'⟩ := h.harm
        have e3 : arm' = arm := Option.some.inj (ha'.symm.trans harm)
        subst e3
        have e4 : fr' = fr := Result.ok_injective (hf'.symm.trans hfr)
        subst e4
        exact h
    have chz := rtg_to_last hzR.rows chR (blk_stop stop)
    have finR : ArOK arR := by
      refine arOK_down ?_ fin1
      rcases tl with ⟨-, rfl, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
      · exact Fr.refl _
      · exact gT _ _ _ _ _ _ _ _ _ ht
    have nbR : ∀ e, left ≠ some (.Bad e) := by
      intro e he
      rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
      · rw [he] at hl; cases hl
    -- what the block's end does with no pair consumed
    have over : more = false → ps2.next_pair = z.2.1.next_pair → False := by
      intro hm hp
      subst hm
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨x2, h2, -⟩
      · have hps : ps1 = ps2 := by
          rcases after with ⟨t, a, -, ⟨h, -⟩ | ⟨-, -, h⟩⟩ | ⟨-, -, h⟩
          · cases h
          · exact h
          · exact h
        rw [← e] at hlt
        simp only at hlt
        rw [hps, hp] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · have := (walk_cont h2).1
        cases this
    have goOn : ∀ (t : Std.U32) (a : alloc.vec.Vec Std.U32), o = .Edge t a → more = true →
        ps2.next_pair = z.2.1.next_pair →
        (∀ {b' k' st'}, Sil f px t.val 0 (ar1, ps1, w1) b' k' st' →
          Sil f px bu.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' k' st') →
        ∃ x' b' sb bu' fr z', Relation.ReflTransGen (ContStep (walkBody f px pc))
            (ar, ps, w, out, bi, going) x' ∧ RowAt f px pc x' b' sb bu' fr z' ∧
          Sil f px bu.val z.2.2.2.1.val (z.1, z.2.1, z.2.2.1) b' z'.2.2.2.1.val
            (z'.1, z'.2.1, z'.2.2.1) ∧
          z'.2.1.next_pair = z.2.1.next_pair ∧ PairsAt f px sb bu' fr z' := by
      intro t a ho hm hp hsil
      subst ho hm
      obtain ⟨h1, h2, h3⟩ : ∃ (h1 : bi.val + 1 < pc.f_blocks.val.length),
          pc.f_blocks.val[bi.val + 1] = t ∧
          certcheck_mach.path_check.bind_params f ps2 t (alloc.vec.Vec.deref a) = ok (true, ps1) := by
        rcases after with ⟨t', a', e, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩
        · cases e; exact h
        · cases h
        · cases h
      have hpp : ps1.next_pair = z.2.1.next_pair := (bind_params_pair h3).trans hp
      obtain ⟨x', b', sb', bu', fr', z', c1, c2, c3, c4, c5⟩ :=
        ih (ar1, ps1, w1, 0#usize, none) t.val rfl
          (by simp only [hbi1v]; rw [List.getElem?_eq_getElem h1, h2]; rfl) (.inl rfl)
          (by simp only [hpp]; exact hlt)
      exact ⟨x', b', sb', bu', fr', z', .head hs0 c1, c2, hsil c3, c4.trans hpp, c5⟩
    rcases rows_to_pair ltb chz gR finR nbR hzR.left with
      ⟨z1, z2, c1, c2, l1, l2, hsil, e1, e2⟩ | ⟨hl, hp, hsil⟩ |
        ⟨z1, t, a, p1, s1, c1, c2, l1, hz1, hl, e2, hp, hrow, hsil⟩
    · exact ⟨_, _, sb, bu, fr, z1, .refl,
        ⟨hzR.going, hzR.blk, hzR.hbu, hzR.hsb, hzR.harm, hzR.rows.trans c1, l1⟩, hsil, e1, .inl ⟨z2, c2, l2, e2⟩⟩
    · -- the terminator
      simp only at hl hp hsil
      subst hl
      have hk : k1.val = sb.instrs.val.length := by
        have h1 := rows_k_le chR (Nat.zero_le _)
        have h2 : alloc.vec.Vec.len sb.instrs ≤ k1 := by
          rcases stop with h | h
          · exact h
          · exact absurd rfl h
        have h2' : sb.instrs.val.length ≤ k1.val := h2
        have h1' : k1.val ≤ sb.instrs.val.length := h1
        omega
      rcases tl with ⟨hl, -⟩ | ⟨-, hnf', ps3, st3, ⟨i2, hi2, hterm⟩, hst, rfl⟩
      · cases hl
      rcases src_term_pair hterm hsb nb1 with hq | ⟨hq, -, -, ⟨ts, ho⟩, m, fn, args, hbif⟩
      · replace hq := (Prod.mk.inj hq).1
        cases hm : more with
        | false => exact (over hm (hq.trans hp)).elim
        | true =>
          rw [hm] at hblk
          obtain ⟨t, a, ho⟩ := src_block_more hblk
          subst ho
          have hnt : ∀ args, sb.term ≠ .TailCallDirect f.id args := by
            refine src_block_term hblk hzR.blk hsb harm hfr (ar1 := arR) (ps1 := psR) (w1 := wR) ?_
            unfold certcheck_mach.path_check.src_block_loop
            exact loop_of_chain chR (blk_stop stop)
          have het : EdgeTerm sb.term := by
            rcases (src_term_edge hterm hsb).2 with h | h | ⟨args, h⟩
            · exact .inl h
            · exact .inr h
            · exact absurd h (hnt args)
          obtain ⟨h3⟩ : Nonempty (certcheck_mach.path_check.bind_params f { ps3 with step := st3 } t
              (alloc.vec.Vec.deref a) = ok (true, ps1)) := by
            rcases after with ⟨t', a', e, ⟨-, _, _, h⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩
            · cases e; exact ⟨h⟩
            · rw [hm] at h; cases h
            · rw [hm] at h; cases h
          refine goOn t a rfl hm (hq.trans hp) (fun h => hsil.trans ?_)
          rw [hk]
          exact .term bu st3 i2 hsb het hterm h3 fin1 h
      · refine ⟨_, _, sb, bu, fr, (arR, psR, wR, k1, none), .refl,
          ⟨hzR.going, hzR.blk, hzR.hbu, hzR.hsb, hzR.harm, chR, rfl⟩, hsil, hp,
          .inr (.inl ⟨hk, i2, ts, _, _, _, m, fn, args, hbif, ho ▸ hterm, hq⟩)⟩
    · -- the taken failure row
      rcases hp with hp | hp
      swap
      · -- a raised `CallBif`: it consumes the pair
        exact ⟨_, _, sb, bu, fr, z1, .refl,
          ⟨hzR.going, hzR.blk, hzR.hbu, hzR.hsb, hzR.harm, hzR.rows.trans c1, l1⟩, hsil, hz1,
          .inr (.inr ⟨_, t, a, c2, hl, by rw [hz1]; exact hp⟩)⟩
      simp only at hl e2 hp hrow
      subst hl
      rcases tl with ⟨ho, rfl, rfl, rfl⟩ | ⟨h, -⟩
      swap
      · cases h
      have ho' : o = .Edge t a := (Option.some.inj ho).symm
      cases hm : more with
      | false => exact (over hm hp).elim
      | true =>
        subst ho'
        have h3 : certcheck_mach.path_check.bind_params f ps2 t (alloc.vec.Vec.deref a) = ok (true, ps1) := by
          rcases after with ⟨t', a', e, ⟨-, _, _, h⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩
          · cases e; exact h
          · rw [hm] at h; cases h
          · rw [hm] at h; cases h
        have np1 : p1.next_pair = z1.2.1.next_pair := by
          rw [e2] at hp
          exact hp.trans hz1.symm
        rw [e2] at h3
        exact goOn t a rfl hm hp (fun h => hsil.trans (.taken bu z1.2.2.2.1 s1 ltb hrow np1 h3 finR h))

/-! ## The two pairing cursors agree -/

theorem bind_params_bar {p q : certcheck_mach.path_check.P} {t : Std.U32} {a : Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f p t a = ok (true, q)) : q.next_bar = p.next_bar := by
  obtain ⟨-, -, -, -, -, hq, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec h
  exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hq).2).2).2).1

theorem bind_params_log {p q : certcheck_mach.path_check.P} {t : Std.U32} {a : Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f p t a = ok (true, q)) :
    BeamcProofs.SsaSym.Ext.Log q = BeamcProofs.SsaSym.Ext.Log p := by
  obtain ⟨-, -, -, -, hl, hq, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec h
  simp only [Prod.mk.injEq] at hq ⊢
  exact ⟨hq.2.2.1, hl, hq.1, hq.2.1, hq.2.2.2.2⟩

/-- The target's log is kept and the two pairing cursors stay equal. -/
def Sync2 (p q : certcheck_mach.path_check.P) : Prop :=
  BeamcProofs.SsaSym.Ext.Log q = BeamcProofs.SsaSym.Ext.Log p ∧ (p.next_bar.val = p.next_pair.val → q.next_bar.val = q.next_pair.val)

theorem Sync2.trans {p q r : certcheck_mach.path_check.P} (h : Sync2 p q) (h' : Sync2 q r) : Sync2 p r :=
  ⟨h'.1.trans h.1, fun e => h'.2 (h.2 e)⟩

theorem cursors_step {p q : certcheck_mach.path_check.P} (h : BeamcProofs.SsaSym.Ext.Cursors p q) :
    Sync2 p q := by
  refine ⟨h.1, fun e => ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact e
  · omega

theorem kept_step {p q : certcheck_mach.path_check.P} (h : BeamcProofs.SsaSym.Ext.Kept p q) :
    Sync2 p q := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  exact cursors_step ⟨h3, .inl ⟨h1, h2⟩⟩

/-- Along a block's rows (none of them failed) the cursors stay equal. -/
theorem rows_cursors {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y)
    (nb : ∀ e, y.2.2.2.2 ≠ some (.Bad e)) : Sync2 x.2.1 y.2.1 := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨rfl, id⟩
  | @head x c hs rest ih =>
    refine Sync2.trans ?_ ih
    obtain ⟨ar, ps, w, k, left⟩ := x
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hs
    cases r with
    | Next =>
      cases takes with
      | true => exact absurd hrow src_row_taken_ne_next
      | false => exact (cursors_step (src_row_pair hrow) : Sync2 ps ps1)
    | Left t a =>
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true => exact (cursors_step (src_taken_cursors hrow) : Sync2 ps ps1)
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      rcases Relation.ReflTransGen.cases_head rest with e2 | ⟨d, h2, -⟩
      · subst e2; exact absurd rfl (nb _)
      · exact absurd (blk_cont h2).2.1 (by simp)

/-- **The two cursors stay equal along the src walk**, and it keeps the target's log. -/
theorem walk_cursors {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) : Sync2 x.2.1 xe.2.1 := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨rfl, id⟩
  | @head x x1 hs rest ih =>
    have nb1 := step_nb hs rest nb
    refine Sync2.trans ?_ ih
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, -, -, hsb, -, -, chR, -, tl⟩,
      after⟩ := src_block_spec hblk nb1
    have hR : Sync2 ps psR := by
      refine rows_cursors chR ?_
      intro e he
      simp only at he
      rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
      · rw [he] at hl; cases hl
    have h2 : Sync2 ps ps2 := by
      refine hR.trans ?_
      rcases tl with ⟨-, -, rfl, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, rfl⟩
      · exact ⟨rfl, id⟩
      · rcases src_term_pair ht hsb nb1 with hq | ⟨h1, h2, h3, -⟩
        · exact kept_step (q := ps3) hq
        · exact cursors_step (q := ps3) ⟨h3, .inr ⟨h1, h2⟩⟩
    refine h2.trans ?_
    rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
    · exact ⟨bind_params_log hbp, fun e => by
        show ps1.next_bar.val = ps1.next_pair.val
        rw [bind_params_bar hbp, bind_params_pair hbp]; exact e⟩
    · exact ⟨rfl, id⟩
    · exact ⟨rfl, id⟩

end BeamcProofs.CertCheck.CutWalk
