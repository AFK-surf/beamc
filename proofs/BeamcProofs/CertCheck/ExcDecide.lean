import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.SsaSym.SrcWalk

/-!
# What `exc_decide` reads of the record (U1; P2)

The exception check of a builtin's call row (`exc_decide`) takes the path's next decision only if it is the literal
the target pushed first after the call (`checks_last_call`), and that literal is `SetCC(Eq, r, THE_NON_VALUE)` with the
polarity the path claims (`justifies`' `W_LIT_SAME`: no other word rule accepts a `SetCC`).

* `first_lit_split`: the literal `first_lit_is` accepts, in the log: none of its epoch comes before it.
* `exc_decide_lit`: the check's facts together.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ExcDecide

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.Ext (iteB_f iteB_t iteP_f iteP_t next_dec_shape)
open BeamcCore.Opt.ssa_sym.sym (Arena Node)

/-- **`first_lit`** stops at the first literal of the epoch, or at the end of the log. -/
theorem first_lit_spec {ps : certcheck_mach.path_check.P} {ep : Std.U32} {j : Std.Usize}
    (h : certcheck_mach.path_check.first_lit ps ep = ok j) :
    (∀ x ∈ ps.lit_at.val.take j.val, x.2.2.2 ≠ ep) ∧ ∀ x, ps.lit_at.val[j.val]? = some x → x.2.2.2 = ep := by
  unfold certcheck_mach.path_check.first_lit certcheck_mach.path_check.first_lit_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun i : Std.Usize => ∀ x ∈ ps.lit_at.val.take i.val, x.2.2.2 ≠ ep)
    (fun j : Std.Usize => (∀ x ∈ ps.lit_at.val.take j.val, x.2.2.2 ≠ ep) ∧
      ∀ x, ps.lit_at.val[j.val]? = some x → x.2.2.2 = ep) ?_ ?_ _ _ (by simp) h
  · intro i i' hI hb
    unfold certcheck_mach.path_check.first_lit_loop.body at hb
    by_cases hlt : i < alloc.vec.Vec.len ps.lit_at
    · replace hb := iteP_t hlt hb
      peel_bind hb as ⟨a, b, c, e⟩ with hx
      obtain ⟨hi, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      cases hc : (e != ep)
      · have e1 := Result.ok_injective (iteB_f hc hb)
        cases e1
      · replace hb := iteB_t hc hb
        peel_bind hb as i3 with h3
        have e1 := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e1
        subst e1
        have hv : i3.val = i.val + 1 := by
          have hs := UScalar.add_equiv i 1#usize
          rw [h3] at hs; simp at hs
          exact hs.2.1
        intro x hx'
        rw [hv, List.take_succ_eq_append_getElem hi] at hx'
        rcases List.mem_append.mp hx' with hx' | hx'
        · exact hI x hx'
        · rw [List.mem_singleton.mp hx', ← hget]
          simpa using hc
    · have e1 := Result.ok_injective (iteP_f hlt hb)
      cases e1
  · intro i j hI hb
    unfold certcheck_mach.path_check.first_lit_loop.body at hb
    by_cases hlt : i < alloc.vec.Vec.len ps.lit_at
    · replace hb := iteP_t hlt hb
      peel_bind hb as ⟨a, b, c, e⟩ with hx
      obtain ⟨hi, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      cases hc : (e != ep)
      · have e1 := Result.ok_injective (iteB_f hc hb)
        simp only [ControlFlow.done.injEq] at e1
        subst e1
        refine ⟨hI, fun x hx' => ?_⟩
        rw [List.getElem?_eq_getElem hi, ← hget] at hx'
        cases hx'
        simpa using hc
      · replace hb := iteB_t hc hb
        peel_bind hb
        have e1 := Result.ok_injective hb
        cases e1
    · have e1 := Result.ok_injective (iteP_f hlt hb)
      simp only [ControlFlow.done.injEq] at e1
      subst e1
      refine ⟨hI, fun x hx' => ?_⟩
      have hi := (List.getElem?_eq_some_iff.mp hx').1
      exact absurd (show i < alloc.vec.Vec.len ps.lit_at from hi) hlt

/-- **The literal `first_lit_is` accepts is the log's first of its epoch.** -/
theorem first_lit_split {ps : certcheck_mach.path_check.P} {ep lit : Std.U32} {pol : Bool}
    (h : certcheck_mach.path_check.first_lit_is ps ep lit pol = ok true) :
    ∃ A B stp, ps.lit_at.val = A ++ (stp, lit, pol, ep) :: B ∧ ∀ x ∈ A, x.2.2.2 ≠ ep := by
  unfold certcheck_mach.path_check.first_lit_is at h
  obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨h1, h2⟩ := first_lit_spec hj
  by_cases hlt : j < alloc.vec.Vec.len ps.lit_at
  swap
  · have e := Result.ok_injective (iteP_f hlt h)
    cases e
  replace h := iteP_t hlt h
  peel_bind h as ⟨stp, l, p, e⟩ with hx
  obtain ⟨hi, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
  have he : e = ep := h2 _ (by rw [List.getElem?_eq_getElem hi, ← hget])
  by_cases hl : l = lit
  swap
  · have e := Result.ok_injective (iteP_f hl h)
    cases e
  have hp : p = pol := by simpa using Result.ok_injective (iteP_t hl h)
  refine ⟨ps.lit_at.val.take j.val, ps.lit_at.val.drop (j.val + 1), stp, ?_, h1⟩
  rw [← hl, ← hp, ← he, hget, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- **The epoch the last paired call opened.** -/
theorem call_epoch_val {ps : certcheck_mach.path_check.P} {ep : Std.U32}
    (h : certcheck_mach.path_check.call_epoch ps = ok ep) (ne : ep ≠ ssa_sym.sym.NONE) :
    ∃ n bar, ps.next_bar.val = n + 1 ∧ ps.bars.val[n]? = some bar ∧
      ep = core.num.U32.saturating_add bar.epoch 1#u32 := by
  unfold certcheck_mach.path_check.call_epoch at h
  by_cases c0 : ps.next_bar = 0#usize
  · exact absurd (Result.ok_injective (iteP_t c0 h)).symm ne
  replace h := iteP_f c0 h
  by_cases c1 : ps.next_bar > alloc.vec.Vec.len ps.bars
  · exact absurd (Result.ok_injective (iteP_t c1 h)).symm ne
  replace h := iteP_f c1 h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  have hv : ps.next_bar.val = i1.val + 1 := by
    have := UScalar.sub_equiv ps.next_bar 1#usize
    rw [hi1] at this
    simp at this
    omega
  exact ⟨i1.val, _, hv, List.getElem?_eq_getElem hlt, (Result.ok_injective h).symm⟩

/-- **`checks_last_call`**: the decision is a word decision, whose literal is the first of the epoch the last paired
call opened. -/
theorem checks_last_word {ps : certcheck_mach.path_check.P} {d : BeamcCore.Opt.certfmt.Decision}
    (h : certcheck_mach.path_check.checks_last_call ps d = ok true) :
    ∃ step rule first cnt lit pol ep, d = .FromTgtWord step rule first cnt ∧
      certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep)) ∧ ep ≠ ssa_sym.sym.NONE ∧
      certcheck_mach.path_check.call_epoch ps = ok ep ∧
      certcheck_mach.path_check.first_lit_is ps ep lit pol = ok true := by
  unfold certcheck_mach.path_check.checks_last_call at h
  cases d
  case FromTgtWord step rule first cnt =>
    dsimp only at h
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases o with _ | ⟨lit, pol, ep⟩
    · have e := Result.ok_injective h
      cases e
    dsimp only at h
    cases hn : (ep != ssa_sym.sym.NONE)
    · have e := Result.ok_injective (iteB_f hn h)
      cases e
    replace h := iteB_t hn h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases he : ep = i
    swap
    · have e := Result.ok_injective (iteP_f he h)
      cases e
    replace h := iteP_t he h
    subst he
    exact ⟨step, rule, first, cnt, lit, pol, ep, rfl, ho, by simpa using hn, hi, h⟩
  all_goals
    have e := Result.ok_injective h
    cases e

/-- **A word decision justifies a compare only as its own literal** (`W_LIT_SAME`). -/
theorem justifies_setCC {ar ar' : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {step first cnt cond r nv : Std.U32} {rule : Std.U16} {i : Std.U8} {holds : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px (.FromTgtWord step rule first cnt) cond holds w =
      ok (true, ar', w')) (hc : ar.nodes.val[cond.val]? = some (.SetCC i r nv)) :
    ar' = ar ∧ ∃ ep, certcheck_mach.path_check.lit_ep_of ps step = ok (some (cond, holds, ep)) := by
  have bad : ∀ {a a' : Arena} {d d' : Std.U64}, ok (false, a, d) ≠ ok (true, a', d') := fun e => by
    have e' := Result.ok_injective e
    simp at e'
  unfold certcheck_mach.path_check.justifies at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases o with _ | ⟨lit, pol, ep⟩
  · exact absurd h bad
  dsimp only at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cb : b
  · exact absurd (iteB_f cb h) bad
  replace h := iteB_t cb h
  obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases o1 with _ | l
  · exact absurd h bad
  dsimp only at h
  unfold certcheck_mach.path_check.word_rule at h
  by_cases cr : rule = certcheck_word.W_LIT_SAME
  · replace h := iteP_t cr h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    unfold certcheck_mach.path_check.lit_same at hb1
    obtain ⟨n, hn, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
    have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    rw [hc] at hn
    obtain rfl := Option.some.inj hn
    dsimp only at hb1
    by_cases cl : lit = cond
    swap
    · have e := Result.ok_injective (iteP_f cl hb1)
      cases e
    have hp : pol = holds := by simpa using Result.ok_injective (iteP_t cl hb1)
    subst cl hp
    exact ⟨rfl, ep, ho⟩
  · exfalso
    replace h := iteP_f cr h
    by_cases cr30 : rule = certcheck_word.W_PRIM_BOOL
    · replace h := iteP_t cr30 h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨ht, rfl, -⟩ := e
      unfold certcheck_mach.path_check.prim_bool_rule at hb1
      obtain ⟨n, hn, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
      have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
      rw [hc] at hn
      obtain rfl := Option.some.inj hn
      dsimp only at hb1
      simp only [bind_ok] at hb1
      have e1 := Result.ok_injective hb1
      rw [← e1] at ht
      cases ht
    · replace h := iteP_f cr30 h
      obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
      have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
      rw [hc] at hn
      obtain rfl := Option.some.inj hn
      exact bad h

/-- **An accepted exception check with an edge** (`exc_decide`): the call has one result `r`; the log's first literal
of the epoch the call opened is `SetCC(Eq, r, THE_NON_VALUE)`, with the polarity the path claims (`takes`). -/
theorem exc_decide_lit {ar ar' : Arena} {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {res : Slice Std.U32} {handler : Std.U32} {takes : Bool} {w w' : Std.U64} {ex : Std.U8}
    (h : certcheck_mach.path_check.exc_decide ar ps px res handler takes w = ok (ex, ar', ps', w'))
    (hv : ex = certcheck_mach.path_check.EXC_RAISED ∨ ex = opt_verify.VALID ∧ handler ≠ ssa_sym.sym.NONE) :
    ∃ (r nv lit ep stp : Std.U32) (i : Std.U8) (A B : List (Std.U32 × Std.U32 × Bool × Std.U32)) (n : Nat) (bar : _),
      res.val = [r] ∧ ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok i ∧
      ar'.nodes.val[lit.val]? = some (.SetCC i r nv) ∧
      ar'.nodes.val[nv.val]? = some (.Imm abi.TERM_THE_NON_VALUE) ∧
      ps.next_bar.val = n + 1 ∧ ps.bars.val[n]? = some bar ∧ ep = core.num.U32.saturating_add bar.epoch 1#u32 ∧
      ps.lit_at.val = A ++ (stp, lit, takes, ep) :: B ∧ ∀ x ∈ A, x.2.2.2 ≠ ep := by
  have bad : ∀ {a : Std.U8} {b : Arena} {p : certcheck_mach.path_check.P} {c : Std.U64},
      a ≠ certcheck_mach.path_check.EXC_RAISED → a ≠ opt_verify.VALID →
      ok (a, b, p, c) ≠ ok (ex, ar', ps', w') := by
    intro a b p c h1 h2 e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rcases hv with h | ⟨h, -⟩
    · exact h1 h
    · exact h2 h
  have y1 : certcheck.CC_SYNC ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold certcheck.CC_SYNC certcheck_mach.path_check.EXC_RAISED; decide
  have y2 : certcheck.CC_SYNC ≠ opt_verify.VALID := by
    unfold certcheck.CC_SYNC opt_verify.VALID; decide
  have d1 : certcheck.CC_DECIDE ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold certcheck.CC_DECIDE certcheck_mach.path_check.EXC_RAISED; decide
  have d2 : certcheck.CC_DECIDE ≠ opt_verify.VALID := by
    unfold certcheck.CC_DECIDE opt_verify.VALID; decide
  have s1 : opt_verify.REJECT_SIZE ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold opt_verify.REJECT_SIZE certcheck_mach.path_check.EXC_RAISED; decide
  have s2 : opt_verify.REJECT_SIZE ≠ opt_verify.VALID := by
    unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide
  have v0 : opt_verify.VALID ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold opt_verify.VALID certcheck_mach.path_check.EXC_RAISED; decide
  unfold certcheck_mach.path_check.exc_decide at h
  by_cases c0 : handler = ssa_sym.sym.NONE
  · exfalso
    have e := Result.ok_injective (iteP_t c0 h)
    simp only [Prod.mk.injEq] at e
    rcases hv with h1 | ⟨-, h1⟩
    · exact v0 (e.1.trans h1)
    · exact h1 c0
  replace h := iteP_f c0 h
  cases c1 : (Slice.len res != 1#usize)
  case true => exact absurd (iteB_t c1 h) (bad y1 y2)
  replace h := iteB_f c1 h
  peel_bind h as ⟨nv, ar1⟩ with hnv
  peel_bind h as i with hi
  peel_bind h as r with hr
  peel_bind h as ⟨raised, ar2⟩ with hint
  cases c2 : ar2.overflow
  case true => exact absurd (iteB_t c2 h) (bad s1 s2)
  replace h := iteB_f c2 h
  peel_bind h as ⟨o, ps1⟩ with hnd
  obtain ⟨nd, rfl⟩ := next_dec_shape hnd
  rcases o with _ | x
  · exact absurd h (bad d1 d2)
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cb : b
  case false => exact absurd (iteB_f cb h) (bad d1 d2)
  replace h := iteB_t cb h
  subst cb
  peel_bind h as ⟨j, ar3, w1⟩ with hj
  cases c3 : ar3.overflow
  case true => exact absurd (iteB_t c3 h) (bad s1 s2)
  replace h := iteB_f c3 h
  cases cj : j
  case false => exact absurd (iteB_f cj h) (bad d1 d2)
  replace h := iteB_t cj h
  subst cj
  have har : ar3 = ar' := by
    cases ct : takes
    · have e := Result.ok_injective (iteB_f ct h)
      simp only [Prod.mk.injEq] at e
      exact e.2.1
    · have e := Result.ok_injective (iteB_t ct h)
      simp only [Prod.mk.injEq] at e
      exact e.2.1
  subst har
  obtain ⟨node, pre, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) c2
  have nodeV : ar2.nodes.val[nv.val]? = some (.Imm abi.TERM_THE_NON_VALUE) := by
    have ov1 : ar1.overflow = false :=
      (BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) c2).2.2
    unfold ssa_sym.sym.Arena.imm at hnv
    exact (BeamcProofs.CertCheck.AddSound.intern_node hnv pre ov1).1
  obtain ⟨step, rule, first, cnt, lit, pol, ep, rfl, hle, hne, hce, hfl⟩ := checks_last_word hb
  obtain ⟨rfl, ep', hle'⟩ := justifies_setCC hj node
  rw [hle] at hle'
  have e := Result.ok_injective hle'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  obtain ⟨n, bar, hn, hbar, hep⟩ := call_epoch_val hce hne
  obtain ⟨A, B, stp, hl, hA⟩ := first_lit_split hfl
  obtain ⟨hlt, hrv⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hr
  have hres : res.val = [r] := by
    have hlen : res.val.length = 1 := by
      have h1 : Slice.len res = 1#usize := by simpa using c1
      have := congrArg (fun x : Std.Usize => x.val) h1
      simpa [Slice.len] using this
    obtain ⟨r0, hr0⟩ := List.length_eq_one_iff.mp hlen
    have e : res.val[(0#usize : Std.Usize).val]? = some r := by rw [List.getElem?_eq_getElem hlt, ← hrv]
    simp [hr0] at e
    rw [hr0, e]
  exact ⟨r, nv, _, ep, stp, i, A, B, n, bar, hres, hi, node, nodeV, hn, hbar, hep, hl, hA⟩

/-- **An accepted branch-only `MapGetElements` check** (`prim_bo_row`): the log's first literal
of the epoch the call opened is `SetCC(Eq, flag, 0)`, with the polarity the path claims (`takes`). -/
theorem prim_bo_row_lit {ar ar' : Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Slice Std.U32} {handler flag : Std.U32} {takes : Bool} {w w' : Std.U64}
    {out : certcheck_mach.path_check.RowOut}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler takes w = ok (out, ar', ps', w'))
    (hr0 : res.val[0]? = some flag)
    (hv : out = .Left handler (alloc.vec.Vec.new Std.U32) ∨ out = .Next) :
    ∃ (nv lit ep stp : Std.U32) (i : Std.U8) (A B : List (Std.U32 × Std.U32 × Bool × Std.U32)) (n : Nat) (bar : _),
      ssa_sym.sym.cond_code beamc_core.mach.Cond.Eq = ok i ∧
      ar'.nodes.val[lit.val]? = some (.SetCC i flag nv) ∧
      ar'.nodes.val[nv.val]? = some (.Imm 0#u64) ∧
      ps.next_bar.val = n + 1 ∧ ps.bars.val[n]? = some bar ∧ ep = core.num.U32.saturating_add bar.epoch 1#u32 ∧
      ps.lit_at.val = A ++ (stp, lit, takes, ep) :: B ∧ ∀ x ∈ A, x.2.2.2 ≠ ep := by
  have bad : ∀ {c : Std.U8} {b : Arena} {p : certcheck_mach.path_check.P} {d : Std.U64},
      ok (.Bad c, b, p, d) ≠ ok (out, ar', ps', w') := by
    intro c b p d e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rcases hv with h | h <;> cases h
  unfold certcheck_mach.path_check.prim_bo_row at h
  peel_bind h as i2 with hi2
  split at h
  · exact absurd h bad
  peel_bind h as ⟨nv, ar1⟩ with hnv
  peel_bind h as i with hi
  peel_bind h as i4 with hi4
  have ei4 : i4 = flag := by
    obtain ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
    have hr0' : res.val[0]? = some flag := hr0
    have hlt' : (0#usize : Std.Usize).val < res.val.length := hlt
    change 0 < res.val.length at hlt'
    rw [List.getElem?_eq_getElem hlt'] at hr0'
    exact heq.trans (Option.some.inj hr0')
  subst ei4
  peel_bind h as ⟨missed, ar2⟩ with hint
  change (if ar2.overflow = true then _ else _) = _ at h
  cases c2 : ar2.overflow
  case true => rw [c2] at h; simp only [↓reduceIte] at h; exact absurd h bad
  rw [c2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  peel_bind h as ⟨o, ps1⟩ with hnd
  obtain ⟨nd, rfl⟩ := next_dec_shape hnd
  rcases o with _ | x
  · exact absurd h bad
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cb : b
  case false => exact absurd (iteB_f cb h) bad
  replace h := iteB_t cb h
  subst cb
  peel_bind h as ⟨j, ar3, w1⟩ with hj
  change (if ar3.overflow = true then _ else _) = _ at h
  cases c3 : ar3.overflow
  case true => rw [c3] at h; simp only [↓reduceIte] at h; exact absurd h bad
  rw [c3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases cj : j
  case false => exact absurd (iteB_f cj h) bad
  replace h := iteB_t cj h
  subst cj
  have har : ar3 = ar' := by
    cases ct : takes
    · have h' := iteB_f ct h
      peel_bind h' as ps2 with hps2
      have e := Result.ok_injective h'
      simp only [Prod.mk.injEq] at e
      exact e.2.1
    · have h' := iteB_t ct h
      peel_bind h' as s with hs
      peel_bind h' as b1 with hb1
      cases cb1 : b1
      case false => exact absurd (iteB_f cb1 h') bad
      replace h' := iteB_t cb1 h'
      peel_bind h' as ps2 with hps2
      have e := Result.ok_injective h'
      simp only [Prod.mk.injEq] at e
      exact e.2.1
  subst har
  obtain ⟨node, pre, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) c2
  have nodeV : ar2.nodes.val[nv.val]? = some (.Imm 0#u64) := by
    have ov1 : ar1.overflow = false :=
      (BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) c2).2.2
    unfold ssa_sym.sym.Arena.imm at hnv
    exact (BeamcProofs.CertCheck.AddSound.intern_node hnv pre ov1).1
  obtain ⟨step, rule, first, cnt, lit, pol, ep, rfl, hle, hne, hce, hfl⟩ := checks_last_word hb
  obtain ⟨rfl, ep', hle'⟩ := justifies_setCC hj node
  rw [hle] at hle'
  have e := Result.ok_injective hle'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  obtain ⟨n, bar, hn, hbar, hep⟩ := call_epoch_val hce hne
  obtain ⟨A, B, stp, hl, hA⟩ := first_lit_split hfl
  exact ⟨nv, _, ep, stp, i, A, B, n, bar, hi, node, nodeV, hn, hbar, hep, hl, hA⟩

/-- **An accepted branch-only `B_BS_START` check** (`bs_start_bo_row`): the log's first literal
of the epoch the call opened is `SetCC(Ne, cret, ATOM_TRUE)`, with polarity `takes`. -/
theorem bs_start_bo_row_lit {ar ar' : Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Slice Std.U32} {handler flag : Std.U32} {takes : Bool} {w w' : Std.U64}
    {out : certcheck_mach.path_check.RowOut}
    (h : certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler takes w = ok (out, ar', ps', w'))
    (hr0 : res.val[0]? = some flag)
    (hv : out = .Left handler (alloc.vec.Vec.new Std.U32) ∨ out = .Next) :
    ∃ (nv lit ep stp : Std.U32) (i : Std.U8) (A B : List (Std.U32 × Std.U32 × Bool × Std.U32)) (n : Nat) (bar : _),
      ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne = ok i ∧
      ar'.nodes.val[lit.val]? = some (.SetCC i flag nv) ∧
      ar'.nodes.val[nv.val]? = some (.Imm 75#u64) ∧
      ps.next_bar.val = n + 1 ∧ ps.bars.val[n]? = some bar ∧ ep = core.num.U32.saturating_add bar.epoch 1#u32 ∧
      ps.lit_at.val = A ++ (stp, lit, takes, ep) :: B ∧ ∀ x ∈ A, x.2.2.2 ≠ ep := by
  have bad : ∀ {c : Std.U8} {b : Arena} {p : certcheck_mach.path_check.P} {d : Std.U64},
      ok (.Bad c, b, p, d) ≠ ok (out, ar', ps', w') := by
    intro c b p d e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rcases hv with h | h <;> cases h
  unfold certcheck_mach.path_check.bs_start_bo_row at h
  dsimp only at h
  by_cases hlen : (res.len != 1#usize) = true
  · rw [if_pos hlen] at h; exact absurd h bad
  rw [if_neg hlen] at h
  peel_bind h as i1 with hi1
  peel_bind h as i2 with hi2
  peel_bind h as ⟨nv, ar1⟩ with hnv
  peel_bind h as i with hi
  peel_bind h as i4 with hi4
  have ei4 : i4 = flag := by
    obtain ⟨hlt, heq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
    have hr0' : res.val[0]? = some flag := hr0
    have hlt' : (0#usize : Std.Usize).val < res.val.length := hlt
    change 0 < res.val.length at hlt'
    rw [List.getElem?_eq_getElem hlt'] at hr0'
    exact heq.trans (Option.some.inj hr0')
  subst ei4
  peel_bind h as ⟨missed, ar2⟩ with hint
  change (if ar2.overflow = true then _ else _) = _ at h
  cases c2 : ar2.overflow
  case true => rw [c2] at h; simp only [↓reduceIte] at h; exact absurd h bad
  rw [c2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  peel_bind h as ⟨o, ps1⟩ with hnd
  obtain ⟨nd, rfl⟩ := next_dec_shape hnd
  rcases o with _ | x
  · exact absurd h bad
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cb : b
  case false => exact absurd (iteB_f cb h) bad
  replace h := iteB_t cb h
  subst cb
  peel_bind h as ⟨j, ar3, w1⟩ with hj
  change (if ar3.overflow = true then _ else _) = _ at h
  cases c3 : ar3.overflow
  case true => rw [c3] at h; simp only [↓reduceIte] at h; exact absurd h bad
  rw [c3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases cj : j
  case false => exact absurd (iteB_f cj h) bad
  replace h := iteB_t cj h
  subst cj
  have har : ar3 = ar' := by
    cases ct : takes
    · have h' := iteB_f ct h
      peel_bind h' as ps2 with hps2
      have e := Result.ok_injective h'
      simp only [Prod.mk.injEq] at e
      exact e.2.1
    · have h' := iteB_t ct h
      peel_bind h' as ps2 with hps2
      have e := Result.ok_injective h'
      simp only [Prod.mk.injEq] at e
      exact e.2.1
  subst har
  obtain ⟨node, pre, -⟩ := BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) c2
  have nodeV : ar2.nodes.val[nv.val]? = some (.Imm 75#u64) := by
    have ov1 : ar1.overflow = false :=
      (BeamcProofs.CertCheck.AddSound.intern_node hint (List.prefix_refl _) c2).2.2
    have h1 : i1 = 64#u64 := by
      have hs : (1#u64 <<< 6#i32 : Result Std.U64) = ok 64#u64 := by
        show UScalar.shiftLeft_IScalar 1#u64 6#i32 = ok 64#u64
        unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
        have ha : 0 ≤ (6#i32 : Std.I32).val := by decide
        have hb : (6#i32 : Std.I32).toNat < UScalarTy.U64.numBits := by decide
        simp only [ha, hb, ite_true]
        rfl
      exact Result.ok_injective (hi1.symm.trans hs)
    subst h1
    have h2 : i2 = 75#u64 := by
      unfold lift at hi2
      have := Result.ok_injective hi2
      rw [← this]
      decide
    subst h2
    unfold ssa_sym.sym.Arena.imm at hnv
    exact (BeamcProofs.CertCheck.AddSound.intern_node hnv pre ov1).1
  obtain ⟨step, rule, first, cnt, lit, pol, ep, rfl, hle, hne, hce, hfl⟩ := checks_last_word hb
  obtain ⟨rfl, ep', hle'⟩ := justifies_setCC hj node
  rw [hle] at hle'
  have e := Result.ok_injective hle'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  obtain ⟨n, bar, hn, hbar, hep⟩ := call_epoch_val hce hne
  obtain ⟨A, B, stp, hl, hA⟩ := first_lit_split hfl
  exact ⟨nv, _, ep, stp, i, A, B, n, bar, hi, node, nodeV, hn, hbar, hep, hl, hA⟩

end BeamcProofs.CertCheck.ExcDecide
