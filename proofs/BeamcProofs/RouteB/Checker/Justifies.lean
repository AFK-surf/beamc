import BeamcProofs.RouteB.Checker.OkWords

/-! # `justifies` (rule 9's decision entry, B3; `JustifiesFails`, P2's `jframe` / `justOk`)

`certcheck_mach.path_check.justifies … d cond holds` accepts a src decision `cond = holds`:
* `Decision::Const`: `cond` is the constant `BoolC holds`; the arena is unchanged.
* `Decision::FromTgtWord step rule first count`: the decision literal `lit_ep_of ps step` of epoch
  `ep`, the premises `premises … ep` (literals of the same epoch), and `word_rule … rule` (rule 9).
  Interim (P1 12-15 10:03): this branch takes `∀ r, RuleSound r`; DERIVE replaces it by
  `derive_sound`.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal ofExtractedLeaf)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.Ssa (bind_eq_ok)

/-- `Decision::Const`: the condition is the constant `BoolC holds`; the arena is unchanged. -/
theorem justifies_const {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : certfmt.PathExt} {cond : Std.U32} {holds : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px .Const cond holds w = ok (true, ar', w')) :
    ar' = ar ∧ ar.nodes.val[cond.val]? = some (.BoolC holds) := by
  unfold certcheck_mach.path_check.justifies at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n
  all_goals first | (simp at h; done) | skip
  rename_i b
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hb, rfl, -⟩ := h'
  have e : b = holds := by simpa using hb
  subst e
  exact ⟨rfl, hg⟩

/-- A `BoolC b` node denotes `b`. -/
theorem denote_boolC {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {V : BeamcProofs.SsaSym.Env} {i : Nat}
    {b : Bool} (h : ar.nodes.val[i]? = some (.BoolC b)) :
    BeamcProofs.SsaSym.denote (absArena ar) V i = some (.bool b) := by
  rw [BeamcProofs.SsaSym.denote.eq_def]
  simp [absArena, h, BeamcProofs.SsaSym.Ext.absNode]

/-- `Decision::FromTgtWord`: the decision literal, its premises (same epoch) and `word_rule`. -/
theorem justifies_word {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : certfmt.PathExt} {step first count : Std.U32} {rule : Std.U16} {cond : Std.U32}
    {holds : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px (.FromTgtWord step rule first count) cond holds w
      = ok (true, ar', w')) :
    ∃ lit pol ep l, certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep)) ∧
      certcheck_mach.path_check.premises ps px first count ep = ok (some l) ∧
      certcheck_mach.path_check.word_rule ar ps l rule cond holds lit pol ep w = ok (true, ar', w') := by
  unfold certcheck_mach.path_check.justifies at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some x =>
    obtain ⟨lit, pol, ep⟩ := x
    try dsimp only at h
    obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o1 with
    | none => simp at h
    | some l => exact ⟨lit, pol, ep, l, ho, ho1, h⟩

/-- **Interim (P1 12-15 10:03 / 10:06):** `word_rule`'s frame. An accepted rule grows the arena by
word nodes, from a non-overflowed arena, within the index range; and ARENA-CHILDREN-BELOW in
`Extend`'s strict form. Discharged by DERIVE's replay frame (it interns only `SetCC` conclusions),
`intern_ck` (R3) and L1's NONE-tolerant `Arena.WF`. -/
def WordRuleFrame : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps pre r cond holds lit pol ep w ar' w',
    certcheck_mach.path_check.word_rule ar ps pre r cond holds lit pol ep w = ok (true, ar', w') →
    ar'.overflow = false →
    WordGrow ar ar' ∧ ar.overflow = false ∧ ar'.nodes.val.length ≤ 4294967295 ∧
      BeamcProofs.SsaSym.W.Arena.WF (wArena ar')

/-- The premises of a decision are literals recorded in the decision's epoch (`premises`, #1680). -/
def PremisesEpoch : Prop :=
  ∀ (ps : certcheck_mach.path_check.P) px first count ep (l : certcheck_word.Lits),
    certcheck_mach.path_check.premises ps px first count ep = ok (some l) →
    ∀ p ∈ l.v.val, ∃ step, certcheck_mach.path_check.lit_ep_of ps step = ok (some (p.1, p.2, ep))

/-- P2's `JustifiesFails` (`SsaSym/SrcWalk.lean`, `feat/p2-okstep-src` `99d2fd2b`), verbatim: held
here until the two V1b extraction bases merge (`SrcWalk` sits on #1664, rule 9 on #1665). -/
def JustifiesFailsStmt (E : BeamcProofs.SsaSym.Env)
    (Ok : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_mach.path_check.P → Prop) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
    certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
    absArena ar <+: absArena ar' ∧ (BeamcProofs.SsaSym.Arena.WF (absArena ar) →
      BeamcProofs.SsaSym.Arena.WF (absArena ar')) ∧ ar.overflow = false ∧
    (Ok ar' ps → ((BeamcProofs.SsaSym.denoteFails (absArena ar') E node.val).isSome ∨
        (BeamcProofs.SsaSym.denote (absArena ar') E node.val).isSome) →
      BeamcProofs.SsaSym.denoteFails (absArena ar') E node.val = some holds ∨
      BeamcProofs.SsaSym.denote (absArena ar') E node.val = some (.bool holds))

/-- `premises` (#1680) accepts only literals recorded in the decision's epoch. -/
theorem premisesEpoch : PremisesEpoch := by
  intro ps px first count ep l h
  let P : certcheck_word.Lits → Prop := fun l =>
    ∀ p ∈ l.v.val, ∃ step, certcheck_mach.path_check.lit_ep_of ps step = ok (some (p.1, p.2, ep))
  have loopP : ∀ (l0 : certcheck_word.Lits) (o0 : Bool) (r : certcheck_word.Lits × Bool), P l0 →
      certcheck_mach.path_check.premises_loop ps px.word_premises first count ep l0 o0 0#u32 = ok r →
      P r.1 := by
    intro l0 o0 r h0 hl
    unfold certcheck_mach.path_check.premises_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun (st : certcheck_word.Lits × Bool × Std.U32) => P st.1)
      (fun (r : certcheck_word.Lits × Bool) => P r.1) ?_ ?_ _ _ h0 hl
    · rintro ⟨l, ok1, i⟩ ⟨l', ok2, i'⟩ inv hb
      unfold certcheck_mach.path_check.premises_loop.body at hb
      dsimp only at hb inv ⊢
      split at hb
      · split at hb
        · obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨wp, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨l1, ok3⟩, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try dsimp only at hb
          obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          ok_inj hb
          obtain ⟨rfl, rfl, rfl⟩ := hb
          cases wp with
          | Fact _ => ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact inv
          | Decided _ => ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact inv
          | TgtLit step pol0 =>
            try dsimp only at hm
            obtain ⟨o, ho, hm⟩ := (bind_eq_ok _ _ _).mp hm
            cases o with
            | none => ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact inv
            | some t =>
              obtain ⟨n, pol, lep⟩ := t
              try dsimp only at hm
              split at hm
              · split at hm
                · rename_i hlep
                  obtain ⟨l2, hl2, hm⟩ := (bind_eq_ok _ _ _).mp hm
                  ok_inj hm
                  obtain ⟨rfl, -⟩ := hm
                  unfold certcheck_word.Lits.push at hl2
                  obtain ⟨vv, hvv, hl2⟩ := (bind_eq_ok _ _ _).mp hl2
                  ok_inj hl2
                  subst hl2
                  have hv := BeamcProofs.CertCheck.ArenaOk.vec_push_val hvv
                  intro p hp
                  have hp' : p ∈ vv.val := hp
                  rw [hv, List.mem_append, List.mem_singleton] at hp'
                  rcases hp' with hp' | rfl
                  · exact inv p hp'
                  · exact ⟨step, by rw [ho, hlep]⟩
                · ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact inv
              · ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact inv
        · ok_inj hb
      · ok_inj hb
    · rintro ⟨l, ok1, i⟩ r inv hb
      unfold certcheck_mach.path_check.premises_loop.body at hb
      dsimp only at hb inv ⊢
      split at hb
      · split at hb
        · obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨wp, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨l1, ok3⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try dsimp only at hb
          obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          ok_inj hb
        · ok_inj hb; subst hb; exact inv
      · ok_inj hb; subst hb; exact inv
  unfold certcheck_mach.path_check.premises at h
  obtain ⟨l0, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [certcheck_word.Lits.new] at hl0
  ok_inj hl0
  subst hl0
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨l1, ok1⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · ok_inj h
    simp only [Option.some.injEq] at h
    subst h
    exact loopP _ _ _ (by intro p hp; simp [alloc.vec.Vec.new] at hp) hloop
  · simp at h

theorem absWF_grow {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (g : WordGrow ar ar')
    (wf : BeamcProofs.SsaSym.Arena.WF (absArena ar)) : BeamcProofs.SsaSym.Arena.WF (absArena ar') := by
  intro j o x y hj
  by_cases jl : j < ar.nodes.val.length
  · have jl' : j < (absArena ar).length := by simpa [absArena] using jl
    have hj' : (absArena ar)[j]? = some (.op o x y) ∨ (absArena ar)[j]? = some (.fails o x y) := by
      rwa [BeamcProofs.SsaSym.getElem?_of_prefix g.absPre jl'] at hj
    exact wf j o x y hj'
  · exact (g.newAbs (by omega) hj).elim

/-- **`JustifiesFails`** (P2's statement, `SrcWalk.lean`) for `Ok f V`: the frame (prefix,
value-side well-formedness, no overflow before), and, under `Ok` and a defined condition, its value
`holds`. Interim premises: `WordRuleFrame`, `∀ r, RuleSound r` (`premises`' epoch is proved, `premisesEpoch`). -/
theorem justifiesFails {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    (hfr : WordRuleFrame) (hrules : ∀ r, RuleSound r) :
    JustifiesFailsStmt V (Ok f V) := by
  have hprem := premisesEpoch
  intro ar ps px d node holds w ar' w' h nov bdA
  cases d
  case Const =>
    obtain ⟨rfl, hn⟩ := justifies_const h
    exact ⟨List.prefix_refl _, id, nov, fun _ _ => .inr (denote_boolC hn)⟩
  case FromTgtWord step rule first count =>
    obtain ⟨lit, pol, ep, l, hlit, hpre, hw⟩ := justifies_word h
    obtain ⟨g, nov0, -, -⟩ := hfr _ _ _ _ _ _ _ _ _ _ _ _ hw nov
    refine ⟨g.absPre, absWF_grow g, nov0, fun hok hds => ?_⟩
    obtain ⟨-, awf, -, per⟩ := hok
    obtain ⟨Ew, ρ, pv, hep, -, vs, lt, ll, -, inner⟩ := per step lit pol ep hlit
    obtain ⟨tl, ls, -⟩ := inner step lit pol hlit
    have prem : ∀ p ∈ l.v.val, LitTrue ρ p.1.val p.2 ∧ LiveSub Ew ar' p.1 := by
      intro p hp
      obtain ⟨st, hst⟩ := hprem ps px first count ep l hpre p hp
      obtain ⟨t1, l1, -⟩ := inner st p.1 p.2 hst
      exact ⟨t1, l1⟩
    exact hrules rule ar ps l node lit holds pol ep w ar' w' f V Ew ρ hw nov pv hep vs
      (fun p hp => (prem p hp).1) lt tl hds ls (fun p hp => (prem p hp).2) ll awf
  all_goals
    exfalso
    unfold certcheck_mach.path_check.justifies at h
    simp at h

/-- **`justOk`** (P2's `okStep_src` premise): an accepted decision keeps `Ok` (`Ok.growWords`). -/
theorem justOk {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    (hfr : WordRuleFrame) (envT : BeamcProofs.SsaSym.EnvTyped f V)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {px : certfmt.PathExt}
    {d : certfmt.Decision} {node : Std.U32} {holds : Bool} {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w'))
    (nov : ar'.overflow = false) (hok : Ok f V ar ps) : Ok f V ar' ps := by
  cases d
  case Const =>
    obtain ⟨rfl, -⟩ := justifies_const h
    exact hok
  case FromTgtWord step rule first count =>
    obtain ⟨lit, pol, ep, l, -, -, hw⟩ := justifies_word h
    obtain ⟨g, -, bd, wfW⟩ := hfr _ _ _ _ _ _ _ _ _ _ _ _ hw nov
    exact Ok.growWords g wfW bd envT hok
  all_goals
    exfalso
    unfold certcheck_mach.path_check.justifies at h
    simp at h

end BeamcProofs.RouteB.Cut.Word
