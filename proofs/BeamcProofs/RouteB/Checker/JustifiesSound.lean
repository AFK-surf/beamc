import BeamcProofs.RouteB.Checker.JustifiesOk
import BeamcProofs.RouteB.Checker.SideOf
import BeamcProofs.RouteB.Checker.SrcFrame
import BeamcProofs.RouteB.Checker.WordRulesAll
import BeamcProofs.RouteB.Derive.DeriveSound

/-!
# An accepted src decision is the condition's value (DECIDE-SOUND (c); F-A)

`justifiesFails_ok : JustifiesFails V (Ok S f V)`, from the word rules (`word_rule_sound`) and the
DERIVE replay (`derive_decision_sound`), under the run invariant `Ok`. `justifies` accepts in three
branches: a constant (by evaluation), a word rule and a replay. The last two read one epoch, that of
a recorded target literal before the next unpaired barrier, so `Ok` has its `EpochOk`.

Both theorems conclude `CondIs`, which speaks of `WEnv.valNode`, and ask that the condition have a
value there. `JustifiesFails` knows only that the value layer gives it one, and `Ok` does not say
that `valNode` is defined where the value layer is. `fillVal` defines it there: nothing in `EpochOk`
but `PathVal.value` and `ValSem` reads `valNode`, and `PathVal.value` reads it at live nodes, where
it is defined already.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.SsaSym (denote denoteFails valLane)
open BeamcProofs.SsaSym.Ext (absArena JustifiesFails)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone WexpandSideAt wexpandSideAt_of)

/-! ## The value layer's nodes -/

/-- `denoteFails` speaks of `Fails` nodes only. -/
theorem fails_of_denoteFails {a : BeamcCore.Opt.ssa_sym.sym.Arena} {V : BeamcProofs.SsaSym.Env}
    {i : Nat} {b : Bool} (h : denoteFails (absArena a) V i = some b) :
    ∃ o x y, a.nodes.val[i]? = some (.Fails o x y) := by
  cases hn : a.nodes.val[i]? with
  | none =>
    unfold denoteFails at h
    simp [absArena, List.getElem?_map, hn] at h
  | some n =>
    cases n
    case Fails o x y => exact ⟨o, x, y, rfl⟩
    case Op o x y =>
      exfalso
      unfold denoteFails at h
      simp only [absArena, List.getElem?_map, hn, Option.map_some, BeamcProofs.SsaSym.Ext.absNode] at h
      by_cases ho : o.val = 14
      · rw [if_pos ho] at h; simp at h
      · rw [if_neg ho] at h; simp at h
    all_goals
      exfalso
      unfold denoteFails at h
      simp [absArena, List.getElem?_map, hn, BeamcProofs.SsaSym.Ext.absNode] at h

/-- `denote` gives a `Fails` node no value. -/
theorem not_fails_of_denote {a : BeamcCore.Opt.ssa_sym.sym.Arena} {V : BeamcProofs.SsaSym.Env}
    {i : Nat} {v : BeamcProofs.Spec.FullVal} (h : denote (absArena a) V i = some v) :
    ¬ ∃ o x y, a.nodes.val[i]? = some (.Fails o x y) := by
  rintro ⟨o, x, y, hn⟩
  unfold denote at h
  simp [absArena, List.getElem?_map, hn, BeamcProofs.SsaSym.Ext.absNode] at h

/-! ## `valNode` where the value layer is defined -/

/-- `E`, with `valNode` defined also where only the value layer gives a value. -/
def fillVal (V : BeamcProofs.SsaSym.Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) : WEnv :=
  { E with
    valNode := fun i =>
      match E.valNode i with
      | some x => some x
      | none =>
        match denoteFails (absArena a) V i with
        | some b => some (.Bool, .bool b)
        | none => (denote (absArena a) V i).map fun v => (valLane v, v) }

section Fill

variable {V : BeamcProofs.SsaSym.Env} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}

theorem fillVal_old {i : Nat} {x} (h : E.valNode i = some x) : (fillVal V a E).valNode i = some x := by
  simp only [fillVal, h]

theorem fillVal_isSome {i : Nat}
    (h : (denoteFails (absArena a) V i).isSome ∨ (denote (absArena a) V i).isSome) :
    ((fillVal V a E).valNode i).isSome := by
  simp only [fillVal]
  cases E.valNode i with
  | some x => rfl
  | none =>
    cases hf : denoteFails (absArena a) V i with
    | some b => rfl
    | none =>
      rw [hf] at h
      simpa using h

theorem fillVal_pathVal {ρ : Nat → BitVec 64} (h : PathVal (wArena a) E ρ) :
    PathVal (wArena a) (fillVal V a E) ρ :=
  { h with
    value := fun i hl hv => by
      obtain ⟨t, v, e, r⟩ := h.value i hl hv
      exact ⟨t, v, fillVal_old e, r⟩ }

theorem fillVal_valSem {f : BeamcCore.Opt.ssa.SsaFunction} (h : ValSem f V a E) :
    ValSem f V a (fillVal V a E) where
  sem i t v hv := by
    cases ho : E.valNode i with
    | some x =>
      rw [fillVal_old ho] at hv
      exact h.sem i t v (by rw [ho, hv])
    | none =>
      simp only [fillVal, ho] at hv
      cases hf : denoteFails (absArena a) V i with
      | some b =>
        simp only [hf, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨rfl, fun _ => ⟨b, rfl, rfl⟩, fun hn => absurd (fails_of_denoteFails hf) hn⟩
      | none =>
        simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hv
        obtain ⟨w, hw, rfl, rfl⟩ := hv
        exact ⟨rfl, fun hn => absurd hn (not_fails_of_denote hw), fun _ => .inl hw⟩
  typed := h.typed
  denoteTyped := h.denoteTyped

end Fill

/-- What `CondIs` says in the value layer. -/
theorem CondIs.denote_eq {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {i : Nat} {holds : Bool} (h : CondIs E i holds)
    (vs : ValSem f V a E) :
    denoteFails (absArena a) V i = some holds ∨ denote (absArena a) V i = some (.bool holds) := by
  obtain ⟨-, hF, hD⟩ := vs.sem _ _ _ h
  by_cases hn : ∃ o x y, a.nodes.val[i]? = some (.Fails o x y)
  · obtain ⟨b, hb, e⟩ := hF hn
    cases hb
    exact .inl e
  · exact .inr ((hD hn).resolve_right fun ⟨he, _⟩ => by cases he)

/-! ## A rule's premises are recorded literals -/

/-- **`premises` reads the log**: every literal it collects is a recorded one of the epoch. -/
theorem premises_mem {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {first count ep : Std.U32} {l : certcheck_word.Lits}
    (h : certcheck_mach.path_check.premises ps px first count ep = ok (some l)) :
    ∀ p ∈ l.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val := by
  unfold certcheck_mach.path_check.premises at h
  peel_bind h as l0 with h0
  peel_bind h as i
  peel_bind h as i1
  peel_bind h as i2
  peel_bind h as ⟨l1, ok1⟩ with hl
  cases ok1 with
  | false => simp at h
  | true =>
  have e : l1 = l := by simpa using h
  subst e
  unfold certcheck_mach.path_check.premises_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun q : certcheck_word.Lits × Bool × Std.U32 =>
      ∀ p ∈ q.1.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val)
    (fun r : certcheck_word.Lits × Bool =>
      ∀ p ∈ r.1.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val) ?_ ?_ _ _ ?_ hl
  · rintro ⟨w, b, j⟩ ⟨w', b', j'⟩ inv hb
    unfold certcheck_mach.path_check.premises_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    swap
    · simp at hb
    split at hb
    swap
    · simp at hb
    peel_bind hb as i3
    peel_bind hb as i4
    peel_bind hb as wp
    peel_bind hb as ⟨l2, ok2⟩ with hm
    peel_bind hb as i5
    ok_inj hb
    obtain ⟨rfl, -, -⟩ := hb
    cases wp with
    | Fact _ => ok_inj hm; rw [← hm.1]; exact inv
    | Decided _ => ok_inj hm; rw [← hm.1]; exact inv
    | TgtLit step polarity =>
      dsimp only at hm
      peel_bind hm as o with ho
      cases o with
      | none => ok_inj hm; rw [← hm.1]; exact inv
      | some t =>
        obtain ⟨n, pol, lep⟩ := t
        change (if pol = polarity then _ else _) = _ at hm
        split at hm
        swap
        · ok_inj hm; rw [← hm.1]; exact inv
        split at hm
        swap
        · ok_inj hm; rw [← hm.1]; exact inv
        rename_i hep
        peel_bind hm as l3 with hp
        ok_inj hm
        unfold certcheck_word.Lits.push at hp
        peel_bind hp as v' with hv
        have e3 := Result.ok_injective hp
        intro p hpm
        rw [← hm.1, ← e3] at hpm
        have hpm' : p ∈ v'.val := hpm
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hpm'
        rcases List.mem_append.mp hpm' with hpm' | hpm'
        · exact inv p hpm'
        · rw [List.mem_singleton] at hpm'
          subst hpm'
          exact ⟨step, hep ▸ BeamcProofs.CertCheck.WalkRecord.lit_ep_mem ho⟩
  · rintro ⟨w, b, j⟩ ⟨w', b'⟩ inv hb
    unfold certcheck_mach.path_check.premises_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · peel_bind hb as i3
        peel_bind hb as i4
        peel_bind hb as wp
        peel_bind hb as ⟨l2, ok2⟩
        peel_bind hb as i5
        simp at hb
      · ok_inj hb; rw [← hb.1]; exact inv
    · ok_inj hb; rw [← hb.1]; exact inv
  · unfold certcheck_word.Lits.new at h0
    have e0 := Result.ok_injective h0
    intro p hp
    rw [← e0] at hp
    simp at hp

/-- An accepted replay stands at a recorded literal before the next unpaired barrier. -/
theorem derive_decision_at {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {step first count cond : Std.U32} {holds : Bool}
    {work work' : Std.U64}
    (h : certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work
      = ok (true, T, work')) :
    ∃ lit pol ep, certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep)) ∧
      certcheck_mach.path_check.before_next_bar ps ep = ok true := by
  unfold certcheck_mach.path_check.derive_decision at h
  peel_bind h as ⟨o, ar1, work1⟩ with hr
  cases o with
  | none => simp at h
  | some st =>
  unfold certcheck_mach.path_check.derive_run at hr
  peel_bind hr as o with ho
  cases o with
  | none => simp at hr
  | some x =>
    obtain ⟨lit, pol, ep⟩ := x
    dsimp only at hr
    peel_bind hr as b with hb
    cases b with
    | false => simp at hr
    | true => exact ⟨lit, pol, ep, ho, hb⟩

/-! ## The epoch's facts, at a valuation that knows the condition -/

/-- What a decision reads of its epoch: the premises `RuleSoundRun` and `DeriveSoundThm` share. -/
structure EpochRun (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) (ep : Std.U32) (E : WEnv)
    (ρ : Nat → BitVec 64) : Prop where
  path : PathVal (wArena a) E ρ
  epoch : E.epoch = ep.val
  sem : ValSem f V a E
  now : ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
    LitsTrue ρ now ∧ LitsLive E a now ∧ ∀ alive, WexpandSideAt f V E ρ a now alive ep
  lit : ∀ step lit pol, (step, lit, pol, ep) ∈ ps.lit_at.val → LitTrue ρ lit.val pol ∧ LiveSub E a lit
  entries : EntriesOk WexpandSideAt f V E ρ a ps ep
  facts : RunFacts V ps ep a E ρ

/-- **`EpochOk` gives them, with the condition's value in `valNode`.** -/
theorem EpochOk.run {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {ep : Std.U32}
    (h : EpochOk S f V a ps ep) (small : a.nodes.val.length ≤ 4294967295) (nov : a.overflow = false)
    (lin : LitsIn S a) (src : SrcFreshNone V) {i : Nat}
    (hi : (denoteFails (absArena a) V i).isSome ∨ (denote (absArena a) V i).isSome) :
    ∃ (E : WEnv) (ρ : Nat → BitVec 64), EpochRun f V a ps ep E ρ ∧ (E.valNode i).isSome := by
  obtain ⟨E, ρ, pv, hep, vs, es, al, now, ent, cmp, ltOk, pb⟩ := h
  have pv' : PathVal (wArena a) (fillVal V a E) ρ := fillVal_pathVal pv
  have es' : EnvSpan S V ps.gc_epochs.val (fillVal V a E) := es.keep rfl rfl rfl rfl fun _ _ h => h
  refine ⟨fillVal V a E, ρ,
    { path := pv', epoch := hep, sem := fillVal_valSem vs, now := fun nw hn => ?_,
      lit := fun st l p e => ⟨(ent st l p e).1, (ent st l p e).2.1⟩, entries := fun pre hpre => ?_,
      facts := RunFacts.of_epoch pv' es'.toEnvSide al lin cmp ltOk (fun floor hf y h1 h2 nw hn g alive =>
        wexpandSideAt_of (f := g) (pathVal_epoch pv' y.val) small nov
          (es'.at_ (y := y.val) (by rw [show (fillVal V a E).epoch = ep.val from hep]; exact noGc_of_floor hf h1 h2)) lin src
          rfl (now nw hn).2.2.2 alive)
        (fun cond v hv hlv hq t w hvn => by
          have hvnode : ((wArena a)[cond.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
            simp [wArena, List.getElem?_map, hv, BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
              BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted,
              BeamcProofs.SsaSym.W.isValueNode]
          obtain ⟨t', w', hE, -⟩ := pv.value cond.val hlv hvnode
          have heq := fillVal_old (V := V) (a := a) hE
          rw [heq] at hvn
          cases hvn
          exact pb cond v hv hlv hq t w hE) }, fillVal_isSome hi⟩
  · obtain ⟨lt, ll, -, lf⟩ := now nw hn
    exact ⟨lt, ll, wexpandSideAt_of pv' small nov es'.toEnvSide lin src hep lf⟩
  · have key : ∀ p ∈ pre.v.val, LitTrue ρ p.1.val p.2 ∧ LiveSub E a p.1 ∧ p.1.val < a.nodes.val.length ∧
        LitFlag (wArena a) ρ p.1.val := fun p hp => by
      obtain ⟨st, e⟩ := hpre p hp
      exact ent st _ _ e
    exact ⟨fun p hp => (key p hp).1, fun p hp => (key p hp).2.1,
      wexpandSideAt_of pv' small nov es'.toEnvSide lin src hep fun p hp => (key p hp).2.2.2⟩

/-! ## The decision rule -/

/-- **`DECIDE-SOUND` (c)**: under the run invariant `Ok`, an accepted decision says what the src
condition is. `SrcFreshNone`: the cut route's src environment gives `Fresh` nodes no value. -/
theorem justifiesFails_ok {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} (src : SrcFreshNone V) : JustifiesFails V (Ok S f V) := by
  intro ar ps px d node holds w ar' w' h nov bound
  obtain ⟨pre, wf, nov0⟩ := jframe_forall' _ _ _ _ _ _ _ _ _ h nov bound
  refine ⟨pre, wf, nov0, fun hok hdef => ?_⟩
  obtain ⟨-, awf, lin, dec, eps⟩ := hok
  unfold certcheck_mach.path_check.justifies at h
  cases d with
  | Const =>
    dsimp only at h
    peel_bind h as n with hn
    have hn' := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    cases n
    case BoolC b =>
      ok_inj h
      obtain ⟨hb, rfl, -⟩ := h
      have hb' : b = holds := by simpa using hb
      subst hb'
      right
      unfold denote
      simp [absArena, List.getElem?_map, hn', BeamcProofs.SsaSym.Ext.absNode]
    all_goals simp at h
  | FromTgtWord step rule first count =>
    dsimp only at h
    peel_bind h as o with ho
    cases o with
    | none => simp at h
    | some x =>
    obtain ⟨lit, pol, ep⟩ := x
    dsimp only at h
    peel_bind h as b with hb
    cases b with
    | false => simp at h
    | true =>
    simp only [if_true] at h
    peel_bind h as o1 with hp
    cases o1 with
    | none => simp at h
    | some l =>
    dsimp only at h
    obtain ⟨E, ρ, r, hsome⟩ := (eps _ _ _ _ ho hb).run awf.2 nov lin src hdef
    have hlit := BeamcProofs.CertCheck.WalkRecord.lit_ep_mem ho
    obtain ⟨lt, ll, side⟩ := r.entries l (premises_mem hp)
    obtain ⟨lt1, ll1⟩ := r.lit _ _ _ hlit
    exact (word_rule_sound rule ar ps l node lit holds pol ep w ar' w' f V E ρ h nov ⟨step, pol, hlit⟩
      r.path r.epoch r.sem lt (fun now hn => (r.now now hn).1) lt1 hsome
      ll1 ll (fun now hn => (r.now now hn).2.1) awf
      (fun alv _ now hn => (r.now now hn).2.2 _) (fun alv _ => side _) r.facts).denote_eq r.sem
  | Derive step first count =>
    dsimp only at h
    obtain ⟨lit, pol, ep, ho, hb⟩ := derive_decision_at h
    obtain ⟨E, ρ, r, hsome⟩ := (eps _ _ _ _ ho hb).run awf.2 nov lin src hdef
    exact (BeamcProofs.RouteB.Derive.derive_decision_sound Wexpand.wexpandSoundThm ar ps px step first
      count node holds w ar' w' lit pol ep f V E ρ h nov ho r.path r.epoch r.sem r.entries awf hsome
      dec r.facts).denote_eq r.sem
  | _ => simp at h

/-! ## Contiguous `Small` range in `Switch Exact` (`switch_small_range_taken`) -/

private theorem small_key_eq_iff {key : BeamcCore.Opt.ssa.SwitchKey} {sv : Std.I64} :
    certcheck_mach.path_check.small_key_eq key sv = ok true ↔ key = .Small sv := by
  unfold certcheck_mach.path_check.small_key_eq
  cases key with
  | Small k =>
    constructor
    · intro h; congr; exact of_decide_eq_true (Result.ok_injective h)
    · intro h; cases h; simp
  | Atom _ =>
    constructor
    · intro h; exact (Bool.false_ne_true (Result.ok_injective h)).elim
    · intro h; cases h

private theorem val_ids_eq_loop_spec {a b : Slice BeamcCore.Opt.ssa.ValId}
    (hlen : a.val.length = b.val.length) :
    ∀ (same : Bool) (i : Std.Usize),
      (same = true → i.val ≤ a.val.length ∧
        ∀ k (hk : k < i.val) (ha : k < a.val.length) (hb : k < b.val.length), a.val[k]'ha = b.val[k]'hb) →
      certcheck_mach.path_check.val_ids_eq_loop a b same i = ok true →
      a.val = b.val := by
  intro same i inv h
  unfold certcheck_mach.path_check.val_ids_eq_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun q : Bool × Std.Usize =>
      q.1 = true → q.2.val ≤ a.val.length ∧
      ∀ k (hk : k < q.2.val) (ha : k < a.val.length) (hb : k < b.val.length), a.val[k]'ha = b.val[k]'hb)
    (fun r : Bool => r = true → a.val = b.val)
    ?_ ?_ _ _ inv h rfl
  · rintro ⟨sm, idx⟩ ⟨sm', idx'⟩ inv1 hb hsm'
    unfold certcheck_mach.path_check.val_ids_eq_loop.body at hb
    dsimp only at hb inv1 hsm' ⊢
    cases sm
    · split at hb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have := Result.ok_injective hb; simp at this
      · have := Result.ok_injective hb; simp at this
    · obtain ⟨hle, hpre⟩ := inv1 rfl
      split at hb
      · rename_i hlt
        simp only [↓reduceIte] at hb
        obtain ⟨vi, hvi, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨vi1, hvi1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨sm1, hsm1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨idx1, hidx1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hidx_val : idx1.val = idx.val + 1 := by
          have := UScalar.add_equiv idx 1#usize; rw [hidx1] at this; exact this.2.1
        refine ⟨by have : idx.val < a.val.length := hlt; omega, fun k hk ha hb => ?_⟩
        by_cases hkl : k < idx.val
        · exact hpre k hkl ha hb
        · have hk_eq : k = idx.val := by omega
          subst hk_eq
          have hv_eq : vi = vi1 := by
            split at hsm1
            · rw [hsm'] at hsm1; exact (Bool.false_ne_true (Result.ok_injective hsm1)).elim
            · rename_i hne; exact UScalar.eq_of_val_eq (by simpa using hne)
          have ha_el : a.val[idx.val]'ha = vi := by
            unfold Slice.index_usize at hvi; simp [List.getElem?_eq_getElem hlt] at hvi; exact hvi
          have hb_el : b.val[idx.val]'hb = vi1 := by
            unfold Slice.index_usize at hvi1; simp [List.getElem?_eq_getElem (by omega)] at hvi1; exact hvi1
          rw [ha_el, hb_el, hv_eq]
      · have := Result.ok_injective hb; simp at this
  · rintro ⟨sm, idx⟩ r inv1 hb rfl
    unfold certcheck_mach.path_check.val_ids_eq_loop.body at hb
    dsimp only at hb inv1
    cases sm
    · split at hb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have := Result.ok_injective hb; cases this
      · have := Result.ok_injective hb; cases this
    · obtain ⟨hle, hpre⟩ := inv1 rfl
      split at hb
      · simp only [↓reduceIte] at hb
        obtain ⟨vi, hvi, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨vi1, hvi1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨sm1, hsm1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨idx1, hidx1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        have := Result.ok_injective hb; simp at this
      · rename_i hge
        have : idx.val = a.val.length := by have : ¬ idx.val < a.val.length := hge; omega
        exact List.ext_getElem hlen (fun k hk1 hk2 => hpre k (by omega) hk1 hk2)

private theorem val_ids_eq_iff {a b : Slice BeamcCore.Opt.ssa.ValId} :
    certcheck_mach.path_check.val_ids_eq a b = ok true → a.val = b.val := by
  intro h
  unfold certcheck_mach.path_check.val_ids_eq at h
  dsimp only at h
  split at h
  · exact (Bool.false_ne_true (Result.ok_injective h)).elim
  · rename_i hlen
    have hle : a.val.length = b.val.length := by simpa [Slice.len] using hlen
    exact val_ids_eq_loop_spec hle true 0#usize (fun _ => ⟨Nat.zero_le _, fun k hk => by simp at hk⟩) h

private theorem switch_case_matches_imp {c : BeamcCore.Opt.ssa.SwitchCase} {sv : Std.I64}
    {tgt : BeamcCore.Opt.ssa.BlockId} {args : Slice BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.switch_case_matches c sv tgt args = ok true) :
    c.key = .Small sv ∧ c.target = tgt ∧ c.args.val = args.val := by
  unfold certcheck_mach.path_check.switch_case_matches at h
  obtain ⟨bk, hbk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases bk
  · exact (Bool.false_ne_true (Result.ok_injective h)).elim
  · have hkey : c.key = .Small sv := small_key_eq_iff.mp hbk
    simp only [↓reduceIte] at h
    split at h
    · exact (Bool.false_ne_true (Result.ok_injective h)).elim
    · rename_i ht
      have htgt : c.target = tgt := UScalar.eq_of_val_eq (by simpa using ht)
      have hargs := val_ids_eq_iff h
      refine ⟨hkey, htgt, ?_⟩
      simpa [alloc.vec.Vec.deref, Slice.from_val] using hargs

private theorem small_case_same_edge_spec {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {sv : Std.I64}
    {tgt : BeamcCore.Opt.ssa.BlockId} {args : Slice BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.small_case_same_edge cases sv tgt args = ok true) :
    ∃ j', ∃ hj' : j' < cases.val.length,
      (cases.val[j']'hj').key = .Small sv ∧
      (∀ i (hi : i < j'), (cases.val[i]'(Nat.lt_trans hi hj')).key ≠ .Small sv) ∧
      (cases.val[j']'hj').target = tgt ∧
      (cases.val[j']'hj').args.val = args.val := by
  unfold certcheck_mach.path_check.small_case_same_edge certcheck_mach.path_check.small_case_same_edge_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun q : Bool × Bool × Std.Usize =>
      q.2.2.val ≤ cases.val.length ∧
      (q.1 = false → ∀ i (hi : i < q.2.2.val) (hc : i < cases.val.length), (cases.val[i]'hc).key ≠ .Small sv) ∧
      (q.1 = true → q.2.1 = true →
        ∃ j', ∃ hj' : j' < cases.val.length,
          (cases.val[j']'hj').key = .Small sv ∧
          (∀ i (hi : i < j'), (cases.val[i]'(Nat.lt_trans hi hj')).key ≠ .Small sv) ∧
          (cases.val[j']'hj').target = tgt ∧
          (cases.val[j']'hj').args.val = args.val) ∧
      (q.1 = false → q.2.1 = false))
    (fun r : Bool => r = true →
      ∃ j', ∃ hj' : j' < cases.val.length,
        (cases.val[j']'hj').key = .Small sv ∧
        (∀ i (hi : i < j'), (cases.val[i]'(Nat.lt_trans hi hj')).key ≠ .Small sv) ∧
        (cases.val[j']'hj').target = tgt ∧
        (cases.val[j']'hj').args.val = args.val)
    ?_ ?_ _ _ ?_ h rfl
  · rintro ⟨fd, sm, idx⟩ ⟨fd', sm', idx'⟩ ⟨hle, hnone, hsome, hfs⟩ hb
    unfold certcheck_mach.path_check.small_case_same_edge_loop.body at hb
    dsimp only at hb hle hnone hsome hfs ⊢
    split at hb
    · rename_i hlt
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨sc, hsc, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨sm1, hsm1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨fd1, hfd1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨idx1, hidx1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have hsc_el : cases.val[idx.val]'(by exact hlt) = sc := by
          unfold Slice.index_usize at hsc; simp [List.getElem?_eq_getElem hlt] at hsc; exact hsc
        have hidx_val : idx1.val = idx.val + 1 := by
          have := UScalar.add_equiv idx 1#usize; rw [hidx1] at this; exact this.2.1
        have hidx_lt : idx.val < cases.val.length := hlt
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro hfd_f i hi hc
          by_cases hil : i < idx.val
          · exact hnone rfl i hil hc
          · have hi_eq : i = idx.val := by omega
            subst hi_eq
            have hsc_e : (cases.val[idx.val]'hc) = sc := hsc_el
            rw [hsc_e]
            intro hk
            have : fd1 = true := by
              rw [small_key_eq_iff.mpr hk] at hfd1; exact (Result.ok_injective hfd1).symm
            rw [this] at hfd_f; cases hfd_f
        · intro hfd_t hsm_t
          obtain ⟨hk, ht, ha⟩ := switch_case_matches_imp (hsm_t ▸ hsm1)
          exact ⟨idx.val, hidx_lt, hsc_el.symm ▸ hk, fun i hi => hnone rfl i hi (Nat.lt_trans hi hidx_lt),
            hsc_el.symm ▸ ht, hsc_el.symm ▸ ha⟩
        · intro hfd_f
          cases hsm1_v : sm1
          · rfl
          · obtain ⟨hk, -, -⟩ := switch_case_matches_imp (hsm1_v ▸ hsm1)
            have : fd1 = true := by
              rw [small_key_eq_iff.mpr hk] at hfd1; exact (Result.ok_injective hfd1).symm
            rw [this] at hfd_f; cases hfd_f
      · simp only [↓reduceIte] at hb
        have := Result.ok_injective hb; simp at this
    · have := Result.ok_injective hb; simp at this
  · rintro ⟨fd, sm, idx⟩ r ⟨hle, hnone, hsome, hfs⟩ hb rfl
    unfold certcheck_mach.path_check.small_case_same_edge_loop.body at hb
    dsimp only at hb hle hnone hsome hfs
    split at hb
    · cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨sc, hsc, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨sm1, hsm1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨fd1, hfd1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        obtain ⟨idx1, hidx1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        have := Result.ok_injective hb; simp at this
      · exact hsome rfl (ControlFlow.done.inj (Result.ok_injective (by simpa only [↓reduceIte] using hb)))
    · have hr : sm = true := ControlFlow.done.inj (Result.ok_injective hb)
      cases fd
      · rw [hfs rfl] at hr; cases hr
      · exact hsome rfl hr
  · exact ⟨Nat.zero_le _, fun _ i hi => by simp at hi, fun h => absurd h Bool.false_ne_true, fun _ => rfl⟩

private theorem switch_small_range_taken_loop_spec {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {lo hi : Std.U64} {tgt : BeamcCore.Opt.ssa.BlockId} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hlo_tag : lo.bv &&& 15#64 = 15#64) (hsp_tag : (hi.bv - lo.bv) &&& 15#64 = 0#64)
    (hle_lh : lo.bv ≤ hi.bv)
    (h : certcheck_mach.path_check.switch_small_range_taken_loop cases hi tgt args lo true false = ok true) :
    ∀ (u : Std.U64), lo.bv ≤ u.bv → u.bv ≤ hi.bv → u.bv &&& 15#64 = 15#64 →
      ∃ sv : Std.I64, abi.encode_small sv = ok (some u) ∧
        ∃ j', ∃ hj' : j' < cases.val.length,
          (cases.val[j']'hj').key = .Small sv ∧
          (∀ i (hi : i < j'), (cases.val[i]'(Nat.lt_trans hi hj')).key ≠ .Small sv) ∧
          (cases.val[j']'hj').target = tgt ∧
          (cases.val[j']'hj').args.val = args.val := by
  let Cov (bound : Nat) : Prop :=
    ∀ (u : Std.U64), lo.val ≤ u.val → u.val < bound → u.bv &&& 15#64 = 15#64 →
      ∃ sv : Std.I64, abi.encode_small sv = ok (some u) ∧
        ∃ j', ∃ hj' : j' < cases.val.length,
          (cases.val[j']'hj').key = .Small sv ∧
          (∀ i (hi : i < j'), (cases.val[i]'(Nat.lt_trans hi hj')).key ≠ .Small sv) ∧
          (cases.val[j']'hj').target = tgt ∧
          (cases.val[j']'hj').args.val = args.val
  have hrun : Cov (hi.val + 1) := by
    unfold certcheck_mach.path_check.switch_small_range_taken_loop at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun q : Std.U64 × Bool × Bool =>
        q.2.1 = true →
        q.1.bv &&& 15#64 = 15#64 ∧ lo.val ≤ q.1.val ∧ q.1.val ≤ hi.val ∧
        (q.2.2 = false → Cov q.1.val) ∧
        (q.2.2 = true → Cov (hi.val + 1)))
      (fun r : Bool => r = true → Cov (hi.val + 1))
      ?_ ?_ _ _ ?_ h rfl
    · rintro ⟨cur, ok1, done1⟩ ⟨cur', ok1', done1'⟩ inv hb ok1'_t
      unfold certcheck_mach.path_check.switch_small_range_taken_loop.body at hb
      dsimp only at hb inv ok1'_t ⊢
      cases ok1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have := Result.ok_injective hb; simp at this
      · obtain ⟨hcur_tag, hlo_c, hc_hi, hcov_f, hcov_t⟩ := inv rfl
        cases done1
        · simp only [↓reduceIte, Bool.false_eq_true] at hb
          split at hb
          · rename_i hcur_le
            obtain ⟨i_c, hi_c, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨sv, hsv, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨o_enc, ho_enc, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨b_ne, hb_ne, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            cases b_ne
            · simp only [Bool.false_eq_true, ↓reduceIte] at hb
              obtain ⟨b1, hb1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
              cases b1
              · simp only [Bool.false_eq_true, ↓reduceIte] at hb
                have e := Result.ok_injective hb
                simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                obtain ⟨_, rfl, _⟩ := e; cases ok1'_t
              · simp only [↓reduceIte] at hb
                have henc : abi.encode_small sv = ok (some cur) := by
                  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hb_ne
                  obtain ⟨eq_b, heq_b, hb_ne⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb_ne
                  have heq_t : eq_b = true := by
                    cases eq_b
                    · exact (Bool.false_ne_true (by simpa using Result.ok_injective hb_ne)).elim
                    · rfl
                  subst heq_t
                  cases o_enc with
                  | none =>
                    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                      read_discriminant] at heq_b
                    have := Result.ok_injective heq_b
                    simp at this
                  | some w0 =>
                    have : w0 = cur := of_decide_eq_true (Result.ok_injective (by
                      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                        BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                        core.cmp.impls.PartialEqU64.eq, liftFun2] at heq_b
                      exact heq_b))
                    rwa [this] at ho_enc
                obtain ⟨j', hj', hkey, hfirst, htgt, hargs_v⟩ := small_case_same_edge_spec hb1
                have hargs : (cases.val[j']'hj').args.val = args.val := by
                  simpa [alloc.vec.Vec.deref, Slice.from_val] using hargs_v
                have hmod_of : ∀ (x : Std.U64), x.bv &&& 15#64 = 15#64 → x.val % 16 = 15 := by
                  intro x hx
                  have := congrArg BitVec.toNat hx
                  change x.val &&& 15 = 15 at this
                  rw [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
                  exact this
                have hstep : Cov (cur.val + 16) := fun u hlu huh hut => by
                  by_cases hlt : u.val < cur.val
                  · exact hcov_f rfl u hlu hlt hut
                  · have hu_eq : u = cur := UScalar.eq_of_val_eq (by
                      have := hmod_of u hut; have := hmod_of cur hcur_tag; omega)
                    subst hu_eq
                    exact ⟨sv, henc, j', hj', hkey, hfirst, htgt, hargs⟩
                obtain ⟨diff, hdiff, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                have hdiff_val : diff.val = hi.val - cur.val := by
                  have := UScalar.sub_equiv hi cur; rw [hdiff] at this; have := this.2.1; omega
                split at hb
                · rename_i hlast
                  have e := Result.ok_injective hb
                  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl⟩ := e
                  have hhi_mod : hi.val % 16 = 15 := by
                    have h1 := congrArg BitVec.toNat hsp_tag
                    have h2 := hmod_of lo hlo_tag
                    have hle : lo.val ≤ hi.val := hle_lh
                    have hlt_lo : lo.val < 2^64 := lo.hBounds
                    have hlt_hi : hi.val < 2^64 := hi.hBounds
                    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1
                    have hsub_t : (2^64 - lo.bv.toNat + hi.bv.toNat) % 2^64 = hi.val - lo.val := by
                      change (2^64 - lo.val + hi.val) % 2^64 = hi.val - lo.val; omega
                    rw [hsub_t] at h1
                    change (hi.val - lo.val) &&& 15 = 0 at h1
                    rw [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
                    omega
                  have hhi_eq : hi.val = cur.val := by
                    have hdl : diff.val < 16 := hlast
                    have := hmod_of cur hcur_tag; omega
                  exact ⟨hcur_tag, hlo_c, hc_hi, fun h => absurd h.symm Bool.false_ne_true, fun _ u hlu huh hut =>
                    hstep u hlu (by omega) hut⟩
                · obtain ⟨cur1, hcur1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                  have e := Result.ok_injective hb
                  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl⟩ := e
                  have hcur1_val : cur1.val = cur.val + 16 := by
                    have := UScalar.add_equiv cur 16#u64; rw [hcur1] at this; exact this.2.1
                  have hcur1_tag : BitVec.and cur1.bv 15#64 = 15#64 := by
                    apply BitVec.eq_of_toNat_eq
                    change cur1.val &&& 15 = 15
                    rw [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
                    have := hmod_of cur hcur_tag; omega
                  have hnotlast : ¬ diff.val < 16 := by assumption
                  exact ⟨hcur1_tag, by omega, by omega, fun _ => hcur1_val ▸ hstep,
                    fun h => absurd h Bool.false_ne_true⟩
            · simp only [↓reduceIte] at hb
              have e := Result.ok_injective hb
              simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
              obtain ⟨_, rfl, _⟩ := e; cases ok1'_t
          · have := Result.ok_injective hb; simp at this
        · simp only [↓reduceIte] at hb
          have := Result.ok_injective hb; simp at this
    · rintro ⟨cur, ok1, done1⟩ r inv hb rfl
      unfold certcheck_mach.path_check.switch_small_range_taken_loop.body at hb
      dsimp only at hb inv
      cases ok1
      · have := Result.ok_injective hb; simp at this
      · obtain ⟨hcur_tag, hlo_c, hc_hi, hcov_f, hcov_t⟩ := inv rfl
        cases done1
        · simp only [↓reduceIte, Bool.false_eq_true] at hb
          split at hb
          · obtain ⟨i_c, hi_c, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨sv, hsv, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨o_enc, ho_enc, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨b_ne, hb_ne, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            cases b_ne
            · simp only [Bool.false_eq_true, ↓reduceIte] at hb
              obtain ⟨b1, hb1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
              cases b1
              · simp only [Bool.false_eq_true, ↓reduceIte] at hb
                have := Result.ok_injective hb; simp at this
              · simp only [↓reduceIte] at hb
                obtain ⟨diff, hdiff, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                split at hb
                · have := Result.ok_injective hb; simp at this
                · obtain ⟨cur1, hcur1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
                  have := Result.ok_injective hb; simp at this
            · simp only [↓reduceIte] at hb
              have := Result.ok_injective hb; simp at this
          · rename_i hgt
            exact fun u hlu huh hut => absurd (Nat.lt_of_le_of_lt hc_hi (Nat.lt_of_not_le hgt)) (Nat.lt_irrefl _)
        · exact hcov_t rfl
    · intro _
      exact ⟨hlo_tag, Nat.le_refl _, hle_lh, fun _ u hl hh _ => absurd (Nat.lt_of_le_of_lt hl hh) (Nat.lt_irrefl _),
        fun h => absurd h Bool.false_ne_true⟩
  intro u hl hh ht
  exact hrun u hl (Nat.lt_succ_of_le hh) ht

/-- `switch_small_range_taken` only adds word nodes (`wexpand` + `is_small`). -/
theorem gtw_switch_small_range_taken {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {d : BeamcCore.Opt.certfmt.Decision} {vsym : Std.U32}
    {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {a : Std.Usize} {work : Std.U64}
    {b : Bool} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {work' : Std.U64}
    (h : certcheck_mach.path_check.switch_small_range_taken ar ps px d vsym cases a work =
      ok (b, ar', work')) :
    BeamcProofs.RouteB.Checker.JustifiesFrame.FrW ar ar' := by
  open BeamcProofs.RouteB.Checker.JustifiesFrame in
  unfold certcheck_mach.path_check.switch_small_range_taken at h
  obtain ⟨sc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ok0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases ok0
  · obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact FrW.refl ar
  · dsimp only at h
    cases d
    case FromTgtWord step rule first count =>
      dsimp only at h
      split at h
      · obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact FrW.refl ar
      · obtain ⟨o1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact FrW.refl ar
        | some x1 =>
          obtain ⟨lit, pol, ep⟩ := x1
          dsimp only at h
          obtain ⟨b_ep, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases b_ep with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact FrW.refl ar
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨o2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases o2 with
            | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact FrW.refl ar
            | some preL =>
              dsimp only at h
              obtain ⟨now, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨⟨w, ar1, work1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have f01 : FrW ar ar1 := gtw_wexpand (w, ar1, work1) hw
              simp only [uncurry_apply_pair] at h
              by_cases wne : w = ssa_sym.sym.NONE
              · simp only [wne, ↓reduceIte] at h
                obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f01
              · simp only [wne, ↓reduceIte] at h
                obtain ⟨⟨bsm, ar2⟩, hsm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                simp only [uncurry_apply_pair] at h
                have f12 : FrW ar1 ar2 := gtw_is_small (bsm, ar2) hsm
                have f02 : FrW ar ar2 := f01.trans f12
                cases bsm with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f02
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨o3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  cases o3 with
                  | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f02
                  | some p3 =>
                    obtain ⟨lo, hi⟩ := p3; dsimp only at h
                    obtain ⟨o4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    cases o4 with
                    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f02
                    | some enc_k =>
                      dsimp only at h
                      split at h
                      · obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f02
                      · split at h
                        · obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f02
                        · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                          obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact f02
    all_goals obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Result.ok_injective h); exact FrW.refl ar

private theorem certcheck_encode_small_bv {sv : Std.I64} {u : Std.U64}
    (h : abi.encode_small sv = ok (some u)) :
    BeamcProofs.Spec.IsFixnum sv.val ∧ u.bv = BeamcProofs.Sim.ReprRules.smallWord sv.val := by
  have e1 : (1#i64 <<< 59#i32 : Result Std.I64) = ok 576460752303423488#i64 := rfl
  have e2 : (-. (576460752303423488#i64) : Result Std.I64) = ok (-576460752303423488)#i64 := rfl
  have e3 : (576460752303423488#i64 - 1#i64 : Result Std.I64) = ok 576460752303423487#i64 := rfl
  unfold abi.encode_small at h
  simp (disch := decide) only [e1, e2, e3, bind_ok, abi.SMALL_SHIFT, abi.TAG_SMALL,
    BeamcProofs.ushl_u_ok, lift] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hge hle
      have hu_eq : (⟨(sv.bv.signExtend 64 <<< 4) ||| 15#64⟩ : Std.U64) = u :=
        Option.some.inj (Result.ok_injective h)
      subst hu_eq
      have hmin : (-576460752303423488 : Int) ≤ sv.val := by
        have : ¬ (sv.val < -576460752303423488) := hge; omega
      have hmax : sv.val ≤ 576460752303423487 := by
        have : ¬ (576460752303423487 < sv.val) := hle; omega
      refine ⟨⟨hmin, hmax⟩, ?_⟩
      apply BitVec.eq_of_toNat_eq
      have hsm := BeamcProofs.Sim.ReprRules.toNat_smallWord sv.val
      have h_or15 : ∀ x : Nat, x % 16 = 0 → x ||| 15 = x + 15 := fun x hx => by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        by_cases hi : i < 4
        · interval_cases i <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;> omega
        · have h15 : (15 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
            have h4i : 4 ≤ i := by omega
            have hle : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) h4i
            omega)
          rw [h15, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 2 ^ i = 16 * 2 ^ (i - 4) := by
            rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
          have h16 : (x + 15) / 2 ^ i = x / 2 ^ i := by
            rw [hdiv, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            congr 1; omega
          rw [h16]
      have hsn : (sv.bv.toNat : Int) = sv.val % 2 ^ 64 := by
        have hti : sv.val = if 2 * sv.bv.toNat < 2 ^ 64 then (sv.bv.toNat : Int) else (sv.bv.toNat : Int) - 2 ^ 64 := by
          exact BitVec.toInt_eq_toNat_cond sv.bv
        have := sv.bv.isLt
        split at hti <;> omega
      have hcalc : ((((sv.bv.toNat * 16) % 2 ^ 64) + 15 : Nat) : Int) = (sv.val * 16 + 15) % 2 ^ 64 := by
        push_cast
        have := sv.bv.isLt
        by_cases hneg : sv.val < 0
        · have : (sv.bv.toNat : Int) = sv.val + 2 ^ 64 := by omega
          rw [this]; omega
        · have : (sv.bv.toNat : Int) = sv.val := by omega
          rw [this]; omega
      have hto : ((sv.bv.signExtend 64 <<< 4) ||| 15#64).toNat = ((sv.bv.toNat * 16) % 2 ^ 64) + 15 := by
        have h1 : ((sv.bv.signExtend 64 <<< 4) ||| 15#64).toNat = ((sv.bv.toNat * 16) % 2 ^ 64) ||| 15 := by
          rw [show sv.bv.signExtend 64 = sv.bv from by simp]
          simp [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [h1, h_or15 _ (by omega)]
      change (((sv.bv.signExtend 64 <<< 4) ||| 15#64).toNat : Nat) = (BeamcProofs.Sim.ReprRules.smallWord sv.val).toNat
      omega

private theorem fullRepr_small_eq {h : BeamcProofs.Sim.HeapView} {sv : Std.I64}
    (hfix : BeamcProofs.Spec.IsFixnum sv.val) {vval : BeamcProofs.Spec.FullVal}
    (hr : BeamcProofs.Sim.FullRepr h (BeamcProofs.Sim.ReprRules.smallWord sv.val) vval) :
    vval = .int sv.val := by
  have hmod16 : (BeamcProofs.Sim.ReprRules.smallWord sv.val).toNat % 16 = 15 := by
    have hsm := BeamcProofs.Sim.ReprRules.toNat_smallWord sv.val
    omega
  generalize hword : BeamcProofs.Sim.ReprRules.smallWord sv.val = w at hr hmod16
  cases hr with
  | legacy hl _ =>
    obtain ⟨old, hro, hof⟩ := hl
    generalize hw : BeamcProofs.Sim.wordU w = u at hro
    have hum : u.toNat % 16 = 15 := by
      have := congrArg UInt64.toNat hw; simp [BeamcProofs.Sim.wordU] at this; omega
    cases hro with
    | @small n' hn' =>
      have h1 : ((BeamcProofs.Spec.encodeSmall n').toNat : Int) = (n' * 16 + 15) % 2 ^ 64 := by
        have := BeamcProofs.Sim.ReprRules.toNat_smallWord n'
        unfold BeamcProofs.Sim.ReprRules.smallWord at this
        have hlt := (BeamcProofs.Spec.encodeSmall n').toBitVec.isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt)] at this; exact this
      have h2 := BeamcProofs.Sim.ReprRules.toNat_smallWord sv.val
      have h3 : (BeamcProofs.Spec.encodeSmall n').toNat = (BeamcProofs.Sim.ReprRules.smallWord sv.val).toNat := by
        have := congrArg UInt64.toNat hw; simp [BeamcProofs.Sim.wordU, ← hword] at this; omega
      have heq_m : (n' * 16 + 15) % 2 ^ 64 = (sv.val * 16 + 15) % 2 ^ 64 := by
        rw [← h1, ← h2, h3]
      have heq_n : n' = sv.val := by
        unfold BeamcProofs.Spec.IsFixnum at hfix hn'
        have hsub : ((n' - sv.val) * 16) % (2 ^ 64 : Int) = 0 := by
          have : (n' - sv.val) * 16 = (n' * 16 + 15) - (sv.val * 16 + 15) := by omega
          rw [this]
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq_m
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hsub
        have hk0 : k = 0 := by
          by_cases hk1 : k ≤ -1
          · have hle : (n' - sv.val) * 16 ≤ -(2 ^ 64 : Int) := by
              calc (n' - sv.val) * 16 = (2 ^ 64 : Int) * k := hk
                _ ≤ (2 ^ 64 : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hk1 (by decide)
                _ = -(2 ^ 64 : Int) := by decide
            have hgt : -(2 ^ 64 : Int) < (n' - sv.val) * 16 := by
              have h1 : (-576460752303423488 : Int) ≤ n' := hn'.1
              have h2 : sv.val ≤ 576460752303423487 := hfix.2
              omega
            omega
          · by_cases hk2 : 1 ≤ k
            · have hge : (2 ^ 64 : Int) ≤ (n' - sv.val) * 16 := by
                calc (2 ^ 64 : Int) = (2 ^ 64 : Int) * 1 := by decide
                  _ ≤ (2 ^ 64 : Int) * k := Int.mul_le_mul_of_nonneg_left hk2 (by decide)
                  _ = (n' - sv.val) * 16 := hk.symm
              have hlt : (n' - sv.val) * 16 < (2 ^ 64 : Int) := by
                have h1 : n' ≤ 576460752303423487 := hn'.2
                have h2 : (-576460752303423488 : Int) ≤ sv.val := hfix.1
                omega
              omega
            · omega
        subst hk0; omega
      rw [← hof, heq_n]; rfl
    | @atom id _ =>
      have := congrArg UInt64.toNat hw
      simp only [BeamcProofs.Sim.wordU, BeamcProofs.Spec.encodeAtom, UInt64.toNat_ofNat',
        ← hword] at this
      have hlt := (BeamcProofs.Sim.ReprRules.smallWord sv.val).isLt
      rw [Nat.mod_eq_of_lt (by simpa using hlt)] at this
      rw [← hword] at hmod16
      omega
    | nil =>
      have := congrArg UInt64.toNat hw
      simp only [BeamcProofs.Sim.wordU] at this
      have hlt := (BeamcProofs.Sim.ReprRules.smallWord sv.val).isLt
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using hlt)] at this
      have hnil : BeamcProofs.Spec.termNil.toNat = 27 := rfl
      rw [← hword] at hmod16
      omega
    | @pid n _ =>
      have := congrArg UInt64.toNat hw
      simp only [BeamcProofs.Sim.wordU, BeamcProofs.Spec.encodePid, UInt64.toNat_ofNat',
        ← hword] at this
      have hlt := (BeamcProofs.Sim.ReprRules.smallWord sv.val).isLt
      rw [Nat.mod_eq_of_lt (by simpa using hlt)] at this
      rw [← hword] at hmod16
      omega
    | cons hp _ _ _ _ _ =>
      have := congrArg UInt64.toNat hw
      simp [BeamcProofs.Sim.wordU, UInt64.toNat_ofNat'] at this; omega
    | tuple hp _ _ _ _ =>
      have := congrArg UInt64.toNat hw
      simp [BeamcProofs.Sim.wordU, UInt64.toNat_ofNat'] at this; omega
    | float hp _ _ _ =>
      have := congrArg UInt64.toNat hw
      simp [BeamcProofs.Sim.wordU, UInt64.toNat_ofNat'] at this; omega
    | bignum hp _ _ _ _ _ _ =>
      have := congrArg UInt64.toNat hw
      simp [BeamcProofs.Sim.wordU, UInt64.toNat_ofNat'] at this; omega
  | _ =>
    all_goals
      exfalso
      simp only [BitVec.toNat_ofNat] at hmod16
      omega

private theorem listN_eq_of_toList {α : Type} {n m : Nat} {a : Aeneas.Data.ListN.ListN α n}
    {b : Aeneas.Data.ListN.ListN α m} (h : a.toList = b.toList) : n = m ∧ HEq a b := by
  induction a generalizing m b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, .rfl⟩
    | cons _ _ => simp [Aeneas.Data.ListN.ListN.toList] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [Aeneas.Data.ListN.ListN.toList] at h
    | cons y ys =>
      simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨rfl, hh⟩ := ih ht
      cases hh; exact ⟨rfl, .rfl⟩

/-- **`switch_small_range_taken` frame + soundness** (same pattern as `justifiesFails_ok`):
uses `Wexpand.wexpandSoundThm` + `WexpandAlive.liveVals_of_alive` directly (zero `AllocWord.Ctx` /
`heap0 % 8` premise). -/
theorem swRangeOk_ok {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} (src : SrcFreshNone V) : SwRangeOk S f V := by
  intro ar ps px d vsym cases a work ar' work' h nov bound
  have fr : BeamcProofs.RouteB.Checker.JustifiesFrame.FrW ar ar' :=
    gtw_switch_small_range_taken h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2.1⟩
  have nov0 : ar.overflow = false := by
    cases ha : ar.overflow
    · rfl
    · rw [fr.1.2 ha] at nov; cases nov
  refine ⟨g.absPre, absWF_wordGrow g, nov0, fun fin q hq => Ok.growWords g fin.1 fin.2.1 fin.2.2 hq,
    fun hok' hlane vval hv => ?_⟩
  unfold certcheck_mach.path_check.switch_small_range_taken at h
  obtain ⟨sc, hsc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ok0, hok0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases ok0 with
  | none => exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
  | some k =>
    dsimp only at h
    cases d
    case FromTgtWord step rule first count =>
      dsimp only at h
      split at h
      · exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
      · obtain ⟨o1, ho1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases o1 with
        | none => exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
        | some x1 =>
          obtain ⟨lit, pol, ep⟩ := x1
          dsimp only at h
          obtain ⟨b_ep, hb_ep, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases b_ep
          · exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
          · simp only [↓reduceIte] at h
            obtain ⟨o2, ho2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases o2 with
            | none => exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
            | some preL =>
              dsimp only at h
              obtain ⟨now, hnow, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨alive, halv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨⟨w, ar1, work1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              simp only [uncurry_apply_pair] at h
              by_cases wne : w = ssa_sym.sym.NONE
              · simp only [wne, ↓reduceIte] at h
                exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
              · simp only [wne, ↓reduceIte] at h
                obtain ⟨⟨bsm, ar2⟩, hsm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                simp only [uncurry_apply_pair] at h
                cases bsm
                · simp only [Bool.false_eq_true, ↓reduceIte] at h
                  exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
                · simp only [↓reduceIte] at h
                  obtain ⟨o3, ho3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                  cases o3 with
                  | none => exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
                  | some p3 =>
                    obtain ⟨lo, hi⟩ := p3
                    dsimp only at h
                    obtain ⟨o4, ho4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                    cases o4 with
                    | none => exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
                    | some enc_k =>
                      dsimp only at h
                      split at h
                      · exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
                      · split at h
                        · exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim
                        · obtain ⟨ok_lp, hlp, hret⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                          obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective hret)
                          obtain ⟨-, awf', lin', -, eps⟩ := hok'
                          have hlit := BeamcProofs.CertCheck.WalkRecord.lit_ep_mem ho1
                          have f12 := BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_is_small (true, ar') hsm
                          have nov1 : ar1.overflow = false := by
                            cases e : ar1.overflow
                            · rfl
                            · rw [f12.1.2 e] at nov; cases nov
                          obtain ⟨E, ρ, r, _⟩ := (eps _ _ _ _ ho1 hb_ep).run awf'.2 nov lin' src (.inr (by rw [hv]; rfl))
                          obtain ⟨lt, ll, side⟩ := r.entries preL (premises_mem ho2)
                          obtain ⟨lt1, ll1⟩ := r.lit _ _ _ hlit
                          obtain ⟨ltNow, _, sideNow⟩ := r.now now hnow
                          have g12 : BeamcProofs.RouteB.Cut.Wexpand.Grows ar1 ar' :=
                            BeamcProofs.RouteB.Cut.Wexpand.is_small_grows hsm
                          have ⟨hlo_tag, hle_lh, hsp_tag, hin, _⟩ :=
                            small_range_lit_spec ho3 (BeamcProofs.RouteB.Cut.Wexpand.Grows.refl ar') r.path lt1
                          have ⟨hlo_w, hhi_w⟩ := hin rfl
                          have hsm_tag := (BeamcProofs.RouteB.Cut.Wexpand.is_small_sound r.path nov hsm).2 rfl
                            (BeamcProofs.RouteB.Cut.Wexpand.Grows.refl ar') wne lt |>.1
                          let u : Std.U64 := UScalar.ofNatCore (ρ w.val).toNat (ρ w.val).isLt
                          have hubv : u.bv = ρ w.val := BitVec.eq_of_toNat_eq rfl
                          obtain ⟨sv, henc, j', hj', hkey, hfirst, htgt, hargs⟩ :=
                            switch_small_range_taken_loop_spec hlo_tag hsp_tag hle_lh hlp u
                              (hubv.symm ▸ hlo_w) (hubv.symm ▸ hhi_w) (hubv.symm ▸ hsm_tag)
                          have ⟨ha, hsc_eq'⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsc
                          have hsc_eq : cases.val[a.val]'ha = sc := hsc_eq'.symm
                          have hlive_v : BeamcProofs.RouteB.Cut.Word.LiveVals E ar' vsym :=
                            BeamcProofs.RouteB.Cut.Wexpand.liveVals_of_alive awf'.2 hw wne g12
                              (fun u hu => r.facts.alive alive halv u (by
                                rw [← BeamcProofs.Ssa.deref_val alive]; exact hu))
                          have hvl_term : valLane vval = .Term := by
                            obtain ⟨t, ht_lane, ht_eq⟩ := Option.map_eq_some_iff.mp hlane
                            have htT : t = .Term := by
                              cases t <;> simp only [BeamcProofs.SsaSym.valTypeCode] at ht_eq <;>
                                cases ht_eq; rfl
                            subst htT
                            exact r.sem.denoteTyped vsym.val .Term vval ht_lane hv
                          have hrep : BeamcProofs.Sim.FullRepr E.view (ρ w.val) vval := by
                            have hl_repr := BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm
                              f V E ρ ar' now (alloc.vec.Vec.deref alive) ep nov r.path r.epoch r.sem ltNow
                              awf' (sideNow (alloc.vec.Vec.deref alive)) ar vsym work w ar1 work' hw wne g12.1 nov1 hlive_v vval hv
                            rw [hvl_term] at hl_repr; exact hl_repr
                          have hv_eq : vval = .int sv.val := by
                            obtain ⟨hfix, hsw⟩ := certcheck_encode_small_bv henc
                            have hw_small : ρ w.val = BeamcProofs.Sim.ReprRules.smallWord sv.val := by
                              rw [← hubv]; exact hsw
                            rw [hw_small] at hrep
                            exact fullRepr_small_eq hfix hrep
                          refine ⟨sv, hv_eq, j', hj', ha, hkey, hfirst, hsc_eq.symm ▸ htgt, ?_⟩
                          cases hsc_eq
                          have hv_eq_a : (cases.val[j']'hj').args.val = (cases.val[a.val]'ha).args.val := hargs
                          cases e1 : (cases.val[j']'hj').args with
                          | mk s1 =>
                            cases e2 : (cases.val[a.val]'ha).args with
                            | mk s2 =>
                              simp only [e1, e2] at hv_eq_a
                              cases s1 with | mk len1 lst1 bnd1 =>
                              cases s2 with | mk len2 lst2 bnd2 =>
                              obtain ⟨rfl, hh⟩ := listN_eq_of_toList hv_eq_a
                              cases hh; rfl
    all_goals exact (Bool.false_ne_true (Prod.mk.inj (Result.ok_injective h)).1).elim

/-- **`bool_val_justified` soundness**: under the run invariant `Ok`, an accepted `W_I64_CMP`
decision on a `ValType::Bool` `Node::Val(v)` says what the src condition is. -/
theorem bool_val_justified_ok {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} (src : SrcFreshNone V) :
    ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false ∧
      (Ok S f V ar' ps →
        ((denoteFails (absArena ar') V node.val).isSome ∨ (denote (absArena ar') V node.val).isSome) →
        denoteFails (absArena ar') V node.val = some holds ∨
        denote (absArena ar') V node.val = some (.bool holds)) := by
  intro ar ps d node holds w ar' w' h nov bound
  have fr : BeamcProofs.RouteB.Checker.JustifiesFrame.FrW ar ar' :=
    BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_bool_val_justified _ h
  have g : WordGrow ar ar' := ⟨fr.1.1, fr.2.1⟩
  refine ⟨g.absPre, absWF_wordGrow g, ?_, ?_⟩
  · by_contra ho
    have hov : ar.overflow = true := by simpa using ho
    exact absurd (fr.1.2 hov) (by rw [nov]; decide)
  intro hok hdef
  obtain ⟨-, awf, lin, -, eps⟩ := hok
  unfold certcheck_mach.path_check.bool_val_justified at h
  cases d with
  | FromTgtWord step rule first count =>
    dsimp only at h
    by_cases hr : rule = certcheck_word.W_I64_CMP
    swap
    · rw [if_pos (by simp [hr])] at h; simp at h
    rw [if_neg (by simp [hr])] at h
    peel_bind h as n with hn
    cases n with
    | Val v =>
      dsimp only at h
      peel_bind h as v1 with hv1
      by_cases hvlt : v1 >= alloc.vec.Vec.len f.val_types
      · rw [if_pos hvlt] at h; simp at h
      rw [if_neg hvlt] at h
      peel_bind h as vt with hvt
      peel_bind h as bne with hbne
      cases bne with
      | true => simp at h
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      peel_bind h as o with ho
      cases o with
      | none => simp at h
      | some x =>
      obtain ⟨lit, pol, ep⟩ := x
      dsimp only at h
      peel_bind h as b1 with hb1
      cases b1 with
      | false => simp at h
      | true =>
      simp only [↓reduceIte] at h
      peel_bind h as alive with halive
      peel_bind h as now with hnow
      peel_bind h as ⟨wa, ar1, work1⟩ with hwa
      by_cases hwan : wa = ssa_sym.sym.NONE
      · simp [hwan] at h
      simp [hwan] at h
      peel_bind h as b2 with hb2
      cases b2 with
      | false => simp at h
      | true =>
      simp only [↓reduceIte] at h
      peel_bind h as ⟨zero, ar2⟩ with hz
      peel_bind h as ⟨one, ar3⟩ with ho1
      peel_bind h as i1 with hi1
      peel_bind h as ⟨b3, ar4⟩ with hls3
      have hi1_eq : i1 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hi1; ok_inj hi1; exact hi1.symm
      obtain ⟨E0, ρ, pv0, hep, vs0, es, al0, nowOk, ent, cmp, ltOk⟩ := eps _ _ _ _ ho hb1
      let E : WEnv := fillVal V ar' E0
      have pv' : PathVal (wArena ar') E ρ := fillVal_pathVal pv0
      have vs' : ValSem f V ar' E := fillVal_valSem vs0
      have es' : EnvSpan S V ps.gc_epochs.val E := es.keep rfl rfl rfl rfl fun _ _ h => h
      obtain ⟨ltNow, llNow, _, _⟩ := nowOk now hnow
      have hlit := BeamcProofs.CertCheck.WalkRecord.lit_ep_mem ho
      obtain ⟨lt1, ll1, _⟩ := ent _ _ _ hlit
      have hnode := BeamcProofs.CertCheck.ArenaOk.get_ok hn
      have hnode' : ar'.nodes.val[node.val]? = some (.Val v) := prefix_get fr.1.1 hnode
      have hget' : (absArena ar')[node.val]? = some (.val v.val) := by
        simp [absArena, List.getElem?_map, hnode', BeamcProofs.SsaSym.Ext.absNode]
      have hbool_vt : vt = .Bool := by
        cases vt <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          ssa.ValType.Insts.CoreCmpPartialEqValType.eq, read_discriminant,
          BeamcCore.Opt.ssa.ValType.read_discriminant] at hbne ⊢
      have hv1_val : v1.val = v.val := by
        have e := Result.ok_injective hv1
        simpa using (congrArg (·.val) e).symm
      have hden_val : ∃ bv, denote (absArena ar') V node.val = some (.bool bv) := by
        rcases hdef with hf | hd
        · cases hdf : denoteFails (absArena ar') V node.val with
          | none => rw [hdf] at hf; simp at hf
          | some fb =>
            obtain ⟨o, x, y, hn'⟩ := fails_of_denoteFails hdf
            rw [hnode'] at hn'; cases hn'
        · cases hd' : denote (absArena ar') V node.val with
          | none => rw [hd'] at hd; simp at hd
          | some wv =>
            have hv_lane : BeamcProofs.SsaSym.laneOf f (absArena ar') node.val = some .Bool := by
              simp only [BeamcProofs.SsaSym.laneOf, hget']
              obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
              rw [← hv1_val, List.getElem?_eq_getElem hlt, ← e, hbool_vt]
            have hvt_eq := vs'.denoteTyped node.val .Bool wv hv_lane hd'
            cases wv <;> simp [BeamcProofs.SsaSym.valLane] at hvt_eq
            case bool bv => exact ⟨bv, rfl⟩
      obtain ⟨bv, hbv⟩ := hden_val
      have g3_fr : BeamcProofs.RouteB.Checker.JustifiesFrame.FrW ar3 ar' := by
        cases b3 with
        | true => simp at h; obtain ⟨rfl, -⟩ := h; exact BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_lit_says _ hls3
        | false =>
          simp at h
          peel_bind h as i2 with hi2
          peel_bind h as ⟨b4, ar5⟩ with hls4
          have f34 := BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_lit_says _ hls3
          have f45 := BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_lit_says _ hls4
          cases b4 with
          | true => simp at h; obtain ⟨rfl, -⟩ := h; exact f34.trans f45
          | false =>
            simp at h
            peel_bind h as ⟨b5, ar6⟩ with hls5
            have f56 := BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_lit_says _ hls5
            cases b5 with
            | true => simp at h; obtain ⟨rfl, -⟩ := h; exact (f34.trans f45).trans f56
            | false =>
              simp at h
              peel_bind h as ⟨b6, ar7⟩ with hls6
              have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, -⟩ := e
              exact ((f34.trans f45).trans f56).trans (BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_lit_says _ hls6)
      have f23_fr := BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_imm _ ho1
      have g2_fr := f23_fr.trans g3_fr
      have f12_fr := BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_imm _ hz
      have g1_fr := f12_fr.trans g2_fr
      have hnov1 : ar1.overflow = false := by
        by_contra ho; exact absurd (g1_fr.1.2 (by simpa using ho)) (by rw [nov]; decide)
      have hrep_wa : ρ wa.val = if bv then 1#64 else 0#64 := by
        have hal : ∀ u ∈ (alloc.vec.Vec.deref alive).val, E.live u.val := by
          intro u hu
          exact (al0 alive halive u (by simpa using hu)).1
        have hlive : LiveVals E ar' node :=
          Wexpand.liveVals_of_alive awf.2 hwa hwan ⟨g1_fr.1.1, g1_fr.1.2⟩ hal
        have hside : WexpandSideAt f V E ρ ar' now (alloc.vec.Vec.deref alive) ep :=
          wexpandSideAt_of (f := f) (pathVal_epoch pv' ep.val) awf.2 nov
            (es'.at_ (y := ep.val) ⟨by rw [show E.epoch = ep.val from hep], fun g _ => by rw [show E.epoch = ep.val from hep]; omega⟩) lin src
            rfl (nowOk now hnow).2.2.2 (alloc.vec.Vec.deref alive)
        have hwx := Wexpand.wexpandSoundThm f V E ρ ar' now (alloc.vec.Vec.deref alive) ep
          nov pv' hep vs' ltNow awf hside ar node w wa ar1 work1 hwa hwan g1_fr.1.1 hnov1 hlive (.bool bv) hbv
        cases bv <;> simpa [BeamcProofs.Sim.LaneRepr, BeamcProofs.SsaSym.valLane] using hwx
      have hzero_val : ρ zero.val = 0#64 := by
        unfold ssa_sym.sym.Arena.imm at hz
        obtain ⟨-, gr, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hz
        have hnd : ar2.nodes.val[zero.val]? = some (.Imm 0#u64) :=
          gr.resolve_left (by by_contra ho; exact absurd (g2_fr.1.2 (by simpa using ho)) (by rw [nov]; decide))
        rw [pv'.imm _ _ (by rw [wArena_get, prefix_get g2_fr.1.1 hnd]; rfl)]; rfl
      have hone_val : ρ one.val = 1#64 := by
        unfold ssa_sym.sym.Arena.imm at ho1
        obtain ⟨-, gr, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok ho1
        have hnd : ar3.nodes.val[one.val]? = some (.Imm 1#u64) :=
          gr.resolve_left (by by_contra ho; exact absurd (g3_fr.1.2 (by simpa using ho)) (by rw [nov]; decide))
        rw [pv'.imm _ _ (by rw [wArena_get, prefix_get g3_fr.1.1 hnd]; rfl)]; rfl
      have finish : bv = holds := by
        cases b3 with
        | true =>
          simp at h
          obtain ⟨rfl, -⟩ := h
          rw [hi1_eq] at hls3
          have hc := lit_says_true hls3 nov (List.prefix_refl _) pv' (by decide) rfl lt1
          rw [hrep_wa, hzero_val] at hc
          cases bv <;> cases holds <;> simp [BeamcProofs.Sim.cmpCond] at hc ⊢
        | false =>
          simp at h
          peel_bind h as i2 with hi2
          peel_bind h as ⟨b4, ar5⟩ with hls4
          have hi2_eq : i2 = 1#u8 := by simp only [ssa_sym.sym.cond_code] at hi2; ok_inj hi2; exact hi2.symm
          cases b4 with
          | true =>
            simp at h
            obtain ⟨rfl, -⟩ := h
            rw [hi2_eq] at hls4
            have hc := lit_says_true hls4 nov (List.prefix_refl _) pv' (by decide) rfl lt1
            rw [hrep_wa, hzero_val] at hc
            cases bv <;> cases holds <;> simp [BeamcProofs.Sim.cmpCond] at hc ⊢
          | false =>
            simp at h
            peel_bind h as ⟨b5, ar6⟩ with hls5
            cases b5 with
            | true =>
              simp at h
              obtain ⟨rfl, -⟩ := h
              rw [hi1_eq] at hls5
              have hc := lit_says_true hls5 nov (List.prefix_refl _) pv' (by decide) rfl lt1
              rw [hrep_wa, hone_val] at hc
              cases bv <;> cases holds <;> simp [BeamcProofs.Sim.cmpCond] at hc ⊢
            | false =>
              simp at h
              peel_bind h as ⟨b6, ar7⟩ with hls6
              have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, -⟩ := e
              rw [hi2_eq] at hls6
              have hc := lit_says_true hls6 nov (List.prefix_refl _) pv' (by decide) rfl lt1
              rw [hrep_wa, hone_val] at hc
              cases bv <;> cases holds <;> simp [BeamcProofs.Sim.cmpCond] at hc ⊢
      exact .inr (by rw [hbv, finish])
    | _ => simp at h
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
