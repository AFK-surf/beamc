/-
# L2 rule `W_TERM_CMP` and its word facts TAG-EXACT / LIT-NONIMM (`certcheck_mach.rs`)

The term-comparison decision `Cmp(OP_CMP + c)(a, b)` (`c` = `cmp_code`: `=:=`, `=/=`, `==`, `/=`,
`<`, `>=`) is justified by `W_TERM_CMP` from one of four target paths (`word_rule`'s `W_TERM_CMP`
arm). The two-smalls path is `R_TERM_ORDER` (`rule_term_order`, B3) and the immediate-constant
path is `W_EXACT_EQ_IMM` (B3); this file states the other two, as word facts lifted to `FullRepr`
in the shape of `Sim/ReprRules/Small.lean`:

* **Slow path** (`term_cmp_rule`): the sign test of `beamrt_bif_cmp`'s result word `r` against 0
  (`<` / `>=`: `slt r 0`; the four equalities: `r = 0`). The runtime row R-RT-BifCmp is the
  explicit premise `BifCmpResult` (no axiom); `term_cmp_sound`: whenever the source comparison
  has a result, it is the target's decision.
* **Inline fast paths** (`term_eq_fast_rule`, `mach::equality_tests`):
  - equal words are equal terms (`eq_word_sound`; `FullRepr.functional`, `exactEq` /
    `compareTerm` reflexive on represented values);
  - **TAG-EXACT** (`tag_exact`): exactly equal values have the same primary tag in any two
    representations; so different tags (`(wa ^ wb) & 3 ≠ 0`) decide `=:=` false
    (`tags_ne_sound`). No TCB row: `RefinesVal.bignum` carries `¬ IsFixnum n`, so an integer has
    one tag (small: 3, bignum: 2); floats are always boxed;
  - **LIT-NONIMM** (`lit_nonimm`, `LitNonImm`): a word representing a non-immediate value is not
    an immediate (`w & 3 ≠ 3`); an immediate word against a literal-pool word decides `=:=` false
    (`imm_lit_sound`). That every literal-pool word represents a non-immediate value
    (`LitNonImm E`) is the literal producer's obligation (LitC #1496, `verify/lits.rs`).

The primary tag of a represented value is `reprTag` (`fullRepr_tag`).
-/
import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.SsaSym.DenoteW
import BeamcProofs.Spec.FullSsaSpec
import Batteries.Tactic.OpenPrivate

namespace BeamcProofs.Sim.ReprRules

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Spec.FullVal

open private compareWithFuel thenCompare lex rank atoms scaledFloat from BeamcProofs.Spec.FullCompare

/-! ## Primary tags -/

/-- The primary tag (`w & 3`) of a word representing `v`: smalls, atoms, `[]` and pids are
immediates (3), a cons cell is a list pointer (1), every other represented value is boxed (2). -/
def reprTag : FullVal → Nat
  | .int n => if fixMin ≤ n ∧ n ≤ fixMax then 3 else 2
  | .atom _ => 3
  | .nil => 3
  | .pid _ => 3
  | .cons _ _ => 1
  | _ => 2

/-- `exactEq` only relates values of one tag. -/
theorem reprTag_of_exactEq {v v' : FullVal} (h : v.exactEq v' = true) : reprTag v = reprTag v' := by
  cases v <;> cases v' <;> rw [FullVal.exactEq.eq_def] at h <;> simp at h <;>
    first | rfl | (subst h; rfl)

private theorem thenCompare_eq {first : Ordering} {rest : Unit → Option Ordering} {o : Ordering}
    (h : thenCompare first rest = some o) (hf : first = .eq)
    (hr : ∀ o, rest () = some o → o = .eq) : o = .eq := by
  subst hf; unfold thenCompare at h; simp at h; exact hr o h

private theorem lex_self {α} {cmp : α → α → Option Ordering} :
    ∀ (l : List α), (∀ a ∈ l, ∀ o, cmp a a = some o → o = .eq) →
      ∀ o, lex cmp l l = some o → o = .eq
  | [], _, o, h => by unfold lex at h; simp at h; exact h.symm
  | a :: xs, hl, o, h => by
    unfold lex at h
    cases hc : cmp a a with
    | none => simp [hc] at h
    | some o' =>
      have e := hl a (List.mem_cons_self ..) o' hc
      subst e
      simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
      exact thenCompare_eq h rfl fun o h' =>
        lex_self xs (fun b hb => hl b (List.mem_cons_of_mem _ hb)) o h'

private theorem atoms_self (names : List String) (a : Nat) (o : Ordering) (h : atoms names a a = some o) :
    o = .eq := by
  unfold atoms at h; simp at h; exact h.symm

private theorem bind_then {x : Option Ordering} {rest : Unit → Option Ordering} {o : Ordering}
    (h : (x.bind fun d => thenCompare d rest) = some o) (hx : ∀ o, x = some o → o = .eq)
    (hr : ∀ o, rest () = some o → o = .eq) : o = .eq := by
  cases hxx : x with
  | none => simp [hxx] at h
  | some d => simp only [hxx, Option.bind_some] at h; exact thenCompare_eq h (hx d hxx) hr

private theorem compareWithFuel_self (names : List String) :
    ∀ (n : Nat) (v : FullVal) (o : Ordering), compareWithFuel names n v v = some o → o = .eq
  | 0, _, _, h => by unfold compareWithFuel at h; simp at h
  | n + 1, v, o, h => by
    have ih := compareWithFuel_self names n
    unfold compareWithFuel at h
    cases hr : rank v with
    | none => simp [hr] at h
    | some r =>
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
      refine thenCompare_eq h (by simp) fun o' h' => ?_
      clear h
      cases v <;> simp at h'
      case int => exact h'.symm
      case nil => exact h'.symm
      case floatBits bits =>
        cases hs : scaledFloat bits <;> simp [hs] at h'
        exact h'.symm
      case atom a => exact atoms_self names a o' h'
      case cons hd tl => exact bind_then h' (ih hd) (fun o h => ih tl o h)
      case tuple es => exact thenCompare_eq h' rfl (fun o h => lex_self es (fun a _ => ih a) o h)
      case bitstring s =>
        exact lex_self s.bits (fun a _ o h => by simp at h; exact h.symm) o' h'
      case pid i => exact bind_then h' (atoms_self names _) (fun o h => by simp at h; exact h.symm)
      case port i => exact bind_then h' (atoms_self names _) (fun o h => by simp at h; exact h.symm)
      case record m nm vis fs =>
        exact bind_then h' (atoms_self names m) fun o h =>
          bind_then h (atoms_self names nm) fun o h =>
            thenCompare_eq h rfl fun o h => thenCompare_eq h rfl fun o h =>
              bind_then h (lex_self _ (fun a _ => atoms_self names a)) fun o h =>
                lex_self _ (fun a _ => ih a) o h
      all_goals exact h'.2.symm

/-- The term order puts every value at `eq` with itself, or leaves it undefined. -/
theorem compareTerm_self (names : List String) (v : FullVal) (o : Ordering)
    (h : v.compareTerm names v = some o) : o = .eq :=
  compareWithFuel_self names _ v o h


theorem toNat_wordU (w : BitVec 64) : (wordU w).toNat = w.toNat := by
  unfold wordU; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt w.isLt]

theorem and3_ofNat {w : BitVec 64} {k : Nat} (hk : k < 4) (h : w.toNat % 4 = k) :
    w &&& 3#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  show w.toNat &&& (2 ^ 2 - 1) = k
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact h

private theorem ptr_mod4 {p k : Nat} (al : p % 8 = 0) (lt : p < 2 ^ 64) (hk : k < 8) :
    (BitVec.ofNat 64 (p + k)).toNat % 4 = k % 4 := by
  rw [bv_ptr_toNat al lt hk]; omega

private theorem legacy_mod4 {mem : Mem} {u : UInt64} {o : Val} (r : RefinesVal mem u o)
    (hc : isCell (FullVal.ofVal o) = false) : u.toNat % 4 = reprTag (FullVal.ofVal o) := by
  cases r with
  | @small n hn =>
    unfold IsFixnum at hn
    simp only [FullVal.ofVal, reprTag, hn, and_self, ite_true]
    unfold encodeSmall UInt64.ofInt
    rw [UInt64.toNat_ofNat']
    have h0 : 0 ≤ (n * 16 + 15 : Int) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    omega
  | @atom id hid =>
    simp only [FullVal.ofVal, reprTag]
    unfold encodeAtom; rw [UInt64.toNat_ofNat']; omega
  | nil => decide
  | @pid n hn =>
    simp only [FullVal.ofVal, reprTag]
    unfold encodePid; rw [UInt64.toNat_ofNat']; omega
  | cons => simp [FullVal.ofVal, isCell] at hc
  | tuple => simp [FullVal.ofVal, isCell] at hc
  | @float p bits al lt =>
    simp only [FullVal.ofVal, reprTag]
    rw [UInt64.toNat_ofNat']; omega
  | @bignum p n limbs al lt hn =>
    unfold IsFixnum at hn
    simp only [FullVal.ofVal, reprTag, hn, ite_false]
    rw [UInt64.toNat_ofNat']; omega

/-- **The primary tag of a representation.** -/
theorem fullRepr_tag {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) :
    w &&& 3#64 = BitVec.ofNat 64 (reprTag v) := by
  have hlt : reprTag v < 4 := by unfold reprTag; split <;> (try split) <;> omega
  refine and3_ofNat hlt ?_
  cases r with
  | @legacy _ _ r hc =>
    obtain ⟨o, ro, rfl⟩ := r
    rw [← toNat_wordU]; exact legacy_mod4 ro hc
  | @binary p s al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl
  | @subBinary p q size off root s al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl
  | @cons p hw tw hv tv al lt => rw [ptr_mod4 (k := 1) al lt (by decide)]; rfl
  | @tuple p es al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl

/-- **TAG-EXACT.** Two representations of exactly equal (`=:=`) values have the same primary
tag. -/
theorem tag_exact {h h' : HeapView} {w w' : BitVec 64} {v v' : FullVal} (r : FullRepr h w v)
    (r' : FullRepr h' w' v') (e : v.exactEq v' = true) : w &&& 3#64 = w' &&& 3#64 := by
  rw [fullRepr_tag r, fullRepr_tag r', reprTag_of_exactEq e]

/-- Different primary tags: not exactly equal (the shape `term_eq_fast_rule` reads). -/
theorem exactEq_false_of_tag_ne {h h' : HeapView} {w w' : BitVec 64} {v v' : FullVal}
    (r : FullRepr h w v) (r' : FullRepr h' w' v') (ne : w &&& 3#64 ≠ w' &&& 3#64) :
    v.exactEq v' = false := by
  cases e : v.exactEq v'
  · rfl
  · exact absurd (tag_exact r r' e) ne

/-- The checker's tag test: `(wa ^ wb) & 3 = 0` is equality of the primary tags. -/
theorem xor_and3_eq_zero (wa wb : BitVec 64) :
    (wa ^^^ wb) &&& 3#64 = 0#64 ↔ wa &&& 3#64 = wb &&& 3#64 := by
  have e : (wa ^^^ wb) &&& 3#64 = (wa &&& 3#64) ^^^ (wb &&& 3#64) := by
    ext i; simp [BitVec.getElem_and, BitVec.getElem_xor]; cases wa[i] <;> cases wb[i] <;> simp
  rw [e]; exact BitVec.xor_eq_zero_iff

/-- **LIT-NONIMM**, the word fact: a word representing a non-immediate value is no immediate. -/
theorem lit_nonimm {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (hv : reprTag v ≠ 3) : w &&& 3#64 ≠ 3#64 := by
  rw [fullRepr_tag r]
  intro e
  have := congrArg BitVec.toNat e
  have lt : reprTag v < 4 := by unfold reprTag; split <;> (try split) <;> omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : reprTag v < 2 ^ 64)] at this
  exact hv this

/-- **LIT-NONIMM**, the environment fact the checker relies on: every literal-pool word
(`Literal(n)`) is a list or boxed pointer. Obligation of the literal producer (LitC #1496:
immediates are emitted as `Imm`, `verify/lits.rs`); `litNonImm_of_repr` discharges it from the
pool's representation. -/
def LitNonImm (E : BeamcProofs.SsaSym.W.WEnv) : Prop :=
  ∀ n w, E.literal n = some w → w &&& 3#64 ≠ 3#64

theorem litNonImm_of_repr {E : BeamcProofs.SsaSym.W.WEnv}
    (h : ∀ n w, E.literal n = some w → ∃ v, FullRepr E.view w v ∧ reprTag v ≠ 3) :
    LitNonImm E := by
  intro n w hw
  obtain ⟨v, r, hv⟩ := h n w hw
  exact lit_nonimm r hv

/-! ## Represented values are equal to themselves -/

mutual
theorem FullRepr.exactEq_self {h : HeapView} :
    ∀ {w : BitVec 64} {v : FullVal}, FullRepr h w v → v.exactEq v = true
  | _, _, .legacy r hc => by
    obtain ⟨o, ro, rfl⟩ := r
    generalize wordU _ = u at ro
    cases ro <;> simp [FullVal.ofVal, isCell] at hc ⊢ <;> rw [FullVal.exactEq.eq_def] <;> simp
  | _, _, .binary .. => by rw [FullVal.exactEq.eq_def]; simp
  | _, _, .subBinary .. => by rw [FullVal.exactEq.eq_def]; simp
  | _, _, .cons _ _ _ _ rh rt => by
    rw [FullVal.exactEq.eq_def]; simp [FullRepr.exactEq_self rh, FullRepr.exactEq_self rt]
  | _, _, .tuple _ _ _ _ es => by
    rw [FullVal.exactEq.eq_def]; simp only; exact FullReprElems.exactEqList_self es

theorem FullReprElems.exactEqList_self {h : HeapView} :
    ∀ {a : Nat} {es : List FullVal}, FullReprElems h a es → FullVal.exactEqList es es = true
  | _, _, .nil => by rw [FullVal.exactEqList.eq_def]
  | _, _, .cons _ re rs => by
    rw [FullVal.exactEqList.eq_def]
    simp [FullRepr.exactEq_self re, FullReprElems.exactEqList_self rs]
end

/-! ## The six comparisons -/

open BeamcProofs.Spec.FullSsa in
/-- `ssa_sym::ssa::cmp_code`: `Cmp(OP_CMP + c)`. -/
def extCmpOfCode : Nat → Option FullSsa.ExtCmp
  | 0 => some .eqExact
  | 1 => some .neExact
  | 2 => some .eq
  | 3 => some .ne
  | 4 => some .lt
  | 5 => some .ge
  | _ => none

open BeamcProofs.Spec.FullSsa

/-- Equal words: the equalities hold, the inequalities fail (`term_eq_fast_rule`, `equal`). -/
def eqWordTruth : ExtCmp → Option Bool
  | .eqExact | .eq => some true
  | .neExact | .ne => some false
  | _ => none

/-- **Inline fast path, equal words.** Two equal words are equal terms: whenever the source
comparison has a result, it is `eqWordTruth`. -/
theorem eq_word_sound {h : HeapView} {w : BitVec 64} {va vb : FullVal} (ra : FullRepr h w va)
    (rb : FullRepr h w vb) {names : List String} {op : ExtCmp} {t b : Bool}
    (ht : eqWordTruth op = some t) (hr : ExtCmp.result names va vb op = some b) : b = t := by
  obtain rfl := FullRepr.functional ra rb
  have ex := FullRepr.exactEq_self ra
  cases op <;> simp only [eqWordTruth, Option.some.injEq, reduceCtorEq] at ht <;> subst ht
  case eqExact => simp [ExtCmp.result, ex] at hr; simp_all
  case neExact => simp [ExtCmp.result, Comparison.test, ex] at hr; simp_all
  all_goals
    cases hc : va.compareTerm names va with
    | none => simp [ExtCmp.result, Comparison.test, hc] at hr
    | some o =>
      obtain rfl := compareTerm_self names va o hc
      simp [ExtCmp.result, Comparison.test, hc] at hr; simp_all

/-- `=:=` decided false: `eqExact` is `false`, `neExact` is `true`. -/
def exactFalseTruth : ExtCmp → Option Bool
  | .eqExact => some false
  | .neExact => some true
  | _ => none

theorem exact_false_sound {va vb : FullVal} (e : va.exactEq vb = false) {names : List String}
    {op : ExtCmp} {t b : Bool} (ht : exactFalseTruth op = some t)
    (hr : ExtCmp.result names va vb op = some b) : b = t := by
  cases op <;> simp only [exactFalseTruth, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp [ExtCmp.result, Comparison.test, e] at hr <;> simp_all

/-- **Inline fast path, different tags** (`(wa ^ wb) & 3 ≠ 0`): `=:=` is false. -/
theorem tags_ne_sound {h : HeapView} {wa wb : BitVec 64} {va vb : FullVal}
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb) (ne : (wa ^^^ wb) &&& 3#64 ≠ 0#64)
    {names : List String} {op : ExtCmp} {t b : Bool} (ht : exactFalseTruth op = some t)
    (hr : ExtCmp.result names va vb op = some b) : b = t :=
  exact_false_sound (exactEq_false_of_tag_ne ra rb fun e => ne ((xor_and3_eq_zero wa wb).2 e))
    ht hr

/-- **Inline fast path, immediate against a literal** (`wa & 3 = 3`, `wb` a literal-pool word,
not an immediate by `LitNonImm`): `=:=` is false. Either operand order. -/
theorem imm_lit_sound {h : HeapView} {wa wb : BitVec 64} {va vb : FullVal}
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb) (imm : wa &&& 3#64 = 3#64)
    (lit : wb &&& 3#64 ≠ 3#64) {names : List String} {op : ExtCmp} {t b : Bool}
    (ht : exactFalseTruth op = some t) (hr : ExtCmp.result names va vb op = some b) : b = t :=
  exact_false_sound (exactEq_false_of_tag_ne ra rb fun e => lit (e ▸ imm)) ht hr

theorem lit_imm_sound {h : HeapView} {wa wb : BitVec 64} {va vb : FullVal}
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb) (lit : wa &&& 3#64 ≠ 3#64)
    (imm : wb &&& 3#64 = 3#64) {names : List String} {op : ExtCmp} {t b : Bool}
    (ht : exactFalseTruth op = some t) (hr : ExtCmp.result names va vb op = some b) : b = t :=
  exact_false_sound (exactEq_false_of_tag_ne ra rb fun e => lit (e ▸ imm)) ht hr

/-! ## The slow path: `beamrt_bif_cmp` -/

/-- `exact` of the runtime call for each comparison (`term_cmp_rule`: `c ≤ 1`). -/
def cmpExact : ExtCmp → Bool
  | .eqExact | .neExact => true
  | _ => false

/-- **R-RT-BifCmp**, the result contract of `beamrt_bif_cmp(ctx, a, b, exact)` on the terms `va`,
`vb` of its operands: with `exact = 0` the sign of `r` is the term order (whenever it is
defined); with `exact ≠ 0`, `r = 0` iff `=:=`. An explicit premise (no axiom), discharged by the
BifCmp row's `RowSem` (K2's runtime row family) / V2's `PathVal.termCmp`. -/
structure BifCmpResult (names : List String) (exact : Bool) (va vb : FullVal) (r : BitVec 64) :
    Prop where
  order : exact = false → ∀ o, va.compareTerm names vb = some o →
    r.slt 0#64 = (o == .lt) ∧ (r == 0#64) = (o == .eq)
  exactEq : exact = true → (r == 0#64) = va.exactEq vb

/-- The target's decision for comparison `op` from the result word `r` (`term_cmp_rule`: `<`:
`Lt`; `>=`: not `Lt`; equalities: `Eq`; inequalities: not `Eq`, all against 0). -/
def termCmpDecision : ExtCmp → BitVec 64 → Bool
  | .lt, r => r.slt 0#64
  | .ge, r => !r.slt 0#64
  | .eq, r | .eqExact, r => r == 0#64
  | .ne, r | .neExact, r => !(r == 0#64)

/-- **R_TERM_CMP (`term_cmp_rule`).** With the runtime row's contract, the sign test of the
result word is the source comparison, whenever that has a result. -/
theorem term_cmp_sound {names : List String} {op : ExtCmp} {va vb : FullVal} {r : BitVec 64}
    (row : BifCmpResult names (cmpExact op) va vb r) {b : Bool}
    (hr : ExtCmp.result names va vb op = some b) : b = termCmpDecision op r := by
  cases op
  case eqExact =>
    have e := row.exactEq rfl
    simp [ExtCmp.result] at hr; simp [termCmpDecision, e, hr]
  case neExact =>
    have e := row.exactEq rfl
    simp [ExtCmp.result, Comparison.test] at hr
    simp only [termCmpDecision, e]
    cases hb : va.exactEq vb <;> simp_all
  all_goals
    cases hc : va.compareTerm names vb with
    | none => simp [ExtCmp.result, Comparison.test, hc] at hr
    | some o =>
      have ⟨hl, he⟩ := row.order rfl o hc
      simp [ExtCmp.result, Comparison.test, hc] at hr
      simp [termCmpDecision, hl, he, ← hr] <;> cases o <;> rfl

end BeamcProofs.Sim.ReprRules
