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
import BeamcProofs.Spec.FullValueOrder

namespace BeamcProofs.Sim.ReprRules

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Spec.FullVal


/-! ## Primary tags -/

/-- The primary tag (`w & 3`) of a word representing `v`: smalls, atoms, `[]` and this node's pids
and ports are immediates (3), a cons cell is a list pointer (1), every other represented value is
boxed (2), external pids and ports (node `extNode m ≠ 0`, `FullRepr.entity`) included. -/
def reprTag : FullVal → Nat
  | .int n => if fixMin ≤ n ∧ n ≤ fixMax then 3 else 2
  | .atom _ => 3
  | .nil => 3
  | .pid e => if e.node = 0 then 3 else 2
  | .port e => if e.node = 0 then 3 else 2
  | .cons _ _ => 1
  | _ => 2

/-- `exactEq` only relates values of one tag. -/
theorem reprTag_of_exactEq {v v' : FullVal} (h : v.exactEq v' = true) : reprTag v = reprTag v' := by
  cases v <;> cases v' <;> rw [FullVal.exactEq.eq_def] at h <;> simp at h <;>
    first | rfl | (subst h; rfl)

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
    simp only [FullVal.ofVal, reprTag, ite_true]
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
  | closure al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl
  | flatMap al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl
  | hamtMap al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl
  | exportFun al lt => rw [ptr_mod4 (k := 2) al lt (by decide)]; rfl
  | entity al lt r =>
    rw [ptr_mod4 (k := 2) al lt (by decide)]; cases r <;> simp [reprTag, extNode]
  | port hn => rw [bv_port_toNat hn]; simp [reprTag] <;> omega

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

private theorem mapSortedPairs_append :
    ∀ {l r : List (FullVal × FullVal)}, MapSortedPairs l → MapSortedPairs r → MapSortedPairs (l ++ r)
  | [], _, _, hr => hr
  | (_, _) :: _, _, ⟨hk, hv, hl⟩, hr => ⟨hk, hv, mapSortedPairs_append hl hr⟩

private theorem zip_mapSorted :
    ∀ {ks vs : List FullVal}, MapSortedList ks → MapSortedList vs → MapSortedPairs (ks.zip vs)
  | [], _, _, _ => by simp [MapSortedPairs]
  | _ :: _, [], _, _ => by simp [MapSortedPairs]
  | _ :: _, _ :: _, ⟨hk, hks⟩, ⟨hv, hvs⟩ => ⟨hk, hv, zip_mapSorted hks hvs⟩

/-! A represented value is map-sorted: a map denotes its canonical binding list (`canonPairs`). -/
mutual
theorem FullRepr.mapSorted {h : HeapView} :
    ∀ {w : BitVec 64} {v : FullVal}, FullRepr h w v → MapSorted v
  | _, _, .legacy r _ => by
    obtain ⟨o, _, rfl⟩ := r
    exact ofVal_mapSorted o
  | _, _, .binary .. => by simp [MapSorted]
  | _, _, .subBinary .. => by simp [MapSorted]
  | _, _, .cons _ _ _ _ rh rt => ⟨FullRepr.mapSorted rh, FullRepr.mapSorted rt⟩
  | _, _, .tuple _ _ _ _ es => by simp only [MapSorted]; exact FullReprElems.mapSorted es
  | _, _, .closure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cs => by
    simp only [MapSorted]; exact FullReprElems.mapSorted cs
  | _, _, .flatMap _ _ _ _ _ _ _ ks vs _ _ => by
    simp only [MapSorted]
    exact ⟨canonPairs_asc _, canonPairs_sorted
      (zip_mapSorted (FullReprElems.mapSorted ks) (FullReprElems.mapSorted vs))⟩
  | _, _, .hamtMap _ _ _ _ _ _ _ _ kids _ => by
    simp only [MapSorted]
    exact ⟨canonPairs_asc _, canonPairs_sorted (HamtKids.mapSorted kids)⟩
  | _, _, .exportFun .. => by simp [MapSorted, MapSortedList]
  | _, _, .entity _ _ r => by cases r <;> simp [MapSorted]
  | _, _, .port .. => by simp [MapSorted]

theorem FullReprElems.mapSorted {h : HeapView} :
    ∀ {a : Nat} {es : List FullVal}, FullReprElems h a es → MapSortedList es
  | _, _, .nil => trivial
  | _, _, .cons _ re rs => ⟨FullRepr.mapSorted re, FullReprElems.mapSorted rs⟩

theorem HamtKids.mapSorted {h : HeapView} :
    ∀ {path slots : List Nat} {a c : Nat} {es : List (FullVal × FullVal)},
      HamtKids h path slots a c es → MapSortedPairs es
  | _, _, _, _, _, .nil => trivial
  | _, _, _, _, _, .leaf _ _ _ _ _ rk rv _ rs =>
    ⟨FullRepr.mapSorted rk, FullRepr.mapSorted rv, HamtKids.mapSorted rs⟩
  | _, _, _, _, _, .node _ _ _ n rs => mapSortedPairs_append (HamtNode.mapSorted n) (HamtKids.mapSorted rs)

theorem HamtNode.mapSorted {h : HeapView} :
    ∀ {path : List Nat} {q : Nat} {es : List (FullVal × FullVal)},
      HamtNode h path q es → MapSortedPairs es
  | _, _, _, .inner _ _ _ _ _ ks => HamtKids.mapSorted ks
  | _, _, _, .collision _ _ _ _ _ _ ps => HamtPairs.mapSorted ps

theorem HamtPairs.mapSorted {h : HeapView} :
    ∀ {a : Nat} {es : List (FullVal × FullVal)}, HamtPairs h a es → MapSortedPairs es
  | _, _, .nil => trivial
  | _, _, .cons _ _ rk rv rs => ⟨FullRepr.mapSorted rk, FullRepr.mapSorted rv, HamtPairs.mapSorted rs⟩
end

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
  | _, _, .closure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cs => by
    rw [FullVal.exactEq.eq_def]; simp only [beq_self_eq_true, Bool.true_and]
    exact FullReprElems.exactEqList_self cs
  | _, _, r@(.flatMap ..) => (exactEq_iff _ _ (FullRepr.mapSorted r) (FullRepr.mapSorted r)).mpr rfl
  | _, _, r@(.hamtMap ..) => (exactEq_iff _ _ (FullRepr.mapSorted r) (FullRepr.mapSorted r)).mpr rfl
  | _, _, .exportFun .. => by
    rw [FullVal.exactEq.eq_def]; simp [FullVal.exactEqList]
  | _, _, .entity _ _ r => by cases r <;> rw [FullVal.exactEq.eq_def] <;> simp
  | _, _, .port .. => by rw [FullVal.exactEq.eq_def]; simp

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

/-! ## `W_EXACT_EQ_IMM`: one immediate operand -/

/-- The word representing an immediate value (`reprTag v = 3`): a small integer, an atom, `[]`
or a local pid (`encodeSmall` / `encodeAtom` / `termNil` / `encodePid`). -/
def immWordOf : FullVal → UInt64
  | .int n => encodeSmall n
  | .atom id => encodeAtom id
  | .nil => termNil
  | .pid e => encodePid e.id
  | .port e => encodePort e.id
  | _ => 0

/-- **An immediate value has exactly one representing word** (an integer that fits is never a
bignum: `RefinesVal.bignum` carries `¬ IsFixnum n`). -/
theorem imm_word {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v)
    (t : reprTag v = 3) : wordU w = immWordOf v := by
  cases r with
  | legacy r hc =>
    obtain ⟨o, ro, rfl⟩ := r
    generalize wordU w = u at ro ⊢
    cases ro with
    | small => rfl
    | atom => rfl
    | nil => rfl
    | pid => rfl
    | cons => simp [FullVal.ofVal, isCell] at hc
    | tuple => simp [FullVal.ofVal, isCell] at hc
    | float => simp [FullVal.ofVal, reprTag] at t
    | @bignum p n limbs al lt hn =>
      simp only [FullVal.ofVal, reprTag] at t
      split at t
      · rename_i hf; exact absurd hf hn
      · cases t
  | binary => simp [reprTag] at t
  | subBinary => simp [reprTag] at t
  | cons => simp [reprTag] at t
  | tuple => simp [reprTag] at t
  | closure => simp [reprTag] at t
  | flatMap => simp [reprTag] at t
  | hamtMap => simp [reprTag] at t
  | exportFun => simp [reprTag] at t
  | entity _ _ r => cases r <;> simp [reprTag, extNode] at t
  | port hn => exact wordU_port hn

/-- `=:=` on an immediate value is equality. -/
theorem exactEq_imm_eq {v v' : FullVal} (h : v.exactEq v' = true) (t : reprTag v = 3) : v = v' := by
  cases v <;> cases v' <;> rw [FullVal.exactEq.eq_def] at h <;> simp [reprTag] at h t ⊢ <;> exact h

/-- **`W_EXACT_EQ_IMM`.** When either word is an immediate (`w & 3 = 3`), the two represented
values are exactly equal (`=:=`) iff the words are equal: an immediate value has one word, and
`=:=` keeps the primary tag (`tag_exact`). -/
theorem imm_exactEq_iff {h : HeapView} {w1 w2 : BitVec 64} {v1 v2 : FullVal}
    (r1 : FullRepr h w1 v1) (r2 : FullRepr h w2 v2)
    (hi : w1 &&& 3#64 = 3#64 ∨ w2 &&& 3#64 = 3#64) :
    v1.exactEq v2 = true ↔ w1 = w2 := by
  constructor
  · intro e
    have tag := tag_exact r1 r2 e
    have i1 : w1 &&& 3#64 = 3#64 := by
      rcases hi with hi | hi
      · exact hi
      · rw [tag]; exact hi
    have t1 : reprTag v1 = 3 := by
      have hr := fullRepr_tag r1
      rw [i1] at hr
      have lt : reprTag v1 < 4 := by unfold reprTag; split <;> (try split) <;> omega
      have := congrArg BitVec.toNat hr
      simp at this
      omega
    have ev := exactEq_imm_eq e t1
    subst ev
    have hw := (imm_word r1 t1).trans (imm_word r2 t1).symm
    apply BitVec.eq_of_toNat_eq
    rw [← toNat_wordU w1, ← toNat_wordU w2, hw]
  · rintro rfl
    rw [FullRepr.functional r1 r2]
    exact FullRepr.exactEq_self r2

/-- `==` / `/=` decided false on the equality: `eq` is `false`, `ne` is `true`. -/
def nonExactFalseTruth : ExtCmp → Option Bool
  | .eq => some false
  | .ne => some true
  | _ => none

private theorem and3_eq_three_left {wa wb : BitVec 64} (hi : (wa &&& wb) &&& 3#64 = 3#64) :
    wa &&& 3#64 = 3#64 := by
  ext i
  have h := congrArg (fun x : BitVec 64 => x[i]) hi
  simp only [BitVec.getElem_and] at h ⊢
  cases hc : (3#64 : BitVec 64)[i] <;> simp_all

private theorem and3_eq_three_right {wa wb : BitVec 64} (hi : (wa &&& wb) &&& 3#64 = 3#64) :
    wb &&& 3#64 = 3#64 :=
  and3_eq_three_left (by rw [BitVec.and_comm wb wa]; exact hi)

private theorem reprTag_eq_three_of_and3 {h : HeapView} {w : BitVec 64} {v : FullVal}
    (r : FullRepr h w v) (hi : w &&& 3#64 = 3#64) : reprTag v = 3 := by
  have hr := fullRepr_tag r
  rw [hi] at hr
  have lt : reprTag v < 4 := by unfold reprTag; split <;> (try split) <;> omega
  have := congrArg BitVec.toNat hr
  simp at this
  omega

private theorem bv_eq_of_immWord_eq {h : HeapView} {wa wb : BitVec 64} {va vb : FullVal}
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb)
    (ta : reprTag va = 3) (tb : reprTag vb = 3) (hw : immWordOf va = immWordOf vb) : wa = wb := by
  apply BitVec.eq_of_toNat_eq
  rw [← toNat_wordU wa, ← toNat_wordU wb, imm_word ra ta, imm_word rb tb, hw]

private theorem imm_shape_of_reprTag {v : FullVal} (t : reprTag v = 3) :
    (∃ n, v = .int n) ∨ (∃ id, v = .atom id) ∨ v = .nil ∨
    (∃ e, v = .pid e ∧ e.node = 0) ∨ (∃ e, v = .port e ∧ e.node = 0) := by
  cases v <;> simp [reprTag] at t
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl ⟨_, rfl, t⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, rfl, t⟩)))

/-- **`==` / `/=` on two distinct immediate words** (`((wa & wb) & 3) = 3` and `wa ≠ wb`):
floats and bignums are boxed (primary tag 2), so two distinct immediates are never numerically
equal (`==` is false, `/=` is true). `names.Nodup` separates distinct atom IDs. -/
theorem imm_ne_sound {h : HeapView} {wa wb : BitVec 64} {va vb : FullVal}
    (ra : FullRepr h wa va) (rb : FullRepr h wb vb)
    (hi : (wa &&& wb) &&& 3#64 = 3#64) (hne : wa ≠ wb)
    {names : List String} (hnd : names.Nodup) {op : ExtCmp} {t b : Bool}
    (ht : nonExactFalseTruth op = some t) (hr : ExtCmp.result names va vb op = some b) : b = t := by
  have ta : reprTag va = 3 := reprTag_eq_three_of_and3 ra (and3_eq_three_left hi)
  have tb : reprTag vb = 3 := reprTag_eq_three_of_and3 rb (and3_eq_three_right hi)
  have hneq : va.compareTerm names vb ≠ some .eq := by
    intro heq
    apply hne
    rcases FullVal.compareTerm_imm_same_eq hnd
        (imm_shape_of_reprTag ta) (imm_shape_of_reprTag tb) heq with
      ⟨n, rfl, rfl⟩ | ⟨id, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨ea, eb, rfl, rfl, ha0, hb0, hid⟩ | ⟨ea, eb, rfl, rfl, ha0, hb0, hid⟩
    · exact bv_eq_of_immWord_eq ra rb ta tb rfl
    · exact bv_eq_of_immWord_eq ra rb ta tb rfl
    · exact bv_eq_of_immWord_eq ra rb ta tb rfl
    · exact bv_eq_of_immWord_eq ra rb ta tb (by simp [immWordOf, hid])
    · exact bv_eq_of_immWord_eq ra rb ta tb (by simp [immWordOf, hid])
  cases op <;> simp only [nonExactFalseTruth, Option.some.injEq, reduceCtorEq] at ht <;> subst ht
  · cases hc : va.compareTerm names vb with
    | none => simp [ExtCmp.result, Comparison.test, hc] at hr
    | some o =>
      cases o with
      | eq => exact absurd hc hneq
      | lt | gt => simp [ExtCmp.result, Comparison.test, hc] at hr; exact hr
  · cases hc : va.compareTerm names vb with
    | none => simp [ExtCmp.result, Comparison.test, hc] at hr
    | some o =>
      cases o with
      | eq => exact absurd hc hneq
      | lt | gt => simp [ExtCmp.result, Comparison.test, hc] at hr; exact hr.symm

/-! ## The slow path: `beamrt_bif_cmp` -/

/-- `exact` of the runtime call for each comparison (`term_cmp_rule`: `c ≤ 1`). -/
def cmpExact : ExtCmp → Bool
  | .eqExact | .neExact => true
  | _ => false

/-- **R-RT-BifCmp**, the result contract of `beamrt_bif_cmp(ctx, a, b, exact)` on the terms `va`,
`vb` of its operands: with `exact = 0` the sign of `r` is the term order (whenever it is
defined); with `exact ≠ 0`, `r = 0` iff `=:=`. An explicit premise (no axiom), discharged by the
BifCmp row's `RowSem` (`MachEv.RowSem.termCmp`, `bifCmpResult_of_termCmp`) / V2's `PathVal.termCmp`. -/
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

/-- **The BifCmp row discharges `BifCmpResult`**: a step satisfying `RowSem.termCmp` has operands
representing two terms whose comparison word is the row's, for every name list inside the linked
atom table (`names.length ≤ prog.atomCount`) agreeing with it, the `exact` flag being argument 3
`≠ 0`. -/
theorem bifCmpResult_of_termCmp {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace}
    {w₁ : W} (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    (names : List String) (hlen : names.length ≤ prog.atomCount)
    (hn : ∀ i n, names[i]? = some n → n = prog.atomName i) :
    ∃ va vb, FullRepr (MachEv.heapView arch prog s) (arch.arg s.m 1) va ∧
      FullRepr (MachEv.heapView arch prog s) (arch.arg s.m 2) vb ∧
      BifCmpResult names (decide (arch.arg s.m 3 ≠ 0)) va vb (s'.m.regs arch.retReg) := by
  obtain ⟨-, -, -, va, vb, ra, rb, ord, ex⟩ := h
  refine ⟨va, vb, ra, rb, ⟨fun e o ho => ?_, fun e => ?_⟩⟩
  · have z : arch.arg s.m 3 = 0 := by simpa using e
    exact ⟨(ord z names hlen hn o ho).1, (ord z names hlen hn o ho).2.1⟩
  · have nz : arch.arg s.m 3 ≠ 0 := by simpa using e
    exact (ex nz).1

end BeamcProofs.Sim.ReprRules
