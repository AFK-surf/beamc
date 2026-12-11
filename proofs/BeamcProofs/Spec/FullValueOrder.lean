/-
The canonical key order of maps (`FullVal.keyCmp`, `FullValue.lean`) is a strict total order
whose equality is `=`: `keyCmp_eq_iff`, `keyCmp_swap`, `keyCmp_lt_trans`. The proof: `lexCmp`
is a lexicographic order on `List Int`, and the encoding `enc` is injective because it is
prefix-free (`enc_append_inj`).
-/
import BeamcProofs.Spec.FullValue

namespace BeamcProofs.Spec.FullVal

/-! ## Lexicographic order -/

theorem lexCmp_eq_iff : ∀ {l l' : List Int}, lexCmp l l' = .eq ↔ l = l'
  | [], [] => by simp [lexCmp]
  | [], _ :: _ => by simp [lexCmp]
  | _ :: _, [] => by simp [lexCmp]
  | a :: as, b :: bs => by
    unfold lexCmp
    by_cases h : a < b
    · simp only [h, ite_true]; simp; omega
    · by_cases e : a = b
      · subst e; simp [lexCmp_eq_iff]
      · simp [h, e]

theorem lexCmp_swap : ∀ (l l' : List Int), lexCmp l' l = (lexCmp l l').swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold lexCmp
    by_cases h : a < b
    · have : ¬ b < a := by omega
      have : ¬ b = a := by omega
      simp [*, Ordering.swap]
    · by_cases e : a = b
      · subst e; simp [lexCmp_swap as bs]
      · have : b < a := by omega
        simp [*, Ordering.swap]

theorem lexCmp_lt_trans : ∀ {l₁ l₂ l₃ : List Int},
    lexCmp l₁ l₂ = .lt → lexCmp l₂ l₃ = .lt → lexCmp l₁ l₃ = .lt
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], [], _, h, _ => by simp [lexCmp] at h
  | _ :: _, [], _, h, _ => by simp [lexCmp] at h
  | [], _ :: _, [], _, h => by simp [lexCmp] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexCmp] at h
  | a :: as, b :: bs, c :: cs, h₁, h₂ => by
    unfold lexCmp at h₁ h₂ ⊢
    by_cases ab : a < b
    · by_cases bc : b < c
      · simp [show a < c by omega]
      · by_cases e : b = c
        · subst e; simp [ab]
        · simp [bc, e] at h₂
    · by_cases e : a = b
      · subst e
        by_cases bc : a < c
        · simp [bc]
        · by_cases e' : a = c
          · subst e'; simp at h₁ h₂ ⊢; exact lexCmp_lt_trans h₁ h₂
          · simp [bc, e'] at h₂
      · simp [ab, e] at h₁

/-! ## The encoding is injective -/

theorem boolCode_inj {a b : Bool} (h : boolCode a = boolCode b) : a = b := by
  cases a <;> cases b <;> simp_all [boolCode]

theorem bits_append_inj : ∀ {l l' : List Bool} {r r' : List Int}, l.length = l'.length →
    l.map boolCode ++ r = l'.map boolCode ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | a :: as, b :: bs, _, _, hl, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨hab, rest⟩ := bits_append_inj (by simpa using hl) h.2
    exact ⟨by rw [boolCode_inj h.1, hab], rest⟩

theorem encEntity_inj {e e' : EntityId} {r r' : List Int}
    (h : encEntity e ++ r = encEntity e' ++ r') : e = e' ∧ r = r' := by
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨a', b', c', d'⟩ := e'
  simp only [encEntity, List.cons_append, List.nil_append, List.cons.injEq, Int.ofNat_inj] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4
  exact ⟨rfl, h5⟩

theorem encFunRef_inj {f f' : FunRef} {r r' : List Int}
    (h : encFunRef f ++ r = encFunRef f' ++ r') : f = f' ∧ r = r' := by
  cases f <;> cases f' <;>
    simp only [encFunRef, List.cons_append, List.nil_append, List.cons.injEq, Int.ofNat_inj] at h <;>
    simp_all

theorem visCode_inj {a b : RecordVisibility} (h : RecordVisibility.code a = RecordVisibility.code b) :
    a = b := by
  cases a <;> cases b <;> simp_all [RecordVisibility.code]

theorem excCode_inj {a b : ExcClass} (h : (a.code : Int) = (b.code : Int)) : a = b := by
  cases a <;> cases b <;> simp_all [ExcClass.code]

mutual

theorem enc_append_inj (v w : FullVal) (r r' : List Int)
    (h : enc v ++ r = enc w ++ r') : v = w ∧ r = r' := by
  cases v <;> cases w <;>
    simp only [enc, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      Int.ofNat_inj, Int.reduceEq, false_and, true_and] at h
  case int.int => exact ⟨by rw [h.1], h.2⟩
  case floatBits.floatBits => exact ⟨by rw [UInt64.toNat_inj.mp h.1], h.2⟩
  case atom.atom => exact ⟨by rw [h.1], h.2⟩
  case nil.nil => exact ⟨rfl, h⟩
  case cons.cons x xs y ys =>
    obtain ⟨rfl, h₁⟩ := enc_append_inj x y _ _ h
    obtain ⟨rfl, rfl⟩ := enc_append_inj xs ys _ _ h₁
    exact ⟨rfl, rfl⟩
  case tuple.tuple es fs =>
    obtain ⟨rfl, rfl⟩ := encList_append_inj es fs r r' (by rw [h.1]) h.2
    exact ⟨rfl, rfl⟩
  case bitstring.bitstring a b =>
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    obtain ⟨rfl, rfl⟩ := bits_append_inj h.1 (by simpa using h.2)
    exact ⟨rfl, rfl⟩
  case map.map es fs =>
    obtain ⟨rfl, rfl⟩ := encPairs_append_inj es fs r r' (by rw [h.1]) h.2
    exact ⟨rfl, rfl⟩
  case fn.fn f es g fs =>
    obtain ⟨rfl, h₁⟩ := encFunRef_inj h
    simp only [List.cons.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := encList_append_inj es fs r r' h₁.1 h₁.2
    exact ⟨rfl, rfl⟩
  case record.record m n vis fs m' n' vis' fs' =>
    obtain ⟨rfl, rfl, hv, hl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := encFields_append_inj fs fs' r r' (by rw [hl]) h
    exact ⟨by rw [visCode_inj hv], rfl⟩
  case pid.pid a b => obtain ⟨rfl, rfl⟩ := encEntity_inj h; exact ⟨rfl, rfl⟩
  case port.port a b => obtain ⟨rfl, rfl⟩ := encEntity_inj h; exact ⟨rfl, rfl⟩
  case ref.ref a b => obtain ⟨rfl, rfl⟩ := encEntity_inj h; exact ⟨rfl, rfl⟩
  case matchCtx.matchCtx => exact ⟨by rw [h.1], h.2⟩
  case rawStacktrace.rawStacktrace c t c' t' =>
    obtain ⟨hc, h₁⟩ := h
    obtain ⟨rfl, rfl⟩ := enc_append_inj t t' r r' h₁
    exact ⟨by rw [excCode_inj (a := c) (b := c') (by rw [hc])], rfl⟩
  case i64.i64 => exact ⟨by rw [Int64.toInt_inj.mp h.1], h.2⟩
  case f64.f64 => exact ⟨by rw [UInt64.toNat_inj.mp h.1], h.2⟩
  case bool.bool => exact ⟨by rw [boolCode_inj h.1], h.2⟩

theorem encList_append_inj : ∀ (l l' : List FullVal) (r r' : List Int), (l.length : Int) = l'.length →
    encList l ++ r = encList l' ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa [encList] using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl; omega
  | _ :: _, [], _, _, hl, _ => by simp at hl; omega
  | v :: vs, w :: ws, r, r', hl, h => by
    simp only [encList, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := enc_append_inj v w _ _ h
    obtain ⟨rfl, rfl⟩ := encList_append_inj vs ws r r' (by simp at hl ⊢; omega) h₁
    exact ⟨rfl, rfl⟩

theorem encPairs_append_inj : ∀ (l l' : List (FullVal × FullVal)) (r r' : List Int),
    (l.length : Int) = l'.length → encPairs l ++ r = encPairs l' ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa [encPairs] using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl; omega
  | _ :: _, [], _, _, hl, _ => by simp at hl; omega
  | (k, v) :: vs, (k', w) :: ws, r, r', hl, h => by
    simp only [encPairs, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := enc_append_inj k k' _ _ h
    obtain ⟨rfl, h₂⟩ := enc_append_inj v w _ _ h₁
    obtain ⟨rfl, rfl⟩ := encPairs_append_inj vs ws r r' (by simp at hl ⊢; omega) h₂
    exact ⟨rfl, rfl⟩

theorem encFields_append_inj : ∀ (l l' : List (Nat × FullVal)) (r r' : List Int),
    (l.length : Int) = l'.length → encFields l ++ r = encFields l' ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, by simpa [encFields] using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl; omega
  | _ :: _, [], _, _, hl, _ => by simp at hl; omega
  | (n, v) :: vs, (n', w) :: ws, r, r', hl, h => by
    simp only [encFields, List.cons_append, List.append_assoc, List.cons.injEq, Int.ofNat_inj] at h
    obtain ⟨rfl, h₁⟩ := h
    obtain ⟨rfl, h₂⟩ := enc_append_inj v w _ _ h₁
    obtain ⟨rfl, rfl⟩ := encFields_append_inj vs ws r r' (by simp at hl ⊢; omega) h₂
    exact ⟨rfl, rfl⟩

end

theorem enc_inj {v w : FullVal} (h : enc v = enc w) : v = w :=
  (enc_append_inj v w [] [] (by simpa using h)).1

/-! ## `keyCmp` is a strict total order whose equality is `=` -/

theorem keyCmp_eq_iff {a b : FullVal} : keyCmp a b = .eq ↔ a = b :=
  ⟨fun h => enc_inj (lexCmp_eq_iff.mp h), fun h => h ▸ lexCmp_eq_iff.mpr rfl⟩

theorem keyCmp_self (a : FullVal) : keyCmp a a = .eq := keyCmp_eq_iff.mpr rfl

theorem keyCmp_swap (a b : FullVal) : keyCmp b a = (keyCmp a b).swap := lexCmp_swap _ _

theorem keyCmp_lt_trans {a b c : FullVal} (h₁ : keyCmp a b = .lt) (h₂ : keyCmp b c = .lt) :
    keyCmp a c = .lt := lexCmp_lt_trans h₁ h₂

theorem keyCmp_lt_irrefl (a : FullVal) : keyCmp a a ≠ .lt := by simp [keyCmp_self]

theorem keyCmp_gt_iff {a b : FullVal} : keyCmp a b = .gt ↔ keyCmp b a = .lt := by
  rw [keyCmp_swap a b]; cases keyCmp a b <;> simp [Ordering.swap]

/-! ## Sorted lists of a strict order -/

section Strict
variable {α : Type} {R : α → α → Prop}

/-- A subset of a strictly sorted list that is itself sorted is a sublist of it. -/
theorem sublist_of_subset_sorted (irr : ∀ a, ¬ R a a) (tr : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → l₁ ⊆ l₂ → l₁.Sublist l₂
  | [], _, _, _, _ => List.nil_sublist _
  | _ :: _, [], _, _, sub => absurd (sub (List.mem_cons_self ..)) (by simp)
  | a :: as, b :: bs, s₁, s₂, sub => by
    rw [List.pairwise_cons] at s₁ s₂
    by_cases e : a = b
    · subst e
      refine (sublist_of_subset_sorted irr tr s₁.2 s₂.2 ?_).cons_cons a
      intro x hx
      rcases List.mem_cons.mp (sub (List.mem_cons_of_mem a hx)) with rfl | h
      · exact absurd (s₁.1 _ hx) (irr _)
      · exact h
    · have ha : a ∈ bs := by
        rcases List.mem_cons.mp (sub (List.mem_cons_self ..)) with h | h
        · exact absurd h e
        · exact h
      have hba := s₂.1 a ha
      refine (sublist_of_subset_sorted irr tr (List.pairwise_cons.mpr s₁) s₂.2 ?_).cons b
      intro x hx
      have hbx : R b x := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact hba
        · exact tr hba (s₁.1 _ h)
      rcases List.mem_cons.mp (sub hx) with rfl | h
      · exact absurd hbx (irr _)
      · exact h

theorem eq_of_subset_sorted (irr : ∀ a, ¬ R a a) (tr : ∀ {a b c}, R a b → R b c → R a c)
    {l₁ l₂ : List α} (s₁ : l₁.Pairwise R) (s₂ : l₂.Pairwise R) (sub : l₁ ⊆ l₂)
    (len : l₁.length = l₂.length) : l₁ = l₂ :=
  (sublist_of_subset_sorted irr tr s₁ s₂ sub).eq_of_length len

end Strict

/-! ## Sorted bindings and canonical values -/

/-- The relation of strictly ascending keys. -/
def KeyLt (a b : FullVal × FullVal) : Prop := keyCmp a.1 b.1 = .lt

theorem keyLt_irrefl (a : FullVal × FullVal) : ¬ KeyLt a a := keyCmp_lt_irrefl a.1

theorem keyLt_trans {a b c : FullVal × FullVal} (h₁ : KeyLt a b) (h₂ : KeyLt b c) : KeyLt a c :=
  keyCmp_lt_trans h₁ h₂

/-- Bindings strictly ascending in `keyCmp`; in particular their keys are distinct. -/
def KeysAsc (es : List (FullVal × FullVal)) : Prop := es.Pairwise KeyLt

theorem keysAsc_iff (l : List (FullVal × FullVal)) :
    KeysAsc l ↔ (l.map Prod.fst).Pairwise (fun a b => keyCmp a b = .lt) := by
  rw [List.pairwise_map]; rfl

theorem KeysAsc.eq_of_subset {l₁ l₂ : List (FullVal × FullVal)} (s₁ : KeysAsc l₁) (s₂ : KeysAsc l₂)
    (sub : l₁ ⊆ l₂) (len : l₁.length = l₂.length) : l₁ = l₂ :=
  eq_of_subset_sorted keyLt_irrefl keyLt_trans s₁ s₂ sub len

/-- In ascending bindings, a binding whose key is the head's is the head. -/
theorem KeysAsc.not_mem_tail {k v : FullVal} {rest : List (FullVal × FullVal)} {w : FullVal}
    (s : KeysAsc ((k, v) :: rest)) : (k, w) ∉ rest := fun h =>
  keyCmp_lt_irrefl k ((List.pairwise_cons.mp s).1 _ h)

mutual
/-- `MapSorted v`: every map inside `v` keeps its bindings strictly ascending in `keyCmp`, the
one representation of its finite bindings. -/
def MapSorted : FullVal → Prop
  | .cons h t => MapSorted h ∧ MapSorted t
  | .tuple es => MapSortedList es
  | .map es => KeysAsc es ∧ MapSortedPairs es
  | .fn _ env => MapSortedList env
  | .record _ _ _ fs => MapSortedFields fs
  | .rawStacktrace _ t => MapSorted t
  | _ => True

def MapSortedList : List FullVal → Prop
  | [] => True
  | v :: vs => MapSorted v ∧ MapSortedList vs

def MapSortedPairs : List (FullVal × FullVal) → Prop
  | [] => True
  | (k, v) :: rest => MapSorted k ∧ MapSorted v ∧ MapSortedPairs rest

def MapSortedFields : List (Nat × FullVal) → Prop
  | [] => True
  | (_, v) :: rest => MapSorted v ∧ MapSortedFields rest
end

theorem MapSortedPairs.of_mem : ∀ {es : List (FullVal × FullVal)}, MapSortedPairs es →
    ∀ {k v}, (k, v) ∈ es → MapSorted k ∧ MapSorted v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k', v') :: rest, ⟨hk, hv, hr⟩, _, _, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨hk, hv⟩
    · exact MapSortedPairs.of_mem hr h

/-! ## Sorted insertion -/

theorem mem_insertKey {key value : FullVal} :
    ∀ {es : List (FullVal × FullVal)} {p : FullVal × FullVal},
      p ∈ insertKey key value es → p = (key, value) ∨ p ∈ es
  | [], _, h => by simp [insertKey] at h; exact .inl h
  | (k, v) :: rest, p, h => by
    unfold insertKey at h
    split at h
    · simp only [List.mem_cons] at h ⊢; exact h
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inr (.inl h)
      · rcases mem_insertKey h with h | h
        · exact .inl h
        · exact .inr (.inr h)

theorem insertKey_asc {key value : FullVal} :
    ∀ {es : List (FullVal × FullVal)}, KeysAsc es → KeysAsc (insertKey key value es)
  | [], _ => by simp [insertKey, KeysAsc]
  | (k, v) :: rest, s => by
    have s' := List.pairwise_cons.mp s
    unfold insertKey
    split
    · next hlt =>
      refine List.pairwise_cons.mpr ⟨?_, s⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hlt
      · exact keyCmp_lt_trans hlt (s'.1 _ hp)
    · next heq =>
      cases keyCmp_eq_iff.mp heq
      exact List.pairwise_cons.mpr ⟨fun p hp => s'.1 p hp, s'.2⟩
    · next hgt =>
      refine List.pairwise_cons.mpr ⟨?_, insertKey_asc s'.2⟩
      intro p hp
      rcases mem_insertKey hp with rfl | hp
      · exact keyCmp_gt_iff.mp hgt
      · exact s'.1 _ hp

theorem insertKey_sorted {key value : FullVal} (hk : MapSorted key) (hv : MapSorted value) :
    ∀ {es : List (FullVal × FullVal)}, MapSortedPairs es → MapSortedPairs (insertKey key value es)
  | [], _ => by simp [insertKey, MapSortedPairs, hk, hv]
  | (k, v) :: rest, ⟨h₁, h₂, h₃⟩ => by
    unfold insertKey
    split
    · exact ⟨hk, hv, h₁, h₂, h₃⟩
    · exact ⟨hk, hv, h₃⟩
    · exact ⟨h₁, h₂, insertKey_sorted hk hv h₃⟩

theorem canonPairs_asc (entries : List (FullVal × FullVal)) : KeysAsc (canonPairs entries) := by
  unfold canonPairs
  suffices ∀ acc, KeysAsc acc → KeysAsc (entries.foldl (fun acc (kv : FullVal × FullVal) =>
      insertKey kv.1 kv.2 acc) acc) from this [] List.Pairwise.nil
  induction entries with
  | nil => exact fun _ h => h
  | cons kv rest ih => exact fun acc h => ih _ (insertKey_asc h)

theorem canonPairs_sorted {entries : List (FullVal × FullVal)} (h : MapSortedPairs entries) :
    MapSortedPairs (canonPairs entries) := by
  unfold canonPairs
  suffices ∀ (l acc : List (FullVal × FullVal)), MapSortedPairs l → MapSortedPairs acc →
      MapSortedPairs (l.foldl (fun acc (kv : FullVal × FullVal) => insertKey kv.1 kv.2 acc) acc) from
    this entries [] h trivial
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    exact fun acc ⟨hk, hv, hr⟩ ha => ih _ hr (insertKey_sorted hk hv ha)

mutual
/-- The legacy values (literals) are map-sorted. -/
theorem ofVal_mapSorted : ∀ v : Val, MapSorted (ofVal v)
  | .int _ | .floatBits _ | .atom _ | .nil | .binary _ | .pid _ => trivial
  | .cons h t => ⟨ofVal_mapSorted h, ofVal_mapSorted t⟩
  | .tuple es => ofVals_mapSorted es
  | .map es => ⟨canonPairs_asc _, canonPairs_sorted (ofPairs_mapSorted es)⟩
  | .fn _ env => ofVals_mapSorted env

theorem ofVals_mapSorted : ∀ vs : List Val, MapSortedList (ofVals vs)
  | [] => trivial
  | v :: vs => ⟨ofVal_mapSorted v, ofVals_mapSorted vs⟩

theorem ofPairs_mapSorted : ∀ es : List (Val × Val), MapSortedPairs (ofPairs es)
  | [] => trivial
  | (k, v) :: rest => ⟨ofVal_mapSorted k, ofVal_mapSorted v, ofPairs_mapSorted rest⟩
end

/-! ## On map-sorted values `=:=` is `=` -/


mutual

theorem exactEq_iff (a b : FullVal) (ha : MapSorted a) (hb : MapSorted b) :
    a.exactEq b = true ↔ a = b := by
  match a, ha with
  | .int _, _ => cases b <;> simp [exactEq]
  | .floatBits _, _ => cases b <;> simp [exactEq]
  | .atom _, _ => cases b <;> simp [exactEq]
  | .nil, _ => cases b <;> simp [exactEq]
  | .bitstring _, _ => cases b <;> simp [exactEq]
  | .pid _, _ => cases b <;> simp [exactEq]
  | .port _, _ => cases b <;> simp [exactEq]
  | .ref _, _ => cases b <;> simp [exactEq]
  | .matchCtx _, _ => cases b <;> simp [exactEq]
  | .i64 _, _ => cases b <;> simp [exactEq]
  | .f64 _, _ => cases b <;> simp [exactEq]
  | .bool _, _ => cases b <;> simp [exactEq]
  | .cons x xs, ha =>
    cases b <;> simp only [exactEq, reduceCtorEq, Bool.false_eq_true]
    case cons y ys =>
      rw [Bool.and_eq_true, exactEq_iff x y ha.1 hb.1, exactEq_iff xs ys ha.2 hb.2]
      simp
  | .tuple es, ha =>
    cases b <;> simp only [exactEq, reduceCtorEq, Bool.false_eq_true]
    case tuple fs => rw [exactEqList_iff es fs ha hb]; simp
  | .map vs, ha =>
    cases b <;> simp only [exactEq, reduceCtorEq, Bool.false_eq_true]
    case map ws =>
      rw [Bool.and_eq_true, beq_iff_eq, equalBindings_iff vs ws ha.2 hb.1 hb.2]
      simp only [FullVal.map.injEq]
      constructor
      · exact fun ⟨len, sub⟩ => KeysAsc.eq_of_subset ha.1 hb.1 sub len
      · rintro rfl; exact ⟨rfl, fun _ h => h⟩
  | .fn f es, ha =>
    cases b <;> simp only [exactEq, reduceCtorEq, Bool.false_eq_true]
    case fn g fs => rw [Bool.and_eq_true, beq_iff_eq, exactEqList_iff es fs ha hb]; simp
  | .record m n v fs, ha =>
    cases b <;> simp only [exactEq, reduceCtorEq, Bool.false_eq_true]
    case record m' n' v' fs' =>
      simp only [Bool.and_eq_true, beq_iff_eq, equalFields_iff fs fs' ha hb, FullVal.record.injEq,
        and_assoc]
  | .rawStacktrace c t, ha =>
    cases b <;> simp only [exactEq, reduceCtorEq, Bool.false_eq_true]
    case rawStacktrace d u =>
      rw [Bool.and_eq_true, decide_eq_true_iff, exactEq_iff t u ha hb]; simp
termination_by (sizeOf a, 0)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega) | omega)

theorem exactEqList_iff (l l' : List FullVal) (hl : MapSortedList l) (hl' : MapSortedList l') :
    exactEqList l l' = true ↔ l = l' := by
  match l, l', hl, hl' with
  | [], [], _, _ => simp [exactEqList]
  | [], _ :: _, _, _ => simp [exactEqList]
  | _ :: _, [], _, _ => simp [exactEqList]
  | v :: vs, w :: ws, ⟨hv, hvs⟩, ⟨hw, hws⟩ =>
    rw [exactEqList, Bool.and_eq_true, exactEq_iff v w hv hw, exactEqList_iff vs ws hvs hws]
    simp
termination_by (sizeOf l, 0)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega) | omega)

theorem equalFields_iff (l l' : List (Nat × FullVal)) (hl : MapSortedFields l)
    (hl' : MapSortedFields l') : equalFields l l' = true ↔ l = l' := by
  match l, l', hl, hl' with
  | [], [], _, _ => simp [equalFields]
  | [], _ :: _, _, _ => simp [equalFields]
  | _ :: _, [], _, _ => simp [equalFields]
  | (n, v) :: vs, (n', w) :: ws, ⟨hv, hvs⟩, ⟨hw, hws⟩ =>
    rw [equalFields, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, exactEq_iff v w hv hw,
      equalFields_iff vs ws hvs hws]
    simp [and_assoc]
termination_by (sizeOf l, 0)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega) | omega)

theorem equalBinding_iff (k v : FullVal) (ws : List (FullVal × FullVal)) (hk : MapSorted k)
    (hv : MapSorted v) (asc : KeysAsc ws) (hws : MapSortedPairs ws) :
    equalBinding k v ws = true ↔ (k, v) ∈ ws := by
  match ws, asc, hws with
  | [], _, _ => simp [equalBinding]
  | (k', v') :: rest, asc, ⟨hk', hv', hrest⟩ =>
    rw [equalBinding]
    by_cases e : k = k'
    · subst e
      have := (exactEq_iff k k hk hk').mpr rfl
      simp only [this, ite_true, exactEq_iff v v' hv hv', List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · exact .inl
      · rintro (h | h)
        · exact h
        · exact absurd h asc.not_mem_tail
    · have : k.exactEq k' = false := by
        cases h : k.exactEq k' with
        | false => rfl
        | true => exact absurd ((exactEq_iff k k' hk hk').mp h) e
      simp only [this, Bool.false_eq_true, ite_false,
        equalBinding_iff k v rest hk hv (List.pairwise_cons.mp asc).2 hrest, List.mem_cons,
        Prod.mk.injEq, e, false_and, false_or]
termination_by (sizeOf k + sizeOf v + 1, sizeOf ws)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega) | omega)

theorem equalBindings_iff (vs ws : List (FullVal × FullVal)) (hvs : MapSortedPairs vs)
    (asc : KeysAsc ws) (hws : MapSortedPairs ws) :
    equalBindings vs ws = true ↔ ∀ p ∈ vs, p ∈ ws := by
  match vs, hvs with
  | [], _ => simp [equalBindings]
  | (k, v) :: rest, ⟨hk, hv, hrest⟩ =>
    rw [equalBindings, Bool.and_eq_true, equalBinding_iff k v ws hk hv asc hws,
      equalBindings_iff rest ws hrest asc hws]
    simp
termination_by (sizeOf vs, 0)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega) | omega)

end

end BeamcProofs.Spec.FullVal
