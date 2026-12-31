import BeamcProofs.Spec.FullValue

namespace BeamcProofs.Spec.FullVal

/-- Finite binary64 values scaled by 2^1074, the denominator of the
smallest subnormal. The same scale can represent every Erlang integer. -/
private def scaledFloat (bits : UInt64) : Option Int :=
  let word := bits.toNat
  let exponent := (word >>> 52) &&& 2047
  let fraction := word &&& (2 ^ 52 - 1)
  if exponent = 2047 then none
  else
    let magnitude := Int.ofNat (if exponent = 0 then fraction else
      (2 ^ 52 + fraction) <<< (exponent - 1))
    some (if word.testBit 63 then -magnitude else magnitude)

private def rank : FullVal → Option Nat
  | .int _ | .floatBits _ => some 0
  | .atom _ => some 1
  | .ref _ => some 2
  | .fn .. => some 3
  | .port _ => some 4
  | .pid _ => some 5
  | .tuple _ => some 6
  | .record .. => some 7
  | .map _ => some 8
  | .nil => some 9
  | .cons .. => some 10
  | .bitstring _ => some 11
  | _ => none

private def thenCompare (first : Ordering) (rest : Unit → Option Ordering) : Option Ordering :=
  if first = .eq then rest () else some first

private def lex (cmp : α → α → Option Ordering) : List α → List α → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | a :: as, b :: bs => do
    let order ← cmp a b
    thenCompare order (fun _ => lex cmp as bs)

private def atoms (names : List String) (a b : Nat) : Option Ordering :=
  if a = b then some .eq else do
    return compare (← names[a]?) (← names[b]?)

/-- The nodes of two entities: `0` is this node, `m + 1` the node atom `m` (`Sim/FullRepr.lean`
`extNode`). Two other nodes compare by name; this node's name is not part of the value, so this
node against another is left undefined. -/
private def nodes (names : List String) : Nat → Nat → Option Ordering
  | 0, 0 => some .eq
  | a + 1, b + 1 => atoms names a b
  | _, _ => none

private def compareWithFuel (names : List String) : Nat → FullVal → FullVal → Option Ordering
  | 0, _, _ => none
  | n + 1, lhs, rhs => do
    let lhsRank ← rank lhs
    let rhsRank ← rank rhs
    let recur := compareWithFuel names n
    thenCompare (compare lhsRank rhsRank) fun _ => do
      match lhs, rhs with
      | .int a, .int b => some (compare a b)
      | .floatBits a, .floatBits b => return compare (← scaledFloat a) (← scaledFloat b)
      | .int a, .floatBits b => return compare (a * 2 ^ 1074) (← scaledFloat b)
      | .floatBits a, .int b => return compare (← scaledFloat a) (b * 2 ^ 1074)
      | .atom a, .atom b => atoms names a b
      -- beamrt `term.rs` `cmp_ident` (OTP `utils.c`): pids by serial, number, node, creation;
      -- ports by node, creation, number.
      | .pid a, .pid b =>
        thenCompare ((compare a.serial b.serial).then (compare a.id b.id)) fun _ => do
          thenCompare (← nodes names a.node b.node) fun _ => some (compare a.creation b.creation)
      | .port a, .port b =>
        thenCompare (← nodes names a.node b.node) fun _ =>
          some ((compare a.creation b.creation).then (compare a.id b.id))
      | .cons head tail, .cons head' tail' =>
        thenCompare (← recur head head') fun _ => recur tail tail'
      | .tuple elems, .tuple elems' =>
        thenCompare (compare elems.length elems'.length) fun _ => lex recur elems elems'
      | .bitstring a, .bitstring b => lex (fun a b => some (compare a b)) a.bits b.bits
      | .nil, .nil => some .eq
      -- OTP 29.1.2 `erts_cmp_compound` (`utils.c:1878-1953`): module, name,
      -- the exported flag (false first), field count, the keys in definition
      -- order, then the values in definition order.
      | .record m n v fields, .record m' n' v' fields' =>
        let exported : RecordVisibility → Nat
          | .privateFields => 0
          | .exportedFields => 1
        thenCompare (← atoms names m m') fun _ => do
          thenCompare (← atoms names n n') fun _ =>
            thenCompare (compare (exported v) (exported v')) fun _ =>
              thenCompare (compare fields.length fields'.length) fun _ => do
                thenCompare (← lex (atoms names) (fields.map Prod.fst) (fields'.map Prod.fst))
                  fun _ => lex recur (fields.map Prod.snd) (fields'.map Prod.snd)
      | _, _ => if lhs.exactEq rhs then some .eq else none

mutual

private def comparisonDepth : FullVal → Nat
  | .cons h t => 1 + max (comparisonDepth h) (comparisonDepth t)
  | .tuple elems => 1 + comparisonDepthList elems
  | .record _ _ _ fields => 1 + comparisonDepthFields fields
  | _ => 1

private def comparisonDepthList : List FullVal → Nat
  | [] => 0
  | value :: values => max (comparisonDepth value) (comparisonDepthList values)

private def comparisonDepthFields : List (Nat × FullVal) → Nat
  | [] => 0
  | (_, value) :: fields => max (comparisonDepth value) (comparisonDepthFields fields)

end

/-- Standard term order for the represented numeric and structural terms.
Unrepresented order metadata, such as the creation data for distinct funs,
leaves the comparison undefined. -/
def compareTerm (names : List String) (lhs rhs : FullVal) : Option Ordering :=
  compareWithFuel names (comparisonDepth lhs) lhs rhs

/-- Two records that differ only in the exported flag are distinct, and the
private one orders first (OTP 29.1.2 `utils.c:1181`, `utils.c:1878-1953`). -/
theorem record_exported_flag_distinguishes :
    (FullVal.record 0 1 .privateFields []).exactEq (.record 0 1 .exportedFields []) = false ∧
    compareTerm ["m", "r"] (.record 0 1 .privateFields []) (.record 0 1 .exportedFields []) =
      some .lt := by
  constructor
  · unfold FullVal.exactEq; rfl
  · first | rfl | decide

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

private theorem nodes_self (names : List String) (a : Nat) (o : Ordering)
    (h : nodes names a a = some o) : o = .eq := by
  cases a with
  | zero => unfold nodes at h; simp at h; exact h.symm
  | succ a => unfold nodes at h; exact atoms_self names a o h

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
      cases v
      case pid i =>
        dsimp only at h'
        refine thenCompare_eq h' (by simp [Ordering.then]) fun o h => ?_
        cases hn : nodes names i.node i.node with
        | none => simp [hn] at h
        | some d =>
          obtain rfl := nodes_self names _ d hn
          simp [hn, thenCompare] at h <;> (cases h; rfl)
      all_goals simp at h'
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
      case port i => exact bind_then h' (nodes_self names _) (fun o h => by simp at h; exact h.symm)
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

private theorem nat_compare_eq_iff (a b : Nat) : compare a b = .eq ↔ a = b := by
  change compareOfLessAndEq a b = .eq ↔ a = b
  unfold compareOfLessAndEq
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] <;> omega

private theorem str_compare_eq_of_eq {a b : String} (h : compare a b = .eq) : a = b := by
  have : compare a b = compare a.toUTF8 b.toUTF8 := rfl
  exact Std.LawfulEqOrd.eq_of_compare h

private theorem thenCompare_ne_eq {first : Ordering} {rest : Unit → Option Ordering} {o : Ordering}
    (hf : first ≠ .eq) (h : thenCompare first rest = some o) : o ≠ .eq := by
  unfold thenCompare at h
  rw [if_neg hf] at h
  cases h
  exact hf

private theorem nodup_getElem_eq : ∀ {α : Type} {l : List α} (_ : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | _, [], _, i, _, hi, _, _ => by simp at hi
  | _, _ :: xs, _, 0, 0, _, _, _ => rfl
  | _, x :: xs, hnd, 0, j + 1, _, hj, heq => by
    have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (l := xs) (by simpa using hj)) hnot
  | _, x :: xs, hnd, i + 1, 0, hi, _, heq => by
    have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (l := xs) (by simpa using hi)) hnot
  | _, _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have ⟨_, hrest⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_eq hrest (by simpa using hi) (by simpa using hj) heq)

/-- Distinct atom IDs never compare equal when `names` has no duplicates. -/
private theorem atoms_ne_eq {names : List String} (hnodup : names.Nodup)
    {a b : Nat} (hne : a ≠ b) {o : Ordering} (h : atoms names a b = some o) : o ≠ .eq := by
  unfold atoms at h
  rw [if_neg hne] at h
  cases ha : names[a]? with
  | none => simp [ha] at h
  | some sa =>
    cases hb : names[b]? with
    | none => simp [ha, hb] at h
    | some sb =>
      simp [ha, hb] at h
      subst h
      intro heq
      have hsa_eq : sa = sb := str_compare_eq_of_eq heq
      subst hsa_eq
      obtain ⟨hal, hga⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hbl, hgb⟩ := List.getElem?_eq_some_iff.mp hb
      exact hne (nodup_getElem_eq hnodup hal hbl (hga.trans hgb.symm))

/-- If one operand is not a tuple and the other is, `compareTerm` never returns `some .eq`. -/
theorem compareTerm_not_tuple_ne_eq (names : List String) {u : FullVal} {vs : List FullVal}
    (hnt : ∀ ws, u ≠ .tuple ws) :
    (∀ o, u.compareTerm names (.tuple vs) = some o → o ≠ .eq) ∧
    (∀ o, (FullVal.tuple vs).compareTerm names u = some o → o ≠ .eq) := by
  constructor
  · intro o ho
    unfold compareTerm at ho
    cases hd : comparisonDepth u with
    | zero => rw [hd] at ho; unfold compareWithFuel at ho; simp at ho
    | succ n =>
      rw [hd] at ho
      unfold compareWithFuel at ho
      cases u <;> simp only [rank, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at ho
      case tuple ws => exact (hnt ws rfl).elim
      all_goals first | exact thenCompare_ne_eq (by decide) ho | cases ho
  · intro o ho
    unfold compareTerm at ho
    have hd : comparisonDepth (.tuple vs) = (comparisonDepthList vs).succ := by
      simp [comparisonDepth, Nat.add_comm]
    rw [hd] at ho
    unfold compareWithFuel at ho
    cases u <;> simp only [rank, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at ho
    case tuple ws => exact (hnt ws rfl).elim
    all_goals first | exact thenCompare_ne_eq (by decide) ho | cases ho

/-- Tuples of different lengths never compare equal under `compareTerm`. -/
theorem compareTerm_tuple_len_ne (names : List String) {ws vs : List FullVal}
    (hne : ws.length ≠ vs.length) {o : Ordering}
    (h : (FullVal.tuple ws).compareTerm names (.tuple vs) = some o) : o ≠ .eq := by
  unfold compareTerm at h
  have hd : comparisonDepth (.tuple ws) = (comparisonDepthList ws).succ := by
    simp [comparisonDepth, Nat.add_comm]
  rw [hd] at h
  unfold compareWithFuel at h
  have h6 : compare (6 : Nat) 6 = .eq := (nat_compare_eq_iff 6 6).mpr rfl
  have hce : compare ws.length vs.length ≠ .eq := fun e => hne ((nat_compare_eq_iff _ _).mp e)
  simp only [rank, Option.bind_eq_bind, Option.bind_some, thenCompare, h6, ↓reduceIte] at h
  rw [if_neg hce] at h
  cases h
  exact hce

private theorem lex_ne_eq_of_getElem {α} {cmp : α → α → Option Ordering} :
    ∀ (ws vs : List α) (k : Nat) (hk : k < ws.length) (hlen : ws.length = vs.length),
      (∀ o, cmp (ws[k]'hk) (vs[k]'(by omega)) = some o → o ≠ .eq) →
      ∀ o, lex cmp ws vs = some o → o ≠ .eq
  | [], _, k, hk, _, _, _, _ => by simp at hk
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | w :: ws, v :: vs, 0, hk, hlen, hne, o, h => by
    unfold lex at h
    cases hc : cmp w v with
    | none => simp [hc] at h
    | some o' =>
      have ho' : o' ≠ .eq := hne o' (by simpa using hc)
      simp only [hc, Option.bind_eq_bind, Option.bind_some, thenCompare] at h
      simp [ho'] at h; subst h; exact ho'
  | w :: ws, v :: vs, k + 1, hk, hlen, hne, o, h => by
    unfold lex at h
    cases hc : cmp w v with
    | none => simp [hc] at h
    | some o' =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some, thenCompare] at h
      split at h
      · exact lex_ne_eq_of_getElem ws vs k (by simpa using hk) (by simpa using hlen)
          (by simpa using hne) o h
      · cases h; assumption

private theorem compareWithFuel_imm_ne_eq {names : List String} (hnodup : names.Nodup)
    {u v : FullVal}
    (himm : ((∃ id, v = .atom id) ∨ v = .nil) ∨ ((∃ id, u = .atom id) ∨ u = .nil))
    (hne : u ≠ v) :
    ∀ n o, compareWithFuel names n u v = some o → o ≠ .eq := by
  intro n o hcmp
  cases n with
  | zero => unfold compareWithFuel at hcmp; simp at hcmp
  | succ m =>
    unfold compareWithFuel at hcmp
    rcases himm with (⟨id, rfl⟩ | rfl) | (⟨id, rfl⟩ | rfl)
    · cases u <;> simp only [rank, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hcmp
      case atom id' =>
        simp only [show compare (1 : Nat) 1 = .eq from rfl, thenCompare, ↓reduceIte] at hcmp
        exact atoms_ne_eq hnodup (fun e => hne (congrArg FullVal.atom e)) hcmp
      all_goals first | exact thenCompare_ne_eq (by decide) hcmp | cases hcmp
    · cases u <;> simp only [rank, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hcmp
      case nil => exact (hne rfl).elim
      all_goals first | exact thenCompare_ne_eq (by decide) hcmp | cases hcmp
    · cases v <;> simp only [rank, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hcmp
      case atom id' =>
        simp only [show compare (1 : Nat) 1 = .eq from rfl, thenCompare, ↓reduceIte] at hcmp
        exact atoms_ne_eq hnodup (fun e => hne (congrArg FullVal.atom e)) hcmp
      all_goals first | exact thenCompare_ne_eq (by decide) hcmp | cases hcmp
    · cases v <;> simp only [rank, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hcmp
      case nil => exact (hne rfl).elim
      all_goals first | exact thenCompare_ne_eq (by decide) hcmp | cases hcmp

/-- If two equal-length tuples differ at an element where at least one side is `.atom id` or
`.nil` (with `names.Nodup`), `compareTerm` never returns `some .eq`. -/
theorem compareTerm_tuple_elem_imm_ne_eq {names : List String} (hnodup : names.Nodup)
    {ws vs : List FullVal} {k : Nat} (hk : k < ws.length) (hlen : ws.length = vs.length)
    (himm : ((∃ id, vs[k]'(by omega) = .atom id) ∨ vs[k]'(by omega) = .nil) ∨
            ((∃ id, ws[k]'hk = .atom id) ∨ ws[k]'hk = .nil))
    (hne : ws[k]'hk ≠ vs[k]'(by omega))
    {o : Ordering} (h : (FullVal.tuple ws).compareTerm names (.tuple vs) = some o) : o ≠ .eq := by
  unfold compareTerm at h
  have hd : comparisonDepth (.tuple ws) = (comparisonDepthList ws).succ := by
    simp [comparisonDepth, Nat.add_comm]
  rw [hd] at h
  unfold compareWithFuel at h
  have h6 : compare (6 : Nat) 6 = .eq := (nat_compare_eq_iff 6 6).mpr rfl
  have hclen : compare ws.length vs.length = .eq := (nat_compare_eq_iff _ _).mpr hlen
  simp only [rank, Option.bind_eq_bind, Option.bind_some, thenCompare, h6, hclen, ↓reduceIte] at h
  exact lex_ne_eq_of_getElem ws vs k hk hlen
    (compareWithFuel_imm_ne_eq hnodup himm hne _) o h

/-- On any pair of immediate-tagged values (`.int`, `.atom`, `.nil`, local `.pid`, local `.port`),
`compareTerm names u v = some .eq` implies `u` and `v` have the same immediate identity (for
`.atom` using `names.Nodup`; for `.pid`/`.port` same `id`). -/
theorem compareTerm_imm_same_eq {names : List String} (hnodup : names.Nodup)
    {u v : FullVal}
    (hu : (∃ n, u = .int n) ∨ (∃ id, u = .atom id) ∨ u = .nil ∨
          (∃ e, u = .pid e ∧ e.node = 0) ∨ (∃ e, u = .port e ∧ e.node = 0))
    (hv : (∃ n, v = .int n) ∨ (∃ id, v = .atom id) ∨ v = .nil ∨
          (∃ e, v = .pid e ∧ e.node = 0) ∨ (∃ e, v = .port e ∧ e.node = 0))
    (heq : u.compareTerm names v = some .eq) :
    (∃ n, u = .int n ∧ v = .int n) ∨
    (∃ id, u = .atom id ∧ v = .atom id) ∨
    (u = .nil ∧ v = .nil) ∨
    (∃ ea eb, u = .pid ea ∧ v = .pid eb ∧ ea.node = 0 ∧ eb.node = 0 ∧ ea.id = eb.id) ∨
    (∃ ea eb, u = .port ea ∧ v = .port eb ∧ ea.node = 0 ∧ eb.node = 0 ∧ ea.id = eb.id) := by
  unfold compareTerm at heq
  rcases hu with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl | ⟨ea, rfl, ha0⟩ | ⟨ea, rfl, ha0⟩ <;>
  rcases hv with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl | ⟨eb, rfl, hb0⟩ | ⟨eb, rfl, hb0⟩ <;>
  simp only [comparisonDepth, compareWithFuel, rank, Option.bind_eq_bind, Option.bind_some] at heq
  all_goals
    first
    | exact absurd rfl (thenCompare_ne_eq (by decide) heq)
    | skip
  · -- int / int
    simp only [show compare (0 : Nat) 0 = .eq from rfl, thenCompare, ↓reduceIte,
      Option.some.injEq] at heq
    have hab : a = b := by
      cases hc : compare a b with
      | lt => simp [hc] at heq
      | gt => simp [hc] at heq
      | eq =>
        change compareOfLessAndEq a b = .eq at hc
        unfold compareOfLessAndEq at hc
        by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] at hc ⊢
    subst hab; exact .inl ⟨a, rfl, rfl⟩
  · -- atom / atom
    simp only [show compare (1 : Nat) 1 = .eq from rfl, thenCompare, ↓reduceIte] at heq
    by_cases hab : a = b
    · subst hab; exact .inr (.inl ⟨a, rfl, rfl⟩)
    · exact absurd rfl (atoms_ne_eq hnodup hab heq)
  · -- nil / nil
    exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · -- pid / pid
    simp only [show compare (5 : Nat) 5 = .eq from rfl, thenCompare, ↓reduceIte,
      ha0, hb0, nodes] at heq
    split at heq
    · rename_i hsc
      have hid : ea.id = eb.id := by
        cases hs : compare ea.serial eb.serial
        · rw [hs] at hsc; simp [Ordering.then] at hsc
        · rw [hs] at hsc; simp only [Ordering.then] at hsc; exact (nat_compare_eq_iff _ _).mp hsc
        · rw [hs] at hsc; simp [Ordering.then] at hsc
      exact .inr (.inr (.inr (.inl ⟨ea, eb, rfl, rfl, ha0, hb0, hid⟩)))
    · rename_i hne_sc
      exact absurd (Option.some.inj heq) hne_sc
  · -- port / port
    simp only [show compare (4 : Nat) 4 = .eq from rfl, thenCompare, ↓reduceIte,
      ha0, hb0, nodes, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at heq
    have hid : ea.id = eb.id := by
      cases hc : compare ea.creation eb.creation
      · rw [hc] at heq; simp [Ordering.then] at heq
      · rw [hc] at heq; simp only [Ordering.then] at heq; exact (nat_compare_eq_iff _ _).mp heq
      · rw [hc] at heq; simp [Ordering.then] at heq
    exact .inr (.inr (.inr (.inr ⟨ea, eb, rfl, rfl, ha0, hb0, hid⟩)))

end BeamcProofs.Spec.FullVal
