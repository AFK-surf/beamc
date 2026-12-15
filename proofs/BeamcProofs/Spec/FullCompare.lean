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
      | .pid a, .pid b =>
        thenCompare (← atoms names a.node b.node) fun _ =>
          some ((compare a.serial b.serial).then ((compare a.id b.id).then
            (compare a.creation b.creation)))
      | .port a, .port b =>
        thenCompare (← atoms names a.node b.node) fun _ =>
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

/-- The immediate kinds: smalls, atoms, `[]`, pids (`reprTag 3`). -/
def IsImmKind : FullVal → Prop
  | .int _ | .atom _ | .nil | .pid _ => True
  | _ => False

private theorem string_compare_eq {x y : String} (h : compare x y = .eq) : x = y := by
  first
    | exact Std.compare_eq_eq_iff_eq.mp h
    | exact compare_eq_eq_iff_eq.mp h
    | exact Std.LawfulEqOrd.eq_of_compare h
    | (simp at h; exact h)

/-- Distinct atom indices name distinct strings (the atom table is duplicate-free). -/
def NamesDistinct (names : List String) : Prop :=
  ∀ (i j : Nat) (s : String), names[i]? = some s → names[j]? = some s → i = j

private theorem atoms_eq {names : List String} (hn : NamesDistinct names) {a b : Nat}
    (h : atoms names a b = some .eq) : a = b := by
  unfold atoms at h
  by_cases e : a = b
  · exact e
  · rw [if_neg e] at h
    cases ha : names[a]? with
    | none => simp [ha] at h
    | some sa =>
      cases hb : names[b]? with
      | none => simp [ha, hb] at h
      | some sb =>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
        have hc : compare sa sb = .eq := by simpa [pure] using h
        have hs := string_compare_eq hc
        subst hs
        exact hn a b sa ha hb

private theorem thenCompare_eq' {first : Ordering} {rest : Unit → Option Ordering}
    (h : thenCompare first rest = some .eq) : first = .eq ∧ rest () = some .eq := by
  unfold thenCompare at h
  split at h
  · exact ⟨‹_›, h⟩
  · simp at h; exact absurd h ‹_›

private theorem pid_eq {names : List String} (hn : NamesDistinct names) {x y : EntityId}
    (h : ((atoms names x.node y.node).bind fun d => thenCompare d fun _ =>
      some ((compare x.serial y.serial).then ((compare x.id y.id).then
        (compare x.creation y.creation)))) = some .eq) : x = y := by
  cases hx : atoms names x.node y.node with
  | none => simp [hx] at h
  | some d =>
    simp only [hx, Option.bind_some] at h
    obtain ⟨d0, h⟩ := thenCompare_eq' h
    subst d0
    have hnode := atoms_eq hn hx
    have hc : x.serial = y.serial ∧ x.id = y.id ∧ x.creation = y.creation := by
      first
        | exact ⟨Nat.compare_eq_eq.mp h.1, Nat.compare_eq_eq.mp h.2.1, Nat.compare_eq_eq.mp h.2.2⟩
        | (simp only [Option.some.injEq, Ordering.then_eq_eq, Nat.compare_eq_eq] at h; exact h)
        | (have h' := Option.some.inj h
           simp only [Ordering.then_eq_eq, Nat.compare_eq_eq] at h'; exact h')
        | (simp at h ⊢; omega)
    obtain ⟨e1, e2, e3⟩ := hc
    cases x; cases y
    simp_all

/-- **Equal order on immediates is exact equality** (B3, rule `AX_IMM_ARITH`): with distinct atom
names, two immediates the standard order calls equal are `=:=`. -/
theorem compareTerm_imm_exact {names : List String} (hn : NamesDistinct names) {a b : FullVal}
    (ha : IsImmKind a) (hb : IsImmKind b) (h : compareTerm names a b = some .eq) :
    a.exactEq b = true := by
  unfold compareTerm at h
  cases a <;> simp only [IsImmKind] at ha <;> cases b <;> simp only [IsImmKind] at hb
  all_goals simp only [comparisonDepth, compareWithFuel, rank, Option.bind_eq_bind,
    Option.bind_some] at h
  all_goals obtain ⟨hr, h⟩ := thenCompare_eq' h
  all_goals first | (simp at hr; done) | skip
  all_goals rw [FullVal.exactEq.eq_def]
  case int.int x y =>
    simp only [Option.some.injEq] at h
    simpa using Int.compare_eq_eq.mp h
  case atom.atom x y => simpa using atoms_eq hn h
  case pid.pid x y => simpa using pid_eq hn h
  all_goals rfl

end BeamcProofs.Spec.FullVal
