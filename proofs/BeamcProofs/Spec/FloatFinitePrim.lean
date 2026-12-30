import BeamcProofs.Spec.FullPrim
import BeamcProofs.Spec.FloatFinite

/-!
# Every primitive keeps `FloatFinite` (`FLOAT-FINITE`)

A primitive's floats are its arguments' and the ones it computes: float-register arithmetic and mixed arithmetic
check the result, an integer's conversion and a negation are finite, and a bitstring's float segment is refused
unless it is finite. So finite arguments, a finite mailbox and finite builtin results give finite results,
exception and mailbox (`Prim.eval_floatFinite`), as `Prim.eval_applyFree` says of `ApplyFree`.
-/

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Spec

open private widenFloat badarg exceptionClass taggedError getCtx consume binaryWidth mapGet mapReplace mapPut
  mapPutMany mapGetMany recordFieldError givenValue updateFields createFields updateTuple divRem
  fixnumCheckedOutcome arithmetic floatArith consumeDecoded bsGetFloatAt evalIndependent
  from BeamcProofs.Spec.FullPrim

/-! ## Decoded floats -/

private theorem widenFloat_finite {f e raw : Nat} {bits : UInt64} (hf : f ≤ 23) (he : e ≤ 8)
    (h : widenFloat f e raw = some bits) : Sim.F64.finite (BitVec.ofNat 64 bits.toNat) := by
  unfold widenFloat at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rw [Sim.F64.ofNat_ofNat_toNat]
    apply Sim.F64.rounded_finite
    have hfrac : raw % 2 ^ f < 2 ^ 23 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos f)) (Nat.pow_le_pow_right (by decide) hf)
    have hexp : raw / 2 ^ f % 2 ^ e < 2 ^ 8 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.pow_le_pow_right (by decide) he)
    have h2f : 2 ^ f ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) hf
    have hsig : (if raw / 2 ^ f % 2 ^ e = 0 then raw % 2 ^ f else 2 ^ f + raw % 2 ^ f) < 2 ^ 24 := by
      split <;> omega
    generalize (if raw / 2 ^ f % 2 ^ e = 0 then raw % 2 ^ f else 2 ^ f + raw % 2 ^ f) = m at hsig ⊢
    have key : ∀ s : Int, s ≤ 256 → (if 0 ≤ s then Rat.ofInt (Int.ofNat (m * 2 ^ s.toNat))
        else mkRat (Int.ofNat m) (2 ^ s.natAbs)).num.natAbs < 2 ^ 1023 := by
      intro s hs
      split
      · change m * 2 ^ s.toNat < _
        calc m * 2 ^ s.toNat ≤ m * 2 ^ 256 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ < 2 ^ 24 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_right hsig (Nat.two_pow_pos _)
          _ ≤ 2 ^ 1023 := by
            rw [← Nat.pow_add 2 24 256]; exact Nat.pow_le_pow_right (by decide) (by decide)
      · refine Nat.lt_of_le_of_lt (Sim.F64.num_natAbs_mkRat_le _ _) (Nat.lt_of_lt_of_le hsig ?_)
        exact Nat.pow_le_pow_right (by decide) (by decide)
    have pos : (0 : Int) < 2 ^ (e - 1) := Int.pow_pos (by decide)
    split
    · rw [Rat.neg_num, Int.natAbs_neg]
      exact key _ (by omega)
    · exact key _ (by omega)

/-- A bitstring's float segment decodes to a finite double: OTP refuses an infinity or a NaN. -/
theorem floatDecode_finite {endian : Endian} {width : Nat} {bits : List Bool} {value : UInt64} {used : Nat}
    (h : floatDecode endian width bits = some (value, used)) : FiniteBits value := by
  unfold floatDecode at h
  split at h
  · cases h
    unfold FiniteBits
    decide
  · split at h
    · dsimp only at h
      split at h
      · split at h
        · cases h
        · rename_i notMax
          cases h
          unfold FiniteBits
          rw [Sim.F64.ofNat_toNat]
          change Sim.F64.exponent (BitVec.ofNat 64 _) < 2047
          rw [Sim.F64.exponent_ofNat]
          omega
      · obtain ⟨wide, decoded, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact widenFloat_finite (by decide) (by decide) decoded
      · obtain ⟨wide, decoded, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact widenFloat_finite (by decide) (by decide) decoded
      · cases h
    · cases h

/-! ## Primitives -/

/-- Every message of the mailbox, and the peeked one, is `FloatFinite`. -/
abbrev Mailbox.FloatFinite (mb : Mailbox) : Prop :=
  (∀ m ∈ mb.messages, m.value.FloatFinite) ∧ ∀ m, mb.peeked = some m → m.value.FloatFinite

/-- A primitive's outcome whose values (or exception) and mailbox are `FloatFinite`. -/
def PrimOutcome.FloatFinite : PrimOutcome World → Prop
  | .values vals process _ => (∀ v ∈ vals, v.FloatFinite) ∧ process.mailbox.FloatFinite
  | .failed exception process _ => exception.FloatFinite ∧ process.mailbox.FloatFinite
  | .malformed => True

/-- The static operands of a primitive that may put a value into its result: a record layout's defaults are
`FloatFinite`. -/
def Prim.FloatFiniteOp : Prim → Prop
  | .putRecord layout _ _ => ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.FloatFinite
  | .createRecord (some layout) _ _ _ => ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.FloatFinite
  | _ => True

private theorem ff_nil : FullVal.FloatFinite .nil := .nil
private theorem ff_atom (a : Nat) : FullVal.FloatFinite (.atom a) := .atom a
private theorem ff_int (n : Int) : FullVal.FloatFinite (.int n) := .int n

private theorem exc_ff_atom (c : ExcClass) (a : Nat) :
    Exception.FloatFinite ⟨c, .atom a, .nil⟩ := ⟨.atom a, .nil⟩

private theorem badarg_ff : Exception.FloatFinite badarg := exc_ff_atom _ _

private theorem taggedError_ff {tag : Nat} {v : FullVal} (h : v.FloatFinite) :
    (taggedError tag v).FloatFinite :=
  ⟨.tuple (by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [.atom _, h]), .nil⟩

private theorem recordFieldError_ff (tag m n f : Nat) :
    (recordFieldError tag m n f).FloatFinite := by
  refine ⟨.tuple ?_, .nil⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact .atom _
  · refine .tuple ?_
    intro y hy
    simp at hy
    rcases hy with rfl | rfl
    · exact .tuple (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact .atom _)
    · exact .atom _

theorem unpackStacktrace_ff {raw : FullVal} (h : raw.FloatFinite) :
    (unpackStacktrace raw).2.FloatFinite := by
  cases raw
  case rawStacktrace cls t => cases h with | rawStacktrace ht => exact ht
  case cons => exact h
  all_goals exact .nil

private theorem mapGet_ff {entries : List (FullVal × FullVal)}
    (h : ∀ e ∈ entries, e.1.FloatFinite ∧ e.2.FloatFinite) {key v : FullVal}
    (got : mapGet entries key = some v) : v.FloatFinite := by
  unfold mapGet at got
  obtain ⟨⟨k, w⟩, mem, hw⟩ := List.exists_of_findSome?_eq_some got
  by_cases hk : k.exactEq key = true
  · simp only [hk, ite_true, Option.some.injEq] at hw
    subst hw; exact (h _ mem).2
  · simp [hk] at hw

private theorem mapReplace_ff {key value : FullVal} (hv : value.FloatFinite) :
    ∀ {entries : List (FullVal × FullVal)},
      (∀ e ∈ entries, e.1.FloatFinite ∧ e.2.FloatFinite) →
      ∀ e ∈ mapReplace entries key value, e.1.FloatFinite ∧ e.2.FloatFinite
  | [], _, _, he => by simp [mapReplace] at he
  | (k, w) :: rest, h, e, he => by
    unfold mapReplace at he
    split at he
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(h _ (List.mem_cons_self ..)).1, hv⟩
      · exact h _ (List.mem_cons_of_mem _ he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact h _ (List.mem_cons_self ..)
      · exact mapReplace_ff hv (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he

private theorem mapPut_ff {entries : List (FullVal × FullVal)} {key value : FullVal}
    (h : ∀ e ∈ entries, e.1.FloatFinite ∧ e.2.FloatFinite)
    (hk : key.FloatFinite) (hv : value.FloatFinite) :
    ∀ e ∈ mapPut entries key value, e.1.FloatFinite ∧ e.2.FloatFinite := by
  unfold mapPut
  split
  · exact mapReplace_ff hv h
  · intro e he
    rcases FullVal.mem_insertKey he with rfl | he
    · exact ⟨hk, hv⟩
    · exact h e he

private theorem mapPutMany_ff (exactOnly : Bool) (proc : Process World)
    (hmb : proc.mailbox.FloatFinite) :
    ∀ (entries : List (FullVal × FullVal)) (args : List FullVal),
      (∀ e ∈ entries, e.1.FloatFinite ∧ e.2.FloatFinite) →
      (∀ a ∈ args, a.FloatFinite) →
      (mapPutMany exactOnly proc entries args).FloatFinite
  | entries, [], h, _ => by
    unfold mapPutMany
    refine ⟨?_, hmb⟩
    intro v hv
    simp at hv
    subst hv
    exact .map (fun e he => (h e he).1) (fun e he => (h e he).2)
  | _, [_], _, _ => by unfold mapPutMany; trivial
  | entries, a :: b :: tail, h, ha => by
    unfold mapPutMany
    split
    · exact ⟨taggedError_ff (ha a (by simp)), hmb⟩
    · exact mapPutMany_ff exactOnly proc hmb _ tail
        (mapPut_ff h (ha a (by simp)) (ha b (by simp)))
        (fun x hx => ha x (by simp [hx]))
  termination_by _ args => args.length

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hr rest, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨a, ha, r⟩ := forall₂_mem_right rest b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

private theorem mapGetMany_ff (extract : Bool) (proc : Process World)
    (hmb : proc.mailbox.FloatFinite) (args : List FullVal)
    (ha : ∀ a ∈ args, a.FloatFinite) :
    (mapGetMany extract proc args).FloatFinite := by
  unfold mapGetMany
  split
  · rename_i entries keys
    have hm : (FullVal.map entries).FloatFinite := ha _ (by simp)
    have he : ∀ e ∈ entries, e.1.FloatFinite ∧ e.2.FloatFinite := by
      cases hm with
      | map h1 h2 => exact fun e m => ⟨h1 e m, h2 e m⟩
    split
    · rename_i vals got
      refine ⟨?_, hmb⟩
      split
      · intro v hv
        obtain ⟨k, -, hk⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp got) v hv
        exact mapGet_ff he hk
      · simp
    · split
      · rename_i k hk
        exact ⟨taggedError_ff (ha k (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hk))), hmb⟩
      · exact ⟨badarg_ff, hmb⟩
  · exact ⟨taggedError_ff (ha _ (by simp)), hmb⟩
  · trivial

private theorem givenValue_ff {keys : List Nat} {values : List FullVal}
    (h : ∀ v ∈ values, v.FloatFinite) {key : Nat} {v : FullVal}
    (got : givenValue keys values key = some v) : v.FloatFinite := by
  unfold givenValue at got
  obtain ⟨⟨k, w⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp got
  exact h _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2

private theorem updateFields_ok_ff {badfield m n : Nat} {fields : List (Nat × FullVal)}
    {keys : List Nat} {values : List FullVal} {updated : List (Nat × FullVal)}
    (hf : ∀ f ∈ fields, f.2.FloatFinite) (hv : ∀ v ∈ values, v.FloatFinite)
    (h : updateFields badfield m n fields keys values = .ok updated) :
    ∀ f ∈ updated, f.2.FloatFinite := by
  unfold updateFields at h
  split at h
  · cases h
  · cases h
    intro f hm
    simp only [List.mem_map] at hm
    obtain ⟨⟨k, old⟩, mem, rfl⟩ := hm
    cases hg : givenValue keys values k with
    | none => simpa [hg] using hf _ mem
    | some w => simpa [hg] using givenValue_ff hv hg

private theorem updateFields_error_ff {badfield m n : Nat} {fields : List (Nat × FullVal)}
    {keys : List Nat} {values : List FullVal} {e : Exception}
    (h : updateFields badfield m n fields keys values = .error e) : e.FloatFinite := by
  unfold updateFields at h
  split at h
  · cases h; exact recordFieldError_ff _ _ _ _
  · cases h

private theorem createFields_ok_ff {layout : RecordLayout} {badfield novalue : Nat}
    {keys : List Nat} {values : List FullVal} {fields : List (Nat × FullVal)}
    (hd : ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.FloatFinite)
    (hv : ∀ v ∈ values, v.FloatFinite)
    (h : createFields layout badfield novalue keys values = .ok fields) :
    ∀ f ∈ fields, f.2.FloatFinite := by
  unfold createFields at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      intro f hm
      simp only [List.mem_map] at hm
      obtain ⟨⟨k, d⟩, mem, rfl⟩ := hm
      cases hg : givenValue keys values k with
      | some w => simpa [hg] using givenValue_ff hv hg
      | none =>
        cases hdv : d with
        | none => simp only [Option.orElse, Option.getD]; exact .nil
        | some w => simpa [hg, hdv, Option.orElse] using hd _ mem w hdv

private theorem createFields_error_ff {layout : RecordLayout} {badfield novalue : Nat}
    {keys : List Nat} {values : List FullVal} {e : Exception}
    (h : createFields layout badfield novalue keys values = .error e) : e.FloatFinite := by
  unfold createFields at h
  split at h
  · cases h; exact recordFieldError_ff _ _ _ _
  · dsimp only at h
    split at h
    · cases h; exact recordFieldError_ff _ _ _ _
    · cases h

private theorem updateTuple_ff :
    ∀ {fields : List FullVal} {indices : List Nat} {values updated : List FullVal},
      (∀ f ∈ fields, f.FloatFinite) → (∀ v ∈ values, v.FloatFinite) →
      updateTuple fields indices values = some updated → ∀ f ∈ updated, f.FloatFinite
  | fields, [], [], updated, hf, _, h => by
    simp only [updateTuple, Option.some.injEq] at h; subst h; exact hf
  | fields, i :: indices, v :: values, updated, hf, hv, h => by
    simp only [updateTuple] at h
    split at h
    · refine updateTuple_ff (fun x hx => ?_) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hf x hx
      · exact hv _ (List.mem_cons_self ..)
    · cases h
  | _, [], _ :: _, _, _, _, h => by simp [updateTuple] at h
  | _, _ :: _, [], _, _, _, h => by simp [updateTuple] at h

private theorem arithOutcome_ff (proc : Process World) (hmb : proc.mailbox.FloatFinite)
    {r : Option FullVal} (hr : ∀ v, r = some v → v.FloatFinite) :
    (arithOutcome proc r).FloatFinite := by
  unfold arithOutcome
  split
  · split
    · exact ⟨by simp, hmb⟩
    · exact ⟨exc_ff_atom _ _, hmb⟩
  · rename_i v _
    exact ⟨by simpa using hr v rfl, hmb⟩
  · exact ⟨exc_ff_atom _ _, hmb⟩

private theorem mixedArithmetic_ff {op : FloatOp} {f : Int → Int → Int} {a b v : FullVal}
    (h : mixedArithmetic op f a b = some v) : v.FloatFinite := by
  unfold mixedArithmetic at h
  split at h
  · cases h; exact .int _
  · exact mixedFloat_floatFinite h

private theorem consume_ff (proc : Process World) (hmb : proc.mailbox.FloatFinite)
    (ref : FullVal) (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal)
    (hread : ∀ s, ∀ v ∈ read s, v.FloatFinite) :
    (consume proc ref width read).FloatFinite := by
  unfold consume
  split
  · split
    · exact ⟨hread _, hmb⟩
    · exact ⟨badarg_ff, hmb⟩
  · exact ⟨badarg_ff, hmb⟩

private theorem consumeDecoded_ff (proc : Process World) (hmb : proc.mailbox.FloatFinite)
    (ref : FullVal) (decode : List Bool → Option (List FullVal × Nat))
    (hdec : ∀ bits vals w, decode bits = some (vals, w) → ∀ v ∈ vals, v.FloatFinite) :
    (consumeDecoded proc ref decode).FloatFinite := by
  unfold consumeDecoded
  split
  · split
    · rename_i vals w hd
      split
      · exact ⟨hdec _ _ _ hd, hmb⟩
      · exact ⟨badarg_ff, hmb⟩
    · exact ⟨badarg_ff, hmb⟩
  · exact ⟨badarg_ff, hmb⟩

private theorem mailbox_ff_reserve {mb : Mailbox} (h : mb.FloatFinite) (k : Nat) :
    (mb.reserve k).2.FloatFinite := h

private theorem mailbox_ff_bind {mb : Mailbox} (h : mb.FloatFinite) (i : Nat) (r : EntityId) :
    (mb.bind i r).FloatFinite := h

private theorem mailbox_ff_useMarker {mb : Mailbox} (h : mb.FloatFinite) (r : EntityId) :
    (mb.useMarker r).FloatFinite := by
  unfold Mailbox.useMarker
  split
  · exact h
  · exact ⟨h.1, fun _ hm => by cases hm⟩

private theorem mailbox_ff_clearMarker {mb : Mailbox} (h : mb.FloatFinite) (r : EntityId) :
    (mb.clearMarker r).FloatFinite := h

private theorem mailbox_ff_advance {mb : Mailbox} (h : mb.FloatFinite) :
    mb.advance.FloatFinite := by
  unfold Mailbox.advance
  split
  · exact h
  · split
    · exact ⟨h.1, fun _ hm => by cases hm⟩
    · exact ⟨h.1, fun _ hm => by cases hm⟩

private theorem mailbox_ff_reset {mb : Mailbox} (h : mb.FloatFinite) :
    mb.reset.FloatFinite := ⟨h.1, fun _ hm => by cases hm⟩

private theorem mailbox_ff_peek {mb : Mailbox} (h : mb.FloatFinite) {m : Message}
    (hp : mb.peek = some m) : m.value.FloatFinite := by
  unfold Mailbox.peek at hp
  cases h1 : mb.messages.find? (fun m => m.priority && m.id ≥ mb.priorityCursor) with
  | some m' =>
    rw [h1] at hp
    simp only [Option.orElse, Option.some.injEq] at hp
    subst hp
    exact h.1 _ (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at hp
    simp only [Option.orElse] at hp
    exact h.1 _ (List.mem_of_find?_eq_some hp)

private theorem mailbox_ff_remove {mb : Mailbox} (h : mb.FloatFinite) {v : FullVal}
    {mb' : Mailbox} (hr : mb.remove = some (v, mb')) : v.FloatFinite ∧ mb'.FloatFinite := by
  unfold Mailbox.remove at hr
  cases hp : mb.peeked with
  | none => simp [hp] at hr
  | some msg =>
    simp [hp] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨h.2 _ hp, ?_, fun _ hm => by cases hm⟩
    intro m hm
    exact h.1 _ (List.mem_filter.mp hm).1

theorem bitstringSizeArgs_ff (proc : Process World) {args : List FullVal}
    (ha : ∀ a ∈ args, a.FloatFinite) : ∀ a ∈ bitstringSizeArgs proc args, a.FloatFinite := by
  unfold bitstringSizeArgs
  split
  · intro a hm
    simp at hm
    subst hm
    split
    · exact .bitstring _
    · exact .matchCtx _
  · exact ha

theorem bifArgs_ff (runtime : Runtime World) (proc : Process World) (m f : Nat) {args : List FullVal}
    (ha : ∀ a ∈ args, a.FloatFinite) : ∀ a ∈ runtime.bifArgs proc m f args, a.FloatFinite := by
  unfold Runtime.bifArgs
  split
  · exact bitstringSizeArgs_ff proc ha
  · exact bitstringSizeArgs_ff proc ha
  · exact ha

private theorem ff_ofBool (boxed b : Bool) : (FullVal.ofBool boxed b).FloatFinite := by
  cases boxed <;> cases b <;> simp [FullVal.ofBool]

private theorem loopRec_ff (runtime : Runtime World) (proc : Process World) (args : List FullVal)
    (hlook : (runtime.lookIn proc).mailbox.FloatFinite) :
    (evalIndependent runtime proc .loopRec args).FloatFinite := by
  cases args with
  | cons => trivial
  | nil =>
    simp only [evalIndependent]
    split
    · rename_i msg hm
      have hv := mailbox_ff_peek hlook hm
      refine ⟨fun v h => ?_, hlook.1, fun m h => ?_⟩
      · simp only [List.mem_singleton] at h; subst h; exact hv
      · cases h; exact hv
    · exact ⟨badarg_ff, hlook.1, fun m h => by cases h⟩

private theorem recvMarkerReserve_ff (runtime : Runtime World) (proc : Process World)
    (args : List FullVal) (hlook : (runtime.lookIn proc).mailbox.FloatFinite) :
    (evalIndependent runtime proc .recvMarkerReserve args).FloatFinite := by
  cases args with
  | cons => trivial
  | nil =>
    refine ⟨fun v h => ?_, mailbox_ff_reserve hlook runtime.markerSlots⟩
    simp only [List.mem_singleton] at h
    subst h
    exact .int _

private theorem finiteBits_negate {bits : UInt64} (h : FiniteBits bits) :
    FiniteBits (bits ^^^ 0x8000000000000000) := Sim.F64.finite_negate h

-- The case split below tries many closing terms: none may look inside a float's bits.
attribute [local irreducible] FiniteBits

private theorem evalIndependent_ff (runtime : Runtime World) (proc : Process World) (op : Prim)
    (args : List FullVal) (hop : op.FloatFiniteOp) (hargs : ∀ a ∈ args, a.FloatFinite)
    (hmb : proc.mailbox.FloatFinite)
    (hsend : ∀ d m e w, d.FloatFinite → m.FloatFinite →
      runtime.send proc.world proc.pid d m = (.raised e, w) → e.FloatFinite)
    (hlook : (runtime.lookIn proc).mailbox.FloatFinite) :
    (evalIndependent runtime proc op args).FloatFinite := by
  by_cases isLook : op = .loopRec
  · subst isLook; exact loopRec_ff runtime proc args hlook
  by_cases isReserve : op = .recvMarkerReserve
  · subst isReserve; exact recvMarkerReserve_ff runtime proc args hlook
  unfold evalIndependent
  split
  all_goals first
    | exact absurd rfl isLook
    | exact absurd rfl isReserve
    | trivial
    | (unfold arithmetic; split
       · exact arithOutcome_ff proc hmb (fun v h => mixedArithmetic_ff h)
       · trivial)
    | (unfold fixnumCheckedOutcome; split
       · split
         · rename_i h
           obtain ⟨_, _, -, -, rfl, -⟩ := fixnumArith_some h
           exact ⟨by simp, hmb⟩
         · exact ⟨exc_ff_atom _ _, hmb⟩
       · trivial)
    | (unfold divRem; split <;> (try split) <;> (try split) <;>
         first | trivial | exact ⟨by simp, hmb⟩ | exact ⟨exc_ff_atom _ _, hmb⟩)
    | (unfold floatArith; dsimp only; split
       · split
         · exact ⟨exc_ff_atom _ _, hmb⟩
         · split
           · rename_i finite
             exact ⟨by simpa using finiteBits_ofBitVec finite, hmb⟩
           · exact ⟨exc_ff_atom _ _, hmb⟩
       · trivial)
    | (unfold bsGetFloatAt; split
       · split
         · exact consumeDecoded_ff proc hmb _ _ (by
             intro bits vals w h v hv
             obtain ⟨⟨x, y⟩, decoded, he⟩ := Option.map_eq_some_iff.mp h
             cases he; simp only [List.mem_singleton] at hv; subst hv
             exact .floatBits (floatDecode_finite decoded))
         · exact ⟨badarg_ff, hmb⟩
       · exact ⟨badarg_ff, hmb⟩)
    | (exact consumeDecoded_ff proc hmb _ _ (by
         intro bits vals w h v hv
         obtain ⟨⟨x, y⟩, -, he⟩ := Option.map_eq_some_iff.mp h
         cases he; split at hv <;> simp_all))
    | (exact consume_ff proc hmb _ _ _ (by intro s v hv; simp at hv; subst hv; simp))
    | (exact consume_ff proc hmb _ _ _ (by intro s v hv; simp at hv))
    | (exact mapGetMany_ff _ proc hmb args hargs)
    | (simp only [List.mem_cons, forall_eq_or_imp, ff_map_iff] at hargs
       exact mapPutMany_ff _ proc hmb _ _ (fun e he => ⟨hargs.1.1 e he, hargs.1.2 e he⟩) hargs.2)
    | (repeat' split
       all_goals (try simp only [apply_ite (PrimOutcome.FloatFinite)])
       all_goals (try split_ifs)
       all_goals simp only [PrimOutcome.FloatFinite, Exception.FloatFinite, taggedError, badarg,
          recordFieldError, bsCreateBinFailure, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, and_true, ff_tuple_iff, ff_cons_iff, ff_record_iff,
          ff_map_iff, ff_raw_iff, ff_leaf_float, ff_leaf_f64] at hargs ⊢
       all_goals first
         | trivial
         | (refine ⟨?_, hmb⟩
            first
              | (intro v hv; cases hv; done)
              | exact .int _ | exact .i64 _ | exact .bool _
              | exact .atom _ | exact .nil | exact .bitstring _ | exact .matchCtx _
              | exact ff_ofBool _ _ | assumption | exact hargs.1 | exact hargs.2
              | exact unpackStacktrace_ff hargs
              | exact finiteBits_negate hargs
              | (rename_i heq; exact integerFloatBits_finite heq)
              | (rename_i heq; exact hargs _ (List.mem_of_getElem? heq))
              | (simp; done)
            done)
         | exact ⟨⟨.atom _, .nil⟩, hmb⟩
         | (simp_all [ff_ofBool, unpackStacktrace_ff]; done)
         | exact ⟨fun _ h => h.elim, mailbox_ff_useMarker hmb _⟩
         | exact ⟨fun _ h => h.elim, mailbox_ff_clearMarker hmb _⟩
         | exact ⟨fun _ h => h.elim, mailbox_ff_bind hmb _ _⟩
         | exact ⟨fun _ h => h.elim, mailbox_ff_advance hmb⟩
         | exact ⟨fun _ h => h.elim, mailbox_ff_reset hmb⟩
         | exact ⟨trivial, mailbox_ff_useMarker hmb _⟩
         | exact ⟨trivial, mailbox_ff_clearMarker hmb _⟩
         | exact ⟨trivial, mailbox_ff_bind hmb _ _⟩
         | exact ⟨trivial, mailbox_ff_advance hmb⟩
         | exact ⟨trivial, mailbox_ff_reset hmb⟩
         | (rename_i heq; exact ⟨fun _ h => h.elim, (mailbox_ff_remove hmb heq).2⟩)
         | (rename_i heq; exact ⟨trivial, (mailbox_ff_remove hmb heq).2⟩)
         | (rename_i heq; have := mailbox_ff_reserve hmb runtime.markerSlots; rw [heq] at this
            exact ⟨.int _, this⟩)
         | exact ⟨⟨.atom _, .nil⟩, hmb.1, fun m hm => by cases hm⟩
         | exact ⟨⟨⟨.atom _, hargs.1⟩, .nil⟩, hmb⟩
         | exact ⟨⟨⟨.atom _, hargs⟩, .nil⟩, hmb⟩
         | (split <;> exact ⟨⟨.atom _, .nil⟩, hmb⟩)
         | (rename_i heq; exact ⟨hsend _ _ _ _ hargs.1 hargs.2 heq, hmb⟩)
         | (rename_i heq; exact ⟨hsend _ _ _ _ (hargs _ (by simp)) (hargs _ (by simp)) heq, hmb⟩)
         | (rename_i heq; have := congrArg Prod.snd heq; simp only at this
            exact ⟨⟨hargs.2, this ▸ unpackStacktrace_ff hargs.1⟩, hmb⟩)
         | (rename_i heq; exact ⟨mailbox_ff_peek hmb heq, hmb.1,
              fun m hm => by cases hm; exact mailbox_ff_peek hmb heq⟩)
         | exact ⟨trivial, hmb.1, fun m hm => by cases hm⟩
         | (rename_i heq; have := congrArg Prod.snd heq; simp only at this; subst this
            exact ⟨⟨hargs.2.1, unpackStacktrace_ff hargs.1⟩, hmb⟩)
         | (rename_i heq; exact ⟨⟨hargs.2.1, unpackStacktrace_ff hargs.2.2⟩, hmb⟩)
         | (rename_i heq; exact ⟨updateTuple_ff hargs.1 hargs.2 heq, hmb⟩)
         | (rename_i heq; exact ⟨updateFields_ok_ff hargs.1 hargs.2 heq, hmb⟩)
         | (rename_i heq; exact ⟨updateFields_error_ff heq, hmb⟩)
         | (rename_i heq; exact ⟨createFields_ok_ff hop hargs heq, hmb⟩)
         | (rename_i heq; exact ⟨createFields_error_ff heq, hmb⟩)
         | (refine ⟨fun x hx => ?_, hmb⟩
            rcases List.mem_or_eq_of_mem_set hx with hx | rfl
            · exact hargs.1 x hx
            · exact hargs.2)
         | (rename_i heq; exact ⟨hargs _ (List.mem_of_find?_eq_some heq), hmb⟩)
         | (rename_i heq; exact ⟨(hargs.1 _ (List.mem_of_find?_eq_some heq)), hmb⟩)
         | exact ⟨.fn hargs, hmb⟩
         | (split <;> simp_all [ff_ofBool]; done))

/-- **Every primitive keeps `FloatFinite`.** -/
theorem Prim.eval_floatFinite (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (args : List FullVal) (hop : op.FloatFiniteOp)
    (hargs : ∀ a ∈ args, a.FloatFinite) (hmb : process.mailbox.FloatFinite)
    (hbif : ∀ m f, (op = .callBif m f ∨ op = .callSizeBif m f ∧ oversized process args = false ∨
        op = .callTotalBif m f ∧ ∃ value, (runtime.bifCall process caller m f args).1 = .returned value) →
      (runtime.bifCall process caller m f args).1.FloatFinite)
    (hsend : ∀ d m e w, d.FloatFinite → m.FloatFinite →
      runtime.send process.world process.pid d m = (.raised e, w) →
      e.FloatFinite)
    (hlook : (runtime.lookIn process).mailbox.FloatFinite) :
    (Prim.eval runtime caller process op args).FloatFinite := by
  unfold Prim.eval
  split
  · -- `putRecord`
    split
    · split
      · trivial
      · split
        · split
          · rename_i heq; exact ⟨fun v hv => by
              simp only [List.mem_singleton] at hv; subst hv
              exact .record (createFields_ok_ff hop hargs heq), hmb⟩
          · rename_i heq; exact ⟨createFields_error_ff heq, hmb⟩
        · trivial
    · have hr := hargs _ (List.mem_cons_self ..)
      have hv : ∀ v ∈ _, FullVal.FloatFinite v := fun v hv => hargs v (List.mem_cons_of_mem _ hv)
      simp only [ff_record_iff] at hr
      split
      · trivial
      · split
        · rename_i heq; exact ⟨fun v hm => by
            simp only [List.mem_singleton] at hm; subst hm
            exact .record (updateFields_ok_ff hr hv heq), hmb⟩
        · rename_i heq; exact ⟨updateFields_error_ff heq, hmb⟩
    · exact ⟨taggedError_ff (hargs _ (List.mem_cons_self ..)), hmb⟩
    · trivial
  · -- `getRecordElements`
    split
    · have hr := hargs _ (List.mem_singleton_self _)
      simp only [ff_record_iff] at hr
      split
      · rename_i vals got
        refine ⟨fun v hv => ?_, hmb⟩
        obtain ⟨k, -, hk⟩ := forall₂_mem_right (List.mapM_eq_some_iff_forall₂.mp got) v hv
        obtain ⟨⟨k', w⟩, mem, hw⟩ := List.exists_of_findSome?_eq_some hk
        by_cases hkk : k' = k
        · simp only [hkk, ite_true, Option.some.injEq] at hw; subst hw; exact hr _ mem
        · simp [hkk] at hw
      · exact ⟨badarg_ff, hmb⟩
    · exact ⟨badarg_ff, hmb⟩
    · trivial
  · -- `callBif`
    have hb := hbif _ _ (.inl rfl)
    simp only [Runtime.callBif_bifStep]
    generalize runtime.bifCall process caller _ _ args = r at hb ⊢
    obtain ⟨o, w, t⟩ := r
    dsimp only
    cases o with
    | returned v => exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb, hmb⟩
    | raised e => exact ⟨hb, hmb⟩
  · -- `callSizeBif`
    split
    · trivial
    · rename_i fits
      have hb := hbif _ _ (.inr (.inl ⟨rfl, by simpa using fits⟩))
      simp only [Runtime.callBif_bifStep]
      generalize runtime.bifCall process caller _ _ args = r at hb ⊢
      obtain ⟨o, w, t⟩ := r
      dsimp only
      cases o with
      | returned v =>
        exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb, hmb⟩
      | raised e => exact ⟨hb, hmb⟩
  · -- `callTotalBif`
    have hb := fun returned => hbif _ _ (.inr (.inr ⟨rfl, returned⟩))
    simp only [Runtime.callBif_bifStep]
    generalize runtime.bifCall process caller _ _ args = r at hb ⊢
    obtain ⟨o, w, t⟩ := r
    dsimp only
    cases o with
    | returned v =>
      exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb ⟨x, rfl⟩, hmb⟩
    | raised e => trivial
  · exact evalIndependent_ff runtime process op args hop hargs hmb hsend hlook

end BeamcProofs.Spec
