/-
`L1` (`lower_rt::split_wide_ops`), part 1: the semantics of the chunked primitives.

`split_wide_ops` rewrites a primitive with more operands or results than the context X registers
into a chain of narrower primitives of the same operation. This file proves, on `Prim.eval`, that
each chain computes what the original primitive computes:

* `putMap_split`: `MapPutAssoc` / `MapPutExact` over `m :: (a ++ b)` (`a` of even length) is the
  chunk over `m :: a` followed by the chunk over the resulting map and `b`
  (`split_map_put`); a failing first chunk fails the whole update with the same exception.
* `updateRecord_split`: `UpdateRecord size (i₁ ++ i₂)` over `t :: (v₁ ++ v₂)` is the chunk over
  `i₁, v₁` followed by the chunk over the resulting tuple and `i₂, v₂` (`split_update_record`).
* `getMapElements_split`: `MapGetElements` over `m :: (k₁ ++ k₂)` returns the results of the chunk
  over `k₁` followed by those over `k₂`, and fails exactly when one chunk fails
  (`split_map_get_elements`; the chunks read the same map).

None of these operations changes the process or emits an event. `BsCreateBin` and `PutRecord`
splitting are outside the `CoreToFullSsa` image (D1) and not covered.

The program-level simulation is part 2: a chain of rows stands for one row, intermediate results go
to fresh slots, and pcs are relocated. A failing chain writes only fresh slots: `split_map_put` /
`split_update_record` write the destination in their last chunk only, and `split_map_get_elements`
looks every key up into fresh temporaries before it writes any destination (#970).
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Spec.FullPrim

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide

open BeamcProofs.Spec

variable {World : Type}

open private mapPutMany mapPut mapGet mapGetMany updateTuple evalIndependent taggedError badarg
  from BeamcProofs.Spec.FullPrim

/-- Continue a successful one-result outcome with `next`; pass failures through.

It drops the first outcome's process and trace: `next` must be computed from the original process.
This is sound only for pure primitives (no process change, no event), which the three chunked
operations are; it must not be used to chain primitives that change the process. -/
def chain1 (r : PrimOutcome World) (next : FullVal → PrimOutcome World) : PrimOutcome World :=
  match r with
  | .values [v] _ _ => next v
  | other => other

/-! ### Map updates -/

theorem mapPutMany_append (exact : Bool) (process : Process World) :
    ∀ (n : Nat) (a : List FullVal), a.length = 2 * n → ∀ (b : List FullVal) (entries : List (FullVal × FullVal)),
      mapPutMany exact process entries (a ++ b) =
        chain1 (mapPutMany exact process entries a) fun m =>
          match m with
          | .map e => mapPutMany exact process e b
          | _ => .malformed
  | 0, a, ha, b, entries => by
    have : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp only [List.nil_append, mapPutMany, chain1]
  | n + 1, a, ha, b, entries => by
    match a, ha with
    | k :: v :: rest, ha =>
      have hr : rest.length = 2 * n := by simp at ha; omega
      simp only [List.cons_append, mapPutMany]
      split
      · simp only [chain1]
      · exact mapPutMany_append exact process n rest hr b _

/-- A map update that succeeds returns one map and leaves the process and the trace alone. -/
theorem mapPutMany_values (exact : Bool) (process : Process World) :
    ∀ (args : List FullVal) (entries : List (FullVal × FullVal)) (vs : List FullVal)
      (p : Process World) (tr : Trace), mapPutMany exact process entries args = .values vs p tr →
      ∃ e, vs = [.map e] ∧ p = process ∧ tr = []
  | [], entries, vs, p, tr, h => by
    simp only [mapPutMany, PrimOutcome.values.injEq] at h
    exact ⟨entries, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | [_], _, _, _, _, h => by simp [mapPutMany] at h
  | k :: v :: rest, entries, vs, p, tr, h => by
    simp only [mapPutMany] at h
    split at h
    · cases h
    · exact mapPutMany_values exact process rest _ vs p tr h

theorem putMap_split (runtime : Runtime World) (caller : Nat) (process : Process World)
    (exact : Bool) (m : FullVal) (a b : List FullVal) (even : a.length % 2 = 0) :
    let op : Prim := if exact then .putMapExact else .putMapAssoc
    Prim.eval runtime caller process op (m :: (a ++ b)) =
      chain1 (Prim.eval runtime caller process op (m :: a)) fun m' =>
        Prim.eval runtime caller process op (m' :: b) := by
  intro op
  obtain ⟨n, hn⟩ : ∃ n, a.length = 2 * n := ⟨a.length / 2, by omega⟩
  cases m
  case map entries =>
    have key := mapPutMany_append exact process n a hn b entries
    cases exact <;>
    · simp only [op, Prim.eval, evalIndependent, Bool.false_eq_true, ite_false, ite_true]
      rw [key]
      unfold chain1
      split
      · rename_i v p tr hv
        obtain ⟨e', hvs, rfl, rfl⟩ := mapPutMany_values _ _ _ _ _ _ _ hv
        cases hvs
        simp
      · rfl
  all_goals
    cases exact <;> simp [op, Prim.eval, evalIndependent, chain1]

/-! ### Record updates -/

theorem updateTuple_append : ∀ (fields : List FullVal) (i₁ i₂ : List Nat) (v₁ v₂ : List FullVal),
    i₁.length = v₁.length →
    updateTuple fields (i₁ ++ i₂) (v₁ ++ v₂) =
      (updateTuple fields i₁ v₁).bind fun f' => updateTuple f' i₂ v₂
  | fields, [], i₂, [], v₂, _ => by simp [updateTuple]
  | fields, i :: is, i₂, v :: vs, v₂, h => by
    simp only [List.cons_append, updateTuple]
    split
    · exact updateTuple_append _ is i₂ vs v₂ (by simpa using h)
    · rfl
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h

theorem updateTuple_length : ∀ (fields : List FullVal) (is : List Nat) (vs : List FullVal)
    (out : List FullVal), updateTuple fields is vs = some out → out.length = fields.length
  | fields, [], [], out, h => by simp [updateTuple] at h; rw [h]
  | fields, i :: is, v :: vs, out, h => by
    simp only [updateTuple] at h
    split at h
    · rw [updateTuple_length _ is vs out h, List.length_set]
    · cases h
  | _, [], _ :: _, _, h => by simp [updateTuple] at h
  | _, _ :: _, [], _, h => by simp [updateTuple] at h

theorem updateRecord_split (runtime : Runtime World) (caller : Nat) (process : Process World)
    (size : Nat) (t : FullVal) (i₁ i₂ : List Nat) (v₁ v₂ : List FullVal)
    (same : i₁.length = v₁.length) :
    Prim.eval runtime caller process (.updateRecord size (i₁ ++ i₂)) (t :: (v₁ ++ v₂)) =
      chain1 (Prim.eval runtime caller process (.updateRecord size i₁) (t :: v₁)) fun t' =>
        Prim.eval runtime caller process (.updateRecord size i₂) (t' :: v₂) := by
  cases t
  case tuple fields =>
    simp only [Prim.eval, evalIndependent]
    by_cases len : fields.length = size
    · simp only [len, ite_true]
      rw [updateTuple_append fields i₁ i₂ v₁ v₂ same]
      cases h : updateTuple fields i₁ v₁ with
      | none => simp [chain1]
      | some f' =>
        have : f'.length = size := (updateTuple_length _ _ _ _ h).trans len
        simp [chain1, this]
    · simp [len, chain1]
  all_goals simp [Prim.eval, evalIndependent, chain1]

/-! ### Map reads -/

/-- Results of two outcomes of the same process, concatenated; the first failure wins. -/
def concat2 (r₁ r₂ : PrimOutcome World) : PrimOutcome World :=
  match r₁, r₂ with
  | .values v₁ p _, .values v₂ _ _ => .values (v₁ ++ v₂) p
  | .values .., other => other
  | other, _ => other

private theorem find?_isNone_of_mapM_none {f : FullVal → Option FullVal} :
    ∀ {xs : List FullVal}, xs.mapM f = none →
      ∃ k, xs.find? (fun k => (f k).isNone) = some k
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.mapM_cons] at h
    cases hfx : f x with
    | none => exact ⟨x, by simp [List.find?_cons, hfx]⟩
    | some v =>
      rw [hfx] at h
      cases hxs : xs.mapM f with
      | some vs => simp [hxs] at h
      | none =>
        obtain ⟨k, hk⟩ := find?_isNone_of_mapM_none hxs
        exact ⟨k, by simp [List.find?_cons, hfx, hk]⟩

private theorem find?_isNone_of_mapM_some {f : FullVal → Option FullVal} :
    ∀ {xs : List FullVal} {vs : List FullVal}, xs.mapM f = some vs →
      xs.find? (fun k => (f k).isNone) = none
  | [], _, _ => rfl
  | x :: xs, vs, h => by
    simp only [List.mapM_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some v =>
      rw [hfx] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some ws =>
        simp [List.find?_cons, hfx, find?_isNone_of_mapM_some hxs]

theorem getMapElements_split (runtime : Runtime World) (caller : Nat) (process : Process World)
    (m : FullVal) (k₁ k₂ : List FullVal) :
    Prim.eval runtime caller process .getMapElements (m :: (k₁ ++ k₂)) =
      concat2 (Prim.eval runtime caller process .getMapElements (m :: k₁))
        (Prim.eval runtime caller process .getMapElements (m :: k₂)) := by
  cases m
  case map entries =>
    simp only [Prim.eval, evalIndependent, mapGetMany, List.mapM_append]
    cases hk1 : k₁.mapM (mapGet entries) with
    | some v1 =>
      cases hk2 : k₂.mapM (mapGet entries) with
      | some v2 => simp [concat2]
      | none =>
        simp [concat2, List.find?_append, find?_isNone_of_mapM_some hk1]
        obtain ⟨k, hk⟩ := find?_isNone_of_mapM_none hk2
        simp [hk]
    | none =>
      obtain ⟨k, hk⟩ := find?_isNone_of_mapM_none hk1
      cases hk2 : k₂.mapM (mapGet entries) <;> simp [concat2, List.find?_append, hk]
  all_goals simp [Prim.eval, evalIndependent, mapGetMany, concat2]

/-! ### Reading a chained outcome -/

theorem chain1_values {r : PrimOutcome World} {next : FullVal → PrimOutcome World}
    {vs : List FullVal} {p : Process World} {tr : Trace} (h : chain1 r next = .values vs p tr) :
    (∃ v p₁ tr₁, r = .values [v] p₁ tr₁ ∧ next v = .values vs p tr) ∨
      (r = .values vs p tr ∧ ∀ v, vs ≠ [v]) := by
  unfold chain1 at h
  split at h
  · exact Or.inl ⟨_, _, _, rfl, h⟩
  · rename_i other notOne
    subst h
    exact Or.inr ⟨rfl, fun v hv => notOne v p tr (by rw [hv])⟩

theorem chain1_failed {r : PrimOutcome World} {next : FullVal → PrimOutcome World}
    {e : Exception} {p : Process World} {tr : Trace} (h : chain1 r next = .failed e p tr) :
    r = .failed e p tr ∨ ∃ v p₁ tr₁, r = .values [v] p₁ tr₁ ∧ next v = .failed e p tr := by
  unfold chain1 at h
  split at h
  · exact Or.inr ⟨_, _, _, rfl, h⟩
  · exact Or.inl h

theorem concat2_values {r₁ r₂ : PrimOutcome World} {vs : List FullVal} {p : Process World}
    {tr : Trace} (h : concat2 r₁ r₂ = .values vs p tr) :
    ∃ v₁ v₂ tr₁ p₂ tr₂, r₁ = .values v₁ p tr₁ ∧ r₂ = .values v₂ p₂ tr₂ ∧ vs = v₁ ++ v₂ ∧ tr = [] := by
  unfold concat2 at h
  split at h
  · cases h
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩
  · rename_i r₂' notValues
    subst h
    exact absurd rfl (notValues _ _ _)
  · cases h
    rename_i notV _
    exact (notV _ _ _ rfl).elim

theorem concat2_failed {r₁ r₂ : PrimOutcome World} {e : Exception} {p : Process World}
    {tr : Trace} (h : concat2 r₁ r₂ = .failed e p tr) :
    r₁ = .failed e p tr ∨ ∃ v₁ p₁ tr₁, r₁ = .values v₁ p₁ tr₁ ∧ r₂ = .failed e p tr := by
  unfold concat2 at h
  split at h
  · cases h
  · exact Or.inr ⟨_, _, _, rfl, h⟩
  · exact Or.inl h

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide
