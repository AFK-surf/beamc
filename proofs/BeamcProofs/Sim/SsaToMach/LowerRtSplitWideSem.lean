/-
L1 (stage 101, Route B): what the chunks of a one-result chain compute (`Chain1.Sem`).

A map update chain (`MapPutAssoc` / `MapPutExact`, even chunks) and a record update chain
(`UpdateRecord`, index chunks matching value chunks) compute the wide row: `putMap_chunks` and
`updateRecord_chunks` with the chain fold `Chain1.acc` written as `chainAll`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideKinds
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSim

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.SemChain

open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open Kinds Chain

variable {World : Type}

open private mapPutMany evalIndependent from BeamcProofs.Spec.FullPrim

theorem chainAll_append_one (runtime : Runtime World) (caller : Nat) (process : Process World) :
    ∀ (r : PrimOutcome World) (l : List (Prim × List FullVal)) (o : Prim) (a : List FullVal),
      chainAll runtime caller process r (l ++ [(o, a)]) =
        chain1 (chainAll runtime caller process r l) fun v => Prim.eval runtime caller process o (v :: a)
  | r, [], o, a => rfl
  | r, x :: l, o, a => by
    simp only [List.cons_append, chainAll]
    exact chainAll_append_one runtime caller process _ l o a

/-- `acc` is `chainAll` over the later chunks. -/
theorem acc_chainAll (c : Chain1) (runtime : Runtime World) (m : Nat) (process : Process World)
    (mv : FullVal) (vals : Nat → List FullVal) :
    ∀ j, c.acc runtime m process mv vals j =
      chainAll runtime m process (c.acc runtime m process mv vals 0)
        ((List.range j).map fun i => (c.op (i + 1), vals (i + 1)))
  | 0 => rfl
  | j + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, chainAll_append_one,
      ← acc_chainAll c runtime m process mv vals j]
    rfl

/-- A map update that succeeds returns one value, keeps the process and emits nothing. -/
theorem putMap_pure (runtime : Runtime World) (m : Nat) (op : Prim)
    (hop : op = .putMapAssoc ∨ op = .putMapExact) :
    ∀ process vs vs' process' tr, Prim.eval runtime m process op vs = .values vs' process' tr →
      ∃ v, vs' = [v] ∧ process' = process ∧ tr = [] := by
  intro process vs vs' process' tr h
  rcases hop with rfl | rfl <;>
  · rcases vs with _ | ⟨mv, rest⟩
    · simp [Prim.eval, evalIndependent] at h
    · cases mv
      case map entries =>
        simp only [Prim.eval, evalIndependent] at h
        obtain ⟨e, rfl, rfl, rfl⟩ := mapPutMany_values _ _ _ _ _ _ _ h
        exact ⟨_, rfl, rfl, rfl⟩
      all_goals simp [Prim.eval, evalIndependent] at h

/-- **A map update chain computes the wide map update.** -/
theorem putMap_sem (c : Chain1) (runtime : Runtime World) (m : Nat) (exact : Bool)
    (hop : ∀ j < c.k, c.op j = if exact then .putMapExact else .putMapAssoc)
    (even : ∀ j < c.k, (c.args j).length % 2 = 0) (pos : 0 < c.k) :
    c.Sem runtime m (if exact then .putMapExact else .putMapAssoc) where
  pure := by
    intro j hj
    rw [hop j hj]
    exact putMap_pure runtime m _ (by cases exact <;> simp)
  widePure := putMap_pure runtime m _ (by cases exact <;> simp)
  chained := by
    intro process mv vals lens
    obtain ⟨k', hk⟩ : ∃ k', c.k = k' + 1 := ⟨c.k - 1, by omega⟩
    rw [hk, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    have ev0 : (vals 0).length % 2 = 0 := by rw [lens 0 (by omega)]; exact even 0 (by omega)
    have evr : ∀ b ∈ (List.range k').map (vals ∘ Nat.succ), b.length % 2 = 0 := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      simp only [List.mem_range] at hi
      simp only [Function.comp, lens (i + 1) (by omega)]
      exact even (i + 1) (by omega)
    rw [putMap_chunks runtime m process exact mv (vals 0) _ ev0 evr, acc_chainAll c runtime m process mv vals]
    simp only [Nat.add_sub_cancel, Chain1.acc, hop 0 (by omega), List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [Function.comp, hop (i + 1) (by omega)]

/-- A record update that succeeds returns one value, keeps the process and emits nothing. -/
theorem updateRecord_pure (runtime : Runtime World) (m : Nat) (size : Nat) (idx : List Nat) :
    ∀ process vs vs' process' tr, Prim.eval runtime m process (.updateRecord size idx) vs = .values vs' process' tr →
      ∃ v, vs' = [v] ∧ process' = process ∧ tr = [] := by
  intro process vs vs' process' tr h
  rcases vs with _ | ⟨t, rest⟩
  · simp [Prim.eval, evalIndependent] at h
  · cases t
    case tuple fields =>
      simp only [Prim.eval, evalIndependent] at h
      split at h
      · split at h
        · simp only [PrimOutcome.values.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, rfl, rfl, rfl⟩
        · cases h
      · cases h
    all_goals simp [Prim.eval, evalIndependent] at h

/-- **A record update chain computes the wide record update.** -/
theorem updateRecord_sem (c : Chain1) (runtime : Runtime World) (m : Nat) (size : Nat)
    (I : Nat → List Nat) (hop : ∀ j < c.k, c.op j = .updateRecord size (I j))
    (lens : ∀ j < c.k, (c.args j).length = (I j).length) (pos : 0 < c.k) :
    c.Sem runtime m (.updateRecord size ((List.range c.k).map I).flatten) where
  pure := by
    intro j hj
    rw [hop j hj]
    exact updateRecord_pure runtime m size (I j)
  widePure := updateRecord_pure runtime m size _
  chained := by
    intro process mv vals vlens
    obtain ⟨k', hk⟩ : ∃ k', c.k = k' + 1 := ⟨c.k - 1, by omega⟩
    have hI : ((List.range c.k).map I).flatten =
        I 0 ++ (((List.range k').map fun j => (I (j + 1), vals (j + 1))).map (·.1)).flatten := by
      rw [hk, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map, List.map_map]
      rfl
    have hV : ((List.range c.k).map vals).flatten =
        vals 0 ++ (((List.range k').map fun j => (I (j + 1), vals (j + 1))).map (·.2)).flatten := by
      rw [hk, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map, List.map_map]
      rfl
    rw [hI, hV, updateRecord_chunks runtime m process size mv (I 0) (vals 0) _
      (by rw [vlens 0 (by omega), lens 0 (by omega)])
      (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_range] at hj
        simp only
        rw [vlens (j + 1) (by omega), lens (j + 1) (by omega)]),
      acc_chainAll c runtime m process mv vals]
    simp only [hk, Nat.add_sub_cancel, Chain1.acc, hop 0 (by omega), List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [Function.comp, hop (i + 1) (by omega)]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.SemChain
