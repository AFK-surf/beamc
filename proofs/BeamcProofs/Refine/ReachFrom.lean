/-
# A ranked simulation restricted to the states reachable from a start (`reachFrom`)

Any `RankedSimulationRel` stays one when its relation is restricted to target states that a path
of target edges reaches from a fixed start `t₀`: a target edge from a reachable state reaches its
successor, and ends and owed events are the hop's. A fact that holds on every reachable state (an
invariant proved by induction along the path, such as `MachEv.reach_mem`) then holds on every
related state of the restricted hop, which is what a guard over related states (`composeAt`) asks.
-/
import BeamcProofs.Refine.Resumable

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {T M : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {guard : M → Prop}

/-- **The hop on the states reachable from `t₀`.** -/
def RankedSimulationRel.reachFrom (hop : RankedSimulationRel edge ends midEdge midEnds guard)
    (t₀ : T) : RankedSimulationRel edge ends midEdge midEnds guard where
  related t m owed := hop.related t m owed ∧ ∃ k tr, RelSeg edge t₀ k tr t
  Rank := hop.Rank
  lt := hop.lt
  wf := hop.wf
  trans := hop.trans
  total := hop.total
  rank := hop.rank
  continuing := by
    intro t m owed rel g output t' e
    obtain ⟨r, k, tr, path⟩ := rel
    obtain ⟨k', trace, m', owed', seg, r', er, dec⟩ := hop.continuing r g e
    exact ⟨k', trace, m', owed', seg, ⟨r', _, _, path.append (.cons e (.nil _))⟩, er, dec⟩
  finished := by
    intro t m owed rel g output final e
    exact hop.finished rel.1 g e
  realize := by
    intro t m owed rel g ne
    exact hop.realize rel.1 g ne

/-- A related state of the restricted hop is related by the hop. -/
theorem RankedSimulationRel.reachFrom_related {hop : RankedSimulationRel edge ends midEdge midEnds guard}
    {t₀ : T} {t : T} {m : M} {owed : Trace} (h : (hop.reachFrom t₀).related t m owed) :
    hop.related t m owed := h.1

/-- A related state of the restricted hop is reached from `t₀`. -/
theorem RankedSimulationRel.reachFrom_reach {hop : RankedSimulationRel edge ends midEdge midEnds guard}
    {t₀ : T} {t : T} {m : M} {owed : Trace} (h : (hop.reachFrom t₀).related t m owed) :
    ∃ k tr, RelSeg edge t₀ k tr t := h.2

/-- The restricted hop relates `t₀` wherever the hop does. -/
theorem RankedSimulationRel.reachFrom_start {hop : RankedSimulationRel edge ends midEdge midEnds guard}
    {t₀ : T} {m : M} {owed : Trace} (h : hop.related t₀ m owed) :
    (hop.reachFrom t₀).related t₀ m owed := ⟨h, 0, [], .nil t₀⟩

end BeamcProofs.Top
