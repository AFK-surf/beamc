import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.ScalarEval

/-!
Reference placement for FullSsa blocks. The arithmetic mirrors lower_rt's
u32 accumulation and its grey-target rule on the uncharged CFG. A DFS order
certificate supplies the timestamps. The caller remaps the flattened FullSsa
successor indices after placement.
-/

namespace BeamcProofs.Sim.SsaToMach.ReductionPlacement

open Aeneas.Std
open BeamcProofs.Spec

def positiveCheck : FullSsa.Block → Bool
  | .control (.checkReductions cost) => 0 < cost
  | _ => false

def checkCost : FullSsa.Block → Nat
  | .control (.checkReductions cost) => cost
  | _ => 0

def blockCost (body : List FullSsa.Block) : Nat :=
  min (2 ^ 32 - 1) (body.map checkCost).sum

private theorem fold_cost (cap : Nat) (body : List FullSsa.Block) (acc : Nat) (bounded : acc ≤ cap) :
    body.foldl (fun total row => min cap (total + checkCost row)) acc =
      min cap (acc + (body.map checkCost).sum) := by
  induction body generalizing acc with
  | nil => simp [min_eq_right bounded]
  | cons row rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (Nat.min_le_left _ _)]
    omega

/-- Production accumulates using one saturating u32 addition per row. -/
theorem blockCost_saturates (body : List FullSsa.Block) :
    body.foldl (fun total row => min (2 ^ 32 - 1) (total + checkCost row)) 0 = blockCost body := by
  rw [fold_cost _ _ _ (Nat.zero_le _)]
  simp [blockCost]

def entryCost (entry : Bool) (body : List FullSsa.Block) : Nat :=
  if entry && blockCost body == 0 then 1 else blockCost body

def placeCost (cost : Nat) (body : List FullSsa.Block) : List FullSsa.Block :=
  (if cost = 0 then [] else [.control (.checkReductions cost)]) ++
    body.filter (fun row => !positiveCheck row)

def place (entry : Bool) (body : List FullSsa.Block) : List FullSsa.Block :=
  placeCost (entryCost entry body) body

theorem place_charged {entry : Bool} {body : List FullSsa.Block}
    (charged : 0 < entryCost entry body) :
    place entry body = .control (.checkReductions (entryCost entry body)) ::
      body.filter (fun row => !positiveCheck row) := by
  simp [place, placeCost, Nat.ne_of_gt charged]

theorem place_default {body : List FullSsa.Block} (uncharged : blockCost body = 0) :
    place true body = .control (.checkReductions 1) ::
      body.filter (fun row => !positiveCheck row) := by
  simp [place, placeCost, entryCost, uncharged]

theorem place_uncharged {body : List FullSsa.Block} (uncharged : blockCost body = 0) :
    place false body = body.filter (fun row => !positiveCheck row) := by
  simp [place, placeCost, entryCost, uncharged]

theorem remaining_uncharged (entry : Bool) (body : List FullSsa.Block) :
    (place entry body).drop (if entryCost entry body = 0 then 0 else 1) =
      body.filter (fun row => !positiveCheck row) := by
  by_cases h : entryCost entry body = 0 <;> simp [place, placeCost, h]

theorem blockCost_exact {body : List FullSsa.Block}
    (bounded : (body.map checkCost).sum < 2 ^ 32) :
    blockCost body = (body.map checkCost).sum := by
  unfold blockCost
  apply min_eq_right
  omega

/-- Discovery and finish times record the DFS of the initially uncharged edges.
A retreating edge points to a node active when the source is explored. -/
structure DfsOrder where
  discovered : Nat → Nat
  finished : Nat → Nat

abbrev DfsOrder.retreat (order : DfsOrder) (source target : Nat) : Prop :=
  order.discovered target ≤ order.discovered source ∧ order.finished source ≤ order.finished target

def initialCost (blocks : Nat → List FullSsa.Block) (node : Nat) : Nat :=
  entryCost (node == 0) (blocks node)

def needsCheck (edges : List (Nat × Nat)) (blocks : Nat → List FullSsa.Block)
    (order : DfsOrder) (node : Nat) : Bool :=
  edges.any (fun edge => decide (initialCost blocks edge.1 = 0) &&
    decide (order.retreat edge.1 edge.2) && edge.2 == node)

def cycleCost (edges : List (Nat × Nat)) (blocks : Nat → List FullSsa.Block)
    (order : DfsOrder) (node : Nat) : Nat :=
  let cost := initialCost blocks node
  if cost = 0 ∧ needsCheck edges blocks order node = true then 1 else cost

def placeCycle (edges : List (Nat × Nat)) (blocks : Nat → List FullSsa.Block)
    (order : DfsOrder) (node : Nat) : List FullSsa.Block :=
  placeCost (cycleCost edges blocks order node) (blocks node)

private theorem retreatMarks {edges blocks order source target}
    (edge : (source, target) ∈ edges) (unpaid : initialCost blocks source = 0)
    (retreat : order.retreat source target) : needsCheck edges blocks order target = true := by
  apply List.any_eq_true.mpr
  exact ⟨(source, target), edge, by simp [unpaid, retreat]⟩

theorem cycleCost_preserves {edges blocks order node} (paid : 0 < initialCost blocks node) :
    cycleCost edges blocks order node = initialCost blocks node := by
  simp [cycleCost, Nat.ne_of_gt paid]

/-- Insert a single unit check at an uncharged retreat target. -/
theorem placeCycle_retreat {edges blocks order source target}
    (edge : (source, target) ∈ edges) (fromUnpaid : initialCost blocks source = 0)
    (toUnpaid : initialCost blocks target = 0) (retreat : order.retreat source target) :
    placeCycle edges blocks order target = .control (.checkReductions 1) ::
      (blocks target).filter (fun row => !positiveCheck row) := by
  simp [placeCycle, placeCost, cycleCost, toUnpaid, retreatMarks edge fromUnpaid retreat]

def UnchargedEdge (edges : List (Nat × Nat)) (blocks : Nat → List FullSsa.Block)
    (order : DfsOrder) (source target : Nat) : Prop :=
  (source, target) ∈ edges ∧ cycleCost edges blocks order source = 0 ∧
    cycleCost edges blocks order target = 0

private theorem unpaid_initial {edges blocks order node}
    (unpaid : cycleCost edges blocks order node = 0) : initialCost blocks node = 0 := by
  by_contra paid
  simp [cycleCost, paid] at unpaid

/-- A strict rank along each edge rules out a nonempty cycle. -/
theorem noCycle_of_rank {Vertex Rank : Type} [Preorder Rank] {edge : Vertex → Vertex → Prop}
    (rank : Vertex → Rank) (ordered : ∀ {a b}, edge a b → rank a < rank b)
    {node : Vertex} (cycle : Relation.TransGen edge node node) : False := by
  have increasing {a b} (path : Relation.TransGen edge a b) : rank a < rank b := by
    induction path with
    | single step => exact ordered step
    | tail _ step ih => exact ih.trans (ordered step)
  exact lt_irrefl _ (increasing cycle)

/-- The local DFS facts suffice to rule out cycles with no charged block.
An edge either points to an active ancestor or decreases finish time. Every
uncharged edge left after placement must take the latter case. -/
theorem noUnchargedCycle {edges blocks order node}
    (ordered : ∀ {source target}, (source, target) ∈ edges → initialCost blocks source = 0 →
      order.retreat source target ∨ order.finished target < order.finished source)
    (cycle : Relation.TransGen (UnchargedEdge edges blocks order) node node) : False := by
  have less {source target} (edge : UnchargedEdge edges blocks order source target) :
      order.finished target < order.finished source := by
    obtain ⟨inGraph, fromFree, toFree⟩ := edge
    have fromInitial := unpaid_initial fromFree
    rcases ordered inGraph fromInitial with retreat | forward
    · have marked := retreatMarks inGraph fromInitial retreat
      have toInitial := unpaid_initial toFree
      simp [cycleCost, toInitial, marked] at toFree
    · exact forward
  exact noCycle_of_rank (Rank := OrderDual Nat) order.finished less cycle

/-- The selector bounds the debit to the largest twelve-bit immediate. -/
def emittedCost (cost : Nat) : Nat := min cost 4095

theorem emittedCost_selector (cost : Nat) :
    emittedCost cost = if 4095 < cost then 4095 else cost := by
  unfold emittedCost
  split
  · exact min_eq_right (by omega)
  · exact min_eq_left (by omega)

/-- The selected immediate is the saturated cost represented as signed i32. -/
def debitImmediate (cost : Nat) : I32 :=
  I32.ofInt (emittedCost cost) (by
    have bound : emittedCost cost ≤ 4095 := Nat.min_le_right _ _
    scalar_tac)

theorem debitImmediate_val (cost : Nat) : (debitImmediate cost).val = (emittedCost cost : Int) := by
  simp only [debitImmediate, I32.ofInt, IScalar.ofInt, IScalar.ofInt_val_eq]

theorem emittedCost_large {cost : Nat} (large : 4096 ≤ cost) : emittedCost cost = 4095 :=
  min_eq_right (by omega)

theorem emittedCost_small {cost : Nat} (small : cost < 4096) : emittedCost cost = cost :=
  min_eq_left (by omega)

theorem emittedCost_positive {cost : Nat} (positive : 0 < cost) :
    0 < emittedCost cost ∧ emittedCost cost < 4096 := by
  unfold emittedCost
  omega

end BeamcProofs.Sim.SsaToMach.ReductionPlacement
