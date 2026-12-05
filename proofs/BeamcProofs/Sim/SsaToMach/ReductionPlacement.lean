import BeamcProofs.Spec.FullSsaSpec

/-!
Reference check placement for forward-only FullSsa regions. The production
lower_rt pass also adds checks for retreating edges of the uncharged CFG.
The arithmetic here mirrors its u32 accumulation. The caller remaps the
indices of the flattened FullSsa successors after placement.
-/

namespace BeamcProofs.Sim.SsaToMach.ReductionPlacement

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

def place (entry : Bool) (body : List FullSsa.Block) : List FullSsa.Block :=
  let cost := entryCost entry body
  (if cost = 0 then [] else [.control (.checkReductions cost)]) ++
    body.filter (fun row => !positiveCheck row)

theorem place_charged {entry : Bool} {body : List FullSsa.Block}
    (charged : 0 < entryCost entry body) :
    place entry body = .control (.checkReductions (entryCost entry body)) ::
      body.filter (fun row => !positiveCheck row) := by
  simp [place, Nat.ne_of_gt charged]

theorem place_default {body : List FullSsa.Block} (uncharged : blockCost body = 0) :
    place true body = .control (.checkReductions 1) ::
      body.filter (fun row => !positiveCheck row) := by
  simp [place, entryCost, uncharged]

theorem place_uncharged {body : List FullSsa.Block} (uncharged : blockCost body = 0) :
    place false body = body.filter (fun row => !positiveCheck row) := by
  simp [place, entryCost, uncharged]

theorem remaining_uncharged (entry : Bool) (body : List FullSsa.Block) :
    (place entry body).drop (if entryCost entry body = 0 then 0 else 1) =
      body.filter (fun row => !positiveCheck row) := by
  by_cases h : entryCost entry body = 0 <;> simp [place, h]

theorem blockCost_exact {body : List FullSsa.Block}
    (bounded : (body.map checkCost).sum < 2 ^ 32) :
    blockCost body = (body.map checkCost).sum := by
  unfold blockCost
  apply min_eq_right
  omega

end BeamcProofs.Sim.SsaToMach.ReductionPlacement
