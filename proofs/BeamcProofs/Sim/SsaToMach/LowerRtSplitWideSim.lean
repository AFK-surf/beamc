/- L1 part 2a: chained evaluation over many chunks. -/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWide
import BeamcProofs.Spec.FullSsaSpec

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide

open BeamcProofs.Spec

open private evalIndependent from BeamcProofs.Spec.FullPrim

variable {World : Type}

/-- Run one-result chunks `(op, args)` in order: each chunk takes the previous result as its first
argument (pure primitives only, see `chain1`). -/
def chainAll (runtime : Runtime World) (caller : Nat) (process : Process World) :
    PrimOutcome World → List (Prim × List FullVal) → PrimOutcome World
  | r, [] => r
  | r, (op, a) :: rest => chainAll runtime caller process
      (chain1 r fun v => Prim.eval runtime caller process op (v :: a)) rest

/-- An outcome that is not one value passes every later chunk unchanged. -/
theorem chainAll_pass (runtime : Runtime World) (caller : Nat) (process : Process World)
    (r : PrimOutcome World) (notOne : ∀ v p tr, r ≠ .values [v] p tr) :
    ∀ rest, chainAll runtime caller process r rest = r
  | [] => rfl
  | (op, a) :: rest => by
    have : chain1 r (fun v => Prim.eval runtime caller process op (v :: a)) = r := by
      unfold chain1
      split
      · rename_i v p tr; exact absurd rfl (notOne v p tr)
      · rfl
    simp only [chainAll, this]
    exact chainAll_pass runtime caller process r notOne rest

theorem chainAll_chain1 (runtime : Runtime World) (caller : Nat) (process : Process World)
    (r : PrimOutcome World) (g : FullVal → PrimOutcome World) (rest : List (Prim × List FullVal)) :
    chain1 r (fun v => chainAll runtime caller process (g v) rest) =
      chainAll runtime caller process (chain1 r g) rest := by
  have pass (r : PrimOutcome World) (notOne : ∀ v p tr, r ≠ .values [v] p tr) :
      r = chainAll runtime caller process r rest :=
    (chainAll_pass runtime caller process r notOne rest).symm
  cases r with
  | values vs p tr =>
    rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
    · exact pass (.values [] p tr) (by simp)
    · rfl
    · exact pass (.values (v :: w :: ws) p tr) (by simp)
  | failed e p tr => exact pass (.failed e p tr) (by simp)
  | malformed => exact pass .malformed (by simp)

/-- `split_map_put` over any number of chunks of even length. -/
theorem putMap_chunks (runtime : Runtime World) (caller : Nat) (process : Process World)
    (exact : Bool) :
    ∀ (m : FullVal) (a : List FullVal) (rest : List (List FullVal)),
      a.length % 2 = 0 → (∀ b ∈ rest, b.length % 2 = 0) →
      let op : Prim := if exact then .putMapExact else .putMapAssoc
      Prim.eval runtime caller process op (m :: (a ++ rest.flatten)) =
        chainAll runtime caller process (Prim.eval runtime caller process op (m :: a))
          (rest.map fun b => (op, b)) := by
  intro m a rest ha hrest op
  induction rest generalizing m a with
  | nil => simp [chainAll]
  | cons b rest ih =>
    have hb := hrest b List.mem_cons_self
    have hr : ∀ c ∈ rest, c.length % 2 = 0 := fun c m => hrest c (List.mem_cons_of_mem _ m)
    have split := putMap_split runtime caller process exact m a (b ++ rest.flatten) ha
    simp only [List.flatten_cons]
    rw [split]
    have step : (fun m' => Prim.eval runtime caller process op (m' :: (b ++ rest.flatten))) =
        fun m' => chainAll runtime caller process (Prim.eval runtime caller process op (m' :: b))
          (rest.map fun b => (op, b)) :=
      funext fun m' => ih m' b hb hr
    rw [step, chainAll_chain1]
    rfl

/-- `split_update_record` over any number of chunks. -/
theorem updateRecord_chunks (runtime : Runtime World) (caller : Nat) (process : Process World)
    (size : Nat) :
    ∀ (t : FullVal) (i : List Nat) (v : List FullVal) (rest : List (List Nat × List FullVal)),
      i.length = v.length → (∀ c ∈ rest, c.1.length = c.2.length) →
      Prim.eval runtime caller process (.updateRecord size (i ++ (rest.map (·.1)).flatten))
          (t :: (v ++ (rest.map (·.2)).flatten)) =
        chainAll runtime caller process (Prim.eval runtime caller process (.updateRecord size i) (t :: v))
          (rest.map fun c => (.updateRecord size c.1, c.2)) := by
  intro t i v rest hiv hrest
  induction rest generalizing t i v with
  | nil => simp [chainAll]
  | cons c rest ih =>
    have hc := hrest c List.mem_cons_self
    have hr : ∀ d ∈ rest, d.1.length = d.2.length := fun d m => hrest d (List.mem_cons_of_mem _ m)
    have split := updateRecord_split runtime caller process size t i (c.1 ++ (rest.map (·.1)).flatten)
      v (c.2 ++ (rest.map (·.2)).flatten) hiv
    simp only [List.map_cons, List.flatten_cons]
    rw [split]
    have step : (fun t' => Prim.eval runtime caller process
          (.updateRecord size (c.1 ++ (rest.map (·.1)).flatten)) (t' :: (c.2 ++ (rest.map (·.2)).flatten))) =
        fun t' => chainAll runtime caller process
          (Prim.eval runtime caller process (.updateRecord size c.1) (t' :: c.2))
          (rest.map fun c => (.updateRecord size c.1, c.2)) :=
      funext fun t' => ih t' c.1 c.2 hc hr
    rw [step, chainAll_chain1]
    rfl

/-- Concatenate the results of running the same map read over each key chunk; the first failing
chunk wins. The empty case keeps the map read of the bare map, so a non-map still fails. -/
def concatAll (runtime : Runtime World) (caller : Nat) (process : Process World) (m : FullVal) :
    List (List FullVal) → PrimOutcome World
  | [] => Prim.eval runtime caller process .getMapElements (m :: [])
  | k :: rest => concat2 (Prim.eval runtime caller process .getMapElements (m :: k))
      (concatAll runtime caller process m rest)

/-- `split_map_get_elements` over any list of key chunks: the results concatenate, and the read
fails exactly when one chunk's read fails. This is the per-chunk pure fact; the two-pass
destination handling is in the program-level simulation. -/
theorem getMapElements_chunks (runtime : Runtime World) (caller : Nat) (process : Process World)
    (m : FullVal) :
    ∀ chunks : List (List FullVal),
      Prim.eval runtime caller process .getMapElements (m :: chunks.flatten) =
        concatAll runtime caller process m chunks
  | [] => rfl
  | k :: rest => by
    simp only [List.flatten_cons]
    rw [getMapElements_split runtime caller process m k rest.flatten,
      getMapElements_chunks runtime caller process m rest]
    rfl

/-! ### Program-level: a step at a row the two programs share

The split program `T` and the padded reference `U` differ only inside the chain region. At a
`pc` where they hold the same block and their export and closure tables agree, one step reads and
writes identically. `exec_same` packages that; the chain-region reasoning (where `U` holds the
wide instruction or a zero heap check and `T` holds a chunk) is the simulation proper (next). -/

/-- At a shared block, with equal export and closure tables, the two programs take the same step. -/
theorem exec_same (runtime : Runtime World) {t u : FullSsa.Program} (s : FullMachine.State World)
    (exports : t.exports = u.exports) (funs : t.funs = u.funs)
    (block : FullSsa.Block)
    (tAt : (t.blocks s.currentModule)[s.frame.point.pc]? = some block)
    (uAt : (u.blocks s.currentModule)[s.frame.point.pc]? = some block) :
    FullSsa.step runtime t s = FullSsa.step runtime u s := by
  unfold FullSsa.step
  rw [tAt, uAt]
  cases block with
  | prim b => rfl
  | control term => simp only [FullSsa.exec,
      FullSsa.execTerm_congr runtime s term exports funs]
  | ext b => simp only [FullSsa.exec,
      FullSsa.execExt_congr runtime s b exports funs]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide
