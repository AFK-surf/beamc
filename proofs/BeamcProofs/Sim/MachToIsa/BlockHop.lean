/-
A ranked simulation built from blocks (B4, the first hop's per-step inversion).

The native code of one or more middle steps is a *block*: a lane of quiet native steps, each forced
(every edge leaving a lane state is quiet and stays on the lane), followed by an exit state whose
edges each finish the block's middle steps (`k ≥ 1`) and land on the start of another block. Lane
states are related to the block's middle state with nothing matched (stutter); the rank is the
fewest lane steps left to an exit. A block start is given by `Block t m owed`; `plan` says what its
lane and exit are, under the guard of its middle state.
-/
import BeamcProofs.Refine.Resumable

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {T M : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
  {halt : T → Prop}
  {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {stuck : T → M → Prop}

/-- `n` forced quiet steps from `s` to `t`: no lane state but the last ends, every edge leaving
it is quiet and keeps to the lane, and some edge does leave it (the lane makes progress). -/
inductive Lane (edge : T → Trace → T → Prop) (ends : T → Trace → Final → Prop) :
    Nat → T → T → Prop where
  | zero (s : T) : Lane edge ends 0 s s
  | succ {n : Nat} {s t : T} : (∀ out final, ¬ ends s out final) →
      (∀ out v, edge s out v → out = []) → (∀ out v, edge s out v → Lane edge ends n v t) →
      (∃ out v, edge s out v) → Lane edge ends (n + 1) s t

/-- The exit of a block of `m`, with `owed` unmatched: each edge finishes at least one middle step
and lands on a block start; each end is matched by a middle path to the same result; and the exit
is live: an edge leaves it, it ends, or it is a fail-stop (`halt`), or else the middle state
silently reaches a `stuck` one (for `MachEv`: a `fault`, after `Trap`), which the conclusion
excludes by the antecedent of the first hop's local progress, not by the native side. -/
structure BlockExit (edge : T → Trace → T → Prop) (ends : T → Trace → Final → Prop)
    (halt : T → Prop) (midEdge : M → Trace → M → Prop) (midEnds : M → Trace → Final → Prop)
    (stuck : T → M → Prop) (Block : T → M → Trace → Prop) (m : M) (owed : Trace) (u : T) : Prop where
  step : ∀ {out v}, edge u out v → ∃ k trace m' owed', 0 < k ∧ RelSeg midEdge m k trace m' ∧
    Block v m' owed' ∧ eraseInternalEvents (owed ++ out) = eraseInternalEvents (trace ++ owed')
  finish : ∀ {out final}, ends u out final → ∃ k before m' last, RelSeg midEdge m k before m' ∧
    midEnds m' last final ∧ eraseInternalEvents (before ++ last) = eraseInternalEvents (owed ++ out)
  live : ((∃ out v, edge u out v) ∨ (∃ out final, ends u out final) ∨ halt u) ∨
    ∃ k pre m', RelSeg midEdge m k pre m' ∧ stuck u m'

/-- The blocks cover the native code of the guarded middle states. -/
structure BlockCover (edge : T → Trace → T → Prop) (ends : T → Trace → Final → Prop)
    (halt : T → Prop) (midEdge : M → Trace → M → Prop) (midEnds : M → Trace → Final → Prop)
    (stuck : T → M → Prop) (guard : M → Prop) where
  Block : T → M → Trace → Prop
  plan : ∀ {t m owed}, Block t m owed → guard m →
    ∃ n u, Lane edge ends n t u ∧ BlockExit edge ends halt midEdge midEnds stuck Block m owed u
  realize : ∀ {t m owed}, Block t m owed → guard m → owed ≠ [] → Realized midEdge midEnds m owed
  /-- A fact about the related pair that holds at the block starts and that a quiet target edge
  keeps, so it holds of the lane states too (x86-64: the native world is the middle state's). -/
  Keeps : T → M → Prop := fun _ _ => True
  keepsStart : ∀ {t m owed}, Block t m owed → Keeps t m := by exact fun _ => trivial
  keepsQuiet : ∀ {t m v}, Keeps t m → edge t [] v → Keeps v m := by exact fun _ _ => trivial

/-- **Prefixing middle steps to an exit**: an exit of `m'` with nothing owed is an exit of `m`
when silent middle steps (runtime events at most) lead from `m` to `m'`. A block with no native
instruction of its own (an op with no bytes, such as a label) is merged into the next one this
way. -/
theorem BlockExit.prefix {Block : T → M → Trace → Prop} {m m' : M} {k₀ : Nat} {pre : Trace}
    {u : T} (path : RelSeg midEdge m k₀ pre m')
    (erased : BeamcProofs.Opt.FullPassSound.eraseInternalEvents pre = [])
    (exit : BlockExit edge ends halt midEdge midEnds stuck Block m' [] u) :
    BlockExit edge ends halt midEdge midEnds stuck Block m [] u := by
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, ?_⟩
  · obtain ⟨k, trace, m'', owed', pos, rest, block, same⟩ := exit.step stepped
    refine ⟨k₀ + k, pre ++ trace, m'', owed', by omega, path.append rest, block, ?_⟩
    rw [same, List.append_assoc, BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append pre,
      erased, List.nil_append]
  · obtain ⟨k, before, m'', last, rest, ends', same⟩ := exit.finish ended
    refine ⟨k₀ + k, pre ++ before, m'', last, path.append rest, ends', ?_⟩
    rw [List.append_assoc, BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append pre, erased,
      List.nil_append, same]
  · rcases exit.live with live | ⟨k, tr, m'', rest, hs⟩
    · exact .inl live
    · exact .inr ⟨k₀ + k, pre ++ tr, m'', path.append rest, hs⟩

/-- A middle-state invariant closed under middle edges holds along a path. -/
theorem RelSeg.inv {inv : M → Prop} (closed : ∀ {a tr b}, inv a → midEdge a tr b → inv b)
    {a b : M} {n : Nat} {tr : Trace} (path : RelSeg midEdge a n tr b) (h : inv a) : inv b := by
  induction path with
  | nil => exact h
  | cons step _ ih => exact ih (closed h step)

/-- **An invariant on the block starts**: an exit of `m` lands on block starts that keep a
middle-state invariant of `m` closed under middle edges. -/
theorem BlockExit.withInv {inv : M → Prop} (closed : ∀ a tr b, inv a → midEdge a tr b → inv b)
    {Block : T → M → Trace → Prop} {m : M} {owed : Trace} {u : T} (h : inv m)
    (exit : BlockExit edge ends halt midEdge midEnds stuck Block m owed u) :
    BlockExit edge ends halt midEdge midEnds stuck (fun t m owed => Block t m owed ∧ inv m) m owed u := by
  refine ⟨fun {out v} stepped => ?_, exit.finish, exit.live⟩
  obtain ⟨k, trace, m', owed', pos, path, block, same⟩ := exit.step stepped
  have kept : inv m' := RelSeg.inv (midEdge := midEdge) (fun ha e => closed _ _ _ ha e) path h
  exact ⟨k, trace, m', owed', pos, path, ⟨block, kept⟩, same⟩

namespace BlockCover

variable {guard : M → Prop} (cover : BlockCover edge ends halt midEdge midEnds stuck guard)

/-- On the lane of a block of `m`: some exit is `n` forced steps away. -/
def OnLane (t : T) (m : M) (owed : Trace) : Prop :=
  ∃ n u, Lane edge ends n t u ∧ BlockExit edge ends halt midEdge midEnds stuck cover.Block m owed u

/-- Related: under the guard, on the lane of a block of `m`, with what is owed realized. Only
block starts are related to a fresh middle state; lane states stay related to it. -/
def Related (t : T) (m : M) (owed : Trace) : Prop :=
  (∃ t0, cover.Block t0 m owed ∧ (guard m → cover.OnLane t m owed)) ∧ cover.Keeps t m

open Classical in
/-- The fewest forced steps to an exit (0 off the lane). -/
noncomputable def rankOf (t : T) (m : M) (owed : Trace) : Nat :=
  if h : ∃ n u, Lane edge ends n t u ∧
      BlockExit edge ends halt midEdge midEnds stuck cover.Block m owed u then
    Nat.find h else 0

theorem rankOf_spec {t : T} {m : M} {owed : Trace} (h : cover.OnLane t m owed) :
    ∃ u, Lane edge ends (cover.rankOf t m owed) t u ∧
      BlockExit edge ends halt midEdge midEnds stuck cover.Block m owed u := by
  classical
  unfold rankOf
  split
  · rename_i found
    convert Nat.find_spec found
  · rename_i none
    exact absurd h none

theorem rankOf_le {t : T} {m : M} {owed : Trace} {n : Nat} {u : T} (lane : Lane edge ends n t u)
    (exit : BlockExit edge ends halt midEdge midEnds stuck cover.Block m owed u) :
    cover.rankOf t m owed ≤ n := by
  classical
  unfold rankOf
  split
  · rename_i found
    convert Nat.find_min' found ⟨u, lane, exit⟩
  · rename_i none
    exact absurd ⟨n, u, lane, exit⟩ none

/-- **The ranked simulation of the blocks.** -/
noncomputable def sim : RankedSimulationRel edge ends midEdge midEnds guard where
  related := cover.Related
  Rank := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total := Nat.lt_trichotomy
  rank := cover.rankOf
  continuing := by
    intro t m owed related guarded output t' stepped
    obtain ⟨⟨t0, block, onLane⟩, keeps⟩ := related
    obtain ⟨u, lane, exit⟩ := cover.rankOf_spec (onLane guarded)
    generalize hr : cover.rankOf t m owed = r at lane
    cases lane with
    | zero =>
      obtain ⟨k, trace, m', owed', pos, path, block', events⟩ := exit.step stepped
      refine ⟨k, trace, m', owed', path, ⟨⟨t', block', fun guarded' => ?_⟩, cover.keepsStart block'⟩, events, fun zero => by omega⟩
      obtain ⟨n, u', lane', exit'⟩ := cover.plan block' guarded'
      exact ⟨n, u', lane', exit'⟩
    | succ _ silent forced _ =>
      have quiet := silent output t' stepped
      have lane' := forced output t' stepped
      subst quiet
      refine ⟨0, [], m, owed, .nil m, 
        ⟨⟨t0, block, fun _ => ⟨_, u, lane', exit⟩⟩, cover.keepsQuiet keeps stepped⟩, by simp, fun _ => ?_⟩
      have := cover.rankOf_le lane' exit
      omega
  finished := by
    intro t m owed related guarded output final ended
    obtain ⟨⟨t0, block, onLane⟩, -⟩ := related
    obtain ⟨u, lane, exit⟩ := cover.rankOf_spec (onLane guarded)
    generalize cover.rankOf t m owed = r at lane
    cases lane with
    | zero => exact exit.finish ended
    | succ noEnd _ _ _ => exact absurd ended (noEnd output final)
  realize := by
    intro t m owed related guarded nonempty
    obtain ⟨⟨t0, block, _⟩, -⟩ := related
    exact cover.realize block guarded nonempty

/-- A block start is related to its middle state. -/
theorem related_of_block {t : T} {m : M} {owed : Trace} (block : cover.Block t m owed) :
    cover.sim.related t m owed :=
  ⟨⟨t, block, fun guarded => cover.plan block guarded⟩, cover.keepsStart block⟩

/-- What the cover keeps holds of every related pair. -/
theorem keeps_of_related {t : T} {m : M} {owed : Trace} (related : cover.sim.related t m owed) :
    cover.Keeps t m :=
  (show cover.Related t m owed from related).2

/-- **Local progress of the blocks**: a native state related to a guarded middle state steps,
ends or is a fail-stop, unless the middle state silently reaches a `stuck` one. On the lane it
steps (the lane's progress); at the exit, the exit is live. -/
theorem live {t : T} {m : M} {owed : Trace} (related : cover.sim.related t m owed)
    (guarded : guard m) :
    ((∃ out v, edge t out v) ∨ (∃ out final, ends t out final) ∨ halt t) ∨
      ∃ k pre m', RelSeg midEdge m k pre m' ∧ stuck t m' := by
  obtain ⟨⟨t0, _, onLane⟩, -⟩ : cover.Related t m owed := related
  obtain ⟨n, u, lane, exit⟩ := onLane guarded
  cases lane with
  | zero => exact exit.live
  | succ _ _ _ moves => exact .inl (.inl moves)

end BlockCover

end BeamcProofs.Top
