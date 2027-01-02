import BeamcProofs.CertCheck.WorldAhead
import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.RouteB.Checker.MachSim

/-!
# The cut hop's `Checked` instance and its step obligation (LV, step_glue)

`cutChecked X mabi paths M cutRank Exit` is the walk interface's `Checked` instance for one checked
function `X` (`CutCtx`): its paths are the certificate paths' shapes (`paths`, related to the
certificate by `PathsOf`), the contract and the invariant are `CutContract` / `CutWalk.Inv` with
the activation's entry CSRs and pin existentially bound (they are the same along a cut walk:
`inv_step` keeps them), and the exit relation is rule 10's (`Exit`, the `ExitWords` layer).

`stepOb_cut` is `CutCompose.StepOb` for it. It is `inv_step` plus the step's three sources, each
a named premise with its owner:

* **`StepHop`** (segprod / E2, V2 / L1): a target step from a state satisfying `Inv` at
  `(c, π, i)` takes the arm of some listed path `p` extending `(c, π, i)` (`OnArm`), and realizes walk
  step `i` of every accepted run of a path extending `(c, π, i)` with `p`'s choice at `i`
  (`inv_step`'s `hop`);
* **`StepSrc`** (rule 8 P2, rule 6 P1, rule 9 B3; the composition LV): with such a `p`, the src moves as
  `p.shape.src i` says, its events erase to the target's, a silent walk step leaves the src in
  place and an event restart lands in `InvBody` (`inv_step`'s `silent` / `event`);
* **`StepEnd`** (rule 11 `EndLoc`, rule 10 `ExitWords`; LV): at the path's last index the end
  cut's contract or the exit relation holds.

The arena-growth fact `GcGrows` (V2, `applyGc_grow`) is `inv_step`'s own premise.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutChecked

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.CutRank
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EvalStable (evalC)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The semantics of the hop: the lowered source against the machine. -/
abbrev semOf (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) : Sem :=
  machSem X.arch mabi X.prog X.tbl X.runtime X.code

/-- **A fixed `MachEv` trajectory** (lead ruling 12-19 14:09, the fixed-trace `Sem`): its states,
the events of each step, and its length (`none`: infinite); every step is a `MachEv` step. -/
structure MTrace (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) where
  st : Nat → BeamcProofs.Sim.MachEv.State World
  ev : Nat → List (semOf X mabi).Ev
  len : Option Nat
  step : ∀ k, (∀ n, len = some n → k < n) → (semOf X mabi).tgtStep (st k) (ev k) (st (k + 1))

/-- The events of `n` steps of `T` from index `k`. -/
def MTrace.evs {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi) :
    Nat → Nat → List (semOf X mabi).Ev
  | _, 0 => []
  | k, n + 1 => T.ev k ++ T.evs (k + 1) n

/-- **One macro step along `T`** from the walk boundary `k` to the next one `k'` (`B`: the
indices where a walk step starts, LV / P4 12-19 16:27: the machine at a cut point of the
activation, or just past a producing op; the ops in between are the ones the producer absorbs):
every step in between exists, and the events are theirs, concatenated. Walk steps no machine op
produces are `hop`'s empty steps. -/
def MTrace.macro {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (k : Nat) (evs : List (semOf X mabi).Ev) (k' : Nat) : Prop :=
  k < k' ∧ B k' ∧ (∀ j, k < j → j < k' → ¬ B j) ∧ (∀ j, j < k' → ∀ n, T.len = some n → j < n) ∧
    evs = T.evs k (k' - k)

/-- **One target step of the fixed-trace semantics** (lead ruling 12-19 18:40, P4's proposal): the
target state is `(k, e)`, boundary `k` of `T` after `e` empty steps there. `E k` (a prophecy, like
`cm` / `ma`, fixed by the caller from the walk) is the number of walk steps at boundary `k` that no
machine op produces: a fall-through `Edge` pushed by the cut `Label` itself (`segprod.rs` `one_op`
`Label`), or a later step of a call that pushes several (`OriginAt.inCall`). At a cut the steps left of the path
that arrives there come first, then those the path that starts there begins with (`Cut` says where the one ends). The state decides the
step: below `E k` only an **empty step** (no machine step, no event, a running machine: an exit
takes no step, `exitFinal_cut`), at `E k` only a **macro step** to the next boundary. So a walk step
that needs the machine to move never meets an empty step, and one that needs it to stay never meets
a macro step (the spurious choice S1 allowed, P4 18:25). An empty step too is at a position within the run's length
(`WTrace.hop`): a trace leaves the states past it free, and `StepHop` / `StepSrc` would be asked there. -/
def MTrace.hop {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (x : Nat × Nat) (evs : List (semOf X mabi).Ev) (x' : Nat × Nat) :
    Prop :=
  (x.2 < E x.1 ∧ x' = (x.1, x.2 + 1) ∧ evs = [] ∧ (T.st x.1).outcome = .running ∧
    ∀ n, T.len = some n → x.1 ≤ n) ∨
  (x.2 = E x.1 ∧ x'.2 = 0 ∧ T.macro B x.1 evs x'.1)

/-- **A call that returns** (LV / P4 12-21, the pause–resume of the activation): from the boundary
`x` (at its macro step, `x.2 = E x.1`) the machine takes the ops the producer absorbs up to the call at `kc` (no
boundary, the frame's own depth; none when `kc = x.1`; P4 12-23), runs a callee and first comes back to the call's
frame depth at the boundary `kr`; every state between `kc` and `kr` is deeper (the callee's) and there is
one at least (`kc + 1 < kr`: the call enters the callee, so an ordinary step is no `Returns`; Fable
P2 on `a786ba9d`), and every step up to `kr` exists. The raise path (propagation) is not a return: it is the unwind's. -/
def MTrace.Returns {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (x : Nat × Nat) (kr : Nat) : Prop :=
  x.2 = E x.1 ∧ x.1 + 1 < kr ∧ B kr ∧
  (T.st kr).frames.length = (T.st x.1).frames.length ∧
  (∃ kc, x.1 ≤ kc ∧ kc + 1 < kr ∧
    (∀ j, x.1 < j → j ≤ kc → ¬ B j ∧ (T.st j).frames.length = (T.st x.1).frames.length) ∧
    ∀ j, kc < j → j < kr → (T.st x.1).frames.length < (T.st j).frames.length) ∧
  (∀ j, j < kr → ∀ n, T.len = some n → j < n)

/-- **One step of the activation**: a macro hop (`hop`), or a call with its return, the callee's
run taken as one step (`Returns`). -/
def MTrace.astep {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (x : Nat × Nat) (evs : List (semOf X mabi).Ev) (x' : Nat × Nat) :
    Prop :=
  T.hop B E x evs x' ∨ ∃ kr, T.Returns B E x kr ∧ x' = (kr, 0) ∧ evs = T.evs x.1 (kr - x.1)

/-- **The activation's traversal from the cut point `k0`** (LV / P4 12-21, replaces `Trav` for
`cutChecked`; lead ruling 15:35 on #2100): `i` steps of the activation from `k0`, a hop
passing no cut point, or a call with its return (`Returns`: the callee's run lies in between;
`B` / `Cut` are this activation's boundaries and cut points, and no callee state is either).
**A cut point is a position** `(k, e)`, not a boundary (P4 / Fable / LV 12-22): the machine is at the cut and the `e` empty
steps of the path that arrived there are done. So after a fall-through into a cut `Label`, a `Jcc` to one, or a call
returning just before one, the path still takes its `End Edge` at `(k, 0)` and ends at the cut point `(k, 1)`; after a `Jmp`
to one, or from a cut `Label` straight into the next, the `End Edge` is the macro step and the cut point is `(k, 0)`; and a path
may begin with empty steps of its own (a stub's `Jcc` right after the `Label`), up to `(k, E k)`. The prophecies `cm k0` / `ma k0` stay the caller's across the call. -/
inductive MTrace.ATrav {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (k0 : Nat) : Nat → Nat × Nat → Prop
  | start {x : Nat × Nat} : x.1 = k0 → Cut x → B k0 → MTrace.ATrav T B Cut E k0 0 x
  | hop {i : Nat} {x x' : Nat × Nat} {evs : List (semOf X mabi).Ev} :
      MTrace.ATrav T B Cut E k0 i x → T.hop B E x evs x' → ¬ Cut x' →
      MTrace.ATrav T B Cut E k0 (i + 1) x'
  | call {i kr : Nat} {x : Nat × Nat} :
      MTrace.ATrav T B Cut E k0 i x → T.Returns B E x kr → ¬ Cut (kr, 0) →
      MTrace.ATrav T B Cut E k0 (i + 1) (kr, 0)

/-- **Where a traversal is**: at its start's boundary, or past it, with no cut point after the start up to where it is. -/
theorem MTrace.ATrav.shape {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi}
    {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} (hCB : ∀ x, Cut x → B x.1 ∧ x.2 ≤ E x.1)
    (callee : ∀ x kr, T.Returns B E x kr → ∀ j e, x.1 < j → j < kr → ¬ Cut (j, e)) {k0 i : Nat} {x : Nat × Nat}
    (h : T.ATrav B Cut E k0 i x) :
    ∃ a, Cut (k0, a) ∧ ((x.1 = k0 ∧ a ≤ x.2) ∨
      (k0 < x.1 ∧ (∀ j e, k0 < j → j < x.1 → ¬ Cut (j, e)) ∧ ∀ e ≤ x.2, ¬ Cut (x.1, e))) := by
  induction h with
  | @start x h1 hc _ => subst h1; exact ⟨x.2, hc, .inl ⟨rfl, Nat.le_refl _⟩⟩
  | @hop i x x' evs _ hs hw ih =>
    obtain ⟨a, hc, ih⟩ := ih
    refine ⟨a, hc, ?_⟩
    rcases hs with ⟨lt, rfl, -, -⟩ | ⟨he, h0, hlt, -, none, -⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, Nat.le_succ_of_le h2⟩
      · refine .inr ⟨h1, h2, fun e he => ?_⟩
        rcases Nat.lt_or_eq_of_le he with h | h
        · exact h3 e (Nat.le_of_lt_succ h)
        · have h' : e = x.2 + 1 := h
          subst h'; exact hw
    · refine .inr ⟨?_, fun j e h1 h2 hj => ?_, fun e he' => ?_⟩
      · rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      · rcases Nat.lt_trichotomy j x.1 with h | h | h
        · rcases ih with ⟨h3, -⟩ | ⟨-, h3, -⟩
          · omega
          · exact h3 j e h1 h hj
        · subst h
          rcases ih with ⟨h3, -⟩ | ⟨-, -, h3⟩
          · omega
          · exact h3 e (by rw [he]; exact (hCB _ hj).2) hj
        · exact none j h h2 (hCB _ hj).1
      · obtain rfl : e = 0 := by omega
        rw [← h0]; exact hw
  | @call i kr x _ hr hw ih =>
    obtain ⟨a, hc, ih⟩ := ih
    have he : x.2 = E x.1 := hr.1
    have hlt : x.1 + 1 < kr := hr.2.1
    refine ⟨a, hc, .inr ⟨?_, fun j e h1 h2 hj => ?_, fun e he' => ?_⟩⟩
    · show k0 < kr
      rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    · rcases Nat.lt_trichotomy j x.1 with h | h | h
      · rcases ih with ⟨h3, -⟩ | ⟨-, h3, -⟩
        · omega
        · exact h3 j e h1 h hj
      · subst h
        rcases ih with ⟨h3, -⟩ | ⟨-, -, h3⟩
        · omega
        · exact h3 e (by rw [he]; exact (hCB _ hj).2) hj
      · exact callee _ _ hr j e h h2 hj
    · have h' : e ≤ 0 := he'
      obtain rfl : e = 0 := by omega
      exact hw

/-- **The traversal's start is determined by the position** (reviewer B on #1989; Fable 12-22), when no callee state
is a cut point of the activation. -/
theorem MTrace.ATrav.unique {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi}
    {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} (hCB : ∀ x, Cut x → B x.1 ∧ x.2 ≤ E x.1)
    (callee : ∀ x kr, T.Returns B E x kr → ∀ j e, x.1 < j → j < kr → ¬ Cut (j, e)) {k0 k0' i i' : Nat}
    {x : Nat × Nat} (h : T.ATrav B Cut E k0 i x) (h' : T.ATrav B Cut E k0' i' x) : k0 = k0' := by
  obtain ⟨a, hc, h⟩ := h.shape hCB callee
  obtain ⟨a', hc', h'⟩ := h'.shape hCB callee
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
  · exact h1.symm.trans h1'
  · exact absurd (h1 ▸ hc) (h3' a h2)
  · exact absurd (h1' ▸ hc') (h3 a' h2')
  · rcases Nat.lt_trichotomy k0 k0' with h | h | h
    · exact absurd hc' (h2 _ _ h h1')
    · exact h
    · exact absurd hc (h2' _ _ h h1)

/-- **The fixed-trace semantics**: the lowered source against the walk boundaries of `T`. -/
def semOfTrace (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) : Sem where
  Src := (semOf X mabi).Src
  Tgt := Nat × Nat
  Ev := (semOf X mabi).Ev
  srcStep := (semOf X mabi).srcStep
  tgtStep := T.astep B E
  erase := (semOf X mabi).erase
  erase_nil := (semOf X mabi).erase_nil
  erase_append := (semOf X mabi).erase_append

/-- **The machine is some signal fetches ahead of the source** (CUT-WORLD-AHEAD), at the cut's runtime and program. -/
abbrev AheadX (X : CutCtx World) (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  BeamcProofs.CertCheck.WorldAhead.Ahead X.runtime X.arch X.prog σs σt

/-- **The walk's place in its call agrees with the empty steps taken at the boundary** (EMPTY-STEPS; LV, lead
12-22 19:15). `Inv` reads the machine's state only, and an empty step does not move it, so `Inv` alone does not say
whether the walk is before the empty steps of its call or past them. Every accepted run at index `i` of the choices
`π`, whose step `n` is of the call `cl`:
* where no empty step of the path's own is taken yet (`k.2 = 0`, or the position is the path's cut point), the walk
  is at its path's first step, at the first step `cl` pushed, or at a step a macro step leads to inside one call: a
  `Jcc`'s `End Edge` (`EdgeStep`), with the machine at a cut point, a tail resolver's (`TailRes`);
* past an empty step of the path's own it is at a later step of `cl`, the one the machine makes: not its first, and no
  `End Edge`, which a `Jcc` to a cold stub pushes after its `Gc`. -/
def EmptyPos (X : CutCtx World) (W : SegCalls) (Cut : Nat × Nat → Prop) (c : Nat) (π : Nat → Nat) (i : Nat)
    (k : Nat × Nat) : Prop :=
  ∀ pi ci ar0 w0 tr, InvPath X c π i pi ci ar0 w0 tr → ∀ n ch (cl : SegprodTrace.Call W.mf W.sigs W.atoms),
    tr[i]? = some (n, ch) → W.C ci n = some cl →
      ((k.2 = 0 ∨ Cut k) → i = 0 ∨ n = cl.pB.steps.val.length ∨
        (EdgeStep W cl n ∧ Cut (k.1, k.2 + 1)) ∨
        (HandlerClobStep W cl n ∧ Cut (k.1, k.2 + 2)) ∨
        TailRes W cl) ∧
      (k.2 = 0 → ¬ Cut k → Cut (k.1, 2) → HandlerClobStep W cl n) ∧
      (k.2 ≠ 0 → ¬ Cut k → n ≠ cl.pB.steps.val.length ∧
        (EdgeStep W cl n → Cut (k.1, k.2 + 1)) ∧
        ¬ HandlerClobStep W cl n) ∧
      (k.2 = 1 → ¬ Cut k → Cut (k.1, 2) → EdgeStep W cl n)

/-- At a path's start, a cut point. -/
theorem emptyPos_start {X : CutCtx World} {W : SegCalls} {Cut : Nat × Nat → Prop} {c : Nat} {π : Nat → Nat}
    {k : Nat × Nat} (h : Cut k) : EmptyPos X W Cut c π 0 k :=
  fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => .inl rfl, fun _ hn => absurd h hn, fun _ hn => absurd h hn, fun _ hn => absurd h hn⟩

/-- It reads the choices before `i` only. -/
theorem emptyPos_congr {X : CutCtx World} {W : SegCalls} {Cut : Nat × Nat → Prop} {c : Nat} {π π' : Nat → Nat} {i : Nat}
    {k : Nat × Nat} (h : EmptyPos X W Cut c π i k) (same : ∀ j < i, π' j = π j) : EmptyPos X W Cut c π' i k :=
  fun pi ci ar0 w0 tr ⟨h1, h2, h3, h4, h5⟩ =>
    h pi ci ar0 w0 tr ⟨h1, h2, h3, h4, fun j hj => (h5 j hj).trans (same j hj)⟩

/-- **The cut hop's `Checked` instance** on the trajectory `T` with its prophecies `cm` / `ma`
(the run's `cmOf` / `memAtOf`, fixed by the caller: lead ruling 12-19 14:09), indexed by the
traversal and the path: `cm k0 pi` / `ma k0 pi` are the memories of the traversal of path `pi` that
starts at boundary `k0` of `T` (a path is traversed once per loop iteration, each time from a
different memory; reviewer B P1 on #1989). The walk's `Inv` binds `k0` with the entry CSRs and the
pin (`inv_step` keeps all three), and ties it to `T`: the current position is `i` steps of the activation from
`k0` (`MTrace.ATrav`, reviewer B's second P1), so `k0` is the start of this traversal.
A cut's contract holds at a cut point only (`Cut k`: the path that arrived there is over).
The walk's place in its call agrees with the position's empty steps (`EmptyPos`).
Every index but the exit also relates the two sides' worlds (`AheadX`, CUT-WORLD-AHEAD; `CutContract` does not say it). -/
def cutChecked (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (paths : List CPath)
    (M : Nat) (cutRank : Nat → Nat) (T : MTrace X mabi) (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) :
    Checked (semOfTrace X mabi T B E) where
  paths := paths
  cutRank := cutRank
  M := M
  Contract c σs k := Cut k ∧ ∃ entryCsr pin, CutContract X entryCsr pin c σs (T.st k.1) ∧ AheadX X σs (T.st k.1)
  Inv c π i σs k := ∃ k0 entryCsr pin, T.ATrav B Cut E k0 i k ∧ EmptyPos X W Cut c π i k ∧
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) ∧
    AheadX X σs (T.st k.1)
  Exit σs k := Exit σs (T.st k.1)

/-- `CutCompose.StepOb`, for the cut hop's `Checked` instance (stated here to keep this file
independent of the composition file). -/
def StepOb {S : Sem} (C : Checked S) : Prop :=
  ∀ c π i σs σt ev σt', C.Inv c π i σs σt → (∃ p ∈ C.paths, Extends p c π i) →
    S.tgtStep σt ev σt' →
    ∃ p ∈ C.paths, Extends p c π i ∧
      ∃ σs' evs, S.erase evs = S.erase ev ∧
        (if p.shape.src i then S.SrcPlus σs evs σs' else σs' = σs ∧ evs = []) ∧
        (if i + 1 < p.shape.len then C.Inv c (push π i (p.choice i)) (i + 1) σs' σt'
         else C.Contract p.shape.endCut σs' σt' ∨ C.Exit σs' σt')

/-- The antecedent of `inv_step`'s `hop` / `silent` / `event` for the choices `π'` at `i`. -/
abbrev RunAt (X : CutCtx World) (c : Nat) (π' : Nat → Nat) (i : Nat) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (tr : List (Nat × Nat)) : Prop :=
  InvPath X c π' (i + 1) pi ci ar0 w0 tr

/-- **The arm the walk takes is the machine's** (reviewer B, 12-22): at walk state `y` whose next choice
is `ch`, the step's condition, read in the machine's state `σt`, has the polarity `ch` names (`next_event`:
`0` takes a branch / passes a `Float`'s failure test, `1` the other way). The condition is the segment's
own node, evaluated as `StepPrem.eff` evaluates the step's writes: under every coherent valuation of the
activation. A step with no condition asks nothing. -/
def ArmTaken (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin)
    (σt : BeamcProofs.Sim.MachEv.State World) (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∀ stp ch, s.steps.val[y.2.2.1.step.val]? = some stp → choices.val[y.2.2.1.choice.val]? = some ch →
    ∀ Zn E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m) y.1 y.2.1 E ρ φ →
      BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E →
      (∀ cond th el, stp.kind = .Branch cond th el →
        evalC (wArena y.1) E ρ (BeamcProofs.SsaSym.W.Reads.ofState σt.m) cond.val =
          BeamcProofs.Sim.boolWord (decide (ch.val = 0))) ∧
      (stp.kind = .Float → stp.fails ≠ ssa_sym.sym.NONE →
        evalC (wArena y.1) E ρ (BeamcProofs.SsaSym.W.Reads.ofState σt.m) stp.fails.val =
          BeamcProofs.Sim.boolWord (decide (ch.val = 1)))

/-- **Path `p` takes the machine's arm at `i`**: every accepted run with the choices `π` up to `i` and
`p`'s at `i` is, at walk step `i`, on the machine's arm (`ArmTaken`). `StepHop` gives it for the path it
finds; `StepSrc` is asked only for such a path (a path listed for the arm not taken has no `InvBody`
after a branch: neither its position nor its literal is the machine's). -/
def OnArm (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat) (π : Nat → Nat)
    (i : Nat) (p : CPath) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits,
      TgtAt X pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
      ArmTaken X entryCsr pin σt X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y

/-- **`StepHop`** (named premise; segprod / E2, owners V2 / L1): a target step from `Inv` at
`(c, π, i)` follows the arm of a listed path `p` extending `(c, π, i)`, and is the machine hop of
walk step `i` of every accepted run with `p`'s choice at `i` (`inv_step`'s `hop`), on the machine's arm
(`OnArm`). Before the path's end the walk's place in its call agrees with the position again (`EmptyPos`). -/
def StepHop (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
        (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k', T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) →
    (∃ p ∈ paths, Extends p c π i) →
    (semOfTrace X mabi T B E).tgtStep k ev k' →
    ∃ p ∈ paths, Extends p c π i ∧
      -- no cut point is passed before the path's end (SEGPROD: a cut label ends a segment)
      (i + 1 < p.shape.len → ¬ Cut k' ∧ EmptyPos X W Cut c (push π i (p.choice i)) (i + 1) k') ∧
      OnArm X entryCsr pin c π i p (T.st k.1) ∧
      -- the run's prophecy `cm` is right at a slot the step opens
      SlotOpens X c (cm k0) (push π i (p.choice i)) i (T.st k'.1) ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
          y psT lits y',
        TgtAt X pi ci ar0 w0 i y psT lits → BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
        BeamcProofs.CertCheck.Walk.Facts y'.1 → ∀ Zn, Hop X W ci (T.st k.1) (T.st k'.1) Zn psT.lits psT
          (cm k0 pi ar0 w0) (ma k0 pi ar0 w0) X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y'

/-- **`StepSrc`** (named premise; rules 6 / 8 / 9, owners P1 / P2 / B3, composition LV): for the
path `p` the target step follows (`OnArm`), the src state `σs'` and events: they erase to the target's, the
src moves as `p.shape.src i` says, a silent walk step leaves it in place and an event restart lands
in `InvBody` (`inv_step`'s `silent` / `event`). The two sides' worlds stay related (`AheadX`): a step here may be
a whole call with its return (`MTrace.astep`), and then the relation after it is a premise the whole program hands
back from its `Stack` (Fable 12-22). -/
def StepSrc (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
        (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k' (p : CPath), T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) → p ∈ paths →
    Extends p c π i → OnArm X entryCsr pin c π i p (T.st k.1) → AheadX X σs (T.st k.1) →
    (semOfTrace X mabi T B E).tgtStep k ev k' →
    ∃ σs' evs, (semOfTrace X mabi T B E).erase evs = (semOfTrace X mabi T B E).erase ev ∧
      (if p.shape.src i then (semOfTrace X mabi T B E).SrcPlus σs evs σs'
       else σs' = σs ∧ evs = []) ∧
      (i + 1 < p.shape.len → AheadX X σs' (T.st k'.1) ∧
        (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
            y psT lits y',
          TgtAt X pi ci ar0 w0 i y psT lits → BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
          y'.2.2.2.2 = true → σs' = σs) ∧
        (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
            y psT lits ar st cur ev' ps' ar2 st2 cur2,
          TgtAt X pi ci ar0 w0 i y psT lits →
          InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs (T.st k.1) pi ci ar0 w0 y psT →
          BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev', false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          BeamcProofs.CertCheck.Walk.Facts ar2 →
          (BeamcProofs.CertCheck.CmpProphecyRun.slotOf st2 ≠ BeamcProofs.CertCheck.CmpProphecyRun.slotOf y.2.1 →
            SlotMem (cm k0 pi ar0 w0) st2 (T.st k'.1)) →
          InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs' (T.st k'.1) pi ci ar0 w0
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' ∧
          (∀ a b cc, ev' = .Branch a b cc →
            InvBodySrc X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs' (T.st k'.1) pi ci ar0 w0
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' psT)) ∧
        (∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
            (hs : ci.val < X.segs.val.length)
            y psT lits ar st cur ev' ps' ar2 st2 st3 cur2 q q' Zn vn npin,
          TgtAt X pi ci ar0 w0 i y psT lits →
          BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev', false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          BeamcProofs.CertCheck.Walk.Facts ar2 →
          smfStep { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
            ar2 ps' st2 ev' q st3 q' →
          (∃ w1 ar3 st0 stM env rd ar4 br bf trs sp ar4s st2s ps0 al smf0,
            StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits ∧
            AliveRun X.f X.cert X.abi ci.val ar0 al ∧
            certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
              X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) ∧
            certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok trs ∧
            BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st0 = ok stM ∧
            alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf ∧
            certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp ∧
            certcheck_mach.path_check.apply_src_projs ar4 stM
              { startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }
              ssa_sym.sym.NONE = ok (ar4s, st2s, ps0) ∧
            certcheck_mach.path_check.smf_cur_init ar4s X.f st2s (startBlkOf X.cert ci)
              X.cert.cut.paths.val[pi.val] = ok smf0 ∧
            WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
              { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
              (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
                certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
              ps0 (smf0, w1) i y psT q) →
          BeamcProofs.CertCheck.Walk.CohAtP
            (CutEnvV X entryCsr pin (ma k0 pi ar0 w0) Zn npin
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
            Zn (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci (T.st k'.1)
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
            (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1)) (cm k0 pi ar0 w0) (ma k0 pi ar0 w0)
            vn npin ps'.lits (ar2, st2) →
          BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch →
          (∀ a b cc, ev' = .Branch a b cc →
            SrcPart X c σs' pi ci ar0 w0 psT vn (pw k0 pi ar0 w0) st2.epoch.val
              (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog (T.st k'.1)) npin)) →
          BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn →
          BeamcProofs.CertCheck.VnLane.VnLane vn →
          (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
            X.cert.cut.paths.val[pi.val] Es ar2 q.1 ∧ Es.literal = X.link.literal ∧
            BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es) →
          (∀ Es, SmfForEs X pi ci ar0 w0 psT Es →
            SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
              X.cert.cut.paths.val[pi.val] Es ar2 q.1) →
          BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st3 vn ∧
            (∀ v, ViewFacts X.f Zn npin ar2 st2 v → ViewFacts X.f Zn npin ar2 st3 v) ∧
            (∀ E ρ,
              BeamcProofs.RouteB.Checker.MachInv.PathVal (wArena ar2) E ρ →
              E.valNode = vn →
              BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
              BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
              ViewFacts X.f Zn npin ar2 st2 E.view →
              (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
              BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
              BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) ∧
            (∃ Es, SmfDenoteAt X.runtime X.code X.m X.f X.base X.entry
              X.cert.cut.paths.val[pi.val] Es ar2 q'.1 ∧ Es.literal = X.link.literal ∧
              BeamcProofs.SsaSym.EnvTyped X.f Es ∧ X.SrcNames Es))) ∧
      (¬ i + 1 < p.shape.len →
        (Cut k' ∧ ∃ entryCsr' pin', CutContract X entryCsr' pin' p.shape.endCut σs' (T.st k'.1) ∧
            AheadX X σs' (T.st k'.1)) ∨
        Exit σs' (T.st k'.1))

/-- `Inv` at `i` reads the choices before `i` only. -/
theorem inv_congr {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {π π' : Nat → Nat} {i : Nat} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (h : Inv X entryCsr pin cm ma pw W c π i σs σt) (same : ∀ j < i, π' j = π j) :
    Inv X entryCsr pin cm ma pw W c π' i σs σt := by
  intro pi ci ar0 w0 tr hci hacc htr hlt hpre
  exact h pi ci ar0 w0 tr hci hacc htr hlt (fun j hj => (hpre j hj).trans (same j hj))

/-- **step_glue**: the step obligation of the cut hop from its three sources and `inv_step`. -/
theorem stepOb_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List CPath}
    {M : Nat} {cutRank : Nat → Nat} {T : MTrace X mabi} {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (gcG : GcGrows) (pfI : PendFreeIter X) (hCB : ∀ x, Cut x → B x.1 ∧ x.2 ≤ E x.1) (hop : StepHop X mabi T B Cut E W cm ma pw paths)
    (src : StepSrc X mabi T B Cut E W cm ma pw paths Exit) :
    StepOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) := by
  rintro c π i σs k ev k' ⟨k0, eC, pin, htv, hat, hI, hA⟩ hex hstep
  obtain ⟨p, hp, hext, hnc, harm, opens, hhop⟩ := hop k0 eC pin c π i σs k ev k' htv hat hI hex hstep
  obtain ⟨σs', evs, her, hsrc, hnext, hend⟩ := src k0 eC pin c π i σs k ev k' p htv hat hI hp hext harm hA hstep
  refine ⟨p, hp, hext, σs', evs, her, hsrc, ?_⟩
  by_cases hlt : i + 1 < p.shape.len
  · rw [if_pos hlt]
    obtain ⟨hA', sil, evt, smfF⟩ := hnext hlt
    have hI' : Inv X eC pin (cm k0) (ma k0) (pw k0) W c (push π i (p.choice i)) i σs (T.st k.1) :=
      inv_congr hI (fun j hj => by unfold push; rw [if_neg (by omega)])
    have hm : T.astep B E k ev k' := hstep
    refine ⟨k0, eC, pin, ?_, (hnc hlt).2, inv_step hI' gcG pfI
      (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi fa _ => hhop pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi fa)
      (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
        ⟨sil pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy', rfl⟩) opens evt smfF, hA'⟩
    rcases hm with hm | ⟨kr, hr, rfl, -⟩
    · exact .hop htv hm (hnc hlt).1
    · exact .call htv hr (hnc hlt).1
  · rw [if_neg hlt]
    rcases hend hlt with ⟨he, e, q, hc⟩ | hx
    · exact .inl ⟨he, e, q, hc⟩
    · exact .inr hx

end BeamcProofs.CertCheck.CutChecked
