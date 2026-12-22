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
`Label`), or a later step of a call that pushes several (`OriginAt.inCall`). At a cut point these are the steps of the
path that **arrives** there only, none of a path that starts there (P4 12-22: with two cut `Label`s in a row, the path from
the first starts at `(k, E k)` and its own `End Edge` is the macro step over the `Label`). The state decides the
step: below `E k` only an **empty step** (no machine step, no event, a running machine: an exit
takes no step, `exitFinal_cut`), at `E k` only a **macro step** to the next boundary. So a walk step
that needs the machine to move never meets an empty step, and one that needs it to stay never meets
a macro step (the spurious choice S1 allowed, P4 18:25). -/
def MTrace.hop {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (x : Nat × Nat) (evs : List (semOf X mabi).Ev) (x' : Nat × Nat) :
    Prop :=
  (x.2 < E x.1 ∧ x' = (x.1, x.2 + 1) ∧ evs = [] ∧ (T.st x.1).outcome = .running) ∨
  (x.2 = E x.1 ∧ x'.2 = 0 ∧ T.macro B x.1 evs x'.1)

/-- **The traversal from `k0`** (reviewer B P1 on #1989, round 2): boundary `k` of `T` is reached
from the boundary `k0` (`B k0`: the cut is a walk boundary) by `i` hops. It binds the traversal
index `k0` of the prophecies to the trajectory: every predecessor of `k` is a boundary (`B k0` for
the first, `macro`'s `B k'` after), and `macro` leaves no boundary in between (reviewer B P2). -/
def MTrace.trav {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (k0 : Nat) : Nat → Nat × Nat → Prop
  | 0, x => x.1 = k0 ∧ B k0
  | i + 1, x => ∃ xm evs, T.trav B E k0 i xm ∧ T.hop B E xm evs x

/-- **The traversal from the cut point `k0`** (`trav`, with `Cut`: the indices where the machine
is at a cut point of the activation, a subset of `B`): `k0` is a cut point and none is passed
after it up to `k`. With empty steps `trav` alone does not fix `k0`, but `k0` is the last cut
point at or before `k`, so it is unique (reviewer B P1 / P2 on #1989). -/
def MTrace.Trav {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B Cut : Nat → Prop) (E : Nat → Nat) (k0 i : Nat) (k : Nat × Nat) : Prop :=
  T.trav B E k0 i k ∧ Cut k0 ∧ ∀ j, k0 < j → j ≤ k.1 → ¬ Cut j

/-- **A call that returns** (LV / P4 12-21, the pause–resume of the activation): from the boundary
`x` (at its macro step, `x.2 = E x.1`) the machine runs a callee and first comes back to the call's
frame depth at the boundary `kr`; every state in between is deeper (the callee's) and there is
one at least (`x.1 + 1 < kr`: the call enters the callee, so an ordinary step is no `Returns`; Fable
P2 on `a786ba9d`), and every step up to `kr` exists. The raise path (propagation) is not a return: it is the unwind's. -/
def MTrace.Returns {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (x : Nat × Nat) (kr : Nat) : Prop :=
  x.2 = E x.1 ∧ x.1 + 1 < kr ∧ B kr ∧
  (T.st kr).frames.length = (T.st x.1).frames.length ∧
  (∀ j, x.1 < j → j < kr → (T.st x.1).frames.length < (T.st j).frames.length) ∧
  (∀ j, j < kr → ∀ n, T.len = some n → j < n)

/-- **One step of the activation**: a macro hop (`hop`), or a call with its return, the callee's
run taken as one step (`Returns`). -/
def MTrace.astep {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B : Nat → Prop) (E : Nat → Nat) (x : Nat × Nat) (evs : List (semOf X mabi).Ev) (x' : Nat × Nat) :
    Prop :=
  T.hop B E x evs x' ∨ ∃ kr, T.Returns B E x kr ∧ x' = (kr, 0) ∧ evs = T.evs x.1 (kr - x.1)

/-- **A step lands inside the traversal it extends** (P4 / LV / Fable 12-22): at no cut point, or at one whose
empty steps are still to come (`x'.2 < E x'.1`): a fall-through into a cut `Label`, a `Jcc` to one, or a call
returning just before one leaves the machine at the cut while the path has its `End Edge` to go, an empty step
there. At `(k', E k')` the path is over, and the traversal from this cut point begins (`ATrav.start`). So `k0` is
the last cut point whose empty steps are done, and it is the only one (`ATrav.unique`). -/
def Within (Cut : Nat → Prop) (E : Nat → Nat) (x' : Nat × Nat) : Prop :=
  Cut x'.1 → x'.2 < E x'.1

/-- **The activation's traversal from the cut point `k0`** (LV / P4 12-21, replaces `Trav` for
`cutChecked`; lead ruling 15:35 on #2100): `i` steps of the activation from `k0`, a hop
that stays within it (`Within`: past no cut point), or a call with its return (`Returns`: the callee's run lies in between;
`B` / `Cut` are this activation's boundaries and cut points, and no callee state is either). The prophecies `cm k0` / `ma k0` stay the caller's across the call. -/
inductive MTrace.ATrav {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} (T : MTrace X mabi)
    (B Cut : Nat → Prop) (E : Nat → Nat) (k0 : Nat) : Nat → Nat × Nat → Prop
  | start {x : Nat × Nat} : x.1 = k0 → x.2 = E k0 → Cut k0 → B k0 → MTrace.ATrav T B Cut E k0 0 x
  | hop {i : Nat} {x x' : Nat × Nat} {evs : List (semOf X mabi).Ev} :
      MTrace.ATrav T B Cut E k0 i x → T.hop B E x evs x' → Within Cut E x' →
      MTrace.ATrav T B Cut E k0 (i + 1) x'
  | call {i kr : Nat} {x : Nat × Nat} :
      MTrace.ATrav T B Cut E k0 i x → T.Returns B E x kr → Within Cut E (kr, 0) →
      MTrace.ATrav T B Cut E k0 (i + 1) (kr, 0)

/-- **Where a traversal is**: at its start with the empty steps there done, or past it, with every cut point in
between passed by a callee only, so none, and at a cut point only while empty steps are left. -/
theorem MTrace.ATrav.shape {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi}
    {B Cut : Nat → Prop} {E : Nat → Nat} (hCB : ∀ j, Cut j → B j)
    (callee : ∀ x kr, T.Returns B E x kr → ∀ j, x.1 < j → j < kr → ¬ Cut j) {k0 i : Nat} {x : Nat × Nat}
    (h : T.ATrav B Cut E k0 i x) :
    Cut k0 ∧ ((x.1 = k0 ∧ x.2 = E k0) ∨
      (k0 < x.1 ∧ (∀ j, k0 < j → j < x.1 → ¬ Cut j) ∧ (Cut x.1 → x.2 < E x.1))) := by
  induction h with
  | start h1 h2 hc _ => exact ⟨hc, .inl ⟨h1, h2⟩⟩
  | @hop i x x' evs _ hs hw ih =>
    obtain ⟨hc, ih⟩ := ih
    refine ⟨hc, .inr ?_⟩
    rcases hs with ⟨lt, rfl, -, -⟩ | ⟨he, -, hlt, -, none, -⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · rw [h1] at lt; omega
      · exact ⟨h1, h2, hw⟩
    · refine ⟨?_, fun j h1 h2 hj => ?_, hw⟩
      · rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      · rcases Nat.lt_trichotomy j x.1 with h | h | h
        · rcases ih with ⟨h3, -⟩ | ⟨-, h3, -⟩
          · omega
          · exact h3 j h1 h hj
        · subst h
          rcases ih with ⟨h3, -⟩ | ⟨-, -, h3⟩
          · omega
          · have := h3 hj; omega
        · exact none j h h2 (hCB j hj)
  | @call i kr x _ hr hw ih =>
    obtain ⟨hc, ih⟩ := ih
    have he : x.2 = E x.1 := hr.1
    have hlt : x.1 + 1 < kr := hr.2.1
    refine ⟨hc, .inr ⟨?_, fun j h1 h2 hj => ?_, hw⟩⟩
    · show k0 < kr
      rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    · rcases Nat.lt_trichotomy j x.1 with h | h | h
      · rcases ih with ⟨h3, -⟩ | ⟨-, h3, -⟩
        · omega
        · exact h3 j h1 h hj
      · subst h
        rcases ih with ⟨h3, -⟩ | ⟨-, -, h3⟩
        · omega
        · have := h3 hj; omega
      · exact callee _ _ hr j h h2 hj

/-- **The traversal's start is determined by the state** (reviewer B on #1989; Fable 12-22), when no callee state
is a cut point of the activation. -/
theorem MTrace.ATrav.unique {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi}
    {B Cut : Nat → Prop} {E : Nat → Nat} (hCB : ∀ j, Cut j → B j)
    (callee : ∀ x kr, T.Returns B E x kr → ∀ j, x.1 < j → j < kr → ¬ Cut j) {k0 k0' i i' : Nat} {x : Nat × Nat}
    (h : T.ATrav B Cut E k0 i x) (h' : T.ATrav B Cut E k0' i' x) : k0 = k0' := by
  obtain ⟨hc, h⟩ := h.shape hCB callee
  obtain ⟨hc', h'⟩ := h'.shape hCB callee
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
  · exact h1.symm.trans h1'
  · rw [← h1] at hc h2
    have := h3' hc; omega
  · rw [← h1'] at hc' h2'
    have := h3 hc'; omega
  · rcases Nat.lt_trichotomy k0 k0' with h | h | h
    · exact absurd hc' (h2 _ h h1')
    · exact h
    · exact absurd hc (h2' _ h h1)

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

/-- **The cut hop's `Checked` instance** on the trajectory `T` with its prophecies `cm` / `ma`
(the run's `cmOf` / `memAtOf`, fixed by the caller: lead ruling 12-19 14:09), indexed by the
traversal and the path: `cm k0 pi` / `ma k0 pi` are the memories of the traversal of path `pi` that
starts at boundary `k0` of `T` (a path is traversed once per loop iteration, each time from a
different memory; reviewer B P1 on #1989). The walk's `Inv` binds `k0` with the entry CSRs and the
pin (`inv_step` keeps all three), and ties it to `T`: the current boundary is `i` macro steps from
`k0` (`MTrace.trav`, reviewer B's second P1), so `k0` is the start of this traversal.
A cut's contract holds once the empty steps there are done (`k.2 = E k.1`): the path that arrived is over.
Every index but the exit also relates the two sides' worlds (`AheadX`, CUT-WORLD-AHEAD; `CutContract` does not say it). -/
def cutChecked (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (paths : List CPath)
    (M : Nat) (cutRank : Nat → Nat) (T : MTrace X mabi) (B Cut : Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory)
    (ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.Rets)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) :
    Checked (semOfTrace X mabi T B E) where
  paths := paths
  cutRank := cutRank
  M := M
  Contract c σs k := k.2 = E k.1 ∧ ∃ entryCsr pin, CutContract X entryCsr pin c σs (T.st k.1) ∧ AheadX X σs (T.st k.1)
  Inv c π i σs k := ∃ k0 entryCsr pin, T.ATrav B Cut E k0 i k ∧ Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) ∧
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
(`OnArm`). -/
def StepHop (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B Cut : Nat → Prop) (E : Nat → Nat) (W : SegCalls) (cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory)
    (ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.Rets) (paths : List CPath) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k', T.ATrav B Cut E k0 i k → Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) →
    (∃ p ∈ paths, Extends p c π i) →
    (semOfTrace X mabi T B E).tgtStep k ev k' →
    ∃ p ∈ paths, Extends p c π i ∧
      -- no cut point is passed before the path's end (SEGPROD: a cut label ends a segment)
      (i + 1 < p.shape.len → Within Cut E k') ∧
      OnArm X entryCsr pin c π i p (T.st k.1) ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
          y psT lits y',
        TgtAt X pi ci ar0 w0 i y psT lits → BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
        BeamcProofs.CertCheck.Walk.Facts y'.1 → ∀ Zn, Hop X W ci (T.st k.1) (T.st k'.1) Zn psT.lits psT (cm k0 pi) (ma k0 pi) X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y'

/-- **`StepSrc`** (named premise; rules 6 / 8 / 9, owners P1 / P2 / B3, composition LV): for the
path `p` the target step follows (`OnArm`), the src state `σs'` and events: they erase to the target's, the
src moves as `p.shape.src i` says, a silent walk step leaves it in place and an event restart lands
in `InvBody` (`inv_step`'s `silent` / `event`). The two sides' worlds stay related (`AheadX`): a step here may be
a whole call with its return (`MTrace.astep`), and then the relation after it is a premise the whole program hands
back from its `Stack` (Fable 12-22). -/
def StepSrc (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B Cut : Nat → Prop) (E : Nat → Nat) (W : SegCalls) (cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory)
    (ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.Rets) (paths : List CPath)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k' (p : CPath), T.ATrav B Cut E k0 i k →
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
          InvBody X entryCsr pin c (cm k0) (ma k0) (pw k0) W σs' (T.st k'.1) pi ci ar0 w0
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')) ∧
      (¬ i + 1 < p.shape.len →
        (k'.2 = E k'.1 ∧ ∃ entryCsr' pin', CutContract X entryCsr' pin' p.shape.endCut σs' (T.st k'.1) ∧
            AheadX X σs' (T.st k'.1)) ∨
        Exit σs' (T.st k'.1))

/-- `Inv` at `i` reads the choices before `i` only. -/
theorem inv_congr {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets} {W : SegCalls} {π π' : Nat → Nat} {i : Nat} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (h : Inv X entryCsr pin cm ma pw W c π i σs σt) (same : ∀ j < i, π' j = π j) :
    Inv X entryCsr pin cm ma pw W c π' i σs σt := by
  intro pi ci ar0 w0 tr hci hacc htr hlt hpre
  exact h pi ci ar0 w0 tr hci hacc htr hlt (fun j hj => (hpre j hj).trans (same j hj))

/-- **step_glue**: the step obligation of the cut hop from its three sources and `inv_step`. -/
theorem stepOb_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List CPath}
    {M : Nat} {cutRank : Nat → Nat} {T : MTrace X mabi} {B Cut : Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.Rets}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (gcG : GcGrows) (pfI : PendFreeIter X) (hCB : ∀ j, Cut j → B j) (hop : StepHop X mabi T B Cut E W cm ma pw paths)
    (src : StepSrc X mabi T B Cut E W cm ma pw paths Exit) :
    StepOb (cutChecked X mabi paths M cutRank T B Cut E W cm ma pw Exit) := by
  rintro c π i σs k ev k' ⟨k0, eC, pin, htv, hI, hA⟩ hex hstep
  obtain ⟨p, hp, hext, hnc, harm, hhop⟩ := hop k0 eC pin c π i σs k ev k' htv hI hex hstep
  obtain ⟨σs', evs, her, hsrc, hnext, hend⟩ := src k0 eC pin c π i σs k ev k' p htv hI hp hext harm hA hstep
  refine ⟨p, hp, hext, σs', evs, her, hsrc, ?_⟩
  by_cases hlt : i + 1 < p.shape.len
  · rw [if_pos hlt]
    obtain ⟨hA', sil, evt⟩ := hnext hlt
    have hI' : Inv X eC pin (cm k0) (ma k0) (pw k0) W c (push π i (p.choice i)) i σs (T.st k.1) :=
      inv_congr hI (fun j hj => by unfold push; rw [if_neg (by omega)])
    have hm : T.astep B E k ev k' := hstep
    refine ⟨k0, eC, pin, ?_, inv_step hI' gcG pfI hhop sil evt, hA'⟩
    rcases hm with hm | ⟨kr, hr, rfl, -⟩
    · exact .hop htv hm (hnc hlt)
    · exact .call htv hr (hnc hlt)
  · rw [if_neg hlt]
    rcases hend hlt with ⟨he, e, q, hc⟩ | hx
    · exact .inl ⟨he, e, q, hc⟩
    · exact .inr hx

end BeamcProofs.CertCheck.CutChecked
