import BeamcProofs.RouteB.Checker.CutExitGlue
import BeamcProofs.RouteB.Checker.CutDepth
import BeamcProofs.RouteB.Checker.CutPathsOf
import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.Checker.PropOps
import BeamcProofs.RouteB.Checker.RaiseFrom
import BeamcProofs.CertCheck.CutFrame
import BeamcProofs.CertCheck.LeftAt
import BeamcProofs.Sim.MachEvLanding
import Mathlib.Logic.Equiv.List

/-!
# The whole-program `Checked` instance of the cut hop (LV, CUT-SELHOP; lead 12-20 19:56)

A `Checked (machSem …)` relates the small-step machine `MachEv` across functions:
`CallFunc` / `CallInd` enter a callee, `ret` with `frames ≠ []` returns into a caller,
`tailFunc` / `tailInd` jump into another function. A per-function instance `cutChecked X_f` cannot
end a path there (the target runs on, in another function: neither `f`'s cut contract nor a
stopped `Exit`). This file builds the one whole-program instance, from the per-function
pieces (`X g`, G7's `Top/CutCtxOf.cutCtxOf`, and the per-function paths, `PathsOf (X g)`).

**Index.** `Checked`'s cuts are `Nat`; the whole-program cut `WCut` is encoded (`Encodable`):
* `cut g c`: cut `c` of function `g`; its contract is `CutContract (X g)` with the machine's frame there
  (`CutStart`) and the stack;
* `resume g c ch`: back in a caller after a call returned; `ch` are the caller's choices from cut
  `c` through the call step (inclusive). Its contract is the caller's `Inv` at index `|ch|`.
* `left g c ch b`: the target's builtin of a tail BIF has returned into `g`'s frame, whose exit and `Ret` are left; the
  source waits at its `TailCallBif` row until then (TAIL-BIF-LAST). Its contract is `g`'s `Inv` at index `|ch|`, every
  accepted path there past a tail BIF's barrier (`LeftAll`; at `cut` and `resume` indices none is, `LeftNone`). The
  events of that row are owed (`oweL`). `b`: whether the source moved to the row in the step that led here.

**Paths.** A per-function path is cut at each call / return / tail step (`StepKind`); each piece
ends with that step and so has at least one step:
* a piece ending at a call or a tail call, copied once per callee `h` with the step's choice
  rewritten to `h`, ends at `cut h (entry h)`;
* a piece ending at a return, copied once per continuation (a `resume …`, or the top) with the
  step's choice rewritten to the continuation's code, ends at that `resume` (the top copy ends in
  `Exit`);
* every other piece ends where the per-function path ends.

The first piece of a path starts at `cut g c`, the others at `resume g c ch`. The rewritten choice
makes the end cut a function of the choices, so `DeterminedOb` (c) carries over.

**Inv.** On a piece from `cut g c` at index `i`: the per-function `Inv` at `(c, π, i)`; on a piece
from `resume g c ch` at index `i`: the per-function `Inv` at `(c, ch ++ π, |ch| + i)`. Both with
the stack relation.

**Stack.** `Stack ks σs σt` relates the pending caller activations `ks` (`Kont`) to the target's
`frames` and the source's continuations. It is a parameter here (CUT-P-CALLEE's CALLPOST part,
LV): a return out of the top activation that satisfies the return relation (return words
represent the value, callee-saved registers and `sp` restored, the heap view only grows) lands in
the caller's `resume` contract. Reserved for exceptions (lead 19:57, `NO-CAUGHT-EDGE`): an
exceptional return lands in the caller's `resume` contract too (the caller's exception arm);
a caller activation without a handler is unwound by the source in one step while the target
returns frame by frame, so `Stack` relates a target frame to a source that is already unwinding
(EXC-UNWIND-MULTI, open), and those target returns are stutter steps.

**The run** (#1989's fixed-trace semantics, reviewer B's P1 there). The instance is on one run
`R` of the whole program (`WRun`: the trajectory `T`, its walk boundaries `B`, cut points `Cut` and
empty steps `E`), as the per-function `cutChecked` is: the target state is `(k, e)` and a target
step is `T.hop`. The walk's prophecies are per traversal (`P.cm g k0`, …): a path of `g` is walked
once per pass through a loop, each time from other memories, so one prophecy per function would
make `Inv` unprovable. The traversal `k0` is bound to the trajectory on every piece by the
activation's traversal `WRun.ATrav` (reviewer B P1 on #2100): from the cut point `k0`, hops in the
frame that pass no cut point, and call steps that skip the callee's run to where it returns
(`WRun.Returns`); so a piece from a resume point carries the caller's traversal from before the
call. The passage from the runs to the hop (boot, dead, guard) is
`CutWholeRuns` and `Top/CutSelHop.lean` (COMPOSE-CUT-TRACE).

**Rank.** Call, return and tail steps are source steps (the source calls, returns, tail-calls), so
those pieces are not constrained by `empty_desc`. `cutRank (resume g …)` is above every cut rank
of `g`; `M` is above every piece length.

First draft: definitions and the encoding only. The step kinds are a data field (`WProg.kind`)
with a named well-formedness premise to come (read from the certificate's segments).
-/

namespace BeamcProofs.RouteB.Checker.CutWhole

open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutExitGlue
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.CutRank
open BeamcCore.CertCheck
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type}

/-! ## The index -/

/-- A whole-program cut. -/
inductive WCut where
  | cut (g c : Nat)
  | resume (g c : Nat) (ch : List Nat)
  /-- A target returning frame by frame through activations the source has not unwound yet
  (EXC-UNWIND-MULTI): the `L`-step propagation code of the frame it is in. -/
  | unwind (L : Nat)
  /-- A tail BIF's builtin has returned into the frame of `g`, whose exit and return are left to run; the source waits
  at the `TailCallBif` row (TAIL-BIF-LAST). -/
  | left (g c : Nat) (ch : List Nat) (b : Bool)
  deriving DecidableEq

def WCut.toSum : WCut → (Nat × Nat) ⊕ ((Nat × Nat × List Nat) ⊕ (Nat ⊕ (Nat × Nat × List Nat × Bool)))
  | .cut g c => .inl (g, c)
  | .resume g c ch => .inr (.inl (g, c, ch))
  | .unwind L => .inr (.inr (.inl L))
  | .left g c ch b => .inr (.inr (.inr (g, c, ch, b)))

def WCut.ofSum : (Nat × Nat) ⊕ ((Nat × Nat × List Nat) ⊕ (Nat ⊕ (Nat × Nat × List Nat × Bool))) → WCut
  | .inl (g, c) => .cut g c
  | .inr (.inl (g, c, ch)) => .resume g c ch
  | .inr (.inr (.inl L)) => .unwind L
  | .inr (.inr (.inr (g, c, ch, b))) => .left g c ch b

instance : Encodable WCut :=
  Encodable.ofLeftInverse WCut.toSum WCut.ofSum (by intro w; cases w <;> rfl)

/-- The `Nat` cut of a whole-program cut. -/
def wc (w : WCut) : Nat := Encodable.encode w

/-- The whole-program cut of a `Nat` cut. -/
def dec (n : Nat) : Option WCut := Encodable.decode₂ WCut n

theorem dec_wc (w : WCut) : dec (wc w) = some w := Encodable.encodek₂ w

theorem wc_of_dec {n : Nat} {w : WCut} (h : dec n = some w) : wc w = n :=
  Encodable.mem_decode₂.mp h

theorem wc_inj : Function.Injective wc := Encodable.encode_injective

/-- What a return lands in: a caller's `resume`, or the top (the run ends). `0` is the top. -/
def contCode : Option WCut → Nat
  | none => 0
  | some w => wc w + 1

/-- The choice of a step that raises or calls the runtime: where it lands, and whether the source moves there (it
does when silent rows stand before its row). -/
def landCode (w : WCut) (b : Bool) : Nat :=
  2 * wc w + b.toNat

/-! ## The program -/

/-- The kind of one per-function walk step: calls, returns, tail calls and raises end a piece. A
raise is `CallRt Raise` (T9, `End Raise`): the runtime records the exception and returns the
non-value in the frame (`RowSem.raise`, a `.next` row); the frame's propagation code
(`Jmp propagate; MovRI; [FrameExit]; Ret`, `mach.rs` `SsaTerm::Raise`) follows. -/
inductive StepKind where
  | plain
  | call
  | ret
  | tail
  | raise
  /-- A runtime call paired with a source event (a `Barrier` other than `B_CALL_DIRECT` and the
  target-only `B_BIFCMP`, which pairs with no source event and neither raises nor collects): it
  returns to the next op, or it raises (E2-PPROP: the target then runs the frame's propagation
  code, `exit: NONE`). -/
  | rtcall
  deriving DecidableEq

/-- How a piece's last step counts as a source step: a call, return or tail call is one (the
source calls, returns, tail-calls); a raise is not (the source stays at its raise while the
target runs the propagation code: EXC-UNWIND-MULTI); a plain end is as the path says. -/
def lastSrc : StepKind → Option Bool
  | .plain => none
  | .raise => some false
  | .rtcall => none
  | _ => some true

/-- The kind of segment step `st`: a direct-call barrier (`Barrier(B_CALL_DIRECT, …)`, T7) is a
call; an `End` is a return, tail call or raise by its `SegEnd` (`ends`, the last entry for `st`,
as `certcheck_mach::end_of`); every other step is plain. -/
def kindOfStep (s : opt_verify.seg.Segment) (st : Nat) : StepKind :=
  match s.steps.val[st]? with
  | some stp =>
    match stp.kind with
    | .Barrier b _ _ _ =>
      if b = certcheck_mach.path_check.B_CALL_DIRECT then .call
      else if b = mach_verify.segprod.B_BIFCMP then .plain
      else .rtcall
    | .End =>
      match ((s.ends.val.reverse.find? (fun e => e.1.val = st)).map (·.2) :
          Option opt_verify.seg.SegEnd) with
      | some (.Return _) => .ret
      | some (.TailCall _ _ _) => .tail
      | some (.Raise _ _) => .raise
      | some .Unreachable => .ret
      | _ => .plain
    | _ => .plain
  | none => .plain

/-- The kind of step `j` of a walk trace. -/
def kindOfTrace (s : opt_verify.seg.Segment) (tr : List (Nat × Nat)) (j : Nat) : StepKind :=
  ((tr[j]?).map (fun e => kindOfStep s e.1)).getD .plain

/-- The whole program as the composition reads it: one `CutCtx` and path list per function
(`X g`, `paths g`; `PathsOf (X g) (paths g)`), the entry cut of each function, and for each listed
path the segment and arm trace it is read off (`seg`, `trace`; `TraceOk`). Every `X g` shares the
machine and the source (`Shared`). -/
structure WProg (World : Type) where
  arch : MachEv.Arch
  prog : MachEv.Prog
  tbl : MachEv.AbiTable World
  runtime : Runtime World
  code : FullSsa.Program
  nfun : Nat
  X : Nat → CutCtx World
  paths : Nat → List CPath
  entry : Nat → Nat
  seg : Nat → CPath → opt_verify.seg.Segment
  trace : Nat → CPath → List (Nat × Nat)
  /-- The lengths of the frames' propagation code, in `MachEv` steps: after a call (E2-PPROP, T11,
  `segprod.rs` `prop_block`) `CmpRI; Jcc; Label; MovRI; Ret`, with a `FrameExit` before the `Ret`
  in a framed function (5 or 6); after a raise `Jmp; Label; MovRI; [FrameExit]; Ret` (4 or 5). Each further `Label`
  at the block's start is one step more. -/
  ulens : List Nat
  /-- **The unwinding relation** at step `j` of an `L`-step propagation code (EXC-UNWIND-MULTI):
  the source stopped at its raise, its stack intact (on the cut route no barrier has an
  exception handler, `tgt_cover`'s `CC_COVER`, so an exception that leaves its frame leaves every
  compiled frame and the source unwinds once, at the run's end; a BIF call whose own code checks
  for the exception, U1, goes on in its frame and is not related here); the target at step `j` of the propagation code of a frame
  it returns from, the returned word the non-value and the exception words the source's exception.
  Its step obligations are `UnwStep`. -/
  unw : Nat → Nat → State World → MachEv.State World → Prop
  /-- Each function's walk prophecies, per traversal (`CutWalk.Inv`'s `cm` / `ma` / `pw` at the
  traversal's start `k0`, as `cutChecked` reads them: #1989, reviewer B P1): `cm g k0` are the
  memories of the walk of `g`'s path traversal that starts at boundary `k0` of the run. -/
  cm : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm
  ma : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa
  pw : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets
  /-- Each function's segment calls (`CutWalk.Inv`'s `W`). -/
  W : Nat → SegCalls

/-- **The kind of step `i` of path `p` of `g`**: read off its trace. -/
def WProg.kind (P : WProg World) (g : Nat) (p : CPath) (i : Nat) : StepKind :=
  kindOfTrace (P.seg g p) (P.trace g p) i

/-- Each listed path is the arm run of its trace (`PathsOf`: `ArmRun`, `cpathOf`'s `len` and
`choice`), and paths of one cut share their segment. -/
def WProg.TraceOk (P : WProg World) : Prop :=
  (∀ g p, p ∈ P.paths g →
    (∃ arms, BeamcProofs.CertCheck.ArmsReach.ArmRun (P.seg g p) 0 arms (P.trace g p)) ∧
    p.shape.len = (P.trace g p).length ∧
    ∀ j, p.choice j = BeamcProofs.CertCheck.CutShape.choiceAt (P.trace g p) j) ∧
  ∀ g p q, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
    P.seg g p = P.seg g q

/-- Every function's context is over the shared machine and source. -/
def WProg.Shared (P : WProg World) : Prop :=
  ∀ g, g < P.nfun → (P.X g).arch = P.arch ∧ (P.X g).prog = P.prog ∧ (P.X g).tbl = P.tbl ∧
    (P.X g).runtime = P.runtime ∧ (P.X g).code = P.code ∧ (P.X g).func = g

/-! ## The run (the fixed-trace semantics of #1989, for the whole program) -/

/-- The machine and source of the whole program. -/
abbrev semM (P : WProg World) (mabi : MachEv.Abi) : Sem :=
  machSem P.arch mabi P.prog P.tbl P.runtime P.code

/-- **A fixed `MachEv` trajectory of the whole program** (`CutChecked.MTrace`, which is per
`CutCtx`, over the whole program's machine): its states, the events of each step, its length
(`none`: infinite); every step is a `MachEv` step. -/
structure WTrace (P : WProg World) (mabi : MachEv.Abi) where
  st : Nat → MachEv.State World
  ev : Nat → List (semM P mabi).Ev
  len : Option Nat
  step : ∀ k, (∀ n, len = some n → k < n) → (semM P mabi).tgtStep (st k) (ev k) (st (k + 1))

/-- The events of `n` steps of `T` from index `k` (`MTrace.evs`). -/
def WTrace.evs {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) :
    Nat → Nat → List (semM P mabi).Ev
  | _, 0 => []
  | k, n + 1 => T.ev k ++ T.evs (k + 1) n

/-- One macro step from walk boundary `k` to the next one `k'` (`MTrace.macro`). -/
def WTrace.macro {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) (B : Nat → Prop)
    (k : Nat) (evs : List (semM P mabi).Ev) (k' : Nat) : Prop :=
  k < k' ∧ B k' ∧ (∀ j, k < j → j < k' → ¬ B j) ∧ (∀ j, j < k' → ∀ n, T.len = some n → j < n) ∧
    evs = T.evs k (k' - k)

/-- One target step (`MTrace.hop`): an empty step below `E k`, a macro step at `E k`. An empty step too is at a
position within the run's length: a trace leaves the states past it free, and the step premises would be asked there. -/
def WTrace.hop {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) (B : Nat → Prop)
    (E : Nat → Nat) (x : Nat × Nat) (evs : List (semM P mabi).Ev) (x' : Nat × Nat) : Prop :=
  (x.2 < E x.1 ∧ x' = (x.1, x.2 + 1) ∧ evs = [] ∧ (T.st x.1).outcome = .running ∧ ∀ n, T.len = some n → x.1 ≤ n) ∨
  (x.2 = E x.1 ∧ x'.2 = 0 ∧ T.macro B x.1 evs x'.1)

/-- A step is between two states of the run: within its length. -/
theorem WTrace.hop_in {P : WProg World} {mabi : MachEv.Abi} {T : WTrace P mabi} {B : Nat → Prop}
    {E : Nat → Nat} {x x' : Nat × Nat} {evs : List (semM P mabi).Ev} (h : T.hop B E x evs x') :
    (∀ n, T.len = some n → x.1 ≤ n) ∧ ∀ n, T.len = some n → x'.1 ≤ n := by
  rcases h with ⟨-, rfl, -, -, hin⟩ | ⟨-, -, hlt, -, -, hlen, -⟩
  · exact ⟨hin, hin⟩
  · have hlt : x.1 < x'.1 := hlt
    refine ⟨fun n hn => Nat.le_of_lt (hlen x.1 hlt n hn), fun n hn => ?_⟩
    have := hlen (x'.1 - 1) (by omega) n hn
    omega

/-- **The run the whole-program instance is on**: the trajectory and its prophecies, as for
`cutChecked` (`B`: the walk boundaries, `Cut`: the cut points, `E`: the empty steps), and the positions in a
propagation code (`U`), where no walk is (UNW-BOUNDARY). -/
structure WRun (P : WProg World) (mabi : MachEv.Abi) where
  T : WTrace P mabi
  B : Nat → Prop
  Cut : Nat × Nat → Prop
  E : Nat → Nat
  U : Nat → Prop

/-- **A call returns** (reviewer B P1 on #2100): from the walk boundary `x` (a macro step's start,
`x.2 = E x.1`) the machine takes the ops the producer absorbs up to the call at `kc` (no boundary, the frame's own
depth; none when `kc = x.1`; P4 12-23) and enters a callee, which returns into the same frame at boundary `kr`: the
frame stack is deeper at every index strictly between `kc` and `kr` (at least one: the callee runs, so a plain
step is not a `Returns`, Fable P2 on #2100) and back to its depth at `kr`. -/
def WRun.Returns {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (x : Nat × Nat)
    (kr : Nat) : Prop :=
  x.2 = R.E x.1 ∧ x.1 + 1 < kr ∧ R.B kr ∧
    (R.T.st kr).frames.length = (R.T.st x.1).frames.length ∧
    (∃ kc, x.1 ≤ kc ∧ kc + 1 < kr ∧
      (∀ j, x.1 < j → j ≤ kc → ¬ R.B j ∧ (R.T.st j).frames.length = (R.T.st x.1).frames.length) ∧
      ∀ j, kc < j → j < kr → (R.T.st x.1).frames.length < (R.T.st j).frames.length) ∧
    (∀ j, j < kr → ∀ n, R.T.len = some n → j < n)

/-- **The positions of a propagation code's steps** (UNW-BOUNDARY): from position `k`, step `j` of an `L`-step code,
position `k` has no empty step, and each step the run makes there ends at a boundary, with no empty step where the
code goes on (nothing is asked past the run's length: a trace leaves those states free; reviewer B 12-22). It stands
beside the unwinding relation: the state alone does not tell a propagation code from a walk that passes one of its ops
holding the non-value. -/
def WRun.UnwPos {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (L j k : Nat) : Prop :=
  (j < L → R.E k = 0) ∧ ∀ m, m < L - j → (∀ n, R.T.len = some n → k + m < n) →
    R.B (k + m + 1) ∧ (m + 1 < L - j → R.E (k + m + 1) = 0)

/-- After a step of the code the run makes. -/
theorem WRun.UnwPos.next {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {L j k : Nat}
    (h : R.UnwPos L j k) (hk : ∀ n, R.T.len = some n → k < n) : R.UnwPos L (j + 1) (k + 1) := by
  refine ⟨fun hj => (h.2 0 (by omega) hk).2 (by omega), fun m hm hlen => ?_⟩
  have h1 := h.2 (m + 1) (by omega) (fun n hn => by have := hlen n hn; omega)
  rw [show k + (m + 1) = k + 1 + m by omega] at h1
  exact ⟨h1.1, fun hm' => h1.2 (by omega)⟩

/-- **An activation's traversal** (`MTrace.ATrav` for the whole program; reviewer B P1 on #2100): the
boundary `k` is `i` walk steps of the activation from the cut point `k0`: a hop in the frame that
passes no cut point (a position, `MTrace.ATrav`) and keeps the frame depth (so a callee's `Ret` does not carry the
callee's traversal into its caller; Fable 12-22), or a call step that skips the callee's run and lands where the callee
returns (`Returns`). It binds the traversal `k0` of the prophecies to the trajectory on every
piece, including a piece from a resume point. -/
inductive WRun.ATrav {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (k0 : Nat) :
    Nat → Nat × Nat → Prop
  | start {x : Nat × Nat} : x.1 = k0 → R.Cut x → R.B k0 → R.ATrav k0 0 x
  | hop {i : Nat} {x x' : Nat × Nat} {evs : List (semM P mabi).Ev} : R.ATrav k0 i x →
      R.T.hop R.B R.E x evs x' → ¬ R.Cut x' →
      (R.T.st x'.1).frames.length = (R.T.st x.1).frames.length → R.ATrav k0 (i + 1) x'
  | call {i : Nat} {x : Nat × Nat} {kr : Nat} : R.ATrav k0 i x → R.Returns x kr →
      ¬ R.Cut (kr, 0) →
      R.ATrav k0 (i + 1) (kr, 0)

/-- **The traversal of a path from cut `c` of function `g`**: it starts with the machine at that cut's own position
(EMPTY-STEPS: a traversal with no step yet is at its path's start, not at some other cut), and it is in no propagation
code: a step that raises ends the piece (`RaiseTo`), so the walk's relation carries this; the state alone does not tell
(UNW-BOUNDARY). -/
def WRun.Trav {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (g c k0 i : Nat) (x : Nat × Nat) : Prop :=
  R.ATrav k0 i x ∧ (R.T.st k0).m.pc = cutPc (P.X g) c ∧ ¬ R.U x.1

/-- **Where an activation's traversal is**: at its start's frame depth, at the start's boundary or past it, with no cut
point of that depth after the start up to where it is. The callee states a `call` skips are deeper, the
absorbed ops before it start no boundary, and a hop passes none, so nothing is asked of any. -/
theorem WRun.ATrav.shape {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1) {k0 i : Nat} {x : Nat × Nat} (h : R.ATrav k0 i x) :
    (R.T.st x.1).frames.length = (R.T.st k0).frames.length ∧ ∃ a, R.Cut (k0, a) ∧ ((x.1 = k0 ∧ a ≤ x.2) ∨
      (k0 < x.1 ∧ (∀ j e, k0 < j → j < x.1 → (R.T.st j).frames.length = (R.T.st k0).frames.length → ¬ R.Cut (j, e)) ∧
        ∀ e ≤ x.2, ¬ R.Cut (x.1, e))) := by
  induction h with
  | @start x h1 hc _ => subst h1; exact ⟨rfl, x.2, hc, .inl ⟨rfl, Nat.le_refl _⟩⟩
  | @hop i x x' evs _ hs hw hd ih =>
    obtain ⟨d, a, hc, ih⟩ := ih
    refine ⟨hd.trans d, a, hc, ?_⟩
    rcases hs with ⟨lt, rfl, -, -⟩ | ⟨he, h0, hlt, -, none, -⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, Nat.le_succ_of_le h2⟩
      · refine .inr ⟨h1, h2, fun e he => ?_⟩
        rcases Nat.lt_or_eq_of_le he with h | h
        · exact h3 e (Nat.le_of_lt_succ h)
        · have h' : e = x.2 + 1 := h
          subst h'; exact hw
    · refine .inr ⟨?_, fun j e h1 h2 hdj hj => ?_, fun e he' => ?_⟩
      · rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      · rcases Nat.lt_trichotomy j x.1 with h | h | h
        · rcases ih with ⟨h3, -⟩ | ⟨-, h3, -⟩
          · omega
          · exact h3 j e h1 h hdj hj
        · subst h
          rcases ih with ⟨h3, -⟩ | ⟨-, -, h3⟩
          · omega
          · exact h3 e (by rw [he]; exact (hCB _ hj).2) hj
        · exact none j h h2 (hCB _ hj).1
      · obtain rfl : e = 0 := by omega
        rw [← h0]; exact hw
  | @call i x kr _ hr hw ih =>
    obtain ⟨d, a, hc, ih⟩ := ih
    obtain ⟨he, hlt, -, hd, ⟨kc, -, -, absorbed, deep⟩, -⟩ := hr
    refine ⟨hd.trans d, a, hc, .inr ⟨?_, fun j e h1 h2 hdj hj => ?_, fun e he' => ?_⟩⟩
    · show k0 < kr
      rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    · rcases Nat.lt_trichotomy j x.1 with h | h | h
      · rcases ih with ⟨h3, -⟩ | ⟨-, h3, -⟩
        · omega
        · exact h3 j e h1 h hdj hj
      · subst h
        rcases ih with ⟨h3, -⟩ | ⟨-, -, h3⟩
        · omega
        · exact h3 e (by rw [he]; exact (hCB _ hj).2) hj
      · rcases Nat.lt_or_ge kc j with hk | hk
        · have := deep j hk h2
          omega
        · exact (absorbed j h hk).1 (hCB _ hj).1
    · have h' : e ≤ 0 := he'
      obtain rfl : e = 0 := by omega
      exact hw

/-- **The traversal's start is determined by the position** (reviewer B on #1989 and 12-22), callees or not. -/
theorem WRun.ATrav.unique {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1) {k0 k0' i i' : Nat} {x : Nat × Nat}
    (h : R.ATrav k0 i x) (h' : R.ATrav k0' i' x) : k0 = k0' := by
  obtain ⟨d, a, hc, h⟩ := h.shape hCB
  obtain ⟨d', a', hc', h'⟩ := h'.shape hCB
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
  · exact h1.symm.trans h1'
  · exact absurd (h1 ▸ hc) (h3' a h2)
  · exact absurd (h1' ▸ hc') (h3 a' h2')
  · rcases Nat.lt_trichotomy k0 k0' with h | h | h
    · exact absurd hc' (h2 _ _ h h1' (d'.symm.trans d))
    · exact h
    · exact absurd hc (h2' _ _ h h1 (d.symm.trans d'))

/-- **The whole program's fixed-trace semantics** (`semOfTrace`): the lowered source against the
walk boundaries of the run. -/
def semW (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) : Sem where
  Src := (semM P mabi).Src
  Tgt := Nat × Nat
  Ev := (semM P mabi).Ev
  srcStep := (semM P mabi).srcStep
  tgtStep := R.T.hop R.B R.E
  erase := (semM P mabi).erase
  erase_nil := (semM P mabi).erase_nil
  erase_append := (semM P mabi).erase_append

/-- The source's steps on the run are the machine semantics' (`semW` keeps `semM`'s source). -/
theorem srcSteps_W {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) :
    ∀ {σs σs' : State World} {evs : Trace}, (semM P mabi).SrcSteps σs evs σs' →
      (semW P mabi R).SrcSteps σs evs σs'
  | _, _, _, .refl s => Sem.SrcSteps.refl (S := semW P mabi R) s
  | _, _, _, .step h1 h2 => Sem.SrcSteps.step (S := semW P mabi R) h1 (srcSteps_W R h2)

theorem srcPlus_W {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) {σs σs' : State World}
    {evs : Trace} (h : (semM P mabi).SrcPlus σs evs σs') : (semW P mabi R).SrcPlus σs evs σs' := by
  obtain ⟨s1, e, es, h1, h2, rfl⟩ := h
  exact ⟨s1, e, es, h1, srcSteps_W R h2, rfl⟩

/-- `σ` is at a `FullSsa` call site where `RouteB` may fire an explicit silent `SyncStep`
(never inside a `receive` setup block). -/
def isSyncCallSite (code : FullSsa.Program) (σ : State World) : Prop :=
  match (code.blocks σ.currentModule)[σ.frame.point.pc]? with
  | some (.prim ⟨.callBif _ _, _, _, _⟩)
  | some (.control (.callImport _ _ _ _))
  | some (.control (.callApply _ _ _ _))
  | some (.control (.callClosure _ _ _))
  | some (.ext (.caughtCall _ _)) => True
  | _ => False

/-- **The CUT whole-program semantics** (`Wall 1 A2`): extends `semW`'s `srcStep` with an explicit
silent/stuttering `SyncStep` (`Trace = []`) draining `pending` from `world` into `mailbox` at
`f0SyncOnly` call sites (`isSyncCallSite`) while preserving `pid`, `heap`, `reds`, `stack`, `frame`,
and `pc`. `semW` is untouched; `drainPrefix` is always an explicit parameter (never wrapped in `∃`). -/
def semWCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) : Sem where
  Src := (semM P mabi).Src
  Tgt := Nat × Nat
  Ev := (semM P mabi).Ev
  srcStep σ ev σ' :=
    (semW P mabi R).srcStep σ ev σ' ∨
    (isSyncCallSite P.code σ ∧ ev = [] ∧ ∃ pending w',
      SyncStep P.runtime σ.process.pid P.prog.f0Adm drainPrefix σ.process.world pending w' ∧
      σ' = { σ with process := { σ.process with
        world := w'
        mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ.process.mailbox pending } })
  tgtStep := R.T.hop R.B R.E
  erase := (semM P mabi).erase
  erase_nil := (semM P mabi).erase_nil
  erase_append := (semM P mabi).erase_append

/-- Every `semW` source execution lifts directly to `semWCut`. -/
theorem srcSteps_WCut {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ {σs σs' : State World} {evs : Trace}, (semW P mabi R).SrcSteps σs evs σs' →
      (semWCut P mabi R drainPrefix).SrcSteps σs evs σs'
  | _, _, _, .refl s => Sem.SrcSteps.refl (S := semWCut P mabi R drainPrefix) s
  | _, _, _, .step h1 h2 => Sem.SrcSteps.step (S := semWCut P mabi R drainPrefix) (.inl h1) (srcSteps_WCut R h2)

/-- Every `semW` non-empty source execution lifts directly to `semWCut`. -/
theorem srcPlus_WCut {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σs σs' : State World} {evs : Trace} (h : (semW P mabi R).SrcPlus σs evs σs') :
    (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' := by
  obtain ⟨s1, e, es, h1, h2, rfl⟩ := h
  exact ⟨s1, e, es, .inl h1, srcSteps_WCut R h2, rfl⟩

/-- A `semW` prefix, followed by an explicit silent `SyncStep` at a call site, followed by a
`semW` step, gives a `semWCut.SrcPlus` with the exact same trace. -/
theorem srcPlus_WCut_sync_snoc {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σs σ1 σ' : State World} {tr e : List (semM P mabi).Ev} {pending : List (Bool × FullVal)} {w' : World} :
    (semW P mabi R).SrcSteps σs tr σ1 →
    isSyncCallSite P.code σ1 →
    SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending w' →
    (semW P mabi R).srcStep
      { σ1 with process := { σ1.process with
          world := w'
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } }
      e σ' →
    (semWCut P mabi R drainPrefix).SrcPlus σs (tr ++ e) σ'
  | .refl _, hat, hs, hst =>
    ⟨_, [], e, .inr ⟨hat, rfl, pending, w', hs, rfl⟩,
      have h : (semWCut P mabi R drainPrefix).SrcSteps _ (e ++ []) _ :=
        Sem.SrcSteps.step (S := semWCut P mabi R drainPrefix) (.inl hst) (Sem.SrcSteps.refl _)
      List.append_nil e ▸ h,
      (List.nil_append e).symm⟩
  | .step h1 h2, hat, hs, hst =>
    let ⟨_, x, y, hx, hy, heq⟩ := srcPlus_WCut_sync_snoc R h2 hat hs hst
    ⟨_, _, _, .inl h1, Sem.SrcSteps.step (S := semWCut P mabi R drainPrefix) hx hy,
      (List.append_assoc _ _ _).trans (congrArg (_ ++ ·) heq)⟩

/-! ## The pieces -/

/-- `n` steps of `p` from step `s`, started at `start`, ended at `stop`, the last choice `last`;
the last step's source flag is `ov` when given (`lastSrc` of the piece's end kind). -/
def sub (p : CPath) (s n start stop last : Nat) (ov : Option Bool := none) : CPath where
  shape := { len := n, src := fun j => if j + 1 = n then ov.getD (p.shape.src (s + j))
                                     else p.shape.src (s + j),
             startCut := start, endCut := stop }
  choice := fun j => if j + 1 = n then last else p.choice (s + j)

/-- The choices of `p` before step `s`. -/
def chOf (p : CPath) (s : Nat) : List Nat := (List.range s).map p.choice

/-- Scan from step `j` for `k` steps for a call, return or tail step; the path's last step if
none. -/
def scan (P : WProg World) (g : Nat) (p : CPath) : Nat → Nat → Nat
  | _, 0 => p.shape.len - 1
  | j, k + 1 => if P.kind g p j = .plain then scan P g p (j + 1) k else j

/-- The first step at or after `s` that ends a piece: a call, return or tail step, else the
path's last step. -/
def nextEnd (P : WProg World) (g : Nat) (p : CPath) (s : Nat) : Nat :=
  scan P g p s (p.shape.len - s)

/-- The starts of a path's pieces: `0` and the step after each call. -/
def starts (P : WProg World) (g : Nat) (p : CPath) : List Nat :=
  0 :: ((List.range p.shape.len).filter
    (fun i => P.kind g p i == .call || P.kind g p i == .rtcall)).map (· + 1)

/-- The cut a piece starting at step `s` of `p` starts at. -/
def startOf (g : Nat) (p : CPath) (s : Nat) : Nat :=
  if s = 0 then wc (.cut g p.shape.startCut) else wc (.resume g p.shape.startCut (chOf p s))

/-- The callers' resume points of the program (the continuations a return can land in). -/
def resumes (P : WProg World) : List WCut :=
  (List.range P.nfun).flatMap fun g => (P.paths g).flatMap fun p =>
    ((starts P g p).filter (· ≠ 0)).map fun s => .resume g p.shape.startCut (chOf p s)

/-- Where a return can land: the run's end (`none`), a frame's propagation code
(`some (.unwind L)`) or a caller's resume point. -/
def conts (P : WProg World) : List (Option WCut) :=
  none :: (P.ulens.map fun L => some (.unwind L)) ++ (resumes P).map some

/-- The entry cuts of the program's functions. -/
def entries (P : WProg World) : List WCut :=
  (List.range P.nfun).map fun h => .cut h (P.entry h)

/-- **Where the owed step of a waiting source can land** in the program: a caller's resume point (the call returned), or
a function's entry (a tail resolver found an export, and the exit's last op jumps to it). -/
def lands (P : WProg World) : List WCut :=
  resumes P ++ entries P

/-- Where the last step of a waiting source's piece can land: a return's continuations, or a function's entry. -/
def lconts (P : WProg World) : List (Option WCut) :=
  conts P ++ (entries P).map some

theorem none_mem_lconts (P : WProg World) : none ∈ lconts P :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))

theorem lands_mem_lconts {P : WProg World} {w : WCut} (h : w ∈ lands P) : some w ∈ lconts P := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
  · exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- The pieces of one piece start: copied per callee or per continuation at a call / tail /
return end. -/
def piecesAt (P : WProg World) (g : Nat) (p : CPath) (s : Nat) : List CPath :=
  let e := nextEnd P g p s
  let n := e + 1 - s
  match P.kind g p e with
  | .call | .tail =>
      (List.range P.nfun).map fun h =>
        sub p s n (startOf g p s) (wc (.cut h (P.entry h))) h (some true)
  | .ret =>
      (conts P).map fun k =>
        sub p s n (startOf g p s) ((k.map wc).getD 0) (contCode k) (some true)
  | .raise =>
      P.ulens.flatMap fun L => [true, false].map fun b =>
        sub p s n (startOf g p s) (wc (.unwind L)) (landCode (.unwind L) b) (some b)
  | .rtcall =>
      sub p s n (startOf g p s) (wc (.resume g p.shape.startCut (chOf p (e + 1))))
        (landCode (.resume g p.shape.startCut (chOf p (e + 1))) true) (some true) ::
      ((P.ulens.flatMap fun L => [true, false].map fun b =>
        sub p s n (startOf g p s) (wc (.unwind L)) (landCode (.unwind L) b) (some b)) ++
      ([true, false].map (fun b =>
        sub p s n (startOf g p s) (wc (.left g p.shape.startCut (chOf p (e + 1)) b))
          (landCode (.left g p.shape.startCut (chOf p (e + 1)) b) b) (some b)) ++
      (List.range P.nfun).map fun h =>
        sub p s n (startOf g p s) (wc (.cut h (P.entry h))) (landCode (.cut h (P.entry h)) true) (some true)))
  | .plain => [sub p s n (startOf g p s) (wc (.cut g p.shape.endCut)) (p.choice e)]

/-- **The whole program's paths.** -/
def wpaths (P : WProg World) : List CPath :=
  (List.range P.nfun).flatMap fun g => (P.paths g).flatMap fun p =>
    (starts P g p).flatMap fun s => piecesAt P g p s

/-- The `L`-step propagation-code path from `unwind L` landing in `k`: the source steps only at the
last (the `Ret`: the source unwinds, ending the run, or stays while the target loses a frame). -/
def upath (L : Nat) (k : Option WCut) : CPath where
  shape := { len := L, src := fun j => decide (j + 1 = L), startCut := wc (.unwind L),
             endCut := (k.map wc).getD 0 }
  choice := fun j => if j + 1 = L then contCode k else 0

/-- **The propagation-code paths.** -/
def unwindPaths (P : WProg World) : List CPath :=
  P.ulens.flatMap fun L => (conts P).map (upath L)

/-- The starts of the pieces of `p` that end in a return, but the first: where a source can wait at a tail BIF. -/
def leftStarts (P : WProg World) (g : Nat) (p : CPath) : List Nat :=
  (starts P g p).filter fun s => decide (s ≠ 0 ∧ P.kind g p (nextEnd P g p s) = .ret)

/-- **The `left` cuts of the program.** -/
def lefts (P : WProg World) : List WCut :=
  (List.range P.nfun).flatMap fun g => (P.paths g).flatMap fun p => (leftStarts P g p).flatMap fun s =>
    [true, false].map fun b => .left g p.shape.startCut (chOf p s) b

/-- **A piece while the source waits at a tail BIF**: the frame's exit, up to the `Ret`, the only step the source moves
at (its row returns to the caller, enters an export, or ends the run). -/
def lpath (P : WProg World) (g : Nat) (p : CPath) (s : Nat) (b : Bool) (k : Option WCut) : CPath where
  shape := { len := nextEnd P g p s + 1 - s, src := fun j => decide (j + 1 = nextEnd P g p s + 1 - s),
             startCut := wc (.left g p.shape.startCut (chOf p s) b), endCut := (k.map wc).getD 0 }
  choice := fun j => if j + 1 = nextEnd P g p s + 1 - s then contCode k else p.choice (s + j)

/-- **The pieces while the source waits at a tail BIF.** -/
def leftPaths (P : WProg World) : List CPath :=
  (List.range P.nfun).flatMap fun g => (P.paths g).flatMap fun p => (leftStarts P g p).flatMap fun s =>
    [true, false].flatMap fun b => (lconts P).map (lpath P g p s b)

theorem mem_leftStarts {P : WProg World} {g : Nat} {p : CPath} {s : Nat} : s ∈ leftStarts P g p ↔
    s ∈ starts P g p ∧ s ≠ 0 ∧ P.kind g p (nextEnd P g p s) = .ret := by
  unfold leftStarts
  rw [List.mem_filter, decide_eq_true_eq]

theorem mem_lefts {P : WProg World} {w : WCut} : w ∈ lefts P ↔
    ∃ g, g < P.nfun ∧ ∃ p ∈ P.paths g, ∃ s ∈ starts P g p, s ≠ 0 ∧ P.kind g p (nextEnd P g p s) = .ret ∧
      ∃ b, w = .left g p.shape.startCut (chOf p s) b := by
  constructor
  · intro h
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp h
    obtain ⟨hs, h0, hk⟩ := mem_leftStarts.mp hs
    exact ⟨g, List.mem_range.mp hg, p, hp, s, hs, h0, hk, b, rfl⟩
  · rintro ⟨g, hg, p, hp, s, hs, h0, hk, b, rfl⟩
    exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr
      ⟨s, mem_leftStarts.mpr ⟨hs, h0, hk⟩, List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩⟩⟩⟩

theorem mem_leftPaths {P : WProg World} {q : CPath} : q ∈ leftPaths P ↔
    ∃ g, g < P.nfun ∧ ∃ p ∈ P.paths g, ∃ s ∈ starts P g p, s ≠ 0 ∧ P.kind g p (nextEnd P g p s) = .ret ∧
      ∃ b, ∃ k ∈ lconts P, q = lpath P g p s b k := by
  constructor
  · intro h
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp h
    obtain ⟨hs, h0, hk⟩ := mem_leftStarts.mp hs
    exact ⟨g, List.mem_range.mp hg, p, hp, s, hs, h0, hk, b, k, hk', rfl⟩
  · rintro ⟨g, hg, p, hp, s, hs, h0, hk, b, k, hk', rfl⟩
    exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr
      ⟨s, mem_leftStarts.mpr ⟨hs, h0, hk⟩, List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
        List.mem_map.mpr ⟨k, hk', rfl⟩⟩⟩⟩⟩

/-- **All the paths of the instance.** -/
abbrev apaths (P : WProg World) : List CPath := wpaths P ++ (unwindPaths P ++ leftPaths P)

/-- The highest cut rank of function `g`. -/
def rmax (P : WProg World) (g : Nat) : Nat :=
  ((P.X g).cert.cut_rank.val.map (·.val)).foldr max 0

/-- **The whole program's cut ranks.** -/
def wrank (P : WProg World) (n : Nat) : Nat :=
  match dec n with
  | some (.cut g c) => CutPathsOf.cutRankOf (P.X g) c + 1
  | some (.resume g _ _) => rmax P g + 2
  | some (.unwind _) => 0
  | some (.left _ _ _ _) => 0
  | none => 0

/-- **The whole program's length bound.** -/
def wM (P : WProg World) : Nat := ((apaths P).map (·.shape.len)).foldr max 0 + 1

/-! ## The relations -/

/-- A pending caller activation: where it resumes (`resume g c ch`), its entry pins, the machine
at its call op (before the call edge) and the source continuation the call pushed. -/
structure Kont (World : Type) where
  g : Nat
  c : Nat
  ch : List Nat
  entryCsr : Nat → BitVec 64
  pin : EntryPin
  /-- The boundary its traversal started at (its prophecies are `P.cm g k0`, …). -/
  k0 : Nat
  /-- The walk boundary of its call step, `|ch| - 1` activation steps from `k0` (`WRun.ATrav`);
  the callee returns into it at `kr` with `WRun.Returns kc kr`, which `atrav_resume` turns into
  the resume contract's traversal. -/
  kc : Nat × Nat
  call : MachEv.State World
  cont : Continuation

/-- **The caller's traversal at its resume point** (CALLPOST's trajectory half): the call step at
`kc` and the callee's return at `kr` are one activation step. -/
theorem atrav_resume {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) {k0 n : Nat}
    {kc : Nat × Nat} {kr : Nat} (h : R.ATrav k0 n kc) (hr : R.Returns kc kr)
    (hw : ¬ R.Cut (kr, 0)) :
    R.ATrav k0 (n + 1) (kr, 0) :=
  .call h hr hw

/-- The choices `ch` then `π`. -/
def shiftCh (ch : List Nat) (π : Nat → Nat) : Nat → Nat :=
  fun j => if j < ch.length then ch.getD j 0 else π (j - ch.length)

/-- **What the source owes when it ends**: the events of its next step before its exit, when that step ends the run
(`.done (pre ++ [evExit e]) (.exited e)`, or a tail BIF's `.done (pre ++ [evReturn v]) (.returned v)`); else none. A
runtime call that raises with no handler anywhere emits its `evBif` on the target a step before the source's run ends
(lead 12-20 23:20), and so does a tail BIF in the outermost function. -/
def preOf (P : WProg World) (σs : State World) : Trace :=
  match low P.runtime P.code σs with
  | .done tr _ => tr.dropLast
  | .next tr _ => tr
  | _ => []

/-- **What the source owes while it waits at a tail BIF**: the events of its next step, all of them when that step
returns to the caller, those before the end when it ends the run (`preOf`). -/
def oweL (P : WProg World) (σs : State World) : Trace :=
  match low P.runtime P.code σs with
  | .next tr _ => tr
  | .done tr _ => tr.dropLast
  | _ => []

/-- **What is owed at a cut** of the whole program (`CutDepth`'s `owe`): `preOf` at an `unwind`
index and at the exit, `oweL` at a `left` index, nothing at a cut or a resume point. -/
def oweW (P : WProg World) : Option Nat → State World → Nat × Nat → Trace
  | none, σs, _ => preOf P σs
  | some n, σs, _ =>
    match dec n with
    | some (.unwind _) => preOf P σs
    | some (.left _ _ _ _) => oweL P σs
    | _ => []

theorem oweW_cut (P : WProg World) (g c : Nat) (σs : State World) (σt : Nat × Nat) :
    oweW P (some (wc (.cut g c))) σs σt = [] := by
  simp [oweW, dec_wc]

theorem oweW_resume (P : WProg World) (g c : Nat) (ch : List Nat) (σs : State World)
    (σt : Nat × Nat) : oweW P (some (wc (.resume g c ch))) σs σt = [] := by
  simp [oweW, dec_wc]

theorem oweW_unwind (P : WProg World) (L : Nat) (σs : State World) (σt : Nat × Nat) :
    oweW P (some (wc (.unwind L))) σs σt = preOf P σs := by
  simp [oweW, dec_wc]

theorem oweW_left (P : WProg World) (g c : Nat) (ch : List Nat) (b : Bool) (σs : State World) (σt : Nat × Nat) :
    oweW P (some (wc (.left g c ch b))) σs σt = oweL P σs := by
  simp [oweW, dec_wc]

theorem oweW_startOf (P : WProg World) (g : Nat) (p : CPath) (s : Nat) (σs : State World)
    (σt : Nat × Nat) : oweW P (some (startOf g p s)) σs σt = [] := by
  unfold startOf
  split
  · exact oweW_cut P _ _ σs σt
  · exact oweW_resume P _ _ _ σs σt

/-- **What is owed is emitted**: a nonempty `preOf` is a prefix of the events the source's next
step ends the run with. -/
theorem realized_preOf (P : WProg World) (σs : State World) (h : preOf P σs ≠ []) :
    Realized (stepEdge (low P.runtime P.code)) (EndsUpTo (stepEnds (low P.runtime P.code))) σs
      (preOf P σs) := by
  unfold preOf at h ⊢
  split at h
  · rename_i tr e hdone
    refine ⟨0, [], σs, .nil σs, .inr ⟨tr, e, EndsUpTo.exact hdone, ?_⟩⟩
    exact (List.dropLast_prefix tr).filter _
  · rename_i tr σ' hnext
    exact ⟨1, tr ++ [], σ', .cons hnext (.nil σ'), .inl (by rw [List.append_nil])⟩
  · exact absurd rfl h

/-- **What is owed at a tail BIF is emitted** by the source's next step. -/
theorem realized_oweL (P : WProg World) (σs : State World) (h : oweL P σs ≠ []) :
    Realized (stepEdge (low P.runtime P.code)) (EndsUpTo (stepEnds (low P.runtime P.code))) σs
      (oweL P σs) := by
  unfold oweL at h ⊢
  split at h
  · rename_i tr σ' hnext
    exact ⟨1, tr ++ [], σ', .cons hnext (.nil σ'), .inl (by rw [List.append_nil])⟩
  · rename_i tr e hdone
    refine ⟨0, [], σs, .nil σs, .inr ⟨tr, e, EndsUpTo.exact hdone, ?_⟩⟩
    exact (List.dropLast_prefix tr).filter _
  · exact absurd rfl h

/-- **The callees that resolve a dynamic call**: the packed thunk (of a builtin's name), `ApplyMfa`, and `ApplyFun`. Each
answers `beamc_xret`, an exported function's x-entry, or `0` (`RunInd.Answer`). -/
def ResolverCallee (c : MachEv.Callee) : Prop :=
  c = .thunk .applyMfaPacked ∨ c = .rt .ApplyMfa ∨ c = .rt .ApplyFun

/-- **The machine is past a tail resolver's failure check**: at its `FrameExit` or at the `TailJmpInd` after it. -/
def AtTailExit (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ q : Aeneas.Std.Usize,
    BeamcCore.CertCheck.mach_verify.segprod.tail_mfa_at (P.W s.func).p0 (P.W s.func).mf q = Aeneas.Std.Result.ok true ∧
    (∃ c, P.tbl.calleeAt P.prog s.func q.val = some c ∧ ResolverCallee c) ∧
    (s.m.pc = q.val + 3 ∨ s.m.pc = q.val + 4)

/-- **The machine is about to enter the function at `(m, pc)`** by its x-entry with the arguments `vs`, in the place of
the running one: it is at a tail resolver's exit, the resolver's answer in the return register is that function's
x-entry, and the x registers represent the arguments (`XEnter.xentered_contract` is the contract it enters with). -/
def EnterW (P : WProg World) (mabi : MachEv.Abi) (σt : MachEv.State World) (m pc : Nat) (vs : List FullVal) : Prop :=
  AtTailExit P σt ∧ ∃ h, h < P.nfun ∧ P.prog.funcAt (σt.m.regs P.arch.retReg) = some h ∧ m = (P.X h).m ∧
    pc = (P.X h).base ∧ vs.length = (P.X h).f.param_types.val.length ∧
    ∀ j (h1 : j < (P.X h).f.param_types.val.length) (h3 : j < vs.length),
      LaneRepr (MachEv.heapView P.arch P.prog σt) (P.X h).f.param_types.val[j] (MachEv.xWord mabi σt j) vs[j]

/-- **What the resolver's answer must be for the step the source owes** (TAIL-MFA). Where that step enters an exported
function, the machine is about to enter it too (`EnterW`). A `TailCallApply` waits only at a tail resolver's exit, and
its step enters a function, or the resolver ran a builtin and answered `beamc_xret`. -/
def TailW (P : WProg World) (mabi : MachEv.Abi) (σs : State World) (σt : MachEv.State World) : Prop :=
  (∀ evs m pc vs, low P.runtime P.code σs = .next evs (BeamcProofs.CertCheck.TailVals.entered P.runtime σs m pc vs) →
      EnterW P mabi σt m pc vs) ∧
    (BeamcProofs.CertCheck.CutWalk.AtApply (P.X σt.func) σs → AtTailExit P σt ∧
      ((∃ evs m pc vs, low P.runtime P.code σs =
          .next evs (BeamcProofs.CertCheck.TailVals.entered P.runtime σs m pc vs)) ∨
        σt.m.regs P.arch.retReg = P.prog.xret))

/-- **The stack relation while the source waits at its last row**: `Stack`, at the process its next step leads to. The
target has made the row's call, so its world is ahead of the source's; `Stack` compares it with the world after
the step the source owes. At the end of the run (`.done`) no state comes after and the process is only said to exist.
`TailW`: at a tail resolver's exit the answer is the one the source's step needs. -/
def StackL (P : WProg World) (mabi : MachEv.Abi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (ks : List (Kont World)) (σs : State World) (σt : MachEv.State World) : Prop :=
  ∃ pr, Stack ks { σs with process := pr } σt ∧ (∀ tr σ', low P.runtime P.code σs = .next tr σ' → σ'.process = pr) ∧
    TailW P mabi σs σt

/-- **The word that a location of the caller at its call holds at `t`**, in the activation with entry words `eC`: a
stack word in place, a callee-saved register's as its entry word. -/
def entryWord (eC : Nat → BitVec 64) (t : MachEv.State World) : MachEv.Loc → BitVec 64
  | .slot b => t.m.mem.read64 b
  | .reg r => eC r

/-- **What the entry words `eC` of the activation called at `s` say at its state `t`** (the caller's half of the
callee-saved registers, CUT-P-ENDS). A register that is no root at the call holds what it held there (`keep`). One
that is a root of a level of `s` not yet in a younger frame's save slot represents what it did there (`root`): a
collection in the activation moves it with its value (CSR-PHYSREG-ROOT). `move`: the words the roots of `s`'s levels
have become, in the stack or as entry words, are one function of what they were (RELOC-FN across the activation;
BAR-TGT's `BarSite.move` at the return). -/
structure EntryHalf (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (eC : Nat → BitVec 64)
    (s t : MachEv.State World) : Prop where
  keep : ∀ r ∈ arch.csrs,
    MachEv.Loc.reg r ∉ MachEv.machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) → eC r = s.m.regs r
  root : ∀ i r v, i ≤ s.frames.length → r ∈ arch.csrs → MachEv.FLoc.reg r ∈ Callee.rowAt prog s i →
    Callee.lvlLoc arch prog s 0 i (.reg r) = .reg r →
    FullRepr (MachEv.heapView arch prog s) (s.m.regs r) v → FullRepr (MachEv.heapView arch prog t) (eC r) v
  move : Callee.RootsMoved arch prog s fun i x => entryWord eC t (Callee.lvlLoc arch prog s 0 i x)

/-- **The entry words of the running activation, at `t`, and of its callers** (`EntryHalf`), innermost first, each
caller at its call. The end check (`csr_exit_ok`) brings the registers back to `eC` at the return, where the caller
needs what it held at its call, its roots moved with their values. -/
def EntryCsr (P : WProg World) (mabi : MachEv.Abi) :
    (Nat → BitVec 64) → List (Kont World) → MachEv.State World → Prop
  | _, [], _ => True
  | eC, k :: ks, t => EntryHalf P.arch mabi P.prog eC k.call t ∧ EntryCsr P mabi k.entryCsr ks k.call

/-- **The call step at the walk boundary `x` is still running at `k`**: `WRun.Returns` up to now. The machine took the
ops the producer absorbs up to the call at `kc` and is deeper at every index since. -/
def WRun.Open {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (x : Nat × Nat) (k : Nat) : Prop :=
  x.2 = R.E x.1 ∧ ∃ kc, x.1 ≤ kc ∧ kc < k ∧
    (∀ j, x.1 < j → j ≤ kc → ¬ R.B j ∧ (R.T.st j).frames.length = (R.T.st x.1).frames.length) ∧
    ∀ j, kc < j → j ≤ k → (R.T.st x.1).frames.length < (R.T.st j).frames.length

/-- **Where on the run the pending calls are** (WHOLE-STACK): at position `k` the innermost one is a call step of its
caller's traversal, still running (`WRun.Open`), and so on outward, each from the call step above it. The stack
relation is of states and cannot say it: a run may come back to a state, and a continuation names the index its
prophecies are at. -/
def Pend (P : WProg World) {mabi : MachEv.Abi} (R : WRun P mabi) : List (Kont World) → Nat → Prop
  | [], _ => True
  | K :: ks, k => (K.g < P.nfun ∧ R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc ∧
      K.call.frames.length = (R.T.st K.kc.1).frames.length ∧ R.Open K.kc k) ∧ Pend P R ks K.kc.1

/-- **The stack relation of an activation with entry words `eC`**, at position `k` of the run. -/
def Stacked (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (eC : Nat → BitVec 64)
    (ks : List (Kont World)) (σs : State World) (k : Nat × Nat) : Prop :=
  Stack ks σs (R.T.st k.1) ∧ EntryCsr P mabi eC ks (R.T.st k.1) ∧ Pend P R ks k.1

/-- **The frame an exception is leaving, called at `s`, on its way out** at `t`, its activation's entry words `eC`: it is
up, one frame below its caller, the callee-saved registers' homes holding the entry words; or its `FrameExit` is behind
(`CutUnwind.Popped`) and the registers hold them. -/
def UnwFrame (P : WProg World) (eC : Nat → BitVec 64) (s t : MachEv.State World) : Prop :=
  (Callee.AtCall P.arch P.prog s t ∧ ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog t r = eC r) ∨
    ((∃ ops, P.prog.funcs[t.func]? = some ops ∧ CutUnwind.Popped P.arch P.prog t.func ops t.m.pc) ∧
      ∀ r ∈ P.arch.csrs, t.m.regs r = eC r)

/-- **The stack relation while an exception unwinds** (CUT-WORLD-AHEAD, STEP-RAISED), at position `n` of the run. The
source waits at its raise and unwinds every frame in one step, the machine frame by frame; so the relation is said of
`g`, the source with the frames the machine has left already gone (`RaiseFrom.RaisesFrom`). The exception has no trace. -/
def UnwStacked (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (σs : State World) (n : Nat) : Prop :=
  ∃ pre e g ks eC, RaiseFrom.RaisesFrom P.runtime P.code σs pre e g ∧ e.stacktrace = .nil ∧
    Stacked P mabi R Stack eC ks g (n, 0) ∧ (∀ K ∈ ks.head?, UnwFrame P eC K.call (R.T.st n)) ∧
    SafeFrom (FullSsa.step P.runtime P.code) σs

/-- **Cut `c` of function `g` on both sides**: the cut's contract, and two facts of the run that the contract does not
say and the start of a path from the cut reads: the machine's frame there (`CutFrame.tgtPc_start`), and its heap, with
the literals in the pinned view (`StartSide.sees`, `off`). -/
def CutStart (P : WProg World) (g : Nat) (eC : Nat → BitVec 64) (pin : EntryPin) (c : Nat) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  CutContract (P.X g) eC pin c σs σt ∧ BeamcProofs.CertCheck.CutFrame.CutFrame (P.X g) (P.W g) pin c σt ∧
    BeamcProofs.CertCheck.CutFrame.CutHeap (P.X g).arch (P.X g).prog pin.view σt

/-- `SafeFrom` is preserved across `SrcSteps`. -/
theorem safeFrom_of_srcSteps {mabi : MachEv.Abi} {P : WProg World} {R : WRun P mabi} :
    ∀ {σs σs' : State World} {evs : Trace},
      SafeFrom (FullSsa.step P.runtime P.code) σs →
      (semW P mabi R).SrcSteps σs evs σs' →
      SafeFrom (FullSsa.step P.runtime P.code) σs'
  | _, _, _, safe, .refl _ => safe
  | _, _, _, safe, .step h1 h2 =>
      safeFrom_of_srcSteps (fun n tail s seg => safe (n + 1) _ s (.cons h1 seg)) h2

/-- `SafeFrom` is preserved across `SrcPlus`. -/
theorem safeFrom_of_srcPlus {mabi : MachEv.Abi} {P : WProg World} {R : WRun P mabi}
    {σs σs' : State World} {evs : Trace}
    (safe : SafeFrom (FullSsa.step P.runtime P.code) σs)
    (h : (semW P mabi R).SrcPlus σs evs σs') :
    SafeFrom (FullSsa.step P.runtime P.code) σs' := by
  obtain ⟨_, _, _, h1, h2, -⟩ := h
  exact safeFrom_of_srcSteps (fun n tail s seg => safe (n + 1) _ s (.cons h1 seg)) h2

/-- The whole-program `Contract` (`wholeChecked`'s), at the machine state `R.T.st k.1`. -/
def WContract {mabi : MachEv.Abi} (P : WProg World) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (n : Nat)
    (σs : State World) (k : Nat × Nat) : Prop :=
  match dec n with
  | some (.cut g c) =>
      g < P.nfun ∧ (R.Cut k ∧ ¬ R.U k.1) ∧
        ∃ eC pin ks, CutStart P g eC pin c σs (R.T.st k.1) ∧ Stacked P mabi R Stack eC ks σs k ∧
          SafeFrom (FullSsa.step P.runtime P.code) σs
  | some (.resume g c ch) =>
      WCut.resume g c ch ∈ resumes P ∧
      ∃ k0 eC pin ks, R.Trav g c k0 ch.length k ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch (fun _ => 0)) ch.length k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
          (shiftCh ch (fun _ => 0)) ch.length σs (R.T.st k.1) ∧ Stacked P mabi R Stack eC ks σs k ∧
        LeftNone (P.X g) c (shiftCh ch (fun _ => 0)) ch.length ∧
        SafeFrom (FullSsa.step P.runtime P.code) σs
  | some (.unwind L) =>
      L ∈ P.ulens ∧ P.unw L 0 σs (R.T.st k.1) ∧ R.UnwPos L 0 k.1 ∧ UnwStacked P mabi R Stack σs k.1
  | some (.left g c ch b) =>
      WCut.left g c ch b ∈ lefts P ∧
      ∃ k0 eC pin ks, R.Trav g c k0 ch.length k ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch (fun _ => 0)) ch.length k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
          (shiftCh ch (fun _ => 0)) ch.length σs (R.T.st k.1) ∧
        Stacked P mabi R (StackL P mabi Stack) eC ks σs k ∧
        LeftAll (P.X g) c (shiftCh ch (fun _ => 0)) ch.length
  | none => False

/-- The whole-program `Inv` (`wholeChecked`'s): the per-function `Inv` with the prophecies of the
traversal `k0`, the activation's traversal `Trav` from `k0`, at the path's cut, to the current state (across the
calls before it, on a piece from a resume point), the stack, and whether the source waits at a tail BIF. -/
def WInv {mabi : MachEv.Abi} (P : WProg World) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (n : Nat)
    (π : Nat → Nat) (i : Nat) (σs : State World) (k : Nat × Nat) : Prop :=
  match dec n with
  | some (.cut g c) => ∃ k0 eC pin ks, R.Trav g c k0 i k ∧ EmptyPos (P.X g) (P.W g) R.Cut c π i k ∧
      Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs (R.T.st k.1) ∧
      Stacked P mabi R Stack eC ks σs k ∧ LeftNone (P.X g) c π i ∧
      SafeFrom (FullSsa.step P.runtime P.code) σs
  | some (.resume g c ch) => ∃ k0 eC pin ks, R.Trav g c k0 (ch.length + i) k ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch π) (ch.length + i) k ∧
      Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c (shiftCh ch π)
        (ch.length + i) σs (R.T.st k.1) ∧ Stacked P mabi R Stack eC ks σs k ∧
      LeftNone (P.X g) c (shiftCh ch π) (ch.length + i) ∧
      SafeFrom (FullSsa.step P.runtime P.code) σs
  | some (.unwind L) => P.unw L i σs (R.T.st k.1) ∧ R.UnwPos L i k.1 ∧ UnwStacked P mabi R Stack σs k.1
  | some (.left g c ch _) => ∃ k0 eC pin ks, R.Trav g c k0 (ch.length + i) k ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch π) (ch.length + i) k ∧
      Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c (shiftCh ch π)
        (ch.length + i) σs (R.T.st k.1) ∧ Stacked P mabi R (StackL P mabi Stack) eC ks σs k ∧
      LeftAll (P.X g) c (shiftCh ch π) (ch.length + i)
  | none => False

/-- The exit relation on machine states: the machine has stopped, a returned word is a value or the non-value with an
exception recorded (`LandingVal`, GUARD-LANDING), and its ends are matched, what is owed first. -/
def ExitM (P : WProg World) (mabi : MachEv.Abi) (σs : State World) (σt : MachEv.State World) :
    Prop :=
  σt.outcome ≠ .running ∧ MachEv.LandingVal P.arch mabi P.prog σt ∧
    ∀ output final, MachEv.Ends P.arch mabi P.prog P.tbl σt output final →
      ∃ k' before σs' last, RelSeg (stepEdge (low P.runtime P.code)) σs k' before σs' ∧
        EndsUpTo (stepEnds (low P.runtime P.code)) σs' last final ∧
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (before ++ last) =
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (preOf P σs ++ output)

/-- The whole-program exit relation (`ExitM` at the machine state `R.T.st k.1`). -/
def WExit (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (σs : State World)
    (k : Nat × Nat) : Prop :=
  ExitM P mabi σs (R.T.st k.1)

/-- **The whole-program `Checked` instance** on the run `R` (the fixed-trace semantics, as
`cutChecked`), for a stack relation `Stack` (CALLPOST). -/
def wholeChecked (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) :
    Checked (semW P mabi R) where
  paths := apaths P
  cutRank := wrank P
  M := wM P
  Contract := WContract P R Stack
  Inv := WInv P R Stack
  Exit := WExit P mabi R

/-- **CUT-P-EXIT-FINAL on the whole-program instance**: an exit is final (every `MachEv` edge
leaves a running state; `CutStepGlue.exitFinal_cut`'s argument). -/
theorem exitFinal_whole (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) :
    ExitFinalOb (wholeChecked P mabi R Stack) := by
  intro σs k ev k' hx hs
  apply hx.1
  have hs' : R.T.hop R.B R.E k ev k' := hs
  unfold WTrace.hop at hs'
  rcases hs' with ⟨-, -, -, hrun, -⟩ | ⟨-, -, hlt, -, -, hlen, -⟩
  · exact hrun
  have running : ∀ {a : MachEv.State World} {e b}, (semM P mabi).tgtStep a e b →
      a.outcome = .running := by
    intro a e b h
    cases h <;> assumption
  exact running (R.T.step k.1 (hlen k.1 hlt))

/-! ## Rule 2, the ranks -/

theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem cutRankOf_le_rmax (P : WProg World) (g c : Nat) :
    CutPathsOf.cutRankOf (P.X g) c ≤ rmax P g := by
  unfold CutPathsOf.cutRankOf rmax
  cases h : (P.X g).cert.cut_rank.val[c]? with
  | none => exact Nat.zero_le _
  | some r => exact le_foldr_max (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem wrank_cut (P : WProg World) (g c : Nat) :
    wrank P (wc (.cut g c)) = CutPathsOf.cutRankOf (P.X g) c + 1 := by
  simp only [wrank, dec_wc]

theorem wrank_resume (P : WProg World) (g c : Nat) (ch : List Nat) :
    wrank P (wc (.resume g c ch)) = rmax P g + 2 := by
  simp only [wrank, dec_wc]

theorem scan_spec (P : WProg World) (g : Nat) (p : CPath) :
    ∀ k j, j + k = p.shape.len →
      (j ≤ scan P g p j k ∧ scan P g p j k < p.shape.len ∧ P.kind g p (scan P g p j k) ≠ .plain ∧
        ∀ x, j ≤ x → x < scan P g p j k → P.kind g p x = .plain) ∨
      (scan P g p j k = p.shape.len - 1 ∧ ∀ x, j ≤ x → x < p.shape.len → P.kind g p x = .plain)
  | 0, j, h => .inr ⟨rfl, fun x h1 h2 => absurd h2 (by omega)⟩
  | k + 1, j, h => by
    unfold scan
    by_cases hk : P.kind g p j = .plain
    · rw [if_pos hk]
      rcases scan_spec P g p k (j + 1) (by omega) with ⟨a, b, c, d⟩ | ⟨a, d⟩
      · refine .inl ⟨by omega, b, c, fun x h1 h2 => ?_⟩
        by_cases hx : x = j
        · subst hx; exact hk
        · exact d x (by omega) h2
      · refine .inr ⟨a, fun x h1 h2 => ?_⟩
        by_cases hx : x = j
        · subst hx; exact hk
        · exact d x (by omega) h2
    · rw [if_neg hk]
      exact .inl ⟨Nat.le_refl _, by omega, hk, fun x h1 h2 => absurd h2 (by omega)⟩

/-- Where a piece ends: the first call / return / tail step at or after its start, or the path's
last step. -/
theorem nextEnd_spec (P : WProg World) (g : Nat) (p : CPath) {s : Nat} (hs : s ≤ p.shape.len) :
    (s ≤ nextEnd P g p s ∧ nextEnd P g p s < p.shape.len ∧ P.kind g p (nextEnd P g p s) ≠ .plain ∧
        ∀ x, s ≤ x → x < nextEnd P g p s → P.kind g p x = .plain) ∨
      (nextEnd P g p s = p.shape.len - 1 ∧
        ∀ x, s ≤ x → x < p.shape.len → P.kind g p x = .plain) :=
  scan_spec P g p _ s (by omega)

theorem nextEnd_cases (P : WProg World) (g : Nat) (p : CPath) {s : Nat} (hs : s ≤ p.shape.len) :
    (s ≤ nextEnd P g p s ∧ nextEnd P g p s < p.shape.len ∧ P.kind g p (nextEnd P g p s) ≠ .plain) ∨
      nextEnd P g p s = p.shape.len - 1 := by
  rcases nextEnd_spec P g p hs with ⟨a, b, c, -⟩ | ⟨a, -⟩
  · exact .inl ⟨a, b, c⟩
  · exact .inr a

/-- A step `k` inside a piece (`s ≤ k ≤ nextEnd`): the piece ends at `k` exactly when `k` is a
call / return / tail step or the path's last step. -/
theorem nextEnd_eq_iff (P : WProg World) (g : Nat) (p : CPath) {s k : Nat} (hsk : s ≤ k)
    (hke : k ≤ nextEnd P g p s) (hk : k < p.shape.len) :
    (P.kind g p k ≠ .plain → nextEnd P g p s = k) ∧
      (P.kind g p k = .plain → (nextEnd P g p s = k ↔ k = p.shape.len - 1)) := by
  rcases nextEnd_spec P g p (s := s) (by omega) with ⟨a, b, c, d⟩ | ⟨a, d⟩
  · refine ⟨fun hn => ?_, fun hp => ?_⟩
    · by_contra hne
      exact hn (d k hsk (by omega))
    · have hne : nextEnd P g p s ≠ k := fun e => c (e ▸ hp)
      constructor
      · intro e; exact absurd e hne
      · intro e; omega
  · refine ⟨fun hn => absurd (d k hsk hk) hn, fun _ => ?_⟩
    rw [a]
    exact eq_comm

/-- The starts of a path's pieces are inside the path when its last step is no call. -/
theorem start_lt (P : WProg World) {g : Nat} {p : CPath} {s : Nat} (hs : s ∈ starts P g p)
    (len : 0 < p.shape.len) (lastNoCall : (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall)) :
    s < p.shape.len := by
  unfold starts at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact len
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hi, hk⟩ := List.mem_filter.mp hi
    rw [List.mem_range] at hi
    have hk' : P.kind g p i = .call ∨ P.kind g p i = .rtcall := by simpa using hk
    have : i ≠ p.shape.len - 1 := fun e => by
      subst e; rcases hk' with h | h
      · exact lastNoCall.1 h
      · exact lastNoCall.2 h
    omega

/-- **Rule 2 on the whole-program instance**: every piece is ranked, from the per-function
`empty_desc` (`rank_of_pathsOf`), the per-function paths' shape (non-empty, no call as the last
step); a piece ending at a call / return / tail step has a source step at its end (`sub`). -/
theorem rankOb_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (desc : ∀ g p, g < P.nfun → p ∈ P.paths g → (∀ j, j < p.shape.len → p.shape.src j = false) →
      CutPathsOf.cutRankOf (P.X g) p.shape.endCut < CutPathsOf.cutRankOf (P.X g) p.shape.startCut)
    (ulens : ∀ L ∈ P.ulens, 0 < L) :
    RankOb (wholeChecked P mabi R Stack) := by
  intro q hq
  have hqA : q ∈ apaths P := hq
  refine ⟨Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem hqA)), ?_⟩
  rcases List.mem_append.mp hqA with hqW | hqU
  rotate_left
  rcases List.mem_append.mp hqU with hqU | hqL
  swap
  · -- a piece of a waiting source moves it at its end
    obtain ⟨g, -, p, hp, s, hs, -, -, b, k, -, rfl⟩ := mem_leftPaths.mp hqL
    have slt := start_lt P hs (len g p hp) (lastNoCall g p hp)
    have hse : s ≤ nextEnd P g p s := by
      rcases nextEnd_cases P g p (s := s) (by omega) with ⟨a, -, -⟩ | h <;> omega
    intro hall
    have h := hall (nextEnd P g p s - s) (by show _ < nextEnd P g p s + 1 - s; omega)
    have h2 : decide (nextEnd P g p s - s + 1 = nextEnd P g p s + 1 - s) = false := h
    rw [decide_eq_false_iff_not] at h2
    exact absurd (by omega) h2
  · obtain ⟨L, hL, hq⟩ := List.mem_flatMap.mp hqU
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    have hL0 := ulens L hL
    intro hall
    have := hall (L - 1) (by show L - 1 < L; omega)
    simp [upath, show L - 1 + 1 = L by omega] at this
  obtain ⟨g, hgn, hq⟩ := List.mem_flatMap.mp hqW
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
  have slt := start_lt P hs (len g p hp) (lastNoCall g p hp)
  intro hall
  show wrank P _ < wrank P _
  have hstart : 1 ≤ wrank P (startOf g p s) := by
    unfold startOf
    split
    · rw [wrank_cut]; omega
    · rw [wrank_resume]; omega
  unfold piecesAt at hq
  dsimp only at hq
  have ecases := nextEnd_cases P g p (s := s) (by omega)
  generalize nextEnd P g p s = e at hq ecases
  have hse : s ≤ e ∧ e < p.shape.len := by rcases ecases with ⟨a, b, -⟩ | h <;> omega
  -- a piece ending at a call / return / tail step has a source step at its end
  have moves : ∀ (a b l : Nat), ¬ ∀ j, j < (sub p s (e + 1 - s) a b l (some true)).shape.len →
      (sub p s (e + 1 - s) a b l (some true)).shape.src j = false := by
    intro a b l h
    have h1 := h (e - s) (by show e - s < e + 1 - s; omega)
    have hd : e - s + 1 = e + 1 - s := by omega
    simp [sub, hd] at h1
  split at hq
  · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hq
    exact (moves _ _ _ hall).elim
  · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hq
    exact (moves _ _ _ hall).elim
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    exact (moves _ _ _ hall).elim
  · -- a raise lands in a propagation code, ranked 0
    obtain ⟨L, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
    show wrank P (wc (.unwind L)) < _
    simp only [wrank, dec_wc]
    exact hstart
  · -- a runtime call: back at the next op (a source step), raised (a propagation code), a tail BIF's (ranked 0 too),
    -- or in a callee (a source step)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (moves _ _ _ hall).elim
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨L, -, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
      show wrank P (wc (.unwind L)) < _
      simp only [wrank, dec_wc]
      exact hstart
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
      show wrank P (wc (.left g p.shape.startCut (chOf p (e + 1)) b)) < _
      simp only [wrank, dec_wc]
      exact hstart
    · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hq
      exact (moves _ _ _ hall).elim
  · rename_i hk
    rw [List.mem_singleton] at hq
    subst hq
    have he : e = p.shape.len - 1 := by
      rcases ecases with ⟨-, -, h⟩ | h
      · exact absurd hk h
      · exact h
    simp only [sub, wrank_cut]
    by_cases s0 : s = 0
    · subst s0
      simp only [startOf, if_true, wrank_cut]
      apply Nat.succ_lt_succ
      apply desc g p (List.mem_range.mp hgn) hp
      intro j hj
      have := hall j (by simp [sub]; omega)
      simpa [sub] using this
    · simp only [startOf, if_neg s0, wrank_resume]
      have := cutRankOf_le_rmax P g p.shape.endCut
      omega

/-! ## Rule 4's start on the whole-program instance -/

/-- **`StartOb`'s invariant half on the whole-program instance**, from the per-function start
(CUT-P-START): a cut's contract starts every index; a `resume` contract is the caller's `Inv` at
`|ch|`, which reads only the choices before it. -/
theorem startInv_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (n : Nat) (σs : State World) (k : Nat × Nat)
    (hc : (wholeChecked P mabi R Stack).Contract n σs k) (π : Nat → Nat) :
    (wholeChecked P mabi R Stack).Inv n π 0 σs k := by
  have hc' : WContract P R Stack n σs k := hc
  show WInv P R Stack n π 0 σs k
  unfold WContract at hc'
  unfold WInv
  revert hc'
  cases dec n with
  | none => exact id
  | some w =>
    cases w with
    | cut g c =>
      rintro ⟨hg, ⟨hcut, hnu⟩, eC, pin, ks, h, hk, hsafe⟩
      exact ⟨k.1, eC, pin, ks, ⟨.start rfl hcut (hCB _ hcut).1, h.1.2.2.2.2.1, hnu⟩, emptyPos_start hcut,
        hstart g eC pin c σs k hg hcut h π, hk, leftNone_start _ _ _, hsafe⟩
    | resume g c ch =>
      rintro ⟨-, k0, eC, pin, ks, ha, hat, h, hk, hl, hsafe⟩
      have same : ∀ j < ch.length, shiftCh ch π j = shiftCh ch (fun _ => 0) j := fun j hj => by
        simp only [shiftCh, if_pos hj]
      exact ⟨k0, eC, pin, ks, by simpa using ha, emptyPos_congr hat same, inv_congr h same, hk, leftNone_congr hl same, hsafe⟩
    | unwind L => exact fun h => h.2
    | left g c ch b =>
      rintro ⟨-, k0, eC, pin, ks, ha, hat, h, hk, hl⟩
      have same : ∀ j < ch.length, shiftCh ch π j = shiftCh ch (fun _ => 0) j := fun j hj => by
        simp only [shiftCh, if_pos hj]
      exact ⟨k0, eC, pin, ks, by simpa using ha, emptyPos_congr hat same, inv_congr h same, hk, leftAll_congr hl same⟩

/-! ## Rule 3 on the whole-program instance -/

theorem sub_len {ov : Option Bool} (p : CPath) (s n a b last : Nat) :
    (sub p s n a b last ov).shape.len = n := rfl

theorem sub_src {ov : Option Bool} (p : CPath) (s n a b last j : Nat) :
    (sub p s n a b last ov).shape.src j =
      if j + 1 = n then ov.getD (p.shape.src (s + j)) else p.shape.src (s + j) := rfl

theorem sub_last {ov : Option Bool} (p : CPath) (s n a b last : Nat) (hn : 0 < n) :
    (sub p s n a b last ov).choice (n - 1) = last := by
  show (if n - 1 + 1 = n then last else p.choice (s + (n - 1))) = last
  rw [if_pos (by omega)]

theorem sub_choice {ov : Option Bool} (p : CPath) (s n a b last : Nat) {j : Nat}
    (hj : j + 1 ≠ n) : (sub p s n a b last ov).choice j = p.choice (s + j) := by
  show (if j + 1 = n then last else p.choice (s + j)) = p.choice (s + j)
  rw [if_neg hj]

theorem contCode_inj {a b : Option WCut} (h : contCode a = contCode b) : a = b := by
  cases a <;> cases b <;> simp only [contCode] at h
  · rfl
  · omega
  · omega
  · rw [wc_inj (Nat.succ.inj h)]

theorem landCode_inj {w w' : WCut} {b b' : Bool} (h : landCode w b = landCode w' b') : w = w' ∧ b = b' := by
  unfold landCode at h
  cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false] at h
  · exact ⟨wc_inj (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨wc_inj (by omega), rfl⟩

/-- **A piece of path `p` from step `s`**: its length, start, steps (the last one's source flag
`ov`) and end, by the kind of its last step. -/
theorem piece_spec (P : WProg World) {g : Nat} {p q : CPath} {s : Nat}
    (hq : q ∈ piecesAt P g p s) (hs : s < p.shape.len) :
    q.shape.len = nextEnd P g p s + 1 - s ∧ s ≤ nextEnd P g p s ∧
      nextEnd P g p s < p.shape.len ∧ q.shape.startCut = startOf g p s ∧
      (∃ ov : Option Bool,
        (∀ j, q.shape.src j =
          if j + 1 = q.shape.len then ov.getD (p.shape.src (s + j)) else p.shape.src (s + j)) ∧
        (P.kind g p (nextEnd P g p s) = .plain → ov = none ∧
          q.choice (q.shape.len - 1) = p.choice (nextEnd P g p s) ∧
          q.shape.endCut = wc (.cut g p.shape.endCut)) ∧
        (P.kind g p (nextEnd P g p s) = .call ∨ P.kind g p (nextEnd P g p s) = .tail →
          ov = some true ∧
          q.shape.endCut = wc (.cut (q.choice (q.shape.len - 1)) (P.entry (q.choice (q.shape.len - 1))))) ∧
        (P.kind g p (nextEnd P g p s) = .ret → ov = some true ∧
          ∃ k, q.choice (q.shape.len - 1) = contCode k ∧ q.shape.endCut = (k.map wc).getD 0) ∧
        (P.kind g p (nextEnd P g p s) = .raise → ∃ b, ov = some b ∧
          ∃ L, q.choice (q.shape.len - 1) = landCode (.unwind L) b ∧ q.shape.endCut = wc (.unwind L)) ∧
        (P.kind g p (nextEnd P g p s) = .rtcall →
          (ov = some true ∧
            q.choice (q.shape.len - 1) =
              landCode (.resume g p.shape.startCut (chOf p (nextEnd P g p s + 1))) true ∧
            q.shape.endCut = wc (.resume g p.shape.startCut (chOf p (nextEnd P g p s + 1)))) ∨
          (∃ b, ov = some b ∧ ∃ L, q.choice (q.shape.len - 1) = landCode (.unwind L) b ∧
            q.shape.endCut = wc (.unwind L)) ∨
          (∃ b, ov = some b ∧
            q.choice (q.shape.len - 1) =
              landCode (.left g p.shape.startCut (chOf p (nextEnd P g p s + 1)) b) b ∧
            q.shape.endCut = wc (.left g p.shape.startCut (chOf p (nextEnd P g p s + 1)) b)) ∨
          (ov = some true ∧ ∃ h, q.choice (q.shape.len - 1) = landCode (.cut h (P.entry h)) true ∧
            q.shape.endCut = wc (.cut h (P.entry h))))) ∧
      (∀ j, j + 1 ≠ q.shape.len → q.choice j = p.choice (s + j)) := by
  have hse : s ≤ nextEnd P g p s ∧ nextEnd P g p s < p.shape.len := by
    rcases nextEnd_cases P g p (s := s) (by omega) with ⟨a, b, -⟩ | h <;> omega
  unfold piecesAt at hq
  dsimp only at hq
  generalize nextEnd P g p s = e at hq hse ⊢
  have hn : 0 < e + 1 - s := by omega
  have hlast : e + 1 - s - 1 = e - s := by omega
  split at hq
  · rename_i hk
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hq
    refine ⟨rfl, hse.1, hse.2, rfl, ⟨some true, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
      fun j hj => sub_choice _ _ _ _ _ _ hj⟩
    · intro h; rw [hk] at h; cases h
    · intro _; exact ⟨rfl, by rw [sub_len, sub_last _ _ _ _ _ _ hn]; rfl⟩
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h
  · rename_i hk
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hq
    refine ⟨rfl, hse.1, hse.2, rfl, ⟨some true, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
      fun j hj => sub_choice _ _ _ _ _ _ hj⟩
    · intro h; rw [hk] at h; cases h
    · intro _; exact ⟨rfl, by rw [sub_len, sub_last _ _ _ _ _ _ hn]; rfl⟩
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h
  · rename_i hk
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    refine ⟨rfl, hse.1, hse.2, rfl, ⟨some true, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
      fun j hj => sub_choice _ _ _ _ _ _ hj⟩
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; rcases h with h | h <;> cases h
    · intro _; exact ⟨rfl, k, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h
  · rename_i hk
    obtain ⟨L, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
    refine ⟨rfl, hse.1, hse.2, rfl, ⟨some b, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
      fun j hj => sub_choice _ _ _ _ _ _ hj⟩
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; rcases h with h | h <;> cases h
    · intro h; rw [hk] at h; cases h
    · intro _; exact ⟨b, rfl, L, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩
    · intro h; rw [hk] at h; cases h
  · rename_i hk
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨rfl, hse.1, hse.2, rfl, ⟨some true, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
        fun j hj => sub_choice _ _ _ _ _ _ hj⟩
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; rcases h with h | h <;> cases h
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; cases h
      · intro _; exact .inl ⟨rfl, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨L, -, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
      refine ⟨rfl, hse.1, hse.2, rfl, ⟨some b, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
        fun j hj => sub_choice _ _ _ _ _ _ hj⟩
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; rcases h with h | h <;> cases h
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; cases h
      · intro _; exact .inr (.inl ⟨b, rfl, L, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩)
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
      refine ⟨rfl, hse.1, hse.2, rfl, ⟨some b, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
        fun j hj => sub_choice _ _ _ _ _ _ hj⟩
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; rcases h with h | h <;> cases h
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; cases h
      · intro _; exact .inr (.inr (.inl ⟨b, rfl, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩))
    · obtain ⟨h0, -, rfl⟩ := List.mem_map.mp hq
      refine ⟨rfl, hse.1, hse.2, rfl, ⟨some true, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
        fun j hj => sub_choice _ _ _ _ _ _ hj⟩
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; rcases h with h | h <;> cases h
      · intro h; rw [hk] at h; cases h
      · intro h; rw [hk] at h; cases h
      · intro _; exact .inr (.inr (.inr ⟨rfl, h0, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩))
  · rename_i hk
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨rfl, hse.1, hse.2, rfl, ⟨none, fun j => rfl, ?_, ?_, ?_, ?_, ?_⟩,
      fun j hj => sub_choice _ _ _ _ _ _ hj⟩
    · intro _; exact ⟨rfl, by rw [sub_len, sub_last _ _ _ _ _ _ hn], rfl⟩
    · intro h; rw [hk] at h; rcases h with h | h <;> cases h
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h
    · intro h; rw [hk] at h; cases h

theorem chOf_length (p : CPath) (s : Nat) : (chOf p s).length = s := by simp [chOf]

theorem chOf_get {p q : CPath} {s : Nat} (h : chOf p s = chOf q s) {j : Nat} (hj : j < s) :
    p.choice j = q.choice j := by
  have := congrArg (fun l => l[j]?) h
  simpa [chOf, List.getElem?_map, List.getElem?_range hj] using this

/-- Two pieces starting at one whole-program cut are pieces of one function, from one per-function
cut and one step, and their per-function paths agree before that step. -/
theorem startOf_inj {g g' : Nat} {p q : CPath} {s s' : Nat}
    (h : startOf g p s = startOf g' q s') :
    g = g' ∧ p.shape.startCut = q.shape.startCut ∧ s = s' ∧ ∀ j < s, p.choice j = q.choice j := by
  unfold startOf at h
  by_cases hs : s = 0 <;> by_cases hs' : s' = 0 <;>
    simp only [hs, hs', if_true, if_false] at h <;> have h := wc_inj h
  · obtain ⟨rfl, h2⟩ := WCut.cut.inj h
    exact ⟨rfl, h2, by omega, fun j hj => absurd hj (by omega)⟩
  · cases h
  · cases h
  · obtain ⟨rfl, h2, hch⟩ := WCut.resume.inj h
    have hl := congrArg List.length hch
    rw [chOf_length, chOf_length] at hl
    subst hl
    exact ⟨rfl, h2, rfl, fun j hj => chOf_get hch hj⟩

/-- A piece of a per-function path does not start at `unwind`, nor at `left`. -/
theorem reg_start (P : WProg World) (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall)) {r : CPath}
    (hr : r ∈ wpaths P) : (∀ L, r.shape.startCut ≠ wc (.unwind L)) ∧
      ∀ g c ch b, r.shape.startCut ≠ wc (.left g c ch b) := by
  obtain ⟨g, -, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨-, -, -, hst, -⟩ := piece_spec P hr (start_lt P hs (len g p hp) (lastNoCall g p hp))
  rw [hst]
  unfold startOf
  split <;> refine ⟨fun _ h => ?_, fun _ _ _ _ h => ?_⟩ <;> have h' := wc_inj h <;> cases h'

/-- **Rule 3 between the pieces of a waiting source**: as for the regular pieces, the kinds fixed by the choices. -/
theorem left_determined (P : WProg World)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) →
      P.kind g p i = P.kind g q i)
    {g g' : Nat} {p0 q0 : CPath} {s s' i c b : Nat} {π : Nat → Nat} {b1 b2 : Bool} {k1 k2 : Option WCut}
    (hp0 : p0 ∈ P.paths g) (hs : s ∈ starts P g p0) (hr1 : P.kind g p0 (nextEnd P g p0 s) = .ret)
    (hq0 : q0 ∈ P.paths g') (hs' : s' ∈ starts P g' q0) (hr2 : P.kind g' q0 (nextEnd P g' q0 s') = .ret)
    (hp : Extends (lpath P g p0 s b1 k1) c π i) (hq : Extends (lpath P g' q0 s' b2 k2) c π i)
    (hpb : (lpath P g p0 s b1 k1).choice i = b) (hqb : (lpath P g' q0 s' b2 k2).choice i = b) :
    (lpath P g p0 s b1 k1).shape.src i = (lpath P g' q0 s' b2 k2).shape.src i ∧
      (i + 1 = (lpath P g p0 s b1 k1).shape.len ↔ i + 1 = (lpath P g' q0 s' b2 k2).shape.len) ∧
      (i + 1 = (lpath P g p0 s b1 k1).shape.len →
        (lpath P g p0 s b1 k1).shape.endCut = (lpath P g' q0 s' b2 k2).shape.endCut) := by
  obtain ⟨hpc, hpi, hpπ⟩ := hp
  obtain ⟨hqc, hqi, hqπ⟩ := hq
  have h0 : WCut.left g p0.shape.startCut (chOf p0 s) b1 = .left g' q0.shape.startCut (chOf q0 s') b2 :=
    wc_inj (hpc.trans hqc.symm)
  obtain ⟨rfl, hc0, hch, rfl⟩ := WCut.left.inj h0
  obtain rfl : s = s' := by
    have hl := congrArg List.length hch
    simpa only [chOf_length] using hl
  have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
  have slt' := start_lt P hs' (len g q0 hq0) (lastNoCall g q0 hq0)
  have he1 : s ≤ nextEnd P g p0 s ∧ nextEnd P g p0 s < p0.shape.len := by
    rcases nextEnd_cases P g p0 (s := s) (by omega) with ⟨a, b, -⟩ | h <;> omega
  have he2 : s ≤ nextEnd P g q0 s ∧ nextEnd P g q0 s < q0.shape.len := by
    rcases nextEnd_cases P g q0 (s := s) (by omega) with ⟨a, b, -⟩ | h <;> omega
  have hpi' : i < nextEnd P g p0 s + 1 - s := hpi
  have hqi' : i < nextEnd P g q0 s + 1 - s := hqi
  have cp : ∀ j, j + 1 ≠ nextEnd P g p0 s + 1 - s → (lpath P g p0 s b1 k1).choice j = p0.choice (s + j) :=
    fun j hj => if_neg hj
  have cq : ∀ j, j + 1 ≠ nextEnd P g q0 s + 1 - s → (lpath P g q0 s b1 k2).choice j = q0.choice (s + j) :=
    fun j hj => if_neg hj
  have hpre : ∀ j < s + i, p0.choice j = q0.choice j := by
    intro j hj
    by_cases hjs : j < s
    · exact chOf_get hch hjs
    · obtain ⟨j', rfl⟩ : ∃ j', j = s + j' := ⟨j - s, by omega⟩
      rw [← cp j' (by omega), ← cq j' (by omega), hpπ j' (by omega), hqπ j' (by omega)]
  have hkind := kindDet g p0 q0 (s + i) hp0 hq0 hc0 (by omega) (by omega) hpre
  have endp := (nextEnd_eq_iff P g p0 (s := s) (Nat.le_add_right s i) (by omega) (by omega)).1
  have endq := (nextEnd_eq_iff P g q0 (s := s) (Nat.le_add_right s i) (by omega) (by omega)).1
  have ends : i + 1 = nextEnd P g p0 s + 1 - s ↔ i + 1 = nextEnd P g q0 s + 1 - s := by
    constructor
    · intro h
      have e : nextEnd P g p0 s = s + i := by omega
      have := endq (by rw [← hkind, ← e, hr1]; intro h; cases h)
      omega
    · intro h
      have e : nextEnd P g q0 s = s + i := by omega
      have := endp (by rw [hkind, ← e, hr2]; intro h; cases h)
      omega
  refine ⟨?_, ends, fun hl => ?_⟩
  · show decide (i + 1 = _) = decide (i + 1 = _)
    exact decide_eq_decide.mpr ends
  · have h1 : (lpath P g p0 s b1 k1).choice i = contCode k1 := if_pos hl
    have h2 : (lpath P g q0 s b1 k2).choice i = contCode k2 := if_pos (ends.mp hl)
    have hk := contCode_inj (h1.symm.trans (hpb.trans (hqb.symm.trans h2)))
    show (k1.map wc).getD 0 = (k2.map wc).getD 0
    rw [hk]

/-- **Rule 3 on the whole-program instance** (prefix-determined), from the per-function rule 3
(`det`, `determined_of_pathsOf` read with the paths' own choices), the kind of a step being fixed
by the choices before it (`kindDet`), and `rankOb_whole`'s shape premises. -/
theorem determinedOb_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) →
      P.kind g p i = P.kind g q i)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut)) :
    DeterminedOb (wholeChecked P mabi R Stack) := by
  intro c π i b p q hp hq ⟨hpc, hpi, hpπ⟩ ⟨hqc, hqi, hqπ⟩ hpb hqb
  rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
  rotate_left
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨L, -, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
      exact ((reg_start P len lastNoCall hp).1 L (hpc.trans hqc.symm)).elim
    · obtain ⟨g, -, p0, -, s, -, -, -, b', k, -, rfl⟩ := mem_leftPaths.mp hq
      exact ((reg_start P len lastNoCall hp).2 _ _ _ _ (hpc.trans hqc.symm)).elim
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨L, -, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      exact ((reg_start P len lastNoCall hq).1 L (hqc.trans hpc.symm)).elim
    · obtain ⟨g, -, p0, -, s, -, -, -, b', k, -, rfl⟩ := mem_leftPaths.mp hp
      exact ((reg_start P len lastNoCall hq).2 _ _ _ _ (hqc.trans hpc.symm)).elim
  · rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    rotate_left
    · obtain ⟨L, -, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨g, -, p0, -, s, -, -, -, b', k', -, rfl⟩ := mem_leftPaths.mp hq
      have h' := wc_inj (hpc.trans hqc.symm)
      cases h'
    · obtain ⟨L, -, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
      obtain ⟨g, -, p0, -, s, -, -, -, b', k', -, rfl⟩ := mem_leftPaths.mp hp
      have h' := wc_inj (hpc.trans hqc.symm)
      cases h'
    · obtain ⟨g, -, p0, hp0, s, hs, -, hr1, b1, k1, -, rfl⟩ := mem_leftPaths.mp hp
      obtain ⟨g', -, q0, hq0, s', hs', -, hr2, b2, k2, -, rfl⟩ := mem_leftPaths.mp hq
      exact left_determined P len lastNoCall kindDet hp0 hs hr1 hq0 hs' hr2 ⟨hpc, hpi, hpπ⟩ ⟨hqc, hqi, hqπ⟩ hpb hqb
    obtain ⟨L1, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k1, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨L2, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨k2, -, rfl⟩ := List.mem_map.mp hq
    have hL : L1 = L2 := by
      have h := hpc.trans hqc.symm
      have h' := wc_inj h
      cases h'; rfl
    subst hL
    refine ⟨rfl, Iff.rfl, fun hl => ?_⟩
    have hl' : i + 1 = L1 := hl
    have h1 : (upath L1 k1).choice i = contCode k1 := by
      show (if i + 1 = L1 then contCode k1 else 0) = _; rw [if_pos hl']
    have h2 : (upath L1 k2).choice i = contCode k2 := by
      show (if i + 1 = L1 then contCode k2 else 0) = _; rw [if_pos hl']
    rw [contCode_inj (h1.symm.trans (hpb.trans (hqb.symm.trans h2)))]
  obtain ⟨g, hgn, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨p0, hp0, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨g', -, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨q0, hq0, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s', hs', hq⟩ := List.mem_flatMap.mp hq
  have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
  have slt' := start_lt P hs' (len g' q0 hq0) (lastNoCall g' q0 hq0)
  obtain ⟨pl, pse, pel, pst, ⟨pov, psrc, pplain, pcall, pret, praise, prt⟩, pch⟩ :=
    piece_spec P hp slt
  obtain ⟨ql, qse, qel, qst, ⟨qov, qsrc, qplain, qcall, qret, qraise, qrt⟩, qch⟩ :=
    piece_spec P hq slt'
  obtain ⟨rfl, hc0, rfl, hpre⟩ := startOf_inj (pst.symm.trans (hpc.trans (hqc.symm.trans qst)))
  -- the per-function paths agree before step `s + i`
  have hpre' : ∀ j < s + i, p0.choice j = q0.choice j := by
    intro j hj
    by_cases hjs : j < s
    · exact hpre j hjs
    · obtain ⟨j', rfl⟩ : ∃ j', j = s + j' := ⟨j - s, by omega⟩
      have h1 := pch j' (by omega)
      have h2 := qch j' (by omega)
      rw [← h1, ← h2, hpπ j' (by omega), hqπ j' (by omega)]
  have kp : s + i ≤ nextEnd P g p0 s := by omega
  have kq : s + i ≤ nextEnd P g q0 s := by omega
  have klp : s + i < p0.shape.len := by omega
  have klq : s + i < q0.shape.len := by omega
  have hkind := kindDet g p0 q0 (s + i) hp0 hq0 hc0 klp klq hpre'
  have endp := nextEnd_eq_iff P g p0 (Nat.le_add_right s i) kp klp
  have endq := nextEnd_eq_iff P g q0 (Nat.le_add_right s i) kq klq
  -- the piece ends at `i + 1` exactly when its `nextEnd` is `s + i`
  have pend : i + 1 = p.shape.len ↔ nextEnd P g p0 s = s + i := by omega
  have qend : i + 1 = q.shape.len ↔ nextEnd P g q0 s = s + i := by omega
  by_cases hk : P.kind g p0 (s + i) = .plain
  · have hk' : P.kind g q0 (s + i) = .plain := hkind ▸ hk
    -- a plain step's choice is the per-function one
    have cp : p.choice i = p0.choice (s + i) := by
      by_cases hl : i + 1 = p.shape.len
      · have he := pend.mp hl
        have := (pplain (he ▸ hk)).2.1
        rw [show p.shape.len - 1 = i by omega, he] at this
        exact this
      · exact pch i hl
    have cq : q.choice i = q0.choice (s + i) := by
      by_cases hl : i + 1 = q.shape.len
      · have he := qend.mp hl
        have := (qplain (he ▸ hk')).2.1
        rw [show q.shape.len - 1 = i by omega, he] at this
        exact this
      · exact qch i hl
    have hpre'' : ∀ j ≤ s + i, p0.choice j = q0.choice j := by
      intro j hj
      by_cases hjl : j < s + i
      · exact hpre' j hjl
      · rw [show j = s + i by omega, ← cp, ← cq, hpb, hqb]
    obtain ⟨da, db, dc⟩ := det g p0 q0 (s + i) (List.mem_range.mp hgn) hp0 hq0 hc0 klp klq hpre''
    -- a plain step's src is the per-function one
    have sp : p.shape.src i = p0.shape.src (s + i) := by
      rw [psrc i]
      by_cases hl : i + 1 = p.shape.len
      · rw [if_pos hl, (pplain (by rw [pend.mp hl]; exact hk)).1]; rfl
      · rw [if_neg hl]
    have sq : q.shape.src i = q0.shape.src (s + i) := by
      rw [qsrc i]
      by_cases hl : i + 1 = q.shape.len
      · rw [if_pos hl, (qplain (by rw [qend.mp hl]; exact hk')).1]; rfl
      · rw [if_neg hl]
    refine ⟨by rw [sp, sq, da], ?_, ?_⟩
    · rw [pend, qend, (endp.2 hk), (endq.2 hk')]
      omega
    · intro hl
      have he := pend.mp hl
      have he' : nextEnd P g q0 s = s + i := by
        rw [(endq.2 hk')]; have := (endp.2 hk).mp he; omega
      rw [(pplain (he ▸ hk)).2.2, (qplain (he' ▸ hk')).2.2, dc (by have := (endp.2 hk).mp he; omega)]
  · have hk' : P.kind g q0 (s + i) ≠ .plain := hkind ▸ hk
    have he := endp.1 hk
    have he' := endq.1 hk'
    have lp : p.shape.len - 1 = i := by omega
    have lq : q.shape.len - 1 = i := by omega
    have hqk0 : ∀ k, P.kind g p0 (nextEnd P g p0 s) = k → P.kind g q0 (nextEnd P g q0 s) = k :=
      fun k h => by rw [he', ← hkind, ← he, h]
    suffices key : p.shape.src i = q.shape.src i ∧ p.shape.endCut = q.shape.endCut from
      ⟨key.1, by rw [pend, qend]; exact ⟨fun _ => he', fun _ => he⟩, fun _ => key.2⟩
    rw [psrc i, qsrc i, if_pos (by omega), if_pos (by omega)]
    cases hpk : P.kind g p0 (nextEnd P g p0 s) with
    | plain => exact absurd (he ▸ hpk) hk
    | call =>
      obtain ⟨o1, e1⟩ := pcall (.inl hpk)
      obtain ⟨o2, e2⟩ := qcall (.inl (hqk0 _ hpk))
      rw [o1, o2, e1, e2, lp, lq, hpb, hqb]
      exact ⟨rfl, rfl⟩
    | tail =>
      obtain ⟨o1, e1⟩ := pcall (.inr hpk)
      obtain ⟨o2, e2⟩ := qcall (.inr (hqk0 _ hpk))
      rw [o1, o2, e1, e2, lp, lq, hpb, hqb]
      exact ⟨rfl, rfl⟩
    | ret =>
      obtain ⟨o1, k1, hk1, e1⟩ := pret hpk
      obtain ⟨o2, k2, hk2, e2⟩ := qret (hqk0 _ hpk)
      rw [lp] at hk1
      rw [lq] at hk2
      rw [o1, o2, e1, e2, contCode_inj (hk1.symm.trans (hpb.trans (hqb.symm.trans hk2)))]
      exact ⟨rfl, rfl⟩
    | raise =>
      obtain ⟨b1, o1, L1, hk1, e1⟩ := praise hpk
      obtain ⟨b2, o2, L2, hk2, e2⟩ := qraise (hqk0 _ hpk)
      rw [lp] at hk1
      rw [lq] at hk2
      obtain ⟨h, hb⟩ := landCode_inj (hk1.symm.trans (hpb.trans (hqb.symm.trans hk2)))
      rw [o1, o2, e1, e2, h, hb]
      exact ⟨rfl, rfl⟩
    | rtcall =>
      rcases prt hpk with ⟨o1, hk1, e1⟩ | ⟨b1, o1, L1, hk1, e1⟩ | ⟨b1, o1, hk1, e1⟩ | ⟨o1, h1, hk1, e1⟩ <;>
        rcases qrt (hqk0 _ hpk) with ⟨o2, hk2, e2⟩ | ⟨b2, o2, L2, hk2, e2⟩ | ⟨b2, o2, hk2, e2⟩ | ⟨o2, h2, hk2, e2⟩ <;>
        rw [lp, hpb] at hk1 <;> rw [lq, hqb] at hk2 <;>
        obtain ⟨h, hb⟩ := landCode_inj (hk1.symm.trans hk2) <;>
        first
        | (rw [o1, o2, e1, e2, h]; exact ⟨rfl, rfl⟩)
        | (rw [o1, o2, e1, e2, h, hb]; exact ⟨rfl, rfl⟩)
        | cases h

/-! ## Rule 4's start: some piece leaves every contract -/

theorem piecesAt_nonempty (P : WProg World) (hne : ∃ L, L ∈ P.ulens) {g : Nat} (hg : g < P.nfun)
    (p : CPath) (s : Nat) : ∃ q, q ∈ piecesAt P g p s := by
  unfold piecesAt
  dsimp only
  split
  · exact ⟨_, List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩⟩
  · exact ⟨_, List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩⟩
  · exact ⟨_, List.mem_map.mpr ⟨none, List.mem_cons_self .., rfl⟩⟩
  · obtain ⟨L, hL⟩ := hne
    exact ⟨_, List.mem_flatMap.mpr ⟨L, hL, List.mem_cons_self ..⟩⟩
  · exact ⟨_, List.mem_cons_self ..⟩
  · exact ⟨_, List.mem_singleton_self _⟩

/-- A piece of `p` from a start `s` of it is a whole-program path that leaves `startOf g p s`. -/
theorem piece_leaves (P : WProg World) (hne : ∃ L, L ∈ P.ulens) {g : Nat} (hg : g < P.nfun)
    {p : CPath} (hp : p ∈ P.paths g) {s : Nat} (hs : s ∈ starts P g p) (slt : s < p.shape.len) :
    ∃ q ∈ wpaths P, Extends q (startOf g p s) (fun _ => 0) 0 := by
  obtain ⟨q, hq⟩ := piecesAt_nonempty P hne hg p s
  obtain ⟨ql, qse, -, qst, -⟩ := piece_spec P hq slt
  refine ⟨q, ?_, qst, by omega, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg,
    List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨s, hs, hq⟩⟩⟩

/-- **Rule 4's start on the whole-program instance**: `startInv_whole`, and some piece leaves
every contract, from the per-function start (CUT-P-START: a path of `g` leaves every cut whose
contract holds) and the paths' shape premises. -/
theorem startOb_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) :
    StartOb (wholeChecked P mabi R Stack) := by
  intro n σs k hc
  refine ⟨startInv_whole P mabi R Stack hCB hstart n σs k hc, ?_⟩
  have hc' : WContract P R Stack n σs k := hc
  unfold WContract at hc'
  have hn : ∀ w, dec n = some w → n = wc w := fun w h => (wc_of_dec h).symm
  revert hc'
  cases hd : dec n with
  | none => exact False.elim
  | some w =>
    rw [hn w hd]
    cases w with
    | cut g c =>
      rintro ⟨hg, -, eC, pin, ks, h, -⟩
      obtain ⟨p, hp, rfl⟩ := hleave g eC pin c σs _ hg h
      obtain ⟨q, hq, he⟩ := piece_leaves P hne hg hp (List.mem_cons_self ..) (len g p hp)
      exact ⟨q, List.mem_append_left _ hq, by simpa [startOf] using he⟩
    | resume g c ch =>
      rintro ⟨hr, -⟩
      obtain ⟨g', hg', hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨s, hs, he⟩ := List.mem_map.mp hr
      obtain ⟨hs, hs0⟩ := List.mem_filter.mp hs
      obtain ⟨rfl, rfl, rfl⟩ := WCut.resume.inj he
      have hs0' : s ≠ 0 := by simpa using hs0
      obtain ⟨q, hq, he⟩ := piece_leaves P hne (List.mem_range.mp hg') hp hs
        (start_lt P hs (len g' p hp) (lastNoCall g' p hp))
      exact ⟨q, List.mem_append_left _ hq, by simpa [startOf, hs0'] using he⟩
    | unwind L =>
      rintro ⟨hL, -⟩
      exact ⟨upath L none, List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨L, hL, List.mem_map_of_mem (List.mem_cons_self ..)⟩)),
        rfl, ulens L hL, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | left g c ch b =>
      rintro ⟨hl, -⟩
      obtain ⟨g', hg', p, hp, s, hs, h0, hkr, b', he⟩ := mem_lefts.mp hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := WCut.left.inj he
      have slt := start_lt P hs (len g p hp) (lastNoCall g p hp)
      have hse : s ≤ nextEnd P g p s := by
        rcases nextEnd_cases P g p (s := s) (by omega) with ⟨a, -, -⟩ | h <;> omega
      exact ⟨lpath P g p s b none, List.mem_append_right _ (List.mem_append_right _
          (mem_leftPaths.mpr ⟨g, hg', p, hp, s, hs, h0, hkr, b, none, none_mem_lconts P, rfl⟩)),
        rfl, by show 0 < nextEnd P g p s + 1 - s; omega, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-! ## The step on the whole-program instance -/

/-- **The target's depth** (`CutDepth`'s measure): its frames, plus one while it runs. A return
into a caller loses a frame; the top-level `Ret` (`retTop` / `xretTop`) stops it, where the source
has no next state (`.done`) and stays (the `Exit` is matched by `EndsMatched`). -/
def wdepth (σt : MachEv.State World) : Nat :=
  σt.frames.length + (match σt.outcome with | .running => 1 | _ => 0)

/-- The target's depth at a state of the run. -/
def wdepthT {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) (k : Nat × Nat) : Nat :=
  wdepth (R.T.st k.1)

/-- **A step that raises enters the frame's propagation code.** The source runs silently to the row that raises
(`b`: it moved; an index's `Inv` lets it be behind) and waits there. The step's events (a BIF's `evBif`) are owed: the
source emits them in the step that ends its run (`preOf`). -/
def RaiseTo (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) (σs : State World)
    (k : Nat × Nat) (ev : Trace) (k' : Nat × Nat) : Prop :=
  ∃ (b : Bool) (σs' : State World) (evs : Trace), ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
      (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
    eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs')) ∧
    ∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs' k'

/-- **The per-function step, by the kind of the step** (named premise; what the per-function
sources give). At a per-function index `(c, π, k)` of function `g` whose `Inv` holds, with the
stack `ks`, a target step follows a listed path `p` of `g` extending the index, and:
* a **plain** step is the per-function step (CUT-P-STEP-HOP / CUT-P-STEP-SRC): the source moves as
  `p.src k` says (a stutter keeps the target's frames from growing), and the next index's `Inv` or,
  at the path's end, the end cut's contract holds, with the stack kept;
* a **call** or **tail** step enters a function `h` of the program: the source moves and the
  whole-program contract of `h`'s entry cut holds (CUT-P-CALLEE: the callee's entry contract; for a
  call, the caller's continuation pushed on the stack);
* a **runtime call** (a `Barrier` other than a direct call) returns: the source moves and the
  caller's `resume` contract after it holds; or it raises (`RaiseTo`, E2-PPROP); or it is a
  tail BIF's: the source has run silently to the `TailCallBif` row (`b`: it moved), where it waits (`left`), and the
  step's events are owed (`oweL`); or it is a dynamic apply whose resolver found an exported function of the program,
  which the `CallInd` enters: as a **call** step;
* a **raise** step is `RaiseTo` too;
* a **return** step: the source moves, or (a return the source has already unwound past,
  EXC-UNWIND-MULTI) it stays and the target loses a frame; and the run ends (`Exit`, CUT-P-ENDS) or
  the whole-program contract of a continuation holds (CALLPOST, the stack popped). -/
def StepW (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) : Prop :=
  ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k → EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs (R.T.st k.1) →
    LeftNone (P.X g) c π i →
    Stacked P mabi R Stack eC ks σs k → SafeFrom (FullSsa.step P.runtime P.code) σs →
    (∃ p ∈ P.paths g, Extends p c π i) →
    (semW P mabi R).tgtStep k ev k' →
    ∃ p ∈ P.paths g, Extends p c π i ∧
      (P.kind g p i = .plain → ∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
        (if p.shape.src i then (semW P mabi R).SrcPlus σs evs σs'
         else σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k) ∧
        (if i + 1 < p.shape.len then
          (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
          EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
          LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) ∧
          ∃ eC' pin', Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
              (push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1) ∧
            Stacked P mabi R Stack eC' ks σs' k'
         else (R.Cut k' ∧ ¬ R.U k'.1) ∧ ∃ eC' pin', CutStart P g eC' pin' p.shape.endCut σs' (R.T.st k'.1) ∧
            Stacked P mabi R Stack eC' ks σs' k')) ∧
      (P.kind g p i = .call ∨ P.kind g p i = .tail → ∃ h σs' evs, h < P.nfun ∧
        (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧ (semW P mabi R).SrcPlus σs evs σs' ∧
        (wholeChecked P mabi R Stack).Contract (wc (.cut h (P.entry h))) σs' k') ∧
      (P.kind g p i = .ret → ∃ σs' evs,
        ((semW P mabi R).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
        (((wholeChecked P mabi R Stack).Exit σs' k' ∧
            eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs'))) ∨
          (∃ L, (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs' k' ∧
            eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs'))) ∨
          ∃ w ∈ resumes P, (wholeChecked P mabi R Stack).Contract (wc w) σs' k' ∧
            (semW P mabi R).erase evs = (semW P mabi R).erase ev)) ∧
      (P.kind g p i = .raise → RaiseTo P mabi R Stack σs k ev k') ∧
      (P.kind g p i = .rtcall →
        (∃ σs' evs, (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
          (semW P mabi R).SrcPlus σs evs σs' ∧
          (wholeChecked P mabi R Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k') ∨
        RaiseTo P mabi R Stack σs k ev k' ∨
        (∃ b σs' evs, ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
            (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
          eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
          (wholeChecked P mabi R Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k') ∨
        ∃ h σs' evs, h < P.nfun ∧ (semW P mabi R).erase evs = (semW P mabi R).erase ev ∧
          (semW P mabi R).SrcPlus σs evs σs' ∧
          (wholeChecked P mabi R Stack).Contract (wc (.cut h (P.entry h))) σs' k')

/-- **The steps while the source waits at a tail BIF** (named premise, TAIL-BIF-LAST): the target runs the frame's
exit. The path it follows ends in a return (`.ret` at its next piece end). A **plain** step is silent and the source
stays, still at its row. At the **return** the source makes its row's step: it returns to the caller, whose `resume`
contract holds, or tail-calls the export its resolver found, whose entry contract holds (`lands`), or the row ends the
run, where the source stays and the target stops; what was owed is settled. -/
def StepL (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) : Prop :=
  ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k → EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs (R.T.st k.1) →
    LeftAll (P.X g) c π i →
    Stacked P mabi R (StackL P mabi Stack) eC ks σs k → (∃ p ∈ P.paths g, Extends p c π i) →
    (semW P mabi R).tgtStep k ev k' →
    ∃ p ∈ P.paths g, Extends p c π i ∧ P.kind g p (nextEnd P g p i) = .ret ∧
      (P.kind g p i = .plain → (semW P mabi R).erase ev = [] ∧ wdepthT R k' ≤ wdepthT R k ∧
        (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
        LeftAll (P.X g) c (push π i (p.choice i)) (i + 1) ∧
        ∃ eC' pin', Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
            (push π i (p.choice i)) (i + 1) σs (R.T.st k'.1) ∧
          Stacked P mabi R (StackL P mabi Stack) eC' ks σs k') ∧
      (P.kind g p i = .ret → ∃ σs' evs,
        ((semW P mabi R).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
        (((wholeChecked P mabi R Stack).Exit σs' k' ∧
            eraseInternalEvents (List.append (oweL P σs) ev) =
              eraseInternalEvents (List.append evs (preOf P σs'))) ∨
          ∃ w ∈ lands P, (wholeChecked P mabi R Stack).Contract (wc w) σs' k' ∧
            eraseInternalEvents (List.append (oweL P σs) ev) = eraseInternalEvents (evs : Trace)))

/-- **The propagation code's steps** (named premise, EXC-UNWIND-MULTI; owner LV with E2-PPROP):
from the unwinding relation at stub step `j`, a target step is silent and leads to step `j + 1` with
no frame gained; the stub's last step (its `Ret`) unwinds the source one step (landing at a
handler, or ending the run) or, past a frame without a handler, keeps it while the target loses a
frame, and lands in the run's end, the next frame's stub or a caller's resume point. -/
def UnwStep (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) : Prop :=
  ∀ L j σs k ev k', L ∈ P.ulens → j < L → P.unw L j σs (R.T.st k.1) → R.UnwPos L j k.1 →
    UnwStacked P mabi R Stack σs k.1 → (semW P mabi R).tgtStep k ev k' →
    (j + 1 < L → (semW P mabi R).erase ev = [] ∧ (P.unw L (j + 1) σs (R.T.st k'.1) ∧ R.UnwPos L (j + 1) k'.1 ∧
        UnwStacked P mabi R Stack σs k'.1) ∧
      wdepthT R k' ≤ wdepthT R k) ∧
    (j + 1 = L → ∃ σs' evs,
      ((semW P mabi R).SrcPlus σs evs σs' ∨
        (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
      (((wholeChecked P mabi R Stack).Exit σs' k' ∧
          eraseInternalEvents (List.append (preOf P σs) ev) =
            eraseInternalEvents (List.append evs (preOf P σs'))) ∨
        (∃ L', (wholeChecked P mabi R Stack).Contract (wc (.unwind L')) σs' k' ∧
          eraseInternalEvents (List.append (preOf P σs) ev) =
            eraseInternalEvents (List.append evs (preOf P σs'))) ∨
        ∃ w ∈ resumes P, (wholeChecked P mabi R Stack).Contract (wc w) σs' k' ∧
          eraseInternalEvents (List.append (preOf P σs) ev) = eraseInternalEvents (evs : Trace)))

/-- **`UnwStep` on machine steps** (what a propagation code's ops give, `CutUnwind.unwStep_of`):
from `unw L j` a `MachEv` step goes to `unw L (j + 1)` silently, or, at the code's `Ret`, ends the
run (`ExitM`) or lands in the next frame's code (`unw L' 0`). -/
def UnwStepM (P : WProg World) (mabi : MachEv.Abi) : Prop :=
  ∀ L j σs σt ev σt', L ∈ P.ulens → j < L → P.unw L j σs σt → (semM P mabi).tgtStep σt ev σt' →
    (j + 1 < L → (semM P mabi).erase ev = [] ∧ P.unw L (j + 1) σs σt' ∧ wdepth σt' ≤ wdepth σt) ∧
    (j + 1 = L → ∃ σs' evs,
      ((semM P mabi).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepth σt' < wdepth σt)) ∧
      ((ExitM P mabi σs' σt' ∧
          eraseInternalEvents (List.append (preOf P σs) ev) =
            eraseInternalEvents (List.append evs (preOf P σs'))) ∨
        (∃ L', σs' = σs ∧ (L' ∈ P.ulens ∧ P.unw L' 0 σs' σt') ∧
          eraseInternalEvents (List.append (preOf P σs) ev) =
            eraseInternalEvents (List.append evs (preOf P σs')))))

/-- **`UnwStep` on the run from `UnwStepM`**, when the run steps through a propagation code one
machine step at a time (`WRun.UnwPos`, beside the relation). `enter` (named premise, UNW-BOUNDARY): where the code's
last step returns into the next frame's code, that code's positions are the run's. `stay`: the stack relation is kept
where the machine is in a propagation code still (`UnwindStack.unw_stay`). -/
theorem unwStep_of_M (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hM : UnwStepM P mabi)
    (enter : ∀ L σs σs' L' (k : Nat), (∀ n, R.T.len = some n → k < n) → P.unw L (L - 1) σs (R.T.st k) →
      R.UnwPos L (L - 1) k → L' ∈ P.ulens → P.unw L' 0 σs' (R.T.st (k + 1)) → R.UnwPos L' 0 (k + 1))
    (stay : ∀ L j σs (k k' : Nat × Nat) (ev : List (semM P mabi).Ev), L ∈ P.ulens → j < L →
      P.unw L j σs (R.T.st k.1) → R.UnwPos L j k.1 → R.T.hop R.B R.E k ev k' → k'.1 = k.1 + 1 →
      UnwStacked P mabi R Stack σs k.1 → (∃ L' j', P.unw L' j' σs (R.T.st k'.1)) → UnwStacked P mabi R Stack σs k'.1) :
    UnwStep P mabi R Stack := by
  intro L j σs k ev k' hL hj hu hp hst hs
  have hs' : R.T.hop R.B R.E k ev k' := hs
  have hE := hp.1 hj
  have hB1 : (∀ n, R.T.len = some n → k.1 < n) → R.B (k.1 + 1) := fun hl => (hp.2 0 (by omega) hl).1
  unfold WTrace.hop at hs'
  rcases hs' with ⟨hlt, -⟩ | ⟨-, -, hlt, -, hnoB, hlen, hev⟩
  · omega
  have hk1 : k'.1 = k.1 + 1 := by
    by_contra hne
    exact hnoB (k.1 + 1) (by omega) (by omega) (hB1 (hlen k.1 hlt))
  have hstep := R.T.step k.1 (hlen k.1 hlt)
  have hev' : ev = R.T.ev k.1 := by
    rw [hev, hk1, show k.1 + 1 - k.1 = 1 by omega]
    simp only [WTrace.evs, List.append_nil]
    exact rfl
  obtain ⟨hmid, hlast⟩ := hM L j σs _ _ _ hL hj hu hstep
  rw [← hk1, ← hev'] at hmid hlast
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, c⟩ := hmid h
    exact ⟨a, ⟨b, by rw [hk1]; exact hp.next (hlen k.1 hlt), stay L j σs k k' ev hL hj hu hp hs hk1 hst ⟨_, _, b⟩⟩, c⟩
  · obtain ⟨σs', evs, hmv, hend⟩ := hlast h
    refine ⟨σs', evs, hmv.imp (srcPlus_W R) id, ?_⟩
    rcases hend with ⟨hx, heq⟩ | ⟨L', hσ, ⟨hL', hu'⟩, heq⟩
    · exact .inl ⟨hx, heq⟩
    · refine .inr (.inl ⟨L', ?_, heq⟩)
      show WContract P R Stack (wc (.unwind L')) σs' k'
      simp only [WContract, dec_wc]
      obtain rfl : j = L - 1 := by omega
      refine ⟨hL', hu', by rw [hk1]; exact enter L σs σs' L' k.1 (hlen k.1 hlt) hu hp hL' (by rw [← hk1]; exact hu'), ?_⟩
      rw [hσ] at hu' ⊢
      exact stay L (L - 1) σs k k' ev hL hj hu hp hs hk1 hst ⟨_, _, hu'⟩

/-- The choices `p0` made before `s`, then `π` from `s` on. -/
def splice (p0 : CPath) (s : Nat) (π : Nat → Nat) : Nat → Nat :=
  fun j => if j < s then p0.choice j else π (j - s)

theorem splice_push (p0 : CPath) (s : Nat) (π : Nat → Nat) (i b j : Nat) :
    splice p0 s (push π i b) j = push (splice p0 s π) (s + i) b j := by
  unfold splice push
  dsimp only
  by_cases h1 : j < s
  · rw [if_pos h1, if_neg (show ¬ j = s + i by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : j - s = i
    · rw [if_pos h2, if_pos (show j = s + i by omega)]
    · rw [if_neg h2, if_neg (show ¬ j = s + i by omega), if_neg h1]

theorem chOf_getD (p : CPath) {s j : Nat} (hj : j < s) : (chOf p s).getD j 0 = p.choice j := by
  simp [chOf, List.getD_eq_getElem?_getD, List.getElem?_range hj]

theorem shiftCh_splice (p0 : CPath) (s : Nat) (π : Nat → Nat) : shiftCh (chOf p0 s) π = splice p0 s π := by
  funext j
  unfold shiftCh splice
  rw [chOf_length]
  by_cases hj : j < s
  · rw [if_pos hj, if_pos hj, chOf_getD p0 hj]
  · rw [if_neg hj, if_neg hj]

/-- **The whole-program `Inv` at a piece start is the per-function `Inv`** at the spliced choices,
with the prophecies of the traversal `k0` and the piece's traversal from `kr`. -/
theorem whole_inv_iff (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) (g : Nat) (p0 : CPath)
    (s : Nat) (π : Nat → Nat) (m : Nat) (σs : State World) (k : Nat × Nat) :
    (wholeChecked P mabi R Stack).Inv (startOf g p0 s) π m σs k ↔
      ∃ k0 eC pin ks, R.Trav g p0.shape.startCut k0 (s + m) k ∧
        EmptyPos (P.X g) (P.W g) R.Cut p0.shape.startCut (splice p0 s π) (s + m) k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) p0.shape.startCut
          (splice p0 s π) (s + m) σs (R.T.st k.1) ∧
        Stacked P mabi R Stack eC ks σs k ∧
        LeftNone (P.X g) p0.shape.startCut (splice p0 s π) (s + m) ∧
        SafeFrom (FullSsa.step P.runtime P.code) σs := by
  show WInv P R Stack (startOf g p0 s) π m σs k ↔ _
  unfold startOf
  by_cases hs : s = 0
  · subst hs
    have hsp : splice p0 0 π = π := by funext j; simp [splice]
    simp only [↓reduceIte, WInv, dec_wc, hsp, Nat.zero_add]
  · simp only [if_neg hs, WInv, dec_wc, shiftCh_splice, chOf_length]

/-- The same at a `left` cut. -/
theorem left_inv_iff (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) (g : Nat) (p0 : CPath)
    (s : Nat) (b : Bool) (π : Nat → Nat) (m : Nat) (σs : State World) (k : Nat × Nat) :
    (wholeChecked P mabi R Stack).Inv (wc (.left g p0.shape.startCut (chOf p0 s) b)) π m σs k ↔
      ∃ k0 eC pin ks, R.Trav g p0.shape.startCut k0 (s + m) k ∧
        EmptyPos (P.X g) (P.W g) R.Cut p0.shape.startCut (splice p0 s π) (s + m) k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) p0.shape.startCut
          (splice p0 s π) (s + m) σs (R.T.st k.1) ∧
        Stacked P mabi R (StackL P mabi Stack) eC ks σs k ∧
        LeftAll (P.X g) p0.shape.startCut (splice p0 s π) (s + m) := by
  show WInv P R Stack _ π m σs k ↔ _
  simp only [WInv, dec_wc, shiftCh_splice, chOf_length]

theorem chOf_congr {p p0 : CPath} {s : Nat} (hch : ∀ j < s, p.choice j = p0.choice j) : chOf p s = chOf p0 s := by
  unfold chOf
  apply List.map_congr_left
  intro j hj
  exact hch j (List.mem_range.mp hj)

theorem startOf_congr {g : Nat} {p p0 : CPath} {s : Nat}
    (hc : p.shape.startCut = p0.shape.startCut) (hch : ∀ j < s, p.choice j = p0.choice j) :
    startOf g p s = startOf g p0 s := by
  have : chOf p s = chOf p0 s := chOf_congr hch
  unfold startOf
  rw [hc, this]

theorem starts_of (P : WProg World) {g : Nat} {p p0 : CPath} {s : Nat} (hs : s ∈ starts P g p0)
    (hk : s ≠ 0 → P.kind g p (s - 1) = P.kind g p0 (s - 1)) (hlen : s ≠ 0 → s - 1 < p.shape.len) :
    s ∈ starts P g p := by
  unfold starts at hs ⊢
  rcases List.mem_cons.mp hs with rfl | hs
  · exact List.mem_cons_self ..
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨-, hk0⟩ := List.mem_filter.mp hi
    have e := hk (by omega)
    have l := hlen (by omega)
    simp only [Nat.add_sub_cancel] at e l
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr l, ?_⟩, rfl⟩
    rw [e]; exact hk0

theorem le_nextEnd (P : WProg World) {g : Nat} {p : CPath} {s k : Nat} (hsk : s ≤ k)
    (hk : k < p.shape.len) (hplain : ∀ x, s ≤ x → x < k → P.kind g p x = .plain) :
    k ≤ nextEnd P g p s := by
  rcases nextEnd_spec P g p (s := s) (by omega) with ⟨a, b, c, -⟩ | ⟨a, -⟩
  · by_contra h
    exact c (hplain _ a (by omega))
  · omega

theorem plain_before (P : WProg World) {g : Nat} {p : CPath} {s k : Nat}
    (hke : k ≤ nextEnd P g p s) (hk : k < p.shape.len) :
    ∀ x, s ≤ x → x < k → P.kind g p x = .plain := by
  intro x h1 h2
  rcases nextEnd_spec P g p (s := s) (by omega) with ⟨-, -, -, d⟩ | ⟨-, d⟩
  · exact d x h1 (by omega)
  · exact d x h1 (by omega)

/-- From a plain stretch on, the piece ends where it does from its start. -/
theorem nextEnd_shift (P : WProg World) {g : Nat} {p : CPath} {s k : Nat} (hsk : s ≤ k) (hk : k < p.shape.len)
    (hplain : ∀ x, s ≤ x → x < k → P.kind g p x = .plain) : nextEnd P g p s = nextEnd P g p k := by
  rcases nextEnd_spec P g p (s := k) (by omega) with ⟨a, b, c, d⟩ | ⟨a, d⟩
  · have h := le_nextEnd P (g := g) (p := p) (s := s) (k := nextEnd P g p k) (by omega) b fun x h1 h2 => by
      by_cases hx : x < k
      · exact hplain x h1 hx
      · exact d x (by omega) h2
    exact (nextEnd_eq_iff P g p (by omega) h b).1 c
  · have h := le_nextEnd P (g := g) (p := p) (s := s) (k := p.shape.len - 1) (by omega) (by omega) fun x h1 h2 => by
      by_cases hx : x < k
      · exact hplain x h1 hx
      · exact d x (by omega) (by omega)
    rw [a]
    exact ((nextEnd_eq_iff P g p (by omega) h (by omega)).2 (d _ (by omega) (by omega))).mpr rfl

theorem mem_wpaths_of (P : WProg World) {g : Nat} (hg : g < P.nfun) {p : CPath}
    (hp : p ∈ P.paths g) {s : Nat} (hs : s ∈ starts P g p) {q : CPath}
    (hq : q ∈ piecesAt P g p s) : q ∈ apaths P :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg,
    List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨s, hs, hq⟩⟩⟩)

theorem mem_piecesAt_call (P : WProg World) {g : Nat} {p : CPath} {s h : Nat}
    (hk : P.kind g p (nextEnd P g p s) = .call ∨ P.kind g p (nextEnd P g p s) = .tail)
    (hh : h < P.nfun) :
    sub p s (nextEnd P g p s + 1 - s) (startOf g p s) (wc (.cut h (P.entry h))) h (some true) ∈
      piecesAt P g p s := by
  unfold piecesAt
  dsimp only
  rcases hk with hk | hk <;> rw [hk] <;> exact List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩

theorem mem_piecesAt_ret (P : WProg World) {g : Nat} {p : CPath} {s : Nat}
    (hk : P.kind g p (nextEnd P g p s) = .ret) {k : Option WCut}
    (hkm : k ∈ conts P) :
    sub p s (nextEnd P g p s + 1 - s) (startOf g p s) ((k.map wc).getD 0) (contCode k) (some true) ∈
      piecesAt P g p s := by
  unfold piecesAt
  dsimp only
  rw [hk]
  exact List.mem_map.mpr ⟨k, hkm, rfl⟩

theorem mem_piecesAt_raise (P : WProg World) {g : Nat} {p : CPath} {s L : Nat} (b : Bool)
    (hk : P.kind g p (nextEnd P g p s) = .raise) (hL : L ∈ P.ulens) :
    sub p s (nextEnd P g p s + 1 - s) (startOf g p s) (wc (.unwind L))
      (landCode (.unwind L) b) (some b) ∈ piecesAt P g p s := by
  unfold piecesAt
  dsimp only
  rw [hk]
  exact List.mem_flatMap.mpr ⟨L, hL, List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩⟩

theorem unwind_mem (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) {L : Nat}
    {σs : State World} {σt : Nat × Nat}
    (h : (wholeChecked P mabi R Stack).Contract (wc (.unwind L)) σs σt) : L ∈ P.ulens := by
  have h' : L ∈ P.ulens ∧ P.unw L 0 σs (R.T.st σt.1) ∧ R.UnwPos L 0 σt.1 ∧ UnwStacked P mabi R Stack σs σt.1 := by
    simpa [wholeChecked, WContract, dec_wc] using h
  exact h'.1

theorem erase_append_nil (l : Trace) :
    eraseInternalEvents (List.append l []) = eraseInternalEvents l := by
  rw [List.append_eq, List.append_nil]

theorem erase_append_silent (a b : Trace) (h : eraseInternalEvents b = []) :
    eraseInternalEvents (List.append a b) = eraseInternalEvents a := by
  rw [List.append_eq, BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, h, List.append_nil]

theorem oweW_mem_resumes (P : WProg World) {w : WCut} (hw : w ∈ resumes P) (σs : State World)
    (σt : Nat × Nat) : oweW P (some (wc w)) σs σt = [] := by
  obtain ⟨g, -, p, -, s, -, -, rfl⟩ := by simpa [resumes] using hw
  exact oweW_resume P _ _ _ σs σt

theorem oweW_mem_lands (P : WProg World) {w : WCut} (hw : w ∈ lands P) (σs : State World)
    (σt : Nat × Nat) : oweW P (some (wc w)) σs σt = [] := by
  rcases List.mem_append.mp hw with hw | hw
  · exact oweW_mem_resumes P hw σs σt
  · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hw
    exact oweW_cut P _ _ σs σt

theorem oweW_cases (P : WProg World) (c : Option Nat) (σs : State World)
    (σt : Nat × Nat) : oweW P c σs σt = [] ∨ oweW P c σs σt = preOf P σs ∨ oweW P c σs σt = oweL P σs := by
  cases c with
  | none => exact .inr (.inl rfl)
  | some n =>
    simp only [oweW]
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl rfl

/-- **The step obligation at a `left` index** (`StepObD` on a piece of a waiting source), from `StepL`. -/
theorem stepOb_left (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hL : StepL P mabi R Stack)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) →
      P.kind g p i = P.kind g q i)
    {n : Nat} {π : Nat → Nat} {i : Nat} {σs : State World} {σt σt' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hI : (wholeChecked P mabi R Stack).Inv n π i σs σt) {q0 : CPath} (hq0 : q0 ∈ leftPaths P)
    (hx : Extends q0 n π i) (hstep : (semW P mabi R).tgtStep σt ev σt') :
    ∃ p ∈ (wholeChecked P mabi R Stack).paths, Extends p n π i ∧ ∃ σs' evs,
      (if p.shape.src i then (semW P mabi R).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)
       else σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt) ∧
      (if i + 1 < p.shape.len then (wholeChecked P mabi R Stack).Inv n (push π i (p.choice i)) (i + 1) σs' σt' ∧
          CutDepth.OweStep (S := semW P mabi R) (oweW P) (some n) σs σt ev evs
            (.inPath n (push π i (p.choice i)) (i + 1)) σs' σt'
       else ((wholeChecked P mabi R Stack).Contract p.shape.endCut σs' σt' ∧
            CutDepth.OweStep (S := semW P mabi R) (oweW P) (some n) σs σt ev evs (.atCut p.shape.endCut) σs' σt') ∨
          ((wholeChecked P mabi R Stack).Exit σs' σt' ∧
            CutDepth.OweStep (S := semW P mabi R) (oweW P) (some n) σs σt ev evs .exit σs' σt')) := by
  obtain ⟨g, hg, p0, hp0, s, hs, hs0, hkr, b, k1, -, rfl⟩ := mem_leftPaths.mp hq0
  obtain ⟨hn, hi, hπ⟩ := hx
  obtain rfl : n = wc (.left g p0.shape.startCut (chOf p0 s) b) := hn.symm
  have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
  have hse : s ≤ nextEnd P g p0 s ∧ nextEnd P g p0 s < p0.shape.len := by
    rcases nextEnd_cases P g p0 (s := s) (by omega) with ⟨a, b, -⟩ | h <;> omega
  have hi' : i < nextEnd P g p0 s + 1 - s := hi
  obtain ⟨k0, eC, pin, ks, htr, hat, hIf, hks, hla⟩ := (left_inv_iff P mabi R Stack g p0 s b π i σs σt).mp hI
  have cl : ∀ (p : CPath) k j, j + 1 ≠ nextEnd P g p s + 1 - s → (lpath P g p s b k).choice j = p.choice (s + j) :=
    fun p k j hj => if_neg hj
  have p0π : ∀ j < s + i, p0.choice j = splice p0 s π j := by
    intro j hj
    unfold splice
    by_cases h1 : j < s
    · rw [if_pos h1]
    · rw [if_neg h1, ← hπ (j - s) (by omega), cl p0 _ (j - s) (by omega)]
      congr 1; omega
  obtain ⟨p, hp, ⟨hpc, hpk, hpπ⟩, hpr, hplain, hret⟩ :=
    hL g eC pin p0.shape.startCut (splice p0 s π) (s + i) σs σt ev σt' ks k0 hg htr hat hIf hla hks
      ⟨p0, hp0, rfl, by omega, p0π⟩ hstep
  have agree : ∀ j < s + i, p.choice j = p0.choice j := fun j hj => (hpπ j hj).trans (p0π j hj).symm
  have kinds : ∀ x ≤ s + i, P.kind g p x = P.kind g p0 x := fun x hx =>
    kindDet g p p0 x hp hp0 hpc (by omega) (by omega) (fun j hj => agree j (by omega))
  have hsp : s ∈ starts P g p := starts_of P hs (fun _ => kinds _ (by omega)) (fun _ => by omega)
  have hch : chOf p s = chOf p0 s := chOf_congr fun j hj => agree j (by omega)
  have p0plain := plain_before P (g := g) (p := p0) (s := s) (k := s + i) (by omega) (by omega)
  have pplain : ∀ x, s ≤ x → x < s + i → P.kind g p x = .plain :=
    fun x h1 h2 => (kinds x (by omega)).trans (p0plain x h1 h2)
  have hke : s + i ≤ nextEnd P g p s := le_nextEnd P (by omega) hpk pplain
  have hkr' : P.kind g p (nextEnd P g p s) = .ret := by
    rw [nextEnd_shift P (Nat.le_add_right s i) hpk pplain]; exact hpr
  have memL : ∀ k ∈ lconts P, lpath P g p s b k ∈ (wholeChecked P mabi R Stack).paths := fun k hk =>
    List.mem_append_right _ (List.mem_append_right _
      (mem_leftPaths.mpr ⟨g, hg, p, hp, s, hsp, hs0, hkr', b, k, hk, rfl⟩))
  have ext : ∀ k, Extends (lpath P g p s b k) (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i := fun k =>
    ⟨by show wc (.left g p.shape.startCut (chOf p s) b) = _; rw [hpc, hch],
      by show i < nextEnd P g p s + 1 - s; omega, fun j hj => by
        rw [cl p k j (by omega), hpπ (s + j) (by omega)]
        unfold splice
        rw [if_neg (by omega), Nat.add_sub_cancel_left]⟩
  by_cases hkp : P.kind g p (s + i) = .plain
  · obtain ⟨her, hd, hnc, hat', hla', eC', pin', hI', hks'⟩ := hplain hkp
    have hne : nextEnd P g p s ≠ s + i := fun h => by rw [h, hkp] at hkr'; cases hkr'
    have hlt : i + 1 < (lpath P g p s b none).shape.len := by show i + 1 < nextEnd P g p s + 1 - s; omega
    refine ⟨lpath P g p s b none, memL none (none_mem_lconts P), ext none, σs, [], ?_, ?_⟩
    · have hsrc : (lpath P g p s b none).shape.src i = false :=
        decide_eq_false (by show ¬ i + 1 = nextEnd P g p s + 1 - s; omega)
      rw [if_neg (by simp [hsrc])]
      exact ⟨rfl, rfl, hd⟩
    · rw [if_pos hlt, cl p none i (by omega)]
      have hf : splice p0 s (push π i (p.choice (s + i))) = push (splice p0 s π) (s + i) (p.choice (s + i)) := by
        funext j; rw [splice_push]
      refine ⟨(left_inv_iff P mabi R Stack g p0 s b _ (i + 1) σs σt').mpr ⟨k0, eC', pin', ks, ?_, ?_, ?_, hks', ?_⟩, ?_⟩
      · rw [show s + (i + 1) = s + i + 1 by omega]
        exact ⟨.hop htr.1 hstep hnc.1 hnc.2.1, htr.2.1, hnc.2.2⟩
      · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hat'
      · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hI'
      · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hla'
      · change (semW P mabi R).erase (List.append (oweW P (some (wc (.left _ _ _ _))) σs σt) ev) =
          (semW P mabi R).erase (List.append [] (oweW P (some (wc (.left _ _ _ _))) σs σt'))
        rw [oweW_left, oweW_left]
        exact erase_append_silent _ _ her
  · have he : nextEnd P g p s = s + i := (nextEnd_eq_iff P g p (Nat.le_add_right s i) hke hpk).1 hkp
    obtain ⟨σs', evs, hmv, hend⟩ := hret (he ▸ hkr')
    have hsrc : ∀ k, (lpath P g p s b k).shape.src i = true := fun k =>
      decide_eq_true (by show i + 1 = nextEnd P g p s + 1 - s; omega)
    have nl : ∀ k, ¬ i + 1 < (lpath P g p s b k).shape.len := fun k => by
      show ¬ i + 1 < nextEnd P g p s + 1 - s; omega
    rcases hend with ⟨hx, heq⟩ | ⟨w, hw, hC, heq⟩
    · refine ⟨lpath P g p s b none, memL none (none_mem_lconts P), ext none, σs', evs, ?_, ?_⟩
      · rw [if_pos (hsrc none)]; exact hmv
      · rw [if_neg (nl none)]
        refine .inr ⟨hx, ?_⟩
        change (semW P mabi R).erase (List.append (oweW P (some (wc (.left _ _ _ _))) σs σt) ev) =
          (semW P mabi R).erase (List.append evs (preOf P σs'))
        rw [oweW_left]; exact heq
    · refine ⟨lpath P g p s b (some w), memL _ (lands_mem_lconts hw), ext _, σs', evs, ?_, ?_⟩
      · rw [if_pos (hsrc _)]; exact hmv
      · rw [if_neg (nl _)]
        refine .inl ⟨hC, ?_⟩
        change (semW P mabi R).erase (List.append (oweW P (some (wc (.left _ _ _ _))) σs σt) ev) =
          (semW P mabi R).erase (List.append evs (oweW P (some (wc w)) σs' σt'))
        rw [oweW_left, oweW_mem_lands P hw σs' σt']
        exact heq.trans (erase_append_nil _).symm

/-- **The step obligation on the whole-program instance** from the per-function step by kind
(`StepW`) and the paths' shape premises. -/
theorem stepOb_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hW : StepW P mabi R Stack) (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack) (hne : ∃ L, L ∈ P.ulens)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) →
      P.kind g p i = P.kind g q i) :
    CutDepth.StepObD (wholeChecked P mabi R Stack) (wdepthT R) (oweW P) := by
  intro n π i σs σt ev σt' hI hex hstep
  -- the piece the index is on
  obtain ⟨q0, hq0, hq0c, hq0i, hq0π⟩ := hex
  rcases List.mem_append.mp hq0 with hq0 | hq0
  rotate_left
  rcases List.mem_append.mp hq0 with hq0 | hq0
  swap
  · -- the source waits at a tail BIF
    exact stepOb_left P mabi R Stack hL len lastNoCall kindDet hI hq0 ⟨hq0c, hq0i, hq0π⟩ hstep
  · -- a frame's propagation code
    obtain ⟨L, hL', hq0⟩ := List.mem_flatMap.mp hq0
    obtain ⟨k0, -, rfl⟩ := List.mem_map.mp hq0
    have hn : n = wc (.unwind L) := hq0c.symm
    subst hn
    have hu : P.unw L i σs (R.T.st σt.1) ∧ R.UnwPos L i σt.1 ∧ UnwStacked P mabi R Stack σs σt.1 := by
      simpa [wholeChecked, WInv, dec_wc] using hI
    have hil : i < L := hq0i
    have hπ0 : ∀ j < i, π j = 0 := fun j hj => by
      have := hq0π j hj
      have hc : (upath L k0).choice j = (if j + 1 = L then contCode k0 else 0) := rfl
      rw [hc, if_neg (by omega)] at this
      exact this.symm
    obtain ⟨hmid, hlast⟩ := hU L i σs σt ev σt' hL' hil hu.1 hu.2.1 hu.2.2 hstep
    have ext : ∀ k, Extends (upath L k) (wc (.unwind L)) π i := fun k =>
      ⟨rfl, hil, fun j hj => by
        show (if j + 1 = L then contCode k else 0) = π j
        rw [if_neg (by omega), hπ0 j hj]⟩
    have memU : ∀ k, k ∈ conts P → upath L k ∈ (wholeChecked P mabi R Stack).paths := fun k hk =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨L, hL', List.mem_map_of_mem hk⟩))
    by_cases hlt : i + 1 < L
    · obtain ⟨he, hu', hd⟩ := hmid hlt
      refine ⟨upath L none, memU none (List.mem_cons_self ..), ext none, σs, [], ?_, ?_⟩
      · have hs : (upath L none).shape.src i = false := by
          show decide (i + 1 = L) = false
          simp; omega
        rw [if_neg (by simp [hs])]
        exact ⟨rfl, rfl, hd⟩
      · rw [if_pos (show i + 1 < (upath L none).shape.len from hlt)]
        refine ⟨by simpa [wholeChecked, WInv, dec_wc] using hu', ?_⟩
        change (semW P mabi R).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
          (semW P mabi R).erase (List.append [] (oweW P (some (wc (.unwind L))) σs σt'))
        rw [oweW_unwind P L σs σt, oweW_unwind P L σs σt']
        exact erase_append_silent _ _ he
    · have hlast' : i + 1 = L := by omega
      obtain ⟨σs', evs, hmv, hend⟩ := hlast hlast'
      have hsrc : ∀ k, (upath L k).shape.src i = true := fun k => by
        show decide (i + 1 = L) = true
        simp [hlast']
      have nl : ∀ k, ¬ i + 1 < (upath L k).shape.len := fun k => by
        show ¬ i + 1 < L; omega
      rcases hend with ⟨hx, heq⟩ | ⟨L', hC, heq⟩ | ⟨w, hw, hC, heq⟩
      · refine ⟨upath L none, memU none (List.mem_cons_self ..), ext none, σs', evs, ?_, ?_⟩
        · rw [if_pos (hsrc none)]; exact hmv
        · rw [if_neg (nl none)]
          refine .inr ⟨hx, ?_⟩
          change (semW P mabi R).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
            (semW P mabi R).erase (List.append evs (preOf P σs'))
          rw [oweW_unwind P L σs σt]; exact heq
      · have hLn := unwind_mem P mabi R Stack hC
        refine ⟨upath L (some (.unwind L')), memU _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem hLn))), ext _, σs', evs, ?_, ?_⟩
        · rw [if_pos (hsrc _)]; exact hmv
        · rw [if_neg (nl _)]
          refine .inl ⟨by simpa [upath] using hC, ?_⟩
          change (semW P mabi R).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
            (semW P mabi R).erase (List.append evs (oweW P (some (wc (.unwind L'))) σs' σt'))
          rw [oweW_unwind P L σs σt, oweW_unwind P L' σs' σt']; exact heq
      · refine ⟨upath L (some w), memU _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map_of_mem hw))), ext _, σs', evs, ?_, ?_⟩
        · rw [if_pos (hsrc _)]; exact hmv
        · rw [if_neg (nl _)]
          refine .inl ⟨hC, ?_⟩
          change (semW P mabi R).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
            (semW P mabi R).erase (List.append evs (oweW P (some (wc w)) σs' σt'))
          rw [oweW_unwind P L σs σt, oweW_mem_resumes P hw σs' σt']
          exact heq.trans (erase_append_nil _).symm
  obtain ⟨g, hg, hq0⟩ := List.mem_flatMap.mp hq0
  obtain ⟨p0, hp0, hq0⟩ := List.mem_flatMap.mp hq0
  obtain ⟨s, hs, hq0⟩ := List.mem_flatMap.mp hq0
  have hg := List.mem_range.mp hg
  have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
  obtain ⟨ql0, qse0, qel0, qst0, -, qch0⟩ := piece_spec P hq0 slt
  have hn : n = startOf g p0 s := hq0c.symm.trans qst0
  subst hn
  -- nothing is owed at a cut or a resume point
  have ow0 : ∀ (x' : Idx) (σs' : State World) (evs : Trace),
      oweW P (CutDepth.cutOf x') σs' σt' = [] → (semW P mabi R).erase evs = (semW P mabi R).erase ev →
      CutDepth.OweStep (S := semW P mabi R) (oweW P) (some (startOf g p0 s)) σs σt ev evs x' σs'
        σt' := by
    intro x' σs' evs h1 h2
    change (semW P mabi R).erase (List.append (oweW P (some (startOf g p0 s)) σs σt) ev) =
      (semW P mabi R).erase (List.append evs (oweW P (CutDepth.cutOf x') σs' σt'))
    rw [oweW_startOf P g p0 s σs σt, h1]
    exact h2.symm.trans (erase_append_nil _).symm
  have owX : ∀ {owed : Trace} (x' : Idx) (σs' : State World) (evs : Trace),
      oweW P (CutDepth.cutOf x') σs' σt' = owed →
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs owed) →
      CutDepth.OweStep (S := semW P mabi R) (oweW P) (some (startOf g p0 s)) σs σt ev evs x' σs'
        σt' := by
    intro owed x' σs' evs h1 h2
    change (semW P mabi R).erase (List.append (oweW P (some (startOf g p0 s)) σs σt) ev) =
      (semW P mabi R).erase (List.append evs (oweW P (CutDepth.cutOf x') σs' σt'))
    rw [oweW_startOf P g p0 s σs σt, h1]
    exact h2
  -- the per-function index
  obtain ⟨k0, eC, pin, ks, htr, hat, hIf, hks, hno, hsafe⟩ :=
    (whole_inv_iff P mabi R Stack g p0 s π i σs σt).mp hI
  have p0π : ∀ j < s + i, p0.choice j = splice p0 s π j := by
    intro j hj
    unfold splice
    by_cases h1 : j < s
    · rw [if_pos h1]
    · rw [if_neg h1, ← hq0π (j - s) (by omega), qch0 (j - s) (by omega)]
      congr 1; omega
  have hexf : ∃ p ∈ P.paths g, Extends p p0.shape.startCut (splice p0 s π) (s + i) :=
    ⟨p0, hp0, rfl, by omega, p0π⟩
  obtain ⟨p, hp, ⟨hpc, hpk, hpπ⟩, hplain, hcall, hret, hraise, hrt⟩ :=
    hW g eC pin p0.shape.startCut (splice p0 s π) (s + i) σs σt ev σt' ks k0 hg htr hat hIf hno hks hsafe hexf
      hstep
  -- `p` agrees with `p0` before `s + i`, so on the kinds through `s + i`
  have agree : ∀ j < s + i, p.choice j = p0.choice j := fun j hj => (hpπ j hj).trans (p0π j hj).symm
  have kinds : ∀ x ≤ s + i, P.kind g p x = P.kind g p0 x := fun x hx =>
    kindDet g p p0 x hp hp0 hpc (by omega) (by omega) (fun j hj => agree j (by omega))
  have hsp : s ∈ starts P g p := starts_of P hs (fun _ => kinds _ (by omega)) (fun _ => by omega)
  have hst : startOf g p s = startOf g p0 s := startOf_congr hpc (fun j hj => agree j (by omega))
  have p0plain := plain_before P (g := g) (p := p0) (s := s) (k := s + i) (by omega) (by omega)
  have hke : s + i ≤ nextEnd P g p s :=
    le_nextEnd P (by omega) hpk (fun x h1 h2 => (kinds x (by omega)).trans (p0plain x h1 h2))
  have hk := hpk
  have endp := nextEnd_eq_iff P g p (Nat.le_add_right s i) hke hk
  -- the next index of the whole program from the per-function one
  have nextInv : ∀ σs' b eC' pin', b = p.choice (s + i) →
      Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) p0.shape.startCut
        (push (splice p0 s π) (s + i) (p.choice (s + i))) (s + i + 1) σs' (R.T.st σt'.1) →
      Stacked P mabi R Stack eC' ks σs' σt' →
      (¬ R.Cut σt' ∧ (R.T.st σt'.1).frames.length = (R.T.st σt.1).frames.length ∧ ¬ R.U σt'.1) →
      EmptyPos (P.X g) (P.W g) R.Cut p0.shape.startCut
        (push (splice p0 s π) (s + i) (p.choice (s + i))) (s + i + 1) σt' →
      LeftNone (P.X g) p0.shape.startCut (push (splice p0 s π) (s + i) (p.choice (s + i))) (s + i + 1) →
      SafeFrom (FullSsa.step P.runtime P.code) σs' →
      (wholeChecked P mabi R Stack).Inv (startOf g p0 s) (push π i b) (i + 1) σs' σt' := by
    intro σs' b eC' pin' hb hI' hks' hnc hat' hno' hsafe'
    have hf : splice p0 s (push π i b) = push (splice p0 s π) (s + i) (p.choice (s + i)) := by
      funext j; rw [splice_push, hb]
    refine (whole_inv_iff P mabi R Stack g p0 s _ (i + 1) σs' σt').mpr
      ⟨k0, eC', pin', ks, by
        rw [show s + (i + 1) = s + i + 1 by omega]
        exact ⟨.hop htr.1 hstep hnc.1 hnc.2.1, htr.2.1, hnc.2.2⟩,
        ?_, ?_, hks', ?_, hsafe'⟩
    · rw [hf, show s + (i + 1) = s + i + 1 by omega]
      exact hat'
    · rw [hf, show s + (i + 1) = s + i + 1 by omega]
      exact hI'
    · rw [hf, show s + (i + 1) = s + i + 1 by omega]
      exact hno'
  have slp : s < p.shape.len := by omega
  by_cases hkp : P.kind g p (s + i) = .plain
  · -- a plain step: the per-function step
    obtain ⟨σs', evs, her, hmv, hnx⟩ := hplain hkp
    obtain ⟨q, hq⟩ := piecesAt_nonempty P hne hg p s
    obtain ⟨ql, qse, qel, qst, ⟨qov, qsrc, qplain, -, -, -, -⟩, qch⟩ := piece_spec P hq slp
    have hil : i < q.shape.len := by omega
    have hqi : q.choice i = p.choice (s + i) := by
      by_cases hl : i + 1 = q.shape.len
      · have he : nextEnd P g p s = s + i := by omega
        have := (qplain (by rw [he]; exact hkp)).2.1
        rw [show q.shape.len - 1 = i by omega, he] at this
        exact this
      · exact qch i hl
    refine ⟨q, mem_wpaths_of P hg hp hsp hq, ⟨qst.trans hst, hil, fun j hj => ?_⟩, σs', evs,
      ?_, ?_⟩
    · rw [qch j (by omega), hpπ (s + j) (by omega)]
      unfold splice
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · have sq : q.shape.src i = p.shape.src (s + i) := by
        rw [qsrc i]
        by_cases hl : i + 1 = q.shape.len
        · rw [if_pos hl, (qplain (by rw [show nextEnd P g p s = s + i by omega]; exact hkp)).1]; rfl
        · rw [if_neg hl]
      rw [sq]
      by_cases hb : p.shape.src (s + i) = true
      · rw [if_pos hb] at hmv ⊢; exact Or.inl hmv
      · rw [if_neg hb] at hmv ⊢; exact hmv
    · have hsafe' : SafeFrom (FullSsa.step P.runtime P.code) σs' := by
        by_cases hb : p.shape.src (s + i) = true
        · rw [if_pos hb] at hmv; exact safeFrom_of_srcPlus hsafe hmv
        · rw [if_neg hb] at hmv; rw [hmv.1]; exact hsafe
      by_cases hlt : i + 1 < q.shape.len
      · rw [if_pos hlt]
        have hk1 : s + i + 1 < p.shape.len := by omega
        rw [if_pos hk1] at hnx
        obtain ⟨hnc, hat', hno', eC', pin', hI', hks'⟩ := hnx
        exact ⟨nextInv σs' _ eC' pin' hqi hI' hks' hnc hat' hno' hsafe', ow0 _ σs' evs (oweW_startOf P _ _ _ _ _) her⟩
      · rw [if_neg hlt]
        have he : nextEnd P g p s = s + i := by omega
        have hlast : s + i = p.shape.len - 1 := (endp.2 hkp).mp he
        rw [if_neg (by omega)] at hnx
        obtain ⟨hcut, eC', pin', hC, hks'⟩ := hnx
        left
        rw [(qplain (by rw [he]; exact hkp)).2.2]
        refine ⟨?_, ow0 _ σs' evs (oweW_cut P _ _ _ _) her⟩
        show WContract P R Stack (wc (.cut g p.shape.endCut)) σs' σt'
        simp only [WContract, dec_wc]
        exact ⟨hg, hcut, eC', pin', ks, hC, hks', hsafe'⟩
  · -- a call / tail / return step ends the piece
    have he : nextEnd P g p s = s + i := endp.1 hkp
    have ext : ∀ (stop last : Nat) (ov : Option Bool),
        Extends (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last ov)
          (startOf g p0 s) π i :=
      fun stop last ov => ⟨hst, by rw [sub_len]; omega, fun j hj => by
        rw [sub_choice _ _ _ _ _ _ (by omega), hpπ (s + j) (by omega)]
        unfold splice
        rw [if_neg (by omega), Nat.add_sub_cancel_left]⟩
    have move : ∀ (stop last : Nat) (σs' : State World) evs,
        ((semW P mabi R).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)) →
        (if (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some true)).shape.src i then
          (semW P mabi R).SrcPlus σs evs σs' ∨
            (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)
         else σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt) := by
      intro stop last σs' evs h
      have hsrc : (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some true)).shape.src i =
          true := by
        rw [sub_src]; simp [show i + 1 = nextEnd P g p s + 1 - s by omega]
      rw [if_pos hsrc]
      exact h
    have notnext : ∀ (stop last : Nat) (ov : Option Bool),
        ¬ i + 1 < (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last ov).shape.len := by
      intro stop last ov
      rw [sub_len]
      omega
    -- a last step where the source moves (`b`) or not
    have moveB : ∀ (stop last : Nat) (b : Bool) (σs' : State World) evs,
        ((b = true ∧ (semW P mabi R).SrcPlus σs evs σs') ∨
          (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt)) →
        (if (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some b)).shape.src i then
          (semW P mabi R).SrcPlus σs evs σs' ∨
            (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)
         else σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt) := by
      intro stop last b σs' evs h
      have hs : (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some b)).shape.src i = b := by
        rw [sub_src]; simp [show i + 1 = nextEnd P g p s + 1 - s by omega]
      rw [hs]
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [if_pos rfl]; exact .inl h
      · rw [if_neg (by decide)]; exact h
    cases hkk : P.kind g p (s + i) with
    | plain => exact absurd hkk hkp
    | call =>
      obtain ⟨h, σs', evs, hh, her, hplus, hC⟩ := hcall (.inl hkk)
      have hk' : P.kind g p (nextEnd P g p s) = .call ∨ P.kind g p (nextEnd P g p s) = .tail :=
        .inl (by rw [he]; exact hkk)
      refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_call P hk' hh), ext _ _ _, σs', evs,
        move _ _ _ _ (.inl hplus), ?_⟩
      rw [if_neg (notnext _ _ _)]
      exact .inl ⟨hC, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩
    | tail =>
      obtain ⟨h, σs', evs, hh, her, hplus, hC⟩ := hcall (.inr hkk)
      have hk' : P.kind g p (nextEnd P g p s) = .call ∨ P.kind g p (nextEnd P g p s) = .tail :=
        .inr (by rw [he]; exact hkk)
      refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_call P hk' hh), ext _ _ _, σs', evs,
        move _ _ _ _ (.inl hplus), ?_⟩
      rw [if_neg (notnext _ _ _)]
      exact .inl ⟨hC, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩
    | ret =>
      obtain ⟨σs', evs, hmv, hx⟩ := hret hkk
      have hk' : P.kind g p (nextEnd P g p s) = .ret := by rw [he]; exact hkk
      rcases hx with ⟨hx, heq⟩ | ⟨L, hC, heq⟩ | ⟨w, hw, hC, heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
          (mem_piecesAt_ret P hk' (k := none) (List.mem_cons_self ..)),
          ext _ _ _, σs', evs, move _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inr ⟨hx, owX .exit σs' evs rfl heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
          (mem_piecesAt_ret P hk' (k := some (.unwind L)) (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map_of_mem (unwind_mem P mabi R Stack hC))))),
          ext _ _ _, σs', evs, move _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub] using hC,
          owX _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
          (mem_piecesAt_ret P hk' (k := some w)
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hw)))),
          ext _ _ _, σs', evs, move _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        have h1 : oweW P (some (wc w)) σs' σt' = [] := oweW_mem_resumes P hw σs' σt'
        exact .inl ⟨hC, ow0 _ σs' evs (by simpa [CutDepth.cutOf, sub] using h1) heq⟩
    | raise =>
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ := hraise hkk
      have hL := unwind_mem P mabi R Stack hC
      have hk' : P.kind g p (nextEnd P g p s) = .raise := by rw [he]; exact hkk
      refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_raise P b hk' hL), ext _ _ _, σs', evs,
        moveB _ _ _ _ _ hmv, ?_⟩
      rw [if_neg (notnext _ _ _)]
      exact .inl ⟨by simpa [sub] using hC, owX _ σs' evs (oweW_unwind P L σs' σt') heq⟩
    | rtcall =>
      have hk' : P.kind g p (nextEnd P g p s) = .rtcall := by rw [he]; exact hkk
      have hpieces : piecesAt P g p s =
          sub p s (nextEnd P g p s + 1 - s) (startOf g p s)
            (wc (.resume g p.shape.startCut (chOf p (nextEnd P g p s + 1))))
            (landCode (.resume g p.shape.startCut (chOf p (nextEnd P g p s + 1))) true)
            (some true) ::
          ((P.ulens.flatMap fun L => [true, false].map fun b =>
            sub p s (nextEnd P g p s + 1 - s) (startOf g p s) (wc (.unwind L)) (landCode (.unwind L) b) (some b)) ++
          ([true, false].map (fun b => sub p s (nextEnd P g p s + 1 - s) (startOf g p s)
            (wc (.left g p.shape.startCut (chOf p (nextEnd P g p s + 1)) b))
            (landCode (.left g p.shape.startCut (chOf p (nextEnd P g p s + 1)) b) b) (some b)) ++
          (List.range P.nfun).map fun h => sub p s (nextEnd P g p s + 1 - s) (startOf g p s)
            (wc (.cut h (P.entry h))) (landCode (.cut h (P.entry h)) true) (some true))) := by
        unfold piecesAt; dsimp only; rw [hk']
      have hc : p.shape.startCut = p0.shape.startCut := hpc
      rcases hrt hkk with ⟨σs', evs, her, hplus, hC⟩ | ⟨b, σs', evs, hmv, heq, L, hC⟩ |
        ⟨b, σs', evs, hmv, heq, hC⟩ | ⟨h, σs', evs, hh, her, hplus, hC⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp (by rw [hpieces]; exact List.mem_cons_self ..),
          ext _ _ _, σs', evs, move _ _ _ _ (.inl hplus), ?_⟩
        rw [if_neg (notnext _ _ _)]
        refine .inl ⟨?_, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩
        simpa [sub, he, hc] using hC
      · have hL := unwind_mem P mabi R Stack hC
        refine ⟨_, mem_wpaths_of P hg hp hsp
            (by rw [hpieces]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨L, hL, List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩⟩))),
          ext _ _ _, σs', evs, moveB _ _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub] using hC, owX _ σs' evs (oweW_unwind P L σs' σt') heq⟩
      · -- a tail BIF: the source waits at its row
        refine ⟨_, mem_wpaths_of P hg hp hsp
            (by rw [hpieces]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
              (List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩)))),
          ext _ _ _, σs', evs, moveB _ _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub, he, hc] using hC, owX _ σs' evs (oweW_left P _ _ _ _ _ _) heq⟩
      · -- a dynamic apply in its export
        refine ⟨_, mem_wpaths_of P hg hp hsp
            (by rw [hpieces]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩)))),
          ext _ _ _, σs', evs, move _ _ _ _ (.inl hplus), ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub] using hC, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩

/-! ## The exits and the assembly -/

/-- The ends of the related states other than an exit (a piece's index, a contract): the
running-state ends (`MachEv.Ends.exited` at a runtime call whose row may exit). Named premise of
`endsOb_whole` (CUT-P-ENDS). -/
def EndsAtRunningW (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) : Prop :=
  ∀ x σs k output final, RelI (wholeChecked P mabi R Stack) x σs k → x ≠ .exit →
    MachEv.Ends P.arch mabi P.prog P.tbl (R.T.st k.1) output final →
    ∃ k' before σs' last, RelSeg (stepEdge (low P.runtime P.code)) σs k' before σs' ∧
      EndsUpTo (stepEnds (low P.runtime P.code)) σs' last final ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents (before ++ last) =
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (oweW P (CutDepth.cutOf x) σs k ++ output)

/-- **`ends` with what is owed, on the run** (`CutExitGlue.EndsObT` with `oweW`, read through `semW`): the ends of the machine state `R.T.st k.1` of a related state
are matched. -/
def EndsObW (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (C : Checked (semW P mabi R)) : Prop :=
  ∀ x σs k output final, RelI C x σs k →
    MachEv.Ends P.arch mabi P.prog P.tbl (R.T.st k.1) output final →
    ∃ k' before σs' last, RelSeg (stepEdge (low P.runtime P.code)) σs k' before σs' ∧
      EndsUpTo (stepEnds (low P.runtime P.code)) σs' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (oweW P (CutDepth.cutOf x) σs k ++ output)

/-- **What is owed is emitted, on the run**. -/
def RealizeObW (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (C : Checked (semW P mabi R)) : Prop :=
  ∀ x σs k, RelI C x σs k → oweW P (CutDepth.cutOf x) σs k ≠ [] →
    Realized (stepEdge (low P.runtime P.code)) (EndsUpTo (stepEnds (low P.runtime P.code))) σs
      (oweW P (CutDepth.cutOf x) σs k)

/-- **`ends` on the whole-program instance**: at the exit index the ends are the exit relation's
own; elsewhere `EndsAtRunningW`. -/
theorem endsOb_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (h : EndsAtRunningW P mabi R Stack) :
    EndsObW P mabi R (wholeChecked P mabi R Stack) := by
  intro x σs k output final hx he
  by_cases hxe : x = .exit
  · subst hxe
    exact hx.2.2 output final he
  · exact h x σs k output final hx hxe he

/-- **What is owed is emitted** on the whole-program instance: it is `preOf`, a prefix of the
source's last step's events (`realized_preOf`), or `oweL`, its next step's at a tail BIF (`realized_oweL`). -/
theorem realizeOb_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop) :
    RealizeObW P mabi R (wholeChecked P mabi R Stack) := by
  intro x σs k _ hne
  rcases oweW_cases P (CutDepth.cutOf x) σs k with h | h | h
  · exact absurd h hne
  · rw [h] at hne ⊢
    exact realized_preOf P σs hne
  · rw [h] at hne ⊢
    exact realized_oweL P σs hne

/-- **The cut hop's premises on the run** : the
obligations with the target depth (`ObligationsD`), the ends and what is owed. The boot, the dead states, the guard
and the passage from the runs to the hop are `CutWholeRuns` and `Top/CutSelHop.lean` (COMPOSE-CUT-TRACE). -/
structure WholeObligations (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (C : Checked (semW P mabi R)) : Prop where
  obl : CutDepth.ObligationsD C (wdepthT R) (oweW P)
  ends : EndsObW P mabi R C
  realize : RealizeObW P mabi R C

/-- **The whole-program obligations on the run**: rank, determined, start, step, exit_final and
ends from the per-function premises and the named whole-program ones. -/
theorem cutPremises_whole (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j < i, p.choice j = q.choice j) → P.kind g p i = P.kind g q i)
    (desc : ∀ g p, g < P.nfun → p ∈ P.paths g → (∀ j, j < p.shape.len → p.shape.src j = false) →
      CutPathsOf.cutRankOf (P.X g) p.shape.endCut < CutPathsOf.cutRankOf (P.X g) p.shape.startCut)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut))
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    (hW : StepW P mabi R Stack) (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hends : EndsAtRunningW P mabi R Stack) :
    WholeObligations P mabi R (wholeChecked P mabi R Stack) :=
  ⟨⟨rankOb_whole P mabi R Stack len lastNoCall desc ulens,
    startOb_whole P mabi R Stack len lastNoCall hCB hstart hleave ulens hne,
    determinedOb_whole P mabi R Stack len lastNoCall kindDet det,
    stepOb_whole P mabi R Stack hW hL hU hne len lastNoCall kindDet,
    exitFinal_whole P mabi R Stack⟩,
   endsOb_whole P mabi R Stack hends, realizeOb_whole P mabi R Stack⟩

/-! ## The stack, frame by frame -/

/-- The source after the callee returned `vs` into `k`'s continuation, with `rest` below it
(`FullMachine.returnValues`). -/
def SrcBack (k : Kont World) (rest : List Continuation) (vs : List FullVal) (σs' : State World) : Prop :=
  ∃ regs, k.cont.frame.regs.writeMany (k.cont.workerDsts.getD [k.cont.dst]) vs = some regs ∧
    σs'.frame = { k.cont.frame with regs } ∧ σs'.stack = rest

/-- The machine back at the op after `k`'s call, as the compiled callee's return
(`Callee.exit_callBack`) leaves it: `BackAt`, the summary row's `CallBack` and `StackLim`. -/
def TgtBack (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (k : Kont World)
    (σt' : MachEv.State World) : Prop :=
  CallContract.BackAt k.call σt' ∧ CallContract.CallBack P.arch mabi P.prog row k.call σt' ∧
    CallContract.StackLim mabi k.call σt'

/-- **The types of `k`'s call results** in its function: at most one (the checker reads a call row of at most one
destination, `instr_sym_ext`), of any lane (a worker returns an unboxed value). -/
def ResTys (P : WProg World) (k : Kont World) (ts : List BeamcCore.Opt.ssa.ValType) : Prop :=
  ∃ ds : List BeamcCore.Opt.ssa.ValId, ds.length ≤ 1 ∧
    k.cont.workerDsts.getD [k.cont.dst] = ds.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot (P.X k.g).entry) ∧
    List.Forall₂ (BeamcProofs.SsaSym.TyIs (P.X k.g).f) ds ts

/-- **The word of a return** represents the values returned, each in its type's lane: one word, for at most one
value (`ResTys`). -/
def RetRepr (h : HeapView) (w : BitVec 64) (ts : List BeamcCore.Opt.ssa.ValType) (vs : List FullVal) : Prop :=
  List.Forall₂ (fun t v => LaneRepr h t w v) ts vs

/-- **The running function returns what its caller expects**, all the way down: its result types are those of the
innermost pending call, and the run's outermost function returns one term (`returnValues` with an empty stack). A tail
call keeps it (`SsaSym.TermTyped`). -/
def RetChain (P : WProg World) : List (Kont World) → Nat → Prop
  | [], g => (P.X g).f.ret_types.val = [.Term]
  | k :: ks, g => ResTys P k (P.X g).f.ret_types.val ∧ RetChain P ks k.call.func

/-- **The exception-return arm of `ResumeOk`** (`ResumeExc.ResumeExcOk`): if `k`'s pending call
carries a handler `xh` and the callee unwinds into it with exception `e` (trace erased,
`THE_NON_VALUE` in the return register, `MachEv.ExcOf` pending at the caller's resume state), then
the caller's `CutWalk.Inv` holds at `⟨RaiseFrom.landed k.cont xh e, rest, pr⟩` and `R.T.st kr`. -/
def ResumeExcArm (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow)
    (k : Kont World) : Prop :=
  ∀ xh, k.cont.callHandler = some xh →
  ∀ kr, R.Returns k.kc kr → R.Trav k.g k.c k.k0 k.ch.length (kr, 0) →
  ∀ rest e pr,
    TgtBack P mabi row k (R.T.st kr) →
    SafeFrom (FullSsa.step P.runtime P.code) ⟨RaiseFrom.landed k.cont xh e, rest, pr⟩ →
    (R.T.st kr).m.pc = k.call.m.pc + 1 →
    (R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue →
    MachEv.ExcOf P.arch mabi P.prog (R.T.st kr) e →
    e.stacktrace = .nil →
    Inv (P.X k.g) (Callee.homeCsr P.arch P.prog (R.T.st kr)) k.pin (P.cm k.g k.k0)
      (P.ma k.g k.k0) (P.pw k.g k.k0) (P.W k.g) k.c (shiftCh k.ch (fun _ => 0)) k.ch.length
      ⟨RaiseFrom.landed k.cont xh e, rest, pr⟩ (R.T.st kr)

/-- **What a pending activation promises for its return**: the target's return is in the cut's
resumes, the caller has waited at no tail BIF (`LeftNone`), its entry words sit at their homes at
the call, and when both sides return the caller's `Inv` holds at `|ch|`. The 5th conjunct
(`ResumeExcArm`) covers the exception-return arm when `k.cont.callHandler = some xh` (vacuous
when `callHandler = none`). -/
def ResumeOk (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow) (k : Kont World) : Prop :=
  WCut.resume k.g k.c k.ch ∈ resumes P ∧ LeftNone (P.X k.g) k.c (shiftCh k.ch (fun _ => 0)) k.ch.length ∧
  (∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog k.call r = k.entryCsr r) ∧
  (∀ kr, R.Returns k.kc kr → R.Trav k.g k.c k.k0 k.ch.length (kr, 0) →
  ∀ rest ts vs σs', SrcBack k rest vs σs' → SafeFrom (FullSsa.step P.runtime P.code) σs' →
    TgtBack P mabi row k (R.T.st kr) → ResTys P k ts →
    RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs →
    Inv (P.X k.g) (Callee.homeCsr P.arch P.prog (R.T.st kr)) k.pin (P.cm k.g k.k0) (P.ma k.g k.k0) (P.pw k.g k.k0)
      (P.W k.g) k.c (shiftCh k.ch (fun _ => 0)) k.ch.length σs' (R.T.st kr)) ∧
  ResumeExcArm P mabi R row k

/-- **The stack relation, frame by frame**: the pending activations `ks` are the target's frames
(each pushed by its call: the caller's function and the op after the call, the frames below as at
the call) and the source's continuations (each the one its call pushed), and each resumes
(`ResumeOk`). -/
inductive StackRel (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow) :
    List (Kont World) → List MachFrame → List Continuation → Prop where
  | nil : StackRel P mabi R row [] [] []
  | cons {k : Kont World} {ks fr frs ct cts} :
      fr.func = k.call.func → fr.retOp = k.call.m.pc + 1 → k.call.frames = frs → k.cont = ct →
      ResumeOk P mabi R row k → StackRel P mabi R row ks frs cts →
      StackRel P mabi R row (k :: ks) (fr :: frs) (ct :: cts)

/-- **The concrete `Stack`** of the whole-program instance. -/
def StackW (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow) (ks : List (Kont World))
    (σs : State World) (σt : MachEv.State World) : Prop :=
  StackRel P mabi R row ks σt.frames σs.stack

/-- A step that keeps both sides' frames keeps the stack (`StepW`'s plain clause). -/
theorem stackW_keep {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow}
    {ks : List (Kont World)} {σs σs' : State World} {σt σt' : MachEv.State World}
    (h : StackW P mabi R row ks σs σt) (hs : σs'.stack = σs.stack) (ht : σt'.frames = σt.frames) :
    StackW P mabi R row ks σs' σt' := by
  unfold StackW at h ⊢
  rw [hs, ht]
  exact h

/-- The top-level run has no pending activation. -/
theorem stackW_nil {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow}
    {σs : State World} {σt : MachEv.State World} (hs : σs.stack = []) (ht : σt.frames = []) :
    StackW P mabi R row [] σs σt := by
  unfold StackW
  rw [hs, ht]
  exact .nil

/-! ## The kinds from the traces -/

open BeamcProofs.CertCheck.ArmsReach (ArmRun)

/-- **The step a trace visits at `i` is fixed by the choices before `i`.** -/
theorem armRun_det_fst {s : opt_verify.seg.Segment} {st : Nat} {a1 : List Aeneas.Std.U32}
    {t1 : List (Nat × Nat)} (r1 : ArmRun s st a1 t1) :
    ∀ {a2 t2}, ArmRun s st a2 t2 → ∀ i (h1 : i < t1.length) (h2 : i < t2.length),
      (∀ j (h1 : j < t1.length) (h2 : j < t2.length), j < i → (t1[j]).2 = (t2[j]).2) →
      (t1[i]).1 = (t2[i]).1 := by
  induction r1 with
  | stop hs hk =>
    intro a2 t2 r2 i h1 h2 hch
    simp at h1; subst h1
    obtain ⟨c, t, rfl⟩ := r2.head; simp
  | fail hs hk hf =>
    intro a2 t2 r2 i h1 h2 hch
    simp at h1; subst h1
    obtain ⟨c, t, rfl⟩ := r2.head; simp
  | pass hs hk hf r ih =>
    intro a2 t2 r2 i h1 h2 hch
    rcases i with _ | i
    · obtain ⟨c, t, rfl⟩ := r2.head; simp
    · cases r2 with
      | stop hs' hk' => simp at h2
      | fail hs' hk' _ => simp at h2
      | pass hs' hk' _ r' =>
        rw [hs] at hs'; cases hs'
        simpa using ih r' i (by simpa using h1) (by simpa using h2)
          (fun j a b hj => by
            have := hch (j + 1) (by simpa using a) (by simpa using b) (by omega)
            simpa only [List.getElem_cons_succ] using this)
      | float hs' hk' hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
      | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | float hs hk hf r ih =>
    intro a2 t2 r2 i h1 h2 hch
    rcases i with _ | i
    · obtain ⟨c, t, rfl⟩ := r2.head; simp
    · cases r2 with
      | stop hs' hk' => simp at h2
      | fail hs' hk' _ => simp at h2
      | pass hs' hk' hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf hf'
      | float hs' hk' _ r' =>
        rw [hs] at hs'; cases hs'
        simpa using ih r' i (by simpa using h1) (by simpa using h2)
          (fun j a b hj => by
            have := hch (j + 1) (by simpa using a) (by simpa using b) (by omega)
            simpa only [List.getElem_cons_succ] using this)
      | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | branch hs hk ha r ih =>
    intro a2 t2 r2 i h1 h2 hch
    rcases i with _ | i
    · obtain ⟨c, t, rfl⟩ := r2.head; simp
    · cases r2 with
      | stop hs' hk' => simp at h2
      | fail hs' hk' _ => simp at h2
      | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      | branch hs' hk' ha' r' =>
        rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
        have h0 := hch 0 (by simp) (by simp) (by omega)
        simp only [List.getElem_cons_zero] at h0
        rw [← h0] at r'
        simpa using ih r' i (by simpa using h1) (by simpa using h2)
          (fun j a b hj => by
            have := hch (j + 1) (by simpa using a) (by simpa using b) (by omega)
            simpa only [List.getElem_cons_succ] using this)
      | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | plain hs hk r ih =>
    intro a2 t2 r2 i h1 h2 hch
    rcases i with _ | i
    · obtain ⟨c, t, rfl⟩ := r2.head; simp
    · cases r2 with
      | stop hs' hk' => simp at h2
      | fail hs' hk' _ => simp at h2
      | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
      | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
      | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
      | plain hs' hk' r' =>
        rw [hs] at hs'; cases hs'
        simpa using ih r' i (by simpa using h1) (by simpa using h2)
          (fun j a b hj => by
            have := hch (j + 1) (by simpa using a) (by simpa using b) (by omega)
            simpa only [List.getElem_cons_succ] using this)

/-- **A trace's last step is an `End` or a failing `Float`**, never a barrier. -/
theorem armRun_last {s : opt_verify.seg.Segment} {st : Nat} {a : List Aeneas.Std.U32}
    {tr : List (Nat × Nat)} (r : ArmRun s st a tr) :
    ∀ i (hi : i + 1 = tr.length), ∃ stp : opt_verify.seg.SymStep,
      s.steps.val[(tr[i]'(by omega)).1]? = some stp ∧
      (stp.kind = .End ∨ stp.kind = .Float) := by
  induction r with
  | stop hs hk => intro i hi; simp at hi; subst hi; exact ⟨_, hs, .inl hk⟩
  | fail hs hk _ => intro i hi; simp at hi; subst hi; exact ⟨_, hs, .inr hk⟩
  | pass _ _ _ r ih =>
    intro i hi
    rcases i with _ | i
    · exact absurd (by simpa using hi) r.ne_nil
    · simpa using ih i (by simpa using hi)
  | float _ _ _ r ih =>
    intro i hi
    rcases i with _ | i
    · exact absurd (by simpa using hi) r.ne_nil
    · simpa using ih i (by simpa using hi)
  | branch _ _ _ r ih =>
    intro i hi
    rcases i with _ | i
    · exact absurd (by simpa using hi) r.ne_nil
    · simpa using ih i (by simpa using hi)
  | plain _ _ r ih =>
    intro i hi
    rcases i with _ | i
    · exact absurd (by simpa using hi) r.ne_nil
    · simpa using ih i (by simpa using hi)

theorem kindOfStep_ne_call {s : opt_verify.seg.Segment} {st : Nat} {stp : opt_verify.seg.SymStep}
    (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .End ∨ stp.kind = .Float) :
    kindOfStep s st ≠ .call := by
  unfold kindOfStep
  rw [hs]
  rcases hk with hk | hk
  · simp only [hk]; split <;> simp
  · simp only [hk]; simp

theorem kindOfStep_ne_rtcall {s : opt_verify.seg.Segment} {st : Nat}
    {stp : opt_verify.seg.SymStep}
    (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .End ∨ stp.kind = .Float) :
    kindOfStep s st ≠ .rtcall := by
  unfold kindOfStep
  rw [hs]
  rcases hk with hk | hk
  · simp only [hk]; split <;> simp
  · simp only [hk]; simp

/-- `len` from `TraceOk`. -/
theorem len_of {P : WProg World} (h : P.TraceOk) : ∀ g p, p ∈ P.paths g → 0 < p.shape.len := by
  intro g p hp
  obtain ⟨⟨arms, r⟩, hl, -⟩ := h.1 g p hp
  rw [hl]
  exact List.length_pos_iff.mpr r.ne_nil

/-- **`lastNoCall` from `TraceOk`**: a path's last step is no call. -/
theorem lastNoCall_of {P : WProg World} (h : P.TraceOk) :
    ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall) := by
  intro g p hp
  obtain ⟨⟨arms, r⟩, hl, -⟩ := h.1 g p hp
  have hpos := List.length_pos_iff.mpr r.ne_nil
  obtain ⟨stp, hs, hk⟩ := armRun_last r ((P.trace g p).length - 1) (by omega)
  unfold WProg.kind kindOfTrace
  rw [hl, List.getElem?_eq_getElem (by omega)]
  exact ⟨kindOfStep_ne_call hs hk, kindOfStep_ne_rtcall hs hk⟩

/-- **`kindDet` from `TraceOk`**: the kind of a step is fixed by the choices before it. -/
theorem kindDet_of {P : WProg World} (h : P.TraceOk) :
    ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) →
      P.kind g p i = P.kind g q i := by
  intro g p q i hp hq hc hip hiq hch
  obtain ⟨⟨a1, r1⟩, hl1, hc1⟩ := h.1 g p hp
  obtain ⟨⟨a2, r2⟩, hl2, hc2⟩ := h.1 g q hq
  have hs := h.2 g p q hp hq hc
  rw [hl1] at hip
  rw [hl2] at hiq
  rw [hs] at r1
  have he := armRun_det_fst r1 r2 i hip hiq (fun j h1 h2 hj => by
    have := hch j hj
    rw [hc1, hc2] at this
    simpa [BeamcProofs.CertCheck.CutShape.choiceAt, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this)
  unfold WProg.kind kindOfTrace
  rw [hs, List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hiq]
  simp only [Option.map_some, Option.getD_some, he]

/-- **The whole-program obligations on the run, the path shape from the traces**: as
`cutPremises_whole`, with `len`, `lastNoCall` and `kindDet` proved from `TraceOk`. -/
theorem cutPremises_of_trace (P : WProg World) (mabi : MachEv.Abi)
    (R : WRun P mabi) (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (trace : P.TraceOk)
    (desc : ∀ g p, g < P.nfun → p ∈ P.paths g → (∀ j, j < p.shape.len → p.shape.src j = false) →
      CutPathsOf.cutRankOf (P.X g) p.shape.endCut < CutPathsOf.cutRankOf (P.X g) p.shape.startCut)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut))
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    (hW : StepW P mabi R Stack) (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hends : EndsAtRunningW P mabi R Stack) :
    WholeObligations P mabi R (wholeChecked P mabi R Stack) :=
  cutPremises_whole P mabi R Stack (len_of trace) (lastNoCall_of trace) (kindDet_of trace) desc det
    hCB hstart hleave hW hL hU ulens hne hends

end BeamcProofs.RouteB.Checker.CutWhole
