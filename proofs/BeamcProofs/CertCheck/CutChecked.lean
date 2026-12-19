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
  `(c, π, i)` takes the arm of some listed path `p` extending `(c, π, i)`, and realizes walk step
  `i` of every accepted run of a path extending `(c, π, i)` with `p`'s choice at `i`
  (`inv_step`'s `hop`);
* **`StepSrc`** (rule 8 P2, rule 6 P1, rule 9 B3; the composition LV): with `p`, the src moves as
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
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The semantics of the hop: the lowered source against the machine. -/
abbrev semOf (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) : Sem :=
  machSem X.arch mabi X.prog X.tbl X.runtime X.code

/-- **The cut hop's `Checked` instance.** -/
def cutChecked (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (paths : List CPath)
    (M : Nat) (cutRank : Nat → Nat) (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) :
    Checked (semOf X mabi) where
  paths := paths
  cutRank := cutRank
  M := M
  Contract c σs σt := ∃ entryCsr pin, CutContract X entryCsr pin c σs σt
  -- the run's prophecies (`cm` / `ma`, per path): where they are quantified is open (lead to
  -- rule, LV 12-19 15:00: (i) obligations along one run, or (ii) `Agree`); here, as `entryCsr` / `pin`
  Inv c π i σs σt := ∃ entryCsr pin cm ma, Inv X entryCsr pin cm ma c π i σs σt
  Exit := Exit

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

/-- **`StepHop`** (named premise; segprod / E2, owners V2 / L1): a target step from `Inv` at
`(c, π, i)` follows the arm of a listed path `p` extending `(c, π, i)`, and is the machine hop of
walk step `i` of every accepted run with `p`'s choice at `i` (`inv_step`'s `hop`). -/
def StepHop (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (paths : List CPath) : Prop :=
  ∀ entryCsr pin cm ma c π i σs σt ev σt', Inv X entryCsr pin cm ma c π i σs σt →
    (∃ p ∈ paths, Extends p c π i) →
    (semOf X mabi).tgtStep σt ev σt' →
    ∃ p ∈ paths, Extends p c π i ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
          y psT lits y',
        TgtAt X pi ci ar0 w0 i y psT lits → BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
        BeamcProofs.CertCheck.Walk.Facts y'.1 → ∀ Zn, Hop X σt σt' Zn lits X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y'

/-- **`StepSrc`** (named premise; rules 6 / 8 / 9, owners P1 / P2 / B3, composition LV): for the
path `p` the target step follows, the src state `σs'` and events: they erase to the target's, the
src moves as `p.shape.src i` says, a silent walk step leaves it in place and an event restart lands
in `InvBody` (`inv_step`'s `silent` / `event`). -/
def StepSrc (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (paths : List CPath)
    (Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop) : Prop :=
  ∀ entryCsr pin cm ma c π i σs σt ev σt' (p : CPath), Inv X entryCsr pin cm ma c π i σs σt →
    p ∈ paths →
    Extends p c π i → (semOf X mabi).tgtStep σt ev σt' →
    ∃ σs' evs, (semOf X mabi).erase evs = (semOf X mabi).erase ev ∧
      (if p.shape.src i then (semOf X mabi).SrcPlus σs evs σs' else σs' = σs ∧ evs = []) ∧
      (i + 1 < p.shape.len →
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
          InvBody X entryCsr pin c cm ma σs σt pi ci ar0 w0 y psT lits →
          BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev', false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev' =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          BeamcProofs.CertCheck.Walk.Facts ar2 →
          InvBody X entryCsr pin c cm ma σs' σt' pi ci ar0 w0
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' lits)) ∧
      (¬ i + 1 < p.shape.len →
        (∃ entryCsr' pin', CutContract X entryCsr' pin' p.shape.endCut σs' σt') ∨
        Exit σs' σt')

/-- `Inv` at `i` reads the choices before `i` only. -/
theorem inv_congr {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory} {π π' : Nat → Nat} {i : Nat} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (h : Inv X entryCsr pin cm ma c π i σs σt) (same : ∀ j < i, π' j = π j) :
    Inv X entryCsr pin cm ma c π' i σs σt := by
  intro pi ci ar0 w0 tr hci hacc htr hlt hpre
  exact h pi ci ar0 w0 tr hci hacc htr hlt (fun j hj => (hpre j hj).trans (same j hj))

/-- **step_glue**: the step obligation of the cut hop from its three sources and `inv_step`. -/
theorem stepOb_cut {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {paths : List CPath}
    {M : Nat} {cutRank : Nat → Nat} {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    (gcG : GcGrows) (hop : StepHop X mabi paths) (src : StepSrc X mabi paths Exit) :
    StepOb (cutChecked X mabi paths M cutRank Exit) := by
  rintro c π i σs σt ev σt' ⟨eC, pin, cm, ma, hI⟩ hex hstep
  obtain ⟨p, hp, hext, hhop⟩ := hop eC pin cm ma c π i σs σt ev σt' hI hex hstep
  obtain ⟨σs', evs, her, hsrc, hnext, hend⟩ := src eC pin cm ma c π i σs σt ev σt' p hI hp hext hstep
  refine ⟨p, hp, hext, σs', evs, her, hsrc, ?_⟩
  by_cases hlt : i + 1 < p.shape.len
  · rw [if_pos hlt]
    obtain ⟨sil, evt⟩ := hnext hlt
    have hI' : Inv X eC pin cm ma c (push π i (p.choice i)) i σs σt :=
      inv_congr hI (fun j hj => by unfold push; rw [if_neg (by omega)])
    exact ⟨eC, pin, cm, ma, inv_step hI' gcG hhop sil evt⟩
  · rw [if_neg hlt]
    rcases hend hlt with ⟨e, q, hc⟩ | hx
    · exact .inl ⟨e, q, hc⟩
    · exact .inr hx

end BeamcProofs.CertCheck.CutChecked
