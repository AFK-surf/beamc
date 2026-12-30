import BeamcProofs.RouteB.Checker.TypeSet
import BeamcProofs.RouteB.Checker.ViewMem
import BeamcProofs.Sim.BinsKeep

/-!
# `TYPESET-RUN`: `W_TYPE_SET`'s memory premise holds on every run (V2)

`rule_sound_W_TYPE_SET : RuleSoundIf W_TYPE_SET TypeSetRun` (`TypeSet.lean`) reads header words
through `Load(_, ep)` nodes of the current epoch, under the named premise
`TypeSetRun T E ρ = ∃ lo top, E.ViewAgreesYoung lo top ∧ E.ViewAgreesOld lo top`: every stable
word of the view is the word of the epoch's entry memory `E.memAt E.epoch`.

`WEnv.memAt` (LV 12-19): `E.memAt e = some m` is the machine memory **after** the step that opened
epoch `e` (path start, barrier, collection), the `R'.mem` of the opening step. So the premise is
LV's arena-free `ViewMem E` (`ViewMem.lean`), split at any `lo` / `top`:

* `viewAgreesYoung_of_viewMem` / `viewAgreesOld_of_viewMem` / `typeSetRun_of_viewMem`;
* **run level** (`typeSetRun_of_run`): along the walk the environment either stays in its epoch
  (`view`, `epoch` and `memAt` kept: `SegStep`, `CohGrow`, `CutStartOb`, `collectEnv`) or opens
  a new one at a machine state `s` of the run, with the view at most `s`'s `heapView` (VIEW-PIN)
  and the new epoch's memory `s`'s. `OffInMem` at `s` is not assumed: it comes from the machine
  run (`MachEv.reach_mem`, kept by every row from `Init`). So every environment of the walk meets
  `TypeSetRun`.

The openings themselves are established where they are built: the F0 boot start
(`ViewMem.viewMem_f0`), a collection (`ViewMemGc.viewMem_gc`, V2 #1868); the barrier opening
(P1, `finish_barrier`'s `memOpen`) and carrying the fact in `CohAt` are LV's (DERIVE-VIEW-AGREE).
-/

namespace BeamcProofs.RouteB.Cut.Word

open BeamcProofs.SsaSym.W
open BeamcProofs.Sim

/-- `ViewMem` gives the young-generation half of the view agreement, for any bounds. -/
theorem viewAgreesYoung_of_viewMem {E : WEnv} (h : ViewMem E) (lo top : Nat) :
    E.ViewAgreesYoung lo top := by
  obtain ⟨m, hm, hw⟩ := h
  exact ⟨m, hm, fun a x _ _ hx => hw a x hx⟩

/-- `ViewMem` gives the other half of the view agreement, for any bounds. -/
theorem viewAgreesOld_of_viewMem {E : WEnv} (h : ViewMem E) (lo top : Nat) :
    E.ViewAgreesOld lo top := by
  obtain ⟨m, hm, hw⟩ := h
  exact ⟨m, hm, fun a x _ hx => hw a x hx⟩

/-- `ViewMem` is `TypeSet`'s `ViewAgreesAll` (the same statement). -/
theorem viewAgreesAll_of_viewMem {E : WEnv} (h : ViewMem E) :
    BeamcProofs.RouteB.Cut.Wexpand.ViewAgreesAll E := h

/-- **`TypeSetRun` from `ViewMem`.** -/
theorem typeSetRun_of_viewMem {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}
    {ρ : Nat → BitVec 64} (h : ViewMem E) : TypeSetRun T E ρ :=
  ⟨0, 0, viewAgreesYoung_of_viewMem h 0 0, viewAgreesOld_of_viewMem h 0 0⟩

/-- One step of the walk's environment: it stays in its epoch (`keep`), or it opens a new epoch
at the machine state `s` (`opens`: the view at most `s`'s heap view, the new epoch's entry memory
`s`'s memory). -/
inductive EnvStep {W : Type} (arch : MachEv.Arch) (prog : MachEv.Prog) (Reach : MachEv.State W → Prop) :
    WEnv → WEnv → Prop where
  | keep {E E' : WEnv} (hv : E'.view = E.view) (he : E'.epoch = E.epoch) (hm : E'.memAt = E.memAt) :
      EnvStep arch prog Reach E E'
  | opens {E E' : WEnv} (s : MachEv.State W) (hs : Reach s)
      (vle : E'.view.Le (MachEv.heapView arch prog s)) (hm : E'.memAt E'.epoch = some s.m.mem) :
      EnvStep arch prog Reach E E'

/-- `ViewMem` along the walk, given `OffInMem` at every state an epoch opens at. -/
theorem viewMem_of_envSteps {W : Type} {arch : MachEv.Arch} {prog : MachEv.Prog}
    {Reach : MachEv.State W → Prop} (hoff : ∀ s, Reach s → MachEv.OffInMem prog s)
    {E0 E : WEnv} (h0 : ViewMem E0) (hr : Relation.ReflTransGen (EnvStep arch prog Reach) E0 E) :
    ViewMem E := by
  induction hr with
  | refl => exact h0
  | tail _ st ih =>
    cases st with
    | keep hv he hm => exact viewMem_keep ih hv he hm
    | opens s hs vle hm => exact viewMem_of_heapView vle hm (hoff s hs)

/-- **`TYPESET-RUN` on a run.** The machine run starts at `s0` with `Init` and keeps the writable
bytes (`MachEv.reach_mem`'s premise `w`); the walk's environment starts with `ViewMem` and moves by
`EnvStep`, opening epochs only at states of the run. Then every environment of the walk meets
`TypeSetRun`. What the composition supplies: `h0` and the `EnvStep` chain (the walk carrying
`ViewMem`, DERIVE-VIEW-AGREE, LV; the barrier opening, P1), and `w`, which is `MachEv.reach_mem`'s
existing premise, not a new one: for the certified narrow build `F0/NarrowWK.narrow_stepWritesKeep`
gives it for every reachable state; the cut route's composition takes the same `w` it already
passes to `reach_mem` for `OffInMem`. -/
theorem typeSetRun_of_run {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable W} {runtime : BeamcProofs.Spec.Runtime W} {f : Nat} {s0 : MachEv.State W}
    (init : MachEv.Init arch abi prog f s0)
    (w : ∀ u k tr', BeamcProofs.Top.RelSeg (BeamcProofs.Sim.MachEvStep arch abi prog tbl runtime) s0 k tr' u →
      MachEv.OffSeparated abi prog u → MachEv.BinsSeparated abi u → MachEv.XExtraSep abi prog u →
      MachEv.StepWritesKeep arch abi prog u)
    {E0 E : WEnv} (h0 : ViewMem E0)
    (hr : Relation.ReflTransGen
      (EnvStep arch prog (fun s => ∃ n tr,
        BeamcProofs.Top.RelSeg (BeamcProofs.Sim.MachEvStep arch abi prog tbl runtime) s0 n tr s)) E0 E)
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} {ρ : Nat → BitVec 64} :
    TypeSetRun T E ρ :=
  typeSetRun_of_viewMem (viewMem_of_envSteps
    (fun _ ⟨_, _, seg⟩ => (MachEv.reach_mem init seg w).1.1) h0 hr)

end BeamcProofs.RouteB.Cut.Word
