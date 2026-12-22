import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.Refine.Resumable

/-!
# The zone half of a silent hop (ZONES-IN at the cut walk; LV)

`CutWalk.Hop` asks a silent hop for the walk's zones at the new state (`coh`'s `ZonesIn`) and for
the process's `ctx` address (`ctxAddr`). Neither is about the walk: a silent hop is a run of machine
steps none of which is a runtime call, and each keeps the `ctx.heap_limit` word (`QuietStep`).

* `quiet_ghost`: such a run keeps the process and the stack bounds;
* `quiet_zonesIn`: it keeps `ZonesIn`, for the **same** zones (V2's `machEvStep_zonesIn_of_limit`
  along the run);
* `hop_coh`: `Hop.coh` from the walk's own half, a coherent valuation after the hop over the same
  zones (P1's `cohAtP_*`).
-/

namespace BeamcProofs.CertCheck.CutWalk

open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Region BeamcProofs.CertCheck.ZonesIn
open BeamcProofs.CertCheck.Walk (CohAtP FrameStable WalkEnv)
open BeamcProofs.Sim
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcCore.CertCheck

variable {World : Type}

/-- **A machine step of a silent hop**: at no runtime call, the `ctx.heap_limit` word kept. -/
def QuietStep (X : CutCtx World) (s : MachEv.State World) (tr : Trace) (s' : MachEv.State World) :
    Prop :=
  MachEvStep X.arch X.mabi X.prog X.tbl X.runtime s tr s' ∧
    X.tbl.calleeAt X.prog s.func s.m.pc = none ∧
    MachEv.ctxWord X.mabi s' .heapLimit = MachEv.ctxWord X.mabi s .heapLimit

theorem quiet_ghost {X : CutCtx World} {k : Nat} {tr : Trace} {s s' : MachEv.State World}
    (path : RelSeg (QuietStep X) s k tr s') :
    s'.proc = s.proc ∧ s'.stackLo = s.stackLo ∧ s'.stackTop = s.stackTop := by
  induction path with
  | nil _ => exact ⟨rfl, rfl, rfl⟩
  | cons step _ ih =>
    obtain ⟨p, l, t⟩ := machEvStep_ghost step.1 step.2.1
    exact ⟨ih.1.trans p, ih.2.1.trans l, ih.2.2.trans t⟩

theorem quiet_zonesIn {X : CutCtx World} {k : Nat} {tr : Trace} {s s' : MachEv.State World}
    (path : RelSeg (QuietStep X) s k tr s') {Zn : Zones} :
    ZonesIn X.mabi s Zn → ZonesIn X.mabi s' Zn := by
  induction path with
  | nil _ => exact id
  | cons step _ ih => exact fun z => ih (machEvStep_zonesIn_of_limit step.1 step.2.1 step.2.2 z)

/-- **`Hop.ctxAddr` of a silent hop.** -/
theorem quiet_ctxAddr {X : CutCtx World} {k : Nat} {tr : Trace} {s s' : MachEv.State World}
    (path : RelSeg (QuietStep X) s k tr s') : s'.proc.ctxAddr = s.proc.ctxAddr := by
  rw [(quiet_ghost path).1]

/-- **`Hop.coh` from the walk's half**: the valuation after the hop is over the same zones, which
are still the machine's. -/
theorem hop_coh {X : CutCtx World} {W : SegCalls} {ci : Aeneas.Std.Usize}
    {σt σt' : MachEv.State World} {Zn : Zones} {lits : certcheck_word.Lits}
    {psT : certcheck_mach.path_check.P}
    {cm : Nat → Nat → Option Memory} {ma : Nat → Option Memory}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {k : Nat} {tr : Trace}
    (quiet : y'.2.2.2.2 = true → RelSeg (QuietStep X) σt k tr σt')
    (walk : ∀ vn npin entryCsr (pin : EntryPin) (P : WEnv → Prop), FrameStable P →
      (∀ E, P E → WalkEnv entryCsr pin.sp pin.ctx X.syms E) →
      y'.2.2.2.2 = true → TgtPc X W pin ci σt y →
      CohAtP P Zn (Reads.ofState σt.m) (MachEv.heapView X.arch X.prog σt) cm ma vn npin lits
        (y.1, y.2.1) →
      ZonesIn X.mabi σt Zn →
      ∃ npin', CohAtP P Zn (Reads.ofState σt'.m) (MachEv.heapView X.arch X.prog σt') cm ma vn npin'
          lits (y'.1, y'.2.1) ∧
        ∀ x, PendPin.Pend psT x → npin' x = npin x) :
    ∀ vn npin entryCsr (pin : EntryPin) (P : WEnv → Prop), FrameStable P →
      (∀ E, P E → WalkEnv entryCsr pin.sp pin.ctx X.syms E) →
      y'.2.2.2.2 = true → TgtPc X W pin ci σt y →
      CohAtP P Zn (Reads.ofState σt.m) (MachEv.heapView X.arch X.prog σt) cm ma vn npin lits
        (y.1, y.2.1) →
      ZonesIn X.mabi σt Zn →
      ∃ Zn' npin', CohAtP P Zn' (Reads.ofState σt'.m) (MachEv.heapView X.arch X.prog σt') cm ma vn
          npin' lits (y'.1, y'.2.1) ∧
        ZonesIn X.mabi σt' Zn' ∧ ∀ x, PendPin.Pend psT x → npin' x = npin x := by
  intro vn npin entryCsr pin P hP hW run tp coh z
  obtain ⟨npin', coh', keep⟩ := walk vn npin entryCsr pin P hP hW run tp coh z
  exact ⟨Zn, npin', coh', quiet_zonesIn (quiet run) z, keep⟩

end BeamcProofs.CertCheck.CutWalk
