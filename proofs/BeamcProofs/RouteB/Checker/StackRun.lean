import BeamcProofs.RouteB.Checker.CalleeStep
import BeamcProofs.RouteB.Checker.MacroEnds
import BeamcProofs.RouteB.Checker.RaiseLand
import BeamcProofs.CertCheck.WorldAhead
import BeamcProofs.CertCheck.CaughtPos

/-!
# The stack relation of a running machine (WHOLE-STACK, CUT-P-ENDS; LV)

`StackR` is `CalleeRun.StackK` at a state that runs with no pending exit, the machine some signal fetches ahead of
the source (`WorldAhead.Ahead`, CUT-WORLD-AHEAD: it reads no frame, so a pop needs nothing for it), the running
function returning what its caller expects (`CutWhole.RetChain`), the source with no handler in any frame
(`CutUnwindEntry.NoHandlers`: the source walk refuses a call with one, so a raise ends the
run), and what the source's frame holds of a caught exception being what the machine has pending
(`CaughtPos.Held`). It is what `wholeChecked`'s
`Stack` is to be: a related state then never ends other than at an exit
(`endsAtRunning_stackR`, `CutWhole.EndsAtRunningW`).
-/

namespace BeamcProofs.RouteB.Checker.StackRun

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.Callee (AtCall)
open BeamcProofs.RouteB.Checker.MacroEnds
open BeamcProofs.RouteB.Checker.CutUnwindEntry (RowKeepsNoExit)
open BeamcProofs.RouteB.Checker.RaiseLand (StackLand)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow}

/-- **The stack relation**, at a running state with no pending exit, the two sides' worlds related. The `unwind`
indices carry it through `CutWhole.UnwStacked`, at the source's raise and the callers still on the stack. -/
def StackR (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow) (ks : List (Kont World))
    (σs : State World) (σt : MachEv.State World) : Prop :=
  (σt.outcome = .running ∧ σt.proc.pendingExit = none) ∧
    StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs σt ∧
    BeamcProofs.CertCheck.WorldAhead.Ahead P.runtime P.arch P.prog σs σt ∧ RetChain P ks σt.func ∧
    StackLand P.code σs ∧ BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs σt

/-- **A silent run of a function's rows keeps `CaughtPos`**, at the program's code. -/
theorem pos_quiet (Sh : P.Shared) {g : Nat} (hg : g < P.nfun)
    (rows : ∀ b, b < (P.X g).f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt (P.X g).names (P.X g).code (P.X g).m (P.X g).f (P.X g).base (P.X g).entry
        (P.X g).link b) {σs σ1 : State World} {tr : Trace}
    (h : BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σs)
    (run : BeamcProofs.SsaSym.Ext.ResVia (BeamcProofs.SsaSym.Ext.Quiet (P.X g).f (P.X g).base (P.X g).m)
      (P.X g).runtime (P.X g).code σs tr σ1) (pk : BeamcProofs.SsaSym.Ext.ProcKeep σs σ1) :
    BeamcProofs.CertCheck.CaughtPos.CaughtPos P.code σ1 := by
  obtain ⟨-, -, -, -, e5, -⟩ := Sh g hg
  rw [← e5] at h ⊢
  exact h.quiet rows run pk

/-- A step into a running state carries `StackR` with `StackK`, the relation of the worlds and `RetChain`. -/
theorem StackR.step (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    {ks ks' : List (Kont World)} {σs σs' : State World} {σt σt' : MachEv.State World} {tr : Trace}
    (noPeek : ∀ c, P.tbl.calleeAt P.prog σt.func σt.m.pc = some c → (P.tbl.row c).sem ≠ .recvPeek)
    (h : StackR P mabi R row ks σs σt)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime σt tr σt') (run : σt'.outcome = .running)
    (k : StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks' σs' σt')
    (a : BeamcProofs.CertCheck.WorldAhead.Ahead P.runtime P.arch P.prog σs' σt') (rc : RetChain P ks' σt'.func)
    (nh : StackLand P.code σs') (cl : BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs' σt') :
    StackR P mabi R row ks' σs' σt' :=
  ⟨⟨run, noPending_step keep noPeek e h.1.2⟩, k, a, rc, nh, cl⟩

/-- **`EndsAtRunningW` at the stack relation**: no related state other than an exit ends. -/
theorem endsAtRunning_stackR
    (unw : ∀ L j σs σt, P.unw L j σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none) :
    EndsAtRunningW P mabi R (StackR P mabi R row) :=
  endsAtRunning_of (related_running (fun _ _ _ h => h.1) unw)

/-- `SafeFrom` is preserved across a single `resumeStep`. -/
theorem safeFrom_of_step {step : State World → TracedStep (State World)} {σ σ' : State World} {tr : Trace}
    (safe : BeamcProofs.Top.SafeFrom step σ) (h : BeamcProofs.Top.resumeStep step σ = .next tr σ') :
    BeamcProofs.Top.SafeFrom step σ' :=
  fun n tail s seg => safe (n + 1) (tr ++ tail) s (.cons h seg)

/-- `SafeFrom` is preserved across a `ResVia` run of silent/internal steps. -/
theorem safeFrom_of_resVia {Q : State World → Prop} {runtime : Runtime World} {code : FullSsa.Program}
    {σ σ' : State World} {tr : Trace} (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) σ)
    (h : BeamcProofs.SsaSym.Ext.ResVia Q runtime code σ tr σ') :
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) σ' := by
  induction h with
  | refl => exact safe
  | step _ h1 _ ih => exact ih (safeFrom_of_step safe h1)

/-- The concrete unwinding relation is of running states with no pending exit. -/
theorem unwW_running {L j : Nat} {σs : State World} {σt : MachEv.State World}
    (h : CutUnwind.unwW P mabi L j σs σt) :
    σt.outcome = .running ∧ σt.proc.pendingExit = none := by
  obtain ⟨_, _, _, _, -, -, -, -, -, hr, -, -, hp, -⟩ := h
  exact ⟨hr, hp⟩

end BeamcProofs.RouteB.Checker.StackRun
