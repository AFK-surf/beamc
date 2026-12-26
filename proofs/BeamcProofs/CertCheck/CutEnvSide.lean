import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.EnvSideLit

/-!
# What `CutEnv` says of an epoch when it closes (EVENT-STEP; LV)

`cutEnv_side`: at the stop of the target walk (the arena may have grown since the walk state `y`), the
walk's environment gives the premises `side` / `aliveLt` of `barrier_ready`, with `EnvSide` from the
image's literals (`LitFacts`, B3's `envSide_of_view`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (AliveIn AliveVal)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word (EnvSpan)

variable {World : Type}

theorem cutEnv_side {X : CutCtx World} (lk : X.LinkOk) (lf : X.LitFacts) {entryCsr : Nat → BitVec 64}
    {pin : EntryPin} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {Vw : BeamcProofs.Sim.HeapView → Prop}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ep : Std.U32} {Es : BeamcProofs.SsaSym.Env}
    (hep : ep = y.2.1.epoch) (al : AliveIn y.1 psT y.2.1.epoch)
    (pre : y.1.nodes.val <+: ar.nodes.val) (hlit : Es.literal = X.link.literal)
    (hnames : X.SrcNames Es) :
    (∀ E, CutEnv X entryCsr pin ma Vw y psT E → E.epoch = ep.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT ep = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val) ∧
    ∀ alv, certcheck_mach.path_check.alive_at psT ep = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length := by
  subst hep
  exact ⟨fun E h => ⟨h.2.epoch,
      ⟨envSide_of_view lk lf h.1.2 h.2.view h.2.sees hlit hnames.1, by rw [h.2.mem, h.2.epoch]; exact h.2.known.2⟩,
      fun alv e u hu hv => h.2.live _
        (AliveVal.back al pre ⟨⟨alv, e, u, hu, rfl⟩, hv, (al alv e u hu).2⟩)⟩,
    fun alv e u hu => ((al.mono pre) alv e u hu).1⟩

end BeamcProofs.CertCheck.CutWalk
