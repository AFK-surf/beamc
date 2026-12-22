import BeamcProofs.CertCheck.CohRevalue
import BeamcProofs.CertCheck.PendPin
import BeamcProofs.CertCheck.ValUniq
import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.RouteB.Checker.ViewMem

/-!
# The walk's environment with its epoch's facts (EVENT-STEP; LV, for B3's `EpochOk`)

`WalkEnvS`: `WalkEnv` (the activation's words, the same on the whole path) and `EpochEnv`, what an epoch
closes with: its number, the run's memories, `ViewMem`, a view that reads the constant area (from the two
B3's `envSide_of_view` gives `EnvSide`), and its alive value nodes live. A step inside an epoch keeps it
(`frameStable_walkEnvS`). `EpochEnv.opens` gives it where an epoch opens, and `CohAtP.setEpoch` moves
the coherent valuation there when the environment does not change otherwise (the path's start,
`B_BIFCMP`); a collection goes through the `P` / `P'` of `cohAtP_*`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.Walk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.PendPin (Pend)
open BeamcProofs.RouteB.Cut.Word (ViewMem viewMem_keep)

/-- `u` is a value node of `ar` that the record `ps` has alive in epoch `ep`, and no pending result. -/
def AliveVal (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) (ep : Std.U32)
    (u : Nat) : Prop :=
  (∃ alv, certcheck_mach.path_check.alive_at ps ep = ok alv ∧ ∃ x ∈ alv.val, x.val = u) ∧
    ((wArena ar)[u]?.any isValueNode) = true ∧ ¬ Pend ps u

/-- The nodes alive in epoch `ep` are in the arena, and none is a pending result. -/
def AliveIn (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) (ep : Std.U32) :
    Prop :=
  ∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv → ∀ x ∈ alv.val,
    x.val < ar.nodes.val.length ∧ ¬ Pend ps x.val

theorem AliveIn.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {ep : Std.U32} (h : AliveIn ar ps ep) (pre : ar.nodes.val <+: ar'.nodes.val) : AliveIn ar' ps ep :=
  fun alv e x hx => ⟨lt_of_lt_of_le (h alv e x hx).1 pre.length_le, (h alv e x hx).2⟩

/-- An alive node was a value node already when the epoch opened. -/
theorem AliveVal.back {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {ep : Std.U32} (h : AliveIn ar ps ep) (pre : ar.nodes.val <+: ar'.nodes.val) {u : Nat}
    (a : AliveVal ar' ps ep u) : AliveVal ar ps ep u := by
  obtain ⟨⟨alv, e, x, hx, rfl⟩, hv, hp⟩ := a
  refine ⟨⟨alv, e, x, hx, rfl⟩, ?_, hp⟩
  have hl : x.val < (wArena ar).length := by
    simpa [wArena] using (h alv e x hx).1
  have pw : wArena ar <+: wArena ar' := wArena_prefix pre
  rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? pw (List.getElem?_eq_getElem hl)] at hv
  rw [List.getElem?_eq_getElem hl]; exact hv

/-- **What the walk's environment says of its epoch** `e`, in a run with the memories `ma` and the
constant area `con`: the number, the memories, the view in the epoch's entry memory and reading the
constant area, what the walk knows of the view (`Vw`; it stays the same in the epoch), and the nodes `Av` live. -/
structure EpochEnv (con : BeamcProofs.Spec.Mem) (Av : Nat → Prop) (e : Nat)
    (ma : Nat → Option BeamcProofs.Sim.Memory) (Vw : BeamcProofs.Sim.HeapView → Prop) (E : WEnv) : Prop where
  epoch : E.epoch = e
  mem : E.memAt = ma
  view : ViewMem E
  sees : ∀ x w, con x = some w → E.view.stable x = some w
  live : ∀ u, Av u → E.live u
  known : Vw E.view

theorem frameStable_epochEnv (con : BeamcProofs.Spec.Mem) (Av : Nat → Prop) (e : Nat)
    (ma : Nat → Option BeamcProofs.Sim.Memory) (Vw : BeamcProofs.Sim.HeapView → Prop) :
    FrameStable (EpochEnv con Av e ma Vw) :=
  fun _ _ ⟨_, hv, he, hm, hl⟩ h => ⟨he.trans h.epoch, hm.trans h.mem, viewMem_keep h.view hv he hm,
    fun x w hx => by rw [hv]; exact h.sees x w hx, fun u hu => hl u (h.live u hu),
    by rw [hv]; exact h.known⟩

theorem EpochEnv.mono {con : BeamcProofs.Spec.Mem} {Av Av' : Nat → Prop} {e : Nat}
    {ma : Nat → Option BeamcProofs.Sim.Memory} {Vw : BeamcProofs.Sim.HeapView → Prop} {E : WEnv} (h : EpochEnv con Av e ma Vw E)
    (sub : ∀ u, Av' u → Av u) : EpochEnv con Av' e ma Vw E :=
  ⟨h.epoch, h.mem, h.view, h.sees, fun u hu => h.live u (sub u hu), h.known⟩

/-- **Where epoch `e` opens** in memory `m`, for an environment that only changes its number. -/
theorem EpochEnv.opens {con : BeamcProofs.Spec.Mem} {Av : Nat → Prop} {e : Nat}
    {ma : Nat → Option BeamcProofs.Sim.Memory} {Vw : BeamcProofs.Sim.HeapView → Prop} {E : WEnv} {m : BeamcProofs.Sim.Memory}
    (ema : E.memAt = ma) (hm : ma e = some m)
    (view : ∀ a x, E.view.stable a = some x → BeamcProofs.Sim.Memory.words m a = some x)
    (sees : ∀ x w, con x = some w → E.view.stable x = some w) (live : ∀ u, Av u → E.live u)
    (known : Vw E.view) :
    EpochEnv con Av e ma Vw { E with epoch := e } :=
  ⟨rfl, ema, ⟨m, by show E.memAt e = some m; rw [ema]; exact hm, view⟩, sees, live, known⟩

/-- **The walk's environment** at a state of epoch `e`: the activation's words and the epoch's facts. -/
def WalkEnvS (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (Y : Syms) (con : BeamcProofs.Spec.Mem)
    (Av : Nat → Prop) (e : Nat) (ma : Nat → Option BeamcProofs.Sim.Memory) (Vw : BeamcProofs.Sim.HeapView → Prop) (E : WEnv) :
    Prop :=
  WalkEnv entryCsr sp ctx Y E ∧ EpochEnv con Av e ma Vw E

theorem frameStable_walkEnvS (entryCsr : Nat → BitVec 64) (sp ctx : BitVec 64) (Y : Syms)
    (con : BeamcProofs.Spec.Mem) (Av : Nat → Prop) (e : Nat)
    (ma : Nat → Option BeamcProofs.Sim.Memory) (Vw : BeamcProofs.Sim.HeapView → Prop) :
    FrameStable (WalkEnvS entryCsr sp ctx Y con Av e ma Vw) :=
  (frameStable_walkEnv entryCsr sp ctx Y).and (frameStable_epochEnv con Av e ma Vw)

/-- **The walk's environment does not need a pending result live** (PEND-STABLE): the nodes `Av` it has live
are none of `K`. -/
theorem pendStable_walkEnvS {entryCsr : Nat → BitVec 64} {sp ctx : BitVec 64} {Y : Syms}
    {con : BeamcProofs.Spec.Mem} {Av : Nat → Prop} {e : Nat} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {Vw : BeamcProofs.Sim.HeapView → Prop} {K : Nat → Prop} (hAv : ∀ u, Av u → ¬ K u) :
    BeamcProofs.CertCheck.WalkGcStep.PendStable (WalkEnvS entryCsr sp ctx Y con Av e ma Vw) K :=
  fun _ _ _ _ keep ⟨w, he⟩ => ⟨⟨⟨w.1.1, w.1.2.1, w.1.2.2⟩, w.2⟩,
    ⟨he.epoch, he.mem, he.view, he.sees, fun u hu => keep u (he.live u hu) (hAv u hu), he.known⟩⟩

/-- **The coherent valuation with the environment's epoch number set**: `Coh` reads no field of it, so
the predicate may go from `P` to any `P'` that holds of the environment with the new number. -/
theorem CohAtP.setEpoch {P P' : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {R : Reads} {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits a) (e : Nat)
    (h : ∀ E, Cov E.live a.1 a.2 → LitsRL E.live a.1 lits → E.view.Le hv → E.memAt = ma → P E → P' { E with epoch := e }) :
    CohAtP P' Zn R hv cm ma vn pin lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  have pv := hc.pv
  exact ⟨ba, bm, rb, lb, { E with epoch := e }, ρ, φ, ⟨⟨pv.value, pv.imm, pv.fresh, pv.spEntry, pv.ctx,
      pv.csr, pv.callRet, pv.callExc, pv.literal, pv.xentry, pv.xret, pv.primDesc, pv.add, pv.sub,
      pv.band, pv.bor, pv.bxor, pv.mul, pv.shift, pv.load, pv.setCC, pv.opaqueOp, pv.loadNarrow⟩, hc.fv,
      ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts⟩, hc.noOvf, hc.small, hc.mem8,
      ⟨hc.region.stack, hc.region.ctx, hc.region.alloc, hc.region.term⟩⟩, opq, cv, lt, ll, vw, ci, ecm,
    ema, evn, pn, h E cv ll vw ema hp⟩

end BeamcProofs.CertCheck.Walk
