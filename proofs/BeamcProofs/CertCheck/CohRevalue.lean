import BeamcProofs.CertCheck.Walk

/-!
# Changing the meaning of value nodes nothing uses yet (EVENT-STEP; LV)

`CohAtP.revalue`: the walk's coherent valuation gives a meaning only to the live value nodes
(`PathVal.value`), and neither the state nor the literals need a node of `D` live (`Cov` / `LitsRL` at
`¬ D`, `PendFree` for the pending paired results). So the value layer's map may be changed on `D`: at the
start of a path the pending results get the values their calls will return (`CutInv`'s `rv`). The live
set loses `D`, so `P` is one that reads neither field (`keep`); the epoch's side facts come after.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.Walk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.LiveWalk

/-- Reaching only `L` nodes and only `M` nodes is reaching only `L ∧ M` nodes. -/
theorem RL.and {L M : Nat → Prop} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : Nat} (h : RL L ar x)
    (h' : RL M ar x) : RL (fun i => L i ∧ M i) ar x := fun T g o n wf y hy hv =>
  ⟨h T g o n wf y hy hv, h' T g o n wf y hy hv⟩

theorem CohAtP.revalue {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {R : Reads} {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn vn' : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState} {D : Nat → Prop}
    (c : CohAtP P Zn R hv cm ma vn pin lits a)
    (keep : ∀ E, P E → P { E with live := fun i => E.live i ∧ ¬ D i, valNode := vn' }) (cov : Cov (fun i => ¬ D i) a.1 a.2)
    (lrl : LitsRL (fun i => ¬ D i) a.1 lits) (agree : ∀ i, ¬ D i → vn' i = vn i) :
    CohAtP P Zn R hv cm ma vn' pin lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  let E' : WEnv := { E with live := fun i => E.live i ∧ ¬ D i, valNode := vn' }
  have pv := hc.pv
  refine ⟨ba, bm, rb, lb, E', ρ, φ, ⟨⟨fun i hl hiv => ?_, pv.imm, pv.fresh, pv.spEntry, pv.ctx, pv.csr,
      pv.callRet, pv.callExc, pv.literal, pv.xentry, pv.xret, pv.primDesc, pv.add, pv.sub, pv.band,
      pv.bor, pv.bxor, pv.mul, pv.shift, pv.load, pv.setCC, pv.opaqueOp, pv.loadNarrow⟩, hc.fv,
      ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts, hc.hm.view⟩, hc.noOvf, hc.small, hc.mem8,
      ⟨hc.region.stack, hc.region.ctx, hc.region.alloc, hc.region.term, hc.region.no_cursor⟩, hc.memSpCtx⟩, opq,
    fun x hx => RL.and (cv x hx) (cov x hx), lt, fun p hp => RL.and (ll p hp) (lrl p hp), vw, ci, ecm,
    ema, rfl, pn, keep E hp⟩
  obtain ⟨t, v, h1, h2⟩ := pv.value i hl.1 hiv
  refine ⟨t, v, ?_, h2⟩
  show vn' i = _
  rw [agree i hl.2, ← evn]
  exact h1

end BeamcProofs.CertCheck.Walk
