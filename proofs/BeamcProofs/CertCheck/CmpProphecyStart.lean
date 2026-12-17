import BeamcProofs.CertCheck.CmpProphecyRun
import BeamcProofs.CertCheck.WalkGc

/-!
# `CMPMEM-PROPHECY` at the path start (LV)

The path start takes the environment `{E with cmpMem := cm}` (`cm` the run's prophecy,
`CmpProphecyRun.cmOf`) and evaluates the whole arena afresh under it, exactly as a collection does
(`WalkGc.cohAt_collect` with nothing moved: the same reads, arena and state, `fv := ρ`). Then every
path-code node an earlier path left in the shared arena gets the comparison word of `cm`
(`TermCmpCoh.cmpInv_whole`), and nothing the start state names changes its word: its value nodes
keep `ρ` (`fv`), its other nodes are stable.

`cohAt_start_prophecy` takes what only the start knows (`START-NODES`: each node the start state
names is stable, a live value node or a `Fresh`; the region facts and literal facts of the
re-evaluated valuation; flags `NONE`, no writes yet) and gives `CohAt … cm …` with
`E.cmpMem = cm`.
-/

namespace BeamcProofs.CertCheck.CmpProphecyStart

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep

/-- Setting the comparison memories keeps every field `EnvAgree` reads. -/
theorem envAgree_cmpMem (A : WArena) (ep : Nat) (E : WEnv)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) :
    EnvAgree A ep E { E with cmpMem := cm } :=
  ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ _ _ _ => rfl⟩

/-- **`CohAt` at the path start with the prophecy `cm`.** -/
theorem cohAt_start_prophecy {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (wf : Arena.WF (wArena ar)) (fu : FreshUnique (wArena ar))
    (noOvf : ar.overflow = false) (small : ar.nodes.val.length ≤ 4294967295)
    (opq : OpqFree E) (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (live' : Nat → Prop)
    (hval : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (ρ i) v)
    (regs : ∀ r x, RegHolds st r x →
      (Stable (wArena ar) st.epoch.val x ∧ RegHolds st r x) ∨
      (∃ w, (wArena ar)[x]? = some w ∧ (isValueNode w = true ∨ ∃ k, w = .Fresh k)))
    (flags : st.flags = ssa_sym.sym.NONE) (nomem : st.mem.val = [])
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar) { E with cmpMem := cm } ρ φ ρ live')
      (collectVal (wArena ar) { E with cmpMem := cm } ρ φ ρ) st)
    (sia : InArena (ar, st))
    (live : ∀ x, StateNodeF st x → Stable (wArena ar) st.epoch.val x ∨
      ∃ w, (wArena ar)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ ∃ k, w = .Fresh k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits)
    (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) st.epoch.val ρ ρ p.1.val)
    (litsLive : LitsRL live' ar lits) {hv : BeamcProofs.Sim.HeapView} (vw : E.view.Le hv) :
    CohAt Zn' R hv cm (fun _ => none) lits (ar, st) := by
  obtain ⟨M, hM, hRM⟩ := hc.hm.mem
  rw [nomem] at hRM
  have memEnv : ({ E with cmpMem := cm } : WEnv).memAt st.epoch.val = some R.mem := by
    show E.memAt st.epoch.val = some R.mem
    rw [hM, hRM]; rfl
  exact WalkGc.cohAt_collect hc (List.prefix_refl _) wf fu noOvf small
    { E with cmpMem := cm } (envAgree_cmpMem _ _ _ _) opq ρ live'
    (fun _ _ _ _ => rfl) hval
    (fun r x hx => by
      rcases regs r x hx with ⟨stb, h⟩ | ⟨w, hw, hk⟩
      · exact .inl ⟨stb, rfl, h⟩
      · exact .inr ⟨hc.hm.regs r x hx, w, hw, hk⟩)
    flags memEnv (fun e he => by rw [nomem] at he; cases he) region sia live lb hlt kept litsLive
    vw opf rfl
