import BeamcProofs.CertCheck.CmpProphecyRun
import BeamcProofs.CertCheck.WalkGc

/-!
# `CMPMEM-PROPHECY` at the path start (LV)

The path start takes the environment `{E with cmpMem := cm}` (`cm` the run's prophecy,
`CmpProphecyRun.cmOf`) and evaluates the whole arena afresh under it, exactly as a collection does
(`WalkGc.cohAt_collect` with nothing moved: the same reads, arena and state, `fv := ρ`). Then every
path-code node an earlier path left in the shared arena gets the comparison word of `cm`
(`TermCmpCoh.cmpInv_whole`), and nothing the start state names changes its word: its value nodes
keep `ρ` (`fv`), its other nodes are stable. "Nothing moved" means the leaves' words (`fv := ρ`)
and the state's nodes: a non-leaf node's word is recomputed under `ρx`, so it equals its old `ρ`
only where the old `ρ` already met `PathVal` for it under the new environment. That is the point:
a path-code (`TermCmp`) node another path left takes **this** path's `cm`.

At a cut start the state carries the contract's memory locations (`start_loc` pushes
`(addr, 8, word)` onto `st.mem`), so the new environment's entry memory of the current epoch is the
start's memory `R.mem` (`E0.memAt`), and each such entry reads back its word (`memSt`).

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

/-- The start's environment: the prophecy `cm`, and the current epoch's entry memory `M`. -/
def startEnv (E : WEnv) (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ep : Nat)
    (M : BeamcProofs.Sim.Memory) : WEnv :=
  { E with cmpMem := cm, memAt := ⟨fun e => if e = ep then some M else E.memAt e, fun e => if e = ep then E.view else E.memAt.view e⟩ }

/-- Setting the comparison memories and the current epoch's memory keeps every field `EnvAgree`
reads (earlier epochs keep their memory). -/
theorem envAgree_startEnv (A : WArena) (ep : Nat) (E : WEnv)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (M : BeamcProofs.Sim.Memory) :
    EnvAgree A ep E (startEnv E cm ep M) :=
  ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ _ _ hlt => by
      show (if _ = ep then _ else _) = _
      rw [if_neg (by omega)]⟩

/-- **`CohAt` at the path start with the prophecy `cm`.** -/
theorem cohAt_start_prophecy {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {ub : Nat → Bool} (hc : Coh Zn R ar st E ρ φ)
    (wf : Arena.WF (wArena ar)) (fu : FreshUnique (wArena ar))
    (noOvf : ar.overflow = false) (small : ar.nodes.val.length ≤ 4294967295)
    (opq : OpqFree E) (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (live' : Nat → Prop)
    (hval : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (ρ i) v)
    (regs : ∀ r x, RegHolds st r x →
      (Stable (wArena ar) st.epoch.val ub x ∧ RegHolds st r x) ∨
      (∃ w, (wArena ar)[x]? = some w ∧ (isValueNode w = true ∨ ∃ k, w = .Fresh k)))
    (flags : st.flags = ssa_sym.sym.NONE)
    (memSt : ∀ e ∈ st.mem.val, e.2.1 = 8#u8 ∧ StableFv (wArena ar) st.epoch.val ρ ρ e.1.val ∧
      StableFv (wArena ar) st.epoch.val ρ ρ e.2.2.val ∧ R.mem.read64 (ρ e.1.val) = ρ e.2.2.val)
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar) (startEnv E cm st.epoch.val R.mem) ρ φ ρ live')
      (collectVal (wArena ar) (startEnv E cm st.epoch.val R.mem) ρ φ ρ) st)
    (memSpCtx : MemSpCtx Zn' ar ρ st.mem.val)
    (factsLen : st.mem_facts.val ≤ st.mem.val.length) (sia : InArena (ar, st))
    (live : ∀ x, StateNodeF st x →
      (Stable (wArena ar) st.epoch.val ub x ∧ BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits)
    (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) st.epoch.val ρ ρ p.1.val)
    (litsLive : LitsRL live' ar lits) {hv : BeamcProofs.Sim.HeapView} (vw : E.view.Le hv) :
    CohAt Zn' R hv cm (startEnv E cm st.epoch.val R.mem).memAt E.valNode (fun _ => none) lits (ar, st) := by
  have memEnv : (startEnv E cm st.epoch.val R.mem).memAt.Opens st.epoch.val R.mem
      (startEnv E cm st.epoch.val R.mem).view := ⟨if_pos rfl, if_pos rfl⟩
  have ag := envAgree_startEnv (wArena ar) st.epoch.val E cm R.mem
  have ev : ∀ x, StableFv (wArena ar) st.epoch.val ρ ρ x →
      collectVal (wArena ar) (startEnv E cm st.epoch.val R.mem) ρ φ ρ x = ρ x :=
    fun x s => stableFv_eval (List.prefix_refl _) wf hc.pv hc.fv ag (fun _ _ _ _ => rfl) (fun _ => rfl) x s
      (fun _ _ _ _ => rfl)
  exact WalkGc.cohAt_collect hc (List.prefix_refl _) wf fu noOvf small
    (startEnv E cm st.epoch.val R.mem) ag opq ρ live'
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hval
    (fun r x hx => by
      rcases regs r x hx with ⟨stb, h⟩ | ⟨w, hw, hk⟩
      · exact .inl ⟨stb, rfl, h⟩
      · exact .inr (.inl ⟨hc.hm.regs r x hx, w, hw, hk⟩))
    flags memEnv (fun e he => by
      obtain ⟨w8, s1, s2, rd⟩ := memSt e he
      exact ⟨w8, by rw [ev _ s1, ev _ s2]; exact rd⟩) region
    (fun x b off0 hx hbo hbc => by
      rw [ev _ (memSt x hx).2.1]
      exact memSpCtx x b off0 hx hbo hbc)
    factsLen sia live lb hlt
    (fun p hp => ⟨kept p hp, fun _ _ _ _ => rfl⟩) litsLive
    vw opf rfl rfl rfl
