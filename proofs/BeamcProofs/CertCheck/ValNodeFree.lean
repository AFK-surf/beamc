import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.GcMachProd

/-!
# `Coh` does not fix `E.valNode`'s lanes (P3, 12-22; B on #2122)

`PathVal.value` asks of a live value node only that **some** lane of `E.valNode` represents its
word, and `LaneRepr .I64 w v` holds of every word. So the environment that gives every value node
the `I64` lane at its word is coherent whenever `E` is (`coh_i64`). A premise that quantifies over
every coherent environment and reads `E.valNode` is therefore refuted, or too strong, at a real
collection:

* `not_termRoots`: `termRoots` (`gcMach_of_site`, `gcMach_of_barrier`) is false once a root register
  holds a value node;
* `not_unbLane`: `unbLane` is false once an unboxed value node exists (with no live node, the lanes
  are free);
* `gcMach_fixes`: `GcMach` (stated here: the machine half over every coherent environment) makes the collection keep the word of every value node a register holds,
  which a moving collection does not.

* `zone_fixes`: `GcSite.move`'s zone clause, asked of every coherent environment, puts each term
  word's **old** address in the new heap zone (`relocW` moves a node only in the `Term` lane).

These are why `GcMachPin`, `GcPremPin`, `GcSite.move`, `termRoots` and `unbLane` ask only about the
walk's own value map (`E.valNode = vn`); `StepPrem.gc` takes `GcPremPin`.
-/

namespace BeamcProofs.CertCheck.ValNodeFree

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend (OpqFree)
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.CertCheck.GcMachProd (TermNode relocW)
open BeamcProofs.CertCheck.Region (TermWord)

variable {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads} {ar : Arena} {st : MState}
variable {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}

/-- `E` with every value node given the `I64` lane at its word. -/
def relane (E : WEnv) (ρ : Nat → BitVec 64) : WEnv :=
  { E with valNode := fun i => some (.I64, .i64 (Int64.ofInt (ρ i).toInt)) }

/-- `E` with no live node and every value node given the `Term` lane. -/
def deadTerm (E : WEnv) : WEnv :=
  { E with live := fun _ => False, valNode := fun _ => some (.Term, .i64 0) }

/-- `Coh` reads `valNode` / `live` only in `PathVal.value`. -/
theorem coh_of_value (L : Nat → Prop)
    (V : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (h : Coh Zn R ar st E ρ φ)
    (hv : ∀ i, L i → ((wArena ar)[i]?.any isValueNode) = true →
      ∃ t v, V i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (ρ i) v) :
    Coh Zn R ar st { E with live := L, valNode := V } ρ φ where
  pv := ⟨hv, h.pv.imm, h.pv.fresh, h.pv.spEntry, h.pv.ctx, h.pv.csr, h.pv.callRet, h.pv.callExc,
    h.pv.literal, h.pv.xentry, h.pv.xret, h.pv.primDesc, h.pv.add, h.pv.sub, h.pv.band, h.pv.bor,
    h.pv.bxor, h.pv.mul, h.pv.shift, h.pv.load, h.pv.setCC, h.pv.opaqueOp, h.pv.loadNarrow⟩
  fv := h.fv
  hm := ⟨h.hm.regs, h.hm.flags, h.hm.mem, h.hm.facts⟩
  noOvf := h.noOvf
  small := h.small
  mem8 := h.mem8
  region := ⟨h.region.stack, h.region.ctx, h.region.alloc, h.region.term⟩
  memSpCtx := h.memSpCtx

/-- **Every coherent environment is coherent with every value node in the `I64` lane.** -/
theorem coh_i64 (h : Coh Zn R ar st E ρ φ) : Coh Zn R ar st (relane E ρ) ρ φ :=
  coh_of_value E.live _ h fun _ _ _ => ⟨_, _, rfl, rfl⟩

theorem coh_deadTerm (h : Coh Zn R ar st E ρ φ) : Coh Zn R ar st (deadTerm E) ρ φ :=
  coh_of_value (fun _ => False) _ h fun _ hl _ => hl.elim

/-- **`termRoots` is false** at a base with a coherent valuation (`h`) once a root register of the
collected state holds a value node (its first half; the second, over carried words, likewise). -/
theorem not_termRoots (h : Coh Zn R ar st E ρ φ) {ar2 : Arena} {st2 : MState}
    {roots : Slice opt_verify.seg.Loc} {e : U32 × U32} (he : e ∈ st2.regs.val)
    (hr : certcheck_mach.loc_in roots (.Reg e.1) = ok true)
    (hv : ((wArena ar2)[e.2.val]?.any isValueNode) = true) :
    ¬ ∀ E ρ φ, Coh Zn R ar st E ρ φ →
      ∀ e ∈ st2.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        ((wArena ar2)[e.2.val]?.any isValueNode) = true → ∀ t v, E.valNode e.2.val = some (t, v) →
        t = .Term := fun H => by
  have := H _ _ _ (coh_i64 h) e he hr hv _ _ rfl
  cases this

/-- **`unbLane` is false** at a base with a coherent valuation once it has an unboxed value node. -/
theorem not_unbLane (h : Coh Zn R ar st E ρ φ) {ub : Nat → Bool} {i : Nat} {w : WNode}
    (hw : (wArena ar)[i]? = some w) (hu : BeamcProofs.CertCheck.Collect.unbVal ub w = true)
    (hv : isValueNode w = true) :
    ¬ ∀ E ρ φ, Coh Zn R ar st E ρ φ → ∀ i w, (wArena ar)[i]? = some w →
      BeamcProofs.CertCheck.Collect.unbVal ub w = true → ¬ TermNode (wArena ar) E i := fun H =>
  H _ _ _ (coh_deadTerm h) i w hw hu ⟨by rw [hw]; simpa using hv, _, rfl⟩

theorem i64_inj {a b : BitVec 64} (h : Int64.ofInt a.toInt = Int64.ofInt b.toInt) : a = b := by
  have := congrArg Int64.toBitVec h
  simpa [Int64.toBitVec_ofInt] using this

/-- **The refuted form of `GcMachPin`**, for every coherent valuation of the base. The walk asked it
until EFF-ENV-FIXED; kept only for `gcMach_fixes`, which needs nothing of the environment after
the collection (`True`): the refutation does not depend on the entry words. -/
def GcMach (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (ma : Nat → Option BeamcProofs.Sim.Memory) (lits : certcheck_word.Lits) (roots saved : Slice opt_verify.seg.Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st' : MState) : Prop :=
  Facts ar2 → Below (ar1, st1) → BeamcProofs.CertCheck.Region.RegionBelow st1 ar1.nodes.val.length →
  ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → E.memAt = ma → OpqFree E →
    BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
    LitsTrue ρ lits → BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
    GcMachAt Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ (fun _ => True)

/-- **`GcMach` keeps the word of every value node a register holds**: with the other hypotheses of
`GcMach` met by one valuation, a register of the collected state holding a value node `x` holds
`ρ x`, its word **before** the collection. A collection that moves that term has no `GcMach`. -/
theorem gcMach_fixes {hv hv' : BeamcProofs.Sim.HeapView} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {lits : certcheck_word.Lits} {roots saved : Slice opt_verify.seg.Loc} {ar2 : Arena} {st' : MState}
    (m : GcMach Zn Zn' R R' hv hv' ma lits roots saved ar st ar2 st')
    (fa : Facts ar2) (ba : Below (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : Coh Zn R ar st E ρ φ) (ema : E.memAt = ma) (opq : OpqFree E)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st) (lt : LitsTrue ρ lits)
    (ll : BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar lits) (vw : E.view.Le hv)
    {e : U32 × U32} (he : e ∈ st'.regs.val) {w : WNode} (hw : (wArena ar2)[e.2.val]? = some w)
    (hvn : isValueNode w = true) :
    R'.reg e.1.val = ρ e.2.val := by
  obtain ⟨E0, fv, live', -, -, -, -, evn, -, -, -, -, hval, -, -, rMoved, -, liveV, -⟩ :=
    m fa ba rb (relane E ρ) ρ φ (coh_i64 h) ema opq cv lt ll vw
  obtain ⟨t, v, h1, h2⟩ := hval _ w hw hvn (liveV _ (.inl ⟨e, he, rfl⟩) w hw hvn)
  rw [evn] at h1
  simp only [relane, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only [BeamcProofs.Sim.LaneRepr, BeamcProofs.Spec.FullVal.i64.injEq] at h2
  rw [rMoved e he ⟨w, hw, .inl hvn⟩]
  exact (i64_inj h2).symm

/-- **The zone clause over every coherent environment keeps every term word in place**: its old
address must lie in the new heap zone. -/
theorem zone_fixes (h : Coh Zn R ar st E ρ φ) (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st)
    {st' : MState}
    (H : ∀ E ρ φ, Coh Zn R ar st E ρ φ → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st →
      ∃ g : BitVec 64 → BitVec 64, ∀ b k w, 0 < w.val → TermWord b k w st' →
        ((wArena ar)[b.val]?.any isValueNode) = true →
        (relocW (wArena ar) E g ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.heap (relocW (wArena ar) E g ρ b.val + k.bv).toNat w.val)
    {b : U32} {k : I64} {w : U8} (hw : 0 < w.val) (ht : TermWord b k w st')
    (hv : ((wArena ar)[b.val]?.any isValueNode) = true) :
    Zn'.heap (ρ b.val + k.bv).toNat w.val := by
  obtain ⟨g, hg⟩ := H _ _ _ (coh_i64 h) cv
  have z := (hg b k w hw ht hv).2
  rwa [relocW, if_neg] at z
  rintro ⟨-, v, e⟩
  cases e

end BeamcProofs.CertCheck.ValNodeFree
