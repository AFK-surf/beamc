import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.WalkGc

/-!
# An accepted `apply_gc` keeps `CohAtP` (`cohAtP_applyGc_pin`)

The checker half of the walk's `Gc` step, from `apply_gc`'s acceptance (`ApplyGcSpec.GcOut`):

* loops 0 and 1 of `gc_boundary` are a `Chain` with the old reads (memory roots' `subst` /
  `mem_read`, the CSR home slots' reads);
* then `WalkGc.cohAt_collect` with the arena after loop 1 as the base: every register is kept
  (`Keep`: an entry word `Csr(r)` in `r` with no home, a root holding a value node or an immediate
  word, a `saved` register holding a GC-stable word) or a new `Fresh`; the carried words are root
  slots (GC-stable addresses holding value nodes) or CSR homes (a home slot holding the entry
  word); tags / terms / sizes only of held nodes; no flags;
* (heap register, `room > 0`) a read of the heap register (an `SStep`) and the new heap region.

What the machine's collection did is `GcMachPin` (P3's production lemma from the runtime row's
`MachEv.Relocated` and `RelocFn` (the word function `g`) and the safepoint's roots / saved locations); the new heap region is E2-ROOM (L1); every memory
root is 8 bytes wide (the Gc producer, segprod T6); the CSR home slots are GC-stable
(`HomesStable`: `csr_home_nodes` builds them as `SpEntry + off`).
-/

namespace BeamcProofs.CertCheck.WalkGcStep
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Keep Held FreshGrow ubS Stable.down stable_leaf
  csr_home_slot_mem)
open BeamcProofs.CertCheck.ApplyGcMem
open BeamcProofs.CertCheck.ApplyGcSpec
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}


variable {lits : certcheck_word.Lits}

/-- Every memory root of a collection is 8 bytes wide. -/
def Slots8 (roots : Slice Loc) : Prop :=
  ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val → w = 8#u8

/-- **`CSR-HOME-STABLE`**: every CSR home slot address is GC-stable (`csr_home_nodes` builds
them once, at the function's start, as `SpEntry + off`). -/
def HomesStable (ar : Arena) (st : MState) : Prop :=
  ∀ r a, (r, a) ∈ st.csr_homes.val → Stable (wArena ar) st.epoch.val (ubS st) a.val

theorem homesStable_step {a b : Arena × MState} (hs : Step a b) (h : HomesStable a.1 a.2) :
    HomesStable b.1 b.2 := by
  intro r x hm
  rw [Step.homes hs] at hm
  have := BeamcProofs.CertCheck.ApplyGc.Stable.up (wArena_prefix hs.1.1) (h r x hm)
  have he : b.2.epoch = a.2.epoch := hs.2.2.2.2.1
  have hu : ubS b.2 = ubS a.2 := by simp only [ubS, Step.unboxed hs]
  rw [he, hu]; exact this

/-- **A saved register that is no root keeps a GC-stable word** (`reg_keeps`' last arm). Asked only
there: a register that is a root moves (this frame's own `PhysReg` root), and one holding an entry
word `Csr(k)` is `k`'s home, which moves with the caller's root (`GcMachAt`'s entry-word clause). -/
def SavedKeep (R R' : Reads) (roots saved : Slice Loc) (ar1 : Arena) (st1 : MState) : Prop :=
  ∀ e ∈ st1.regs.val, certcheck_mach.loc_in saved (.Reg e.1) = ok true →
    certcheck_mach.loc_in roots (.Reg e.1) = ok false →
    Stable (wArena ar1) st1.epoch.val (ubS st1) e.2.val → R'.reg e.1.val = R.reg e.1.val

/-- **The machine side of a collection** (`roots` / `saved` the safepoint's, `saved` its `kept`
locations and the callee-saved registers) at the checker's states (the collected arena's
`Facts`, the base's registers below its arena): the base `(ar1, st1)` after loops 0 and 1, the
collected `(ar2, st')`. For every coherent valuation of the base (its live set covering the base
state and literals, `Cov` / `LitsRL`; the literals true): a new environment `E0` agreeing on what
old nodes read, the moved words `fv` (ρ off value nodes and on unboxed ones), the live set
`live'`, such that

* a `saved` register that is no root and holds a GC-stable word (`SavedKeep`), and a root register
  holding an immediate word, keep their machine word;
* a register holding a value node or a new `Fresh` holds `fv` of it;
* a register holding an entry word `Csr(k)` holds `E0`'s entry word of `k`, which is the new one:
  the collection moves it when the caller has CSR `k` as a root (CSR-PHYSREG-ROOT);
* `E0` with the live set `live'` satisfies `P'`, the walk's predicate after the collection (it fixes
  the entry words, and may speak of the new view and of what is live);
* every value node the new state names is live and represented under `fv`; every unboxed value
  node a GC-stable node of the new state reaches is live;
* the new epoch opens with the memory `R'.mem` in `E0`'s view, and the memory holds each carried word at its address;
* the regions; the path literals across the collection. -/
@[reducible] def GcMachAt (Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv' : BeamcProofs.Sim.HeapView)
    (lits : certcheck_word.Lits) (roots saved : Slice Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st' : MState) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (P' : WEnv → Prop) : Prop :=
    ∃ (E0 : WEnv) (fv : Nat → BitVec 64) (live' : Nat → Prop), P' { E0 with live := live' } ∧
      EnvAgree (wArena ar1) st'.epoch.val E E0 ∧ E0.cmpMem = E.cmpMem ∧ E0.memAt = E.memAt ∧ E0.valNode = E.valNode ∧ OpqFree E0 ∧ E0.view.Le hv' ∧
      (∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i) ∧
      UnbKeep (wArena ar1) (ubS st1) fv ρ ∧
      (∀ i w, (wArena ar2)[i]? = some w → isValueNode w = true → live' i →
        ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v) ∧
      SavedKeep R R' roots saved ar1 st1 ∧
      (∀ e ∈ st'.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        (∃ c, (wArena ar1)[e.2.val]? = some (.Imm c) ∧
          c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) →
        R'.reg e.1.val = R.reg e.1.val) ∧
      (∀ e ∈ st'.regs.val, (∃ w, (wArena ar2)[e.2.val]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) → R'.reg e.1.val = fv e.2.val) ∧
      (∀ e ∈ st'.regs.val, ∀ k, (wArena ar2)[e.2.val]? = some (.Csr k) →
        R'.reg e.1.val = (E0.csr k.val).getD 0) ∧
      (∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → live' x) ∧
      (∀ x, StateNode st' x → Stable (wArena ar1) st1.epoch.val (ubS st1) x →
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1) (ubS st1) live' x) ∧
      E0.memAt.Opens st'.epoch.val R'.mem E0.view ∧
      (∀ e ∈ st'.mem.val, R'.mem.read64 (collectVal (wArena ar2) E0 ρ φ fv e.1.val) =
          collectVal (wArena ar2) E0 ρ φ fv e.2.2.val) ∧
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (collectEnv (wArena ar2) E0 ρ φ fv live') (collectVal (wArena ar2) E0 ρ φ fv) st' ∧
      BeamcProofs.CertCheck.Coh.MemSpCtx Zn' ar2 (collectVal (wArena ar2) E0 ρ φ fv) st'.mem.val ∧
      (∀ p ∈ lits.v.val, StableFv (wArena ar1) st'.epoch.val fv ρ p.1.val ∧
        CsrAgree (wArena ar1) E E0 p.1.val) ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL live' ar2 lits

/-- **`GcMachAt` keeping the words of `K`** (BAR-RES-REPR, P1 12-19): the moved words also keep
the old word on `K` (the pending paired `Val` results of later barriers, `PendOK`), so a pin on
them survives the collection (`WalkGc.cohAtP_collect_keepPend`). -/
@[reducible] def GcMachAtK (K : Nat → Prop) (Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv' : BeamcProofs.Sim.HeapView)
    (lits : certcheck_word.Lits) (roots saved : Slice Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st' : MState) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (P' : WEnv → Prop) : Prop :=
    ∃ (E0 : WEnv) (fv : Nat → BitVec 64) (live' : Nat → Prop), (∀ y, K y → fv y = ρ y) ∧ P' { E0 with live := live' } ∧
      EnvAgree (wArena ar1) st'.epoch.val E E0 ∧ E0.cmpMem = E.cmpMem ∧ E0.memAt = E.memAt ∧ E0.valNode = E.valNode ∧ OpqFree E0 ∧ E0.view.Le hv' ∧
      (∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i) ∧
      UnbKeep (wArena ar1) (ubS st1) fv ρ ∧
      (∀ i w, (wArena ar2)[i]? = some w → isValueNode w = true → live' i →
        ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v) ∧
      SavedKeep R R' roots saved ar1 st1 ∧
      (∀ e ∈ st'.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        (∃ c, (wArena ar1)[e.2.val]? = some (.Imm c) ∧
          c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) →
        R'.reg e.1.val = R.reg e.1.val) ∧
      (∀ e ∈ st'.regs.val, (∃ w, (wArena ar2)[e.2.val]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) → R'.reg e.1.val = fv e.2.val) ∧
      (∀ e ∈ st'.regs.val, ∀ k, (wArena ar2)[e.2.val]? = some (.Csr k) →
        R'.reg e.1.val = (E0.csr k.val).getD 0) ∧
      (∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → live' x) ∧
      (∀ x, StateNode st' x → Stable (wArena ar1) st1.epoch.val (ubS st1) x →
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1) (ubS st1) live' x) ∧
      E0.memAt.Opens st'.epoch.val R'.mem E0.view ∧
      (∀ e ∈ st'.mem.val, R'.mem.read64 (collectVal (wArena ar2) E0 ρ φ fv e.1.val) =
          collectVal (wArena ar2) E0 ρ φ fv e.2.2.val) ∧
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (collectEnv (wArena ar2) E0 ρ φ fv live') (collectVal (wArena ar2) E0 ρ φ fv) st' ∧
      BeamcProofs.CertCheck.Coh.MemSpCtx Zn' ar2 (collectVal (wArena ar2) E0 ρ φ fv) st'.mem.val ∧
      (∀ p ∈ lits.v.val, StableFv (wArena ar1) st'.epoch.val fv ρ p.1.val ∧
        CsrAgree (wArena ar1) E E0 p.1.val) ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL live' ar2 lits

/-- **The machine's half of a collection, for the walk's own valuations of the base** (`GcMachAt` its
conclusion): coherent ones that also agree with
the composer's pins (`Pinned pin`) and the value layer's map (`E.valNode = vn`). A collecting
barrier needs both, and `vn` is needed at every collection: `Coh` leaves the lanes of `E.valNode`
free, so the form without them holds of no moving collection (`ValNodeFree.gcMach_fixes`). `P` is the walk's
predicate on environments (`CohAtP`; `Frame` fixes `spEntry`, `ctx` and the entry CSR words, which
`Coh` does not); `P'` the one after the collection, which gives the entry CSR words the
collection left (they move with a caller's register root, CSR-PHYSREG-ROOT). At a barrier: a `Fresh` result's returned word is its pin, which no other coherent valuation
of the base fixes; a paired result is not live in the base, so only the value layer's own map
names its value (BAR-GC-MACH, Fable on `a66a022a`). -/
def GcMachPin (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (ma : BeamcProofs.SsaSym.W.Openings) (pin : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (lits : certcheck_word.Lits)
    (roots saved : Slice Loc) (ar1 : Arena) (st1 : MState) (ar2 : Arena) (st' : MState)
    (P P' : WEnv → Prop) : Prop :=
  Facts ar2 → Below (ar1, st1) → BeamcProofs.CertCheck.Region.RegionBelow st1 ar1.nodes.val.length →
  ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → Pinned pin ar1.nodes.val.length ρ → E.valNode = vn →
    E.memAt = ma → OpqFree E →
    BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
    LitsTrue ρ lits → BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
    GcMachAt Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ P'

/-- **The pending paired results `K` at a collection** (base `(ar1, st1)`, collected state `st'`):
`Val` leaves of the base, named by neither state, reached by no literal. These let the collection
leave their words alone (`GcMachAt.toK`): a node the states name is GC-stable (reaching no `Term`
value), a value node (not in `K`), a `Fresh` or an entry word. -/
def PendOK (K : Nat → Prop) (lits : certcheck_word.Lits) (ar1 : Arena) (st1 st' : MState) : Prop :=
  ∀ y, K y →
    ((∃ k, ar1.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
      ∃ j, ar1.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j)) ∧
    ((∃ k, ar1.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) →
      ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF st1 y ∧ ¬ BeamcProofs.CertCheck.LiveWalk.StateNodeF st' y ∧
      (∀ b ∈ st'.ctx_slots.val, b.val ≠ y) ∧
      ∀ p ∈ lits.v.val, ¬ Reaches (wArena ar1) p.1.val y)

/-- **`P'` does not depend on the pending results `K` being live**: dropping them from the live set
keeps it. `GcMachAt.toK` drops them (a pending `Term` result keeps its old word, which the new view
need not represent). `FrameStable P'` does not give it: `FrameAgree` lets the live set only grow.
The walk's own predicate has it (`WalkSide.pendStable_walkEnvS`). -/
def PendStable (P' : WEnv → Prop) (K : Nat → Prop) : Prop :=
  ∀ (E : WEnv) (L L' : Nat → Prop), (∀ y, L' y → L y) → (∀ y, L y → ¬ K y → L' y) →
    P' { E with live := L } → P' { E with live := L' }

/-- The new heap region after the heap register read `st4` (E2-ROOM), in the collection's zones
`Zn'` (the machine's after it). -/
def HeapPrem (Zn' : BeamcProofs.CertCheck.Region.Zones) (R' : Reads) (arF : Arena) (st4 stF : MState) :
    Prop :=
  ∀ E ρ φ, Coh Zn' R' arF st4 E ρ φ → BeamcProofs.CertCheck.Region.RegionFacts Zn' E ρ stF

/-- **The machine half of a `Gc` step** at the collection's states (`GcOut`: its loops, filter and
`new_epoch` equations pin them), with the checker's named premises (8-byte root slots,
`CSR-HOME-STABLE`), for the walk's own valuation (`GcMachPin`: its pins, value map and predicate
`P`): what a moving collection satisfies (`CsrMoveWitness.prem`, at an event that moves a
caller's register root).
`P` and `P'` are explicit: left out, a default `True` would ask for every coherent environment again. -/
def GcPremPin (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (ma : BeamcProofs.SsaSym.W.Openings) (pin : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots kept : Slice Loc) (room : U32) (en : Bool) (arF : Arena) (stF : MState)
    (P P' : WEnv → Prop) : Prop :=
  Slots8 roots ∧ HomesStable ar st ∧
  ∀ saved ar1 st1 ar2 st2, GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF →
    GcMachPin Zn Zn' R R' hv hv' ma pin vn lits roots saved ar1 st1 ar2 st2 P P' ∧
    ((st1.heap_reg != ssa_sym.sym.NONE) = true → room > 0#u32 →
      ∀ i6 st4, certcheck_mach.reg_get ar2 st2 st1.heap_reg = ok (i6, arF, st4) →
        HeapPrem Zn' R' arF st4 stF)

/-- What a node the collected state names is: GC-stable in the base, a value node, a `Fresh`, or
an entry word. -/
def Cls (ar1 ar2 : Arena) (ep : Nat) (ub : Nat → Bool) (x : Nat) : Prop :=
  Stable (wArena ar1) ep ub x ∨ ∃ w, (wArena ar2)[x]? = some w ∧
    (isValueNode w = true ∨ (∃ k, w = .Fresh k) ∨ ∃ k, w = .Csr k)

set_option maxHeartbeats 1000000 in
/-- **The collection can keep the words of the pending results `K`** (BAR-GC-MACH-K): from any
`GcMachAt`, take the old word on `K`, and leave a `K` node of a lane the collection moves out of
the live set. Nothing else reads `fv` there: a node the collected state names is not in `K` and is
GC-stable, a value leaf, a `Fresh` or an entry word (`cls`), so its new word is the same
(`stable_eval`); the literals reach no node of `K`. -/
theorem GcMachAt.toK {K : Nat → Prop} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads}
    {hv' : BeamcProofs.Sim.HeapView} {lits : certcheck_word.Lits} {roots saved : Slice Loc}
    {ar1 ar2 : Arena} {st1 st' : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {P' : WEnv → Prop} (m : GcMachAt Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ P')
    (hc : Coh Zn R ar1 st1 E ρ φ) (pre : ar1.nodes.val <+: ar2.nodes.val)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2)) (hep : st1.epoch.val ≤ st'.epoch.val)
    (cls : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) → Cls ar1 ar2 st1.epoch.val (ubS st1) x)
    (room : ¬ st'.room > 0#i64) (pk : PendOK K lits ar1 st1 st') (ps : PendStable P' K) :
    GcMachAtK K Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ P' := by
  classical
  obtain ⟨E0, fv, live', hp', ag, ecm, ema, evn, opq, vw, hfv, hub, hval, rKept, rImm, rMoved, rCsr,
    liveV, unbLive, memEnv, mem, region, memSpCtx, kept, litsLive⟩ := m
  let fv2 : Nat → BitVec 64 := fun y => if K y then ρ y else fv y
  let live2 : Nat → Prop := fun y =>
    live' y ∧ (K y → ∃ w, (wArena ar1)[y]? = some w ∧ unbVal (ubS st1) w = true)
  have fvK : ∀ {x}, K x → fv2 x = ρ x := fun h => if_pos h
  have fvn : ∀ {x}, ¬ K x → fv2 x = fv x := fun h => if_neg h
  have fv2_eq_fv : ∀ x, StateNode st' x → fv2 x = fv x := by
    intro x hx
    by_cases hk : K x
    · rcases (pk x hk).1 with hv | ⟨j, hj⟩
      · exact absurd (.inl hx) ((pk x hk).2 hv).2.1
      · rw [fvK hk, hfv x (.Fresh j) (BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])) rfl]
    · exact fvn hk
  have fv2_eq_fv' : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) → fv2 x = fv x := by
    intro x hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact fv2_eq_fv x hx
    · by_cases hk : K b.val
      · rcases (pk b.val hk).1 with hv | ⟨j, hj⟩
        · exact absurd rfl (((pk b.val hk).2 hv).2.2.1 b hb)
        · rw [fvK hk, hfv b.val (.Fresh j) (BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])) rfl]
      · exact fvn hk
  have nKV : ∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → ¬ K x := by
    intro x hx w hw hv hk
    rcases (pk x hk).1 with hval' | ⟨j, hj⟩
    · exact ((pk x hk).2 hval').2.1 (.inl hx)
    · have hj' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj
      have hjw : (wArena ar2)[x]? = some (.Fresh j) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain hj' (by simp [decodeLeaf])
      rw [hjw] at hw; cases hw; simp [isValueNode] at hv
  have hfv2 : ∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv2 i = ρ i := by
    intro i w hw hnv
    by_cases h : K i
    · exact fvK h
    · rw [fvn h]; exact hfv i w hw hnv
  have hub2 : UnbKeep (wArena ar1) (ubS st1) fv2 ρ := by
    intro i w hw hu
    by_cases h : K i
    · exact fvK h
    · rw [fvn h]; exact hub i w hw hu
  -- a node the collected state names has the same new word
  have ev : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) →
      collectVal (wArena ar2) E0 ρ φ fv2 x = collectVal (wArena ar2) E0 ρ φ fv x := by
    intro x hx
    rcases cls x hx with hs | ⟨w, hw, h⟩
    · have hs' := Stable.ep_mono hep hs
      exact (stable_eval (wArena_prefix pre) wf hc.pv hc.fv ag hfv2 (fun _ => rfl) hub2 x hs').trans
        (stable_eval (wArena_prefix pre) wf hc.pv hc.fv ag hfv (fun _ => rfl) hub x hs').symm
    · unfold collectVal
      rw [BeamcProofs.CertCheck.Extend.ρx_new wf (Nat.zero_le _),
        BeamcProofs.CertCheck.Extend.ρx_new wf (Nat.zero_le _), hw]
      rcases h with hv | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have e := fv2_eq_fv' x hx
        cases w <;> first | exact e | (simp [isValueNode] at hv)
      · exact fv2_eq_fv' x hx
      · rfl
  refine ⟨E0, fv2, live2, fun y h => fvK h,
    ps E0 live' live2 (fun _ h => h.1) (fun _ h hk => ⟨h, fun k => absurd k hk⟩) hp', ag, ecm, ema, evn, opq, vw, hfv2, hub2, ?_, rKept, rImm,
    ?_, rCsr, fun x hx w hw hv => ⟨liveV x hx w hw hv, fun h => absurd h (nKV x hx w hw hv)⟩,
    fun x hx hs y w r hw hu => ⟨unbLive x hx hs y w r hw hu, fun _ => ⟨w, hw, hu⟩⟩, memEnv, ?_, ?_,
    ?_, ?_, ?_⟩
  · rintro i w hw hv ⟨hl, hk⟩
    obtain ⟨t, v, h1, h2⟩ := hval i w hw hv hl
    refine ⟨t, v, h1, ?_⟩
    by_cases h : K i
    · obtain ⟨w1, hw1, hu⟩ := hk h
      rw [fvK h, ← hub i w1 hw1 hu]; exact h2
    · rw [fvn h]; exact h2
  · intro e he hx
    rw [rMoved e he hx]
    exact (fv2_eq_fv _ (.inl ⟨e, he, rfl⟩)).symm
  · intro e he
    rw [ev _ (.inl (.inr (.inl ⟨e, he, .inl rfl⟩))), ev _ (.inl (.inr (.inl ⟨e, he, .inr rfl⟩)))]
    exact mem e he
  · refine ⟨region.stack, region.ctx, fun b k w _ hH => absurd hH.2.1 room, fun b k w hw ht => ?_,
      fun b k w hw hcur => ?_⟩
    · have hb : b ∈ st'.terms.val := by
        simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem ht.1
      rw [ev _ (.inl (.inr (.inr (.inr (.inr ⟨b, hb, rfl⟩)))))]
      exact region.term b k w hw ht
    · have hcb : b ∈ st'.ctx_slots.val := by
        unfold certcheck_mach.cursor_region_of at hcur
        split at hcur
        · obtain ⟨b1, hb1, hcur⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcur
          split at hcur
          · rename_i ht
            have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref st'.ctx_slots) b = ok true := by
              simpa [ht] using hb1
            simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem hb1t
          · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
        · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      rw [ev _ (.inr ⟨b, hcb, rfl⟩)]
      exact region.cursor b k w hw hcur
  · intro x b off0 hx hbo hbc
    rw [ev _ (.inl (.inr (.inl ⟨x, hx, .inl rfl⟩)))]
    exact memSpCtx x b off0 hx hbo hbc
  · intro p hp
    refine ⟨fun y r => ?_, (kept p hp).2⟩
    obtain ⟨w, hw, nl, hv, he⟩ := (kept p hp).1 y r
    refine ⟨w, hw, nl, fun h => (fvn fun hk => ?_).trans (hv h), he⟩
    rcases (pk y hk).1 with hval' | ⟨j, hj⟩
    · exact ((pk y hk).2 hval').2.2.2 p hp r
    · have hjw : (wArena ar1)[y]? = some (.Fresh j) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])
      rw [hjw] at hw; cases hw; simp [isValueNode] at h
  · intro p hp T g no sm wfT y hy hv
    refine ⟨litsLive p hp T g no sm wfT y hy hv, fun hk => ?_⟩
    obtain ⟨w, hw, -⟩ := (kept p hp).1 _ .refl
    rcases (pk y hk).1 with hval' | ⟨j, hj⟩
    · exact absurd (BeamcProofs.CertCheck.LiveStep.Reaches.down (wArena_prefix (pre.trans g.1)) wfT
        (List.getElem?_eq_some_iff.mp hw).1 hy)
        (((pk y hk).2 hval').2.2.2 p hp)
    · have hj' := BeamcProofs.CertCheck.AddSound.prefix_getElem? (pre.trans g.1) hj
      have hjw : (wArena T)[y]? = some (.Fresh j) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain hj' (by simp [decodeLeaf])
      rw [hjw] at hv; simp [isValueNode] at hv

/-- **`GcMachAt` with a predicate pinning `fv` on extra nodes** (e.g. moved `Fresh` nodes at a
collecting barrier whose registers were overwritten). -/
@[reducible] def GcMachAtMv (mv : Nat → Option (BitVec 64)) (Zn' : BeamcProofs.CertCheck.Region.Zones)
    (R R' : Reads) (hv' : BeamcProofs.Sim.HeapView) (lits : certcheck_word.Lits) (roots saved : Slice Loc)
    (ar1 : Arena) (st1 : MState) (ar2 : Arena) (st' : MState) (E : WEnv) (ρ : Nat → BitVec 64)
    (φ : Nat → FlagState) (P' : WEnv → Prop) : Prop :=
    ∃ (E0 : WEnv) (fv : Nat → BitVec 64) (live' : Nat → Prop),
      (∀ y w, mv y = some w → fv y = w) ∧ P' { E0 with live := live' } ∧
      EnvAgree (wArena ar1) st'.epoch.val E E0 ∧ E0.cmpMem = E.cmpMem ∧ E0.memAt = E.memAt ∧ E0.valNode = E.valNode ∧ OpqFree E0 ∧ E0.view.Le hv' ∧
      (∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i) ∧
      UnbKeep (wArena ar1) (ubS st1) fv ρ ∧
      (∀ i w, (wArena ar2)[i]? = some w → isValueNode w = true → live' i →
        ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v) ∧
      SavedKeep R R' roots saved ar1 st1 ∧
      (∀ e ∈ st'.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        (∃ c, (wArena ar1)[e.2.val]? = some (.Imm c) ∧
          c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) →
        R'.reg e.1.val = R.reg e.1.val) ∧
      (∀ e ∈ st'.regs.val, (∃ w, (wArena ar2)[e.2.val]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) → R'.reg e.1.val = fv e.2.val) ∧
      (∀ e ∈ st'.regs.val, ∀ k, (wArena ar2)[e.2.val]? = some (.Csr k) →
        R'.reg e.1.val = (E0.csr k.val).getD 0) ∧
      (∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → live' x) ∧
      (∀ x, StateNode st' x → Stable (wArena ar1) st1.epoch.val (ubS st1) x →
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1) (ubS st1) live' x) ∧
      E0.memAt.Opens st'.epoch.val R'.mem E0.view ∧
      (∀ e ∈ st'.mem.val, R'.mem.read64 (collectVal (wArena ar2) E0 ρ φ fv e.1.val) =
          collectVal (wArena ar2) E0 ρ φ fv e.2.2.val) ∧
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (collectEnv (wArena ar2) E0 ρ φ fv live') (collectVal (wArena ar2) E0 ρ φ fv) st' ∧
      BeamcProofs.CertCheck.Coh.MemSpCtx Zn' ar2 (collectVal (wArena ar2) E0 ρ φ fv) st'.mem.val ∧
      (∀ p ∈ lits.v.val, StableFv (wArena ar1) st'.epoch.val fv ρ p.1.val ∧
        CsrAgree (wArena ar1) E E0 p.1.val) ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL live' ar2 lits

/-- Like `GcMachPin`, with `GcMachAtMv` as its conclusion. -/
def GcMachPinMv (mv : Nat → Option (BitVec 64)) (Zn Zn' : BeamcProofs.CertCheck.Region.Zones)
    (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView) (ma : BeamcProofs.SsaSym.W.Openings)
    (pin : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (lits : certcheck_word.Lits)
    (roots saved : Slice Loc) (ar1 : Arena) (st1 : MState) (ar2 : Arena) (st' : MState)
    (P P' : WEnv → Prop) : Prop :=
  Facts ar2 → Below (ar1, st1) → BeamcProofs.CertCheck.Region.RegionBelow st1 ar1.nodes.val.length →
  ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → Pinned pin ar1.nodes.val.length ρ → E.valNode = vn →
    E.memAt = ma → OpqFree E →
    BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
    LitsTrue ρ lits → BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
    GcMachAtMv mv Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ P'

/-- `GcMachAtK` with `mv` preserved on non-`K` nodes. -/
@[reducible] def GcMachAtKMv (K : Nat → Prop) (mv : Nat → Option (BitVec 64))
    (Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv' : BeamcProofs.Sim.HeapView)
    (lits : certcheck_word.Lits) (roots saved : Slice Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st' : MState) (E : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState)
    (P' : WEnv → Prop) : Prop :=
    ∃ (E0 : WEnv) (fv : Nat → BitVec 64) (live' : Nat → Prop),
      (∀ y, K y → fv y = ρ y) ∧ (∀ y w, ¬ K y → mv y = some w → fv y = w) ∧
      P' { E0 with live := live' } ∧
      EnvAgree (wArena ar1) st'.epoch.val E E0 ∧ E0.cmpMem = E.cmpMem ∧ E0.memAt = E.memAt ∧ E0.valNode = E.valNode ∧ OpqFree E0 ∧ E0.view.Le hv' ∧
      (∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i) ∧
      UnbKeep (wArena ar1) (ubS st1) fv ρ ∧
      (∀ i w, (wArena ar2)[i]? = some w → isValueNode w = true → live' i →
        ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v) ∧
      SavedKeep R R' roots saved ar1 st1 ∧
      (∀ e ∈ st'.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        (∃ c, (wArena ar1)[e.2.val]? = some (.Imm c) ∧
          c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) →
        R'.reg e.1.val = R.reg e.1.val) ∧
      (∀ e ∈ st'.regs.val, (∃ w, (wArena ar2)[e.2.val]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) → R'.reg e.1.val = fv e.2.val) ∧
      (∀ e ∈ st'.regs.val, ∀ k, (wArena ar2)[e.2.val]? = some (.Csr k) →
        R'.reg e.1.val = (E0.csr k.val).getD 0) ∧
      (∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → live' x) ∧
      (∀ x, StateNode st' x → Stable (wArena ar1) st1.epoch.val (ubS st1) x →
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1) (ubS st1) live' x) ∧
      E0.memAt.Opens st'.epoch.val R'.mem E0.view ∧
      (∀ e ∈ st'.mem.val, R'.mem.read64 (collectVal (wArena ar2) E0 ρ φ fv e.1.val) =
          collectVal (wArena ar2) E0 ρ φ fv e.2.2.val) ∧
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (collectEnv (wArena ar2) E0 ρ φ fv live') (collectVal (wArena ar2) E0 ρ φ fv) st' ∧
      BeamcProofs.CertCheck.Coh.MemSpCtx Zn' ar2 (collectVal (wArena ar2) E0 ρ φ fv) st'.mem.val ∧
      (∀ p ∈ lits.v.val, StableFv (wArena ar1) st'.epoch.val fv ρ p.1.val ∧
        CsrAgree (wArena ar1) E E0 p.1.val) ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL live' ar2 lits

/-- Like `GcMachAt.toK`, preserving `mv` on non-`K` nodes (where `fv2` agrees with `fv`). -/
theorem GcMachAtMv.toK {K : Nat → Prop} {mv : Nat → Option (BitVec 64)}
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads}
    {hv' : BeamcProofs.Sim.HeapView} {lits : certcheck_word.Lits} {roots saved : Slice Loc}
    {ar1 ar2 : Arena} {st1 st' : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {P' : WEnv → Prop} (m : GcMachAtMv mv Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ P')
    (hc : Coh Zn R ar1 st1 E ρ φ) (pre : ar1.nodes.val <+: ar2.nodes.val)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2)) (hep : st1.epoch.val ≤ st'.epoch.val)
    (cls : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) → Cls ar1 ar2 st1.epoch.val (ubS st1) x)
    (room : ¬ st'.room > 0#i64) (pk : PendOK K lits ar1 st1 st') (ps : PendStable P' K) :
    GcMachAtKMv K mv Zn' R R' hv' lits roots saved ar1 st1 ar2 st' E ρ φ P' := by
  classical
  obtain ⟨E0, fv, live', hmv, hp', ag, ecm, ema, evn, opq, vw, hfv, hub, hval, rKept, rImm, rMoved, rCsr,
    liveV, unbLive, memEnv, mem, region, memSpCtx, kept, litsLive⟩ := m
  let fv2 : Nat → BitVec 64 := fun y => if K y then ρ y else fv y
  let live2 : Nat → Prop := fun y =>
    live' y ∧ (K y → ∃ w, (wArena ar1)[y]? = some w ∧ unbVal (ubS st1) w = true)
  have fvK : ∀ {x}, K x → fv2 x = ρ x := fun h => if_pos h
  have fvn : ∀ {x}, ¬ K x → fv2 x = fv x := fun h => if_neg h
  have fv2_eq_fv : ∀ x, StateNode st' x → fv2 x = fv x := by
    intro x hx
    by_cases hk : K x
    · rcases (pk x hk).1 with hv | ⟨j, hj⟩
      · exact absurd (.inl hx) ((pk x hk).2 hv).2.1
      · rw [fvK hk, hfv x (.Fresh j) (BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])) rfl]
    · exact fvn hk
  have fv2_eq_fv' : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) → fv2 x = fv x := by
    intro x hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact fv2_eq_fv x hx
    · by_cases hk : K b.val
      · rcases (pk b.val hk).1 with hv | ⟨j, hj⟩
        · exact absurd rfl (((pk b.val hk).2 hv).2.2.1 b hb)
        · rw [fvK hk, hfv b.val (.Fresh j) (BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])) rfl]
      · exact fvn hk
  have nKV : ∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → ¬ K x := by
    intro x hx w hw hv hk
    rcases (pk x hk).1 with hval' | ⟨j, hj⟩
    · exact ((pk x hk).2 hval').2.1 (.inl hx)
    · have hj' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj
      have hjw : (wArena ar2)[x]? = some (.Fresh j) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain hj' (by simp [decodeLeaf])
      rw [hjw] at hw; cases hw; simp [isValueNode] at hv
  have hfv2 : ∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv2 i = ρ i := by
    intro i w hw hnv
    by_cases h : K i
    · exact fvK h
    · rw [fvn h]; exact hfv i w hw hnv
  have hub2 : UnbKeep (wArena ar1) (ubS st1) fv2 ρ := by
    intro i w hw hu
    by_cases h : K i
    · exact fvK h
    · rw [fvn h]; exact hub i w hw hu
  have ev : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) →
      collectVal (wArena ar2) E0 ρ φ fv2 x = collectVal (wArena ar2) E0 ρ φ fv x := by
    intro x hx
    rcases cls x hx with hs | ⟨w, hw, h⟩
    · have hs' := Stable.ep_mono hep hs
      exact (stable_eval (wArena_prefix pre) wf hc.pv hc.fv ag hfv2 (fun _ => rfl) hub2 x hs').trans
        (stable_eval (wArena_prefix pre) wf hc.pv hc.fv ag hfv (fun _ => rfl) hub x hs').symm
    · unfold collectVal
      rw [BeamcProofs.CertCheck.Extend.ρx_new wf (Nat.zero_le _),
        BeamcProofs.CertCheck.Extend.ρx_new wf (Nat.zero_le _), hw]
      rcases h with hv | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have e := fv2_eq_fv' x hx
        cases w <;> first | exact e | (simp [isValueNode] at hv)
      · exact fv2_eq_fv' x hx
      · rfl
  refine ⟨E0, fv2, live2, fun y h => fvK h, fun y w hnk hmw => (fvn hnk).trans (hmv y w hmw),
    ps E0 live' live2 (fun _ h => h.1) (fun _ h hk => ⟨h, fun k => absurd k hk⟩) hp', ag, ecm, ema, evn, opq, vw, hfv2, hub2, ?_, rKept, rImm,
    ?_, rCsr, fun x hx w hw hv => ⟨liveV x hx w hw hv, fun h => absurd h (nKV x hx w hw hv)⟩,
    fun x hx hs y w r hw hu => ⟨unbLive x hx hs y w r hw hu, fun _ => ⟨w, hw, hu⟩⟩, memEnv, ?_, ?_,
    ?_, ?_, ?_⟩
  · rintro i w hw hv ⟨hl, hk⟩
    obtain ⟨t, v, h1, h2⟩ := hval i w hw hv hl
    refine ⟨t, v, h1, ?_⟩
    by_cases h : K i
    · obtain ⟨w1, hw1, hu⟩ := hk h
      rw [fvK h, ← hub i w1 hw1 hu]; exact h2
    · rw [fvn h]; exact h2
  · intro e he hx
    rw [rMoved e he hx]
    exact (fv2_eq_fv _ (.inl ⟨e, he, rfl⟩)).symm
  · intro e he
    rw [ev _ (.inl (.inr (.inl ⟨e, he, .inl rfl⟩))), ev _ (.inl (.inr (.inl ⟨e, he, .inr rfl⟩)))]
    exact mem e he
  · refine ⟨region.stack, region.ctx, fun b k w _ hH => absurd hH.2.1 room, fun b k w hw ht => ?_,
      fun b k w hw hcur => ?_⟩
    · have hb : b ∈ st'.terms.val := by
        simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem ht.1
      rw [ev _ (.inl (.inr (.inr (.inr (.inr ⟨b, hb, rfl⟩)))))]
      exact region.term b k w hw ht
    · have hcb : b ∈ st'.ctx_slots.val := by
        unfold certcheck_mach.cursor_region_of at hcur
        split at hcur
        · obtain ⟨b1, hb1, hcur⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcur
          split at hcur
          · rename_i ht
            have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref st'.ctx_slots) b = ok true := by
              simpa [ht] using hb1
            simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem hb1t
          · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
        · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      rw [ev _ (.inr ⟨b, hcb, rfl⟩)]
      exact region.cursor b k w hw hcur
  · intro x b off0 hx hbo hbc
    rw [ev _ (.inl (.inr (.inl ⟨x, hx, .inl rfl⟩)))]
    exact memSpCtx x b off0 hx hbo hbc
  · intro p hp
    refine ⟨fun y r => ?_, (kept p hp).2⟩
    obtain ⟨w, hw, nl, hv, he⟩ := (kept p hp).1 y r
    refine ⟨w, hw, nl, fun h => (fvn fun hk => ?_).trans (hv h), he⟩
    rcases (pk y hk).1 with hval' | ⟨j, hj⟩
    · exact ((pk y hk).2 hval').2.2.2 p hp r
    · have hjw : (wArena ar1)[y]? = some (.Fresh j) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain hj (by simp [decodeLeaf])
      rw [hjw] at hw; cases hw; simp [isValueNode] at h
  · intro p hp T g no sm wfT y hy hv
    refine ⟨litsLive p hp T g no sm wfT y hy hv, fun hk => ?_⟩
    obtain ⟨w, hw, -⟩ := (kept p hp).1 _ .refl
    rcases (pk y hk).1 with hval' | ⟨j, hj⟩
    · exact absurd (BeamcProofs.CertCheck.LiveStep.Reaches.down (wArena_prefix (pre.trans g.1)) wfT
        (List.getElem?_eq_some_iff.mp hw).1 hy)
        (((pk y hk).2 hval').2.2.2 p hp)
    · have hj' := BeamcProofs.CertCheck.AddSound.prefix_getElem? (pre.trans g.1) hj
      have hjw : (wArena T)[y]? = some (.Fresh j) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain hj' (by simp [decodeLeaf])
      have := BeamcProofs.CertCheck.LiveStep.Reaches.down (wArena_prefix (pre.trans g.1)) wfT
        (List.getElem?_eq_some_iff.mp hw).1 hy
      rw [hjw] at hv; simp [isValueNode] at hv

section classify

variable {ar1 ar2 : Arena} (pre : ar1.nodes.val <+: ar2.nodes.val)
  (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2))
  (nf : ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd → ∃ f, nd = .Fresh f)

include pre wf nf in
/-- A node stable in the collected arena: stable in the base, or a new `Fresh`. -/
theorem cls_stable {ep x : Nat} (h : Stable (wArena ar2) ep ub x) : Cls ar1 ar2 ep ub x := by
  have preW := wArena_prefix pre
  by_cases hx : x < (wArena ar1).length
  · exact .inl (Stable.down preW wf hx h)
  · obtain ⟨w, hw, -, -, -, -⟩ := h x .refl
    have hl : ar1.nodes.val.length ≤ x := by simpa [wArena] using hx
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hw
    obtain ⟨nd, hnd, rfl⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨f, rfl⟩ := nf x hl nd hnd
    exact .inr ⟨_, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hnd]; rfl,
      .inr (.inl ⟨f, rfl⟩)⟩

/-- A `Keep` node: a value node or an entry word, or stable. -/
theorem keep_cls {ar : Arena} {ep : Nat} {st : MState} {en : Bool} {roots saved : Slice Loc}
    {e : U32 × U32} (h : Keep ar ep st en roots saved e) :
    (∃ w, (wArena ar)[e.2.val]? = some w ∧ (isValueNode w = true ∨ ∃ k, w = .Csr k)) ∨
      Stable (wArena ar) ep (ubS st) e.2.val := by
  rcases h with ⟨k, hk, -, -⟩ | ⟨-, w, hw, hv, -⟩ | ⟨-, c, hc, -⟩ | ⟨-, -, hs⟩
  · exact .inl ⟨_, hk, .inr ⟨k, rfl⟩⟩
  · exact .inl ⟨w, hw, .inl hv⟩
  · exact .inr (stable_leaf hc rfl rfl rfl)
  · exact .inr hs

include pre wf nf in
/-- A register node after the register loop. -/
theorem cls_reg {ep : Nat} {st : MState} {en : Bool} {roots saved : Slice Loc} {e0 e : U32 × U32}
    (h : RegOK ar1 ar2 ep st en roots saved e0 e) (no : ar2.overflow = false) :
    Cls ar1 ar2 ep (ubS st) e.2.val := by
  obtain ⟨-, ⟨-, hk⟩ | hf⟩ := h
  · rcases keep_cls hk with ⟨w, hw, hv | hc⟩ | hs
    · exact .inr ⟨w, hw, .inl hv⟩
    · exact .inr ⟨w, hw, .inr (.inr hc)⟩
    · exact cls_stable pre wf nf hs
  · obtain ⟨-, k, hk⟩ := hf no
    exact .inr ⟨_, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl,
      .inr (.inl ⟨k, rfl⟩)⟩

include pre in
/-- A carried word's address and word. -/
theorem cls_carry {R : Reads} {st1 : MState} {en : Bool} {roots : Slice Loc} {e : U32 × U8 × U32}
    (homes : HomesStable ar1 st1) (no1 : ar1.overflow = false) (no2 : ar2.overflow = false)
    (h : CarryOK R ar1 st1 en roots e ar2) :
    Cls ar1 ar2 st1.epoch.val (ubS st1) e.1.val ∧ Cls ar1 ar2 st1.epoch.val (ubS st1) e.2.2.val := by
  have preW := wArena_prefix pre
  rcases h with ⟨ha, -, -, -, -, -, w, hw, hv, -⟩ | ⟨-, -, ⟨r, hr, hne, hn⟩, -⟩ | ⟨-, -, -, -, ha, -, -, hvs⟩ | ⟨-, ha, -, -, hfr⟩
  · exact ⟨.inl ha.1, .inr ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, .inl hv⟩⟩
  · obtain ⟨r', hm⟩ := csr_home_slot_mem hr hne
    exact ⟨.inl (homes r' e.1 hm), .inr ⟨_, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW (hn no1),
      .inr (.inr ⟨_, rfl⟩)⟩⟩
  · refine ⟨.inl ha, ?_⟩
    rcases hvs no1 with ⟨hv, -⟩ | ⟨hs, -⟩
    · obtain ⟨w, hw⟩ : ∃ w, (wArena ar1)[e.2.2.val]? = some w := by
        cases hq : (wArena ar1)[e.2.2.val]? with
        | none => rw [hq] at hv; cases hv
        | some w => exact ⟨w, rfl⟩
      have hvw : isValueNode w = true := by rw [hw] at hv; simpa using hv
      exact .inr ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, .inl hvw⟩
    · exact .inl hs
  · obtain ⟨-, -, f, hf⟩ := hfr no2
    exact ⟨.inl ha.1, .inr ⟨.Fresh f, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hf]; rfl,
      .inr (.inl ⟨f, rfl⟩)⟩⟩

end classify

/-- From a register entry to `RegOK` by its index. -/
theorem regOK_of_mem {ar1 ar2 : Arena} {ep : Nat} {st : MState} {en : Bool}
    {roots saved : Slice Loc} {st1 : MState}
    {v : alloc.vec.Vec (U32 × U32)} (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 ep st en roots saved st1.regs.val[j] v.val[j]) {e : U32 × U32} (he : e ∈ v.val) :
    ∃ e0 ∈ st1.regs.val, RegOK ar1 ar2 ep st en roots saved e0 e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact ⟨_, List.getElem_mem (hlen ▸ hj), hreg j (hlen ▸ hj) hj⟩

/-- A carried word is 8 bytes wide. -/
theorem carry8 {R : Reads} {ar ar2 : Arena} {st : MState} {en : Bool} {roots : Slice Loc}
    (w8 : Slots8 roots) {e : U32 × U8 × U32}
    (h : CarryOK R ar st en roots e ar2) : e.2.1 = 8#u8 := by
  rcases h with ⟨-, -, -, ad, hm, -⟩ | ⟨h8, -⟩ | ⟨-, h8, -⟩ | ⟨h8, -⟩
  · exact w8 ad _ hm
  · exact h8
  · exact h8
  · exact h8

theorem no_back {a b : Arena} (ov : a.overflow = true → b.overflow = true) (no : b.overflow = false) :
    a.overflow = false := by
  cases hh : a.overflow
  · rfl
  · rw [ov hh] at no; cases no

set_option maxHeartbeats 3000000 in
/-- **The collection proper keeps `CohAt`** (before the heap register read). -/
theorem cohAtP_gcState {P P' : WEnv → Prop} (hP' : FrameStable P') (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState} {en : Bool}
    {roots saved : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (C : alloc.vec.Vec U32 := st1.ctx_slots)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots)
    (homes : HomesStable ar1 st1)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2)
    (g12 : FreshGrow ar1 ar2)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e))
    (hC : ∀ e ∈ C.val, e ∈ st1.ctx_slots.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e)
    (her : er.val = v.val) (hep : st1.epoch.val ≤ ep.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z Mv Pa C))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {hv' : BeamcProofs.Sim.HeapView}
    (mach : GcMachPin Zn Zn' R R' hv hv' ma pin vn lits roots saved ar1 st1 ar2
      (gcState st1 v carry ep er T G Z Mv Pa C) P P') :
    CohAtP P' Zn' R' hv' cm ma vn (fun _ => none) lits (ar2, gcState st1 v carry ep er T G Z Mv Pa C) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, vk⟩ := fa
  obtain ⟨pre, ov12, nf0⟩ := g12
  have nf := nf0 no
  have no1 := no_back ov12 no
  obtain ⟨E0, fv, live', hp', ag, ecm0, ema0, evn0, opq0, vw0, hfv, hub, hval, rKept, rImm, rMoved, rCsr, liveV, unbLive,
    memEnv, mem, region, memSpCtx, kept', litsLive⟩ := mach ⟨wf, fu, no, sm, vk⟩ ba rb E ρ φ hc hp pn evn ema opq cv lt ll vw
  set st' := gcState st1 v carry ep er T G Z Mv Pa C
  have regCls : ∀ e ∈ v.val, Cls ar1 ar2 st1.epoch.val (ubS st1) e.2.val := fun e he => by
    obtain ⟨e0, -, hok⟩ := regOK_of_mem hlen hreg he
    exact cls_reg pre wf nf hok no
  have heldCls : ∀ x, Held ar2 st1.epoch.val (ubS st1) v.val carry.val x →
      Cls ar1 ar2 st1.epoch.val (ubS st1) x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry pre homes no1 no (hcar e he)).2
    · exact cls_stable pre wf nf hs
  have nodeCls : ∀ x, StateNode st' x → Cls ar1 ar2 st1.epoch.val (ubS st1) x := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact regCls e he
    · exact (cls_carry pre homes no1 no (hcar e he)).1
    · exact (cls_carry pre homes no1 no (hcar e he)).2
    · exact heldCls _ (hG e he)
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact regCls e he'
    · rcases hT t ht with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact regCls e he
      · exact (cls_carry pre homes no1 no (hcar e he)).2
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar1) ep.val (ubS st1) x ∧ R'.reg r = R.reg r ∧ RegHolds st1 r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar2)[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar2)[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0) := by
    rintro r x ⟨e, he, rfl, rfl⟩
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · have hb : e0.2.val < ar1.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
      have hx : e.2.val < (wArena ar1).length := by rw [h2]; simpa [wArena] using hb
      have hold : RegHolds st1 e.1.val e.2.val := ⟨e0, he0, by rw [h1], by rw [h2]⟩
      rcases hk with ⟨k, hk, -, -⟩ | ⟨-, w, hw, hv, -⟩ | ⟨hr, cc, hcc, himm⟩ | ⟨hk, hnr, hs⟩
      · exact .inr (.inr ⟨k, hk, rCsr e he k hk⟩)
      · exact .inr (.inl ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩)
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm cc) := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pre) hx]; exact hcc
        exact .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e he hr ⟨cc, hcc1, himm⟩, hold⟩
      · have hs1 := Stable.down (wArena_prefix pre) wf hx hs
        exact .inl ⟨Stable.ep_mono hep hs1,
          rKept e ((Prod.ext h1 h2 : e = e0) ▸ he0) hk hnr hs1, hold⟩
    · obtain ⟨-, k, hk⟩ := hf no
      have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr (.inl ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩)
  -- the cover
  have live : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st' x →
      (Stable (wArena ar1) ep.val (ubS st1) x ∧
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1) (ubS st1) live' x) ∨
      ∃ w, (wArena ar2)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x hx with hs | ⟨w, hw, hv | hk | hk⟩
      · exact .inl ⟨Stable.ep_mono hep hs, unbLive x hx hs⟩
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr (.inl hk)⟩
      · exact .inr ⟨w, hw, .inr (.inr hk)⟩
    · exact absurd rfl hne
  exact BeamcProofs.CertCheck.WalkGc.cohAtP_collect hP' hc pre wf fu no sm E0 ag opq0 fv live' hfv hub
    hval regs rfl memEnv (fun e he => ⟨carry8 w8 (hcar e he), mem e he⟩) region memSpCtx
    (by show (alloc.vec.Vec.len carry).val ≤ carry.val.length; simp [alloc.vec.Vec.len])
    sia live lb lt kept' litsLive vw0 ci.2 (ecm0.trans ecm) (ema0.trans ema) (evn0.trans evn) hp'

set_option maxHeartbeats 3000000 in
/-- **The collection proper keeps the pins of the pending results `Pend`** (`GcMachAt.toK`,
`PendOK`; BAR-RES-REPR). -/
theorem cohAtP_gcState_keepPend {P P' : WEnv → Prop} (hP' : FrameStable P') (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState} {en : Bool}
    {roots saved : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (C : alloc.vec.Vec U32 := st1.ctx_slots)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots)
    (homes : HomesStable ar1 st1)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2)
    (g12 : FreshGrow ar1 ar2)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e))
    (hC : ∀ e ∈ C.val, e ∈ st1.ctx_slots.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e)
    (her : er.val = v.val) (hep : st1.epoch.val ≤ ep.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z Mv Pa C))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {hv' : BeamcProofs.Sim.HeapView}
    (Pend : Nat → Prop) [DecidablePred Pend]
    (mach : GcMachPin Zn Zn' R R' hv hv' ma pin vn lits roots saved ar1 st1 ar2
      (gcState st1 v carry ep er T G Z Mv Pa C) P P')
    (pok : PendOK Pend lits ar1 st1 (gcState st1 v carry ep er T G Z Mv Pa C)) (ps : PendStable P' Pend) :
    CohAtP P' Zn' R' hv' cm ma vn (fun x => if Pend x then pin x else none) lits
      (ar2, gcState st1 v carry ep er T G Z Mv Pa C) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  obtain ⟨wf, fu, no, sm, vk⟩ := fa
  obtain ⟨pre, ov12, nf0⟩ := g12
  have nf := nf0 no
  have no1 := no_back ov12 no
  set st' := gcState st1 v carry ep er T G Z Mv Pa C
  have regCls : ∀ e ∈ v.val, Cls ar1 ar2 st1.epoch.val (ubS st1) e.2.val := fun e he => by
    obtain ⟨e0, -, hok⟩ := regOK_of_mem hlen hreg he
    exact cls_reg pre wf nf hok no
  have heldCls : ∀ x, Held ar2 st1.epoch.val (ubS st1) v.val carry.val x →
      Cls ar1 ar2 st1.epoch.val (ubS st1) x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry pre homes no1 no (hcar e he)).2
    · exact cls_stable pre wf nf hs
  have nodeCls : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) →
      Cls ar1 ar2 st1.epoch.val (ubS st1) x := by
    rintro x ((⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact regCls e he
    · exact (cls_carry pre homes no1 no (hcar e he)).1
    · exact (cls_carry pre homes no1 no (hcar e he)).2
    · exact heldCls _ (hG e he)
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact regCls e he'
    · rcases hT t ht with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact regCls e he
      · exact (cls_carry pre homes no1 no (hcar e he)).2
    · rcases (hC b hb).2 with ⟨-, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩
      · exact regCls e he
      · exact (cls_carry pre homes no1 no (hcar e he)).2
  obtain ⟨E0, fv, live', keep, hp', ag, ecm0, ema0, evn0, opq0, vw0, hfv, hub, hval, rKept, rImm, rMoved, rCsr, liveV, unbLive,
    memEnv, mem, region, memSpCtx, kept', litsLive⟩ :=
    (mach ⟨wf, fu, no, sm, vk⟩ ba rb E ρ φ hc hp pn evn ema opq cv lt ll vw).toK hc pre wf hep
      nodeCls (by show ¬ (0#i64 : I64) > 0#i64; decide) pok ps
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar1) ep.val (ubS st1) x ∧ R'.reg r = R.reg r ∧ RegHolds st1 r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar2)[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar2)[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0) := by
    rintro r x ⟨e, he, rfl, rfl⟩
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · have hb : e0.2.val < ar1.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
      have hx : e.2.val < (wArena ar1).length := by rw [h2]; simpa [wArena] using hb
      have hold : RegHolds st1 e.1.val e.2.val := ⟨e0, he0, by rw [h1], by rw [h2]⟩
      rcases hk with ⟨k, hk, -, -⟩ | ⟨-, w, hw, hv, -⟩ | ⟨hr, cc, hcc, himm⟩ | ⟨hk, hnr, hs⟩
      · exact .inr (.inr ⟨k, hk, rCsr e he k hk⟩)
      · exact .inr (.inl ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩)
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm cc) := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pre) hx]; exact hcc
        exact .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e he hr ⟨cc, hcc1, himm⟩, hold⟩
      · have hs1 := Stable.down (wArena_prefix pre) wf hx hs
        exact .inl ⟨Stable.ep_mono hep hs1,
          rKept e ((Prod.ext h1 h2 : e = e0) ▸ he0) hk hnr hs1, hold⟩
    · obtain ⟨-, k, hk⟩ := hf no
      have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr (.inl ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩)
  -- the cover
  have live : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st' x →
      (Stable (wArena ar1) ep.val (ubS st1) x ∧
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar1) (ubS st1) live' x) ∨
      ∃ w, (wArena ar2)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x (.inl hx) with hs | ⟨w, hw, hv | hk | hk⟩
      · exact .inl ⟨Stable.ep_mono hep hs, unbLive x hx hs⟩
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr (.inl hk)⟩
      · exact .inr ⟨w, hw, .inr (.inr hk)⟩
    · exact absurd rfl hne
  exact BeamcProofs.CertCheck.WalkGc.cohAtP_collect_keepPend hP' hc pre wf fu no sm E0 ag opq0 fv live' hfv hub
    hval regs rfl memEnv (fun e he => ⟨carry8 w8 (hcar e he), mem e he⟩) region memSpCtx
    (by show (alloc.vec.Vec.len carry).val ≤ carry.val.length; simp [alloc.vec.Vec.len])
    sia live lb lt kept' litsLive vw0 ci.2 (ecm0.trans ecm) (ema0.trans ema) (evn0.trans evn) hp'
    Pend (fun y w _ hw => pn y w hw) (fun y hy => (pok y hy).1) keep

/-- `cohAtP_gcState` at `True`. -/
theorem cohAt_gcState (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState} {en : Bool}
    {roots saved : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (C : alloc.vec.Vec U32 := st1.ctx_slots)
    (c : CohAt Zn R hv cm ma vn pin lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots)
    (homes : HomesStable ar1 st1)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2)
    (g12 : FreshGrow ar1 ar2)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e))
    (hC : ∀ e ∈ C.val, e ∈ st1.ctx_slots.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e)
    (her : er.val = v.val) (hep : st1.epoch.val ≤ ep.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z Mv Pa C))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {hv' : BeamcProofs.Sim.HeapView}
    (mach : GcMachPin Zn Zn' R R' hv hv' ma pin vn lits roots saved ar1 st1 ar2
      (gcState st1 v carry ep er T G Z Mv Pa C) (fun _ => True) (fun _ => True)) :
    CohAt Zn' R' hv' cm ma vn (fun _ => none) lits (ar2, gcState st1 v carry ep er T G Z Mv Pa C) :=
  (cohAtP_gcState frameStable_true R R' C c.toP fa w8 homes hcar g12 hlen hreg hG hT hC her hep sia mach).toCohAt

/-- `reg_get` moves along `SStep`. -/
theorem sstep_regGet {ar ar' : Arena} {st st' : MState} {rg r : U32}
    (hg : certcheck_mach.reg_get ar st rg = ok (r, ar', st')) : SStep (ar, st) (ar', st') := by
  have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
  refine ⟨hs, fun ba ho => ?_⟩
  obtain ⟨srt, e⟩ := BeamcProofs.CertCheck.RegFile.reg_get_spec ba.1 hg
  rcases e with ⟨-, e, -⟩ | ⟨hf, hno, est, iff⟩
  · exact (sstep_same hs e).2 ba ho
  obtain ⟨hid, hnodes⟩ := fresh_node hf ho
  have hlen : ar'.nodes.val.length = ar.nodes.val.length + 1 := by rw [hnodes]; simp
  have hnf : NewFresh (ar, st) (ar', st') r.val := ⟨by simp [hid], ⟨ar'.fresh, by
    show ar'.nodes.val[r.val]? = _
    rw [hnodes, hid]; simp⟩⟩
  have hfl : st'.flags = st.flags := by rw [est]
  refine ⟨⟨srt, fun r' y hy => ?_, ?_⟩, fun r' y hy => ?_, fun r1 r2 y h1 h2 hy => ?_,
    fun hne => absurd hfl hne⟩
  · rcases (iff r' y).mp hy with ⟨-, rfl⟩ | hy
    · show r.val < ar'.nodes.val.length; omega
    · have := ba.2.1 r' y hy; dsimp only at this; show y < ar'.nodes.val.length; omega
  · show st'.flags = _ ∨ st'.flags.val < ar'.nodes.val.length
    rw [hfl]; rcases ba.2.2 with h | h
    · exact .inl h
    · dsimp only at h; exact .inr (by omega)
  · rcases (iff r' y).mp hy with ⟨-, rfl⟩ | hy
    · exact .inr hnf
    · exact .inl hy
  · have old : ∀ q, ¬ RegHolds st q y := fun q hq => by
      have := ba.2.1 q y hq; dsimp only at this; simp at hy; omega
    rcases (iff r1 y).mp h1 with ⟨e1, -⟩ | h1
    · rcases (iff r2 y).mp h2 with ⟨e2, -⟩ | h2
      · rw [e1, e2]
      · exact absurd h2 (old r2)
    · exact absurd h1 (old r1)

/-- Setting the heap region (`heap0`, `room`) keeps `CohAt` given the new region facts. -/
theorem cohAtP_heapSet {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) {ar : Arena} {st : MState} {h0 : U32} {rm : I64}
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (sia : InArena (ar, { st with heap0 := h0, room := rm }))
    (reg : ∀ E ρ φ, Coh Zn R ar st E ρ φ →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ { st with heap0 := h0, room := rm }) :
    CohAtP P Zn R hv cm ma vn pin lits (ar, { st with heap0 := h0, room := rm }) := by
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  exact ⟨sia.1, sia.2.1, sia.2.2, lb, E, ρ, φ,
    ⟨hc.pv, hc.fv, ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts, hc.hm.view⟩, hc.noOvf, hc.small, hc.mem8,
      reg E ρ φ hc, hc.memSpCtx⟩, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩

/-- `cohAtP_heapSet` at `True`. -/
theorem cohAt_heapSet (R : Reads) {ar : Arena} {st : MState} {h0 : U32} {rm : I64}
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (sia : InArena (ar, { st with heap0 := h0, room := rm }))
    (reg : ∀ E ρ φ, Coh Zn R ar st E ρ φ →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ { st with heap0 := h0, room := rm }) :
    CohAt Zn R hv cm ma vn pin lits (ar, { st with heap0 := h0, room := rm }) :=
  (cohAtP_heapSet (P := fun _ => True) frameStable_true R c.toP sia reg).toCohAt

/-- **The collected state is in its arena.** -/
theorem inArena_gcState {ar1 ar2 : Arena} {st1 : MState} {en : Bool}
    {roots saved : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (C : alloc.vec.Vec U32 := st1.ctx_slots)
    {R : Reads} (ia : InArena (ar1, st1)) (homes : HomesStable ar1 st1) (no : ar2.overflow = false)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2) (g12 : FreshGrow ar1 ar2)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hT : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e) ∨
      ∃ reg ∈ v.val, reg.2 = e)
    (hC : ∀ e ∈ C.val, e ∈ st1.ctx_slots.val) :
    InArena (ar2, gcState st1 v carry ep er T G Z Mv Pa C) := by
  obtain ⟨⟨srt, rb1, -⟩, -, rb⟩ := ia
  have pre := g12.1
  have hl := pre.length_le
  have no1 := no_back g12.2.1 no
  have inA : ∀ {A : WArena} {ep x : Nat} {ub : Nat → Bool}, Stable A ep ub x → x < A.length := fun hs => by
    obtain ⟨w, hw, -, -, -, -⟩ := hs _ .refl
    exact (List.getElem?_eq_some_iff.mp hw).1
  refine ⟨⟨?_, ?_, .inl rfl⟩, ?_, ⟨fun h => by simp [gcState] at h, ?_, ?_⟩⟩
  · show List.Pairwise (fun a b => a.1.val < b.1.val) v.val
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have k1 := (hreg a (hlen ▸ ha) ha).1
    have k2 := (hreg b (hlen ▸ hb) hb).1
    rw [k1, k2]
    exact BeamcProofs.CertCheck.RegFile.sorted_lt srt _ _ hab
  · rintro r x ⟨e, he, -, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, ⟨h2, -⟩ | hf⟩ := hreg j (hlen ▸ hj) hj
    · show (v.val[j]).2.val < ar2.nodes.val.length
      rw [h2]
      exact lt_of_lt_of_le (rb1 _ _ ⟨_, List.getElem_mem (hlen ▸ hj), rfl, rfl⟩) hl
    · obtain ⟨-, k, hk⟩ := hf no
      exact (List.getElem?_eq_some_iff.mp hk).1
  · intro e he
    have inW : ∀ {x : Nat} {w : WNode}, (wArena ar1)[x]? = some w → x < ar2.nodes.val.length := by
      intro x w hw
      have := (List.getElem?_eq_some_iff.mp hw).1
      simp only [wArena, List.length_map] at this
      omega
    rcases hcar e he with ⟨ha, -, -, -, -, -, w, hw, -⟩ | ⟨-, -, ⟨r, hr, hne, hn⟩, -⟩ | ⟨-, -, -, -, hst, -, -, hvs⟩ | ⟨-, ha, -, -, hfr⟩
    · have a1 := inA ha.1
      simp only [wArena, List.length_map] at a1
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, inW hw⟩
    · obtain ⟨r', hm⟩ := csr_home_slot_mem hr hne
      have a1 := inA (homes r' e.1 hm)
      simp only [wArena, List.length_map] at a1
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, inW (hn no1)⟩
    · have a1 := inA hst
      simp only [wArena, List.length_map] at a1
      have a2 : e.2.2.val < ar2.nodes.val.length := by
        rcases hvs no1 with ⟨hv, -⟩ | ⟨hsv, -⟩
        · cases hw : (wArena ar1)[e.2.2.val]? with
          | none => simp [hw] at hv
          | some w => exact inW hw
        · have := inA hsv; simp only [wArena, List.length_map] at this; omega
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, a2⟩
    · have a1 := inA ha.1
      simp only [wArena, List.length_map] at a1
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, (hfr no).2.1⟩
  · intro t ht
    rcases hT t ht with ⟨hmem, -⟩ | ⟨reg, hreg', rfl⟩
    · exact lt_of_lt_of_le (rb.2.1 t hmem) hl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hreg'
      obtain ⟨-, ⟨h2, -⟩ | hf⟩ := hreg j (hlen ▸ hj) hj
      · rw [h2]
        exact lt_of_lt_of_le (rb1 _ _ ⟨_, List.getElem_mem (hlen ▸ hj), rfl, rfl⟩) hl
      · obtain ⟨-, k, hk⟩ := hf no
        exact (List.getElem?_eq_some_iff.mp hk).1
  · intro b hb
    exact lt_of_lt_of_le (rb.2.2 b (hC b hb)) hl

set_option maxHeartbeats 3000000 in
/-- **An accepted `apply_gc` keeps `CohAt`**: the checker's half of the walk's `Gc` step. The
collection's states are exhibited (`GcOut`); given the machine's half there (`GcMachPin`), the new
heap region on the heap register path (`HeapPrem`), 8-byte slots and GC-stable CSR homes,
`CohAt` holds after. -/
theorem moved_reg_of_upTo {st1 : MState} {v : alloc.vec.Vec (U32 × U32)} {roots : Slice Loc}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (recd : BeamcProofs.CertCheck.ApplyGcSpec.Recorded st1 v.val roots Mv Pa)
    (hMv : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val)
    {ep' w k : U32} (hep' : ep'.val = st1.epoch.val + 1) (hm : (ep', w, k) ∈ Mv.val) :
    ∃ reg ∈ v.val, reg.2 = k := by
  obtain ⟨-, nw, hnw, hall⟩ := recd
  rw [hnw] at hm
  rcases List.mem_append.mp hm with hm | hm
  · have := hMv _ hm; dsimp only at this; omega
  · rcases hall _ hm with ⟨-, -, j, -, hj', -, hreg, -⟩ | hfalse
    · exact ⟨v.val[j], List.getElem_mem hj', hreg⟩
    · exact False.elim hfalse

/-- Like `moved_reg_of_upTo`, for a collection whose `Recorded` also permits uncarried 8-byte root
stack slots (`SlotNameOf`). -/
theorem moved_held_of_upTo {R : Reads} {ar1 ar2 : Arena} {st1 : MState}
    {v : alloc.vec.Vec (U32 × U32)} {roots : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    (recd : BeamcProofs.CertCheck.ApplyGcSpec.Recorded st1 v.val roots Mv Pa
      (fun m => BeamcProofs.CertCheck.ApplyGcSpec.SlotNameOf R ar1 st1 roots carry.val m ar2))
    (hMv : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val)
    {ep' w k : U32} (hep' : ep'.val = st1.epoch.val + 1) (hm : (ep', w, k) ∈ Mv.val) :
    (∃ reg ∈ v.val, reg.2 = k) ∨ (∃ c ∈ carry.val, c.2.2 = k) := by
  obtain ⟨-, nw, hnw, hall⟩ := recd
  rw [hnw] at hm
  rcases List.mem_append.mp hm with hm | hm
  · have := hMv _ hm; dsimp only at this; omega
  · rcases hall _ hm with ⟨-, -, j, -, hj', -, hreg, -⟩ | ⟨-, -, -, -, u, -, -, hc⟩
    · exact .inl ⟨v.val[j], List.getElem_mem hj', hreg⟩
    · exact .inr ⟨(u.1, 8#u8, k), hc, rfl⟩

/-- Like `inArena_gcState`, also allowing terms held in a carried slot. -/
theorem inArena_gcState_held {ar1 ar2 : Arena} {st1 : MState} {en : Bool}
    {roots saved : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {Mv : alloc.vec.Vec (U32 × U32 × U32)} {Pa : alloc.vec.Vec certcheck_mach.Past}
    {C : alloc.vec.Vec U32}
    {R : Reads} (ia : InArena (ar1, st1)) (homes : HomesStable ar1 st1) (no : ar2.overflow = false)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 en roots e ar2) (g12 : FreshGrow ar1 ar2)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hT : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e) ∨
      (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e))
    (hC : ∀ e ∈ C.val, e ∈ st1.ctx_slots.val) :
    InArena (ar2, gcState st1 v carry ep er T G Z Mv Pa C) := by
  obtain ⟨⟨srt, rb1, -⟩, -, rb⟩ := ia
  have pre := g12.1
  have hl := pre.length_le
  have no1 := no_back g12.2.1 no
  have inA : ∀ {A : WArena} {ep x : Nat} {ub : Nat → Bool}, Stable A ep ub x → x < A.length := fun hs => by
    obtain ⟨w, hw, -, -, -, -⟩ := hs _ .refl
    exact (List.getElem?_eq_some_iff.mp hw).1
  have carry_in : ∀ e ∈ carry.val, e.1.val < ar2.nodes.val.length ∧ e.2.2.val < ar2.nodes.val.length := by
    intro e he
    have inW : ∀ {x : Nat} {w : WNode}, (wArena ar1)[x]? = some w → x < ar2.nodes.val.length := by
      intro x w hw
      have := (List.getElem?_eq_some_iff.mp hw).1
      simp only [wArena, List.length_map] at this
      omega
    rcases hcar e he with ⟨ha, -, -, -, -, -, w, hw, -⟩ | ⟨-, -, ⟨r, hr, hne, hn⟩, -⟩ | ⟨-, -, -, -, hst, -, -, hvs⟩ | ⟨-, ha, -, -, hfr⟩
    · have a1 := inA ha.1
      simp only [wArena, List.length_map] at a1
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, inW hw⟩
    · obtain ⟨r', hm⟩ := csr_home_slot_mem hr hne
      have a1 := inA (homes r' e.1 hm)
      simp only [wArena, List.length_map] at a1
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, inW (hn no1)⟩
    · have a1 := inA hst
      simp only [wArena, List.length_map] at a1
      have a2 : e.2.2.val < ar2.nodes.val.length := by
        rcases hvs no1 with ⟨hv, -⟩ | ⟨hsv, -⟩
        · cases hw : (wArena ar1)[e.2.2.val]? with
          | none => simp [hw] at hv
          | some w => exact inW hw
        · have := inA hsv; simp only [wArena, List.length_map] at this; omega
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, a2⟩
    · have a1 := inA ha.1
      simp only [wArena, List.length_map] at a1
      exact ⟨by show e.1.val < ar2.nodes.val.length; omega, (hfr no).2.1⟩
  refine ⟨⟨?_, ?_, .inl rfl⟩, carry_in, ⟨fun h => by simp [gcState] at h, ?_, ?_⟩⟩
  · show List.Pairwise (fun a b => a.1.val < b.1.val) v.val
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have k1 := (hreg a (hlen ▸ ha) ha).1
    have k2 := (hreg b (hlen ▸ hb) hb).1
    rw [k1, k2]
    exact BeamcProofs.CertCheck.RegFile.sorted_lt srt _ _ hab
  · rintro r x ⟨e, he, -, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨-, ⟨h2, -⟩ | hf⟩ := hreg j (hlen ▸ hj) hj
    · show (v.val[j]).2.val < ar2.nodes.val.length
      rw [h2]
      exact lt_of_lt_of_le (rb1 _ _ ⟨_, List.getElem_mem (hlen ▸ hj), rfl, rfl⟩) hl
    · obtain ⟨-, k, hk⟩ := hf no
      exact (List.getElem?_eq_some_iff.mp hk).1
  · intro t ht
    rcases hT t ht with ⟨hmem, -⟩ | ⟨reg, hreg', rfl⟩ | ⟨c, hc, rfl⟩
    · exact lt_of_lt_of_le (rb.2.1 t hmem) hl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hreg'
      obtain ⟨-, ⟨h2, -⟩ | hf⟩ := hreg j (hlen ▸ hj) hj
      · rw [h2]
        exact lt_of_lt_of_le (rb1 _ _ ⟨_, List.getElem_mem (hlen ▸ hj), rfl, rfl⟩) hl
      · obtain ⟨-, k, hk⟩ := hf no
        exact (List.getElem?_eq_some_iff.mp hk).1
    · exact (carry_in c hc).2
  · intro b hb
    exact lt_of_lt_of_le (rb.2.2 b (hC b hb)) hl

theorem cohAtP_applyGc_pin {P P' : WEnv → Prop} (hP : FrameStable P) (hP' : FrameStable P') (R R' : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts arF) (nnv : NoNewVal (wArena ar) (wArena arF))
    (sia : InArena (arF, stF))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (prem : GcPremPin Zn Zn' R R' hv hv' ma pin vn lits ar st roots kept room en arF stF P P')
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAtP P' Zn' R' hv' cm ma vn (fun _ => none) lits (arF, stF) := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ := apply_gc_spec (lits := lits) R h
  obtain ⟨mach, heap⟩ := prem.2.2 saved ar1 st1 ar2 st2 out
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, ⟨-, recd⟩, ch, hep1, -, hcar, g12, hlen, hreg, hG, hT, -, hC, her,
    hep0, fin⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  have hG' : ∀ e ∈ G.val, Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1 := fun e he => by
    rcases hG e he with ⟨-, hh⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
    · exact hh
    · rcases moved_held_of_upTo recd hMv1 hep' hm with hr | hc
      · exact .inl hr
      · exact .inr (.inl hc)
  have hT' : ∀ e ∈ T.val, (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e) := fun e he => by
    rcases hT e he with ⟨-, ⟨-, hr⟩⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
    · rcases hr with ⟨reg, hreg', rfl, -⟩ | hc
      · exact .inl ⟨reg, hreg', rfl⟩
      · exact .inr hc
    · exact moved_held_of_upTo recd hMv1 hep' hm
  have hT_ia : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e) ∨
      (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e) := fun e he => by
    rcases hT e he with ht | ⟨ep', w, tag, sz, hep', hm, -⟩
    · exact .inl ht
    · exact .inr (moved_held_of_upTo recd hMv1 hep' hm)
  have homes : HomesStable ar1 st1 := homesStable_step (a := (ar, st)) (b := (ar1, st1)) ch.1 prem.2.1
  have hep : st1.epoch.val ≤ ep.val := by omega
  rcases fin with ⟨e1, e2⟩ | ⟨hne, hroom, i6, st4, hrg, -, rfl⟩
  · subst e1 e2
    have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (arF, st1)) ⟨g12.1, g12.2.1⟩ fa
    exact cohAtP_gcState hP' R R' (C := C) (ch.2.2 fa1 (nnv.left (wArena_prefix g12.1)) hP c) fa prem.1 homes hcar g12 hlen hreg hG' hT' hC her hep sia mach
  · have ss := sstep_regGet hrg
    have fa2 : Facts ar2 := facts_back' ss.1.1 fa
    have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st1)) ⟨g12.1, g12.2.1⟩ fa2
    have nv2 := nnv.left (wArena_prefix ss.1.1.1)
    have c1 := ch.2.2 fa1 (nv2.left (wArena_prefix g12.1)) hP c
    have ia2 := inArena_gcState_held (ep := ep) (er := er) (G := G) (Z := Z) (Mv := Mv) (Pa := Pa) (C := C) ⟨c1.1, c1.2.1, c1.2.2.1⟩
      homes fa2.2.2.1 hcar g12 hlen hreg hT_ia (fun b hb => (hC b hb).1)
    have c2 := cohAtP_gcState hP' R R' (C := C) c1 fa2 prem.1 homes hcar g12 hlen hreg hG' hT' hC her hep ia2 mach
    have c4 := BeamcProofs.CertCheck.ApplyGcMem.cohAtP_sstep hP' R' ss c2 fa (nnv.right (wArena_prefix (ch.1.1.1.trans g12.1)).length_le)
    exact cohAtP_heapSet hP' R' c4 sia (heap hne hroom i6 st4 hrg)

set_option maxHeartbeats 3000000 in
/-- **An accepted `apply_gc` keeps the pins of the pending results `Pend`** (`PendOK`
at the collection's states; BAR-RES-REPR). As `cohAtP_applyGc_pin`: the checker's half of the walk's `Gc` step. The
collection's states are exhibited (`GcOut`); given the machine's half there (`GcMachPin`), the new
heap region on the heap register path (`HeapPrem`), 8-byte slots and GC-stable CSR homes,
`CohAt` holds after. -/
theorem cohAtP_applyGc_keepPend {P P' : WEnv → Prop} (hP : FrameStable P) (hP' : FrameStable P') (R R' : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts arF) (nnv : NoNewVal (wArena ar) (wArena arF))
    (sia : InArena (arF, stF))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (Pend : Nat → Prop) [DecidablePred Pend]
    (prem : GcPremPin Zn Zn' R R' hv hv' ma pin vn lits ar st roots kept room en arF stF P P')
    (pok : ∀ saved ar1 st1 ar2 st2, GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF →
      PendOK Pend lits ar1 st1 st2) (ps : PendStable P' Pend)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAtP P' Zn' R' hv' cm ma vn (fun x => if Pend x then pin x else none) lits (arF, stF) := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ := apply_gc_spec (lits := lits) R h
  obtain ⟨mach, heap⟩ := prem.2.2 saved ar1 st1 ar2 st2 out
  have pk := pok saved ar1 st1 ar2 st2 out
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, ⟨-, recd⟩, ch, hep1, -, hcar, g12, hlen, hreg, hG, hT, -, hC, her,
    hep0, fin⟩ := out
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  have hG' : ∀ e ∈ G.val, Held ar2 st1.epoch.val (ubS st1) v.val carry.val e.1 := fun e he => by
    rcases hG e he with ⟨-, hh⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
    · exact hh
    · rcases moved_held_of_upTo recd hMv1 hep' hm with hr | hc
      · exact .inl hr
      · exact .inr (.inl hc)
  have hT' : ∀ e ∈ T.val, (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e) := fun e he => by
    rcases hT e he with ⟨-, ⟨-, hr⟩⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
    · rcases hr with ⟨reg, hreg', rfl, -⟩ | hc
      · exact .inl ⟨reg, hreg', rfl⟩
      · exact .inr hc
    · exact moved_held_of_upTo recd hMv1 hep' hm
  have hT_ia : ∀ e ∈ T.val, (e ∈ st1.terms.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e) ∨
      (∃ reg ∈ v.val, reg.2 = e) ∨ (∃ c ∈ carry.val, c.2.2 = e) := fun e he => by
    rcases hT e he with ht | ⟨ep', w, tag, sz, hep', hm, -⟩
    · exact .inl ht
    · exact .inr (moved_held_of_upTo recd hMv1 hep' hm)
  have homes : HomesStable ar1 st1 := homesStable_step (a := (ar, st)) (b := (ar1, st1)) ch.1 prem.2.1
  have hep : st1.epoch.val ≤ ep.val := by omega
  rcases fin with ⟨e1, e2⟩ | ⟨hne, hroom, i6, st4, hrg, -, rfl⟩
  · subst e1 e2
    have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (arF, st1)) ⟨g12.1, g12.2.1⟩ fa
    exact cohAtP_gcState_keepPend hP' R R' (C := C) (ch.2.2 fa1 (nnv.left (wArena_prefix g12.1)) hP c) fa prem.1 homes hcar g12 hlen hreg hG' hT' hC her hep sia Pend mach pk ps
  · have ss := sstep_regGet hrg
    have fa2 : Facts ar2 := facts_back' ss.1.1 fa
    have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st1)) ⟨g12.1, g12.2.1⟩ fa2
    have nv2 := nnv.left (wArena_prefix ss.1.1.1)
    have c1 := ch.2.2 fa1 (nv2.left (wArena_prefix g12.1)) hP c
    have ia2 := inArena_gcState_held (ep := ep) (er := er) (G := G) (Z := Z) (Mv := Mv) (Pa := Pa) (C := C) ⟨c1.1, c1.2.1, c1.2.2.1⟩
      homes fa2.2.2.1 hcar g12 hlen hreg hT_ia (fun b hb => (hC b hb).1)
    have c2 := cohAtP_gcState_keepPend hP' R R' (C := C) c1 fa2 prem.1 homes hcar g12 hlen hreg hG' hT' hC her hep ia2 Pend mach pk ps
    have c4 := BeamcProofs.CertCheck.ApplyGcMem.cohAtP_sstep hP' R' ss c2 fa (nnv.right (wArena_prefix (ch.1.1.1.trans g12.1)).length_le)
    exact cohAtP_heapSet hP' R' c4 sia (heap hne hroom i6 st4 hrg)

/-- The collection only grows the arena (`StepPrem.gcG`, from acceptance alone). -/
theorem applyGc_grow (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32} {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF)) :
    Grow (ar, st) (arF, stF) := by
  obtain ⟨saved, ar1, st1, ar2, st2, sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, -, -, ch, -, -, -, g12, -,
    -, -, -, -, -, -, -, fin⟩ :=
    apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  have g1 : Grow (ar, st) (ar1, st1) := grow_of_step ch.1
  rcases fin with ⟨e1, e2⟩ | ⟨-, -, i6, st4, hrg, -, rfl⟩
  · subst e1 e2
    exact grow_trans g1 ⟨g12.1, g12.2.1⟩
  · have ss := sstep_regGet hrg
    exact grow_trans (grow_trans g1 ⟨g12.1, g12.2.1⟩) ⟨ss.1.1.1, ss.1.1.2⟩

set_option maxHeartbeats 3000000 in
/-- **The walk's `Gc` step is an accepted `apply_gc`** (a continuing iteration with no `Bad`
event). -/
theorem iter_applyGc (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    {k : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc} {rm : U32}
    (hk : stp.kind = .Gc k ro ke rm) :
    certcheck_mach.apply_gc ar st (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm
      (k != ssa_sym.sym.NONE) = ok (true, ar', st') := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  simp only [hk] at h
  obtain ⟨⟨b, ar1, st1⟩, hg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b
  · try simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _)
  · try simp only [↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact hg

/-! ## Witnesses for the checker-side premises (R10)

`csr_home_nodes` builds every CSR home as `Add(SpEntry, Imm off)`, and `segprod`'s root slot
addresses are `SpEntry`-relative (`sp_node`): such a node is GC-stable and reaches no value node,
so `HomesStable` and SLOT-ADDR-NOVAL hold on those states. -/

/-- `SpEntry + Imm c`. -/
def SpImm (A : WArena) (a : Nat) : Prop :=
  ∃ s i : U32, ∃ c : U64, A[a]? = some (.Add s i) ∧ A[s.val]? = some .SpEntry ∧ A[i.val]? = some (.Imm c)

theorem spImm_reach {A : WArena} {a : Nat} (h : SpImm A a) :
    ∀ y, Reaches A a y → y = a ∨ ∃ s i c, A[a]? = some (.Add s i) ∧
      (A[s.val]? = some .SpEntry ∧ y = s.val ∨ A[i.val]? = some (.Imm c) ∧ y = i.val) := by
  obtain ⟨s, i, c, ha, hs, hi⟩ := h
  intro y hy
  induction hy with
  | refl => exact .inl rfl
  | tail _ hk ih =>
    obtain ⟨w, hw, -, k, hk, rfl⟩ := hk
    rcases ih with rfl | ⟨s', i', c', ha', (⟨hs', rfl⟩ | ⟨hi', rfl⟩)⟩
    · rw [ha] at hw; cases hw
      simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact .inr ⟨k, i, c, ha, .inl ⟨hs, rfl⟩⟩
      · exact .inr ⟨s, k, c, ha, .inr ⟨hi, rfl⟩⟩
    · rw [hs'] at hw; cases hw; simp [kidsW] at hk
    · rw [hi'] at hw; cases hw; simp [kidsW] at hk

/-- An `SpEntry + Imm c` node is GC-stable. -/
theorem spImm_stable {A : WArena} {a ep : Nat} (h : SpImm A a) : Stable A ep ub a := by
  intro y hy
  obtain ⟨s0, i0, c0, ha0, -, -⟩ := id h
  rcases spImm_reach h y hy with rfl | ⟨s, i, c, ha, ⟨hs, rfl⟩ | ⟨hi, rfl⟩⟩
  · exact ⟨_, ha0, .inl rfl, rfl, rfl, rfl⟩
  · exact ⟨_, hs, .inl rfl, rfl, rfl, rfl⟩
  · exact ⟨_, hi, .inl rfl, rfl, rfl, rfl⟩

/-- An `SpEntry + Imm c` node reaches no value node. -/
theorem spImm_noVal {A : WArena} {a : Nat} (h : SpImm A a) :
    ∀ y w, Reaches A a y → A[y]? = some w → isValueNode w = false := by
  intro y w hy hw
  obtain ⟨s0, i0, c0, ha0, -, -⟩ := id h
  rcases spImm_reach h y hy with rfl | ⟨s, i, c, ha, ⟨hs, rfl⟩ | ⟨hi, rfl⟩⟩
  · rw [ha0] at hw; cases hw; rfl
  · rw [hs] at hw; cases hw; rfl
  · rw [hi] at hw; cases hw; rfl

/-- **`CSR-HOME-STABLE` witness**: homes built as `SpEntry + Imm off` (`csr_home_nodes`). -/
theorem homesStable_of_spImm {ar : Arena} {st : MState}
    (h : ∀ r a, (r, a) ∈ st.csr_homes.val → SpImm (wArena ar) a.val) : HomesStable ar st :=
  fun r a hm => spImm_stable (h r a hm)

end BeamcProofs.CertCheck.WalkGcStep
