import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.WalkGc

/-!
# An accepted `apply_gc` keeps `CohAt` (`cohAt_applyGc`)

The checker half of the walk's `Gc` step, from `apply_gc`'s acceptance (`ApplyGcSpec.GcOut`):

* loop 0 is a `Chain` with the old reads (memory roots' `subst` / `mem_read`);
* then `WalkGc.cohAt_collect` with the arena after loop 0 as the base: every register is kept
  (`Keep`: a root holding a value node, a root holding an immediate word, a `kept` register
  holding a GC-stable word) or a new `Fresh`; the carried words are GC-stable addresses of root
  slots holding value nodes or `kept` slots holding GC-stable words; tags / terms / sizes only of
  held nodes; no flags;
* (heap register, `room > 0`) a read of the heap register (an `SStep`) and the new heap region.

What the machine's collection did is `GcMach` (P1's production lemma from `MachEv.Relocated`
and the safepoint's roots / kept); the new heap region is E2-ROOM (L1); every memory root / kept
slot is 8 bytes wide (the Gc producer, segprod T6).
-/

namespace BeamcProofs.CertCheck.WalkGcStep

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Extend (OpqFree)
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Keep Held Stable.down stable_leaf)
open BeamcProofs.CertCheck.ApplyGcMem
open BeamcProofs.CertCheck.ApplyGcSpec
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {pin : Nat → Option (BitVec 64)}


variable {lits : certcheck_word.Lits}

/-- Every memory root / kept slot of a collection is 8 bytes wide. -/
def Slots8 (roots kept : Slice Loc) : Prop :=
  ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val ∨ opt_verify.seg.Loc.Mem ad w ∈ kept.val → w = 8#u8

/-- **The machine side of a collection** (`roots` / `kept` the safepoint's) at the checker's
states (the collected arena's `Facts`, the base's registers below its arena): the base `(ar1, st1)` after loop 0, the collected `(ar2, st')`. For every coherent
valuation of the base (its live set covering the base state and literals, `Cov` / `LitsRL`; the literals true): a
new environment `E0` agreeing on what old nodes read, the moved words `fv`
(ρ off value nodes), the live set `live'`, such that

* a `kept` register, and a root register holding an immediate word, keep their machine word;
* a register holding a value node or a new `Fresh` holds `fv` of it;
* every value node the new state names is live and represented under `fv`;
* the new epoch's memory is `R'.mem` and holds each carried word at its address;
* the regions; the path literals across the collection. -/
def GcMach (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (lits : certcheck_word.Lits) (roots kept : Slice Loc) (ar1 : Arena)
    (st1 : MState) (ar2 : Arena) (st' : MState) : Prop :=
  Facts ar2 → Below (ar1, st1) → BeamcProofs.CertCheck.Region.RegionBelow st1 ar1.nodes.val.length →
  ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → OpqFree E → BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
    LitsTrue ρ lits → BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
    ∃ (E0 : WEnv) (fv : Nat → BitVec 64) (live' : Nat → Prop),
      EnvAgree (wArena ar1) st'.epoch.val E E0 ∧ E0.cmpMem = E.cmpMem ∧ OpqFree E0 ∧ E0.view.Le hv' ∧
      (∀ i w, (wArena ar1)[i]? = some w → isValueNode w = false → fv i = ρ i) ∧
      (∀ i w, (wArena ar2)[i]? = some w → isValueNode w = true → live' i →
        ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v) ∧
      (∀ r : U32, certcheck_mach.loc_in kept (.Reg r) = ok true → R'.reg r.val = R.reg r.val) ∧
      (∀ e ∈ st'.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        (∃ c, (wArena ar1)[e.2.val]? = some (.Imm c) ∧
          c &&& abi.TAG_PRIMARY_MASK = abi.TAG_PRIMARY_IMMED) →
        R'.reg e.1.val = R.reg e.1.val) ∧
      (∀ e ∈ st'.regs.val, (∃ w, (wArena ar2)[e.2.val]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) → R'.reg e.1.val = fv e.2.val) ∧
      (∀ x, StateNode st' x → ∀ w, (wArena ar2)[x]? = some w → isValueNode w = true → live' x) ∧
      E0.memAt st'.epoch.val = some R'.mem ∧
      (∀ e ∈ st'.mem.val, R'.mem.read64 (collectVal (wArena ar2) E0 ρ φ fv e.1.val) =
          collectVal (wArena ar2) E0 ρ φ fv e.2.2.val) ∧
      BeamcProofs.CertCheck.Region.RegionFacts Zn'
        (collectEnv (wArena ar2) E0 ρ φ fv live') (collectVal (wArena ar2) E0 ρ φ fv) st' ∧
      (∀ p ∈ lits.v.val, StableFv (wArena ar1) st'.epoch.val fv ρ p.1.val) ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL live' ar2 lits

/-- The new heap region after the heap register read `st4` (E2-ROOM), in the collection's zones
`Zn'` (the machine's after it). -/
def HeapPrem (Zn' : BeamcProofs.CertCheck.Region.Zones) (R' : Reads) (arF : Arena) (st4 stF : MState) :
    Prop :=
  ∀ E ρ φ, Coh Zn' R' arF st4 E ρ φ → BeamcProofs.CertCheck.Region.RegionFacts Zn' E ρ stF

/-- **The machine half of a `Gc` step** at the collection's states (`GcOut`: its loop, filter
and `new_epoch` equations pin them). -/
def GcPrem (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (lits : certcheck_word.Lits) (ar : Arena) (st : MState)
    (roots kept : Slice Loc) (room : U32) (arF : Arena) (stF : MState) : Prop :=
  Slots8 roots kept ∧ ∀ ar1 st1 ar2 st2, GcOut R lits ar st roots kept room ar1 st1 ar2 st2 arF stF →
    GcMach Zn Zn' R R' hv hv' lits roots kept ar1 st1 ar2 st2 ∧
    ((st1.heap_reg != ssa_sym.sym.NONE) = true → room > 0#u32 →
      ∀ i6 st4, certcheck_mach.reg_get ar2 st2 st1.heap_reg = ok (i6, arF, st4) →
        HeapPrem Zn' R' arF st4 stF)

/-- What a node the collected state names is: GC-stable in the base, a value node, or a `Fresh`. -/
def Cls (ar1 ar2 : Arena) (ep : Nat) (x : Nat) : Prop :=
  Stable (wArena ar1) ep x ∨ ∃ w, (wArena ar2)[x]? = some w ∧ (isValueNode w = true ∨ ∃ k, w = .Fresh k)

section classify

variable {ar1 ar2 : Arena} (pre : ar1.nodes.val <+: ar2.nodes.val)
  (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar2))
  (nf : ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd → ∃ f, nd = .Fresh f)

include pre wf nf in
/-- A node stable in the collected arena: stable in the base, or a new `Fresh`. -/
theorem cls_stable {ep x : Nat} (h : Stable (wArena ar2) ep x) : Cls ar1 ar2 ep x := by
  have preW := wArena_prefix pre
  by_cases hx : x < (wArena ar1).length
  · exact .inl (Stable.down preW wf hx h)
  · obtain ⟨w, hw, -, -, -⟩ := h x .refl
    have hl : ar1.nodes.val.length ≤ x := by simpa [wArena] using hx
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hw
    obtain ⟨nd, hnd, rfl⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨f, rfl⟩ := nf x hl nd hnd
    exact .inr ⟨_, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hnd]; rfl,
      .inr ⟨f, rfl⟩⟩

/-- A `Keep` node that is not a value node is stable. -/
theorem keep_stable {ar : Arena} {ep : Nat} {roots kept : Slice Loc} {e : U32 × U32}
    (h : Keep ar ep roots kept e) :
    (∃ w, (wArena ar)[e.2.val]? = some w ∧ isValueNode w = true) ∨ Stable (wArena ar) ep e.2.val := by
  rcases h with ⟨-, hv⟩ | ⟨-, c, hc, -⟩ | ⟨-, hs⟩
  · exact .inl hv
  · exact .inr (stable_leaf hc rfl rfl rfl)
  · exact .inr hs

include pre wf nf in
/-- A register node after the register loop. -/
theorem cls_reg {ep : Nat} {roots kept : Slice Loc} {e0 e : U32 × U32}
    (h : RegOK ar1 ar2 ep roots kept true e0 e) (no : ar2.overflow = false) : Cls ar1 ar2 ep e.2.val := by
  obtain ⟨-, ⟨-, hk⟩ | hf⟩ := h
  · rcases keep_stable (hk rfl) with ⟨w, hw, hv⟩ | hs
    · exact .inr ⟨w, hw, .inl hv⟩
    · exact cls_stable pre wf nf hs
  · obtain ⟨-, k, hk⟩ := hf no
    exact .inr ⟨_, by rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl,
      .inr ⟨k, rfl⟩⟩

include pre in
/-- A carried word's address and word. -/
theorem cls_carry {R : Reads} {st1 : MState} {roots kept : Slice Loc} {e : U32 × U8 × U32}
    (h : CarryOK R ar1 st1 roots kept e) :
    Cls ar1 ar2 st1.epoch.val e.1.val ∧ Cls ar1 ar2 st1.epoch.val e.2.2.val := by
  have preW := wArena_prefix pre
  obtain ⟨ha, -, ⟨-, -, -, w, hw, hv⟩ | ⟨-, -, -, hs⟩⟩ := h
  · exact ⟨.inl ha, .inr ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hw, .inl hv⟩⟩
  · exact ⟨.inl ha, .inl hs⟩

end classify

/-- From a register entry to `RegOK` by its index. -/
theorem regOK_of_mem {ar1 ar2 : Arena} {roots kept : Slice Loc} {st1 : MState}
    {v : alloc.vec.Vec (U32 × U32)} (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val roots kept true st1.regs.val[j] v.val[j]) {e : U32 × U32} (he : e ∈ v.val) :
    ∃ e0 ∈ st1.regs.val, RegOK ar1 ar2 st1.epoch.val roots kept true e0 e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact ⟨_, List.getElem_mem (hlen ▸ hj), hreg j (hlen ▸ hj) hj⟩

/-- A carried word is 8 bytes wide. -/
theorem carry8 {R : Reads} {ar : Arena} {st : MState} {roots kept : Slice Loc}
    (w8 : Slots8 roots kept) {e : U32 × U8 × U32}
    (h : CarryOK R ar st roots kept e) : e.2.1 = 8#u8 := by
  obtain ⟨-, -, ⟨ad, hm, -⟩ | ⟨ad, hm, -⟩⟩ := h
  · exact w8 ad _ (.inl hm)
  · exact w8 ad _ (.inr hm)

set_option maxHeartbeats 3000000 in
/-- **The collection proper keeps `CohAt`** (before the heap register read). -/
theorem cohAt_gcState (R R' : Reads) {ar1 ar2 : Arena} {st1 : MState}
    {roots kept : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    (c : CohAt Zn R hv cm pin lits (ar1, st1)) (fa : Facts ar2) (w8 : Slots8 roots kept)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e)
    (g12 : ar1.nodes.val <+: ar2.nodes.val ∧ (ar1.overflow = true → ar2.overflow = true) ∧
      (ar2.overflow = false → ∀ k, ar1.nodes.val.length ≤ k → ∀ nd, ar2.nodes.val[k]? = some nd →
        ∃ f, nd = .Fresh f))
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val roots kept true st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, e ∈ st1.tags.val ∧ Held ar2 st1.epoch.val v.val carry.val e.1)
    (hT : ∀ e ∈ T.val, e ∈ st1.terms.val ∧ Held ar2 st1.epoch.val v.val carry.val e)
    (her : er.val = v.val) (hep : st1.epoch.val ≤ ep.val)
    (sia : InArena (ar2, gcState st1 v carry ep er T G Z))
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {hv' : BeamcProofs.Sim.HeapView}
    (mach : GcMach Zn Zn' R R' hv hv' lits roots kept ar1 st1 ar2 (gcState st1 v carry ep er T G Z)) :
    CohAt Zn' R' hv' cm (fun _ => none) lits (ar2, gcState st1 v carry ep er T G Z) := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, pn⟩ := c
  obtain ⟨wf, fu, no, sm⟩ := fa
  obtain ⟨pre, -, nf0⟩ := g12
  have nf := nf0 no
  obtain ⟨E0, fv, live', ag, ecm0, opq0, vw0, hfv, hval, rKept, rImm, rMoved, liveV, memEnv, mem, region, kept',
    litsLive⟩ := mach ⟨wf, fu, no, sm⟩ ba rb E ρ φ hc opq cv lt ll vw
  set st' := gcState st1 v carry ep er T G Z
  have regCls : ∀ e ∈ v.val, Cls ar1 ar2 st1.epoch.val e.2.val := fun e he => by
    obtain ⟨e0, -, hok⟩ := regOK_of_mem hlen hreg he
    exact cls_reg pre wf nf hok no
  have heldCls : ∀ x, Held ar2 st1.epoch.val v.val carry.val x → Cls ar1 ar2 st1.epoch.val x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry pre (hcar e he)).2
    · exact cls_stable pre wf nf hs
  have nodeCls : ∀ x, StateNode st' x → Cls ar1 ar2 st1.epoch.val x := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact regCls e he
    · exact (cls_carry pre (hcar e he)).1
    · exact (cls_carry pre (hcar e he)).2
    · exact heldCls _ (hG e he).2
    · have he' : e ∈ v.val := by
        have : e ∈ er.val := he
        rwa [her] at this
      exact regCls e he'
    · exact heldCls _ (hT t ht).2
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar1) ep.val x ∧ R'.reg r = R.reg r ∧ RegHolds st1 r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar2)[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) := by
    rintro r x ⟨e, he, rfl, rfl⟩
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · have hb : e0.2.val < ar1.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
      have hx : e.2.val < (wArena ar1).length := by rw [h2]; simpa [wArena] using hb
      have hold : RegHolds st1 e.1.val e.2.val := ⟨e0, he0, by rw [h1], by rw [h2]⟩
      rcases hk rfl with ⟨-, w, hw, hv⟩ | ⟨hr, cc, hcc, himm⟩ | ⟨hk, hs⟩
      · exact .inr ⟨rMoved e he ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩
      · have hcc1 : (wArena ar1)[e.2.val]? = some (.Imm cc) := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pre) hx]; exact hcc
        exact .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e he hr ⟨cc, hcc1, himm⟩, hold⟩
      · exact .inl ⟨Stable.ep_mono hep (Stable.down (wArena_prefix pre) wf hx hs), rKept e.1 hk, hold⟩
    · obtain ⟨-, k, hk⟩ := hf no
      have hw : (wArena ar2)[e.2.val]? = some (.Fresh k) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hk]; rfl
      exact .inr ⟨rMoved e he ⟨_, hw, .inr ⟨k, rfl⟩⟩, _, hw, .inr ⟨k, rfl⟩⟩
  -- the cover
  have live : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st' x → Stable (wArena ar1) ep.val x ∨
      ∃ w, (wArena ar2)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ ∃ k, w = .Fresh k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x hx with hs | ⟨w, hw, hv | hk⟩
      · exact .inl (Stable.ep_mono hep hs)
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr hk⟩
    · exact absurd rfl hne
  exact BeamcProofs.CertCheck.WalkGc.cohAt_collect hc pre wf fu no sm E0 ag opq0 fv live' hfv hval
    regs rfl memEnv (fun e he => ⟨carry8 w8 (hcar e he), mem e he⟩) region sia live lb lt kept'
    litsLive vw0 ci.2 (ecm0.trans ecm)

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
theorem cohAt_heapSet (R : Reads) {ar : Arena} {st : MState} {h0 : U32} {rm : I64}
    (c : CohAt Zn R hv cm pin lits (ar, st)) (sia : InArena (ar, { st with heap0 := h0, room := rm }))
    (reg : ∀ E ρ φ, Coh Zn R ar st E ρ φ →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ { st with heap0 := h0, room := rm }) :
    CohAt Zn R hv cm pin lits (ar, { st with heap0 := h0, room := rm }) := by
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, pn⟩ := c
  exact ⟨sia.1, sia.2.1, sia.2.2, lb, E, ρ, φ,
    ⟨hc.pv, hc.fv, ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem⟩, hc.noOvf, hc.small, hc.mem8,
      reg E ρ φ hc⟩, opq, cv, lt, ll, vw, ci, ecm, pn⟩

/-- **The collected state is in its arena.** -/
theorem inArena_gcState {ar1 ar2 : Arena} {st1 : MState}
    {roots kept : Slice Loc} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {ep : U32} {er : alloc.vec.Vec (U32 × U32)}
    {T : alloc.vec.Vec U32} {G : alloc.vec.Vec (U32 × U64)} {Z : alloc.vec.Vec (U32 × I64)}
    {R : Reads} (ia : InArena (ar1, st1)) (no : ar2.overflow = false)
    (hcar : ∀ e ∈ carry.val, CarryOK R ar1 st1 roots kept e) (pre : ar1.nodes.val <+: ar2.nodes.val)
    (hlen : v.val.length = st1.regs.val.length)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      RegOK ar1 ar2 st1.epoch.val roots kept true st1.regs.val[j] v.val[j])
    (hT : ∀ e ∈ T.val, e ∈ st1.terms.val ∧ Held ar2 st1.epoch.val v.val carry.val e) :
    InArena (ar2, gcState st1 v carry ep er T G Z) := by
  obtain ⟨⟨srt, rb1, -⟩, -, rb⟩ := ia
  have hl := pre.length_le
  have inA : ∀ {A : WArena} {ep x : Nat}, Stable A ep x → x < A.length := fun hs => by
    obtain ⟨w, hw, -, -, -⟩ := hs _ .refl
    exact (List.getElem?_eq_some_iff.mp hw).1
  refine ⟨⟨?_, ?_, .inl rfl⟩, ?_, ⟨fun h => by simp [gcState] at h, ?_⟩⟩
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
    obtain ⟨ha, -, hv⟩ := hcar e he
    have a1 := inA ha
    simp only [wArena, List.length_map] at a1
    refine ⟨by show e.1.val < ar2.nodes.val.length; omega, ?_⟩
    rcases hv with ⟨-, -, -, w, hw, -⟩ | ⟨-, -, -, hs⟩
    · have := (List.getElem?_eq_some_iff.mp hw).1
      simp only [wArena, List.length_map] at this
      show e.2.2.val < ar2.nodes.val.length; omega
    · have := inA hs
      simp only [wArena, List.length_map] at this
      show e.2.2.val < ar2.nodes.val.length; omega
  · intro t ht
    exact lt_of_lt_of_le (rb.2 t (hT t ht).1) hl

set_option maxHeartbeats 3000000 in
/-- **An accepted `apply_gc` keeps `CohAt`**: the checker's half of the walk's `Gc` step. The
collection's states are exhibited (`GcOut`); given the machine's half there (`GcMach`), the new
heap region on the heap register path (`HeapPrem`) and 8-byte slots, `CohAt` holds after. -/
theorem cohAt_applyGc (R R' : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32}
    (h : certcheck_mach.apply_gc ar st roots kept room = ok (true, arF, stF))
    (c : CohAt Zn R hv cm pin lits (ar, st)) (fa : Facts arF) (sia : InArena (arF, stF))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (prem : GcPrem Zn Zn' R R' hv hv' lits ar st roots kept room arF stF) :
    CohAt Zn' R' hv' cm (fun _ => none) lits (arF, stF) := by
  obtain ⟨ar1, st1, ar2, st2, out⟩ := apply_gc_spec (lits := lits) R h
  obtain ⟨mach, heap⟩ := prem.2 ar1 st1 ar2 st2 out
  obtain ⟨carry, v, ep, er, T, G, Z, rfl, -, -, -, -, ch, hcar, g12, hlen, hreg, hG, hT, -, her, hep0,
    fin⟩ := out
  have hep : st1.epoch.val ≤ ep.val := by omega
  rcases fin with ⟨e1, e2⟩ | ⟨hne, hroom, i6, st4, hrg, -, rfl⟩
  · subst e1 e2
    have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (arF, st1)) ⟨g12.1, g12.2.1⟩ fa
    exact cohAt_gcState R R' (ch.2 fa1 c) fa prem.1 hcar g12 hlen hreg hG hT her hep sia mach
  · have ss := sstep_regGet hrg
    have fa2 : Facts ar2 := facts_back' ss.1.1 fa
    have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st1)) ⟨g12.1, g12.2.1⟩ fa2
    have c1 := ch.2 fa1 c
    have ia2 := inArena_gcState (ep := ep) (er := er) (G := G) (Z := Z) ⟨c1.1, c1.2.1, c1.2.2.1⟩
      fa2.2.2.1 hcar g12.1 hlen hreg hT
    have c2 := cohAt_gcState R R' c1 fa2 prem.1 hcar g12 hlen hreg hG hT her hep ia2 mach
    have c4 := cohAt_sstep R' ss c2 fa
    exact cohAt_heapSet R' c4 sia (heap hne hroom i6 st4 hrg)

/-- The collection only grows the arena (`StepPrem.gcG`, from acceptance alone). -/
theorem applyGc_grow (R : Reads) {ar arF : Arena} {st stF : MState}
    {roots kept : Slice Loc} {room : U32}
    (h : certcheck_mach.apply_gc ar st roots kept room = ok (true, arF, stF)) :
    Grow (ar, st) (arF, stF) := by
  obtain ⟨ar1, st1, ar2, st2, carry, v, ep, er, T, G, Z, -, -, -, -, -, ch, -, g12, -, -, -, -, -, -, -,
    fin⟩ :=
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
    certcheck_mach.apply_gc ar st (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm =
      ok (true, ar', st') := by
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

end BeamcProofs.CertCheck.WalkGcStep
