import BeamcProofs.CertCheck.GcMachProd
import BeamcProofs.CertCheck.FinishBarrierRun
import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.BarPlace
import BeamcProofs.CertCheck.FinishBarrierCollect

/-!
# `GcMachPin` across a collecting barrier (BAR-GC-MACH; P3, 12-19)

`FinishBarrierCollect.BarGcPrem` asks for the machine's half of a collecting barrier at the state
after the barrier `(ar', st')`: the registers as the call returns them. `gcMach_of_site` stops at
`apply_gc`'s collected state, whose registers come only from `reg_keeps`; `gcMach_of_barrier` is
its barrier version, over one `finish_barrier` run (`FinishRun`) and the boundary's states
(`BoundaryOut`, base `(arB, stB)`). A result is held at a place (`BarPlace`: a register, or a `ctx` word). A register of `st'` holds

* a node the boundary kept (`gcMach_of_site`'s cases);
* a result (`results`): a `Fresh` node, whose returned word is its pin (`resFresh`); a paired
  `Val` of a non-`Term` lane, whose returned word is its pin (`resPin`: no liveness in the base,
  the callee makes the result); a paired `Val` of the `Term` lane, whose new word is the returned word (`fv`
  takes it, not the relocation of its old word: another root's old word may equal it);
* a new `Fresh` (a `NONE` write), held by that register only (`freshOne_of_loop2`).

Named premises (beside `gcMach_of_site`'s, at the boundary's base):

* `BarSite` (`GcSite` with the results): the collection's `g` and view, and **BAR-RES-REPR**: a
  paired `Val` result a place holds: its returned word represents its value in the new view (by
  its lane); the result terms' words (`barW`) lie in the new heap zone;
* **BAR-RES-NEW** (`resNew`): a `Term`-lane result is no node of the boundary's base state and no
  path literal reaches it;
* `resOne`: one place holds a `Term`-lane result;
* `resFresh`, `resPin` (the composer's pins): a `Fresh` result's and a non-`Term` paired `Val`'s pin
  is its returned word;
* **BAR-RES-HELD** (`termsHeld`): a value node among the barrier's term facts is held by a register
  after the barrier.
-/

namespace BeamcProofs.CertCheck.GcMachBarrier
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Walk (Pinned)
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.BarPlace
open BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.FinishBarrierRun
open BeamcProofs.CertCheck.Region (Zones RegionFacts TermWord)
open BeamcProofs.CertCheck.Extend (ρx_new ρx)
open BeamcProofs.CertCheck.ApplyGc (Keep Held Stable.down stable_leaf)

/-- A `Term`-lane result a place of `st'` holds. -/
def ResT (A : WArena) (E : WEnv) (results : Slice U32) (st' : Coh.MState) (i : Nat) : Prop :=
  TermNode A E i ∧ (∃ y ∈ results.val, y.val = i) ∧ ∃ p, Has A st' p i

/-- The word at a place of `st'` that holds `i` (some such place's); `cx`: the address of `ctx`. -/
noncomputable def retW (A : WArena) (cx : BitVec 64) (R' : Reads) (st' : Coh.MState) (i : Nat) : BitVec 64 :=
  open Classical in if h : ∃ p, Has A st' p i then (Classical.choose h).word cx R' else 0

/-- **A node's word after a collecting barrier**: a `Term`-lane result's is the returned word,
every other node's as at a collection (`relocW`). -/
noncomputable def barW (A : WArena) (E : WEnv) (g : BitVec 64 → BitVec 64) (ρ : Nat → BitVec 64)
    (R' : Reads) (results : Slice U32) (st' : Coh.MState) (i : Nat) : BitVec 64 :=
  open Classical in if ResT A E results st' i then retW A E.ctx R' st' i else relocW A E g ρ i

/-- **The live set after a collecting barrier**: `GcLive`, and the paired `Val` results the call
returned at a place. -/
def BarLive (R : Reads) (roots : Slice opt_verify.seg.Loc) (results : Slice U32) (arB : Arena)
    (st' : Coh.MState) (E : WEnv) (ρ : Nat → BitVec 64) (i : Nat) : Prop :=
  GcLive R roots arB E ρ i ∨
    ∃ p, Has (wArena arB) st' p i ∧ (∃ y ∈ results.val, y.val = i) ∧ ∃ k, (wArena arB)[i]? = some (.Val k)

/-- **What a collecting barrier did** (`GcSite` with the results), at the boundary's base
`(arB, stB)` and the state after the barrier `st'`. -/
structure BarSite (Zn Zn' : Zones) (R R' : Reads) (hv hv' : BeamcProofs.Sim.HeapView)
    (pin : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (roots saved : Slice opt_verify.seg.Loc) (results : Slice U32)
    (arB : Arena) (stB st' : Coh.MState) (csrW : Nat → BitVec 64)
    (P P' : WEnv → Prop) : Prop where
  /-- As `GcSite.move`, for the pinned valuations; with the results (BAR-RES-REPR) and the term
  words of `st'` at `barW`. -/
  move : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → Pinned pin arB.nodes.val.length ρ → E.valNode = vn →
    BeamcProofs.CertCheck.LiveWalk.Cov E.live arB stB → E.view.Le hv →
    ∃ (g : BitVec 64 → BitVec 64) (view' : BeamcProofs.Sim.HeapView),
      view' = hv' ∧
      P' { E with view := view', epoch := st'.epoch.val, csr := fun k => some (csrW k),
                  live := BarLive R roots results arB st' E ρ } ∧
      (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧
      (∀ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true →
        ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, BeamcProofs.Sim.FullRepr E.view (R.reg r.val) v) →
          R'.reg r.val = g (R.reg r.val)) ∧
        ∀ v, BeamcProofs.Sim.FullRepr hv (R.reg r.val) v →
          BeamcProofs.Sim.FullRepr view' (R'.reg r.val) v) ∧
      (∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
        ((R.mem.read64 (evalC (wArena arB) E ρ R ad.val) &&& 3#64 = 3#64 ∨
            ∃ v, BeamcProofs.Sim.FullRepr E.view (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v) →
          R'.mem.read64 (evalC (wArena arB) E ρ R ad.val) =
            g (R.mem.read64 (evalC (wArena arB) E ρ R ad.val))) ∧
        ∀ v, BeamcProofs.Sim.FullRepr hv (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v →
          BeamcProofs.Sim.FullRepr view' (R'.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v) ∧
      (∀ w v, w &&& 3#64 = 3#64 → BeamcProofs.Sim.FullRepr E.view w v →
        BeamcProofs.Sim.FullRepr view' w v) ∧
      (∀ b k w, 0 < w.val → TermWord b k w st' → b.val < arB.nodes.val.length →
        (barW (wArena arB) E g ρ R' results st' b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.heap (barW (wArena arB) E g ρ R' results st' b.val + k.bv).toNat w.val) ∧
      (∀ b k w, 0 < w.val → certcheck_mach.cursor_region_of st' b k w = ok certcheck_mach.RG_CURSOR →
        b ∈ stB.ctx_slots.val → b.val < arB.nodes.val.length →
        (barW (wArena arB) E g ρ R' results st' b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.cursor (barW (wArena arB) E g ρ R' results st' b.val + k.bv).toNat w.val) ∧
      (∀ a x, view'.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8) ∧
      (∀ p, ∀ y ∈ results.val, Has (wArena arB) st' p y.val → ∀ k, (wArena arB)[y.val]? = some (.Val k) →
        ∃ t v, vn y.val = some (t, v) ∧ BeamcProofs.Sim.LaneRepr view' t (p.word E.ctx R') v)
  /-- A `saved` register (one the barrier does not write) that is no root and holds a GC-stable
  word keeps it. -/
  keptReg : SavedKeep R R' roots saved arB stB
  /-- The entry CSR words after the call, which is inside the frame. -/
  csr : BeamcProofs.CertCheck.GcMachProd.CsrSite Zn R R' csrW true saved arB stB st' P
  /-- The stack and `ctx` zones are the old ones. -/
  stack : Zn'.stack = Zn.stack
  ctx : Zn'.ctx = Zn.ctx

/-- A leaf that is a value node or a `Fresh` reaches only itself. -/
theorem reaches_leaf {A : WArena} {x y : Nat} {w : WNode} (hw : A[x]? = some w)
    (hl : isValueNode w = true ∨ ∃ k, w = .Fresh k) (h : Reaches A x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, ⟨w', hw', hnv, k, hk, -⟩, -⟩
  · rfl
  · rw [hw] at hw'
    cases hw'
    rcases hl with hv | ⟨f, rfl⟩
    · rw [hv] at hnv; cases hnv
    · simp [kidsW] at hk

set_option maxHeartbeats 3000000 in
/-- **`GcMachPin` across a collecting barrier** (BAR-GC-MACH), for the pinned valuations of the
boundary's base: over a `finish_barrier` run (`run`) whose barrier collects through `gc_boundary`
with saved locations `sv` and carried words `c` (`out`, at the base `(arB, stB)`), with
`gcMach_of_site`'s premises at the base and the results' (`resNodes`, `termsRes`, `resNew`,
`resOne`, `resFresh`, `termsHeld`, `site`). -/
theorem gcMach_of_barrier {Zn Zn' : Zones} {R R' : Reads} {lits : certcheck_word.Lits}
    {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : Coh.MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA : Coh.MState} {st2 : Coh.MState}
    {v : alloc.vec.Vec U32} {st3 : Coh.MState} {roots sv : Slice opt_verify.seg.Loc}
    {arB : Arena} {stB : Coh.MState}
    (run : FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3)
    (out : BoundaryOut R lits ar st roots sv true c true arB stB arA stA)
    (s8 : Slots8 roots) (homes : HomesStable arB stB)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false)
    (lk : LitsKept (wArena arB) st'.epoch.val (ApplyGc.ubS stB) lits)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {P P' : WEnv → Prop}
    {csrW : Nat → BitVec 64}
    (termRoots : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → E.valNode = vn →
      (∀ e ∈ stA.regs.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
        ((wArena arA)[e.2.val]?.any isValueNode) = true → ∀ t v, E.valNode e.2.val = some (t, v) →
        t = .Term) ∧
      (∀ e ∈ c.val, ((wArena arA)[e.2.2.val]?.any isValueNode) = true →
        ∀ t v, E.valNode e.2.2.val = some (t, v) → t = .Term))
    (unbLane : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → E.valNode = vn → ∀ i w, (wArena arB)[i]? = some w →
      unbVal (ApplyGc.ubS stB) w = true → ¬ TermNode (wArena arB) E i)
    (addrNoVal : ∀ e ∈ st'.mem.val, ∀ y w, Reaches (wArena arB) e.1.val y →
      (wArena arB)[y]? = some w → isValueNode w = false)
    {ma : BeamcProofs.SsaSym.W.Openings} {hv hv' : BeamcProofs.Sim.HeapView} (memOpen : ma.Opens st'.epoch.val R'.mem hv')
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    (resNew : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → ∀ y ∈ results.val, TermNode (wArena arB) E y.val →
      ¬ StateNode stB y.val ∧ ∀ p ∈ lits.v.val, ¬ Reaches (wArena arB) p.1.val y.val)
    (resOne : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → ∀ y ∈ results.val, TermNode (wArena arB) E y.val →
      ∀ p1 p2, Has (wArena arB) st' p1 y.val → Has (wArena arB) st' p2 y.val → p1 = p2)
    {pin : Nat → Option (BitVec 64)}
    (resFresh : ∀ E, P E → ∀ p, ∀ y ∈ results.val, Has (wArena arB) st' p y.val → ∀ k,
      (wArena arB)[y.val]? = some (.Fresh k) → pin y.val = some (p.word E.ctx R'))
    (resPin : ∀ E, P E → ∀ p, ∀ y ∈ results.val, Has (wArena arB) st' p y.val → ∀ k,
      (wArena arB)[y.val]? = some (.Val k) → (∀ v, vn y.val ≠ some (.Term, v)) →
      pin y.val = some (p.word E.ctx R'))
    (termsHeld : ∀ t ∈ terms.val, ∀ k, ar.nodes.val[t.val]? = some (.Val k) →
      t ∈ results.val ∧ ∃ p, Has (wArena arB) st' p t.val)
    (hcol : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true)
    (hMv : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val)
    (tagsBelow : ∀ e ∈ stB.tags.val, e.1.val < arB.nodes.val.length)
    (sizesBelow : ∀ e ∈ stB.sizes.val, e.1.val < arB.nodes.val.length)
    (sizesPos : ∀ e ∈ st.sizes.val, 1#i64 ≤ e.2)
    (termRep : ∀ (w : U32), w ∈ st.terms.val → (∃ e ∈ stB.regs.val, e.2 = w) →
      ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → E.valNode = vn → E.view.Le hv →
        BeamcProofs.CertCheck.LiveWalk.Cov E.live arB stB →
        BeamcProofs.CertCheck.Walk.Pinned pin arB.nodes.val.length ρ →
        ∃ x, BeamcProofs.Sim.FullRepr E.view (ρ w.val) x ∧
          BeamcProofs.CertCheck.FactDefs.ObjFacts st w x)
    (site : BarSite Zn Zn' R R' hv hv' pin vn roots sv results arB stB st' csrW P P')
    (rootSlotStack : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → E.valNode = vn →
      ∀ e ∈ c.val, e.2.1 = 8#u8 →
        (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ roots.val ∧ Good R arB stB ad e.1) →
        (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8)
    (movedSlotZone : ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → E.valNode = vn →
      ∀ (b : U32) (k : I64) (w : U8), 0 < w.val → TermWord b k w st' →
        (∃ ep' w', ep'.val = stB.epoch.val + 1 ∧ (ep', w', b) ∈ stA.moved.val) →
        ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R arB stB stB.epoch.val (ApplyGc.ubS stB) roots u →
          (u.1, 8#u8, b) ∈ c.val → arB.nodes.val.length ≤ b.val →
          (R'.mem.read64 (ρ u.1.val) + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
          Zn'.heap (R'.mem.read64 (ρ u.1.val) + k.bv).toNat w.val)
    {mv : Nat → Option (BitVec 64)}
    (hmv : ∀ y w, mv y = some w →
      (arB.nodes.val.length ≤ y ∧
        (¬ ∃ e ∈ st'.regs.val, e.2.val = y) ∧
        (¬ ∃ e ∈ c.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = y) ∧
        ∃ ep' w0 b, b.val = y ∧ ep'.val = stB.epoch.val + 1 ∧ (ep', w0, b) ∈ stA.moved.val ∧
          (w0 ∈ st.terms.val ∨
            ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → E.valNode = vn → E.view.Le hv →
              BeamcProofs.CertCheck.LiveWalk.Cov E.live arB stB →
              BeamcProofs.CertCheck.Walk.Pinned pin arB.nodes.val.length ρ →
              ∃ val0, BeamcProofs.Sim.FullRepr E.view (ρ w0.val) val0) ∧
          ∃ r : U32, certcheck_mach.loc_in roots (.Reg r) = ok true ∧
            RegHolds stB r.val w0.val ∧ R'.reg r.val = w) ∨
      (arB.nodes.val.length ≤ y ∧
        ∃ e ∈ c.val, e.2.1 = 8#u8 ∧ arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = y ∧
          (∀ e' ∈ c.val, arB.nodes.val.length ≤ e'.2.2.val → e'.2.2.val = y → e'.1 = e.1) ∧
          ∀ E ρ φ, Coh Zn R arB stB E ρ φ → P E → R'.mem.read64 (ρ e.1.val) = w)) :
    BeamcProofs.CertCheck.WalkGcStep.GcMachPinMv mv Zn Zn' R R' hv hv' ma pin vn lits roots sv arB stB ar' st' P P' := by
  classical
  intro fa ba rb E ρ φ hc hP hpin hvn ema opq cv lt ll vw
  have evn := hvn
  obtain ⟨g, view', vle', hP', gImm, gReg, gSlot, gImmV, gZone, gCursor, gStable, gRes⟩ := site.move E ρ φ hc hP hpin hvn cv vw
  replace gReg := fun r hr => And.intro (gReg r hr).1
    fun v h => (gReg r hr).2 v (BeamcProofs.Sim.FullRepr.mono vw h)
  replace gSlot := fun ad w hm => And.intro (gSlot ad w hm).1
    fun v h => (gSlot ad w hm).2 v (BeamcProofs.Sim.FullRepr.mono vw h)
  obtain ⟨hstp, hg, hst2, hvt, wi, ⟨v1, hv1, est'⟩, wlen, wall, hl2w, srtA, -, mr⟩ := run
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨⟨ar3, hl2, fg32, hge32⟩, hl2r⟩, ch, hep1, -, hcar0, g12, hlen, hreg, hG, hT, hZ, hC, -⟩ := out
  have hcar := hcar0 rfl
  obtain ⟨Tnk, -, hTnk, hne2⟩ := hst2
  obtain ⟨opC, immC, argsC, rootsC, hkC, hcC⟩ := hcol
  rw [hTnk opC immC argsC rootsC hkC hcC] at hne2
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hne2
  obtain ⟨fg2, est3, -, -, hregs⟩ := wi
  obtain ⟨wf', fu', no', sm', -⟩ := fa
  -- the arenas
  have pB : ar.nodes.val <+: arB.nodes.val := ch.1.1.1
  have pA : arB.nodes.val <+: arA.nodes.val := g12.1
  have pF : arA.nodes.val <+: ar'.nodes.val := fg2.1
  have pre : arB.nodes.val <+: ar'.nodes.val := pA.trans pF
  have preW := wArena_prefix pre
  have noA : arA.overflow = false := no_back fg2.2.1 no'
  have noB : arB.overflow = false := no_back g12.2.1 noA
  have lenBA : arB.nodes.val.length ≤ arA.nodes.val.length := pA.length_le
  have lenB : ar.nodes.val.length ≤ arB.nodes.val.length := pB.length_le
  have len1 : (wArena arB).length = arB.nodes.val.length := by simp [wArena]
  have old : ∀ {i : Nat}, i < arB.nodes.val.length → (wArena ar')[i]? = (wArena arB)[i]? :=
    fun hi => wArena_getElem?_of_lt pre hi
  have lt1 : ∀ {i : Nat} {w : WNode}, (wArena arB)[i]? = some w → i < arB.nodes.val.length :=
    fun h => len1 ▸ (List.getElem?_eq_some_iff.mp h).1
  have liftB : ∀ {x : Nat} {nd : BeamcCore.Opt.ssa_sym.sym.Node}, ar.nodes.val[x]? = some nd →
      arB.nodes.val[x]? = some nd := fun hk => BeamcProofs.CertCheck.AddSound.prefix_getElem? pB hk
  have wFreshB : ∀ {x : Nat} {k : U32}, arB.nodes.val[x]? = some (.Fresh k) →
      (wArena arB)[x]? = some (.Fresh k) := fun hk =>
    BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
  have wValB : ∀ {x : Nat} {k : U32}, arB.nodes.val[x]? = some (.Val k) →
      (wArena arB)[x]? = some (.Val k) := fun hk =>
    BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
  -- every node above `arB` in `ar'` is a `Fresh`
  have newFresh : ∀ {i : Nat} {w : WNode}, arB.nodes.val.length ≤ i → (wArena ar')[i]? = some w →
      ∃ k, w = .Fresh k := by
    intro i w hi hw
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hw
    cases hn : ar'.nodes.val[i]? with
    | none => rw [hn] at hw; cases hw
    | some nd =>
      have nf : ∃ f, nd = .Fresh f := by
        by_cases hkA : i < arA.nodes.val.length
        · obtain ⟨t, ht⟩ := pF
          rw [← ht, List.getElem?_append_left hkA] at hn
          exact g12.2.2 noA i hi nd hn
        · exact fg2.2.2 no' i (by omega) nd hn
      obtain ⟨f, rfl⟩ := nf
      rw [hn] at hw
      exact ⟨f, (Option.some.inj hw).symm⟩
  -- every moved node recorded at `epoch + 1` is a fresh node above `arB`
  have moved_fresh : ∀ {ep' w x : U32}, ep'.val = stB.epoch.val + 1 → (ep', w, x) ∈ Mv.val →
      arB.nodes.val.length ≤ x.val ∧ x.val < arA.nodes.val.length ∧
      ∃ kf, (wArena ar')[x.val]? = some (.Fresh kf) := by
    intro ep' w x hep' hm
    obtain ⟨-, nw, hnw, hall⟩ := hl2r
    have hmnw : (ep', w, x) ∈ nw := by
      rw [hnw] at hm
      rcases List.mem_append.mp hm with h0 | h1
      · have hle0 : ep'.val ≤ stB.epoch.val := hMv _ h0; omega
      · exact h1
    rcases hall _ hmnw with ⟨-, hne, j, hj, hj', h2B, h2v, -⟩ | hq
    · dsimp only at h2B h2v
      rcases (hreg j hj hj').2 with ⟨heq, -⟩ | hf
      · exact absurd (by rw [← h2B, ← heq, h2v]) hne
      · obtain ⟨hge, kf, hkf⟩ := hf noA
        have hxA0 : x.val < arA.nodes.val.length := (List.getElem?_eq_some_iff.mp (h2v ▸ hkf)).1
        have hxA : x.val < (wArena arA).length := by simp [wArena]; exact hxA0
        refine ⟨h2v ▸ hge, hxA0, kf, ?_⟩
        rw [BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pF) hxA]
        exact BeamcProofs.CertCheck.SegStep.wArena_plain (h2v ▸ hkf) (by simp [decodeLeaf])
    · have hge : arB.nodes.val.length ≤ x.val := hq.2.2.2.2.1 noA
      obtain ⟨u, -, -, huc⟩ := hq.2.2.2.2.2
      rcases hcar (u.1, 8#u8, x) huc with ⟨-, -, -, -, -, -, w', hw', -⟩ | ⟨-, -, ⟨_, -, -, hn'⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
      · have := (List.getElem?_eq_some_iff.mp hw').1; simp only [wArena, List.length_map] at this; omega
      · have := (List.getElem?_eq_some_iff.mp (hn' noB)).1; simp only [wArena, List.length_map] at this; omega
      · cases hen
      · obtain ⟨hge', hxA0, kf, hkf⟩ := hfr noA
        have hxA : x.val < (wArena arA).length := by simp [wArena]; exact hxA0
        refine ⟨hge', hxA0, kf, ?_⟩
        rw [BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pF) hxA]
        exact BeamcProofs.CertCheck.SegStep.wArena_plain hkf (by simp [decodeLeaf])
  -- the state after the barrier, field by field
  have hepA : stA.epoch = stB.epoch := by rw [hstA]
  have hep : ie.val = stB.epoch.val + 1 := by
    have := UScalar.add_equiv stA.epoch 1#u32
    rw [hie] at this; simp at this; rw [← hepA]; omega
  have epoch' : st'.epoch = ie := by rw [est', est3, est2]
  have tags' : st'.tags = G := by rw [est', est3, est2, hstA]
  have ctx_slots' : st'.ctx_slots = C := by rw [est', est3, est2, hstA]
  have terms' : st'.terms.val = T.val ++ terms.val := by
    rw [est', est3]; show v.val = _; rw [hvt, est2, hstA]
  have er' : st'.epoch_regs.val = st'.regs.val := by rw [est']; exact hv1
  have room' : st'.room = 0#i64 := by rw [est', est3, est2]
  have slo' : st'.stack_lo = stB.stack_lo := by rw [est', est3, est2, hstA]
  have shi' : st'.stack_hi = stB.stack_hi := by rw [est', est3, est2, hstA]
  have ub' : st'.unboxed = stB.unboxed := by rw [est', est3, est2, hstA]
  have regs3 : st'.regs = st3.regs := by rw [est']
  have hle : stB.epoch.val ≤ st'.epoch.val := by rw [epoch', hep]; omega
  -- the registers after the barrier: kept by the boundary, a result, or a new `Fresh`
  have regCase : ∀ e ∈ st'.regs.val,
      (∃ e0 ∈ vv.val, e0.1.val = e.1.val ∧ e0.2 = e.2) ∨ e.2 ∈ results.val ∨
      arA.nodes.val.length ≤ e.2.val := by
    intro e he
    have hx : RegHolds st3 e.1.val e.2.val := ⟨e, by rw [← regs3]; exact he, rfl, rfl⟩
    rcases hregs _ _ hx with ⟨⟨e0, he0, h1, h2⟩, -⟩ | ⟨j, -, hj, -, ⟨hne, hy⟩ | ⟨-, hlo⟩⟩
    · refine .inl ⟨e0, ?_, h1, UScalar.eq_of_val_eq h2⟩
      have : e0 ∈ st2.regs.val := he0
      rw [est2, hstA] at this; exact this
    · have hj' : j < stp.writes.val.length := by rw [← wlen]; exact hj
      have hmem := (wall j hj hj').2.2 hne
      have : e.2 = ws.val[j].val := UScalar.eq_of_val_eq hy
      rw [this]; exact .inr (.inl hmem)
    · rcases hlo with hlo | hov
      · exact .inr (.inr hlo)
      · rw [no'] at hov; cases hov
  have resB : ∀ y ∈ results.val, y.val < arB.nodes.val.length ∧
      ((∃ k, arB.nodes.val[y.val]? = some (.Fresh k)) ∨ ∃ k, arB.nodes.val[y.val]? = some (.Val k)) := by
    intro y hy
    rcases resNodes y hy with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 lenB, .inl ⟨k, liftB hk⟩⟩
    · exact ⟨lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 lenB, .inr ⟨k, liftB hk⟩⟩
  -- the memory after the barrier: a carried word, or a result in a `ctx` word
  have memCase : ∀ e ∈ st'.mem.val, e ∈ c.val ∨ (CtxXNode ar e.1.val ∧ e.2.2 ∈ results.val) := by
    intro e he
    have he3 : e ∈ st3.mem.val := by rw [est'] at he; exact he
    rw [mr.mem] at he3
    rcases List.mem_append.mp he3 with h | h
    · exact .inl h
    · obtain ⟨-, ha, hv⟩ := mr.vals e h
      exact .inr ⟨ctxXNode_of ha, hv⟩
  have ctxNotSp : ∀ x o, CtxOff (wArena arB) x o → ¬ BeamcProofs.CertCheck.HomesSp.SpTerm (wArena arB) x := by
    intro x o hctx hsp
    rcases hctx with ⟨hx, -⟩ | ⟨b, k, -, hb, -, ⟨hx, -⟩ | ⟨hx, -⟩⟩
    · obtain ⟨w, hw, hs⟩ := hsp x .refl; rw [hx] at hw; cases hw; simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
    · obtain ⟨w, hw, hs⟩ := hsp b.val (.single ⟨_, hx, rfl, b, by simp [kidsW], rfl⟩)
      rw [hb] at hw; cases hw; simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
    · obtain ⟨w, hw, hs⟩ := hsp b.val (.single ⟨_, hx, rfl, b, by simp [kidsW], rfl⟩)
      rw [hb] at hw; cases hw; simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
  have memCtxLt : ∀ e ∈ st'.mem.val, ∀ o, CtxOff (wArena arB) e.1.val o → e.2.2.val < arB.nodes.val.length := by
    intro e he o ho
    rcases memCase e he with h | ⟨-, h⟩
    · rcases hcar e h with ⟨-, -, -, _, -, -, w, hw, -⟩ | ⟨-, -, ⟨_, -, -, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, ⟨-, hsp⟩, -⟩
      · exact lt1 hw
      · exact lt1 (hn noB)
      · cases hen
      · exact absurd hsp (ctxNotSp e.1.val o ho)
    · exact (resB _ h).1
  have moved_uniq : ∀ {ep1 ep2 w1 w2 b : U32},
      ep1.val = stB.epoch.val + 1 → ep2.val = stB.epoch.val + 1 →
      (ep1, w1, b) ∈ Mv.val → (ep2, w2, b) ∈ Mv.val →
      b.val < ar3.nodes.val.length → w1 = w2 := by
    intro ep1 ep2 w1 w2 b hep1' hep2' hm1 hm2 hlt3
    obtain ⟨-, nw, hnw, hall⟩ := hl2r
    have hm1' : (ep1, w1, b) ∈ nw := by
      rw [hnw] at hm1
      rcases List.mem_append.mp hm1 with h0 | h1
      · have hle0 : ep1.val ≤ stB.epoch.val := hMv _ h0; omega
      · exact h1
    have hm2' : (ep2, w2, b) ∈ nw := by
      rw [hnw] at hm2
      rcases List.mem_append.mp hm2 with h0 | h1
      · have hle0 : ep2.val ≤ stB.epoch.val := hMv _ h0; omega
      · exact h1
    have noSlot : ∀ {m : U32 × U32 × U32}, m.2.2 = b →
        ¬ (true = true ∧ SlotNameOf R arB stB roots c.val m arA) := by
      intro m hmb hq
      obtain ⟨-, hsq⟩ := hq
      have hge := hsq.2.2.2.1 noA
      obtain ⟨u, -, -, huc⟩ := hsq.2.2.2.2
      have h3 := (hge32 rfl noA).1 (u.1, 8#u8, m.2.2) huc hge
      rw [hmb] at h3; omega
    obtain ⟨-, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩ := (hall _ hm1').resolve_right (noSlot rfl)
    obtain ⟨-, -, j2, hj2, hj2', h2B2, h2v2, -⟩ := (hall _ hm2').resolve_right (noSlot rfl)
    dsimp only at h2B1 h2v1 h2B2 h2v2
    have hge1 : arB.nodes.val.length ≤ b.val := by
      rcases (hreg j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
      · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
      · exact h2v1 ▸ (hf noA).1
    have belowB : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
      fun e0 he0 => ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
    have no3 : ar3.overflow = false := no_back fg32.2.1 noA
    have fr := ApplyGc.loop2_fresh belowB hl2 no3
    have hr1 : vv.val[j1].1 = stB.regs.val[j1].1 := (hreg j1 hj1 hj1').1
    have hr2 : vv.val[j2].1 = stB.regs.val[j2].1 := (hreg j2 hj2 hj2').1
    have heqR : vv.val[j1].1 = vv.val[j2].1 :=
      fr _ (List.getElem_mem hj1') _ (List.getElem_mem hj2') (by rw [h2v1]; exact hge1) (by rw [h2v1, h2v2])
    have hstR : stB.regs.val[j1].1 = stB.regs.val[j2].1 := by rw [← hr1, ← hr2, heqR]
    have hjj : j1 = j2 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := List.pairwise_iff_getElem.mp ba.1 j1 j2 hj1 hj2 hlt
        rw [hstR] at this; exact Nat.lt_irrefl _ this
      · have := List.pairwise_iff_getElem.mp ba.1 j2 j1 hj2 hj1 hgt
        rw [hstR] at this; exact Nat.lt_irrefl _ this
    subst hjj
    rw [← h2B1, h2B2]
  -- a node at or above `arB` is held by one register
  have oneB : FinishBarrierRun.OneAbove st3 arB.nodes.val.length := by
    have belowB : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
      fun e0 he0 => ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
    have no3 : ar3.overflow = false := no_back fg32.2.1 noA
    have fr := ApplyGc.loop2_fresh belowB hl2 no3
    refine FinishBarrierRun.freshOne_of_loop2 (ar0 := arA) (by rw [est2]; exact srtA) lenBA ?_ ?_ ?_ hl2w no'
    · rintro r y ⟨e, he, rfl, rfl⟩
      have he' : e ∈ vv.val := by
        have : e ∈ st2.regs.val := he
        rw [est2, hstA] at this; exact this
      obtain ⟨e0, he0, -, ⟨h2, -⟩ | hf⟩ := regOK_of_mem hlen hreg he'
      · rw [h2]; exact lt_of_lt_of_le (belowB e0 he0) lenBA
      · obtain ⟨-, k, hk⟩ := hf noA
        exact (List.getElem?_eq_some_iff.mp hk).1
    · rintro r1 r2 y ⟨e1, he1, rfl, rfl⟩ ⟨e2, he2, rfl, hy⟩ hn
      have m : ∀ e ∈ st2.regs.val, e ∈ vv.val := by
        intro e he
        rw [est2, hstA] at he; exact he
      rw [fr e1 (m e1 he1) e2 (m e2 he2) hn (UScalar.eq_of_val_eq hy.symm)]
    · intro j hj hne
      have hj' : j < stp.writes.val.length := by rw [← wlen]; exact hj
      exact (resB _ ((wall j hj hj').2.2 hne)).1
  have freshU : ∀ e1 ∈ st'.regs.val, ∀ e2 ∈ st'.regs.val, arB.nodes.val.length ≤ e1.2.val →
      e1.2 = e2.2 → e1.1.val = e2.1.val := by
    intro e1 he1 e2 he2 hn heq
    exact oneB _ _ e1.2.val ⟨e1, by rw [← regs3]; exact he1, rfl, rfl⟩
      ⟨e2, by rw [← regs3]; exact he2, rfl, by rw [heq]⟩ hn
  have nt := unbLane E ρ φ hc hP evn
  have notTermS : ∀ x, Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) x →
      ¬ TermNode (wArena arB) E x := by
    intro x hs ht
    obtain ⟨w, hw, hnv, -⟩ := hs x .refl
    rcases hnv with hnv | hu
    · obtain ⟨hv, -⟩ := ht; rw [hw] at hv; simp [hnv] at hv
    · exact nt x w hw hu ht
  have rn := resNew E ρ φ hc
  have notTermVn : ∀ {i : Nat} {k : U32}, ¬ TermNode (wArena arB) E i → (wArena arB)[i]? = some (.Val k) →
      ∀ v, vn i ≠ some (.Term, v) := by
    intro i k ht hk v hv
    exact ht ⟨by rw [hk]; rfl, v, by rw [hvn]; exact hv⟩
  -- a `Term`-lane result: no node of the base state, no literal reaches it
  have resTnew : ∀ i, ResT (wArena arB) E results st' i →
      ¬ StateNode stB i ∧ ∀ p ∈ lits.v.val, ¬ Reaches (wArena arB) p.1.val i := by
    rintro i ⟨ht, ⟨y, hy, rfl⟩, -⟩
    exact rn y hy ht
  -- the new words
  let fv : Nat → BitVec 64 := fun i =>
    if h : ∃ e ∈ c.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = i then
      R'.mem.read64 (ρ (Classical.choose h).1.val)
    else if i < arB.nodes.val.length ∧ ¬ ResT (wArena arB) E results st' i then relocW (wArena arB) E g ρ i
    else if h : ∃ p : Place, Has (wArena arB) st' p i then (Classical.choose h).word E.ctx R'
    else if h : ∃ m ∈ Mv.val, m.1.val = stB.epoch.val + 1 ∧ m.2.2.val = i then
      g (ρ (Classical.choose h).2.1.val)
    else 0
  let live' : Nat → Prop := BarLive R roots results arB st' E ρ
  let E0 : WEnv :=
    { E with view := view', epoch := st'.epoch.val, csr := fun k => some (csrW k) }
  have fv_old : ∀ {i : Nat}, i < arB.nodes.val.length → ¬ ResT (wArena arB) E results st' i →
      fv i = relocW (wArena arB) E g ρ i := by
    intro i hi hr
    have hnc : ¬ ∃ e ∈ c.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = i := by
      rintro ⟨e, -, hge, heq⟩; omega
    simp only [fv, dif_neg hnc]
    exact if_pos ⟨hi, hr⟩
  have fv_ret : ∀ {i : Nat}, (arB.nodes.val.length ≤ i ∨ ResT (wArena arB) E results st' i) →
      ¬ (∃ e ∈ c.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = i) →
      (∃ p : Place, Has (wArena arB) st' p i) → fv i = retW (wArena arB) E.ctx R' st' i := by
    intro i h hnc hex
    simp only [fv, dif_neg hnc]
    rw [if_neg (by rintro ⟨hi, hr⟩; rcases h with h | h <;> first | omega | exact hr h), dif_pos hex]
    unfold retW
    rw [dif_pos hex]
  have fv_barW : ∀ {i : Nat}, i < arB.nodes.val.length →
      fv i = barW (wArena arB) E g ρ R' results st' i := by
    intro i hi
    by_cases hr : ResT (wArena arB) E results st' i
    · rw [fv_ret (.inr hr) (by rintro ⟨e, -, hge, heq⟩; omega) hr.2.2, barW, if_pos hr]
    · rw [fv_old hi hr, barW, if_neg hr]
  -- the word at a place: a new `Fresh`'s, a `Term`-lane result's
  have oneU : ∀ i, arB.nodes.val.length ≤ i → ∀ p1 p2, Has (wArena arB) st' p1 i → Has (wArena arB) st' p2 i →
      p1 = p2 := by
    intro i hi p1 p2 h1 h2
    cases p1 with
    | ctx o1 =>
      obtain ⟨e1, he1, ho1, hx1⟩ := h1
      have := memCtxLt e1 he1 o1 ho1
      omega
    | reg r1 =>
      cases p2 with
      | ctx o2 =>
        obtain ⟨e2, he2, ho2, hx2⟩ := h2
        have := memCtxLt e2 he2 o2 ho2
        omega
      | reg r2 =>
        obtain ⟨e1, he1, rfl, hx1⟩ := h1
        obtain ⟨e2, he2, rfl, hx2⟩ := h2
        rw [freshU e1 he1 e2 he2 (by omega) (UScalar.eq_of_val_eq (by rw [hx1, hx2]))]
  have retW_eq : ∀ p i, Has (wArena arB) st' p i →
      (arB.nodes.val.length ≤ i ∨ ResT (wArena arB) E results st' i) →
      retW (wArena arB) E.ctx R' st' i = p.word E.ctx R' := by
    intro p i hp h
    have hex : ∃ p, Has (wArena arB) st' p i := ⟨p, hp⟩
    unfold retW
    rw [dif_pos hex]
    have hm := Classical.choose_spec hex
    rcases h with h | ⟨ht, ⟨y, hy, rfl⟩, -⟩
    · rw [oneU i h _ p hm hp]
    · rw [resOne E ρ φ hc y hy ht _ p hm hp]
  have ag : EnvAgree (wArena arB) st'.epoch.val E E0 := by
    refine ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  have notResV : ∀ {i : Nat} {w : WNode}, (wArena arB)[i]? = some w → isValueNode w = false →
      ¬ ResT (wArena arB) E results st' i := by
    rintro i w hw hnv ⟨⟨hv, -⟩, -⟩
    rw [hw] at hv; simp [hnv] at hv
  have hfv : ∀ i w, (wArena arB)[i]? = some w → isValueNode w = false → fv i = ρ i := by
    intro i w hw hnv
    rw [fv_old (lt1 hw) (notResV hw hnv), relocW, if_neg]
    rintro ⟨hv, -⟩
    rw [hw] at hv
    simp [hnv] at hv
  have hub : UnbKeep (wArena arB) (ApplyGc.ubS stB) fv ρ := by
    intro i w hw hu
    have hnt := nt i w hw hu
    rw [fv_old (lt1 hw) (fun h => hnt h.1), relocW, if_neg hnt]
  -- a result's new word is the word at the place it came back in
  have resWord : ∀ p, ∀ y ∈ results.val, Has (wArena arB) st' p y.val → fv y.val = p.word E.ctx R' := by
    intro p y hy h
    obtain ⟨hb, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := resB _ hy
    · rw [hfv _ _ (wFreshB hk) rfl]
      exact (hpin _ _ (resFresh E hP p y hy h k (wFreshB hk))).2
    · by_cases ht : TermNode (wArena arB) E y.val
      · have hr : ResT (wArena arB) E results st' y.val := ⟨ht, ⟨y, hy, rfl⟩, p, h⟩
        rw [fv_ret (.inr hr) (by rintro ⟨e, -, hge, heq⟩; omega) ⟨p, h⟩]
        exact retW_eq p _ h (.inr hr)
      · rw [fv_old hb (fun h => ht h.1), relocW, if_neg ht]
        exact (hpin _ _ (resPin E hP p y hy h k (wValB hk) (notTermVn ht (wValB hk)))).2
  -- a register of the boundary's state: its entry in the base
  have regBase : ∀ e ∈ vv.val, ∃ e0 ∈ stB.regs.val, e.1 = e0.1 ∧
      ((e.2 = e0.2 ∧ Keep arA stB.epoch.val stB true roots sv e) ∨
        (arB.nodes.val.length ≤ e.2.val ∧ ∃ k, arA.nodes.val[e.2.val]? = some (.Fresh k))) := by
    intro e he
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | hf⟩ := regOK_of_mem hlen hreg he
    · exact ⟨e0, he0, h1, .inl ⟨h2, hk⟩⟩
    · exact ⟨e0, he0, h1, .inr (hf noA)⟩
  have holds : ∀ e0 ∈ stB.regs.val, R.reg e0.1.val = ρ e0.2.val :=
    fun e0 he0 => hc.hm.regs _ _ ⟨e0, he0, rfl, rfl⟩
  have below : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
    fun e0 he0 => ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
  have grows : BeamcProofs.CertCheck.AddSound.Grows arB ar' := ⟨pre, fun h => fg2.2.1 (g12.2.1 h)⟩
  have liveOf : ∀ x, StateNode stB x → ((wArena arB)[x]?.any isValueNode) = true → E.live x := by
    intro x hx hv
    obtain ⟨w, hw⟩ : ∃ w, (wArena arB)[x]? = some w := by
      cases h : (wArena arB)[x]? with
      | none => rw [h] at hv; cases hv
      | some w => exact ⟨w, rfl⟩
    exact cv x (.inl hx) ar' grows no' sm' wf' x .refl (by rw [old (lt1 hw)]; exact hv)
  -- a live `Term` value node's word represents its value
  have termRepr : ∀ x, TermNode (wArena arB) E x → E.live x →
      ∃ val, BeamcProofs.Sim.FullRepr E.view (ρ x) val := by
    rintro x ⟨hv, val, hvn⟩ hl
    obtain ⟨t, v', hvn', hlr⟩ := hc.pv.value x hl hv
    rw [hvn] at hvn'
    cases hvn'
    exact ⟨val, hlr⟩
  -- a `Term` value node's new word represents its value when its old word was a root's
  have moveTerm : ∀ i, TermNode (wArena arB) E i → HeldW R (wArena arB) E ρ roots (ρ i) →
      ∀ val, BeamcProofs.Sim.FullRepr E.view (ρ i) val →
        BeamcProofs.Sim.FullRepr view' (g (ρ i)) val := by
    intro i _ hh val hr
    rcases hh with ⟨r, hr0, hw⟩ | ⟨ad, wd, hm, hw⟩ | himm
    · obtain ⟨e1, e2⟩ := gReg r hr0
      rw [← hw, ← e1 (.inr ⟨val, hw ▸ hr⟩)]; exact e2 val (hw ▸ hr)
    · obtain ⟨e1, e2⟩ := gSlot ad wd hm
      rw [← hw, ← e1 (.inr ⟨val, hw ▸ hr⟩)]; exact e2 val (hw ▸ hr)
    · rw [gImm _ himm]; exact gImmV _ _ himm hr
  -- a root register of the boundary's state holding a value node: a live `Term` node
  have rootTerm : ∀ e ∈ vv.val, certcheck_mach.loc_in roots (.Reg e.1) = ok true →
      (∃ w, (wArena arB)[e.2.val]? = some w ∧ isValueNode w = true) →
      TermNode (wArena arB) E e.2.val := by
    intro e he hr ⟨w, hw, hv⟩
    obtain ⟨e0, he0, h1, ⟨h2, -⟩ | ⟨hl, k, hk⟩⟩ := regBase e he
    · have hsn : StateNode stB e.2.val := .inl ⟨e0, he0, by rw [h2]⟩
      have hv1 : ((wArena arB)[e.2.val]?.any isValueNode) = true := by rw [hw]; simpa using hv
      obtain ⟨t, val, hvn, -⟩ := hc.pv.value _ (liveOf _ hsn hv1) hv1
      have ht := (termRoots E ρ φ hc hP evn).1 e (by rw [hstA]; exact he) hr
        (by rw [wArena_getElem?_of_lt pA (lt1 hw)]; exact hv1) t val hvn
      subst ht
      exact ⟨hv1, val, hvn⟩
    · exact absurd (lt1 hw) (by omega)
  -- the carried words
  have carryOld : ∀ e ∈ c.val, StateNode stB e.2.2.val ∨
      (∃ k, (wArena arB)[e.2.2.val]? = some (.Csr k)) ∨
      (∃ f, arA.nodes.val[e.2.2.val]? = some (.Fresh f) ∧ arB.nodes.val.length ≤ e.2.2.val) := by
    intro e he
    rcases hcar e he with ⟨-, -, hwr, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
    · obtain ⟨e', he', heq, -⟩ := hwr noB
      exact .inl (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
    · exact .inr (.inl ⟨_, hn noB⟩)
    · cases hen
    · obtain ⟨hl1, -, f, hf⟩ := hfr noA
      exact .inr (.inr ⟨f, hf, hl1⟩)
  have addrStable : ∀ e ∈ c.val, Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) e.1.val := by
    intro e he
    rcases hcar e he with ⟨ha, -⟩ | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩ | ⟨hen, -⟩ | ⟨-, ha, -⟩
    · exact ha.1
    · obtain ⟨r', hm⟩ := ApplyGc.csr_home_slot_mem hr hne
      exact homes r' e.1 hm
    · cases hen
    · exact ha.1
  have memStable : ∀ e ∈ st'.mem.val, Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) e.1.val := by
    intro e he
    rcases memCase e he with h | ⟨h, -⟩
    · exact addrStable e h
    · exact FinishBarrierCollect.ctxX_stable (h.mono pB)
  have carryLive : ∀ e ∈ c.val, ((wArena arB)[e.2.2.val]?.any isValueNode) = true →
      StateNode stB e.2.2.val := by
    intro e he hv
    rcases carryOld e he with h | ⟨k, hk⟩ | ⟨f, -, hge⟩
    · exact h
    · rw [hk] at hv; simp [isValueNode] at hv
    · exfalso
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena arB)[e.2.2.val]?.isSome by
        rw [← Option.ne_none_iff_isSome]; intro h0; rw [h0] at hv; simp at hv)
      have := lt1 hw'; omega
  have carryRoot : ∀ e ∈ c.val, ((wArena arB)[e.2.2.val]?.any isValueNode) = true →
      e.2.2.val < arB.nodes.val.length ∧ TermNode (wArena arB) E e.2.2.val ∧
      ∃ ad, opt_verify.seg.Loc.Mem ad e.2.1 ∈ roots.val ∧ ρ e.1.val = evalC (wArena arB) E ρ R ad.val ∧
        R.mem.read64 (ρ e.1.val) = ρ e.2.2.val := by
    intro e he hv
    rcases hcar e he with ⟨-, hm8, -, ad, hm, ⟨-, hgood⟩, w, hw, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
    · have hb : e.2.2.val < arB.nodes.val.length := lt1 hw
      have hl := liveOf _ (carryLive e he hv) hv
      obtain ⟨t, val, hvn, -⟩ := hc.pv.value _ hl hv
      have ht := (termRoots E ρ φ hc hP evn).2 e he (by rw [wArena_getElem?_of_lt pA hb]; exact hv) t val hvn
      subst ht
      have hg := hgood (slotTree ad _ hm).1 E ρ φ hc
      unfold GoodV at hg
      rw [(slotTree ad _ hm).2] at hg
      exact ⟨hb, ⟨hv, val, hvn⟩, ad, hm, hg, hm8 (carry8 s8 (hcar e he)) E ρ φ hc⟩
    · rw [hn noB] at hv; simp [isValueNode] at hv
    · cases hen
    · exfalso
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena arB)[e.2.2.val]?.isSome by
        rw [← Option.ne_none_iff_isSome]; intro h0; rw [h0] at hv; simp at hv)
      have := lt1 hw'; have := (hfr noA).1; omega
  -- a register of the boundary's state
  have regNodeV : ∀ e ∈ vv.val, (e.2.val < arB.nodes.val.length ∧ TermNode (wArena arB) E e.2.val ∧
        StateNode stB e.2.val ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
        R.reg e.1.val = ρ e.2.val) ∨
      (e.2.val < arB.nodes.val.length ∧ Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) e.2.val ∧
        R.reg e.1.val = ρ e.2.val ∧ R'.reg e.1.val = R.reg e.1.val ∧ StateNode stB e.2.val) ∨
      (e.2.val < arB.nodes.val.length ∧ ∃ k, (wArena arB)[e.2.val]? = some (.Csr k)) ∨
      arB.nodes.val.length ≤ e.2.val := by
    intro e he
    obtain ⟨e0, he0, h1, ⟨h2, hk⟩ | ⟨hl, -⟩⟩ := regBase e he
    · have hb : e.2.val < arB.nodes.val.length := by rw [h2]; exact below e0 he0
      have hR : R.reg e.1.val = ρ e.2.val := by rw [h1, holds e0 he0, h2]
      have hsn : StateNode stB e.2.val := .inl ⟨e0, he0, by rw [h2]⟩
      rcases hk with ⟨k, hk, -, -⟩ | ⟨hr, w, hw, hv, -⟩ | ⟨hr, c0, hcc, himm⟩ | ⟨hkr, hnr, hs⟩
      · refine .inr (.inr (.inl ⟨hb, k, ?_⟩))
        rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pA) (len1 ▸ hb)]; exact hk
      · have hw1 : (wArena arB)[e.2.val]? = some w := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pA) (len1 ▸ hb)]; exact hw
        exact .inl ⟨hb, rootTerm e he hr ⟨w, hw1, hv⟩, hsn, hr, hR⟩
      · have hcc1 : (wArena arB)[e.2.val]? = some (.Imm c0) := by
          rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pA) (len1 ▸ hb)]; exact hcc
        refine .inr (.inl ⟨hb, stable_leaf hcc1 rfl rfl rfl, hR, ?_, hsn⟩)
        have h3 : R.reg e.1.val &&& 3#64 = 3#64 := by
          rw [hR, hc.pv.imm _ c0 hcc1]; exact imm_tag himm
        rw [(gReg e.1 hr).1 (.inl h3), hR, hc.pv.imm _ c0 hcc1]
        exact gImm _ (imm_tag himm)
      · have hs1 := Stable.down preW wf' (len1 ▸ hb) (ApplyGc.Stable.up (wArena_prefix pF) hs)
        exact .inr (.inl ⟨hb, hs1, hR,
          site.keptReg e ((Prod.ext h1 h2 : e = e0) ▸ he0) hkr hnr hs1, hsn⟩)
    · exact .inr (.inr (.inr hl))
  have mvv : ∀ {e0 e : U32 × U32}, e0.1.val = e.1.val → e0.2 = e.2 → e0 = e := by
    intro e0 e h1 h2
    exact Prod.ext (UScalar.eq_of_val_eq h1) h2
  -- a register after the barrier: the boundary's, a result, or a new `Fresh`
  have regNode : ∀ e ∈ st'.regs.val, (e.2.val < arB.nodes.val.length ∧ TermNode (wArena arB) E e.2.val ∧
        StateNode stB e.2.val ∧ certcheck_mach.loc_in roots (.Reg e.1) = ok true ∧
        R.reg e.1.val = ρ e.2.val) ∨
      (e.2.val < arB.nodes.val.length ∧ Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) e.2.val ∧
        R.reg e.1.val = ρ e.2.val ∧ R'.reg e.1.val = R.reg e.1.val ∧ StateNode stB e.2.val) ∨
      (e.2.val < arB.nodes.val.length ∧ ∃ k, (wArena arB)[e.2.val]? = some (.Csr k)) ∨
      arB.nodes.val.length ≤ e.2.val ∨
      (e.2 ∈ results.val ∧ e.2.val < arB.nodes.val.length ∧
        ((∃ k, (wArena arB)[e.2.val]? = some (.Fresh k)) ∨ ∃ k, (wArena arB)[e.2.val]? = some (.Val k))) := by
    intro e he
    rcases regCase e he with ⟨e0, he0, h1, h2⟩ | hr | hl
    · obtain rfl := mvv h1 h2
      rcases regNodeV e0 he0 with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · obtain ⟨hb, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := resB _ hr
      · exact .inr (.inr (.inr (.inr ⟨hr, hb, .inl ⟨k, wFreshB hk⟩⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hr, hb, .inr ⟨k, wValB hk⟩⟩)))
    · exact .inr (.inr (.inr (.inl (le_trans lenBA hl))))
  -- the re-evaluated word of an old node that is GC-stable or a value node, not a result
  have cvOld : ∀ x, x < arB.nodes.val.length → ¬ ResT (wArena arB) E results st' x →
      (Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) x ∨ ((wArena arB)[x]?.any isValueNode) = true) →
      collectVal (wArena ar') E0 ρ φ fv x = relocW (wArena arB) E g ρ x := by
    intro x hx hrx hsv
    rcases hsv with hs | hv
    · have e1 : collectVal (wArena ar') E0 ρ φ fv x = ρ x :=
        stable_eval preW wf' hc.pv hc.fv ag hfv (fun _ => rfl) hub x (hs.ep_mono hle)
      rw [e1, relocW, if_neg (notTermS x hs)]
    · obtain ⟨w, hw⟩ : ∃ w, (wArena arB)[x]? = some w := by
        cases h : (wArena arB)[x]? with
        | none => rw [h] at hv; cases hv
        | some w => exact ⟨w, rfl⟩
      have hv' : isValueNode w = true := by rw [hw] at hv; simpa using hv
      show ρx (wArena ar') 0 E0 ρ φ fv φ x = _
      rw [ρx_new wf' (Nat.zero_le x), old hx, hw, BeamcProofs.CertCheck.Extend.nodeVal_of_value hv',
        fv_old hx hrx]
  -- a base state node is no result of the `Term` lane
  have notResS : ∀ x, StateNode stB x → ¬ ResT (wArena arB) E results st' x :=
    fun x hx hr => (resTnew x hr).1 hx
  -- the value nodes the registers hold are live
  have regLiveV : ∀ e ∈ vv.val, ((wArena ar')[e.2.val]?.any isValueNode) = true → live' e.2.val := by
    intro e he hv
    rcases regNodeV e he with ⟨hb, ht, hsn, hr, hR⟩ | ⟨hb, hs, -, -, hsn⟩ | ⟨hb, k, hk⟩ | hl
    · rw [old hb] at hv
      exact .inl ⟨hb, liveOf _ hsn hv, fun _ => .inl ⟨e.1, hr, hR⟩⟩
    · rw [old hb] at hv
      exact .inl ⟨hb, liveOf _ hsn hv, fun ht => absurd ht (notTermS _ hs)⟩
    · rw [old hb, hk] at hv; simp [isValueNode] at hv
    · obtain ⟨w, hw⟩ : ∃ w, (wArena ar')[e.2.val]? = some w := by
        cases h : (wArena ar')[e.2.val]? with
        | none => rw [h] at hv; cases hv
        | some w => exact ⟨w, rfl⟩
      obtain ⟨k, rfl⟩ := newFresh hl hw
      rw [hw] at hv; simp [isValueNode] at hv
  -- a result `Val` a place holds: live, `Term`-lane ones as results
  have resLive : ∀ p, ∀ y ∈ results.val, Has (wArena arB) st' p y.val → ∀ k,
      (wArena arB)[y.val]? = some (.Val k) → live' y.val :=
    fun p y hy hp k hk => .inr ⟨p, hp, ⟨y, hy, rfl⟩, k, hk⟩
  have regLive : ∀ e ∈ st'.regs.val, ((wArena ar')[e.2.val]?.any isValueNode) = true → live' e.2.val := by
    intro e he hv
    rcases regCase e he with ⟨e0, he0, h1, h2⟩ | hr | hl
    · obtain rfl := mvv h1 h2; exact regLiveV e0 he0 hv
    · obtain ⟨hb, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := resB _ hr
      · rw [old hb, wFreshB hk] at hv; simp [isValueNode] at hv
      · exact resLive _ _ hr (Has.of_reg he) k (wValB hk)
    · obtain ⟨w, hw⟩ : ∃ w, (wArena ar')[e.2.val]? = some w := by
        cases h : (wArena ar')[e.2.val]? with
        | none => rw [h] at hv; cases hv
        | some w => exact ⟨w, rfl⟩
      obtain ⟨k, rfl⟩ := newFresh (le_trans lenBA hl) hw
      rw [hw] at hv; simp [isValueNode] at hv
  have carryWordLive : ∀ e ∈ c.val, ((wArena ar')[e.2.2.val]?.any isValueNode) = true →
      live' e.2.2.val := by
    intro e he hv
    rcases hcar e he with ⟨-, -, -, -, -, -, w, hw, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
    · have hb := lt1 hw
      rw [old hb] at hv
      obtain ⟨-, -, ad, hm, hev, hrd⟩ := carryRoot e he hv
      refine .inl ⟨hb, liveOf _ (carryLive e he hv) hv, fun _ => .inr (.inl ⟨ad, e.2.1, hm, ?_⟩)⟩
      rw [← hev, hrd]
    · have hb := lt1 (hn noB)
      rw [old hb, hn noB] at hv; simp [isValueNode] at hv
    · cases hen
    · obtain ⟨hl1, -, f, hf⟩ := hfr noA
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (show (wArena ar')[e.2.2.val]?.isSome by
        rw [← Option.ne_none_iff_isSome]; intro h0; rw [h0] at hv; simp at hv)
      obtain ⟨k, rfl⟩ := newFresh (Nat.le_trans hl1 (Nat.le_refl _)) hw'
      rw [hw'] at hv; simp [isValueNode] at hv
  have memPlace : ∀ e ∈ st'.mem.val, CtxXNode ar e.1.val → ∃ off, CtxOff (wArena arB) e.1.val off ∧
      Has (wArena arB) st' (.ctx off) e.2.2.val := by
    intro e he h
    obtain ⟨off, ho⟩ := ctxOff_of (h.mono pB)
    exact ⟨off, ho, e, he, ho, rfl⟩
  have memWordLive : ∀ e ∈ st'.mem.val, ((wArena ar')[e.2.2.val]?.any isValueNode) = true →
      live' e.2.2.val := by
    intro e he hv
    rcases memCase e he with h | ⟨ha, hr⟩
    · exact carryWordLive e h hv
    · obtain ⟨off, -, hp⟩ := memPlace e he ha
      obtain ⟨hb, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := resB _ hr
      · rw [old hb, wFreshB hk] at hv; simp [isValueNode] at hv
      · exact resLive _ _ hr hp k (wValB hk)
  have heldLive : ∀ x : U32, Held arA stB.epoch.val (ApplyGc.ubS stB) vv.val c.val x →
      StateNode stB x.val → ((wArena ar')[x.val]?.any isValueNode) = true → live' x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs) hsn hv
    · exact regLiveV e he hv
    · exact carryWordLive e he hv
    · obtain ⟨w, hw, -⟩ := hs _ .refl
      by_cases hb : x.val < arB.nodes.val.length
      · have hs1 := Stable.down preW wf' (len1 ▸ hb) (ApplyGc.Stable.up (wArena_prefix pF) hs)
        rw [old hb] at hv
        exact .inl ⟨hb, liveOf _ hsn hv, fun ht => absurd ht (notTermS _ hs1)⟩
      · have hxA : x.val < (wArena arA).length := (List.getElem?_eq_some_iff.mp hw).1
        have hw' : (wArena ar')[x.val]? = some w := by
          rw [BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pF) hxA]; exact hw
        obtain ⟨k, rfl⟩ := newFresh (by omega) hw'
        rw [hw'] at hv; simp [isValueNode] at hv
  have unbOld : ∀ x, StateNode stB x → BeamcProofs.CertCheck.WalkGc.UnbLive (wArena arB)
      (ApplyGc.ubS stB) live' x := by
    intro x hx y w hy hw hu
    have hv1 := unb_value hu
    have hyl := lt1 hw
    refine .inl ⟨hyl, cv x (.inl hx) ar' grows no' sm' wf' y (Reaches.of_prefix preW hy)
      (by rw [old hyl, hw]; simpa using hv1), fun ht => absurd ht (nt y w hw hu)⟩
  have notCsrS : ∀ x k, (wArena arB)[x]? = some (.Csr k) →
      ¬ Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) x := by
    intro x k hk hs
    obtain ⟨w, hw, -, -, -, hc'⟩ := hs x .refl
    rw [hk] at hw; cases hw; simp [isCsr] at hc'
  -- a result leaf: the unboxed value nodes it reaches (itself) are live
  have unbRes : ∀ x, x < arB.nodes.val.length →
      ((∃ k, (wArena arB)[x]? = some (.Fresh k)) ∨
        ∃ k, (wArena arB)[x]? = some (.Val k) ∧ ∃ p, ∃ y ∈ results.val, y.val = x ∧ Has (wArena arB) st' p x) →
      BeamcProofs.CertCheck.WalkGc.UnbLive (wArena arB) (ApplyGc.ubS stB) live' x := by
    intro x _ hx y w hy hw hu
    rcases hx with ⟨k, hk⟩ | ⟨k, hk, p, r, hr, rfl, hp⟩
    · have := reaches_leaf hk (.inr ⟨k, rfl⟩) hy
      subst this
      rw [hk] at hw; cases hw
      have := unb_value hu; simp [isValueNode] at this
    · have := reaches_leaf hk (.inl rfl) hy
      subst this
      exact resLive p r hr hp k hk
  have regUnb : ∀ e ∈ st'.regs.val, Stable (wArena arB) stB.epoch.val (ApplyGc.ubS stB) e.2.val →
      BeamcProofs.CertCheck.WalkGc.UnbLive (wArena arB) (ApplyGc.ubS stB) live' e.2.val := by
    intro e he hs
    rcases regNode e he with ⟨-, -, hsn, -⟩ | ⟨-, -, -, -, hsn⟩ | ⟨-, k, hk⟩ | hl | ⟨hr, hb, hfr | ⟨k, hk⟩⟩
    · exact unbOld _ hsn
    · exact unbOld _ hsn
    · exact absurd hs (notCsrS _ k hk)
    · obtain ⟨w, hw, -⟩ := hs _ .refl
      exact absurd (lt1 hw) (by omega)
    · exact unbRes _ hb (.inl hfr)
    · exact unbRes _ hb (.inr ⟨k, hk, _, e.2, hr, rfl, Has.of_reg he⟩)
  have termsB : ∀ t ∈ terms.val, t.val < arB.nodes.val.length ∧
      ((∃ k, (wArena arB)[t.val]? = some (.Fresh k)) ∨ ∃ k, (wArena arB)[t.val]? = some (.Val k)) := by
    intro t ht
    rcases termsRes t ht with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 lenB, .inl ⟨k, wFreshB (liftB hk)⟩⟩
    · exact ⟨lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 lenB, .inr ⟨k, wValB (liftB hk)⟩⟩
  have regsE : ∀ e ∈ st'.epoch_regs.val, e ∈ st'.regs.val := by
    intro e he; rw [← er']; exact he
  have hmv_fv : ∀ y w, mv y = some w → fv y = w := by
    intro y w hmy
    rcases hmv y w hmy with
      ⟨hge, hnr, hnc, ep', w0, b, hby, hep', hmem, hrep_w0, r, hroot, hregB, hRw⟩ |
      ⟨-, e, he, -, hge_e, he2, huniq, hRw⟩
    · have hmemM : (ep', w0, b) ∈ Mv.val := by rw [hstA] at hmem; exact hmem
      have hexM : ∃ m ∈ Mv.val, m.1.val = stB.epoch.val + 1 ∧ m.2.2.val = y :=
        ⟨(ep', w0, b), hmemM, hep', hby⟩
      have hnrP : ¬ ∃ p : Place, Has (wArena arB) st' p y := by
        rintro ⟨p, hp⟩
        cases p with
        | reg r =>
          obtain ⟨e, he, -, hy⟩ := hp
          exact hnr ⟨e, he, hy⟩
        | ctx o =>
          obtain ⟨e, he, ho, hy⟩ := hp
          have := memCtxLt e he o ho
          omega
      dsimp only [fv]
      rw [dif_neg hnc, if_neg (by rintro ⟨hlt, -⟩; omega), dif_neg hnrP, dif_pos hexM]
      obtain ⟨hmc, hep_c, hb_c⟩ := Classical.choose_spec hexM
      have hb_eq : (Classical.choose hexM).2.2 = b := UScalar.eq_of_val_eq (hb_c.trans hby.symm)
      have hmc' : ((Classical.choose hexM).1, (Classical.choose hexM).2.1, b) ∈ Mv.val := by
        convert hmc using 1
        exact Prod.ext rfl (Prod.ext rfl hb_eq.symm)
      have hlt3_b : b.val < ar3.nodes.val.length := by
        obtain ⟨-, nw, hnw, hall⟩ := hl2r
        have hm1' : (ep', w0, b) ∈ nw := by
          rw [hnw] at hmemM
          rcases List.mem_append.mp hmemM with h0 | h1
          · have hle0 : ep'.val ≤ stB.epoch.val := hMv _ h0; omega
          · exact h1
        obtain ⟨-, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩ := (hall _ hm1').resolve_right (by
          rintro ⟨-, hsq⟩
          obtain ⟨u, -, -, huc⟩ := hsq.2.2.2.2
          exact hnc ⟨(u.1, 8#u8, b), huc, hsq.2.2.2.1 noA, hby⟩)
        dsimp only at h2B1 h2v1
        obtain ⟨-, ⟨h2', -⟩ | hfr3⟩ := (ApplyGc.loop2_spec hl2).2.2 j1 hj1 hj1'
        · exact absurd (by rw [← h2B1, ← h2', h2v1]) hne1
        · have no3 : ar3.overflow = false := no_back fg32.2.1 noA
          obtain ⟨-, k', hk'⟩ := hfr3 no3
          exact h2v1 ▸ (List.getElem?_eq_some_iff.mp hk').1
      have ew : (Classical.choose hexM).2.1 = w0 := moved_uniq hep_c hep' hmc' hmemM hlt3_b
      rw [ew]
      obtain ⟨er, her, her1, her2⟩ := hregB
      obtain ⟨val0, hrep0⟩ : ∃ val0, BeamcProofs.Sim.FullRepr E.view (ρ w0.val) val0 := by
        rcases hrep_w0 with hw0T | hf_rep
        · obtain ⟨val0, hrep0, -⟩ := termRep w0 hw0T ⟨er, her, UScalar.eq_of_val_eq her2⟩ E ρ φ hc hP evn vw cv hpin
          exact ⟨val0, hrep0⟩
        · exact hf_rep E ρ φ hc hP evn vw cv hpin
      have hR : R.reg r.val = ρ w0.val := hc.hm.regs r.val w0.val ⟨er, her, her1, her2⟩
      rw [← hR, ← (gReg r hroot).1 (.inr ⟨val0, by rw [hR]; exact hrep0⟩), hRw]
    · have hexC : ∃ e' ∈ c.val, arB.nodes.val.length ≤ e'.2.2.val ∧ e'.2.2.val = y :=
        ⟨e, he, hge_e, he2⟩
      dsimp only [fv]
      rw [dif_pos hexC]
      obtain ⟨he', hge', hy'⟩ := Classical.choose_spec hexC
      rw [huniq _ he' hge' hy']
      exact hRw E ρ φ hc hP
  refine ⟨E0, fv, live', hmv_fv, hP', ag, rfl, rfl, rfl, opq, vle' ▸ BeamcProofs.Sim.HeapView.Le.refl _, hfv, hub, ?_, site.keptReg, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- value nodes: their new words represent their values in the new view
    have resRepr : ∀ i, (∃ p, Has (wArena arB) st' p i ∧ (∃ y ∈ results.val, y.val = i) ∧
        ∃ k, (wArena arB)[i]? = some (.Val k)) → ∃ t val, E0.valNode i = some (t, val) ∧
        BeamcProofs.Sim.LaneRepr view' t (fv i) val := by
      rintro i ⟨p, hp, ⟨y, hy, rfl⟩, k, hk⟩
      obtain ⟨t, val, hvt, hrep⟩ := gRes p y hy hp k hk
      refine ⟨t, val, by show E.valNode _ = _; rw [hvn]; exact hvt, ?_⟩
      rw [resWord p y hy hp]
      exact hrep
    intro i w hw hv hl
    rcases hl with ⟨hi, hl, hheld⟩ | hr
    · by_cases hr : ResT (wArena arB) E results st' i
      · obtain ⟨-, ⟨y, hy, rfl⟩, p, hp⟩ := hr
        obtain ⟨-, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := resB _ hy
        · rw [old hi, wFreshB hk] at hw; cases hw; simp [isValueNode] at hv
        · exact resRepr _ ⟨p, hp, ⟨y, hy, rfl⟩, k, wValB hk⟩
      have hw1 : (wArena arB)[i]? = some w := by rw [← old hi]; exact hw
      have hv1 : ((wArena arB)[i]?.any isValueNode) = true := by rw [hw1]; simpa using hv
      obtain ⟨t, val, hvn, hrep⟩ := hc.pv.value i hl hv1
      refine ⟨t, val, hvn, ?_⟩
      show BeamcProofs.Sim.LaneRepr view' t (fv i) val
      rw [fv_old hi hr, relocW]
      by_cases ht : TermNode (wArena arB) E i
      · rw [if_pos ht]
        obtain ⟨-, val', hvn'⟩ := id ht
        rw [hvn] at hvn'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hvn')
        exact moveTerm i ht (hheld ht) _ hrep
      · rw [if_neg ht]
        cases t with
        | Term => exact absurd ⟨hv1, val, hvn⟩ ht
        | RawHeapPtr => exact hrep.elim
        | I64 => exact hrep
        | F64 => exact hrep
        | Bool => exact hrep
    · exact resRepr i hr
  · -- a root register holding an immediate keeps it
    intro e he hr ⟨c0, hc1, hci⟩
    rcases regNode e he with ⟨-, ⟨hv, -⟩, -⟩ | ⟨-, -, -, hk, -⟩ | ⟨-, k, hk⟩ | hl | ⟨-, -, ⟨k, hk⟩ | ⟨k, hk⟩⟩
    · rw [hc1] at hv; simp [isValueNode] at hv
    · exact hk
    · rw [hc1] at hk; cases hk
    · exact absurd (lt1 hc1) (by omega)
    · rw [hc1] at hk; cases hk
    · rw [hc1] at hk; cases hk
  · -- a register holding a value node or a `Fresh` holds its new word
    intro e he ⟨w, hw, hk⟩
    rcases regNode e he with ⟨hb, ht, hsn, hr, hR⟩ | ⟨hb, hs, hR, hk', hsn⟩ | ⟨hb, k, hkc⟩ | hl |
        ⟨hres, hb, ⟨k, hkf⟩ | ⟨k, hkv⟩⟩
    · obtain ⟨val, hval⟩ := termRepr _ ht (liveOf _ hsn ht.1)
      rw [fv_old hb (notResS _ hsn), relocW, if_pos ht, (gReg e.1 hr).1 (.inr ⟨val, by rw [hR]; exact hval⟩), hR]
    · rw [hk', hR, fv_old hb (notResS _ hsn), relocW, if_neg (notTermS _ hs)]
    · rw [old hb, hkc] at hw
      cases hw
      rcases hk with hv | ⟨kf, hkf⟩
      · simp [isValueNode] at hv
      · cases hkf
    · have hnc : ¬ ∃ e' ∈ c.val, arB.nodes.val.length ≤ e'.2.2.val ∧ e'.2.2.val = e.2.val := by
        rintro ⟨e', he', hge', heq⟩
        obtain ⟨hge3, -⟩ := hge32 rfl noA
        have h3e : ar3.nodes.val.length ≤ e'.2.2.val := hge3 e' he' hge'
        rcases hcar e' he' with ⟨-, -, -, -, -, -, w', hw', -⟩ | ⟨-, -, ⟨_, -, -, hn'⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr'⟩
        · have := lt1 hw'; omega
        · have := lt1 (hn' noB); omega
        · cases hen
        · have hltA : e'.2.2.val < arA.nodes.val.length := (hfr' noA).2.1
          rcases regCase e he with ⟨e1, he1, -, h2⟩ | hr | hlo
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he1
            have hj1 : j < stB.regs.val.length := by rw [← hlen]; exact hj
            obtain ⟨-, ⟨h2', -⟩ | hfr3⟩ := (ApplyGc.loop2_spec hl2).2.2 j hj1 hj
            · have he0lt : stB.regs.val[j].2.val < arB.nodes.val.length :=
                ba.2.1 _ _ ⟨stB.regs.val[j], List.getElem_mem hj1, rfl, rfl⟩
              rw [heq, ← h2, h2'] at hge'; omega
            · have no3 : ar3.overflow = false := no_back fg32.2.1 noA
              obtain ⟨-, k', hk'⟩ := hfr3 no3
              have hlt3 := (List.getElem?_eq_some_iff.mp hk').1
              rw [heq, ← h2] at h3e; omega
          · have := (resB _ hr).1; omega
          · omega
      rw [fv_ret (.inl hl) hnc ⟨.reg e.1, Has.of_reg he⟩, retW_eq _ _ (Has.of_reg he) (.inl hl)]
      first | done | rfl
    · exact (resWord _ _ hres (Has.of_reg he)).symm
    · exact (resWord _ _ hres (Has.of_reg he)).symm
  · -- a register holding an entry word is its home: it holds the new entry word
    intro e he k hk
    rcases regCase e he with ⟨e1, he1, h1, h2⟩ | hr | hl
    · obtain rfl := mvv h1 h2
      obtain ⟨e0, he0, h1, ⟨h2, hkp⟩ | ⟨hl, -⟩⟩ := regBase e1 he1
      · have hb : e1.2.val < arB.nodes.val.length := by rw [h2]; exact below e0 he0
        have hk1 : (wArena arB)[e1.2.val]? = some (.Csr k) := by rw [← old hb]; exact hk
        have hkA : (wArena arA)[e1.2.val]? = some (.Csr k) := by
          rw [BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pA) (len1 ▸ hb)]; exact hk1
        rcases hkp with ⟨k', hk', hid, hnone, hs⟩ | ⟨-, w, hw, hv, -⟩ | ⟨-, c1, hc', -⟩ | ⟨-, -, hs⟩
        · rw [hkA] at hk'; cases hk'
          exact site.csr.reg e1 ((Prod.ext h1 h2 : e1 = e0) ▸ he0) k hk1 hid hnone hs
        · rw [hkA] at hw; cases hw; simp [isValueNode] at hv
        · rw [hkA] at hc'; cases hc'
        · exfalso
          obtain ⟨w, hw, -, -, -, hc'⟩ := hs _ .refl
          rw [hkA] at hw; cases hw; simp [isCsr] at hc'
      · obtain ⟨kf, hkf⟩ := newFresh hl hk
        cases hkf
    · obtain ⟨hb, ⟨kf, hkf⟩ | ⟨kf, hkf⟩⟩ := resB _ hr
      · rw [old hb, wFreshB hkf] at hk; cases hk
      · rw [old hb, wValB hkf] at hk; cases hk
    · obtain ⟨kf, hkf⟩ := newFresh (le_trans lenBA hl) hk
      cases hkf
  · -- the value nodes the state after the barrier names are live
    intro x hx w hw hv
    have hv2 : ((wArena ar')[x]?.any isValueNode) = true := by rw [hw]; simpa using hv
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · exact regLive e he hv2
    · obtain ⟨w', hw', -⟩ := memStable e he _ .refl
      have := addrNoVal e he _ w' .refl hw'
      rw [old (lt1 hw'), hw'] at hv2; simp [this] at hv2
    · exact memWordLive e he hv2
    · rw [tags'] at he
      rcases hG e he with ⟨he1, hhd⟩ | ⟨ep', w0, sz, hep', hm, -, -⟩
      · exact heldLive _ hhd (.inr (.inr (.inl ⟨e, he1, rfl⟩))) hv2
      · obtain ⟨-, -, kf, hkf⟩ := moved_fresh hep' hm
        rw [hkf] at hv2; simp [isValueNode] at hv2
    · exact regLive e (regsE e he) hv2
    · rw [terms'] at ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases hT t ht with ⟨ht1, hrh⟩ | ⟨ep', w0, tag, sz, hep', hm, -⟩
        · rcases hrh with ⟨-, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩
          · exact regLiveV e he hv2
          · exact carryWordLive e he hv2
        · obtain ⟨-, -, kf, hkf⟩ := moved_fresh hep' hm
          rw [hkf] at hv2; simp [isValueNode] at hv2
      · obtain ⟨hb, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := termsB t ht
        · rw [old hb, hk] at hv2; simp [isValueNode] at hv2
        · have hk0 : ∃ k0, ar.nodes.val[t.val]? = some (.Val k0) := by
            rcases termsRes t ht with ⟨k0, hk0⟩ | ⟨k0, hk0⟩
            · rw [wFreshB (liftB hk0)] at hk; cases hk
            · exact ⟨k0, hk0⟩
          obtain ⟨k0, hk0⟩ := hk0
          obtain ⟨hr, p, hp⟩ := termsHeld t ht k0 hk0
          exact resLive p t hr hp k hk
  · -- the unboxed value nodes a GC-stable node of the state after the barrier reaches are live
    intro x hx hs
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · exact regUnb e he hs
    · intro y w hy hw hu
      have := addrNoVal e he y w hy hw
      rw [unb_value hu] at this; cases this
    · rcases memCase e he with h | ⟨ha, hr⟩
      · rcases carryOld e h with hsn | ⟨k, hk⟩ | ⟨f, -, hge⟩
        · exact unbOld _ hsn
        · exact absurd hs (notCsrS _ k hk)
        · intro y w hy hw _
          rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨_, ⟨w0, hw0, -⟩, -⟩
          · have := lt1 hw; omega
          · have := lt1 hw0; omega
      · obtain ⟨off, -, hp⟩ := memPlace e he ha
        obtain ⟨hb, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := resB _ hr
        · exact unbRes _ hb (.inl ⟨k, wFreshB hk⟩)
        · exact unbRes _ hb (.inr ⟨k, wValB hk, _, e.2.2, hr, rfl, hp⟩)
    · rw [tags'] at he
      rcases hG e he with ⟨he1, -⟩ | ⟨ep', w0, sz, hep', hm, -, -⟩
      · exact unbOld _ (.inr (.inr (.inl ⟨e, he1, rfl⟩)))
      · obtain ⟨hge, -, -⟩ := moved_fresh hep' hm
        intro y w' hy hw' _
        rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w'', hw'', -⟩, -⟩
        · have := lt1 hw'; omega
        · have := lt1 hw''; omega
    · exact regUnb e (regsE e he) hs
    · rw [terms'] at ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases hT t ht with ⟨ht1, -⟩ | ⟨ep', w0, tag, sz, hep', hm, -⟩
        · exact unbOld _ (.inr (.inr (.inr (.inr ⟨t, ht1, rfl⟩))))
        · obtain ⟨hge, -, -⟩ := moved_fresh hep' hm
          intro y w' hy hw' _
          rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w'', hw'', -⟩, -⟩
          · have := lt1 hw'; omega
          · have := lt1 hw''; omega
      · obtain ⟨hb, hfr | ⟨k, hk⟩⟩ := termsB t ht
        · exact unbRes _ hb (.inl hfr)
        · have hk0 : ∃ k0, ar.nodes.val[t.val]? = some (.Val k0) := by
            rcases termsRes t ht with ⟨k0, hk0⟩ | ⟨k0, hk0⟩
            · rw [wFreshB (liftB hk0)] at hk; cases hk
            · exact ⟨k0, hk0⟩
          obtain ⟨k0, hk0⟩ := hk0
          obtain ⟨hr, p, hp⟩ := termsHeld t ht k0 hk0
          exact unbRes _ hb (.inr ⟨k, hk, p, t, hr, rfl, hp⟩)
  · show E.memAt.Opens _ _ view'
    rw [ema, vle']; exact memOpen
  · -- the memory words hold their values' new words
    intro e he'
    have hs := memStable e he'
    obtain ⟨w', hw', -⟩ := hs _ .refl
    rw [cvOld _ (lt1 hw') (fun h => notTermS _ hs h.1) (.inl hs), relocW, if_neg (notTermS _ hs)]
    rcases memCase e he' with he | ⟨ha, hr⟩
    swap
    · obtain ⟨off, ho, hp⟩ := memPlace e he' ha
      obtain ⟨hb, hn⟩ := resB _ hr
      have hcv : collectVal (wArena ar') E0 ρ φ fv e.2.2.val = fv e.2.2.val := by
        show ρx (wArena ar') 0 E0 ρ φ fv φ e.2.2.val = _
        rw [ρx_new wf' (Nat.zero_le _), old hb]
        rcases hn with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · rw [wFreshB hk']; rfl
        · rw [wValB hk']; rfl
      rw [hcv, resWord _ _ hr hp, ho.word hc.pv]
      first | done | rfl
    rcases hcar e he with ⟨-, -, -, -, -, -, w, hw, hv, -⟩ | ⟨-, -, ⟨r, hrh, hne, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
    · have hv1 : ((wArena arB)[e.2.2.val]?.any isValueNode) = true := by rw [hw]; simpa using hv
      obtain ⟨hb, ht, ad, hm, hev, hrd⟩ := carryRoot e he hv1
      obtain ⟨val, hval⟩ := termRepr _ ht (liveOf _ (carryLive e he hv1) ht.1)
      rw [cvOld _ hb (notResS _ (carryLive e he hv1)) (.inr hv1), relocW, if_pos ht]
      rw [hev, (gSlot ad e.2.1 hm).1 (.inr ⟨val, by rw [← hev, hrd]; exact hval⟩), ← hev, hrd]
    · have hcn := hn noB
      have hb := lt1 hcn
      show _ = ρx (wArena ar') 0 E0 ρ φ fv φ e.2.2.val
      rw [ρx_new wf' (Nat.zero_le _), old hb, hcn]
      exact site.csr.home E ρ φ hc hP e he' r hrh hne hcn
    · cases hen
    · obtain ⟨hl1, hltA, f, hf⟩ := hfr noA
      have hf' : (wArena ar')[e.2.2.val]? = some (.Fresh f) := by
        rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?,
            BeamcProofs.CertCheck.AddSound.prefix_getElem? pF hf]; rfl
      have hcv : collectVal (wArena ar') E0 ρ φ fv e.2.2.val = fv e.2.2.val := by
        show ρx (wArena ar') 0 E0 ρ φ fv φ e.2.2.val = _
        rw [ρx_new wf' (Nat.zero_le _), hf']
        rfl
      rw [hcv]
      simp only [fv]
      have hex : ∃ e' ∈ c.val, arB.nodes.val.length ≤ e'.2.2.val ∧ e'.2.2.val = e.2.2.val := ⟨e, he, hl1, rfl⟩
      rw [dif_pos hex]
      obtain ⟨he', hge', heq⟩ := Classical.choose_spec hex
      obtain ⟨-, huniqC⟩ := hge32 rfl noA
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem he
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he'
      have hij : i = j := huniqC i j hi hj (by rw [hi_eq]; exact hl1) (by rw [hj_eq]; exact hge')
        (UScalar.eq_of_val_eq (by rw [hi_eq, hj_eq, heq]))
      have : e = Classical.choose hex :=
        hi_eq.symm.trans ((by simp only [hij] : c.val[i] = c.val[j]).trans hj_eq)
      rw [← this]
  · -- the regions: the stack and `ctx` as before, no young region, the terms in the new heap zone
    refine ⟨fun k w hw hsw => ?_, fun k hk => ?_, fun b k w hw hH => ?_, fun b k w hw ht => ?_, ?_⟩
    · have hsw' : BeamcProofs.CertCheck.Region.StackWord k w stB := by
        unfold BeamcProofs.CertCheck.Region.StackWord at hsw ⊢
        rw [slo', shi'] at hsw; exact hsw
      rw [site.stack]; exact hc.region.stack k w hw hsw'
    · rw [site.ctx]; exact hc.region.ctx k hk
    · exfalso
      obtain ⟨-, hr, -⟩ := hH
      rw [room'] at hr
      revert hr; decide
    · have hbT : b ∈ st'.terms.val := by
        simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem ht.1
      rw [terms'] at hbT
      have hOldCase : b.val < arB.nodes.val.length →
          ((∃ k, (wArena arB)[b.val]? = some (.Fresh k)) ∨ ∃ k, (wArena arB)[b.val]? = some (.Val k)) →
          (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat w.val := by
        intro hb hbn
        have hcv : collectVal (wArena ar') E0 ρ φ fv b.val = fv b.val := by
          show ρx (wArena ar') 0 E0 ρ φ fv φ b.val = _
          rw [ρx_new wf' (Nat.zero_le _), old hb]
          rcases hbn with ⟨k', hk'⟩ | ⟨k', hk'⟩
          · rw [hk']; rfl
          · rw [hk']; rfl
        rw [hcv, fv_barW hb]
        exact gZone b k w hw ht hb
      rcases List.mem_append.mp hbT with hb | hb
      · rcases hT b hb with ⟨hbSt, hrh⟩ | ⟨ep', w0, tag0, sz0, hep', hm, known0, hkt0, hmem0⟩
        · have hb1 : b.val < arB.nodes.val.length := rb.2.1 b hbSt
          obtain ⟨⟨u, hu⟩, -⟩ := hrh
          exact hOldCase hb1 (.inr ⟨u, by rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pA) (len1 ▸ hb1)]; exact hu⟩)
        · -- moved-fresh node: trace back to source word `w0 ∈ st.terms.val` via `moved_uniq` + `known_terms_mem_full`
          obtain ⟨hge, hbltA, kf, hkf⟩ := moved_fresh hep' hm
          have hcv : collectVal (wArena ar') E0 ρ φ fv b.val = fv b.val := by
            show ρx (wArena ar') 0 E0 ρ φ fv φ b.val = _
            rw [ρx_new wf' (Nat.zero_le _), hkf]; rfl
          have htag_mem_of : ∀ {tag_b : U64},
              (Region.boxedTest tag_b k b st' = ok true ∨ Region.consTest tag_b k = ok true) →
              certcheck_mach.fact_of (alloc.vec.Vec.deref st'.tags) b = ok tag_b →
              ∃ et ∈ st'.tags.val, et.1 = b ∧ et.2 = tag_b := by
            intro tag_b hbc_b hft_b
            have htag_ne : tag_b ≠ core.num.U64.MAX := by
              rcases hbc_b with hb' | hl'
              · unfold Region.boxedTest at hb'
                split at hb'
                · rename_i ht'; rw [ht']; unfold abi.TAG_PRIMARY_BOXED core.num.U64.MAX; decide
                · cases Result.ok_injective hb'
              · unfold Region.consTest at hl'
                split at hl'
                · rename_i ht'; rw [ht']; unfold abi.TAG_PRIMARY_LIST core.num.U64.MAX; decide
                · exact absurd (Result.ok_injective hl') (by decide)
            rcases BeamcProofs.CertCheck.HeapZoneOf.fact_of_entry hft_b with rfl | ⟨e, he, h1, h2⟩
            · exact absurd rfl htag_ne
            · exact ⟨e, by simpa [BeamcProofs.Ssa.deref_val] using he, h1, h2⟩
          obtain ⟨-, nw, hnw, hall⟩ := hl2r
          have hmnw : (ep', w0, b) ∈ nw := by
            rw [hnw] at hm
            rcases List.mem_append.mp hm with h0 | h1
            · have hle0 : ep'.val ≤ stB.epoch.val := hMv _ h0; omega
            · exact h1
          rcases hall _ hmnw with ⟨-, hne_m, j, hj, hj', h2B, h2v, hroot⟩ | ⟨-, hsq⟩
          swap
          · obtain ⟨u, hunc, hw_eq, huc⟩ := hsq.2.2.2.2
            have hge_b : arB.nodes.val.length ≤ b.val := hsq.2.2.2.1 noA
            have hmz := movedSlotZone E ρ φ hc hP evn b k w hw ht ⟨ep', w0, hep', by rw [hstA]; exact hm⟩ u hunc huc hge_b
            have hcvb : fv b.val = R'.mem.read64 (ρ u.1.val) := by
              obtain ⟨hge3, huniqC⟩ := hge32 rfl noA
              dsimp only [fv]
              have hex : ∃ e' ∈ c.val, arB.nodes.val.length ≤ e'.2.2.val ∧ e'.2.2.val = b.val :=
                ⟨(u.1, 8#u8, b), huc, hge_b, rfl⟩
              rw [dif_pos hex]
              obtain ⟨he', hge', heq⟩ := Classical.choose_spec hex
              obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem huc
              obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he'
              have hij : i = j := huniqC i j hi hj (by rw [hi_eq]; exact hge_b) (by rw [hj_eq, heq]; exact hge_b)
                (UScalar.eq_of_val_eq (by rw [hi_eq, hj_eq, heq]))
              have : (u.1, 8#u8, b) = Classical.choose hex :=
                hi_eq.symm.trans ((by simp only [hij] : c.val[i] = c.val[j]).trans hj_eq)
              rw [← this]
            show (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
              Zn'.heap (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat w.val
            rw [hcv, hcvb]
            exact hmz
          dsimp only at h2B h2v
          have hlt3_b : b.val < ar3.nodes.val.length := by
            obtain ⟨-, ⟨h2', -⟩ | hfr3⟩ := (ApplyGc.loop2_spec hl2).2.2 j hj hj'
            · exact absurd (by rw [← h2B, ← h2', h2v]) hne_m
            · have no3 : ar3.overflow = false := no_back fg32.2.1 noA
              obtain ⟨-, k', hk'⟩ := hfr3 no3
              exact h2v ▸ (List.getElem?_eq_some_iff.mp hk').1
          have hnc : ¬ ∃ e ∈ c.val, arB.nodes.val.length ≤ e.2.2.val ∧ e.2.2.val = b.val := by
            rintro ⟨e, he, hge', heq⟩
            have := (hge32 rfl noA).1 e he hge'
            rw [heq] at this; omega
          have hreg_j := hreg j hj hj'
          have hR_w0 : R.reg stB.regs.val[j].1.val = ρ w0.val := by
            rw [← h2B]; exact holds _ (List.getElem_mem hj)
          have hfv_eq : fv b.val = g (ρ w0.val) := by
            dsimp only [fv]
            rw [dif_neg hnc, if_neg (by rintro ⟨hlt, -⟩; omega)]
            by_cases hex : ∃ e ∈ st'.regs.val, e.2.val = b.val
            · have hexP : ∃ p : Place, Has (wArena arB) st' p b.val := by
                obtain ⟨e, he, hbe⟩ := hex
                exact ⟨.reg e.1, e, he, rfl, hbe⟩
              rw [dif_pos hexP]
              obtain ⟨heR, hbe⟩ := Classical.choose_spec hex
              have hbe' : (Classical.choose hex).2 = b := UScalar.eq_of_val_eq hbe
              have hr_eq : (Classical.choose hex).1.val = vv.val[j].1.val := by
                rcases regCase _ heR with ⟨e0, he0, h1, h2⟩ | hres | hlo
                · have no3 : ar3.overflow = false := no_back fg32.2.1 noA
                  have fr := ApplyGc.loop2_fresh (fun e he => ba.2.1 _ _ ⟨e, he, rfl, rfl⟩) hl2 no3
                  have := fr e0 he0 vv.val[j] (List.getElem_mem hj') (by rw [h2, hbe']; exact hge) (by rw [h2, hbe', h2v])
                  rw [← h1, this]
                · obtain ⟨hlt_r, -⟩ := resB _ hres; rw [hbe'] at hlt_r; omega
                · rw [hbe'] at hlo; omega
              have hw_eq : (Classical.choose hexP).word E.ctx R' = R'.reg (Classical.choose hex).1.val := by
                have h1 : (Classical.choose hexP).word E.ctx R' = retW (wArena arB) E.ctx R' st' b.val := by
                  unfold retW; rw [dif_pos hexP]
                have h2 : retW (wArena arB) E.ctx R' st' b.val = R'.reg (Classical.choose hex).1.val := by
                  have hreg' : Has (wArena arB) st' (.reg (Classical.choose hex).1) b.val := by
                    simpa [hbe] using Has.of_reg heR
                  simpa [Place.word] using retW_eq (.reg (Classical.choose hex).1) b.val hreg' (.inl hge)
                exact h1.trans h2
              rw [hw_eq, hr_eq, hreg_j.1]
              obtain ⟨tag_b, hft_b, hbc_b⟩ := ht.2.2
              obtain ⟨et, het, het1, het2⟩ := htag_mem_of hbc_b hft_b
              rw [tags'] at het
              rcases hG et het with ⟨het_old, -⟩ | ⟨ep1, w1, sz1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hne1⟩
              · have := tagsBelow et het_old; rw [het1] at this; omega
              · have ew : w1 = w0 := moved_uniq hep1 hep' (het1 ▸ hm1) hm hlt3_b
                subst w1
                have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w0, et.2, sz1) hmem1
                have hw0_T : w0 ∈ st.terms.val := by
                  rcases hkm1.2.1 with h | ⟨hnt, -⟩
                  · exact h
                  · have hmax := FinishBarrier.fact_of_all_ne (by simpa [BeamcProofs.Ssa.deref_val] using hnt) hkm1.2.2.1
                    exact absurd hmax hne1
                obtain ⟨val0, hrep0, ho0⟩ := termRep w0 hw0_T ⟨stB.regs.val[j], List.getElem_mem hj, h2B⟩ E ρ φ hc hP evn vw cv hpin
                rw [(gReg stB.regs.val[j].1 hroot).1 (.inr ⟨val0, by rw [hR_w0]; exact hrep0⟩), hR_w0]
            · have hnrP : ¬ ∃ p : Place, Has (wArena arB) st' p b.val := by
                rintro ⟨p, hp⟩
                cases p with
                | reg r =>
                  obtain ⟨e, he, -, hy⟩ := hp
                  exact hex ⟨e, he, hy⟩
                | ctx o =>
                  obtain ⟨e, he, ho, hy⟩ := hp
                  have := memCtxLt e he o ho
                  omega
              rw [dif_neg hnrP]
              have hexM : ∃ m ∈ Mv.val, m.1.val = stB.epoch.val + 1 ∧ m.2.2.val = b.val :=
                ⟨(ep', w0, b), hm, hep', rfl⟩
              rw [dif_pos hexM]
              obtain ⟨hmc, hep_c, hb_c⟩ := Classical.choose_spec hexM
              have ew : (Classical.choose hexM).2.1 = w0 :=
                moved_uniq hep_c hep' (by
                  have hb_eq : (Classical.choose hexM).2.2 = b := UScalar.eq_of_val_eq hb_c
                  have hmc' : ((Classical.choose hexM).1, (Classical.choose hexM).2.1, b) ∈ Mv.val := by
                    convert hmc using 1
                    exact Prod.ext rfl (Prod.ext rfl hb_eq.symm)
                  exact hmc') hm hlt3_b
              rw [ew]
          show (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
            Zn'.heap (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat w.val
          rw [hcv, hfv_eq]
          obtain ⟨tag_b, hft_b, hbc_b⟩ := ht.2.2
          obtain ⟨et, het, het1, het2⟩ := htag_mem_of hbc_b hft_b
          rw [tags'] at het
          rcases hG et het with ⟨het_old, -⟩ | ⟨ep1, w1, sz1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hne1⟩
          · have := tagsBelow et het_old; rw [het1] at this; omega
          · have ew : w1 = w0 := moved_uniq hep1 hep' (het1 ▸ hm1) hm hlt3_b
            subst w1
            have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w0, et.2, sz1) hmem1
            have hw0_T : w0 ∈ st.terms.val := by
              rcases hkm1.2.1 with h | ⟨hnt, -⟩
              · exact h
              · have hmax := FinishBarrier.fact_of_all_ne (by simpa [BeamcProofs.Ssa.deref_val] using hnt) hkm1.2.2.1
                exact absurd hmax hne1
            obtain ⟨val0, hrep0, ho0⟩ := termRep w0 hw0_T ⟨stB.regs.val[j], List.getElem_mem hj, h2B⟩ E ρ φ hc hP evn vw cv hpin
            have hrep0' : BeamcProofs.Sim.FullRepr view' (g (ρ w0.val)) val0 := by
              have hreq := (gReg stB.regs.val[j].1 hroot).1 (.inr ⟨val0, by rw [hR_w0]; exact hrep0⟩)
              rw [← hR_w0, ← hreq]
              exact (gReg stB.regs.val[j].1 hroot).2 val0 (by rw [hR_w0]; exact hrep0)
            -- reconstruct `TermWord w0 k w st` from `ht`
            have hbc0 : Region.boxedTest tag_b k w0 st = ok true ∨ Region.consTest tag_b k = ok true := by
              rcases hbc_b with hb' | hl'
              · left
                unfold Region.boxedTest at hb' ⊢
                split at hb'
                · rename_i htag_eq
                  rw [ite_eq_left htag_eq]
                  split at hb'
                  · rename_i hk_ge
                    rw [ite_eq_left hk_ge]
                    obtain ⟨i1, hi1, hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
                    obtain ⟨i2, hi2, hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
                    split at hb'
                    · rename_i hi2_eq
                      rw [hi1]; simp only [bind_ok]
                      rw [hi2]; simp only [bind_ok]
                      rw [ite_eq_left hi2_eq]
                      obtain ⟨i3, hi3, hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
                      obtain ⟨i4, hi4, hb'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb'
                      have hsz_ok : i3 < i4 := by simpa using Result.ok_injective hb'
                      rw [hi3]
                      simp only [bind_ok]
                      rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hi4 with rfl | ⟨ez, hez, hez1, hez2⟩
                      · rw [hkm1.2.2.2]
                        simp only [bind_ok]
                        have hsz1_pos : 1#i64 ≤ sz1 := by
                          rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hkm1.2.2.2 with rfl | ⟨es, hes, -, hes2⟩
                          · exact le_refl _
                          · dsimp only at hes2; rw [← hes2]; exact sizesPos es (by simpa [BeamcProofs.Ssa.deref_val] using hes)
                        have : i3 < sz1 := lt_of_lt_of_le hsz_ok hsz1_pos
                        simpa using this
                      · rw [show st'.sizes = Z from by rw [est', est3, est2, hstA]] at hez
                        rcases hZ ez (by simpa [BeamcProofs.Ssa.deref_val] using hez) with ⟨hez_old, _⟩ |
                          ⟨ep2, w2, tag2, hep2, hm2, ⟨kn2, hkt2, hmem2⟩, _⟩
                        · have := sizesBelow ez hez_old; rw [hez1] at this; omega
                        · have ew2 : w2 = w0 := moved_uniq hep2 hep' (hez1 ▸ hm2) hm hlt3_b
                          subst w2
                          have hkm2 := FinishBarrier.known_terms_mem_full hkt2 (w0, tag2, ez.2) hmem2
                          rw [hkm2.2.2.2]
                          simp only [bind_ok]
                          simpa [hez2] using hsz_ok
                    · cases Result.ok_injective hb'
                  · cases Result.ok_injective hb'
                · cases Result.ok_injective hb'
              · exact .inr hl'
            exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region gStable hrep0' ho0
              ⟨FinishBarrier.contains_of_mem (by simpa [BeamcProofs.Ssa.deref_val] using hw0_T),
                ht.2.1, ⟨tag_b, by rw [← het2]; exact hkm1.2.2.1, hbc0⟩⟩
      · obtain ⟨hb, hbn⟩ := termsB b hb
        exact hOldCase hb hbn
    · intro b k w hw he
      have hbC : b ∈ C.val := by
        unfold certcheck_mach.cursor_region_of at he
        split at he
        · obtain ⟨b1, hb1, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp he
          split at he
          · rename_i ht
            have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref st'.ctx_slots) b = ok true := by
              simpa [ht] using hb1
            simpa [ctx_slots', BeamcProofs.Ssa.deref_val] using
              BeamcProofs.CertCheck.Region.contains_mem hb1t
          · exact absurd (Result.ok_injective he) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
        · exact absurd (Result.ok_injective he) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      have hmem : b ∈ stB.ctx_slots.val := (hC b hbC).1
      have hb : b.val < arB.nodes.val.length := rb.2.2 b hmem
      have hbn : (∃ k', (wArena arB)[b.val]? = some (.Fresh k')) ∨
          ∃ k', (wArena arB)[b.val]? = some (.Val k') := by
        obtain ⟨⟨u, hu⟩, -⟩ := (hC b hbC).2
        exact .inr ⟨u, by rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix pA) (len1 ▸ hb)]; exact hu⟩
      have hcv : collectVal (wArena ar') E0 ρ φ fv b.val = fv b.val := by
        show ρx (wArena ar') 0 E0 ρ φ fv φ b.val = _
        rw [ρx_new wf' (Nat.zero_le _), old hb]
        rcases hbn with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · rw [hk']; rfl
        · rw [hk']; rfl
      show (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Zn'.cursor (collectVal (wArena ar') E0 ρ φ fv b.val + k.bv).toNat w.val
      rw [hcv, fv_barW hb]
      exact gCursor b k w hw he hmem hb
  · intro e b off0 he0 hbo hbc
    have he3 : e ∈ st3.mem.val := by rw [est'] at he0; exact he0
    rw [mr.mem] at he3
    have hs := memStable e he0
    obtain ⟨w', hw', -⟩ := hs _ .refl
    have helt : e.1.val < arB.nodes.val.length := lt1 hw'
    have hρe : collectVal (wArena ar') E0 ρ φ fv e.1.val = ρ e.1.val := by
      rw [cvOld _ helt (fun h => notTermS _ hs h.1) (.inl hs), relocW, if_neg (notTermS _ hs)]
    have hval := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
    rcases List.mem_append.mp he3 with he | hnew
    · rcases hcar e he with ⟨-, -, hwr, -⟩ | ⟨-, -, -, hwr⟩ | ⟨hen, -⟩ | ⟨h8, -, hgood, -⟩
      · obtain ⟨e', he', -, hsm⟩ := hwr noB
        exact ApplyGcMem.memSpCtx_of_same hc.memSpCtx site.stack site.ctx pre wf' he' hsm helt hρe hval hbo hbc
      · obtain ⟨e', he', -, hsm⟩ := hwr noB hc.small
        exact ApplyGcMem.memSpCtx_of_same hc.memSpCtx site.stack site.ctx pre wf' he' hsm helt hρe hval hbo hbc
      · cases hen
      · obtain ⟨hb, hz⟩ := rootSlotStack E ρ φ hc hP evn e he h8 hgood
        rw [hρe, h8, site.stack]
        exact ⟨hb, .inl hz⟩
    · obtain ⟨h8, ha, -⟩ := mr.vals e hnew
      unfold certcheck_mach.ctx_x_reg_addr at ha
      obtain ⟨⟨b', k⟩, hbo', ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
      obtain ⟨n', hn', ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
      have hxr : certcheck_mach.ctx_x_reg_offset k = ok true := by
        cases n' <;> simp at ha; exact ha
      have hgn' : ar.nodes.val[b'.val]? = some .Ctx := by
        cases n' <;> simp at ha
        exact BeamcProofs.CertCheck.MemReadSem.get_ok hn'
      have hro : certcheck_mach.ctx_real_offset k = ok true := by
        let named : Array Std.I32 9#usize := Array.make 9#usize [
          abi.CTX_OFF_SAVED_PC, abi.CTX_OFF_SAVED_SP, abi.CTX_OFF_HEAP_TOP,
          abi.CTX_OFF_HEAP_LIMIT, abi.CTX_OFF_STACK_LIMIT, abi.CTX_OFF_REDS_LEFT,
          abi.CTX_OFF_EXC_CLASS, abi.CTX_OFF_EXC_REASON, abi.CTX_OFF_EXC_TRACE
          ]
        have hlen : (Array.to_slice named).len.val = 9 := by simp [named, Array.to_slice, Slice.len]
        have hstep : ∀ (n : Nat) (f : Bool) (i : Usize), 9 - i.val = n → i.val ≤ 9 →
            ∃ bv : Bool, certcheck_mach.ctx_real_offset_loop k named f i = ok bv := by
          intro n
          induction n with
          | zero =>
            intro f i hn hi
            refine ⟨f, ?_⟩
            rw [certcheck_mach.ctx_real_offset_loop, loop.eq_1]
            simp only [certcheck_mach.ctx_real_offset_loop.body, bind_ok, lift]
            have hlt : ¬ i < (Array.to_slice named).len := by
              show ¬ i.val < (Array.to_slice named).len.val; omega
            rw [if_neg hlt]
            simp
          | succ n ih =>
            intro f i hn hi
            have hi9 : i.val < 9 := by omega
            have hlt : i < (Array.to_slice named).len := by
              show i.val < (Array.to_slice named).len.val; omega
            cases f with
            | true =>
              refine ⟨true, ?_⟩
              rw [certcheck_mach.ctx_real_offset_loop, loop.eq_1]
              simp only [certcheck_mach.ctx_real_offset_loop.body, bind_ok, lift]
              rw [if_pos hlt]
              simp
            | false =>
              have hlenN : named.val.length = 9 := by simp [named]
              let i2 := named.val[i.val]'(by omega)
              have hi2 : Array.index_usize named i = ok i2 := by
                unfold Array.index_usize
                split
                · rename_i hnone
                  have : named.val[i.val]? = none := by simpa using hnone
                  rw [List.getElem?_eq_getElem (by omega)] at this
                  cases this
                · rename_i x hsome
                  have : named.val[i.val]? = some x := by simpa using hsome
                  rw [List.getElem?_eq_getElem (by omega)] at this
                  exact congrArg ok (Option.some.inj this).symm
              have hi4 : ∃ i4 : Usize, i + 1#usize = ok i4 ∧ i4.val = i.val + 1 := by
                have hmax : i.val + 1 ≤ Usize.max := by
                  have : 9 ≤ Usize.max := by
                    rcases System.Platform.numBits_eq with h | h <;>
                      simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
                  omega
                have hok : ∃ i4 : Usize, i + 1#usize = ok i4 ∧ i4.val = i.val + 1 := by
                  obtain ⟨i4, hadd, hv4⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := i) (y := 1#usize) (by simpa using hmax))
                  exact ⟨i4, hadd, by simpa using hv4⟩
                exact hok
              obtain ⟨i4, hadd, hval4⟩ := hi4
              obtain ⟨bv, hbv⟩ := ih (decide (IScalar.cast .I64 i2 = k)) i4 (by omega) (by omega)
              refine ⟨bv, ?_⟩
              rw [certcheck_mach.ctx_real_offset_loop, loop.eq_1]
              dsimp only
              conv_lhs =>
                arg 1
                simp only [certcheck_mach.ctx_real_offset_loop.body, bind_ok, lift]
                rw [if_pos hlt]
                simp only [hi2, hadd, bind_ok]
              simpa [certcheck_mach.ctx_real_offset_loop] using hbv
        obtain ⟨found, hfound⟩ := hstep 9 false 0#usize rfl (by decide)
        unfold certcheck_mach.ctx_real_offset
        change (do let found ← certcheck_mach.ctx_real_offset_loop k named false 0#usize; _) = ok true
        simp only [hfound, bind_ok]
        cases found
        · simpa [certcheck_mach.ctx_x_reg_offset] using hxr
        · simp [lift]
      have hboB : certcheck_mach.base_off arB e.1 = ok (b', k) :=
        Coh.base_off_prefix' pB hbo'
      have hbB : arB.nodes.val[b'.val]? = some .Ctx :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? pB hgn'
      have hev : ρ e.1.val = E.ctx + k.bv := by
        have hsd := BeamcProofs.CertCheck.MemReadSem.base_off_sound hval hboB
        have hρb : ρ b'.val = E.ctx := hc.pv.ctx b'.val (by simp [wArena, hbB, ofExtractedLeaf, decodeLeaf, ofExtracted])
        rw [hsd, hρb]
      obtain ⟨hb, hz⟩ := hc.region.ctx k hro
      rw [hρe, hev, h8, site.ctx]
      exact ⟨hb, .inr hz⟩
  · -- the kept literals' value nodes keep their words, and no kept literal reads an entry word
    intro p hp
    rcases lk p hp with hs | ⟨nl, hi⟩
    · exact ⟨stableFv_of_stable hub hs, csrAgree_of_stable E E0 hs⟩
    · refine ⟨fun y hy => ?_, fun y k hy hk => ?_⟩
      swap
      · obtain ⟨w, hw, -, -, hcs⟩ := nl y hy
        rw [hk] at hw; cases hw; simp [isCsr] at hcs
      obtain ⟨w, hw, hnl, hepw, -⟩ := nl y hy
      refine ⟨w, hw, hnl, fun hv => ?_, hepw⟩
      have himm := hi E ρ hc.pv (lt p hp) y hy (by rw [hw]; simpa using hv)
      have hnr : ¬ ResT (wArena arB) E results st' y := fun hr => (resTnew y hr).2 p hp hy
      rw [fv_old (lt1 hw) hnr, relocW]
      split
      · exact gImm _ himm
      · rfl
  · -- the kept literals reach only live value nodes
    intro p hp T' gT noT smT wfT y hy hv
    have hl := ll p hp T' (BeamcProofs.CertCheck.LiveWalk.grows_trans grows gT) noT smT wfT
      y hy hv
    have preT : wArena arB <+: wArena T' := wArena_prefix (pre.trans gT.1)
    rcases lk p hp with hs | ⟨nl, hi⟩
    · obtain ⟨w, hw, -⟩ := hs _ .refl
      have hy1 := BeamcProofs.CertCheck.LiveStep.Reaches.down preT wfT (len1 ▸ lt1 hw) hy
      obtain ⟨w', hw', hnv, -⟩ := hs y hy1
      have hyl : y < arB.nodes.val.length := lt1 hw'
      rcases hnv with hnv | hu
      · rw [BeamcProofs.CertCheck.Extend.old_at preT (len1 ▸ hyl), hw'] at hv
        simp [hnv] at hv
      · exact .inl ⟨hyl, hl, fun ht => absurd ht (nt y w' hw' hu)⟩
    · obtain ⟨w, hw, -⟩ := nl _ .refl
      have hy1 := BeamcProofs.CertCheck.LiveStep.Reaches.down preT wfT (len1 ▸ lt1 hw) hy
      obtain ⟨w', hw', -⟩ := nl y hy1
      have hyl : y < arB.nodes.val.length := lt1 hw'
      have hv1 : ((wArena arB)[y]?.any isValueNode) = true := by
        rw [← BeamcProofs.CertCheck.Extend.old_at preT (len1 ▸ hyl)]; exact hv
      exact .inl ⟨hyl, hl, fun _ => .inr (.inr (hi E ρ hc.pv (lt p hp) y hy1 hv1))⟩

end BeamcProofs.CertCheck.GcMachBarrier
