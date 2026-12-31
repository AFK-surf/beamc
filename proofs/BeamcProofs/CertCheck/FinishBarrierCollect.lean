import BeamcProofs.CertCheck.FinishBarrierWalk
import BeamcProofs.CertCheck.FinishBarrierRun

/-!
# The walk across a collecting barrier (P1, 12-19)

A barrier whose call may collect (`barrier_collects`; on the #1663 line every barrier,
fail-closed; on main every barrier but `B_BIFCMP`) is, on the checker's side, `gc_boundary` over the
barrier's roots with the registers it does not write as the saved locations, a new epoch whose
memory is the carried words, the barrier's term facts appended, and its writes: a result node
(`Fresh`, or a paired source `Val`) or a new `Fresh` per written register.

The whole barrier is **one collection** from the boundary's base `(arB, stB)` (after
`gc_boundary`'s loops 0 and 1) to the state after the barrier `(ar', st')`:
`WalkGc.cohAtP_collect` with `GcMachPin` stated at `(ar', st')`, so the machine's half speaks of the
registers as the call returns them. Every register of `st'`:

* was not written: its node is the register loop's (`RegOK`: kept with `Keep`, or a new `Fresh`),
  classified as in `WalkGcStep.cohAt_gcState`;
* holds a result: a `Fresh` or a `Val` node, whose word `GcMachPin` gives (`fv`, the call's returned
  word; for a `Fresh` result `fv` is the old word, the composer's pin);
* holds a new `Fresh` (a `NONE` write).

A collection keeps no pin (`cohAt_collect`), as at a `Gc` step: the composer re-pins.

Named premises: `BarGcPrem` (the machine's half at the boundary's states: 8-byte root slots,
`CSR-HOME-STABLE`, `GcMachPin` at the state after the barrier: not `gcMach_of_site`'s, which stops at
`reg_keeps`' registers; a barrier variant adds the result registers, **BAR-GC-MACH**),
`nnv` (the arena gains no value node; as `cohAtP_applyGc_pin`) and `sorted` (`FINISH-BARRIER-SORTED`,
`finish_barrier_spec`'s premise).
-/

namespace BeamcProofs.CertCheck.FinishBarrierCollect

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.ApplyGc (RegOK Keep Held FreshGrow ubS Stable.down stable_leaf)
open BeamcProofs.CertCheck.ApplyGcMem
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.CertCheck.LiveWalk (StateNodeF)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

/-- **A collecting barrier's `barrier_gc_step`** is `gc_boundary` over the barrier's roots, with
the registers the barrier does not write (`unwritten_regs`) as the saved locations. -/
theorem barrierGc_c {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1))
    (col : ∀ op imm args roots, kind = .Barrier op imm args roots →
      certcheck_mach.barrier_collects op = ok true) :
    ∃ op imm args roots, ∃ sv : alloc.vec.Vec opt_verify.seg.Loc,
      kind = .Barrier op imm args roots ∧ certcheck_mach.unwritten_regs st ws = ok sv ∧
      certcheck_mach.gc_boundary ar st (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) true =
        ok (some c, ar1, st1) := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [col op imm args roots rfl] at hb
    cases Result.ok_injective hb
    simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    swap
    · have e := Result.ok_injective h
      simp at e
    obtain ⟨sv, hsv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact ⟨op, imm, args, roots, sv, rfl, hsv, h⟩
  | _ =>
    have e := Result.ok_injective h
    simp at e

/-- **An accepted collecting boundary** (`gc_boundary` returned its carry): `BoundaryOut` with
the boundary accepted. -/
theorem gcBoundary_some (R : Reads) {ar ar2 : Arena} {st st2 : MState}
    {roots saved : Slice Loc} {en : Bool} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (some c, ar2, st2)) :
    ∃ ar1 st1, BoundaryOut R lits ar st roots saved en c true ar1 st1 ar2 st2 := by
  rcases gc_boundary_spec (lits := lits) R h with ⟨h0, -, -⟩ | ⟨carry, okb, ar1, st1, ho, out⟩
  · cases h0
  · cases okb
    · simp at ho
    · simp at ho
      subst ho
      exact ⟨ar1, st1, out⟩

/-- The address of a `ctx` x register is GC-stable. -/
theorem ctxX_stable {ar : Arena} {x ep : Nat} {ub : Nat → Bool} (h : FinishBarrierRun.CtxXNode ar x) :
    Stable (wArena ar) ep ub x := by
  intro y hy
  obtain ⟨w, hw, rfl | ⟨c, rfl⟩ | ⟨b, k, rfl⟩ | ⟨b, k, rfl⟩⟩ := h.reach hy
  · exact ⟨_, hw, .inl rfl, rfl, rfl, rfl⟩
  · exact ⟨_, hw, .inl rfl, rfl, rfl, rfl⟩
  · exact ⟨_, hw, .inl rfl, rfl, rfl, rfl⟩
  · exact ⟨_, hw, .inl rfl, rfl, rfl, rfl⟩

/-- **The machine's half of a collecting barrier**, at the boundary's states (`BoundaryOut`) and
the state after the barrier `(ar', st')`: the barrier's memory roots are 8 bytes wide, the CSR
home slots are GC-stable (`CSR-HOME-STABLE`), the saved locations are the registers the barrier does
not write (`unwritten_regs`; `BarCsrSite.savedOk_barrier` says which they are), and the collection is
`GcMachPin`, with the registers as
the call returns them (**BAR-GC-MACH**, open). `gcMach_of_site` does not produce it: it concludes
`GcMachPin` at `apply_gc`'s collected state, whose registers come only from `reg_keeps`, and `GcSite`
speaks only of roots. A barrier variant adds, per result register, that the returned word is `fv` of
its node (for a `Fresh` result: its pin, the word `cohAt_grow_pin` gave it) and, for a paired `Val`,
that it is live and represents the paired source value in `hv'` (the pairing fact and the barrier's
`RowSat`; **BAR-RES-REPR**). -/
def BarGcPrem (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads)
    (hv hv' : BeamcProofs.Sim.HeapView) (ma : BeamcProofs.SsaSym.W.Openings)
    (pin : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)) (lits : certcheck_word.Lits) (s : opt_verify.seg.Segment)
    (step : U32) (ar : Arena) (st : MState) (results terms : Slice U32) (ar' : Arena) (st' : MState)
    (P P' : WEnv → Prop) (mv : Nat → Option (BitVec 64) := fun _ => none) : Prop :=
  ∀ stp ws c arA stA st2 v st3,
    FinishBarrierRun.FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3 →
    ∀ op imm args roots (sv : alloc.vec.Vec opt_verify.seg.Loc), stp.kind = .Barrier op imm args roots →
    certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv →
    certcheck_mach.gc_boundary ar st (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) true =
      ok (some c, arA, stA) →
    Slots8 (alloc.vec.Vec.deref roots) ∧ HomesStable ar st ∧
    (∀ y w, mv y = some w → ∃ k, ar'.nodes.val[y]? = some (.Fresh k)) ∧
    ∀ arB stB,
      BoundaryOut R lits ar st (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) true c true arB stB arA stA →
      GcMachPinMv mv Zn Zn' R R' hv hv' ma pin vn lits (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) arB stB ar' st' P P'

/-- Where the pending paired results `K` must be `PendOK` at a collecting barrier: at its
boundary's base `(arB, stB)` and the state after it. -/
def BarPendOK (K : Nat → Prop) (R : Reads) (lits : certcheck_word.Lits) (s : opt_verify.seg.Segment)
    (step : U32) (ar : Arena) (st : MState) (results terms : Slice U32) (ar' : Arena) (st' : MState) :
    Prop :=
  ∀ stp ws c arA stA st2 v st3,
    FinishBarrierRun.FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3 →
    ∀ op imm args roots (sv : alloc.vec.Vec opt_verify.seg.Loc), stp.kind = .Barrier op imm args roots →
    certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv →
    certcheck_mach.gc_boundary ar st (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) true =
      ok (some c, arA, stA) →
    ∀ arB stB,
      BoundaryOut R lits ar st (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref sv) true c true arB stB arA stA →
      PendOK K lits arB stB st'

set_option maxHeartbeats 3000000 in
/-- **A collecting barrier keeps `CohAt`** (the checker's `finish_barrier`, accepted). Given:

* `col`: the step is a barrier that collects;
* `nnv`: the barrier adds no value node to the arena (as at a `Gc` step, `cohAtP_applyGc_pin`);
* `sorted` (`FINISH-BARRIER-SORTED`): the register table after `barrier_gc_step` is sorted;
* `resNodes`: the barrier's results are `Fresh` or (paired) `Val` nodes of the arena before it
  (`TgtBarrier.loop1_spec`: the paired source values or new `Fresh` nodes);
* `termsRes`: the term facts it appends are results (`term_subset`);
* `prem`: the machine's half (`BarGcPrem`).

Pins are dropped, as at every collection. A `Fresh` result's word after the barrier is its pin
(`hfv`: a non-value node keeps its word across the collection), so the pin `cohAt_grow_pin` gave it
must be the word the call returns **after** the collection, a prophecy of the run like `cm` / `ma`:
this theorem relies on it through `BarGcPrem`. -/
theorem cohAtP_finishBarrier_c {P P' : WEnv → Prop} (hP : FrameStable P)
    (hP' : FrameStable P') (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (col : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true)
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (prem : BarGcPrem Zn Zn' R R' hv hv' ma pin vn lits s step ar st results terms ar' st' P P')
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAtP P' Zn' R' hv' cm ma vn (fun _ => none) lits (ar', st') := by
  obtain ⟨stp, ws, cc, arA, stA, st2, vt, st3, run⟩ := FinishBarrierRun.finish_barrier_spec1 h sorted
  obtain ⟨hstp, hg, ⟨Tnk, -, hcolT, hst2⟩, hvt, wi, ⟨v1, hv1, est'⟩, wlen, wall, -, -, -, mr⟩ := id run
  obtain ⟨op, imm, args, roots, sv, hk, hsv, hgb⟩ := barrierGc_c hg (col stp hstp)
  obtain ⟨arB, stB, out⟩ := gcBoundary_some (lits := lits) R hgb
  obtain ⟨w8, homes0, -, mach0⟩ := prem _ _ _ _ _ _ _ _ run op imm args roots sv hk hsv hgb
  have mach := mach0 _ _ out
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨-, recd⟩, ch, hep1, -, hcar0, g12, hlen, hreg, hG, hT, -, hC, -⟩ := out
  have hMvB : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  have hcar := hcar0 rfl
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg2, est3, -, -, hregs⟩ := wi
  -- the arenas
  have pB : ar.nodes.val <+: arB.nodes.val := ch.1.1.1
  have pA : arB.nodes.val <+: arA.nodes.val := g12.1
  have pF : arA.nodes.val <+: ar'.nodes.val := fg2.1
  have preBF : arB.nodes.val <+: ar'.nodes.val := pA.trans pF
  have preF : ar.nodes.val <+: ar'.nodes.val := pB.trans preBF
  have faB : Facts arB := facts_back' (a := (arB, stB)) (b := (ar', st')) ⟨preBF, fun o => fg2.2.1 (g12.2.1 o)⟩ fa
  have homes : HomesStable arB stB := homesStable_step (a := (ar, st)) (b := (arB, stB)) ch.1 homes0
  have c1 := ch.2.2 faB (nnv.left (wArena_prefix preBF)) hP c
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c1
  obtain ⟨wf, fu, no, sm, vk⟩ := fa
  have noA : arA.overflow = false := no_back fg2.2.1 no
  have noB : arB.overflow = false := no_back g12.2.1 noA
  -- every node above `arB` in `ar'` is a `Fresh`
  have nfF : ∀ k, arB.nodes.val.length ≤ k → ∀ nd, ar'.nodes.val[k]? = some nd → ∃ f, nd = .Fresh f := by
    intro k hk nd hnd
    by_cases hkA : k < arA.nodes.val.length
    · obtain ⟨t, ht⟩ := pF
      rw [← ht, List.getElem?_append_left hkA] at hnd
      exact g12.2.2 noA k hk nd hnd
    · exact fg2.2.2 no k (by omega) nd hnd
  have liftF : ∀ {a : Arena} (pa : a.nodes.val <+: ar'.nodes.val) (x : Nat)
      (nd : BeamcCore.Opt.ssa_sym.sym.Node), a.nodes.val[x]? = some nd → ar'.nodes.val[x]? = some nd := by
    intro a pa x nd hk
    exact BeamcProofs.CertCheck.AddSound.prefix_getElem? pa hk
  have wFresh : ∀ {x : Nat} {k : U32}, ar'.nodes.val[x]? = some (.Fresh k) →
      (wArena ar')[x]? = some (.Fresh k) := fun hk =>
    BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
  have wVal : ∀ {x : Nat} {k : U32}, ar'.nodes.val[x]? = some (.Val k) →
      (wArena ar')[x]? = some (.Val k) := fun hk =>
    BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
  -- the state after the barrier, field by field
  have hepA : stA.epoch = stB.epoch := by rw [hstA]
  have hep : ie.val = stB.epoch.val + 1 := by
    have := UScalar.add_equiv stA.epoch 1#u32
    rw [hie] at this; simp at this; rw [← hepA]; omega
  have flags' : st'.flags = ssa_sym.sym.NONE := by rw [est', est3]
  have mem' : st'.mem.val = cc.val ++ FinishBarrier.memWrites ws.val := by rw [est']; exact mr.mem
  have facts' : st'.mem_facts = alloc.vec.Vec.len st'.mem := by rw [est', est3]
  have epoch' : st'.epoch = ie := by rw [est', est3, est2]
  have tags' : st'.tags = G := by rw [est', est3, est2, hstA]
  have ctx_slots' : st'.ctx_slots = C := by rw [est', est3, est2, hstA]
  have terms' : st'.terms.val = Tnk.val ++ terms.val := by
    rw [est', est3]; show vt.val = _; rw [hvt, est2]
  have er' : st'.epoch_regs.val = st'.regs.val := by rw [est']; exact hv1
  have rh : ∀ r y, RegHolds st' r y → RegHolds st3 r y := by
    intro r y hy; rw [est'] at hy; exact hy
  have regs0 : ∀ e, e ∈ st2.regs.val → e ∈ vv.val := by
    intro e h0
    rw [est2, hstA] at h0
    exact h0
  have hepl : stB.epoch.val ≤ st'.epoch.val := by rw [epoch', hep]; omega
  obtain ⟨E0, fv, live', -, hp', ag, ecm0, ema0, evn0, opq0, vw0, hfv, hub, hval, rKept, rImm, rMoved, rCsr, liveV,
    unbLive, memEnv, memR, region, memSpCtx, kept', litsLive⟩ := mach ⟨wf, fu, no, sm, vk⟩ ba rb E ρ φ hc hp pn evn ema opq cv lt ll vw
  -- what a register of `st'` holds
  have regCase : ∀ r x, RegHolds st' r x →
      (∃ e ∈ vv.val, e.1.val = r ∧ e.2.val = x) ∨
      (∃ k, ar'.nodes.val[x]? = some (.Fresh k)) ∨ (∃ k, ar'.nodes.val[x]? = some (.Val k)) := by
    intro r x hx
    rcases hregs r x (rh r x hx) with ⟨⟨e, he, h1, h2⟩, -⟩ | ⟨j, -, hj, -, ⟨hne, rfl⟩ | ⟨-, hlo⟩⟩
    · exact .inl ⟨e, regs0 e he, h1, h2⟩
    · have hj' : j < stp.writes.val.length := by rw [← wlen]; exact hj
      have hmem := (wall j hj hj').2.2 hne
      rcases resNodes _ hmem with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact .inr (.inl ⟨k, liftF preF _ _ hk⟩)
      · exact .inr (.inr ⟨k, liftF preF _ _ hk⟩)
    · rcases hlo with hlo | hov
      · have hxl := sia.1.2.1 r x hx
        obtain ⟨nd, hnd⟩ : ∃ nd, ar'.nodes.val[x]? = some nd := ⟨_, List.getElem?_eq_getElem hxl⟩
        obtain ⟨k, rfl⟩ := fg2.2.2 no x hlo nd hnd
        exact .inr (.inl ⟨k, hnd⟩)
      · rw [no] at hov; cases hov
  -- the node classes of the state after the barrier
  have regCls : ∀ e ∈ vv.val, Cls arB ar' stB.epoch.val (ubS stB) e.2.val := fun e he => by
    obtain ⟨e0, -, hok⟩ := regOK_of_mem hlen hreg he
    exact cls_reg preBF wf nfF (hok.mono pF fg2.2.1) no
  have heldCls : ∀ x, Held arA stB.epoch.val (ubS stB) vv.val cc.val x →
      Cls arB ar' stB.epoch.val (ubS stB) x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
    · exact cls_stable preBF wf nfF (BeamcProofs.CertCheck.ApplyGc.Stable.up (wArena_prefix pF) hs)
  have freshCls : ∀ x k, ar'.nodes.val[x]? = some (.Fresh k) → Cls arB ar' stB.epoch.val (ubS stB) x :=
    fun x k hk => .inr ⟨_, wFresh hk, .inr (.inl ⟨k, rfl⟩)⟩
  have valCls : ∀ x k, ar'.nodes.val[x]? = some (.Val k) → Cls arB ar' stB.epoch.val (ubS stB) x :=
    fun x k hk => .inr ⟨_, wVal hk, .inl rfl⟩
  have holdCls : ∀ r x, RegHolds st' r x → Cls arB ar' stB.epoch.val (ubS stB) x := by
    intro r x hx
    rcases regCase r x hx with ⟨e, he, -, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact regCls e he
    · exact freshCls x k hk
    · exact valCls x k hk
  have nodeCls : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) →
      Cls arB ar' stB.epoch.val (ubS stB) x := by
    rintro x ((⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact holdCls e.1.val _ ⟨e, he, rfl, rfl⟩
    · rw [mem'] at he
      rcases List.mem_append.mp he with he | he
      · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).1
      · exact .inl (ctxX_stable ((FinishBarrierRun.ctxXNode_of (mr.vals e he).2.1).mono pB))
    · rw [mem'] at he
      rcases List.mem_append.mp he with he | he
      · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
      · rcases resNodes _ (mr.vals e he).2.2 with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact freshCls _ k (liftF preF _ _ hk)
        · exact valCls _ k (liftF preF _ _ hk)
    · rw [tags'] at he
      rcases hG e he with ⟨-, hh⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
      · exact heldCls _ hh
      · rcases BeamcProofs.CertCheck.WalkGcStep.moved_held_of_upTo
          ⟨recd.1, recd.2.choose, recd.2.choose_spec.1, fun m hm => (recd.2.choose_spec.2 m hm).imp_right And.right⟩
          hMvB hep' hm with ⟨reg, hreg', hre⟩ | ⟨c, hc, hce⟩
        · rw [← hre]; exact regCls reg hreg'
        · rw [← hce]; exact (cls_carry preBF homes noB no ((hcar c hc).mono_ar2 pF fg2.2.1)).2
    · have he' : e ∈ st'.regs.val := by rw [← er']; exact he
      exact holdCls e.1.val _ ⟨e, he', rfl, rfl⟩
    · rw [terms'] at ht
      rcases List.mem_append.mp ht with ht | ht
      · rw [hcolT op imm args roots hk (col stp hstp op imm args roots hk), hstA] at ht
        rcases hT t ht with ⟨-, -, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
        · exact regCls e he
        · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
        · rcases BeamcProofs.CertCheck.WalkGcStep.moved_held_of_upTo
            ⟨recd.1, recd.2.choose, recd.2.choose_spec.1, fun m hm => (recd.2.choose_spec.2 m hm).imp_right And.right⟩
            hMvB hep' hm with ⟨reg, hreg', rfl⟩ | ⟨c, hc, rfl⟩
          · exact regCls reg hreg'
          · exact (cls_carry preBF homes noB no ((hcar c hc).mono_ar2 pF fg2.2.1)).2
      · rcases termsRes t ht with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact freshCls _ k (liftF preF _ _ hk)
        · exact valCls _ k (liftF preF _ _ hk)
    · rw [ctx_slots'] at hb
      rcases (hC b hb).2 with ⟨-, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩
      · exact regCls e he
      · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena arB) st'.epoch.val (ubS stB) x ∧ R'.reg r = R.reg r ∧ RegHolds stB r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0) := by
    intro r x hx
    obtain ⟨e', he', hr', hx'⟩ := hx
    subst hr' hx'
    have hx : RegHolds st' e'.1.val e'.2.val := ⟨e', he', rfl, rfl⟩
    rcases regCase _ _ hx with ⟨e, he, h1, h2⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨e0, he0, hid, ⟨hn, hkp⟩ | hf⟩ := regOK_of_mem hlen hreg he
      · have hb : e0.2.val < arB.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
        have hxB : e.2.val < (wArena arB).length := by rw [hn]; simpa [wArena] using hb
        have hold : RegHolds stB e'.1.val e'.2.val := ⟨e0, he0, by rw [← hid]; exact h1, by rw [← hn]; exact h2⟩
        have k' := hkp.mono pF
        rcases k' with ⟨k, hk, -, -⟩ | ⟨-, w, hw, hv, -⟩ | ⟨hr, cc0, hcc, himm⟩ | ⟨hkS, hnr, hs⟩
        · rw [h2] at hk; exact .inr (.inr ⟨k, hk, rCsr e' he' k hk⟩)
        · rw [h2] at hw; exact .inr (.inl ⟨rMoved e' he' ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩)
        · have hcc1 : (wArena arB)[e.2.val]? = some (.Imm cc0) := by
            rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix preBF) hxB]; exact hcc
          have hr1 : certcheck_mach.loc_in (alloc.vec.Vec.deref roots) (.Reg e'.1) = ok true := by
            have : e.1 = e'.1 := UScalar.eq_of_val_eq h1
            rw [← this]; exact hr
          rw [h2] at hcc1
          refine .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e' he' hr1 ⟨cc0, hcc1, himm⟩, hold⟩
        · have hs0 := Stable.down (wArena_prefix preBF) wf hxB hs
          have hk4 := rKept e ((Prod.ext hid hn : e = e0) ▸ he0) hkS hnr hs0
          rw [h1] at hk4
          have hs1 := Stable.ep_mono hepl hs0
          rw [h2] at hs1
          exact .inl ⟨hs1, hk4, hold⟩
      · obtain ⟨-, k, hk⟩ := hf noA
        have hk' := liftF pF _ _ hk
        rw [h2] at hk'
        exact .inr (.inl ⟨rMoved e' he' ⟨_, wFresh hk', .inr ⟨k, rfl⟩⟩, _, wFresh hk', .inr ⟨k, rfl⟩⟩)
    · exact .inr (.inl ⟨rMoved e' he' ⟨_, wFresh hk, .inr ⟨k, rfl⟩⟩, _, wFresh hk, .inr ⟨k, rfl⟩⟩)
    · exact .inr (.inl ⟨rMoved e' he' ⟨_, wVal hk, .inl rfl⟩, _, wVal hk, .inl rfl⟩)
  have mem8 : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 := by
    intro e he
    rw [mem'] at he
    rcases List.mem_append.mp he with he | he
    · exact carry8 w8 (hcar e he)
    · exact (mr.vals e he).1
  -- the cover
  have live : ∀ x, StateNodeF st' x →
      (Stable (wArena arB) st'.epoch.val (ubS stB) x ∧
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena arB) (ubS stB) live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x (.inl hx) with hs | ⟨w, hw, hv | hk | hk⟩
      · exact .inl ⟨Stable.ep_mono hepl hs, unbLive x hx hs⟩
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr (.inl hk)⟩
      · exact .inr ⟨w, hw, .inr (.inr hk)⟩
    · exact absurd flags' hne
  exact BeamcProofs.CertCheck.WalkGc.cohAtP_collect hP' hc preBF wf fu no sm E0 ag opq0 fv live' hfv hub
    hval regs flags' memEnv
    (fun e he => ⟨mem8 e he, memR e he⟩) region memSpCtx
    (by rw [facts']; simp [alloc.vec.Vec.len])
    sia live lb lt kept' litsLive vw0 ci.2 (ecm0.trans ecm) (ema0.trans ema) (evn0.trans evn) hp'

set_option maxHeartbeats 3000000 in
/-- **A collecting barrier keeps the pins of the pending results `Pend`** (`BarPendOK`,
`GcMachAt.toK`; BAR-RES-REPR). As `cohAtP_finishBarrier_c`: **A collecting barrier keeps `CohAt`** (the checker's `finish_barrier`, accepted). Given:

* `col`: the step is a barrier that collects;
* `nnv`: the barrier adds no value node to the arena (as at a `Gc` step, `cohAtP_applyGc_pin`);
* `sorted` (`FINISH-BARRIER-SORTED`): the register table after `barrier_gc_step` is sorted;
* `resNodes`: the barrier's results are `Fresh` or (paired) `Val` nodes of the arena before it
  (`TgtBarrier.loop1_spec`: the paired source values or new `Fresh` nodes);
* `termsRes`: the term facts it appends are results (`term_subset`);
* `prem`: the machine's half (`BarGcPrem`).

Pins are dropped, as at every collection. A `Fresh` result's word after the barrier is its pin
(`hfv`: a non-value node keeps its word across the collection), so the pin `cohAt_grow_pin` gave it
must be the word the call returns **after** the collection, a prophecy of the run like `cm` / `ma`:
this theorem relies on it through `BarGcPrem`. -/
theorem cohAtP_finishBarrier_c_keepPend {P P' : WEnv → Prop} (hP : FrameStable P)
    (hP' : FrameStable P') (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (col : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true)
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (Pend : Nat → Prop) [DecidablePred Pend]
    {mv : Nat → Option (BitVec 64)}
    (prem : BarGcPrem Zn Zn' R R' hv hv' ma pin vn lits s step ar st results terms ar' st' P P' mv)
    (pok : BarPendOK Pend R lits s step ar st results terms ar' st') (ps : PendStable P' Pend)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAtP P' Zn' R' hv' cm ma vn (fun x => if Pend x then pin x else mv x) lits (ar', st') := by
  obtain ⟨stp, ws, cc, arA, stA, st2, vt, st3, run⟩ := FinishBarrierRun.finish_barrier_spec1 h sorted
  obtain ⟨hstp, hg, ⟨Tnk, -, hcolT, hst2⟩, hvt, wi, ⟨v1, hv1, est'⟩, wlen, wall, -, -, -, mr⟩ := id run
  obtain ⟨op, imm, args, roots, sv, hk, hsv, hgb⟩ := barrierGc_c hg (col stp hstp)
  obtain ⟨arB, stB, out⟩ := gcBoundary_some (lits := lits) R hgb
  obtain ⟨w8, homes0, mvFresh, mach0⟩ := prem _ _ _ _ _ _ _ _ run op imm args roots sv hk hsv hgb
  have pk := pok _ _ _ _ _ _ _ _ run op imm args roots sv hk hsv hgb _ _ out
  have mach := mach0 _ _ out
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, ⟨-, recd⟩, ch, hep1, -, hcar0, g12, hlen, hreg, hG, hT, -, hC, -⟩ := out
  have hMvB : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]; exact hMv m hm
  have hcar := hcar0 rfl
  obtain ⟨ie, ve, hie, -, est2⟩ := FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg2, est3, -, -, hregs⟩ := wi
  -- the arenas
  have pB : ar.nodes.val <+: arB.nodes.val := ch.1.1.1
  have pA : arB.nodes.val <+: arA.nodes.val := g12.1
  have pF : arA.nodes.val <+: ar'.nodes.val := fg2.1
  have preBF : arB.nodes.val <+: ar'.nodes.val := pA.trans pF
  have preF : ar.nodes.val <+: ar'.nodes.val := pB.trans preBF
  have faB : Facts arB := facts_back' (a := (arB, stB)) (b := (ar', st')) ⟨preBF, fun o => fg2.2.1 (g12.2.1 o)⟩ fa
  have homes : HomesStable arB stB := homesStable_step (a := (ar, st)) (b := (arB, stB)) ch.1 homes0
  have c1 := ch.2.2 faB (nnv.left (wArena_prefix preBF)) hP c
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c1
  obtain ⟨wf, fu, no, sm, vk⟩ := fa
  have noA : arA.overflow = false := no_back fg2.2.1 no
  have noB : arB.overflow = false := no_back g12.2.1 noA
  -- every node above `arB` in `ar'` is a `Fresh`
  have nfF : ∀ k, arB.nodes.val.length ≤ k → ∀ nd, ar'.nodes.val[k]? = some nd → ∃ f, nd = .Fresh f := by
    intro k hk nd hnd
    by_cases hkA : k < arA.nodes.val.length
    · obtain ⟨t, ht⟩ := pF
      rw [← ht, List.getElem?_append_left hkA] at hnd
      exact g12.2.2 noA k hk nd hnd
    · exact fg2.2.2 no k (by omega) nd hnd
  have liftF : ∀ {a : Arena} (pa : a.nodes.val <+: ar'.nodes.val) (x : Nat)
      (nd : BeamcCore.Opt.ssa_sym.sym.Node), a.nodes.val[x]? = some nd → ar'.nodes.val[x]? = some nd := by
    intro a pa x nd hk
    exact BeamcProofs.CertCheck.AddSound.prefix_getElem? pa hk
  have wFresh : ∀ {x : Nat} {k : U32}, ar'.nodes.val[x]? = some (.Fresh k) →
      (wArena ar')[x]? = some (.Fresh k) := fun hk =>
    BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
  have wVal : ∀ {x : Nat} {k : U32}, ar'.nodes.val[x]? = some (.Val k) →
      (wArena ar')[x]? = some (.Val k) := fun hk =>
    BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])
  -- the state after the barrier, field by field
  have hepA : stA.epoch = stB.epoch := by rw [hstA]
  have hep : ie.val = stB.epoch.val + 1 := by
    have := UScalar.add_equiv stA.epoch 1#u32
    rw [hie] at this; simp at this; rw [← hepA]; omega
  have flags' : st'.flags = ssa_sym.sym.NONE := by rw [est', est3]
  have mem' : st'.mem.val = cc.val ++ FinishBarrier.memWrites ws.val := by rw [est']; exact mr.mem
  have facts' : st'.mem_facts = alloc.vec.Vec.len st'.mem := by rw [est', est3]
  have epoch' : st'.epoch = ie := by rw [est', est3, est2]
  have tags' : st'.tags = G := by rw [est', est3, est2, hstA]
  have ctx_slots' : st'.ctx_slots = C := by rw [est', est3, est2, hstA]
  have terms' : st'.terms.val = Tnk.val ++ terms.val := by
    rw [est', est3]; show vt.val = _; rw [hvt, est2]
  have er' : st'.epoch_regs.val = st'.regs.val := by rw [est']; exact hv1
  have rh : ∀ r y, RegHolds st' r y → RegHolds st3 r y := by
    intro r y hy; rw [est'] at hy; exact hy
  have regs0 : ∀ e, e ∈ st2.regs.val → e ∈ vv.val := by
    intro e h0
    rw [est2, hstA] at h0
    exact h0
  have room' : st'.room = 0#i64 := by rw [est', est3, est2]
  have hepl : stB.epoch.val ≤ st'.epoch.val := by rw [epoch', hep]; omega
  -- what a register of `st'` holds
  have regCase : ∀ r x, RegHolds st' r x →
      (∃ e ∈ vv.val, e.1.val = r ∧ e.2.val = x) ∨
      (∃ k, ar'.nodes.val[x]? = some (.Fresh k)) ∨ (∃ k, ar'.nodes.val[x]? = some (.Val k)) := by
    intro r x hx
    rcases hregs r x (rh r x hx) with ⟨⟨e, he, h1, h2⟩, -⟩ | ⟨j, -, hj, -, ⟨hne, rfl⟩ | ⟨-, hlo⟩⟩
    · exact .inl ⟨e, regs0 e he, h1, h2⟩
    · have hj' : j < stp.writes.val.length := by rw [← wlen]; exact hj
      have hmem := (wall j hj hj').2.2 hne
      rcases resNodes _ hmem with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact .inr (.inl ⟨k, liftF preF _ _ hk⟩)
      · exact .inr (.inr ⟨k, liftF preF _ _ hk⟩)
    · rcases hlo with hlo | hov
      · have hxl := sia.1.2.1 r x hx
        obtain ⟨nd, hnd⟩ : ∃ nd, ar'.nodes.val[x]? = some nd := ⟨_, List.getElem?_eq_getElem hxl⟩
        obtain ⟨k, rfl⟩ := fg2.2.2 no x hlo nd hnd
        exact .inr (.inl ⟨k, hnd⟩)
      · rw [no] at hov; cases hov
  -- the node classes of the state after the barrier
  have regCls : ∀ e ∈ vv.val, Cls arB ar' stB.epoch.val (ubS stB) e.2.val := fun e he => by
    obtain ⟨e0, -, hok⟩ := regOK_of_mem hlen hreg he
    exact cls_reg preBF wf nfF (hok.mono pF fg2.2.1) no
  have heldCls : ∀ x, Held arA stB.epoch.val (ubS stB) vv.val cc.val x →
      Cls arB ar' stB.epoch.val (ubS stB) x.val := by
    rintro x (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | hs)
    · exact regCls e he
    · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
    · exact cls_stable preBF wf nfF (BeamcProofs.CertCheck.ApplyGc.Stable.up (wArena_prefix pF) hs)
  have freshCls : ∀ x k, ar'.nodes.val[x]? = some (.Fresh k) → Cls arB ar' stB.epoch.val (ubS stB) x :=
    fun x k hk => .inr ⟨_, wFresh hk, .inr (.inl ⟨k, rfl⟩)⟩
  have valCls : ∀ x k, ar'.nodes.val[x]? = some (.Val k) → Cls arB ar' stB.epoch.val (ubS stB) x :=
    fun x k hk => .inr ⟨_, wVal hk, .inl rfl⟩
  have holdCls : ∀ r x, RegHolds st' r x → Cls arB ar' stB.epoch.val (ubS stB) x := by
    intro r x hx
    rcases regCase r x hx with ⟨e, he, -, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact regCls e he
    · exact freshCls x k hk
    · exact valCls x k hk
  have nodeCls : ∀ x, StateNode st' x ∨ (∃ b ∈ st'.ctx_slots.val, b.val = x) →
      Cls arB ar' stB.epoch.val (ubS stB) x := by
    rintro x ((⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact holdCls e.1.val _ ⟨e, he, rfl, rfl⟩
    · rw [mem'] at he
      rcases List.mem_append.mp he with he | he
      · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).1
      · exact .inl (ctxX_stable ((FinishBarrierRun.ctxXNode_of (mr.vals e he).2.1).mono pB))
    · rw [mem'] at he
      rcases List.mem_append.mp he with he | he
      · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
      · rcases resNodes _ (mr.vals e he).2.2 with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact freshCls _ k (liftF preF _ _ hk)
        · exact valCls _ k (liftF preF _ _ hk)
    · rw [tags'] at he
      rcases hG e he with ⟨-, hh⟩ | ⟨ep', w, sz, hep', hm, -, -⟩
      · exact heldCls _ hh
      · rcases BeamcProofs.CertCheck.WalkGcStep.moved_held_of_upTo
          ⟨recd.1, recd.2.choose, recd.2.choose_spec.1, fun m hm => (recd.2.choose_spec.2 m hm).imp_right And.right⟩
          hMvB hep' hm with ⟨reg, hreg', hre⟩ | ⟨c, hc, hce⟩
        · rw [← hre]; exact regCls reg hreg'
        · rw [← hce]; exact (cls_carry preBF homes noB no ((hcar c hc).mono_ar2 pF fg2.2.1)).2
    · have he' : e ∈ st'.regs.val := by rw [← er']; exact he
      exact holdCls e.1.val _ ⟨e, he', rfl, rfl⟩
    · rw [terms'] at ht
      rcases List.mem_append.mp ht with ht | ht
      · rw [hcolT op imm args roots hk (col stp hstp op imm args roots hk), hstA] at ht
        rcases hT t ht with ⟨-, -, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
        · exact regCls e he
        · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
        · rcases BeamcProofs.CertCheck.WalkGcStep.moved_held_of_upTo
            ⟨recd.1, recd.2.choose, recd.2.choose_spec.1, fun m hm => (recd.2.choose_spec.2 m hm).imp_right And.right⟩
            hMvB hep' hm with ⟨reg, hreg', rfl⟩ | ⟨c, hc, rfl⟩
          · exact regCls reg hreg'
          · exact (cls_carry preBF homes noB no ((hcar c hc).mono_ar2 pF fg2.2.1)).2
      · rcases termsRes t ht with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact freshCls _ k (liftF preF _ _ hk)
        · exact valCls _ k (liftF preF _ _ hk)
    · rw [ctx_slots'] at hb
      rcases (hC b hb).2 with ⟨-, ⟨e, he, rfl, -⟩ | ⟨e, he, rfl⟩⟩
      · exact regCls e he
      · exact (cls_carry preBF homes noB no ((hcar e he).mono_ar2 pF fg2.2.1)).2
  obtain ⟨E0, fv, live', keep, hmv, hp', ag, ecm0, ema0, evn0, opq0, vw0, hfv, hub, hval, rKept, rImm, rMoved, rCsr, liveV,
    unbLive, memEnv, memR, region, memSpCtx, kept', litsLive⟩ :=
    (mach ⟨wf, fu, no, sm, vk⟩ ba rb E ρ φ hc hp pn evn ema opq cv lt ll vw).toK hc preBF wf hepl
      nodeCls (by rw [room']; decide) pk ps
  -- the registers
  have regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena arB) st'.epoch.val (ubS stB) x ∧ R'.reg r = R.reg r ∧ RegHolds stB r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0) := by
    intro r x hx
    obtain ⟨e', he', hr', hx'⟩ := hx
    subst hr' hx'
    have hx : RegHolds st' e'.1.val e'.2.val := ⟨e', he', rfl, rfl⟩
    rcases regCase _ _ hx with ⟨e, he, h1, h2⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨e0, he0, hid, ⟨hn, hkp⟩ | hf⟩ := regOK_of_mem hlen hreg he
      · have hb : e0.2.val < arB.nodes.val.length := ba.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
        have hxB : e.2.val < (wArena arB).length := by rw [hn]; simpa [wArena] using hb
        have hold : RegHolds stB e'.1.val e'.2.val := ⟨e0, he0, by rw [← hid]; exact h1, by rw [← hn]; exact h2⟩
        have k' := hkp.mono pF
        rcases k' with ⟨k, hk, -, -⟩ | ⟨-, w, hw, hv, -⟩ | ⟨hr, cc0, hcc, himm⟩ | ⟨hkS, hnr, hs⟩
        · rw [h2] at hk; exact .inr (.inr ⟨k, hk, rCsr e' he' k hk⟩)
        · rw [h2] at hw; exact .inr (.inl ⟨rMoved e' he' ⟨w, hw, .inl hv⟩, w, hw, .inl hv⟩)
        · have hcc1 : (wArena arB)[e.2.val]? = some (.Imm cc0) := by
            rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix preBF) hxB]; exact hcc
          have hr1 : certcheck_mach.loc_in (alloc.vec.Vec.deref roots) (.Reg e'.1) = ok true := by
            have : e.1 = e'.1 := UScalar.eq_of_val_eq h1
            rw [← this]; exact hr
          rw [h2] at hcc1
          refine .inl ⟨stable_leaf hcc1 rfl rfl rfl, rImm e' he' hr1 ⟨cc0, hcc1, himm⟩, hold⟩
        · have hs0 := Stable.down (wArena_prefix preBF) wf hxB hs
          have hk4 := rKept e ((Prod.ext hid hn : e = e0) ▸ he0) hkS hnr hs0
          rw [h1] at hk4
          have hs1 := Stable.ep_mono hepl hs0
          rw [h2] at hs1
          exact .inl ⟨hs1, hk4, hold⟩
      · obtain ⟨-, k, hk⟩ := hf noA
        have hk' := liftF pF _ _ hk
        rw [h2] at hk'
        exact .inr (.inl ⟨rMoved e' he' ⟨_, wFresh hk', .inr ⟨k, rfl⟩⟩, _, wFresh hk', .inr ⟨k, rfl⟩⟩)
    · exact .inr (.inl ⟨rMoved e' he' ⟨_, wFresh hk, .inr ⟨k, rfl⟩⟩, _, wFresh hk, .inr ⟨k, rfl⟩⟩)
    · exact .inr (.inl ⟨rMoved e' he' ⟨_, wVal hk, .inl rfl⟩, _, wVal hk, .inl rfl⟩)
  have mem8 : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 := by
    intro e he
    rw [mem'] at he
    rcases List.mem_append.mp he with he | he
    · exact carry8 w8 (hcar e he)
    · exact (mr.vals e he).1
  -- the cover
  have live : ∀ x, StateNodeF st' x →
      (Stable (wArena arB) st'.epoch.val (ubS stB) x ∧
        BeamcProofs.CertCheck.WalkGc.UnbLive (wArena arB) (ubS stB) live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k) := by
    rintro x (hx | ⟨hne, -⟩)
    · rcases nodeCls x (.inl hx) with hs | ⟨w, hw, hv | hk | hk⟩
      · exact .inl ⟨Stable.ep_mono hepl hs, unbLive x hx hs⟩
      · exact .inr ⟨w, hw, .inl ⟨hv, liveV x hx w hw hv⟩⟩
      · exact .inr ⟨w, hw, .inr (.inl hk)⟩
      · exact .inr ⟨w, hw, .inr (.inr hk)⟩
    · exact absurd flags' hne
  exact BeamcProofs.CertCheck.WalkGc.cohAtP_collect_keepPendMv hP' hc preBF wf fu no sm E0 ag opq0 fv live' hfv hub
    hval regs flags' memEnv
    (fun e he => ⟨mem8 e he, memR e he⟩) region memSpCtx
    (by rw [facts']; simp [alloc.vec.Vec.len])
    sia live lb lt kept' litsLive vw0 ci.2 (ecm0.trans ecm) (ema0.trans ema) (evn0.trans evn) hp'
    Pend (fun y w _ hw => pn y w hw)
    (fun y hy => (pk y hy).1) keep mv mvFresh hmv

/-- `cohAtP_finishBarrier_c` at `True`. -/
theorem cohAt_finishBarrier_c (R R' : Reads) {s : opt_verify.seg.Segment} {ar ar' : Arena}
    {st st' : MState} {step : U32} {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur'))
    (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) (sia : InArena (ar', st'))
    (col : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true)
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) → Sorted st1.regs.val)
    (resNodes : ∀ y ∈ results.val, (∃ k, ar.nodes.val[y.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[y.val]? = some (.Val k))
    (termsRes : ∀ t ∈ terms.val, (∃ k, ar.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    (prem : BarGcPrem Zn Zn' R R' hv hv' ma pin vn lits s step ar st results terms ar' st'
      (fun _ => True) (fun _ => True))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    CohAt Zn' R' hv' cm ma vn (fun _ => none) lits (ar', st') :=
  (cohAtP_finishBarrier_c frameStable_true frameStable_true R R' h c.toP fa nnv sia col sorted resNodes termsRes prem hMv).toCohAt

end BeamcProofs.CertCheck.FinishBarrierCollect
