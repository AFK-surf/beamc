import BeamcProofs.CertCheck.AliveOpen
import BeamcProofs.CertCheck.BarRetReg
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.BarTermRoots
import BeamcProofs.CertCheck.BarZone
import BeamcProofs.CertCheck.CmpOperands
import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.CsrHomesWalk
import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.CertCheck.PendBarrier
import BeamcProofs.CertCheck.RaisedEntry
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SlotAddrNoVal

/-!
# BAR-TGT: the checker's half at a call of an accepted path (LV)

`barTgt_walk` proves `EventStep.BarTgt` at a `Barrier` event of an accepted path from the machine's half (`BarMach`: the
zones, the registers no result is in, one function `g` that moves every root's word) and the returned word (`retW`: a
`Term` value's word, at a place the call returns in, or `THE_NON_VALUE` of a call that raised, where the path names the results,
`ResNamed`; the value map after is `excVn`'s). It is `StepFacts.resume`'s `tgt` (`RouteB/Checker/StepsOwed.lean`), so of
`StepsOwe.step`; RULES BAR-TGT, BAR-RES-REPR.

* `barrier_base`: a barrier's run field by field, from the boundary's base to the state after;
* `bar_lits_kept`: the literals the barrier keeps are GC-stable;
* `pendVal_of_src`: what the source's half says of the pending results, at the target's arena;
* `bar_mem_noVal`: no address of the memory words after it reaches a value node;
* `barSite_of`: `BarSite`, from the machine's half;
* `barPrem_walk` / `barTgt_walk`: `CPrem`, and `BarTgt`.

x86-64 only: `BarMach.saved` and `barSite_of` name `Arch.x86`, the one architecture whose runs supply them.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarTgtWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (prefix_getElem? Grows)
open BeamcProofs.CertCheck.AliveCollect (UnbLane)
open BeamcProofs.CertCheck.ApplyGc (ubS)
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.BarResPin (fzOf fzNew_of)
open BeamcProofs.CertCheck.BarPlace (Place Has)
open BeamcProofs.CertCheck.BarRetReg (OnlyRets OnlyPlaces RegPlaces)
open BeamcProofs.CertCheck.BarTerms (TermLeaf)
open BeamcProofs.CertCheck.Coh (Coh wArena_prefix)
open BeamcProofs.CertCheck.Collect (unbVal)
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab)
open BeamcProofs.CertCheck.CsrSiteMach (CsrHomesHeld)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EvalStable (MachTree evalC)
open BeamcProofs.CertCheck.EventBarrier (BarParts CPrem)
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.CertCheck.FactDefs (NodeFacts FactsKept)
open BeamcProofs.CertCheck.FilterLits (LitsKeptS)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.GcMachBarrier (BarSite BarLive)
open BeamcProofs.CertCheck.GcMachProd (CsrSite LitsKept TermNode)
open BeamcProofs.CertCheck.GcTgtWalk (Arena)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.CertCheck.HomesSp (HomesInv SpTerm)
open BeamcProofs.CertCheck.Live (StateNode Reaches)
open BeamcProofs.CertCheck.LiveWalk (Cov)
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.CertCheck.ResVal (ResVal)
open BeamcProofs.CertCheck.RetWord (pwOf wordAt)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.Walk (CohAtP Facts ValUniq InArena AliveIn Grow)
open BeamcProofs.CertCheck.WalkGcStep (Slots8 SavedKeep)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.Sim (FullRepr LaneRepr)
open BeamcProofs.Sim.MachEv (heapView)
open BeamcProofs.SsaSym (Env)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## A barrier's run, field by field -/

/-- **From the boundary's base to the state after the barrier.** The base is a `Step` from the start, keeps the walk's
cover (the last clause) and the arenas only grow; the state after has the base's `unboxed`, the carried words and the written ones, and the
collected terms with the new ones. -/
theorem barrier_base {R : Reads} {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar1 ar2 arA arB : Arena}
    {st st2 stA stB stN st3 : certcheck_mach.MState} {step : U32} {results terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec U32} {roots sv : Slice opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA stN v st3)
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA)
    (hcol : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true) :
    BeamcProofs.CertCheck.Coh.Step (ar1, st) (arB, stB) ∧ Grows arB arA ∧ Grows arA ar2 ∧
      st2.unboxed = stB.unboxed ∧
      st2.mem.val = c.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val ∧ st2.terms.val = stA.terms.val ++ terms.val ∧ st2.tags = stA.tags ∧
      st2.sizes = stA.sizes ∧
      ∀ L : Nat → Prop, (ar1.overflow = false → Below (ar1, st)) → Cov L ar1 st →
        (arB.overflow = false → Below (arB, stB)) ∧ Cov L arB stB := by
  obtain ⟨-, -, ⟨Tnk, -, hTnk_col, hst2⟩, hvt, wi, ⟨v1, -, rfl⟩, -, -, -, -, -, mr⟩ := run
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg, est3, -⟩ := wi
  obtain ⟨vv, T, G, Z, Mv, Pa, rfl, -, ch, -, -, -, g12, -, -, -, -, -, base, -⟩ := out
  have hu := congrArg certcheck_mach.MState.unboxed est3
  have ht := congrArg certcheck_mach.MState.terms est3
  have hg := congrArg certcheck_mach.MState.tags est3
  have hz := congrArg certcheck_mach.MState.sizes est3
  refine ⟨ch.1, ⟨g12.1, g12.2.1⟩, ⟨fg.1, fg.2.1⟩, hu, mr.mem, ?_, hg, hz, base⟩
  obtain ⟨op, imm, args, roots, hk, hc⟩ := hcol
  have eT := hTnk_col op imm args roots hk hc
  rw [eT] at hvt
  exact (congrArg (fun x => x.val) ht).trans hvt

/-- **The literals a collecting barrier keeps are GC-stable**, or tag tests no collection changes. -/
theorem bar_lits_kept {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) :
    LitsKeptS (wArena ar2) st2.epoch.val (ubS st2) ps1.lits := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i
  peel_bind h as ss
  peel_bind h as nres
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, v10a, vmv, vps, vsd, vals⟩
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as L
    peel_bind h as v13
    peel_bind h as b1 with hb1
    obtain rfl := Result.ok_injective (hb1.symm.trans hcol)
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hne, -⟩
    · peel_bind h as l1 with hfl
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as psM with hrm
      peel_bind h as ⟨ar3', st2', ps2'⟩ with hasp
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      have hps_ex := (apply_src_projs_fields hasp).2.2.2
      obtain ⟨ws, hps_eq⟩ := hps_ex
      have hrm_lits : psM.lits = l1 := by
        obtain ⟨ws', hps'⟩ := BeamcProofs.CertCheck.EventBarrier.remap_src_projs_eq hrm
        rw [hps']
      rw [hps_eq, hrm_lits]
      obtain ⟨hpre, -, ⟨ts, tg, sz, hst_eq⟩, -⟩ := apply_src_projs_fields hasp
      rw [hst_eq]
      exact (BeamcProofs.CertCheck.FilterLits.filter_lits_spec hfl).up
        (by simpa [wArena] using hpre.map _)
    · exact absurd rfl hne
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])

/-- **SLOT-ADDR-NOVAL at a barrier**: every address the boundary carries reaches no value node (as
`SlotAddrNoVal.addrNoVal_of_out` at a `Gc` step). -/
theorem addrNoVal_barrier {R : Reads} {lits : certcheck_word.Lits} {ar arA arB : Arena}
    {st stA stB : certcheck_mach.MState} {roots sv : Slice opt_verify.seg.Loc} {en : Bool}
    {c : alloc.vec.Vec (U32 × U8 × U32)} (out : BoundaryOut R lits ar st roots sv en c true arB stB arA stA)
    (homes : ∀ r a, (r, a) ∈ stB.csr_homes.val → SpTerm (wArena arB) a.val) :
    ∀ e ∈ c.val, ∀ y w, Reaches (wArena arB) e.1.val y → (wArena arB)[y]? = some w → isValueNode w = false := by
  obtain ⟨v, T, G, Z, Mv, Pa, -, -, -, -, -, hcar, -⟩ := out
  intro e he
  rcases hcar rfl e he with ⟨⟨-, hsp⟩, -⟩ | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩
  · exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal hsp
  · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
    exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal (homes r' e.1 hm)

/-- **SLOT-ADDR-NOVAL after a barrier**: an address its writes add is one of a `ctx` x register. -/
theorem bar_mem_noVal {R : Reads} {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar1 ar2 arA arB : Arena}
    {st st2 stA stB stN st3 : certcheck_mach.MState} {step : U32} {results terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec U32} {roots sv : Slice opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA stN v st3)
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA)
    (homes : ∀ r a, (r, a) ∈ stB.csr_homes.val → SpTerm (wArena arB) a.val)
    (hcol : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true) :
    ∀ e ∈ st2.mem.val, ∀ y w, Reaches (wArena arB) e.1.val y → (wArena arB)[y]? = some w → isValueNode w = false := by
  obtain ⟨stepB, -, -, -, emem, -⟩ := barrier_base run out hcol
  intro e he y w hr hw
  rw [emem] at he
  rcases List.mem_append.mp he with h | h
  · exact addrNoVal_barrier out homes e h y w hr hw
  · have mr := run.2.2.2.2.2.2.2.2.2.2.2
    have hx := (BeamcProofs.CertCheck.FinishBarrierRun.ctxXNode_of (mr.vals e h).2.1).mono stepB.1.1
    obtain ⟨w', hw', hc⟩ := hx.reach hr
    rw [hw] at hw'
    cases hw'
    rcases hc with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- **The parts of a barrier event are determined.** -/
theorem barParts_det {ar : Arena} {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {cur cur2 cur3 : certcheck_mach.Cursor} {step : U32}
    {vals vals' res res' terms terms' : alloc.vec.Vec U32} {ar1 ar1' ar2 : Arena}
    (h1 : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2)
    (h2 : BarParts ar seg st ps cur step vals' ar1' res' terms' ar2 st2 cur3) :
    vals' = vals ∧ ar1' = ar1 ∧ res' = res ∧ terms' = terms := by
  obtain ⟨-, -, -, -, i, ss, nres, t0, hi, hss, hn, h0, hv, hl, ht⟩ := h1
  obtain ⟨-, -, -, -, i', ss', nres', t0', hi', hss', hn', h0', hv', hl', ht'⟩ := h2
  have ei : i' = i := Result.ok_injective (hi'.symm.trans hi)
  rw [ei] at hss'
  have es : ss' = ss := Result.ok_injective (hss'.symm.trans hss)
  rw [es] at hn'
  have en : nres' = nres := Result.ok_injective (hn'.symm.trans hn)
  have e0 : t0' = t0 := Result.ok_injective (h0'.symm.trans h0)
  rw [e0] at hv' ht'
  have ev : vals' = vals := hv'.symm.trans hv
  rw [ev, en] at hl'
  have el := Result.ok_injective (hl'.symm.trans hl)
  simp only [Prod.mk.injEq] at el
  rw [el.1, el.2] at ht'
  exact ⟨ev, el.1, el.2, Result.ok_injective (ht'.symm.trans ht)⟩

/-- `CPrem` at the event's own parts is `CPrem`. -/
theorem cPrem_of_parts {K : Nat → Prop} [DecidablePred K] {R R' : Reads} {Zn Zn' : Zones}
    {hv hv' : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Option BeamcProofs.Sim.Memory} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pin fz : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {ar : Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor} {step : U32}
    {ar2 arB : Arena} {st2 stB : certcheck_mach.MState} {cur2 : certcheck_mach.Cursor} {P P' : WEnv → Prop}
    {mv : Nat → Option (BitVec 64)}
    {vals res terms : alloc.vec.Vec U32} {ar1 : Arena}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2)
    (h : (∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∧
      (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∧
      (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
        stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true) ∧
      Facts arB ∧ InArena (arB, stB) ∧
      (ar1.nodes.val.length ≤ arB.nodes.val.length → NoNewVal (wArena ar1) (wArena arB)) ∧
      BeamcProofs.CertCheck.FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma (fun x => (pin x).or (fz x)) vn lits
        seg step ar1 st (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) arB stB P P' mv ∧
      BeamcProofs.CertCheck.FinishBarrierCollect.BarPendOK K R lits seg step ar1 st (alloc.vec.Vec.deref res)
        (alloc.vec.Vec.deref terms) arB stB ∧
      (CohAtP P' Zn' R' hv' cm ma vn (fun x => if K x then (pin x).or (fz x) else mv x) lits (arB, stB) →
        CohAtP P' Zn' R' hv' cm ma vn (fun x => if K x then (pin x).or (fz x) else mv x) lits (ar2, st2))) :
    CPrem (Zn := Zn) (hv := hv) (cm := cm) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2 P P' mv := by
  intro vals' ar1' res' terms' arB' stB' psB' ps1' bp' _
  have hdet : vals' = vals ∧ ar1' = ar1 ∧ res' = res ∧ terms' = terms ∧ arB' = arB ∧ stB' = stB := by
    have hbp := bp
    have hbp' := bp'
    obtain ⟨-, -, -, -, i, ss, nres, t0, hi, hss, hn, h0, hv, hl, ht⟩ := bp
    obtain ⟨-, -, -, -, i', ss', nres', t0', hi', hss', hn', h0', hv', hl', ht'⟩ := bp'
    have ei : i' = i := Result.ok_injective (hi'.symm.trans hi)
    rw [ei] at hss'
    have es : ss' = ss := Result.ok_injective (hss'.symm.trans hss)
    rw [es] at hn'
    have en : nres' = nres := Result.ok_injective (hn'.symm.trans hn)
    have e0 : t0' = t0 := Result.ok_injective (h0'.symm.trans h0)
    rw [e0] at hv' ht'
    have ev : vals' = vals := hv'.symm.trans hv
    rw [ev, en] at hl'
    have el := Result.ok_injective (hl'.symm.trans hl)
    simp only [Prod.mk.injEq] at el
    rw [el.1, el.2] at ht'
    have et : terms' = terms := Result.ok_injective (ht'.symm.trans ht)
    rw [el.1, el.2, et] at hbp'
    have hf := Result.ok_injective (hbp'.2.2.2.1.symm.trans hbp.2.2.2.1)
    simp only [Prod.mk.injEq] at hf
    exact ⟨ev, el.1, el.2, et, hf.2.1, hf.2.2.1⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hdet
  subst e1 e2 e3 e4 e5 e6
  exact h

/-! ## The pending results -/

/-- A pending result is a value's leaf already in the smaller arena. -/
theorem valAt_back {a b : Arena} (pre : a.nodes.val <+: b.nodes.val) {ps : certcheck_mach.path_check.P}
    (rv : ResVal ps a) {x k : Nat} (hp : Pend ps x) (h : ValAt b x k) : ValAt a x k := by
  obtain ⟨e, he, -, u, hu, rfl⟩ := hp
  obtain ⟨n, hn⟩ := rv e he u hu
  obtain ⟨m, hm, hk⟩ := h
  have e1 := (prefix_getElem? pre hn).symm.trans hm
  simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at e1
  exact ⟨n, hn, by rw [e1]; exact hk⟩

/-- **What the source's half says of the pending results**, at the target walk's arena: the prophecy's values. -/
theorem pendVal_of_src (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Usize}
    {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) (rvl : ResVal psT y.1) :
    ∃ Es, PendVal pw y.1 psT vn Es := by
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨_, _, _, _, _, _, _, _, run, -, preE, -, h0⟩ := tgt_rest R ht hy hs
  have pre0 : y.1.nodes.val <+: arS0.nodes.val :=
    (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans preE
  have back : ∀ {arS : Arena} {Es : Env}, y.1.nodes.val <+: arS.nodes.val → PendVal pw arS psT vn Es →
      PendVal pw y.1 psT vn Es := fun pre pv x hp => by
    obtain ⟨k, hv, h1, h2⟩ := pv x hp
    exact ⟨k, valAt_back pre rvl hp hv, h1, h2⟩
  rcases src arS0 psS0 wS0 hs with ⟨_, _, arS, _, Es, sy, -, -, -, -, -, -, -, -, pv, -⟩ |
    ⟨_, _, _, _, arS, _, _, _, _, _, _, _, Es, -, -, -, -, -, -, -, -, preS, -, -, -, -, -, -, -, pv, -⟩
  · exact ⟨Es, back (pre0.trans (src_sync_arena hA hs sy h0).2.1) pv⟩
  · exact ⟨Es, back (pre0.trans preS) pv⟩

/-- **A node a register holds only after the barrier is one of its results.** -/
theorem written_result (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) (gr : ar.nodes.val <+: ar2.nodes.val) (fa2 : Facts ar2)
    (ba : Below (ar, st)) {r : Nat} {x : U32} (hold : ¬ RegHolds st r x.val) (hx : x.val < ar.nodes.val.length)
    (hr : RegHolds st2 r x.val) :
    ∃ bar, ps1.bars.val[ps.bars.val.length]? = some bar ∧ x ∈ bar.results.val := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psB, -, l1, hfin, hasp, hb⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish h
  obtain ⟨pB2, oB2, ⟨_, _, _, hstB2⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨stp, ws, c, arA, stA, stN, v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hfin
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ba.1
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have noB : arB.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨pB2, oB2⟩ fa2.2.2.1
  have hrB : RegHolds stB r x.val := by
    obtain ⟨e, he, hne, hx'⟩ := hr
    exact ⟨e, by rw [hstB2] at he; exact he, hne, hx'⟩
  obtain ⟨j, hj, -, hw⟩ := BeamcProofs.CertCheck.RetWord.written_old R run noB ba1 hold
    (lt_of_lt_of_le hx l1.1.length_le) hrB
  have wlen : ws.val.length = stp.writes.val.length := run.2.2.2.2.2.2.1
  have hne : ws.val[j].val ≠ ssa_sym.sym.NONE := by
    intro he
    rw [hw] at he
    have h1 : x.val = 4294967295 := by rw [he]; exact BeamcProofs.CertCheck.Coh.none_val
    have h2 := gr.length_le
    have h3 := fa2.2.2.2.1
    omega
  have hm := (run.2.2.2.2.2.2.2.1 j hj (wlen ▸ hj)).2.2 hne
  rw [hw, BeamcProofs.Ssa.deref_val] at hm
  exact ⟨{ step, op, imm, args, results := res, epoch := st.epoch },
    by rw [hb, List.getElem?_append_right le_rfl]; simp, hm⟩
/-! ## The machine's half -/

/-- **What the machine did across a call**, at the checker's states (BAR-TGT's machine half): the walk's zones `Zn`
become `Zn'`; the registers the call does not write keep their words, the entry words' homes hold `eC'`; and one
function `g` moves every root's word. `P` is the walk's environment before. -/
structure BarMach (X : CutCtx World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (R R' : Reads)
    (eC' : Nat → BitVec 64) (P : WEnv → Prop) (ro : Slice opt_verify.seg.Loc) (stp : opt_verify.seg.SymStep)
    (ar : Arena)
    (st st2 : certcheck_mach.MState) (Zn Zn' : Zones) : Prop where
  zones : ZonesIn X.mabi σt' Zn'
  stack : Zn'.stack = Zn.stack
  ctx : Zn'.ctx = Zn.ctx
  heap : ∀ a x, (heapView X.arch X.prog σt').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8
  saved : ∀ (ws : alloc.vec.Vec SegWrite) (sv : alloc.vec.Vec opt_verify.seg.Loc) (arB : Arena)
      (stB : certcheck_mach.MState),
    certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv →
    (∀ w ∈ stp.writes.val, ∃ w' ∈ ws.val, w'.loc = w.loc) → ar.nodes.val <+: arB.nodes.val → Facts arB →
    HomesTab X.abi.csr_slots.val (arB, stB) → CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 arB stB true →
    SavedKeep R R' ro (alloc.vec.Vec.deref sv) arB stB ∧
      CsrSite Zn R R' eC' true (alloc.vec.Vec.deref sv) arB stB st2 P
  move : ∃ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧
    (∀ r : U32, certcheck_mach.loc_in ro (.Reg r) = ok true →
      ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView X.arch X.prog σt) (R.reg r.val) v) →
        R'.reg r.val = g (R.reg r.val)) ∧
      ∀ v, FullRepr (heapView X.arch X.prog σt) (R.reg r.val) v →
        FullRepr (heapView X.arch X.prog σt') (R'.reg r.val) v) ∧
    ∀ (arB : Arena) (stB : certcheck_mach.MState) E ρ φ, ar.nodes.val <+: arB.nodes.val → Facts arB →
      Coh Zn R arB stB E ρ φ → P E → ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val →
      ((R.mem.read64 (evalC (wArena arB) E ρ R ad.val) &&& 3#64 = 3#64 ∨
          ∃ v, FullRepr (heapView X.arch X.prog σt) (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v) →
        R'.mem.read64 (evalC (wArena arB) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena arB) E ρ R ad.val))) ∧
      ∀ v, FullRepr (heapView X.arch X.prog σt) (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v →
        FullRepr (heapView X.arch X.prog σt') (R'.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v

set_option maxHeartbeats 3000000 in
/-- **`BarSite` at a collecting barrier**, from the machine's half (`M`) and what the walk knows at the boundary's base
`(arB, stB)`. -/
theorem barSite_of {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin}
    {ma : Nat → Option BeamcProofs.Sim.Memory} {Zn Zn' : Zones} {npin npin' pinF : Nat → Option (BitVec 64)}
    {y : WState} {psT ps' : certcheck_mach.path_check.P} {σt σt' : BeamcProofs.Sim.MachEv.State World} {R R' : Reads}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {lits : certcheck_word.Lits}
    {s : opt_verify.seg.Segment} {ar ar1 ar2 : Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args} {ro : Slice opt_verify.seg.Loc}
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) {vals res terms : alloc.vec.Vec U32}
    (bp : BarParts ar s st psT cur step vals ar1 res terms ar2 st2 cur2) {stp : opt_verify.seg.SymStep}
    {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)} {arA arB : Arena}
    {stA stB stN st3 : certcheck_mach.MState} {v : alloc.vec.Vec U32} {sv : alloc.vec.Vec opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st2 stp ws c arA stA stN v
      st3)
    (out : BoundaryOut R lits ar1 st ro (alloc.vec.Vec.deref sv) true c true arB stB arA stA)
    (hsv : certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv)
    (g2 : ar.nodes.val <+: ar2.nodes.val) (preB : ar.nodes.val <+: arB.nodes.val) (faA : Facts arA) (faB : Facts arB)
    (no2 : ar2.overflow = false) (s8 : Slots8 ro)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val →
      MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false)
    (unb : ∀ i w, (wArena arB)[i]? = some w → unbVal (ubS stB) w = true → ∀ x, vn i ≠ some (.Term, x))
    (valsVal : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    (resHeld : ∀ t ∈ res.val, ∃ p, Has (wArena arB) st2 p t.val) (hep : y.2.1.epoch = st.epoch)
    (preY : y.1.nodes.val <+: ar.nodes.val) (al : AliveIn y.1 psT y.2.1.epoch)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma st2.epoch.val = some σt'.m.mem)
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (known : ∀ E, CutEnvV X eC pin ma Zn npin y psT E →
      ViewFacts X.f Zn' npin' ar2 st2 (heapView X.arch X.prog σt'))
    (laneA : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.valNode = vn → TermLane arA ro stA.regs.val c.val vn)
    (resV : ∀ t ∈ res.val, ((wArena arB)[t.val]?.any isValueNode) = true → ¬ StateNode stB t.val)
    (tsub : ∀ t ∈ terms.val, t ∈ res.val)
    (newT : ∀ t ∈ terms.val, (∃ k, ar1.nodes.val[t.val]? = some (.Val k)) ∨ ar.nodes.val.length ≤ t.val)
    (nf : NodeFacts ar st vn)
    (resPend : ∀ p, ∀ y ∈ res.val, Has (wArena arB) st2 p y.val → ∀ k, (wArena arB)[y.val]? = some (.Val k) →
      ∃ t x, vn y.val = some (t, x) ∧ LaneRepr (heapView X.arch X.prog σt') t (p.word pin.ctx R') x)
    (tab : HomesTab X.abi.csr_slots.val (arB, stB))
    (held : CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 arB stB true)
    (M : BarMach X σt σt' R R' eC' (CutEnvV X eC pin ma Zn npin y psT) ro stp ar st st2 Zn Zn')
    (hcolB : ∃ op imm args roots, stp.kind = .Barrier op imm args roots ∧
      certcheck_mach.barrier_collects op = ok true)
    (hMv : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val)
    (ev : certcheck_mach.Ev) (b : Bool) :
    BarSite Zn Zn' R R' (heapView X.arch X.prog σt) (heapView X.arch X.prog σt') pinF vn ro (alloc.vec.Vec.deref sv)
      (alloc.vec.Vec.deref res) arB stB st2 eC' (CutEnvV X eC pin ma Zn npin y psT)
      (CutEnvV X eC' pin ma Zn' npin' (ar2, st2, cur2, ev, b) ps') := by
  have dm : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref res).val → t ∈ res.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  have dt : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref terms).val → t ∈ terms.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  obtain ⟨stepB, -, -, -, -, eterms, etags, esizes, -⟩ := barrier_base run out hcolB
  have wlen : ws.val.length = stp.writes.val.length := run.2.2.2.2.2.2.1
  have locs : ∀ w ∈ stp.writes.val, ∃ w' ∈ ws.val, w'.loc = w.loc := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact ⟨ws.val[j]'(wlen ▸ hj), List.getElem_mem _, (run.2.2.2.2.2.2.2.1 j (wlen ▸ hj) hj).1⟩
  obtain ⟨keptReg, csr⟩ := M.saved ws sv arB stB hsv locs preB faB tab held
  refine ⟨?_, keptReg, csr, M.stack, M.ctx⟩
  intro E ρ φ hc hE _ hvn cv le
  obtain ⟨g, gi, gr, gs⟩ := M.move
  have reg : ∀ r : U32, certcheck_mach.loc_in ro (.Reg r) = ok true →
      ((R.reg r.val &&& 3#64 = 3#64 ∨ ∃ v, FullRepr E.view (R.reg r.val) v) → R'.reg r.val = g (R.reg r.val)) ∧
      ∀ v, FullRepr E.view (R.reg r.val) v → FullRepr (heapView X.arch X.prog σt') (R'.reg r.val) v :=
    fun r hr => ⟨fun h => (gr r hr).1 (h.imp id fun ⟨v, hv⟩ => ⟨v, hv.mono le⟩), fun v hv => (gr r hr).2 v (hv.mono le)⟩
  have slot : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ ro.val →
      ((R.mem.read64 (evalC (wArena arB) E ρ R ad.val) &&& 3#64 = 3#64 ∨
          ∃ v, FullRepr E.view (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v) →
        R'.mem.read64 (evalC (wArena arB) E ρ R ad.val) = g (R.mem.read64 (evalC (wArena arB) E ρ R ad.val))) ∧
      ∀ v, FullRepr E.view (R.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v →
        FullRepr (heapView X.arch X.prog σt') (R'.mem.read64 (evalC (wArena arB) E ρ R ad.val)) v := fun ad w hm => by
    have h := gs arB stB E ρ φ preB faB hc hE ad w hm
    exact ⟨fun h1 => h.1 (h1.imp id fun ⟨v, hv⟩ => ⟨v, hv.mono le⟩), fun v hv => h.2 v (hv.mono le)⟩
  have nt : UnbLane arB stB E := fun i w hw hu ht => by
    obtain ⟨-, x, hx⟩ := ht
    rw [hvn] at hx
    exact unb i w hw hu x hx
  have nfB : NodeFacts arB stB vn :=
    nf.keep (.of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts stepB).1) preB
  have hz := BeamcProofs.CertCheck.HeapZoneOf.heapZone_of_boundary (Zn' := Zn') (R' := R')
    (hv' := heapView X.arch X.prog σt') (st' := st2) (g := g) out
    (fun t ht => by
      rw [eterms] at ht
      rcases List.mem_append.mp ht with h | h
      · exact .inl h
      · exact .inr (resV t (tsub t (dt h))))
    (fun e he => by rwa [etags] at he) (fun e he => by rwa [esizes] at he) s8 slotTree faA.2.2.1 faA.2.2.2.1 faA.1 hc cv
    (by rw [hvn]; exact laneA E hE hvn) gi
    (fun r hr v hv => ⟨(reg r hr).1 (.inr ⟨v, hv⟩), (reg r hr).2 v hv⟩)
    (fun ad w hm v hv => ⟨(slot ad w hm).1 (.inr ⟨v, hv⟩), (slot ad w hm).2 v hv⟩) M.heap
    (fun e he ha x hx => (nfB.val e.1 x ha (by rw [hvn] at hx; exact hx)).1 e he rfl)
    (fun e he ha x hx => (nfB.val e.1 x ha (by rw [hvn] at hx; exact hx)).2 e he rfl)
  refine ⟨g, heapView X.arch X.prog σt', BeamcProofs.Sim.HeapView.Le.refl _,
    AliveOpen.cutEnvV_barrier hE hte hcol bp run out no2 s8 slotTree hc nt valsVal resHeld hep preY
      g2 al (BeamcProofs.Sim.HeapView.Le.refl _) off memOpen sees (known E hE),
    gi, fun r hr => ⟨(reg r hr).1, (gr r hr).2⟩,
    fun ad w hm => ⟨(slot ad w hm).1, (gs arB stB E ρ φ preB faB hc hE ad w hm).2⟩, fun w v h hr => BeamcProofs.CertCheck.SegprodGcSite.FullRepr.imm h hr,
    BeamcProofs.CertCheck.BarZone.zone_of_heapZone run out nf.tagsIn (fun t ht => newT t (dt ht))
      (fun t ht hn => resV t (dm ht) hn.1)
      (hz (by
        have hm1 := (TagsWalk.step_facts stepB).2.1
        have he1 := stepB.2.2.2.2.1
        rwa [← hm1, ← he1]))
      hcolB hMv no2, M.heap, ?_⟩
  intro p t ht hp k hk
  rw [show E.ctx = pin.ctx from hE.1.1.2.2]
  exact resPend p t (dm ht) hp k hk

/-! ## The event -/

open Classical in
set_option maxHeartbeats 3000000 in
/-- **`CPrem` at a call of an accepted path**, from the machine's half: `R`, `R'` the reads before and after, the
prophecy the run's (`pwOf`), which has the state after at the next walk index (`hRR`, `hH`). `Ret`: the places the call
returns in; a `ctx` word among them only where the path names every result (`memNamed`). -/
theorem barPrem_walk (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {ma : Nat → Option BeamcProofs.Sim.Memory} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma st2.epoch.val = some σt'.m.mem) {R R' : Reads} (memR : R'.mem = σt'.m.mem)
    {RR : Arena → U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} (hRR : RR ar0 w0 (i + 1) = R')
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx R' = wordAt X R' p)
    (retW : ∀ p, Ret p → (∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X R' p) v) ∨
      (wordAt X R' p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (ba0 : Below (y.1, y.2.1)) (pf0 : PendFree psT psT.lits (y.1, y.2.1)) (al0 : AliveIn y.1 psT y.2.1.epoch)
    {Zn Zn' : Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (vo : ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pwOf X RR H ci pi ar0 w0) y psT vn npin)
    (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st))
    (M : BarMach X σt σt' R R' eC' (CutEnvV X eC pin ma Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    ∃ fz mv, CPrem (Zn := Zn) (hv := heapView X.arch X.prog σt) (cm := cm) (Pend ps') R R' Zn' (heapView X.arch X.prog σt') ma
      (excVn psT ps' npin vn) npin fz ps'.lits ar X.segs.val[ci.val] st psT cur step ar2 st2 cur2
      (CutEnvV X eC pin ma Zn npin y psT) (CutEnvV X eC' pin ma Zn' (barPin ps' npin fz st2 R' mv)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') mv := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have g2 : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g2 fa2
  have gy : Grow (y.1, y.2.1) (ar, st) := iter_grow hi (good_of_event hte)
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st)) gy fa
  have preY : y.1.nodes.val <+: ar.nodes.val := gy.1
  have pre2 : ar.nodes.val <+: ar2.nodes.val := g2.1
  obtain ⟨nny, nn2⟩ := BeamcProofs.CertCheck.NoNewValue.event_noNew R hA ct hlt ht hpc hsg hi hte
  have nnY2 : NoNewVal (wArena y.1) (wArena ar2) :=
    BeamcProofs.CertCheck.NoNewValue.NoNewVal.trans nny nn2 (wArena_prefix pre2)
  have hcol : certcheck_mach.barrier_collects op = ok true := by
    rw [← BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk]
    exact hcol'
  have colS : ∀ stp1, X.segs.val[ci.val].steps.val[step.val]? = some stp1 → ∀ op1 imm1 args1 roots1,
      stp1.kind = .Barrier op1 imm1 args1 roots1 → certcheck_mach.barrier_collects op1 = ok true := by
    intro stp1 h1 op1 imm1 args1 roots1 k1
    rw [← Option.some.inj (hstp.symm.trans h1), hk] at k1
    cases k1
    exact hcol'
  -- the state the walk stops in
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep R hi
  have hterms : st.terms = y.2.1.terms := ss.1.2.2.2.2.2.2.2.1
  have hep : y.2.1.epoch = st.epoch := ss.1.2.2.2.2.1.symm
  have ba : Below (ar, st) := coh.1
  have pf := BeamcProofs.CertCheck.CallMove.pendFree_stop R hi ba0 pf0
  obtain ⟨arH, homY⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  have hom : HomesInv arH (ar, st) := BeamcProofs.CertCheck.HomesSp.homesInv_step ss.1 homY
  obtain ⟨rv0, dj⟩ := BeamcProofs.CertCheck.PendBarrier.res_at gcG R ht hr fy.2.2.1
  have rv : ResVal psT ar := fun e he v hv => (rv0 e he v hv).imp fun k hk => prefix_getElem? preY hk
  have pf2 := BeamcProofs.CertCheck.PendBarrier.pendFree_barrier R hte ba hom rv dj sia2 pf
    (by rw [(BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).2.1, ss.1.2.2.2.2.1]
        exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1)
  obtain ⟨hrb, hbs⟩ := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  have down : ∀ x, ¬ Pend psT x → ¬ Pend ps' x := fun x hn hp => hn (hp.of_push hrb hbs)
  have hsub := BeamcProofs.CertCheck.WalkRecord.barrier_lits_sub R hte
  -- the values
  obtain ⟨arS, Es, preS, -, envT, link⟩ := BranchFactsOf.vals_linked R gcG hA ht hr vo.1
  have lane : BeamcProofs.CertCheck.VnLane.VnLane vn := vo.2.2.2.1
  have nf : NodeFacts ar st vn :=
    vo.2.2.2.2.keep (.of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1) preY
  obtain ⟨EsP, pv0⟩ := pendVal_of_src R gcG hA ht hr vo.1 rv0
  have pv : PendVal (pwOf X RR H ci pi ar0 w0) ar psT vn EsP := pv0.of_push preY rfl (fun _ h => h)
  have hub : certcheck_mach.path_check.unboxed_lanes X.f = ok y.2.1.unboxed := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, _, _, _, hsm, _, _, hasp, hw⟩ := ht
    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    rw [BeamcProofs.CertCheck.RegsIn.unboxed_run R hw (.inl hr), hst2s]
    dsimp only
    rw [show stM.unboxed = st0.unboxed by unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]]
    exact BeamcProofs.CertCheck.StartUnboxed.startRun_unboxed hsr
  -- the event's parts
  obtain ⟨vals, ar1, res, terms, arB0, stB0, psB0, bp, hap, hbars0⟩ := barrier_bar hte
  obtain ⟨pAsp, oAsp, ⟨tsAsp, tgAsp, szAsp, stAsp⟩, ⟨wsAsp, hpsAsp⟩⟩ := apply_src_projs_fields hap
  have hbars : ps'.bars.val = psT.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
    have : ps'.bars = psB0.bars := by rw [hpsAsp]
    rw [this]; exact hbars0
  have gAsp : Grows arB0 ar2 := ⟨pAsp, oAsp⟩
  have faB0 : Facts arB0 := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB0, stB0)) (b := (ar2, st2)) ⟨pAsp, oAsp⟩ fa2
  have valsVal := BeamcProofs.CertCheck.ResVal.valsVal_of bp.1 rv
  have hbar : ps'.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hbars, List.getElem?_append_right le_rfl]; simp
  have noFresh : ResNamed ar psT ps' step → ∀ t ∈ (alloc.vec.Vec.deref terms).val,
      ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := fun h =>
    terms_named bp valsVal (h.imp_left fun hb => hb _ hbar)
  have nfE : NodeFacts ar st (excVn psT ps' npin vn) :=
    ⟨nf.tagsIn, nf.sizesIn, nf.sizesPos, fun t v h1 h2 => nf.val t v h1 (excVn_term h2)⟩
  have l1 := bp.2.1
  obtain ⟨g1, fa1, nn1, termsRes, hfz, resNodes⟩ := EventBarrier.barParts_grow gcG.2 bp faB0 valsVal
    (fzOf ar ar1 ar2 st2 pin.ctx R') (fzNew_of _ _ _ _ _ _)
  have pre1 : ar.nodes.val <+: ar1.nodes.val := g1.1
  have g01 : Grows ar ar1 := ⟨g1.1, g1.2⟩
  have dm : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref res).val → t ∈ res.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  have md : ∀ {t : U32}, t ∈ res.val → t ∈ (alloc.vec.Vec.deref res).val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val]
  have mt : ∀ {t : U32}, t ∈ terms.val → t ∈ (alloc.vec.Vec.deref terms).val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val]
  obtain ⟨_, _, nres, _, -, -, -, -, -, hl, -⟩ := bp.2.2.2.2
  obtain ⟨once, nodup⟩ : (∀ b ∈ psT.bars.val, b.step ≠ step) ∧ vals.val.Nodup := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, _, hasp, hw⟩ := ht
    obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    obtain ⟨_, _, crun⟩ := ct
    have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun
      simpa [BeamcProofs.Ssa.deref_val] using crun
    have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
      (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨p4s, o4s⟩
        (walkRun_grow R gcG (barGrows gcG) hw (.inl hr))) fy.2.2.1
    exact ⟨BeamcProofs.CertCheck.BarStepOnce.barStep_once
        (BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment chk) (WalkRun.iter hw hi) rfl c0 (by rw [hps0]; rfl),
      by
        rcases bp.1 with h0 | ⟨e, he, -, rfl⟩
        · rw [h0]; exact List.nodup_nil
        · rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw, hps0] at he
          exact BeamcProofs.CertCheck.PairedVal.paired_results_nodup hpr no4 e he⟩
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) pre1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf pre1.length_le⟩
  have hom1 : HomesInv arH (ar1, st) := ⟨hom.1, BeamcProofs.CertCheck.LiveWalk.grows_trans hom.2 g01⟩
  have hP : BeamcProofs.CertCheck.Walk.FrameStable (CutEnvV X eC pin ma Zn npin y psT) :=
    BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _
  have c1 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R coh g1 fa1 nn1 (fzOf ar ar1 ar2 st2 pin.ctx R') hfz
  have pfd : PendFree psT ps'.lits (ar, st) := ⟨pf.1, fun p hp => pf.2.1 p (hsub p hp), pf.2.2⟩
  have resHeld := BeamcProofs.CertCheck.BarrierSorted.results_has'' R bp.2.2.2.1 c1 resNodes
  have tnew : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
      ar.nodes.val.length ≤ t.val := by
    rintro t htm ⟨k, hf⟩
    rcases l1.2.2.2 t (dm (bp.2.2.1 t htm)) with h | h
    · obtain ⟨u, hu⟩ := valsVal t h
      have e := (prefix_getElem? pre1 hu).symm.trans hf
      simp at e
    · exact (h fa1.2.2.1).1
  have onlyR2 : ∀ {stp'}, X.segs.val[ci.val].steps.val[step.val]? = some stp' →
      OnlyPlaces (wArena ar) Ret stp'.writes.val :=
    fun h => by rw [← Option.some.inj (hstp.symm.trans h)]; exact onlyR
  let mv : Nat → Option (BitVec 64) := fun y =>
    if h : ∃ r : U32,
        certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true ∧
        (∃ k, arB0.nodes.val[y]? = some (.Fresh k)) ∧
        (¬ ∃ e ∈ stB0.regs.val, e.2.val = y) ∧
        (∃ ep' w0 b, b.val = y ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val ∧
          (w0 ∈ st.terms.val ∨
            (certcheck_mach.is_known_term ar1 st w0 = ok true ∧
              ((∃ a ep, ar1.nodes.val[w0.val]? = some (.Load a ep)) ∨
                ∃ k, ar1.nodes.val[w0.val]? = some (.Fresh k)))) ∧
          RegHolds st r.val w0.val)
    then some (R'.reg (Classical.choose h).val)
    else none
  refine ⟨fzOf ar ar1 ar2 st2 pin.ctx R', mv, cPrem_of_parts (mv := mv) bp ⟨valsVal, fzNew_of _ _ _ _ _ _,
    colS, faB0,
    BeamcProofs.CertCheck.BarrierInArena.inArena_barParts R bp ⟨coh.1, coh.2.1, coh.2.2.1⟩ hom rv faB0.2.2.1
      (by rw [(TagsWalk.step_facts ss.1).2.1, ss.1.2.2.2.2.1]
          exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1),
    (fun _ i w hi hw => nn2 i w (by
      have := g01.1.length_le; simp only [wArena, List.length_map] at hi ⊢; omega)
      (prefix_getElem? (by simpa [wArena] using pAsp.map _) hw)), ?_, ?_, fun _ => by sorry⟩⟩
  · -- the collection
    intro stp' ws cc arA stA stN v st3 run op1 imm1 args1 roots1 sv hk1 hsv hgb
    have es : stp' = stp := Option.some.inj (run.1.symm.trans hstp)
    have er : roots1 = ro := by
      rw [es, hk] at hk1
      simp only [opt_verify.seg.StepKind.Barrier.injEq] at hk1
      exact hk1.2.2.2.symm
    rw [er]
    refine ⟨s8, BeamcProofs.CertCheck.HomesSp.homesStable_of_inv hom1 fa1.2.2.1,
      (fun y w h => by
        dsimp only [mv] at h
        split at h
        · rename_i hex; exact (Classical.choose_spec hex).2.1
        · cases h),
      fun arB stB out => ?_⟩
    obtain ⟨stepB, gBA, gA2, eub, emem, -, -, -, base⟩ := barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
    have gB : Grows ar1 arB := stepB.1
    have gB2 : Grows arB ar2 := BeamcProofs.CertCheck.LiveWalk.grows_trans gBA (BeamcProofs.CertCheck.LiveWalk.grows_trans gA2 gAsp)
    have faA : Facts arA := BeamcProofs.CertCheck.Walk.facts_back' (a := (arA, stA)) (b := (ar2, st2))
      (BeamcProofs.CertCheck.LiveWalk.grows_trans gA2 gAsp) fa2
    have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2))
      ⟨gB2.1, gB2.2⟩ fa2
    have homB : HomesInv arH (arB, stB) := BeamcProofs.CertCheck.HomesSp.homesInv_step stepB hom1
    have preB : ar.nodes.val <+: arB.nodes.val := pre1.trans gB.1
    have slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val →
        MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false := fun ad w hm =>
      (BeamcProofs.CertCheck.GcTgtWalk.barRoots_tree faB.1 (pre.trans (preY.trans preB)) chk hstp hk ad w hm).2
    have resV := BeamcProofs.CertCheck.BarResNew.resNew_val pfd (fun _ => ba) bp.1 l1 once base gB faB
    have lk : LitsKept (wArena arB) st2.epoch.val (ubS stB) ps'.lits := by
      have hubEq : ubS stB = ubS st2 := by
        unfold ubS
        rw [stAsp]
        dsimp only
        rw [eub]
      rw [hubEq]
      have hS2 := bar_lits_kept hte hcol
      have hl : ∀ p ∈ ps'.lits.v.val, p.1.val < (wArena arB).length := fun p hp => by
        have hlt0 := coh.2.2.2.1 p (hsub p hp)
        have hle := preB.length_le
        simpa [wArena] using lt_of_lt_of_le hlt0 hle
      exact (hS2.down (by simpa [wArena] using gB2.1.map _) fa2.1 hl).sound
    have cvB : Cov (fun i => ¬ Pend psT i) arB stB := (base _ (fun _ => ba1) (pf.1.mono g01)).2
    have sameT : ∀ x : U32, BeamcProofs.CertCheck.ApplyGc.TermVal arA stB.terms.val x →
        excVn psT ps' npin vn x.val = vn x.val := by
      rintro x ⟨n, hn, h⟩
      refine excVn_keep fun hp => ?_
      obtain ⟨e, he, -, u, hu, hux⟩ := id hp
      obtain ⟨k, hk⟩ := rv e he u hu
      rw [hux] at hk
      have hkB := prefix_getElem? preB hk
      obtain rfl : n = .Val k := Option.some.inj (hn.symm.trans (prefix_getElem? gBA.1 hkB))
      exact BeamcProofs.CertCheck.PendFree.reachL_here
        (cvB x.val (.inl (.inr (.inr (.inr (.inr ⟨x, h, rfl⟩)))))) faB.2.2.1 faB.2.2.2.1 faB.1 x.val .refl
        (BeamcProofs.CertCheck.PendFree.val_isValue hkB) hp
    have laneA : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.valNode = excVn psT ps' npin vn →
        TermLane arA (alloc.vec.Vec.deref ro) stA.regs.val cc.val (excVn psT ps' npin vn) := fun E hE _ =>
      BeamcProofs.CertCheck.BarTermRoots.termLane_barrier gcG hA ht hr vo hE.2.known.1 hterms (preY.trans pre1) out
        (nnY2.left (wArena_prefix (gA2.1.trans gAsp.1))) faA.2.2.1 sameT
    have eubY : stB.unboxed = y.2.1.unboxed :=
      (BeamcProofs.CertCheck.ApplyGcMem.Step.unboxed stepB).trans
        (BeamcProofs.CertCheck.ApplyGcMem.Step.unboxed ss.1)
    have unb : ∀ j w, (wArena arB)[j]? = some w → unbVal (ubS stB) w = true → ∀ x, vn j ≠ some (.Term, x) := by
      intro j w hw hu x
      have hlj : j < (wArena y.1).length := by
        by_contra hge
        have h0 := (nnY2.left (wArena_prefix gB2.1)) j w (Nat.le_of_not_lt hge) hw
        rw [BeamcProofs.CertCheck.GcTgtWalk.unbVal_value hu] at h0
        cases h0
      have hw0 : (wArena y.1)[j]? = some w := by
        rw [← BeamcProofs.CertCheck.Extend.old_at (wArena_prefix (preY.trans preB)) hlj]
        exact hw
      refine BeamcProofs.CertCheck.UnboxedLane.unbLane_vn hub link lane envT preS hw0 ?_ x
      rw [← eubY]
      exact hu
    have unbE : ∀ j w, (wArena arB)[j]? = some w → unbVal (ubS stB) w = true →
        ∀ x, excVn psT ps' npin vn j ≠ some (.Term, x) := fun j w hw hu x hx => unb j w hw hu x (excVn_term hx)
    have nd : ∀ m1 m2 (h1 : m1 < (alloc.vec.Vec.deref res).val.length)
        (h2 : m2 < (alloc.vec.Vec.deref res).val.length),
        (alloc.vec.Vec.deref res).val[m1] = (alloc.vec.Vec.deref res).val[m2] →
        ((wArena arB)[(alloc.vec.Vec.deref res).val[m1].val]?.any isValueNode) = true → m1 = m2 := by
      have key : ∀ l : List U32, l = res.val → ∀ m1 m2 (h1 : m1 < l.length) (h2 : m2 < l.length), l[m1] = l[m2] →
          ((wArena arB)[l[m1].val]?.any isValueNode) = true → m1 = m2 := by
        rintro _ rfl
        exact BeamcProofs.CertCheck.BarResNew.res_distinct hl gB faB.2.2.1 nodup
      exact key _ (BeamcProofs.Ssa.deref_val res)
    have onlyB : OnlyPlaces (wArena arB) Ret stp'.writes.val := (onlyR2 run.1).mono (wArena_prefix preB)
    have ctxE : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.ctx = pin.ctx := fun E hE => hE.1.1.2.2
    -- a place that holds a pending result is one the call returns in
    have retOf : ∀ p x, Has (wArena arB) st2 p x → Pend psT x → Ret p := by
      intro p x hr hp
      obtain ⟨e, he, -, u, hu, rfl⟩ := id hp
      obtain ⟨n, hn⟩ := rv e he u hu
      exact BeamcProofs.CertCheck.BarRetReg.result_place R run onlyB faB0 ba1 fa1.2.2.2.1
        (fun r h => BeamcProofs.CertCheck.RetWord.not_pend_of_reg pf fa h ⟨n, hn, rfl⟩ hp) (pf.1.mono g01)
        (fun h => h hp) (prefix_getElem? pre1 hn)
        (by cases p with
            | reg r => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp] at he; exact he, h1, h2⟩
            | ctx off => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp] at he; exact he, h1, h2⟩)
    have up2 : ∀ {p x}, Has (wArena arB) st2 p x → Has (wArena ar2) st2 p x := fun h => h.mono (wArena_prefix gB2.1)
    -- the returned word
    have retP : ∀ p, ∀ y ∈ res.val, Has (wArena arB) st2 p y.val → ∀ k, (wArena arB)[y.val]? = some (.Val k) →
        ∃ t x, excVn psT ps' npin vn y.val = some (t, x) ∧
          LaneRepr (heapView X.arch X.prog σt') t (p.word pin.ctx R') x := by
      intro p y hm hhas k hkB
      rcases l1.2.2.2 y hm with hin | hnew
      · have hp : Pend psT y.val := by
          rcases bp.1 with h0 | ⟨e', he', hes, rfl⟩
          · rw [h0] at hin; cases hin
          · exact ⟨e', he', fun b hb hbs => once b hb (hbs.trans hes), y, hin, rfl⟩
        have hrx := up2 hhas
        obtain ⟨n, hvx, -, hvn⟩ := pv y.val hp
        have hq : Ret p := retOf p y.val hhas hp
        rw [cxE p hq]
        have hty : X.f.val_types.val[n]? = some .Term := by
          obtain ⟨m, hm1, hm2⟩ := hvx
          rw [← hm2]
          exact resTy _ hbar y hm m hm1
        have bat := BeamcProofs.CertCheck.RetWord.barAt_of hpc hsg ht hi hte fa2 uq2 ba pf pf2 hp hvx hrx
        rcases retW p hq with ⟨x, hx⟩ | ⟨hnv, -⟩
        · have rep : LaneRepr (H (i + 1)) .Term (wordAt X (RR ar0 w0 (i + 1)) p) x := by
            rw [hH, hRR]
            exact hx
          rw [BeamcProofs.CertCheck.RetWord.pwOf_valAt bat hrx hty rep] at hvn
          have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr rep).1
          exact ⟨_, x, excVn_some hvn, by rw [hl]; exact hx⟩
        · -- the call raised: no value, and the leaf means the raw word
          have hno : (pwOf X RR H ci pi ar0 w0).val n = none := by
            unfold Rets.val
            rw [BeamcProofs.CertCheck.RetWord.pwOf_at bat hrx]
            show BeamcProofs.CertCheck.RetWord.retVal X.f (H (i + 1)) (wordAt X (RR ar0 w0 (i + 1)) p) n = none
            unfold BeamcProofs.CertCheck.RetWord.retVal
            rw [dif_neg]
            rintro ⟨v, t, ht1, hr1⟩
            obtain rfl : t = .Term := Option.some.inj (ht1.symm.trans hty)
            rw [hRR, hnv] at hr1
            exact BeamcProofs.Sim.FullRepr.not_theNonValue hr1
          rw [hno] at hvn
          obtain ⟨n', w, hv', hw, hnp⟩ := vo.2.1 y.val hp
          have hw' := BeamcProofs.CertCheck.RetWord.pwRet_place (R := RR) (H := H) hpc hsg ht hi hte fa2 uq2 ba pf pf2
            p y.val n' w hrx hp (hv'.mono preY) hw
          have ew : w = BeamcProofs.Sim.MachEv.theNonValue := by rw [← hw', hRR, hnv]
          rw [ew] at hnp
          refine ⟨.I64, .i64 (Int64.ofInt BeamcProofs.Sim.MachEv.theNonValue.toInt), ?_, ?_⟩
          · unfold excVn
            rw [if_pos ⟨hp, ⟨_, hbar, y, hm, rfl⟩, hvn, hnp⟩, hnp]
            rfl
          · rw [hnv]
            rfl
      · obtain ⟨lo, hi1⟩ := hnew fa1.2.2.1
        obtain ⟨n, hn⟩ := l1.2.2.1 fa1.2.2.1 _ _ lo (List.getElem?_eq_getElem hi1)
        have h1 : ar1.nodes.val[y.val]? = some (.Fresh n) := by rw [List.getElem?_eq_getElem hi1, hn]
        have h2 := BeamcProofs.CertCheck.Rebuild.w_plain (prefix_getElem? gB.1 h1) (by simp [decodeLeaf])
        rw [hkB] at h2
        simp [ofExtracted] at h2
    have hMvB : ∀ m ∈ stB.moved.val, m.1.val ≤ stB.epoch.val := by
      have hm1 := (TagsWalk.step_facts stepB).2.1
      have he1 := stepB.2.2.2.2.1
      have hm0 := (TagsWalk.step_facts ss.1).2.1
      have he0 := ss.1.2.2.2.2.1
      rw [hm1, hm0, he1, he0]
      exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1
    have noFact : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        (∀ e ∈ stB0.tags.val, e.1 ≠ t) ∧ (∀ e ∈ stB0.sizes.val, e.1 ≠ t) := by
      rintro t htm ⟨k, hkf⟩
      have ht_ge : ar.nodes.val.length ≤ t.val := tnew t htm ⟨k, hkf⟩
      have ht_lt : t.val < arB.nodes.val.length :=
        lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hkf).1 gB.1.length_le
      have heq_st := barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
      obtain ⟨vv, T, G, Z, Mv, Pa, hstA, ⟨-, hrec⟩, ch, -, -, -, -, -, hregOK, hG, -, hZ, -⟩ := out
      obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
      have htg : stB0.tags = G := by rw [heq_st.2.2.2.2.2.2.1, hstA]
      have hsz : stB0.sizes = Z := by rw [heq_st.2.2.2.2.2.2.2.1, hstA]
      have hmv_ge : ∀ ep' w x, ep'.val = stB.epoch.val + 1 → (ep', w, x) ∈ Mv.val → arB.nodes.val.length ≤ x.val := by
        intro ep' w x hep' hmem
        rw [hMvEq] at hmem
        rcases List.mem_append.mp hmem with hold | hnew
        · have hle : ep'.val ≤ stB.epoch.val := hMvB (ep', w, x) hold
          rw [hep'] at hle; omega
        · obtain ⟨_, hne, j, hj1, hj2, he1, he2, _⟩ := hnw _ hnew
          have hrk := hregOK j hj1 hj2
          rcases hrk.2 with ⟨heq, -⟩ | hf
          · exfalso; exact hne (by rw [← he1, ← he2]; exact heq.symm)
          · rw [he2] at hf; exact (hf faA.2.2.1).1
      refine ⟨fun e he heq => ?_, fun e he heq => ?_⟩
      · rw [htg] at he
        rcases hG e he with ⟨heB, _⟩ | ⟨ep', w, sz, hep', hm, _, _⟩
        · have he0 : e ∈ st.tags.val := by rw [← (TagsWalk.step_facts stepB).1.1]; exact heB
          have := nf.tagsIn e he0
          subst heq; omega
        · have := hmv_ge ep' w e.1 hep' hm
          subst heq; omega
      · rw [hsz] at he
        rcases hZ e he with ⟨heB, _⟩ | ⟨ep', w, tag, hep', hm, _, _⟩
        · have he0 : e ∈ st.sizes.val := by rw [← (TagsWalk.step_facts stepB).1.2]; exact heB
          have := nf.sizesIn e he0
          subst heq; omega
        · have := hmv_ge ep' w e.1 hep' hm
          subst heq; omega
    -- a place that holds a new term result is one the call returns in, and no `ctx` word
    have retF : ∀ p, ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        Has (wArena arB) st2 p t.val → Ret p := by
      rintro p t htm ⟨k, hf⟩ hr
      have hfB : (wArena arB)[t.val]? = some (.Fresh k) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain (prefix_getElem? gB.1 hf) (by simp [decodeLeaf])
      exact BeamcProofs.CertCheck.BarRetReg.newResult_place R run onlyB l1 valsVal ba faB0.2.2.1 fa1.2.2.1 fa1.2.2.2.1
        (dm (bp.2.2.1 t htm)) ⟨k, hf⟩
        (BeamcProofs.CertCheck.BarPlace.carry_ne out faB.2.2.1 (.inr ⟨k, hfB⟩)
          fun k' hk' => by rw [hfB] at hk'; cases hk')
        (by cases p with
            | reg r => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp] at he; exact he, h1, h2⟩
            | ctx off => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp] at he; exact he, h1, h2⟩)
    have heldF : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        ∃ e ∈ stB0.regs.val, e.2 = t := by
      intro t htm hf
      obtain ⟨p, hp⟩ := resHeld t (bp.2.2.1 t htm)
      have hpB := hp.mono (wArena_prefix gB.1)
      have hp2 : Has (wArena arB) st2 p t.val := by
        cases p with
        | reg r => obtain ⟨e, he, h1, h2⟩ := hpB; exact ⟨e, by rw [stAsp]; exact he, h1, h2⟩
        | ctx off => obtain ⟨e, he, h1, h2⟩ := hpB; exact ⟨e, by rw [stAsp]; exact he, h1, h2⟩
      cases p with
      | reg r =>
        obtain ⟨e, he, -, h2⟩ := hp
        exact ⟨e, he, UScalar.eq_of_val_eq h2⟩
      | ctx off => exact absurd hf (noFresh (memNamed off (retF _ t htm hf hp2)) t htm)
    have retT := BeamcProofs.CertCheck.BarOpen.retT_barPin (ps' := ps') (npin := npin) (fz := fzOf ar ar1 ar2 st2 pin.ctx R') (mv := mv)
      (R' := R') (view' := heapView X.arch X.prog σt') (gBA.1.trans gA2.1 |> gB.1.trans |> fun _ => gB.1.trans (gBA.1.trans gA2.1))
      heldF
      (fun x hx => by
        obtain ⟨e, he, -, u, hu, rfl⟩ := hx.of_push hrb hbs
        exact (rv e he u hu).imp fun k hk => prefix_getElem? (pre1.trans (gB.1.trans (gBA.1.trans gA2.1))) hk)
      (fun r t htm hf hr => (retW (.reg r) (retF (.reg r) t htm hf
        (by obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp]; exact he, h1, h2⟩))).resolve_right fun hn =>
        noFresh hn.2 t htm hf)
      noFact
    have known : ∀ E, CutEnvV X eC pin ma Zn npin y psT E →
        ViewFacts X.f Zn' (barPin ps' npin (fzOf ar ar1 ar2 st2 pin.ctx R') stB0 R' mv) ar2 st2 (heapView X.arch X.prog σt') :=
      fun E hE => by
        have hB0 : ViewFacts X.f Zn' (barPin ps' npin (fzOf ar ar1 ar2 st2 pin.ctx R') stB0 R' mv) arB0 stB0 (heapView X.arch X.prog σt') :=
          BeamcProofs.CertCheck.BarOpen.viewFacts_barrier
            (hE.2.known.1.keep preY hterms (fun _ => rfl) (.of_eq (TagsWalk.step_facts ss.1).1)) pre1 run out
            (BeamcProofs.CertCheck.BarTerms.barTerms_at bp
              (fun t htm => (BeamcProofs.CertCheck.BarTerms.termRes_at R gcG ht (.inl hr) t htm).mono preY) resNodes)
            (fun a x h => (M.heap a x h).2) retT ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
            (fun t hmt hm => by
              obtain ⟨ep', w, tag, sz, hep', hmem, known0, hkt0, hmem0⟩ := hm
              have heq_st := barrier_base run out ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
              have hmt' : t ∈ stB0.terms.val := hmt
              have out0 := out
              obtain ⟨vv, T, G, Z, Mv, Pa, hstA, ⟨hl2, hrec⟩, ch, hep0, -, hcar0, g12, hlen, hregOK, hG, -, hZ, -, hro⟩ := out
              have pBA : arB.nodes.val <+: arA.nodes.val := g12.1
              obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
              have hmnw : (ep', w, t) ∈ nw := by
                rw [hstA, hMvEq] at hmem
                rcases List.mem_append.mp hmem with h0 | h1
                · have hle : ep'.val ≤ stB.epoch.val := hMvB (ep', w, t) h0
                  rw [hep'] at hle; omega
                · exact h1
              obtain ⟨_, hne, j, hj1, hj2, he1, he2, hroot⟩ := hnw _ hmnw
              have hrk := hregOK j hj1 hj2
              rcases hrk.2 with ⟨heq, -⟩ | hf
              · exfalso; exact hne (by rw [← he1, ← he2]; exact heq.symm)
              obtain ⟨ht_ge, kf, hkfA⟩ := hf faA.2.2.1
              rw [he2] at hkfA ht_ge
              have hkf2 : arB0.nodes.val[t.val]? = some (.Fresh kf) := prefix_getElem? gA2.1 hkfA
              have hmv_ge : arB.nodes.val.length ≤ t.val := ht_ge
              refine ⟨.inl ⟨kf, hkf2⟩, ?_⟩
              -- Option 1: real post-GC word pin for moved node (RegHolds or mv)
              have hstB0_moved : stB0.moved = Mv := by
                obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
                rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
                obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
                obtain ⟨-, est3, -⟩ := wi
                rw [est', est3, est2, hstA]
              have hstB_ep : stB.epoch = st.epoch := hep0
              have moved_uniq' : ∀ {ep1 ep2 w1 w2 b : U32},
                  ep1.val = stB.epoch.val + 1 → ep2.val = stB.epoch.val + 1 →
                  (ep1, w1, b) ∈ Mv.val → (ep2, w2, b) ∈ Mv.val → w1 = w2 := by
                intro ep1 ep2 w1 w2 b hep1' hep2' hm1 hm2
                have hm1' : (ep1, w1, b) ∈ nw := by
                  rw [hMvEq] at hm1
                  rcases List.mem_append.mp hm1 with h0 | h1
                  · have hle := hMvB _ h0; dsimp only at hle; omega
                  · exact h1
                have hm2' : (ep2, w2, b) ∈ nw := by
                  rw [hMvEq] at hm2
                  rcases List.mem_append.mp hm2 with h0 | h1
                  · have hle := hMvB _ h0; dsimp only at hle; omega
                  · exact h1
                obtain ⟨-, hne1, j1, hj1, hj1', h2B1, h2v1, -⟩ := hnw _ hm1'
                obtain ⟨-, -, j2, hj2, hj2', h2B2, h2v2, -⟩ := hnw _ hm2'
                dsimp only at h2B1 h2v1 h2B2 h2v2
                have hge1 : arB.nodes.val.length ≤ b.val := by
                  rcases (hregOK j1 hj1 hj1').2 with ⟨heq, -⟩ | hf
                  · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
                  · exact h2v1 ▸ (hf faA.2.2.1).1
                have belowB : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
                  fun e0 he0 => (base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1 |>.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
                have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh belowB hl2 faA.2.2.1
                have hr1 : vv.val[j1].1 = stB.regs.val[j1].1 := (hregOK j1 hj1 hj1').1
                have hr2 : vv.val[j2].1 = stB.regs.val[j2].1 := (hregOK j2 hj2 hj2').1
                have hre := fr _ (List.getElem_mem hj1') vv.val[j2] (List.getElem_mem hj2')
                  (by rw [h2v1]; exact hge1) (by rw [h2v1, h2v2])
                have hj12 : j1 = j2 := by
                  have hsr := ((base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1).1
                  have hreg_eq : stB.regs.val[j1].1 = stB.regs.val[j2].1 := by rw [← hr1, ← hr2, hre]
                  by_contra hne_j
                  rcases Nat.lt_or_gt_of_ne hne_j with hlt | hgt
                  · exact absurd hreg_eq (by
                      intro h; have := (List.pairwise_iff_getElem.mp hsr) j1 j2 hj1 hj2 hlt
                      rw [h] at this; exact Nat.lt_irrefl _ this)
                  · exact absurd hreg_eq (by
                      intro h; have := (List.pairwise_iff_getElem.mp hsr) j2 j1 hj2 hj1 hgt
                      rw [h] at this; exact Nat.lt_irrefl _ this)
                subst hj12
                rw [← h2B1, h2B2]
              have hkm := FinishBarrier.known_terms_mem_full hkt0 (w, tag, sz) hmem0
              have hik0 : certcheck_mach.is_known_term ar1 st w = ok true :=
                FinishBarrier.known_terms_is_known hkt0 (w, tag, sz) hmem0
              have hlf0 : (∃ a ep, ar1.nodes.val[w.val]? = some (.Load a ep)) ∨
                  (∃ k, ar1.nodes.val[w.val]? = some (.Fresh k)) :=
                FinishBarrier.known_terms_is_load_or_fresh hkt0 (w, tag, sz) hmem0
              have hok_w : w ∈ st.terms.val ∨
                  (certcheck_mach.is_known_term ar1 st w = ok true ∧
                    ((∃ a ep, ar1.nodes.val[w.val]? = some (.Load a ep)) ∨
                      ∃ k, ar1.nodes.val[w.val]? = some (.Fresh k))) :=
                hkm.2.1.imp id fun _ => ⟨hik0, hlf0⟩
              have hw_lt1 : w.val < ar1.nodes.val.length := by
                rcases hkm.1 with ⟨e, he, rfl⟩ | ⟨cm', hcm', rfl⟩
                · exact lt_of_lt_of_le (ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩) pre1.length_le
                · exact lt_of_lt_of_le (coh.2.1 cm' hcm').2 pre1.length_le
              have hreg_st : RegHolds st stB.regs.val[j].1.val w.val := by
                have hregB_j : RegHolds stB stB.regs.val[j].1.val w.val :=
                  ⟨stB.regs.val[j], List.getElem_mem hj1, rfl, by rw [he1]⟩
                rcases hro (fun _ => ba1) faB.2.2.1 _ _ hregB_j with h | hge
                · exact h
                · omega
              obtain ⟨g, -, gReg, -⟩ := M.move
              have hmemM : (ep', w, t) ∈ Mv.val := by rw [hstA] at hmem; exact hmem
              have hw_lt0 : w.val < ar.nodes.val.length := by
                rcases hkm.1 with ⟨e, he, rfl⟩ | ⟨cm', hcm', rfl⟩
                · exact ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩
                · exact (coh.2.1 cm' hcm').2
              have hrep_w : ∃ x, LaneRepr (heapView X.arch X.prog σt) .Term (R.reg stB.regs.val[j].1.val) x ∧
                  BeamcProofs.CertCheck.FactDefs.ObjFacts st w x := by
                obtain ⟨er, her, her1, her2⟩ := hreg_st
                obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -, cv0, -, -, vw0, -, -, -, evn0, pn0, hP0⟩ := coh
                have held0 : ∀ b ∈ st.terms.val, ∃ x, FullRepr E0.view (ρ0 b.val) x ∧
                    BeamcProofs.CertCheck.FactDefs.ObjFacts st b x := fun b hbt => by
                  have hbtY : b ∈ y.2.1.terms.val := by rwa [← hterms]
                  rcases hP0.2.known.1.2 b hbtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
                  · have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
                    have hlive : E0.live b.val :=
                      cv0 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
                        fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hvl0
                    obtain ⟨t', x, hvn', hr'⟩ := hc0.pv.value b.val hlive hvl0
                    have htEq : t' = .Term :=
                      BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty (by
                        rwa [evn0] at hvn')
                    subst htEq
                    exact ⟨x, hr', nf.val b x hvl0 (by rwa [evn0] at hvn')⟩
                  · have hpw : ρ0 b.val = wv := (pn0 b.val wv (by simp [hnp])).2
                    exact ⟨x, by rw [hpw]; exact hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩
                by_cases hw_mem_T : w ∈ st.terms.val
                · obtain ⟨x, hr', ho'⟩ := held0 w hw_mem_T
                  exact ⟨x, BeamcProofs.Sim.FullRepr.mono vw0
                    (by rw [hc0.hm.regs _ _ ⟨er, her, her1, her2⟩]; exact hr'), ho'⟩
                · have ⟨hnt, hnz⟩ := hkm.2.1.resolve_left hw_mem_T
                  have hobj0 : ∀ x, BeamcProofs.CertCheck.FactDefs.ObjFacts st w x := fun x =>
                    ⟨fun e he hEq => absurd hEq (hnt e he), fun e he hEq => absurd hEq (hnz e he)⟩
                  have hfield : certcheck_mach.is_field ar1 st w = ok true := by
                    rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik0).2 with hwT | hf | hi | hl
                    · exact absurd (by simpa [BeamcProofs.Ssa.deref_val] using hwT) hw_mem_T
                    · exact hf
                    · obtain ⟨_, hk, -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi
                      rcases hlf0 with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                    · unfold certcheck_mach.is_literal at hl
                      obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
                      have hk := BeamcProofs.CertCheck.ArenaOk.get_ok hn
                      cases n with
                      | Literal _ =>
                        rcases hlf0 with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                      | _ => simp at hb
                  obtain ⟨m0, hm0, hw0⟩ := hP0.2.view
                  rw [hP0.2.epoch, hep] at hm0
                  have hfield0 : ∃ a b k, ar.nodes.val[w.val]? = some (.Load a st.epoch) ∧
                      certcheck_mach.base_off ar a = ok (b, k) ∧ k ≠ (-2)#i64 ∧
                      BeamcProofs.CertCheck.Region.TermWord b k 8#u8 st := by
                    obtain ⟨a, b, k, hload1, hbo1, hne, htw⟩ := BeamcProofs.CertCheck.NameField.isField_cases hfield
                    have hload0 : ar.nodes.val[w.val]? = some (.Load a st.epoch) := by
                      have := prefix_getElem? pre1 (List.getElem?_eq_getElem hw_lt0)
                      rw [hload1] at this; exact (List.getElem?_eq_getElem hw_lt0).trans this.symm
                    have hbo0 : certcheck_mach.base_off ar a = ok (b, k) := by
                      have hlt_a : a.val < ar.nodes.val.length := by
                        have hwl : (wArena ar)[w.val]? = some (.Load a st.epoch) :=
                          BeamcProofs.CertCheck.Rebuild.w_plain hload0 (by simp [decodeLeaf])
                        have h := fa.1 w.val _ hwl
                        exact lt_trans (by change a.val < w.val at h; exact h) hw_lt0
                      have ha_eq := prefix_getElem? pre1 (List.getElem?_eq_getElem hlt_a)
                      have get_of_ge : ∀ {x : U32} {nx}, ar.nodes.val[x.val]? = some nx →
                          ssa_sym.sym.Arena.get ar x = ok nx := fun {x nx} hx => by
                        unfold ssa_sym.sym.Arena.get
                        have hlt_x := (List.getElem?_eq_some_iff.mp hx).1
                        have hxv := (List.getElem?_eq_some_iff.mp hx).2
                        have hcast : (lift (UScalar.cast .Usize x) : Result Usize) = ok (UScalar.cast .Usize x) := rfl
                        simp only [hcast, bind_ok]
                        have hval : (UScalar.cast .Usize x).val = x.val :=
                          UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
                        change ar.nodes.index_usize (UScalar.cast .Usize x) = ok nx
                        simp [alloc.vec.Vec.index_usize, hval, hlt_x, hxv]
                      unfold certcheck_mach.base_off at hbo1 ⊢
                      obtain ⟨na, hna1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo1
                      have hna1' := BeamcProofs.CertCheck.ArenaOk.get_ok hna1
                      have hna0' : ar.nodes.val[a.val]? = some na := by
                        rw [ha_eq] at hna1'; exact (List.getElem?_eq_getElem hlt_a).trans hna1'
                      rw [get_of_ge hna0', bind_ok]
                      cases na with
                      | Add x y =>
                        dsimp only at hrest ⊢
                        have hlt_y : y.val < ar.nodes.val.length := by
                          have hwl : (wArena ar)[a.val]? = some (.Add x y) :=
                            BeamcProofs.CertCheck.Rebuild.w_plain hna0' (by simp [decodeLeaf])
                          have h := (fa.1 a.val _ hwl).2
                          exact lt_trans (by change y.val < a.val at h; exact h) hlt_a
                        obtain ⟨ny, hny1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
                        have hny0' : ar.nodes.val[y.val]? = some ny := by
                          have hy := prefix_getElem? pre1 (List.getElem?_eq_getElem hlt_y)
                          have := BeamcProofs.CertCheck.ArenaOk.get_ok hny1
                          rw [hy] at this; exact (List.getElem?_eq_getElem hlt_y).trans this
                        rw [get_of_ge hny0', bind_ok]
                        exact hrest
                      | Sub x y =>
                        dsimp only at hrest ⊢
                        have hlt_y : y.val < ar.nodes.val.length := by
                          have hwl : (wArena ar)[a.val]? = some (.Sub x y) :=
                            BeamcProofs.CertCheck.Rebuild.w_plain hna0' (by simp [decodeLeaf])
                          have h := (fa.1 a.val _ hwl).2
                          exact lt_trans (by change y.val < a.val at h; exact h) hlt_a
                        obtain ⟨ny, hny1, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
                        have hny0' : ar.nodes.val[y.val]? = some ny := by
                          have hy := prefix_getElem? pre1 (List.getElem?_eq_getElem hlt_y)
                          have := BeamcProofs.CertCheck.ArenaOk.get_ok hny1
                          rw [hy] at this; exact (List.getElem?_eq_getElem hlt_y).trans this
                        rw [get_of_ge hny0', bind_ok]
                        exact hrest
                      | _ => exact hrest
                    exact ⟨a, b, k, hload0, hbo0, hne, htw⟩
                  obtain ⟨a, b, k, hload0, hbo0, hne, htw⟩ := hfield0
                  obtain ⟨vb, hrb, hob⟩ := held0 b (by simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem htw.1)
                  have low0 : ∀ a y, E0.view.stable a = some y → a < 2 ^ 64 := fun a y hy => by
                    have h1 := hw0 a y hy
                    unfold BeamcProofs.Sim.Memory.words at h1
                    split at h1
                    · rename_i al; exact al.2
                    · cases h1
                  obtain ⟨yw, x, hyw, hr'⟩ := BeamcProofs.CertCheck.FieldVal.field_word low0 hrb hob htw hne
                  have hw_m := hw0 _ _ hyw
                  unfold BeamcProofs.Sim.Memory.words at hw_m
                  split at hw_m
                  swap
                  · cases hw_m
                  have wl0 : (wArena ar)[w.val]? = some (.Load a st.epoch) := by
                    simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hload0 (by simp [decodeLeaf])
                  have el0 : ρ0 w.val = m0.read64 (ρ0 a.val) := hc0.pv.load _ _ _ m0 wl0 hm0
                  have ea0 : ρ0 a.val = ρ0 b.val + k.bv :=
                    BeamcProofs.CertCheck.MemReadSem.base_off_sound (BeamcProofs.CertCheck.FieldVal.addrVal hc0.pv) hbo0
                  have ey0 : yw.toNat = (m0.read64 (ρ0 a.val)).toNat := by
                    rw [← Option.some.inj hw_m, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat,
                      BitVec.setWidth_eq, ea0]
                  have hr_w : FullRepr E0.view (ρ0 w.val) x := by
                    rw [el0, ← BitVec.setWidth_eq (m0.read64 (ρ0 a.val)), ← BitVec.ofNat_toNat, ← ey0]
                    exact hr'
                  exact ⟨x, BeamcProofs.Sim.FullRepr.mono vw0
                    (by rw [hc0.hm.regs _ _ ⟨er, her, her1, her2⟩]; exact hr_w), hobj0 x⟩
              have hobj_t : ∀ x, BeamcProofs.CertCheck.FactDefs.ObjFacts st w x →
                  BeamcProofs.CertCheck.FactDefs.ObjFacts stB0 t x := by
                intro x ho
                obtain ⟨htg, hsz⟩ := ho
                have hstB0_G : stB0.tags = G :=
                  (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.2.2.1.trans (by rw [hstA])
                have hstB0_Z : stB0.sizes = Z :=
                  (barrier_base run out0 ⟨op', imm', args', ro, es ▸ hk, hcol'⟩).2.2.2.2.2.2.2.1.trans (by rw [hstA])
                refine ⟨?_, ?_⟩
                · intro et htt hteq
                  rw [hstB0_G] at htt
                  rcases hG et htt with ⟨ht_old, -⟩ | ⟨ep1, w1, sz1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hne1⟩
                  · have hlt := nf.tagsIn et (by rw [← (TagsWalk.step_facts stepB).1.1]; exact ht_old)
                    have := pre1.length_le; have := gB.1.length_le; rw [hteq] at hlt; omega
                  · have ew : w1 = w := moved_uniq' hep1 hep' hm1 (by rwa [hteq])
                    subst ew
                    have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, et.2, sz1) hmem1
                    rcases BeamcProofs.CertCheck.HeapZoneOf.fact_of_entry hkm1.2.2.1 with hmax | ⟨e, he, h1, h2⟩
                    · exact absurd hmax hne1
                    · have := htg e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
                      rwa [h2] at this
                · intro ez hsz_t hzeq
                  rw [hstB0_Z] at hsz_t
                  rcases hZ ez hsz_t with ⟨hz_old, -⟩ | ⟨ep1, w1, tag1, hep1, hm1, ⟨kn1, hkt1, hmem1⟩, hgt1⟩
                  · have hlt := nf.sizesIn ez (by rw [← (TagsWalk.step_facts stepB).1.2]; exact hz_old)
                    have := pre1.length_le; have := gB.1.length_le; rw [hzeq] at hlt; omega
                  · have ew : w1 = w := moved_uniq' hep1 hep' hm1 (by rwa [hzeq])
                    subst ew
                    have hkm1 := FinishBarrier.known_terms_mem_full hkt1 (w1, tag1, ez.2) hmem1
                    rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hkm1.2.2.2 with h1 | ⟨e, he, h1, h2⟩
                    · rw [h1] at hgt1; exact absurd hgt1 (by decide)
                    · obtain ⟨es', hes', hlen'⟩ := hsz e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
                      exact ⟨es', hes', by rw [← h2]; exact hlen'⟩
              obtain ⟨x, hrep_x, hobj_w⟩ := hrep_w
              have hrep_g := (gReg stB.regs.val[j].1 hroot).2 x hrep_x
              have hnp_t : ¬ Pend ps' t.val := by
                intro hp
                obtain ⟨e, he, -, u, hu, hux⟩ := hp.of_push hrb hbs
                obtain ⟨k, hk⟩ := rv e he u hu
                rw [hux] at hk
                have := (List.getElem?_eq_some_iff.mp hk).1
                have := pre1.length_le; have := gB.1.length_le
                omega
              have hmv_eq_g : ∀ (r_c : U32), certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r_c) = ok true →
                  RegHolds st r_c.val w.val → R'.reg r_c.val = R'.reg stB.regs.val[j].1.val := by
                intro r_c hrc_root hrc_st
                obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -⟩ := coh
                have hR_eq : R.reg r_c.val = R.reg stB.regs.val[j].1.val := by
                  rw [hc0.hm.regs _ _ hrc_st, hc0.hm.regs _ _ hreg_st]
                rw [(gReg r_c hrc_root).1 (.inr ⟨x, by rw [hR_eq]; exact hrep_x⟩),
                    (gReg stB.regs.val[j].1 hroot).1 (.inr ⟨x, hrep_x⟩), hR_eq]
              refine ⟨_, x, ?_, hrep_g, hobj_t x hobj_w⟩
              unfold barPin
              rw [ite_eq_right hnp_t]
              by_cases hexR : ∃ r', RegHolds stB0 r' t.val
              · rw [dif_pos hexR]
                congr 1
                have hr' := Classical.choose_spec hexR
                obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, hwsLen, hws, -⟩ := run
                rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
                obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
                have hr3 : RegHolds st3 (Classical.choose hexR) t.val := by
                  obtain ⟨e', he', he1', he2'⟩ := hr'
                  exact ⟨e', by rw [est'] at he'; exact he', he1', he2'⟩
                rcases wi.2.2.2.2 _ _ hr3 with ⟨hrA, -⟩ | ⟨j', hj', hlj, hwr, hval⟩
                · obtain ⟨e', he', he1', he2'⟩ := hrA
                  have heV : e' ∈ vv.val := by rw [est2, hstA] at he'; exact he'
                  obtain ⟨j2, hlj2, hje2⟩ := List.mem_iff_getElem.mp heV
                  have hlj2' : j2 < stB.regs.val.length := by rw [← hlen]; exact hlj2
                  have he2_t : vv.val[j2].2 = t := by rw [hje2]; exact UScalar.eq_of_val_eq he2'
                  have belowB : ∀ e0 ∈ stB.regs.val, e0.2.val < arB.nodes.val.length :=
                    fun e0 he0 => (base _ (fun _ => ba1) (pf.1.mono g01)).1 faB.2.2.1 |>.2.1 _ _ ⟨e0, he0, rfl, rfl⟩
                  have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh belowB hl2 faA.2.2.1
                  have hre : vv.val[j2].1 = vv.val[j].1 :=
                    fr _ (List.getElem_mem hlj2) vv.val[j] (List.getElem_mem hj2) (by rw [he2_t]; exact hmv_ge)
                      (by rw [he2_t, he2])
                  have hr1 : vv.val[j].1 = stB.regs.val[j].1 := (hregOK j hj1 hj2).1
                  have he1_r : (Classical.choose hexR) = vv.val[j2].1.val := by rw [← he1', hje2]
                  exact congrArg R'.reg (by rw [he1_r, hre, hr1])
                · rcases hval with ⟨hne, heq⟩ | ⟨-, hge⟩
                  · have hmem_r : ws.val[j'].val ∈ (alloc.vec.Vec.deref res).val := (hws j' hlj (by omega)).2.2 hne
                    have hlt_r : ws.val[j'].val.val < ar1.nodes.val.length := by
                      rcases resNodes _ hmem_r with ⟨k, hk⟩ | ⟨k, hk⟩
                      · exact (List.getElem?_eq_some_iff.mp hk).1
                      · exact (List.getElem?_eq_some_iff.mp hk).1
                    have := gB.1.length_le
                    omega
                  · rcases hge with hge | hovf
                    · have hltA : t.val < arA.nodes.val.length := (List.getElem?_eq_some_iff.mp hkfA).1
                      omega
                    · rw [faB0.2.2.1] at hovf; cases hovf
              · rw [dif_neg hexR]
                have hex_mv : ∃ r : U32,
                    certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true ∧
                    (∃ k, arB0.nodes.val[t.val]? = some (.Fresh k)) ∧
                    (¬ ∃ e ∈ stB0.regs.val, e.2.val = t.val) ∧
                    (∃ ep' w0 b, b.val = t.val ∧ ep'.val = st.epoch.val + 1 ∧ (ep', w0, b) ∈ stB0.moved.val ∧
                      (w0 ∈ st.terms.val ∨
                        (certcheck_mach.is_known_term ar1 st w0 = ok true ∧
                          ((∃ a ep, ar1.nodes.val[w0.val]? = some (.Load a ep)) ∨
                            ∃ k, ar1.nodes.val[w0.val]? = some (.Fresh k)))) ∧
                      RegHolds st r.val w0.val) :=
                  ⟨stB.regs.val[j].1, hroot, ⟨kf, hkf2⟩,
                    fun ⟨e, he, hev⟩ => hexR ⟨e.1.val, e, he, rfl, hev⟩,
                    ep', w, t, rfl, by rw [← hstB_ep]; exact hep', by rw [hstB0_moved]; exact hmemM, hok_w, hreg_st⟩
                dsimp only [mv]
                rw [dif_pos hex_mv]
                congr 1
                obtain ⟨hrc_root, -, -, ep1, w1, b1, hb1, hep1, hm1, -, hrc_st⟩ := Classical.choose_spec hex_mv
                have hb1_eq : b1 = t := UScalar.eq_of_val_eq hb1
                have ew1 : w1 = w := moved_uniq' (by rw [hstB_ep]; exact hep1) hep'
                  (by rw [hstB0_moved] at hm1; rwa [hb1_eq] at hm1) hmemM
                subst ew1
                exact hmv_eq_g (Classical.choose hex_mv) hrc_root hrc_st)
        sorry
    have tab : HomesTab X.abi.csr_slots.val (arB, stB) :=
      BeamcProofs.CertCheck.CsrHomesAt.homesTab_step stepB
        ((BeamcProofs.CertCheck.CsrHomesAt.homesTab_step ss.1
          (BeamcProofs.CertCheck.CsrHomesWalk.homesTab_tgtAt R gcG ht (.inl hr))).keep rfl g01)
    have held : CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 arB stB true := by
      have hg := run.2.1
      rw [es, hk] at hg
      exact BeamcProofs.CertCheck.CsrHomesOk.csrHomesHeld_barrier hg
        hcol' out run.2.2.2.2.2.2.2.2.2.1
    have pn := coh
    obtain ⟨-, -, -, -, E0, ρ0, φ0, -, -, -, -, -, -, -, -, -, -, pn, -⟩ := pn
    have M' : BarMach X σt σt' R R' eC' (CutEnvV X eC pin ma Zn npin y psT) (alloc.vec.Vec.deref ro) stp' ar st st2
        Zn Zn' := by rw [es]; exact M
    have nfB : NodeFacts arB stB (excVn psT ps' npin vn) :=
      nfE.keep (.of_eq (TagsWalk.step_facts stepB).1) preB
    exact BeamcProofs.CertCheck.GcMachBarrier.gcMach_of_barrier (csrW := eC') run out s8
      (BeamcProofs.CertCheck.HomesSp.homesStable_of_inv homB faB.2.2.1) slotTree (by rwa [stAsp] at lk)
      (BeamcProofs.CertCheck.BarTermRoots.termRoots_of_lane laneA)
      (fun E ρ φ _ _ evn j w hw hu htn => by
        obtain ⟨-, x, hx⟩ := htn
        rw [evn] at hx
        exact unbE j w hw hu x hx)
      (bar_mem_noVal run out (BeamcProofs.CertCheck.HomesSp.homesSp_of_inv homB faB.2.2.1)
        ⟨op', imm', args', ro, es ▸ hk, hcol'⟩)
      (by rw [← show st2.epoch = stB0.epoch by rw [stAsp]]
          exact memOpen.trans (congrArg some memR.symm)) resNodes termsRes (fun E ρ φ _ t htm htn => resV t (dm htm) htn.1)
      (BeamcProofs.CertCheck.BarResNew.resOne_of run out faB0.2.2.1 faB (fun t htm h => (resV t (dm htm) h).1) nd)
      (by
        have hfz_eq : fzOf ar ar1 arB0 stB0 pin.ctx R' = fzOf ar ar1 ar2 st2 pin.ctx R' := by
          funext x; dsimp only [BeamcProofs.CertCheck.BarResPin.fzOf]
          by_cases h1 : ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length
          · rw [if_pos h1, if_pos h1]
            have hhas_eq : ∀ p, Has (wArena arB0) stB0 p x ↔ Has (wArena ar2) st2 p x := fun p => by
              cases p with
              | reg r => simp [Has, RegHolds, stAsp]
              | ctx off =>
                constructor
                · rintro ⟨e, he, hco, h2⟩
                  exact ⟨e, by rw [stAsp]; exact he, hco.mono (wArena_prefix gAsp.1), h2⟩
                · rintro ⟨e, he, hco, h2⟩
                  exact ⟨e, by rw [stAsp] at he; exact he, by
                    rcases hco with ⟨hc, ho⟩ | ⟨b, k, c, hb, hk, ha⟩
                    · exact .inl ⟨by
                        have := (List.getElem?_eq_some_iff.mp hc).1
                        sorry, ho⟩
                    · sorry, h2⟩
            have hpeq : (∃ p, Has (wArena arB0) stB0 p x) ↔ (∃ p, Has (wArena ar2) st2 p x) :=
              exists_congr hhas_eq
            by_cases hp : ∃ p, Has (wArena arB0) stB0 p x
            · rw [dif_pos hp, dif_pos (hpeq.mp hp)]
              sorry
            · rw [dif_neg hp, dif_neg (fun h' => hp (hpeq.mpr h'))]
          · rw [if_neg h1, if_neg h1]
        intro E hE p y hm hr k hkB
        rw [ctxE E hE, ← hfz_eq]
        exact BeamcProofs.CertCheck.BarResPin.resFresh_of R R' pin.ctx run out hl valsVal ba faB0.2.2.1 fa1.2.2.2.1 fa1.2.2.1 gB pn p y hm hr k hkB)
      (fun E hE p y hm hr k hkB _ => by
        rw [ctxE E hE]
        have hr2 : Has (wArena arB) st2 p y.val := by
          cases p with
          | reg r => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp]; exact he, h1, h2⟩
          | ctx off => obtain ⟨e, he, h1, h2⟩ := hr; exact ⟨e, by rw [stAsp]; exact he, h1, h2⟩
        exact BarResPin.resPin_of (fz := fzOf ar ar1 ar2 st2 pin.ctx R') bp.1 l1 once fa1.2.2.1 gB vo.2.1
          (fun p x n w hrx hpx hvx hw => by
            rw [cxE p (retOf p x hrx hpx), ← hRR]
            exact BeamcProofs.CertCheck.RetWord.pwRet_place hpc hsg ht hi hte fa2 uq2 ba pf pf2 p x n w (up2 hrx) hpx
              (hvx.mono preY) hw) p y hm hr2 k hkB)
      (BeamcProofs.CertCheck.BarrierSorted.termsHeld_of R bp.2.2.2.1 c1 resNodes bp.2.2.1 gB.1)
      ⟨op', imm', args', ro, es ▸ hk, hcol'⟩
      hMvB nfB.tagsIn nfB.sizesIn nf.sizesPos
      (fun w hwt hregB E ρ φ hcB hE evn _ cvB hpinB => by
        have hwtY : w ∈ y.2.1.terms.val := by rwa [← hterms]
        rcases hE.2.known.1.2 w hwtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
        · have hvl := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? (preY.trans preB) hu)
          have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
          obtain ⟨eB, heB, rfl⟩ := hregB
          have hsn : BeamcProofs.CertCheck.Live.StateNode stB eB.2.val := .inl ⟨eB, heB, rfl⟩
          have hlive : E.live eB.2.val :=
            cvB eB.2.val (.inl (.inl ⟨eB, heB, rfl⟩)) arB ⟨List.prefix_refl _, id⟩ faB.2.2.1 faB.2.2.2.1 faB.1 eB.2.val .refl hvl
          obtain ⟨t', x, hvn', hr'⟩ := hcB.pv.value eB.2.val hlive hvl
          have hvnE := hvn'
          rw [evn] at hvnE
          have hnp : ¬ Pend psT eB.2.val :=
            pf.1 eB.2.val (.inl (.inr (.inr (.inr (.inr ⟨eB.2, hwt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
              fa.2.2.1 fa.2.2.2.1 fa.1 eB.2.val .refl hvl0
          rw [excVn_keep hnp] at hvnE
          have htEq : t' = .Term :=
            BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty hvnE
          subst htEq
          exact ⟨x, hr', nf.val eB.2 x hvl0 hvnE⟩
        · have hpw : ρ w.val = wv := (hpinB w.val wv (by simp [hnp])).2
          rw [hpw]
          exact ⟨x, hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩)
      -- TODO: transport BarSite from (arB0, stB0) to (ar2, st2) across apply_src_projs
      (by sorry)
      (fun ym w hmy => by
        dsimp only [mv] at hmy
        split at hmy
        · rename_i hex
          have hRw : R'.reg (Classical.choose hex).val = w := Option.some.inj hmy
          obtain ⟨hrc_root, -, hnr, ep', w0, b, hby, hep', hmem, hw0T, hrc_st⟩ := Classical.choose_spec hex
          obtain ⟨vv, T, G, Z, Mv, Pa, hstA, ⟨-, hrec⟩, ch, hep0, -, -, -, -, hregOK, -, -, -, -⟩ := out
          have hstB0_moved : stB0.moved = Mv := by
            obtain ⟨-, -, ⟨Tnk, -, hTnk, hne⟩, -, wi, ⟨v1, -, est'⟩, -⟩ := run
            rw [hTnk op' imm' args' ro (es ▸ hk) hcol'] at hne
            obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne
            obtain ⟨-, est3, -⟩ := wi
            rw [est', est3, est2, hstA]
          have hmemA : (ep', w0, b) ∈ stA.moved.val := by rw [hstA, ← hstB0_moved]; exact hmem
          have hepB : ep'.val = stB.epoch.val + 1 := by rw [hep0]; exact hep'
          obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
          have hmnw : (ep', w0, b) ∈ nw := by
            rw [hstA, hMvEq] at hmemA
            rcases List.mem_append.mp hmemA with h0 | h1
            · have hle := hMvB _ h0; dsimp only at hle; omega
            · exact h1
          obtain ⟨_, hne, j, hj1, hj2, he1, he2, _⟩ := hnw _ hmnw
          have hrk := hregOK j hj1 hj2
          have hge : arB.nodes.val.length ≤ b.val := by
            rcases hrk.2 with ⟨heq, -⟩ | hf
            · exact absurd (by rw [← he1, ← he2]; exact heq.symm) hne
            · rw [he2] at hf; exact (hf faA.2.2.1).1
          exact ⟨hby ▸ hge, hnr, ep', w0, b, hby, hepB, hmemA,
            hw0T.imp id (fun ⟨hik, hlf⟩ E ρ φ hcB hE evn vw cvB hpinB => by
              have heldB : ∀ b ∈ st.terms.val, ∃ x, FullRepr E.view (ρ b.val) x ∧
                  BeamcProofs.CertCheck.FactDefs.ObjFacts st b x := fun b hbt => by
                have hbtY : b ∈ y.2.1.terms.val := by rwa [← hterms]
                rcases hE.2.known.1.2 b hbtY with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
                · have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? preY hu)
                  have hvlB := BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? (preY.trans preB) hu)
                  have hlive : E.live b.val :=
                    cvB b.val (.inl (.inr (.inr (.inr (.inr ⟨b, by rw [stepB.2.2.2.2.2.2.2.1]; exact hbt, rfl⟩))))) arB ⟨List.prefix_refl _, id⟩
                      faB.2.2.1 faB.2.2.2.1 faB.1 b.val .refl hvlB
                  obtain ⟨t', x, hvn', hr'⟩ := hcB.pv.value b.val hlive hvlB
                  have hnp_b : ¬ Pend psT b.val :=
                    pf.1 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hbt, rfl⟩))))) ar ⟨List.prefix_refl _, id⟩
                      fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hvl0
                  have hvnE := hvn'
                  rw [evn, excVn_keep hnp_b] at hvnE
                  have htEq : t' = .Term :=
                    BeamcProofs.CertCheck.BranchFactsOf.termLeaf_lane R gcG hA ht hr vo.1 lane hu ty hvnE
                  subst htEq
                  exact ⟨x, hr', nf.val b x hvl0 hvnE⟩
                · have hpw : ρ b.val = wv := (hpinB b.val wv (by simp [hnp])).2
                  exact ⟨x, by rw [hpw]; exact hlr, ho.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩
              rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik).2 with hwT | hf | hi | hl
              · obtain ⟨x, hr', -⟩ := heldB w0 (by simpa [BeamcProofs.Ssa.deref_val] using hwT)
                exact ⟨x, hr'⟩
              · obtain ⟨m0, hm0, hw0⟩ := hE.2.view
                rw [hE.2.epoch, hep] at hm0
                exact BeamcProofs.CertCheck.FieldVal.isField_repr hf
                  (BeamcProofs.CertCheck.Coh.PathVal.of_prefix (wArena_prefix gB.1) hcB.pv) hm0 hw0 heldB
              · obtain ⟨_, hk, -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi
                rcases hlf with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
              · unfold certcheck_mach.is_literal at hl
                obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
                have hk := BeamcProofs.CertCheck.ArenaOk.get_ok hn
                cases n with
                | Literal _ =>
                  rcases hlf with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
                | _ => simp at hb),
            Classical.choose hex, hrc_root, stepB.2.1 _ _ hrc_st, hRw⟩
        · cases hmy)
  · -- the pending results
    intro stp' ws cc arA stA stN v st3 run op1 imm1 args1 roots1 sv hk1 hsv hgb arB stB out x hx
    obtain ⟨stepB, gBA, gA2, -, -, -, -, -, base⟩ := barrier_base run out
      ⟨op', imm', args', ro, (Option.some.inj (run.1.symm.trans hstp)) ▸ hk, hcol'⟩
    have gB : Grows ar1 arB := stepB.1
    have gB2 : Grows arB ar2 := BeamcProofs.CertCheck.LiveWalk.grows_trans gBA (BeamcProofs.CertCheck.LiveWalk.grows_trans gA2 gAsp)
    have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2))
      ⟨gB2.1, gB2.2⟩ fa2
    have g0B : Grows ar arB := BeamcProofs.CertCheck.LiveWalk.grows_trans g01 gB
    obtain ⟨k, hkx⟩ : ∃ k, ar.nodes.val[x]? = some (.Val k) := by
      obtain ⟨e, he, -, u, hu, rfl⟩ := hx.of_push hrb hbs
      exact rv e he u hu
    have hkB := prefix_getElem? g0B.1 hkx
    have cvB : Cov (fun i => ¬ Pend ps' i) arB stB := (base _ (fun _ => ba1) ((pf.1.monoL down).mono g01)).2
    refine ⟨⟨k, hkB⟩, fun h => ?_, fun h => ?_, fun p hp h => ?_⟩
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (cvB x h) faB.2.2.1 faB.2.2.2.1 faB.1 x .refl
        (BeamcProofs.CertCheck.PendFree.val_isValue hkB) hx
    · have hsubT := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts_sub hap
      have hsn2 : BeamcProofs.CertCheck.LiveWalk.StateNodeF st2 x := by
        rcases h with (⟨e, he, rfl⟩ | ⟨e, he, h1 | h2⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | hf
        · exact .inl (.inl ⟨e, by rw [stAsp]; exact he, rfl⟩)
        · exact .inl (.inr (.inl ⟨e, by rw [stAsp]; exact he, .inl h1⟩))
        · exact .inl (.inr (.inl ⟨e, by rw [stAsp]; exact he, .inr h2⟩))
        · exact .inl (.inr (.inr (.inl ⟨e, hsubT.2.1 e he, rfl⟩)))
        · exact .inl (.inr (.inr (.inr (.inl ⟨e, by rw [stAsp]; exact he, rfl⟩))))
        · exact .inl (.inr (.inr (.inr (.inr ⟨t, hsubT.1 t ht, rfl⟩))))
        · exact .inr (by rw [stAsp]; exact hf)
      exact BeamcProofs.CertCheck.PendFree.reachL_here (pf2.1 x hsn2) fa2.2.2.1 fa2.2.2.2.1 fa2.1 x .refl
        (BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? gB2.1 hkB)) hx
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (((pf.2.1 p (hsub p hp)).monoL down).mono g0B) faB.2.2.1
        faB.2.2.2.1 faB.1 x h (BeamcProofs.CertCheck.PendFree.val_isValue hkB) hx

/-- **`BarTgt` at a call of an accepted path, from the machine's half** (BAR-TGT, the checker's half): the call
returns in the places `Ret`. -/
theorem barTgt_places (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma pi ar0 w0 st2.epoch.val = some σt'.m.mem) {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {Ret : Place → Prop}
    (onlyR : OnlyPlaces (wArena ar) Ret stp.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (RR ar0 w0 (i + 1)) = wordAt X (RR ar0 w0 (i + 1)) p)
    (retW : ∀ p, Ret p →
      (∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (wordAt X (RR ar0 w0 (i + 1)) p) v) ∨
      (wordAt X (RR ar0 w0 (i + 1)) p = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW cxE
  obtain ⟨fz, mv, h⟩ := barPrem_walk gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyR cxE retW memNamed resTy coh0.1 pf0 al0 vo coh M
  exact ⟨Zn', fz, mv, h, ⟨M.zones, by sorry⟩⟩

/-- `barTgt_places` at a call that returns in the registers `rets`. -/
theorem barTgt_walk (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → PathCm} {ma : Usize → PathMa} {pw : Usize → PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X eC pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok true)
    {arC : Arena} (pre : arC.nodes.val <+: y.1.nodes.val)
    (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma pi ar0 w0 st2.epoch.val = some σt'.m.mem) {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (pwE : pw pi ar0 w0 = pwOf X RR H ci pi ar0 w0)
    (hRR : RR ar0 w0 (i + 1) =
      Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
    (hH : H (i + 1) = heapView X.arch X.prog σt') {rets : List U32} (onlyR : OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, (∃ v, LaneRepr (heapView X.arch X.prog σt') .Term ((RR ar0 w0 (i + 1)).reg q.val) v) ∨
      ((RR ar0 w0 (i + 1)).reg q.val = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (mach : ∀ Zn npin, ZonesIn X.mabi σt Zn → ∃ Zn', BarMach X σt σt' (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) eC'
      (CutEnvV X eC pin (ma pi ar0 w0) Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn') :
    BarTgt (ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT) X eC eC' pin W ci (cm pi ar0 w0)
      (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' := by
  obtain ⟨_, _, _, coh0, -, -, -, ⟨pf0, al0⟩, -⟩ := hb
  intro Zn vn npin vo coh hz
  rw [pwE] at vo
  obtain ⟨Zn', M⟩ := mach Zn npin hz
  rw [hRR] at retW
  have onlyP : OnlyPlaces (wArena ar) (fun p => ∃ r ∈ rets, p = .reg r) stp.writes.val := by
    intro w hw hne
    obtain ⟨r, hr, hloc⟩ := onlyR w hw hne
    exact ⟨.reg r.val, ⟨r, hr, rfl⟩, by rw [hloc]; rfl⟩
  obtain ⟨fz, mv, h⟩ := barPrem_walk gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyP (fun p hp => by obtain ⟨r, -, rfl⟩ := hp; rfl)
    (fun p hp => by obtain ⟨r, hr, rfl⟩ := hp; exact retW r hr)
    (fun off hp => by obtain ⟨r, -, h⟩ := hp; cases h)
    resTy coh0.1 pf0 al0 vo coh M
  exact ⟨Zn', fz, mv, h, M.zones, by sorry⟩

end BeamcProofs.CertCheck.BarTgtWalk
