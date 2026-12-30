import BeamcProofs.CertCheck.AliveOpen
import BeamcProofs.CertCheck.BarRetReg
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.BarTermRoots
import BeamcProofs.CertCheck.BarZone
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
* `bar_once`: a barrier's step is new to the walk;
* `ret_repr`: what a paired result means after the call;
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
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA) :
    BeamcProofs.CertCheck.Coh.Step (ar1, st) (arB, stB) ∧ Grows arB arA ∧ Grows arA ar2 ∧
      st2.unboxed = stB.unboxed ∧
      st2.mem.val = c.val ++ BeamcProofs.CertCheck.FinishBarrier.memWrites ws.val ∧ st2.terms.val = stA.terms.val ++ terms.val ∧ st2.tags = stA.tags ∧
      st2.sizes = stA.sizes ∧
      ∀ L : Nat → Prop, (ar1.overflow = false → Below (ar1, st)) → Cov L ar1 st →
        (arB.overflow = false → Below (arB, stB)) ∧ Cov L arB stB := by
  obtain ⟨-, -, hst2, hvt, wi, ⟨v1, -, rfl⟩, -, -, -, -, -, mr⟩ := run
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg, est3, -⟩ := wi
  obtain ⟨vv, T, G, Z, Mv, Pa, C, rfl, -, ch, -, -, -, g12, -, -, -, -, -, -, base⟩ := out
  have hu := congrArg certcheck_mach.MState.unboxed est3
  have ht := congrArg certcheck_mach.MState.terms est3
  have hg := congrArg certcheck_mach.MState.tags est3
  have hz := congrArg certcheck_mach.MState.sizes est3
  refine ⟨ch.1, ⟨g12.1, g12.2.1⟩, ⟨fg.1, fg.2.1⟩, hu, mr.mem, ?_, hg, hz, base⟩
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
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, isLo, isHi, v10a, vmv, vps, vsd, vals⟩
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
    peel_bind h
    peel_bind h as b1 with hb1
    obtain rfl := Result.ok_injective (hb1.symm.trans hcol)
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hne, -⟩
    · peel_bind h as l1 with hfl
      peel_bind h
      peel_bind h
      peel_bind h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      exact BeamcProofs.CertCheck.FilterLits.filter_lits_spec hfl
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
  obtain ⟨v, T, G, Z, Mv, Pa, C, -, -, -, -, -, hcar, -⟩ := out
  intro e he
  rcases hcar rfl e he with ⟨⟨-, hsp⟩, -⟩ | ⟨-, -, r, hr, hne, -⟩ | hcx | ⟨-, ⟨-, hsp⟩, -⟩
  · exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal hsp
  · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
    exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal (homes r' e.1 hm)
  · exact hcx.2.2.2.2.2.1
  · exact BeamcProofs.CertCheck.HomesSp.spTerm_noVal hsp

/-- **SLOT-ADDR-NOVAL after a barrier**: an address its writes add is one of a `ctx` x register. -/
theorem bar_mem_noVal {R : Reads} {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar1 ar2 arA arB : Arena}
    {st st2 stA stB stN st3 : certcheck_mach.MState} {step : U32} {results terms : Slice U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec U32} {roots sv : Slice opt_verify.seg.Loc}
    (run : FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA stN v st3)
    (out : BoundaryOut R lits ar1 st roots sv true c true arB stB arA stA)
    (homes : ∀ r a, (r, a) ∈ stB.csr_homes.val → SpTerm (wArena arB) a.val) :
    ∀ e ∈ st2.mem.val, ∀ y w, Reaches (wArena arB) e.1.val y → (wArena arB)[y]? = some w → isValueNode w = false := by
  obtain ⟨stepB, -, -, -, emem, -⟩ := barrier_base run out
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
theorem cPrem_of_parts {K : Nat → Prop} {R R' : Reads} {Zn Zn' : Zones} {hv hv' : BeamcProofs.Sim.HeapView}
    {ma : BeamcProofs.SsaSym.W.Openings} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pin fz : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits} {ar : Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor} {step : U32}
    {ar2 : Arena} {st2 : certcheck_mach.MState} {cur2 : certcheck_mach.Cursor} {P P' : WEnv → Prop}
    {vals res terms : alloc.vec.Vec U32} {ar1 : Arena}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2)
    (h : (∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∧
      (∀ x w, fz x = some w → ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length) ∧
      (∀ stp, seg.steps.val[step.val]? = some stp → ∀ op imm args roots,
        stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok true) ∧
      BeamcProofs.CertCheck.FinishBarrierCollect.BarGcPrem Zn Zn' R R' hv hv' ma (fun x => (pin x).or (fz x)) vn lits
        seg step ar1 st (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st2 P P' ∧
      BeamcProofs.CertCheck.FinishBarrierCollect.BarPendOK K R lits seg step ar1 st (alloc.vec.Vec.deref res)
        (alloc.vec.Vec.deref terms) ar2 st2) :
    CPrem (Zn := Zn) (hv := hv) K R R' Zn' hv' ma vn pin fz lits ar seg st ps cur step ar2 st2 cur2 P P' := by
  intro vals' ar1' res' terms' bp'
  obtain ⟨e1, e2, e3, e4⟩ := barParts_det bp bp'
  subst e1 e2 e3 e4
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
  obtain ⟨_, _, _, _, _, _, _, _, ⟨bar_cont, run⟩, -, preE, -, h0⟩ := tgt_rest R ht hy hs
  have pre0 : y.1.nodes.val <+: arS0.nodes.val :=
    (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans preE
  have back : ∀ {arS : Arena} {Es : Env}, y.1.nodes.val <+: arS.nodes.val → PendVal pw arS psT vn Es →
      PendVal pw y.1 psT vn Es := fun pre pv x hp => by
    obtain ⟨k, hv, h1, h2⟩ := pv x hp
    exact ⟨k, valAt_back pre rvl hp hv, h1, h2⟩
  rcases src arS0 psS0 wS0 hs with ⟨_, _, arS, _, Es, _, -, sy, -, -, -, -, -, -, -, -, pv, -⟩ |
    ⟨_, _, _, _, arS, _, _, _, _, _, _, _, Es, -, -, -, -, -, -, -, -, preS, -, -, -, -, -, -, -, pv, -⟩
  · exact ⟨Es, back (pre0.trans (src_sync_arena hA hs sy h0).2.1) pv⟩
  · exact ⟨Es, back (pre0.trans preS) pv⟩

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
    {ma : BeamcProofs.SsaSym.W.Openings} {Zn Zn' : Zones} {npin npin' pinF : Nat → Option (BitVec 64)}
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
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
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
    (ev : certcheck_mach.Ev) (b : Bool) :
    BarSite Zn Zn' R R' (heapView X.arch X.prog σt) (heapView X.arch X.prog σt') pinF vn ro (alloc.vec.Vec.deref sv)
      (alloc.vec.Vec.deref res) arB stB st2 eC' (CutEnvV X eC pin ma Zn npin y psT)
      (CutEnvV X eC' pin ma Zn' npin' (ar2, st2, cur2, ev, b) ps') := by
  have dm : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref res).val → t ∈ res.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  have dt : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref terms).val → t ∈ terms.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  obtain ⟨stepB, -, -, -, -, eterms, etags, esizes, -⟩ := barrier_base run out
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
  refine ⟨g, heapView X.arch X.prog σt', rfl,
    AliveOpen.cutEnvV_barrier hE hte hcol bp run out no2 s8 slotTree hc nt valsVal resHeld hep preY
      g2 al (BeamcProofs.Sim.HeapView.Le.refl _) off memOpen sees (known E hE),
    gi, fun r hr => ⟨(reg r hr).1, (gr r hr).2⟩,
    fun ad w hm => ⟨(slot ad w hm).1, (gs arB stB E ρ φ preB faB hc hE ad w hm).2⟩, fun w v h hr => BeamcProofs.CertCheck.SegprodGcSite.FullRepr.imm h hr,
    BeamcProofs.CertCheck.BarZone.zone_of_heapZone run out nf.tagsIn (fun t ht => newT t (dt ht))
      (fun t ht hn => resV t (dm ht) hn.1) hz, ?_⟩
  intro p t ht hp k hk
  rw [show E.ctx = pin.ctx from hE.1.1.2.2]
  exact resPend p t (dm ht) hp k hk

/-! ## The event -/

/-- **A barrier's step is new to the walk** (BAR-STEP-ONCE), and the results the pairing gives it are distinct. -/
theorem bar_once (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (ct : PathTrace X pi ci tr) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {ar : Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    {arC : Arena} (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true)
    (noY : y.1.overflow = false) {vals : alloc.vec.Vec U32}
    (vals0 : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals) :
    (∀ b ∈ psT.bars.val, b.step ≠ step) ∧ vals.val.Nodup := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, al, -, -, hpr, -, hsm, -, hw⟩ := ht
  obtain ⟨_, _, crun⟩ := ct
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa [BeamcProofs.Ssa.deref_val] using crun
  have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
    (walkRun_grow R gcG (barGrows gcG) hw (.inl hr)) noY
  exact ⟨BeamcProofs.CertCheck.BarStepOnce.barStep_once
      (BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment chk) (WalkRun.iter hw hi) rfl c0 rfl,
    BeamcProofs.CertCheck.BarResNew.vals_nodup hw hpr no4 vals0⟩

/-- **What a paired result means after the call** (BAR-RES-REPR), at the prophecy the run's (`pwOf`): the value the
register it is in represents, or at a call that raised the raw word (`excVn`). -/
theorem ret_repr {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar1 ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar) (fa1 : Facts ar1) (fa2 : Facts ar2)
    (uq2 : ValUniq ar2) (preY : y.1.nodes.val <+: ar.nodes.val)
    {hv' : BeamcProofs.Sim.HeapView} {R' : Reads} {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (hRR : RR ar0 w0 (i + 1) = R') (hH : H (i + 1) = hv')
    {stp : opt_verify.seg.SymStep} {rets : List U32} (onlyR : OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, (∃ v, LaneRepr hv' .Term (R'.reg q.val) v) ∨
      (R'.reg q.val = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)} {Es : Env}
    (pv : PendVal (pwOf X RR H ci pi ar0 w0) ar psT vn Es)
    (pp : PendPinned (pwOf X RR H ci pi ar0 w0).word y.1 psT npin) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) (pf2 : PendFree ps' ps'.lits (ar2, st2))
    {vals res terms : alloc.vec.Vec U32} (vals0 : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val) (once : ∀ b ∈ psT.bars.val, b.step ≠ step)
    {ws : alloc.vec.Vec SegWrite} {cc : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA stN st3 : certcheck_mach.MState} {v : alloc.vec.Vec U32} (R : Reads)
    (run : FinishRun X.segs.val[ci.val] ar1 st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st2 stp
      ws cc arA stA stN v st3)
    {bar : certcheck_mach.path_check.Bar} (hbar : ps'.bars.val[psT.bars.val.length]? = some bar)
    (hbr : bar.results = res) :
    ∀ e ∈ st2.regs.val, e.2 ∈ res.val → (∃ k, ar1.nodes.val[e.2.val]? = some (.Val k)) →
      ∃ t x, excVn psT ps' npin vn e.2.val = some (t, x) ∧ LaneRepr hv' t (R'.reg e.1.val) x := by
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have pre1 : ar.nodes.val <+: ar1.nodes.val := l1.1
  intro e he hm ⟨k, hkB⟩
  rcases l1.2.2.2 e.2 hm with hin | hnew
  · have hp : Pend psT e.2.val := by
      rcases vals0 with h0 | ⟨e', he', hes, rfl⟩
      · rw [h0] at hin; cases hin
      · exact ⟨e', he', fun b hb hbs => once b hb (hbs.trans hes), e.2, hin, rfl⟩
    have hrx : RegHolds st2 e.1.val e.2.val := ⟨e, he, rfl, rfl⟩
    obtain ⟨n, hvx, -, hvn⟩ := pv e.2.val hp
    have hold : ¬ RegHolds st e.1.val e.2.val := fun h =>
      BeamcProofs.CertCheck.RetWord.not_pend_of_reg pf fa h hvx hp
    have hlu : e.2.val < ar.nodes.val.length := by
      obtain ⟨m, hm1, -⟩ := hvx
      exact (List.getElem?_eq_some_iff.mp hm1).1
    obtain ⟨q, hq, hqe⟩ := BeamcProofs.CertCheck.BarRetReg.result_ret R run onlyR fa2.2.2.1 ba1
      fa1.2.2.2.1 hold (lt_of_lt_of_le hlu pre1.length_le) hrx
    have hqe : q.val = e.1.val := by first | exact hqe | exact hqe.symm
    have hmb : e.2 ∈ bar.results.val := by rw [hbr]; exact hm
    have hty : X.f.val_types.val[n]? = some .Term := by
      obtain ⟨m, hm1, hm2⟩ := hvx
      rw [← hm2]
      exact resTy bar hbar e.2 hmb m hm1
    have bat := BeamcProofs.CertCheck.RetWord.barAt_of (p := .reg e.1.val) hpc hsg ht hi hte fa2 uq2 ba pf pf2 hp
      hvx hrx
    rcases retW q hq with ⟨x, hx⟩ | ⟨hnv, -⟩
    · rw [hqe] at hx
      have rep : LaneRepr (H (i + 1)) .Term ((RR ar0 w0 (i + 1)).reg e.1.val) x := by
        rw [hH, hRR]
        exact hx
      rw [BeamcProofs.CertCheck.RetWord.pwOf_val bat hrx hty rep] at hvn
      have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr rep).1
      exact ⟨_, x, excVn_some hvn, by rw [hl]; exact hx⟩
    · -- the call raised: no value, and the leaf means the raw word
      have hno : (pwOf X RR H ci pi ar0 w0).val n = none := by
        unfold Rets.val
        rw [BeamcProofs.CertCheck.RetWord.pwOf_eq bat hrx]
        show BeamcProofs.CertCheck.RetWord.retVal X.f (H (i + 1)) ((RR ar0 w0 (i + 1)).reg e.1.val) n = none
        unfold BeamcProofs.CertCheck.RetWord.retVal
        rw [dif_neg]
        rintro ⟨v, t, ht1, hr1⟩
        obtain rfl : t = .Term := Option.some.inj (ht1.symm.trans hty)
        rw [hRR, ← hqe, hnv] at hr1
        exact BeamcProofs.Sim.FullRepr.not_theNonValue hr1
      rw [hno] at hvn
      obtain ⟨n', w, hv', hw, hnp⟩ := pp e.2.val hp
      have hw' := BeamcProofs.CertCheck.RetWord.pwRet_of (R := RR) (H := H) hpc hsg ht hi hte fa2 uq2 ba pf pf2
        e.1.val e.2.val n' w hrx hp (hv'.mono preY) hw
      have ew : w = BeamcProofs.Sim.MachEv.theNonValue := by rw [← hw', hRR, ← hqe, hnv]
      rw [ew] at hnp
      refine ⟨.I64, .i64 (Int64.ofInt BeamcProofs.Sim.MachEv.theNonValue.toInt), ?_, ?_⟩
      · unfold excVn
        rw [if_pos ⟨hp, ⟨bar, hbar, e.2, hmb, rfl⟩, hvn, hnp⟩, hnp]
        rfl
      · rw [← hqe, hnv]
        rfl
  · obtain ⟨lo, hi1⟩ := hnew fa1.2.2.1
    obtain ⟨n, hn⟩ := l1.2.2.1 fa1.2.2.1 _ _ lo (List.getElem?_eq_getElem hi1)
    rw [List.getElem?_eq_getElem hi1, hn] at hkB
    cases hkB

set_option maxHeartbeats 3000000 in
/-- **`CPrem` at a call of an accepted path**, from the machine's half: `R`, `R'` the reads before and after, the
prophecy the run's (`pwOf`), which has the state after at the next walk index (`hRR`, `hH`). `Ret`: the places the call
returns in; a `ctx` word among them only where the path names every result (`memNamed`). -/
theorem barPrem_walk (gcG : GcGrows) {X : CutCtx World} {eC eC' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {ma : BeamcProofs.SsaSym.W.Openings} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {σs : State World}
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
    (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt')) {R R' : Reads} (memR : R'.mem = σt'.m.mem)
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
    ∃ fz, CPrem (Zn := Zn) (hv := heapView X.arch X.prog σt) (Pend ps') R R' Zn' (heapView X.arch X.prog σt') ma
      (excVn psT ps' npin vn) npin fz ps'.lits ar X.segs.val[ci.val] st psT cur step ar2 st2 cur2
      (CutEnvV X eC pin ma Zn npin y psT) (CutEnvV X eC' pin ma Zn' (barPin ps' npin fz st2 R')
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') := by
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
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, al, hsr, _, _, _, hsm, _, hw⟩ := ht
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    rw [BeamcProofs.CertCheck.RegsIn.unboxed_run R hw (.inl hr),
      show stM.unboxed = st0.unboxed by unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]]
    exact BeamcProofs.CertCheck.StartUnboxed.startRun_unboxed hsr
  -- the event's parts
  obtain ⟨vals, ar1, res, terms, bp, hbars⟩ := barrier_bar hte
  have valsVal := BeamcProofs.CertCheck.ResVal.valsVal_of bp.1 rv
  have hbar : ps'.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hbars, List.getElem?_append_right le_rfl]; simp
  have noFresh : ResNamed ar psT ps' step → ∀ t ∈ (alloc.vec.Vec.deref terms).val,
      ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := fun h =>
    terms_named bp valsVal (h.imp_left fun hb => hb _ hbar)
  have nfE : NodeFacts ar st (excVn psT ps' npin vn) :=
    ⟨nf.tagsIn, nf.sizesIn, fun t v h1 h2 => nf.val t v h1 (excVn_term h2)⟩
  have l1 := bp.2.1
  obtain ⟨g1, fa1, nn1, termsRes, hfz, resNodes⟩ := EventBarrier.barParts_grow gcG.2 bp fa2 valsVal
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
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, al, -, -, hpr, -, hsm, -, hw⟩ := ht
    obtain ⟨_, _, crun⟩ := ct
    have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun
      simpa [BeamcProofs.Ssa.deref_val] using crun
    have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
      (walkRun_grow R gcG (barGrows gcG) hw (.inl hr)) fy.2.2.1
    exact ⟨BeamcProofs.CertCheck.BarStepOnce.barStep_once
        (BeamcProofs.CertCheck.BarStepOnce.segFwd_of_check_segment chk) (WalkRun.iter hw hi) rfl c0 rfl,
      BeamcProofs.CertCheck.BarResNew.vals_nodup hw hpr no4 bp.1⟩
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) pre1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf pre1.length_le⟩
  have hom1 : HomesInv arH (ar1, st) := ⟨hom.1, BeamcProofs.CertCheck.LiveWalk.grows_trans hom.2 g01⟩
  have hP : BeamcProofs.CertCheck.Walk.FrameStable (CutEnvV X eC pin ma Zn npin y psT) :=
    BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _
  have c1 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R coh g1 fa1 nn1 (fzOf ar ar1 ar2 st2 pin.ctx R') hfz
  have pfd : PendFree psT ps'.lits (ar, st) := ⟨pf.1, fun p hp => pf.2 p (hsub p hp)⟩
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
  refine ⟨fzOf ar ar1 ar2 st2 pin.ctx R', cPrem_of_parts bp ⟨valsVal, fzNew_of _ _ _ _ _ _,
    colS, ?_, ?_⟩⟩
  · -- the collection
    intro stp' ws cc arA stA stN v st3 run op1 imm1 args1 roots1 sv hk1 hsv hgb
    have es : stp' = stp := Option.some.inj (run.1.symm.trans hstp)
    have er : roots1 = ro := by
      rw [es, hk] at hk1
      simp only [opt_verify.seg.StepKind.Barrier.injEq] at hk1
      exact hk1.2.2.2.symm
    rw [er]
    refine ⟨s8, BeamcProofs.CertCheck.HomesSp.homesStable_of_inv hom1 fa1.2.2.1, fun arB stB out => ?_⟩
    obtain ⟨stepB, gBA, gA2, eub, -, -, -, -, base⟩ := barrier_base run out
    have gB : Grows ar1 arB := stepB.1
    have gB2 : Grows arB ar2 := BeamcProofs.CertCheck.LiveWalk.grows_trans gBA gA2
    have faA : Facts arA := BeamcProofs.CertCheck.Walk.facts_back' (a := (arA, stA)) (b := (ar2, st2))
      ⟨gA2.1, gA2.2⟩ fa2
    have faB : Facts arB := BeamcProofs.CertCheck.Walk.facts_back' (a := (arB, stB)) (b := (ar2, st2))
      ⟨gB2.1, gB2.2⟩ fa2
    have homB : HomesInv arH (arB, stB) := BeamcProofs.CertCheck.HomesSp.homesInv_step stepB hom1
    have preB : ar.nodes.val <+: arB.nodes.val := pre1.trans gB.1
    have slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val →
        MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false := fun ad w hm =>
      (BeamcProofs.CertCheck.GcTgtWalk.barRoots_tree faB.1 (pre.trans (preY.trans preB)) chk hstp hk ad w hm).2
    have resV := BeamcProofs.CertCheck.BarResNew.resNew_val pfd (fun _ => ba) bp.1 l1 once base gB faB
    have lk : LitsKept (wArena arB) st2.epoch.val (ubS stB) ps'.lits := by
      have h := BeamcProofs.CertCheck.FilterLits.LitsKeptS.down (wArena_prefix gB2.1) fa2.1
        (fun p hp => by
          have h1 := coh.2.2.2.1 p (hsub p hp)
          have h2 := preB.length_le
          simpa [wArena] using lt_of_lt_of_le h1 h2) (bar_lits_kept hte hcol)
      have e : ubS st2 = ubS stB := by simp only [ubS, eub]
      rw [e] at h
      exact h.sound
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
        (nnY2.left (wArena_prefix gA2.1)) faA.2.2.1 sameT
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
      exact BeamcProofs.CertCheck.BarRetReg.result_place R run onlyB fa2 ba1 fa1.2.2.2.1
        (fun r h => BeamcProofs.CertCheck.RetWord.not_pend_of_reg pf fa h ⟨n, hn, rfl⟩ hp) (pf.1.mono g01)
        (fun h => h hp) (prefix_getElem? pre1 hn) hr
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
    -- a place that holds a new term result is one the call returns in, and no `ctx` word
    have retF : ∀ p, ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        Has (wArena arB) st2 p t.val → Ret p := by
      rintro p t htm ⟨k, hf⟩ hr
      have hfB : (wArena arB)[t.val]? = some (.Fresh k) :=
        BeamcProofs.CertCheck.SegStep.wArena_plain (prefix_getElem? gB.1 hf) (by simp [decodeLeaf])
      exact BeamcProofs.CertCheck.BarRetReg.newResult_place R run onlyB l1 valsVal ba fa2.2.2.1 fa1.2.2.1 fa1.2.2.2.1
        (dm (bp.2.2.1 t htm)) ⟨k, hf⟩
        (BeamcProofs.CertCheck.BarPlace.carry_ne out faB.2.2.1
          (BeamcProofs.CertCheck.WalkGcStep.no_back (by
            obtain ⟨-, -, -, -, ⟨fgA, -⟩, -⟩ := run
            exact fgA.2.1) fa2.2.2.1)
          (by have := (List.getElem?_eq_some_iff.mp hfB).1; simpa [wArena] using this)
          (.inr ⟨k, hfB⟩)
          fun k' hk' => by rw [hfB] at hk'; cases hk') hr
    have heldF : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
        ∃ e ∈ st2.regs.val, e.2 = t := by
      intro t htm hf
      obtain ⟨p, hp⟩ := resHeld t (bp.2.2.1 t htm)
      have hpB := hp.mono (wArena_prefix gB.1)
      cases p with
      | reg r =>
        obtain ⟨e, he, -, h2⟩ := hp
        exact ⟨e, he, UScalar.eq_of_val_eq h2⟩
      | ctx off => exact absurd hf (noFresh (memNamed off (retF _ t htm hf hpB)) t htm)
    have retT := BeamcProofs.CertCheck.BarOpen.retT_barPin (ps' := ps') (npin := npin) (fz := fzOf ar ar1 ar2 st2 pin.ctx R')
      (R' := R') (view' := heapView X.arch X.prog σt') (gB.1.trans gB2.1)
      heldF
      (fun x hx => by
        obtain ⟨e, he, -, u, hu, rfl⟩ := hx.of_push hrb hbs
        exact (rv e he u hu).imp fun k hk => prefix_getElem? pre2 hk)
      (fun r t htm hf hr => (retW (.reg r) (retF (.reg r) t htm hf hr)).resolve_right fun hn =>
        noFresh hn.2 t htm hf)
      nf (BeamcProofs.CertCheck.TagsWalk.tgt_event_facts R hte) tnew
    have known : ∀ E, CutEnvV X eC pin ma Zn npin y psT E →
        ViewFacts X.f Zn' (barPin ps' npin (fzOf ar ar1 ar2 st2 pin.ctx R') st2 R') ar2 st2 (heapView X.arch X.prog σt') :=
      fun E hE => BeamcProofs.CertCheck.BarOpen.viewFacts_barrier
        (hE.2.known.1.keep preY hterms (fun _ => rfl) (.of_eq (TagsWalk.step_facts ss.1).1)) pre1 run out
        (BeamcProofs.CertCheck.BarTerms.barTerms_at bp
          (fun t htm => (BeamcProofs.CertCheck.BarTerms.termRes_at R gcG ht (.inl hr) t htm).mono preY) resNodes)
        (fun a x h => (M.heap a x h).2) retT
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
    exact BeamcProofs.CertCheck.GcMachBarrier.gcMach_of_barrier (csrW := eC') run out s8
      (BeamcProofs.CertCheck.HomesSp.homesStable_of_inv homB faB.2.2.1) slotTree lk
      (BeamcProofs.CertCheck.BarTermRoots.termRoots_of_lane laneA)
      (fun E ρ φ _ _ evn j w hw hu htn => by
        obtain ⟨-, x, hx⟩ := htn
        rw [evn] at hx
        exact unbE j w hw hu x hx)
      (bar_mem_noVal run out (BeamcProofs.CertCheck.HomesSp.homesSp_of_inv homB faB.2.2.1))
      ⟨memOpen.1.trans (congrArg some memR.symm), memOpen.2⟩ resNodes termsRes
        (fun E ρ φ _ t htm htn => resV t (dm htm) htn.1)
      (BeamcProofs.CertCheck.BarResNew.resOne_of run out fa2.2.2.1 faB (fun t htm h => (resV t (dm htm) h).1) nd)
      (fun E hE => by
        rw [ctxE E hE]
        exact BeamcProofs.CertCheck.BarResPin.resFresh_of R R' pin.ctx run out hl valsVal ba fa2.2.2.1 fa1.2.2.2.1
          fa1.2.2.1 gB pn)
      (fun E hE p y hm hr k hkB _ => by
        rw [ctxE E hE]
        exact BarResPin.resPin_of (fz := fzOf ar ar1 ar2 st2 pin.ctx R') bp.1 l1 once fa1.2.2.1 gB vo.2.1
          (fun p x n w hrx hpx hvx hw => by
            rw [cxE p (retOf p x hrx hpx), ← hRR]
            exact BeamcProofs.CertCheck.RetWord.pwRet_place hpc hsg ht hi hte fa2 uq2 ba pf pf2 p x n w (up2 hrx) hpx
              (hvx.mono preY) hw) p y hm hr k hkB)
      (BeamcProofs.CertCheck.BarrierSorted.termsHeld_of R bp.2.2.2.1 c1 resNodes bp.2.2.1 gB.1)
      (barSite_of hte hcol bp run out hsv pre2 preB faA faB fa2.2.2.1 s8 slotTree unbE valsVal
        (fun t htm => (resHeld t (md htm)).imp fun _ h => h.mono (wArena_prefix gB.1)) hep preY al0 off memOpen sees known laneA (fun t htm h => (resV t htm h).1)
        (fun t htm => dm (bp.2.2.1 t (mt htm)))
        (fun t htm => (termsRes t (mt htm)).elim (fun h => .inr (tnew t (mt htm) h)) .inl) nfE retP tab held M' _ _)
  · -- the pending results
    intro stp' ws cc arA stA stN v st3 run op1 imm1 args1 roots1 sv hk1 hsv hgb arB stB out x hx
    obtain ⟨stepB, gBA, gA2, -, -, -, -, -, base⟩ := barrier_base run out
    have gB : Grows ar1 arB := stepB.1
    have gB2 : Grows arB ar2 := BeamcProofs.CertCheck.LiveWalk.grows_trans gBA gA2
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
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (pf2.1 x h) fa2.2.2.1 fa2.2.2.2.1 fa2.1 x .refl
        (BeamcProofs.CertCheck.PendFree.val_isValue (prefix_getElem? gB2.1 hkB)) hx
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (((pf.2 p (hsub p hp)).monoL down).mono g0B) faB.2.2.1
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
    (memOpen : (ma pi ar0 w0).Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    {RR : Arena → U64 → Nat → Reads}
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
  obtain ⟨fz, h⟩ := barPrem_walk gcG hA ct hlt ht hpc hsg hi hte fa2 uq2 sia2 hstp hk hcol' pre chk s8 off sees memOpen
    (BeamcProofs.CertCheck.SlotRun.seen_mem X W ci σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    hRR hH onlyR cxE retW memNamed resTy coh0.1 pf0 al0 vo coh M
  have hnnc : ¬ BeamcProofs.CertCheck.MovedWords.isNcBar ps' st2.epoch.val := by
    rintro ⟨_, b, hb, hbe, hbf⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwr⟩ := ht
    have hblt := walkRun_bars_lt (Reads.ofState σt.m) (fun _ h0 => by cases h0) hwr
      (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
    have hss := BeamcProofs.CertCheck.CallMove.stop_sstep (Reads.ofState (seen X W ci σt y).m) hi
    have hep : st.epoch = y.2.1.epoch := hss.1.2.2.2.2.1
    have hcol : certcheck_mach.barrier_collects op = ok true := by
      rw [← BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk]
      exact hcol'
    have hbars_eq : ∃ bar, bar.epoch = st.epoch ∧ bar.op = op ∧ ps'.bars.val = psT.bars.val ++ [bar] := by
      cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte with
      | same _ hnb _ _ => exact absurd rfl (hnb _ _ _ _)
      | lit _ _ _ _ hnb _ _ _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
      | barrier _ _ _ _ _ _ _ _ hbars _ _ _ =>
        exact ⟨_, rfl, rfl, hbars⟩
    obtain ⟨bar, hbep, hbop, hbars⟩ := hbars_eq
    rw [hbars] at hb
    rcases List.mem_append.mp hb with h1 | h2
    · have hlt' := hblt b h1
      have hsucc : st2.epoch.val = st.epoch.val + 1 := by
        obtain ⟨vals, ar1, res, terms, bp⟩ := BeamcProofs.CertCheck.EventBarrier.barParts_of hte
        exact BeamcProofs.CertCheck.WalkEpoch.finishBarrier_epoch (Reads.ofState σt.m) bp.2.2.2.1
      rw [hsucc, hep] at hbe
      omega
    · simp only [List.mem_singleton] at h2; subst h2
      rw [hbop, hcol] at hbf
      exact Bool.noConfusion (Result.ok_injective hbf)
  exact ⟨Zn', fz, .inl ⟨h, hnnc⟩, M.zones⟩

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
    (memOpen : (ma pi ar0 w0).Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt'))
    {RR : Arena → U64 → Nat → Reads}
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
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' :=
  barTgt_places gcG hA ct hlt ht hpc hsg hb hi hte fa2 uq2 sia2 hstp hk hcol' pre chk s8 off sees memOpen pwE hRR hH
    (onlyR.places _) (by rintro _ ⟨q, -, rfl⟩; rfl) (by rintro _ ⟨q, hq, rfl⟩; exact retW q hq)
    (by rintro off ⟨q, -, h⟩; cases h) resTy mach

end BeamcProofs.CertCheck.BarTgtWalk
