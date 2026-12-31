import BeamcProofs.CertCheck.AliveOpen
import BeamcProofs.CertCheck.BarNcState
import BeamcProofs.CertCheck.ClobEff
import BeamcProofs.CertCheck.CmpOperands
import BeamcProofs.CertCheck.FieldVal
import BeamcProofs.CertCheck.FinishBarrier
import BeamcProofs.CertCheck.GcTgtWalk
import BeamcProofs.CertCheck.PendBarrier
import BeamcProofs.CertCheck.SegprodGcSiteDispatch
import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.CallHomes

/-!
# GC-TGT: the machine's half at an inline collection point (LV; x86-64)

`GcTgtWalk.gcTgt_walk` asks (`mach`) for the site of the collection at each valuation. Here it is
given at the producer's inline calls, from the row the machine's step satisfies (`RowSat`) at the call's op:

* `site_callRt`: `CallRt Yield | GcAlloc`, a collecting row (`segSound_gc_callRt`);
* `site_grow`: `GrowStack`, a row that moves nothing (`gcSite_keep`).

Both keep the entry words where the CSRs' homes hold them: after the step they are those at the homes (`homeCsr`).
`GcAt` is what the two share: the walk at its event, the function's static facts, the machine after the step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.GcTgtRun

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AliveCollect (UnbLane)
open BeamcProofs.CertCheck.ApplyGc (ubS)
open BeamcProofs.CertCheck.ApplyGcSpec (GcOut)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.Coh (Coh wArena_prefix)
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab homesAt_of_tab homesTab_gc)
open BeamcProofs.CertCheck.CsrSiteMach (HomesAt SavedOk homesAt_nosave)
open BeamcProofs.CertCheck.CutFrame (heapView_literal)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.CertCheck.FactDefs (FactsKept NodeFacts)
open BeamcProofs.CertCheck.GcMachProd (GcLive GcLiveAt GcSite)
open BeamcProofs.CertCheck.GcTgtWalk (gcOut_mid gcRoots_ok gcRoots_tree)
open BeamcProofs.CertCheck.HeapZoneOf (TermLane)
open BeamcProofs.CertCheck.RegFile (Sorted)
open BeamcProofs.CertCheck.SegprodGcInline (GcSym)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (AliveIn Facts facts_back')
open BeamcProofs.CertCheck.WalkGcStep (HeapPrem Slots8)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn zonesIn_collect_row)
open BeamcProofs.RouteB.Checker.AheadStay (kind_cases)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.EventTgt (rt_step)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.E2.CsrSlots (slotsSpec)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch)

variable {World : Type}

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## The producer's call -/

/-- **A `Yield` or `GcAlloc` the producer accepts has a safepoint row.** -/
theorem callRt_row {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : Arena} {sym : beamc_core.mach.RtSym}
    {safepoint : U32} {pos start : Usize} {sp sp' : I64} {on on' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op} (hs : GcSym sym)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym safepoint) pos sp start on first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) : safepoint ≠ opt_verify.seg.NONE := by
  intro e
  unfold mach_verify.segprod.one_op at h
  cases sym <;> simp only [GcSym] at hs <;> simp only at h
  all_goals
    split at h
    · simp at h
    · rename_i hne
      exact hne e

/-- A step kind that is a collection's up to a branch's arms is that collection. -/
theorem skel_gc {k : opt_verify.seg.StepKind} {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (h : skel k = skel (.Gc sp ro ke rm)) : k = .Gc sp ro ke rm := by
  cases k <;> first | exact h | cases h

section Producer
variable {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
  {c : Call W.mf W.sigs W.atoms}

/-- **At an inline collection point's call the collection step is the one the call handed back.** -/
theorem handed (S : StepTo W ci s y y' a c) (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (ne : NoErr (W.C ci)) {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc} (hk : a.kind = .Gc sp ro ke rm)
    (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ ∃ n, c.op = .GrowStack n) :
    (∃ ws, c.r = .Ok (.Step (.Gc sp ro ke rm) ws)) ∧ LastOf c y.2.2.1.step.val := by
  have notF : ∀ f n, c.op ≠ .CallFunc f n := by
    intro f n h
    rcases ops with ⟨_, _, e, -⟩ | ⟨_, e⟩ <;> cases h.symm.trans e
  have ops' : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n := ops.imp_right .inl
  rcases rt_step S I ne ops' with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
  swap
  · -- a tail resolver pushes no collection
    obtain ⟨-, -, -, a', ha', h⟩ := tail_steps I S.call (c := c) ⟨hr, ho⟩
    rw [S.at_] at ha'
    cases ha'
    rcases h with ⟨-, _, _, _, _, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases hk.symm.trans h
  have l := lastOf_callee S I hr (ops'.imp_left fun ⟨sym, k, h, _⟩ => ⟨sym, k, h⟩) fun f n _ h =>
    absurd h (notF f n)
  refine ⟨⟨ws, ?_⟩, l⟩
  have hj := l.2 ⟨kind, ws, hr⟩
  rcases kind_cases S I with ⟨k1, ws1, h1, h2⟩ | ⟨b, -, hb, -⟩
  · rw [hr] at h1
    cases h1
    rw [hk] at h2
    rw [hr, skel_gc h2]
  · have := (List.getElem?_eq_some_iff.mp hb).1
    omega

end Producer

/-! ## The collection's states -/

/-- The walk's collection is an accepted `apply_gc`, and its event names the step. -/
theorem applyGc_at {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState} {ar : Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {k : U32}
    (hi : Iter s choices y (ar, st, cur, .Gc k, false)) {a : opt_verify.seg.SymStep}
    (ha : s.steps.val[y.2.2.1.step.val]? = some a) {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Gc sp ro ke rm) :
    certcheck_mach.apply_gc y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm
      (sp != ssa_sym.sym.NONE) = ok (true, ar, st) ∧ k = y.2.2.1.step := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hr
  subst hr
  exact ⟨BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices a hi ha (fun _ _ e => by cases e) hk,
    iter_gc_step s choices a hi ha hk⟩

/-- A collection step is no term comparison. -/
theorem notBif {s : opt_verify.seg.Segment} {k : U32} {a : opt_verify.seg.SymStep}
    (ha : s.steps.val[k.val]? = some a) {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Gc sp ro ke rm) : certcheck_mach.path_check.bifcmp_step s k = ok false := by
  have hcv : (UScalar.cast .Usize k).val = k.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt_verify.seg.SymStep) s.steps
      (UScalar.cast .Usize k) = ok a := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : s.steps[(UScalar.cast .Usize k).val]? = s.steps.val[(UScalar.cast .Usize k).val]? := rfl
    rw [e, hcv, ha]
  unfold certcheck_mach.path_check.bifcmp_step
  simp only [lift, bind_ok]
  split
  · rfl
  · rw [hidx, bind_ok, hk]

/-- **The register table after a collection is sorted when the base's is.** -/
theorem gcOut_sorted {R : Reads} {lits : certcheck_word.Lits} {ar ar1 ar2 arF : Arena}
    {st st1 st2 stF : certcheck_mach.MState} {roots kept saved : Slice opt_verify.seg.Loc} {room : U32} {en : Bool}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF) (h : Sorted st1.regs.val) :
    Sorted stF.regs.val := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, e2, -, -, -, -, -, -, hlen, hreg, -, -, -, -, -, -, fin⟩ := out
  have hv : Sorted v.val := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    rw [(hreg i (hlen ▸ hi) hi).1, (hreg j (hlen ▸ hj) hj).1]
    exact List.pairwise_iff_getElem.mp h i j (hlen ▸ hi) (hlen ▸ hj) hij
  have h2 : Sorted st2.regs.val := by
    rw [e2]
    exact hv
  rcases fin with ⟨-, e⟩ | ⟨-, -, i6, st4, hg, -, e⟩
  · rw [e]
    exact h2
  · rw [e]
    exact (BeamcProofs.CertCheck.RegFile.reg_get_spec h2 hg).1

/-! ## What the inline collection points share -/

/-- **The walk at a collection step, and the machine after it.** The walk: its position (`pos`), the event and the
target side's answer (`iter`, `event`), the step and its call (`step`, `kind`). The function: its segments, checked in
the producer's arena (`chk`), and its frame. The machine after the step `σt'`: its regions apart, the memory where the
epoch opens (`memOpen`). -/
structure GcAt (X : CutCtx World) (W : SegCalls) (ci : Usize) (pin : EntryPin) (ma : BeamcProofs.SsaSym.W.Openings)
    (σt σt' : MachEv.State World) (s : opt_verify.seg.Segment) (choices : Slice U32) (y : WState)
    (psT ps' : certcheck_mach.path_check.P) (ar ar2 : Arena) (st st2 : certcheck_mach.MState)
    (cur cur2 : certcheck_mach.Cursor) (k : U32) (a : SymStep) (cl : Call W.mf W.sigs W.atoms) (sp rm : U32)
    (ro ke : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  x86 : X.arch = Arch.x86
  pos : TgtPc X W pin ci σt y
  inv : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)
  noErr : NoErr (W.C ci)
  fwd : SegFwd s
  step : StepTo W ci s y (restart ar2 st2 cur2) a cl
  kind : a.kind = .Gc sp ro ke rm
  chk : opt_verify.seg.check_segment W.arF s = ok true
  room : W.arF.overflow = false
  pre : W.arF.nodes.val <+: y.1.nodes.val
  iter : Iter s choices y (ar, st, cur, .Gc k, false)
  event : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
    ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)
  facts : Facts ar
  alive : AliveIn y.1 psT y.2.1.epoch
  below : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1)
  cov : ∃ L, BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1
  tab : HomesTab X.abi.csr_slots.val (y.1, y.2.1)
  slots : X.abi.csr_slots.val.map (fun q => (q.1.val, q.2.val)) =
    slotsSpec Arch.x86.csrs (X.prog.savedCsrMask X.func)
  fit : 8 * (X.prog.saved Arch.x86 X.func).length ≤ X.prog.frameSize X.func
  frame : X.prog.frameSize X.func = W.mf.frame_size.val
  noSave : W.mf.frame_size = 0#u32 → X.prog.saved Arch.x86 X.func = []
  ri : W.p0.ri.sp.val = Arch.x86.spReg ∧ W.p0.ri.ctx.val = Arch.x86.ctxReg
  sep0 : MachEv.Separated X.arch X.mabi σt
  sep : MachEv.Separated X.arch X.mabi σt'
  osep : MachEv.OffSeparated X.mabi X.prog σt'
  omem : MachEv.OffInMem X.prog σt'
  memOpen : ma.Opens st2.epoch.val σt'.m.mem (MachEv.heapView X.arch X.prog σt')
  hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val
  pendBelow : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → x < y.1.nodes.val.length

section At
variable {X : CutCtx World} {W : SegCalls} {ci : Usize} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
  {σt σt' : MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {k : U32} {a : SymStep} {cl : Call W.mf W.sigs W.atoms} {sp rm : U32}
  {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
  (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
include H

/-- The producer checked the roots: none is `Reg NONE`. -/
theorem GcAt.noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val := by
  have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone (gcRoots_ok H.chk H.step.at_ H.kind)
  rwa [BeamcProofs.Ssa.deref_val] at h

/-- The call's nodes are in the producer's last arena. -/
theorem GcAt.grows : cl.arA.nodes.val <+: y.1.nodes.val ∧ cl.arA.overflow = false := by
  obtain ⟨c1, h1, o, -⟩ := H.inv.get _ _ H.step.at_
  rw [H.step.call] at h1
  cases h1
  have g : BeamcProofs.CertCheck.AddSound.Grows cl.arA W.arF := by
    cases o with
    | stepped _ _ _ pre => exact pre
    | inCall _ _ _ pre => exact pre
  refine ⟨g.1.trans H.pre, ?_⟩
  cases e : cl.arA.overflow with
  | false => rfl
  | true => exact (g.2 e).symm.trans H.room

/-- **The walk's offset is the call's**: SP and the frame at the call. -/
theorem GcAt.sp_at (nt : ¬ TailRes W cl) (nj : ∀ cond l, cl.op ≠ .Jcc cond l) (ne : ¬ EndOp cl.op) :
    σt.func = X.func ∧ σt.m.regs Arch.x86.spReg = pin.sp + cl.sp.bv ∧
      BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt cl.sp.val ∧
      BeamcProofs.RouteB.E2.Unent (X.prog.saved Arch.x86 X.func) σt cl.sp.val := by
  obtain ⟨hf, -, c1, d, -, -, hc1, pos, -, hsp, hen, hun⟩ := H.pos
  rw [H.step.call] at hc1
  cases hc1
  have hd : cl.sp = d := by
    rcases pos with ⟨h, -⟩ | h | ⟨-, -, cond, l, _, h, -⟩
    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
    · exact absurd h.1 nt
    · exact absurd h (nj cond l)
  subst hd
  rw [H.x86] at hun
  rw [(H.inv.lp _ _ H.step.call).2.ri, H.ri.1] at hsp
  exact ⟨hf, hsp, hen, (hun.resolve_right fun h => h.elim ne fun t => nt t.1)⟩

/-- **The walk reads the machine as it is** at the collection and where it restarts. -/
theorem GcAt.seen_eq (g : BeamcProofs.CertCheck.ClobEff.GcCall cl) (last : LastOf cl y.2.2.1.step.val) :
    seen X W ci σt y = σt ∧
      seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) = σt' := by
  refine ⟨BeamcProofs.CertCheck.ClobEff.seen_gc H.step.call g, ?_⟩
  obtain ⟨c', hc', -, -, first⟩ := H.step.follows H.fwd H.inv last
  refine if_neg ?_
  rintro ⟨c2, h2, -, lt⟩
  have e : (W.C ci (restart ar2 st2 cur2).2.2.1.step.val) = some c2 := h2
  rw [hc'] at e
  cases e
  have lt' : c'.pB.steps.val.length < (restart ar2 st2 cur2).2.2.1.step.val := lt
  omega

/-- **What the collection's base has**: well formed arenas, a sorted register table, the homes' table, the facts of the
walk, the root slots at machine trees. -/
theorem GcAt.base {R : Reads} {lits : certcheck_word.Lits} {saved : Slice opt_verify.seg.Loc} {ar1 ar3 : Arena}
    {st1 st3 : certcheck_mach.MState} {en : Bool}
    (out : GcOut R lits y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm en saved ar1 st1 ar3 st3 ar st)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (nf : NodeFacts y.1 y.2.1 vn) :
    Facts ar1 ∧ Facts ar3 ∧ Sorted st.regs.val ∧ HomesTab X.abi.csr_slots.val (ar1, st1) ∧
      (∀ e ∈ st1.tags.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
        ∀ v, vn e.1.val = some (.Term, v) → BeamcProofs.CertCheck.HeapZoneOf.ptag v = e.2.val) ∧
      (∀ e ∈ st1.sizes.val, ((wArena ar1)[e.1.val]?.any isValueNode) = true →
        ∀ v, vn e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1) ∧
      ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ (alloc.vec.Vec.deref ro).val →
        MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false := by
  obtain ⟨p01, -, p23, ov, -, -⟩ := gcOut_mid out
  have out' := out
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨-, hbel⟩, -, -, -, ch, -, -, -, g12, -⟩ := out'
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ H.facts
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  obtain ⟨L, cv⟩ := H.cov
  have rs := ch.1.2.2.2.2.2
  have nf1 : NodeFacts ar1 st1 vn := nf.keep (FactsKept.of_eq ⟨rs.2.2.2.1, rs.2.2.2.2.1⟩) p01
  exact ⟨fa1, fa3, gcOut_sorted out ((hbel L (fun _ => H.below) cv).1 fa1.2.2.1).1, (homesTab_gc out H.tab).1,
    fun e he hv v h => (nf1.val e.1 v hv h).1 e he rfl, fun e he hv v h => (nf1.val e.1 v hv h).2 e he rfl,
    fun ad w hm => (gcRoots_tree fa1.1 (H.pre.trans p01) H.chk H.step.at_ H.kind ad w hm).2⟩

omit H in
open Classical in
/-- Pin map extension for uncarried 8-byte root stack slots (B3): evaluates the `SpTerm` address node
against entry `sp` and reads `R'.mem`. Uses the final `(ar, st)` so it does not depend on `GcOut`'s
internal witnesses. -/
noncomputable def gcSlotMv (sp : BitVec 64) (R' : Reads) (ar : Arena) (st : certcheck_mach.MState)
    (x : Nat) : Option (BitVec 64) :=
  if h : st.mem_facts.val = st.mem.val.length ∧
      ∃ e ∈ st.mem.val, e.2.1 = 8#u8 ∧ e.2.2.val = x ∧
        BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e.1.val
  then some (R'.mem.read64 (BeamcProofs.CertCheck.CutWalk.evalSp sp (wArena ar) (Classical.choose h.2).1.val))
  else none

omit H in
/-- `evalSp` is invariant under extending the arena by a prefix. -/
theorem evalSp_prefix {sp : BitVec 64} {A A' : BeamcProofs.SsaSym.W.WArena} (pre : A <+: A')
    (wf : BeamcProofs.SsaSym.W.Arena.WF A) :
    ∀ x, BeamcProofs.CertCheck.HomesSp.SpTerm A x →
      BeamcProofs.CertCheck.CutWalk.evalSp sp A' x = BeamcProofs.CertCheck.CutWalk.evalSp sp A x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro ht
    obtain ⟨w, hw, hs⟩ := ht x .refl
    have hw' : A'[x]? = some w := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw
    cases w <;> simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
    · rw [BeamcProofs.CertCheck.CutWalk.evalSp, BeamcProofs.CertCheck.CutWalk.evalSp, hw, hw']
    · rw [BeamcProofs.CertCheck.CutWalk.evalSp, BeamcProofs.CertCheck.CutWalk.evalSp, hw, hw']
    · rename_i a b
      have hwf := wf x _ hw
      have hta : BeamcProofs.CertCheck.HomesSp.SpTerm A a.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      have htb : BeamcProofs.CertCheck.HomesSp.SpTerm A b.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      rw [BeamcProofs.CertCheck.CutWalk.evalSp, BeamcProofs.CertCheck.CutWalk.evalSp, hw, hw']
      dsimp only
      rw [dite_eq_left ⟨hwf.1, hwf.2⟩, dite_eq_left ⟨hwf.1, hwf.2⟩, ih a.val hwf.1 hta, ih b.val hwf.2 htb]
    · rename_i a b
      have hwf := wf x _ hw
      have hta : BeamcProofs.CertCheck.HomesSp.SpTerm A a.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      have htb : BeamcProofs.CertCheck.HomesSp.SpTerm A b.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      rw [BeamcProofs.CertCheck.CutWalk.evalSp, BeamcProofs.CertCheck.CutWalk.evalSp, hw, hw']
      dsimp only
      rw [dite_eq_left ⟨hwf.1, hwf.2⟩, dite_eq_left ⟨hwf.1, hwf.2⟩, ih a.val hwf.1 hta, ih b.val hwf.2 htb]

omit H in
/-- Every entry produced by `gcSlotMv` is forced in any `Coh` state at `(ar, st)` whose `spEntry` is `sp`. -/
theorem gcSlotMv_forced {sp : BitVec 64} {R' : Reads} {ar : Arena} {st : certcheck_mach.MState}
    {x : Nat} {w : BitVec 64}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar))
    (hmv : gcSlotMv sp R' ar st x = some w) :
    (∃ e ∈ st.mem.val, e.2.2.val = x) ∧
      ∀ {Zn' : BeamcProofs.CertCheck.Region.Zones} E ρ φ, Coh Zn' R' ar st E ρ φ → E.spEntry = sp → ρ x = w := by
  classical
  unfold gcSlotMv at hmv
  split at hmv
  · rename_i hex
    have ew := Option.some.inj hmv
    subst ew
    obtain ⟨hfac, hmemex⟩ := hex
    obtain ⟨he, hw8, hval, hspT⟩ := Classical.choose_spec hmemex
    refine ⟨⟨_, he, hval⟩, fun {Zn'} E ρ φ hc hsp => ?_⟩
    obtain ⟨M, hM, hmem⟩ := hc.hm.mem
    have hfacts := hc.hm.facts.2 M hM
    have hMeq : R'.mem = M := by
      rw [hmem]
      refine BeamcProofs.CertCheck.CutWalk.applyWrites_self ρ st.mem.val M ?_
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact hfacts j hj (by rw [hfac]; exact hj)
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he
    have hr := hfacts j hj (by rw [hfac]; exact hj)
    rw [hj_eq] at hr
    have hev := BeamcProofs.CertCheck.CutWalk.evalSp_eq wf hc.pv hsp _ hspT
    have hres : ρ (Classical.choose hmemex).2.2.val =
        R'.mem.read64 (BeamcProofs.CertCheck.CutWalk.evalSp sp (wArena ar) (Classical.choose hmemex).1.val) := by
      rw [hMeq, hev]; exact hr.symm
    exact (congrArg ρ hval).symm.trans hres
  · cases hmv

omit H in
/-- `st.mem = st3.mem` for any `GcOut`. -/
theorem gcOut_mem_eq {R : Reads} {lits : certcheck_word.Lits} {ar0 ar1 ar3 ar : Arena}
    {st0 st1 st3 st : certcheck_mach.MState} {ro ke : Slice opt_verify.seg.Loc} {rm : U32}
    {en : Bool} {saved : Slice opt_verify.seg.Loc}
    (out : GcOut R lits ar0 st0 ro ke rm en saved ar1 st1 ar3 st3 ar st) : st.mem = st3.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinal⟩ := out
  rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · rfl
  · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl

omit H in
/-- An uncarried root slot's fresh carried node in `st3.mem` is strictly fresh, in bounds, and
disjoint from every register in `st3.regs` (via `ApplyGcSpec`'s `hcb`). -/
theorem slot_fresh_of_gcOut {R : Reads} {lits : certcheck_word.Lits} {ar0 ar1 ar3 ar : Arena}
    {st0 st1 st3 st : certcheck_mach.MState} {ro ke : Slice opt_verify.seg.Loc} {rm : U32}
    {en : Bool} {saved : Slice opt_verify.seg.Loc}
    (out : GcOut R lits ar0 st0 ro ke rm en saved ar1 st1 ar3 st3 ar st)
    (below : BeamcProofs.CertCheck.SubstState.Below (ar0, st0))
    (cov : ∃ L, BeamcProofs.CertCheck.LiveWalk.Cov L ar0 st0)
    (fa : Facts ar) :
    ∀ u t, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val (ubS st1) ro u →
      (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
      ar3.overflow = false → ar1.nodes.val.length ≤ t.val ∧ t.val < ar3.nodes.val.length ∧
        (∀ e ∈ st3.regs.val, e.2 ≠ t) ∧
        ∃ kf, ar3.nodes.val[t.val]? = some (.Fresh kf) := by
  intro u t _ hm_in hge ho3
  obtain ⟨p01, -, p23, ov, -, -⟩ := gcOut_mid out
  obtain ⟨_, carry, v, _, _, _, _, _, _, _, _, ⟨-, hbel⟩, -, hst3, ⟨⟨ar3', hl2, fg4, hcb⟩, -⟩,
    -, -, -, hcar, g12, hlen, hregOK, -⟩ := out
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  have hm_c : (u.1, 8#u8, t) ∈ carry.val := by rw [hst3] at hm_in; exact hm_in
  have hc := hcar _ hm_c
  rcases hc with hrt | hcs | hctx | ⟨-, -, -, -, hfr⟩
  · exfalso
    obtain ⟨-, -, -, -, -, -, w, hw, -, -⟩ := hrt
    have := (List.getElem?_eq_some_iff.mp hw).1
    simp only [wArena, List.length_map] at this
    omega
  · exfalso
    obtain ⟨-, -, ⟨r, -, -, hn⟩, -⟩ := hcs
    have := (List.getElem?_eq_some_iff.mp (hn fa1.2.2.1)).1
    simp only [wArena, List.length_map] at this
    omega
  · exfalso
    rcases hctx.2.2.2.2.2.2.2 fa1.2.2.1 with ⟨hv, -⟩ | ⟨hs, -⟩
    · cases hw : (wArena ar1)[t.val]? with
      | none => simp [hw] at hv
      | some w =>
        have := (List.getElem?_eq_some_iff.mp hw).1
        simp only [wArena, List.length_map] at this
        omega
    · obtain ⟨w, hw, -⟩ := hs _ .refl
      have := (List.getElem?_eq_some_iff.mp hw).1
      simp only [wArena, List.length_map] at this
      omega
  · obtain ⟨hge', hlt3, kf, hkf3⟩ := hfr ho3
    refine ⟨hge', hlt3, fun e he heq => ?_, kf, hkf3⟩
    rw [hst3] at he; change e ∈ v.val at he
    have hcb1 := (hcb rfl ho3).1 (u.1, 8#u8, t) hm_c hge'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hlt_r : v.val[j].2.val < ar3'.nodes.val.length := by
      obtain ⟨fg2, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2
      rcases (hreg2 j (hlen ▸ hj) hj).2 with ⟨hr_eq, -⟩ | hf
      · obtain ⟨L, cv⟩ := cov
        have hlt1 := ((hbel L (fun _ => below) cv).1 fa1.2.2.1).2.1 _ _
          ⟨st1.regs.val[j], List.getElem_mem (hlen ▸ hj), rfl, rfl⟩
        rw [← hr_eq] at hlt1
        exact Nat.lt_of_lt_of_le hlt1 fg2.1.length_le
      · have ho3' : ar3'.overflow = false := by
          cases hh : ar3'.overflow
          · rfl
          · rw [fg4.2.1 hh] at ho3; cases ho3
        obtain ⟨k, hk⟩ := (hf ho3').2
        exact (List.getElem?_eq_some_iff.mp hk).1
    rw [heq] at hlt_r
    exact absurd hlt_r (Nat.not_lt.mpr hcb1)

omit H in
/-- Two epoch-`st1.epoch + 1` entries in `st3.moved` targeting the same node `b` have equal
source word values under any coherent environment `Coh Zn R ar1 st1 E ρ φ`. -/
theorem moved_word_eq_of_gcOut {R : Reads} {lits : certcheck_word.Lits} {ar0 ar1 ar3 ar : Arena}
    {st0 st1 st3 st : certcheck_mach.MState} {ro ke : Slice opt_verify.seg.Loc} {rm : U32}
    {en : Bool} {saved : Slice opt_verify.seg.Loc}
    (out : GcOut R lits ar0 st0 ro ke rm en saved ar1 st1 ar3 st3 ar st)
    (below : BeamcProofs.CertCheck.SubstState.Below (ar0, st0))
    (cov : ∃ L, BeamcProofs.CertCheck.LiveWalk.Cov L ar0 st0)
    (hMv : ∀ m ∈ st0.moved.val, m.1.val ≤ st0.epoch.val)
    (fa : Facts ar) :
    ∀ {ep1 ep2 w1 w2 b : U32},
      ep1.val = st1.epoch.val + 1 → ep2.val = st1.epoch.val + 1 →
      (ep1, w1, b) ∈ st3.moved.val → (ep2, w2, b) ∈ st3.moved.val →
      ∀ {Zn} E ρ φ, Coh Zn R ar1 st1 E ρ φ → ρ w1.val = ρ w2.val := by
  intro ep1 ep2 w1 w2 b hep1' hep2' hm1 hm2 Zn E ρ φ coh
  obtain ⟨p01, -, p23, ov, -, -⟩ := gcOut_mid out
  obtain ⟨_, carry, v, _, _, _, _, _, Mv, _, _, ⟨-, hbel⟩, -, hst3, ⟨⟨ar3', hl2, fg4, hcb⟩, hrec⟩,
    ch, hep1, -, -, g12, hlen, hregOK, -⟩ := out
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm; rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm; rw [hep1]; exact hMv m hm
  obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
  have h1' : (ep1, w1, b) ∈ nw := by
    rw [hst3] at hm1; change (ep1, w1, b) ∈ Mv.val at hm1; rw [hMvEq] at hm1
    rcases List.mem_append.mp hm1 with h0 | h1
    · have := hMv1 _ h0; dsimp only at this; omega
    · exact h1
  have h2' : (ep2, w2, b) ∈ nw := by
    rw [hst3] at hm2; change (ep2, w2, b) ∈ Mv.val at hm2; rw [hMvEq] at hm2
    rcases List.mem_append.mp hm2 with h0 | h1
    · have := hMv1 _ h0; dsimp only at this; omega
    · exact h1
  obtain ⟨L, cv⟩ := cov
  have hsr1 : Sorted st1.regs.val := ((hbel L (fun _ => below) cv).1 fa1.2.2.1).1
  have below1 : ∀ e0 ∈ st1.regs.val, e0.2.val < ar1.nodes.val.length :=
    fun e0 he0 => ((hbel L (fun _ => below) cv).1 fa1.2.2.1).2.1 _ _ ⟨e0, he0, rfl, rfl⟩
  have ho3' : ar3'.overflow = false := by
    cases hh : ar3'.overflow
    · rfl
    · exact absurd (fa3.2.2.1.symm.trans (fg4.2.1 hh)) (by decide)
  rcases hnw _ h1' with ⟨-, hne1, j1, hj1', hj1'', h2B1, h2v1, -⟩ | ⟨-, -, -, hge1, u1, hunc1, hu11, hu12⟩
  · rcases hnw _ h2' with ⟨-, -, j2, hj2', hj2'', h2B2, h2v2, -⟩ | ⟨-, -, -, hge2, u2, hunc2, hu21, hu22⟩
    · have hge1' : ar1.nodes.val.length ≤ b.val := by
        rcases (hregOK j1 hj1' hj1'').2 with ⟨heq, -⟩ | hf
        · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
        · dsimp only at h2v1; exact h2v1 ▸ (hf fa3.2.2.1).1
      have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh below1 hl2 ho3'
      have hr1 := (hregOK j1 hj1' hj1'').1; have hr2 := (hregOK j2 hj2' hj2'').1
      have hre := fr _ (List.getElem_mem hj1'') v.val[j2] (List.getElem_mem hj2'')
        (by rw [h2v1]; exact hge1') (by rw [h2v1, h2v2])
      have hj12 : j1 = j2 := by
        have hreg_eq : st1.regs.val[j1].1 = st1.regs.val[j2].1 := by rw [← hr1, ← hr2, hre]
        by_contra hne_j
        rcases Nat.lt_or_gt_of_ne hne_j with hlt | hgt
        · have := (List.pairwise_iff_getElem.mp hsr1) j1 j2 hj1' hj2' hlt
          rw [hreg_eq] at this; exact Nat.lt_irrefl _ this
        · have := (List.pairwise_iff_getElem.mp hsr1) j2 j1 hj2' hj1' hgt
          rw [hreg_eq] at this; exact Nat.lt_irrefl _ this
      subst hj12; dsimp only at h2B1 h2B2; rw [← h2B1, h2B2]
    · exfalso
      obtain ⟨_, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2
      have hge1' : ar1.nodes.val.length ≤ b.val := hge2 fa3.2.2.1
      have hcb1 := (hcb rfl fa3.2.2.1).1 (u2.1, 8#u8, b) hu22 hge1'
      have hlt_r : b.val < ar3'.nodes.val.length := by
        rcases (hreg2 j1 hj1' hj1'').2 with ⟨heq, -⟩ | hf
        · exact absurd (by rw [← h2B1, ← heq, h2v1]) hne1
        · obtain ⟨k, hk⟩ := (hf ho3').2
          dsimp only at h2v1
          rw [← h2v1]; exact (List.getElem?_eq_some_iff.mp hk).1
      exact absurd hlt_r (Nat.not_lt.mpr hcb1)
  · rcases hnw _ h2' with ⟨-, hne2, j2, hj2', hj2'', h2B2, h2v2, -⟩ | ⟨-, -, -, hge2, u2, hunc2, hu21, hu22⟩
    · exfalso
      obtain ⟨_, -, hreg2⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec hl2
      have hge1' : ar1.nodes.val.length ≤ b.val := hge1 fa3.2.2.1
      have hcb1 := (hcb rfl fa3.2.2.1).1 (u1.1, 8#u8, b) hu12 hge1'
      have hlt_r : b.val < ar3'.nodes.val.length := by
        rcases (hreg2 j2 hj2' hj2'').2 with ⟨heq, -⟩ | hf
        · exact absurd (by rw [← h2B2, ← heq, h2v2]) hne2
        · obtain ⟨k, hk⟩ := (hf ho3').2
          dsimp only at h2v2
          rw [← h2v2]; exact (List.getElem?_eq_some_iff.mp hk).1
      exact absurd hlt_r (Nat.not_lt.mpr hcb1)
    · have hge1' : ar1.nodes.val.length ≤ b.val := hge1 fa3.2.2.1
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hu12
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hu22
      have hij : i = j := (hcb rfl fa3.2.2.1).2 i j hi hj
        (by rw [hi_eq]; exact hge1')
        (by rw [hj_eq]; exact hge1')
        (by rw [hi_eq, hj_eq])
      have hu_eq : u1.1 = u2.1 := by
        subst hij
        have : (u1.1, 8#u8, b) = (u2.1, 8#u8, b) := by rw [← hi_eq, hj_eq]
        exact (Prod.mk.inj this).1
      dsimp only at hu11 hu21
      rw [← hu11, ← hu21, ← hunc1.2.2.1 E ρ φ coh, ← hunc2.2.2.1 E ρ φ coh, hu_eq]

omit H in
/-- `gcSlotMv` agrees with `R'.mem.read64 (ρ u.1.val)` for any carried uncarried-slot node `t`. -/
theorem gcSlotMv_eq_of_gcOut {R R' : Reads} {lits : certcheck_word.Lits} {ar0 ar1 ar3 ar : Arena}
    {st0 st1 st3 st : certcheck_mach.MState} {ro ke : Slice opt_verify.seg.Loc} {rm : U32}
    {en : Bool} {saved : Slice opt_verify.seg.Loc}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {sp : BitVec 64}
    (out : GcOut R lits ar0 st0 ro ke rm en saved ar1 st1 ar3 st3 ar st)
    (fa : Facts ar) (coh : Coh Zn R ar1 st1 E ρ φ) (hsp : E.spEntry = sp) :
    ∀ u t, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val (ubS st1) ro u →
      (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
      gcSlotMv sp R' ar st t.val = some (R'.mem.read64 (ρ u.1.val)) := by
  intro u t hunc hm_in hge
  have out0 := out
  obtain ⟨-, -, p23, ov, -, -⟩ := gcOut_mid out
  have hmem_eq := gcOut_mem_eq out
  obtain ⟨_, carry, _, _, _, _, _, _, _, _, _, -, -, hst3, ⟨⟨_, -, fg4, hcb⟩, -⟩, -, -, -, -, g12, -⟩ := out
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  have pre1 : wArena ar1 <+: wArena ar := BeamcProofs.CertCheck.Coh.wArena_prefix (g12.1.trans p23)
  have hsp_ar : BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) u.1.val :=
    BeamcProofs.CertCheck.HomesSp.SpTerm.up pre1 hunc.2.1.2
  have hfac_st : st.mem_facts.val = st.mem.val.length := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, hst3', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin⟩ := out0
    have h3 : st3.mem_facts.val = st3.mem.val.length := by
      rw [hst3']; simp [BeamcProofs.CertCheck.ApplyGcSpec.gcState]
    rcases hfin with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · exact h3
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; exact h3
  have hex : st.mem_facts.val = st.mem.val.length ∧
      ∃ e ∈ st.mem.val, e.2.1 = 8#u8 ∧ e.2.2.val = t.val ∧
        BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e.1.val :=
    ⟨hfac_st, (u.1, 8#u8, t), by rw [hmem_eq]; exact hm_in, rfl, rfl, hsp_ar⟩
  unfold gcSlotMv
  rw [dif_pos hex]
  obtain ⟨hm0, -, he02, -⟩ := Classical.choose_spec hex.2
  have hm0' : Classical.choose hex.2 ∈ st3.mem.val := by rw [← hmem_eq]; exact hm0
  rw [hst3] at hm0'
  rw [hst3] at hm_in
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hm0'
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm_in
  have hi_eq' : carry.val[i] = Classical.choose hex.2 := hi_eq
  have hj_eq' : carry.val[j] = (u.1, 8#u8, t) := hj_eq
  have hij : i = j := (hcb rfl fa3.2.2.1).2 i j hi hj
    (by rw [hi_eq', he02]; exact hge)
    (by rw [hj_eq']; exact hge)
    (by rw [hi_eq', hj_eq']; exact UScalar.eq_of_val_eq he02)
  have he_eq : (Classical.choose hex.2).1 = u.1 := by
    subst hij
    have : Classical.choose hex.2 = (u.1, 8#u8, t) := by rw [← hi_eq', hj_eq']
    rw [this]
  rw [he_eq, evalSp_prefix pre1 fa1.1 u.1.val hunc.2.1.2,
    BeamcProofs.CertCheck.CutWalk.evalSp_eq fa1.1 coh.pv hsp u.1.val hunc.2.1.2]

omit H in
/-- **Moved terms after a `Gc` step** satisfy `AliveOpen.viewFacts_gc`'s `movedTerm` obligation under `gcPinH`. -/
theorem movedTerm_of_gcOut
    {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {npin : Nat → Option (BitVec 64)}
    {σt σt' : MachEv.State World} {y : WState} {psT ps' : certcheck_mach.path_check.P}
    {s : opt_verify.seg.Segment} {ar ar2 ar1 ar3 : Arena} {st st2 st1 st3 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    {en : Bool} {saved : Slice opt_verify.seg.Loc} {R R' : Reads} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (out : GcOut R lits y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm en saved ar1 st1 ar3 st3 ar st)
    (hev : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar) (below : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (cov : ∃ L, BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1)
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (pendBelow : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → x < y.1.nodes.val.length)
    (nf : NodeFacts y.1 y.2.1 vn)
    (termLane : ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term →
      ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (coh : Coh Zn R ar1 st1 E ρ φ)
    (hP : CutEnvV X eC pin ma Zn npin y psT E)
    (hpin : BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ)
    (evn : E.valNode = vn)
    (cvE : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (vle : E.view.Le (MachEv.heapView Arch.x86 X.prog σt))
    (regKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
      ∀ x, FullRepr (MachEv.heapView Arch.x86 X.prog σt) (R.reg r.val) x →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt') (R'.reg r.val) x)
    (mv : Nat → Option (BitVec 64) := fun _ => none)
    (slotKeep : ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      ∀ t x, (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt) (R.mem.read64 (ρ u.1.val)) x →
        mv t.val = some (R'.mem.read64 (ρ u.1.val)) ∧
          FullRepr (MachEv.heapView Arch.x86 X.prog σt') (R'.mem.read64 (ρ u.1.val)) x)
    (hrec_uniq : ∀ {ep1 ep2 w1 w2 b : U32},
      ep1.val = st1.epoch.val + 1 → ep2.val = st1.epoch.val + 1 →
      (ep1, w1, b) ∈ st3.moved.val → (ep2, w2, b) ∈ st3.moved.val →
      ∀ {Zn} E ρ φ, Coh Zn R ar1 st1 E ρ φ → ρ w1.val = ρ w2.val)
    (hslot_fresh : ∀ u t, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
      ar3.overflow = false → ar1.nodes.val.length ≤ t.val ∧ t.val < ar3.nodes.val.length ∧
        (∀ e ∈ st3.regs.val, e.2 ≠ t) ∧
        ∃ kf, ar3.nodes.val[t.val]? = some (.Fresh kf)) :
    ∀ t ∈ st.terms.val,
      (∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, t) ∈ st3.moved.val ∧
        ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w, tag, sz) ∈ known.val) →
      WordNode ar t.val ∧
        ∃ w x, gcPinH ps' npin st2 R' mv t.val = some w ∧
          LaneRepr (MachEv.heapView Arch.x86 X.prog σt') .Term w x ∧
          BeamcProofs.CertCheck.FactDefs.ObjFacts st t x := by
  obtain ⟨_, est2, -⟩ := gc_event_same R hev
  obtain ⟨p01, -, p23, ov, -, -⟩ := gcOut_mid out
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, ⟨-, hbel⟩, -, hst3, ⟨hl2, hrec⟩, ch, hep1, -, hcar, g12, hlen,
    hregOK, hG, -, hZ, -, -, -, hfinal⟩ := out
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm
    rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
    rw [hep1]
    exact hMv m hm
  have hst1_terms : st1.terms = y.2.1.terms := ch.1.2.2.2.2.2.2.2.1
  have hst1_tags : st1.tags = y.2.1.tags := ch.1.2.2.2.2.2.2.2.2.1
  have hst1_sizes : st1.sizes = y.2.1.sizes := ch.1.2.2.2.2.2.2.2.2.2.1
  have hst_terms : st.terms = T := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rw [hst3]; rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rw [hst3]; rfl
  have hst_tags : st.tags = G := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rw [hst3]; rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rw [hst3]; rfl
  have hst_sizes : st.sizes = Z := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rw [hst3]; rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rw [hst3]; rfl
  have hst_regs : ∀ e ∈ v.val, e ∈ st.regs.val := by
    intro e he
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rw [hst3]; exact he
    · obtain ⟨-, hspec⟩ := BeamcProofs.CertCheck.RegFile.reg_get_spec
        (by
          have hsr1 : Sorted st1.regs.val := by
            obtain ⟨L, cv⟩ := cov; exact ((hbel L (fun _ => below) cv).1 fa1.2.2.1).1
          rw [hst3]
          refine List.pairwise_iff_getElem.mpr fun j1 j2 hj1 hj2 hlt => ?_
          have h1 := (hregOK j1 (hlen ▸ hj1) hj1).1
          have h2 := (hregOK j2 (hlen ▸ hj2) hj2).1
          show v.val[j1].1.val < v.val[j2].1.val
          rw [h1, h2]
          exact List.pairwise_iff_getElem.mp hsr1 j1 j2 (hlen ▸ hj1) (hlen ▸ hj2) hlt) hg
      rcases hspec with ⟨-, hst4, -⟩ | ⟨-, -, -, hiff⟩
      · rw [hst4, hst3]; exact he
      · obtain ⟨e', he', h1, h2⟩ := ((hiff e.1.val e.2.val).mpr (.inr (by rw [hst3]; exact ⟨e, he, rfl, rfl⟩)))
        have ee : e' = e := Prod.ext (UScalar.eq_of_val_eq h1) (UScalar.eq_of_val_eq h2)
        rw [← ee]; exact he'
  have hst_regs_back : ∀ r x, RegHolds st r x → RegHolds st3 r x ∨ x = ar3.nodes.val.length := by
    intro r x hr
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · exact .inl hr
    · have hsr3 : Sorted st3.regs.val := by
        obtain ⟨L, cv⟩ := cov
        have hsr1 : Sorted st1.regs.val := ((hbel L (fun _ => below) cv).1 fa1.2.2.1).1
        rw [hst3]
        refine List.pairwise_iff_getElem.mpr fun j1 j2 hj1 hj2 hlt => ?_
        have h1 := (hregOK j1 (hlen ▸ hj1) hj1).1
        have h2 := (hregOK j2 (hlen ▸ hj2) hj2).1
        show v.val[j1].1.val < v.val[j2].1.val
        rw [h1, h2]
        exact List.pairwise_iff_getElem.mp hsr1 j1 j2 (hlen ▸ hj1) (hlen ▸ hj2) hlt
      obtain ⟨-, hspec⟩ := BeamcProofs.CertCheck.RegFile.reg_get_spec hsr3 hg
      rcases hspec with ⟨-, hst4, -⟩ | ⟨hfr, -, -, hiff⟩
      · rw [hst4] at hr; exact .inl hr
      · rcases (hiff r x).mp hr with ⟨-, hx⟩ | hr3
        · have no4 : ar.overflow = false := fa.2.2.1
          have hx_eq := (BeamcProofs.CertCheck.Rebuild.fresh_grow hfr).2.2 no4
          exact .inr (by rw [hx, hx_eq])
        · exact .inl hr3
  obtain ⟨L, cv⟩ := cov
  have hbel1 := hbel L (fun _ => below) cv
  have hsr1 : Sorted st1.regs.val := (hbel1.1 fa1.2.2.1).1
  have below1 : ∀ e0 ∈ st1.regs.val, e0.2.val < ar1.nodes.val.length :=
    fun e0 he0 => (hbel1.1 fa1.2.2.1).2.1 _ _ ⟨e0, he0, rfl, rfl⟩
  intro t _ ⟨ep', w, tag, sz, hep', hmem, known0, hkt0, hmem0⟩
  obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
  have hmnw : (ep', w, t) ∈ nw := by
    rw [hst3] at hmem
    change (ep', w, t) ∈ Mv.val at hmem
    rw [hMvEq] at hmem
    rcases List.mem_append.mp hmem with h0 | h1
    · have hle := hMv1 _ h0; dsimp only at hle; omega
    · exact h1
  have hkm := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt0 (w, tag, sz) hmem0
  have hik0 : certcheck_mach.is_known_term y.1 y.2.1 w = ok true :=
    BeamcProofs.CertCheck.FinishBarrier.known_terms_is_known hkt0 (w, tag, sz) hmem0
  have hlf0 : (∃ a ep, y.1.nodes.val[w.val]? = some (.Load a ep)) ∨
      (∃ k, y.1.nodes.val[w.val]? = some (.Fresh k)) :=
    BeamcProofs.CertCheck.FinishBarrier.known_terms_is_load_or_fresh hkt0 (w, tag, sz) hmem0
  have held0 : ∀ b ∈ y.2.1.terms.val, ∃ x, FullRepr E.view (ρ b.val) x ∧
      BeamcProofs.CertCheck.FactDefs.ObjFacts y.2.1 b x := fun b hbt => by
    rcases hP.2.known.1.2 b hbt with ⟨u, hu, ty⟩ | ⟨_, wv, x, hnp, hlr, ho⟩
    · have hvl0 := BeamcProofs.CertCheck.PendFree.val_isValue hu
      have hvl1 := BeamcProofs.CertCheck.PendFree.val_isValue (BeamcProofs.CertCheck.AddSound.prefix_getElem? p01 hu)
      have hlive : E.live b.val :=
        cvE b.val (.inl (.inr (.inr (.inr (.inr ⟨b, by rw [hst1_terms]; exact hbt, rfl⟩))))) ar1
          ⟨List.prefix_refl _, fun h => absurd h (by simp [fa1.2.2.1])⟩
          fa1.2.2.1 fa1.2.2.2.1 fa1.1 b.val .refl hvl1
      obtain ⟨t', x, hvn', hr'⟩ := coh.pv.value b.val hlive hvl1
      have htEq : t' = .Term := termLane b u hu ty t' x (by rwa [← evn])
      subst htEq
      exact ⟨x, hr', nf.val b x hvl0 (by rwa [← evn])⟩
    · have hpw : ρ b.val = wv := (hpin b.val wv hnp).2
      exact ⟨x, by rw [hpw]; exact hlr, ho⟩
  have rep_of_known : ∀ {w' tag' sz' kn'}, certcheck_mach.known_terms y.1 y.2.1 = ok kn' →
      (w', tag', sz') ∈ kn'.val →
      ∃ x', LaneRepr (MachEv.heapView Arch.x86 X.prog σt) .Term (ρ w'.val) x' ∧
        BeamcProofs.CertCheck.FactDefs.ObjFacts y.2.1 w' x' := by
    intro w' tag' sz' kn' hkt' hmem'
    have hkm' := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt' (w', tag', sz') hmem'
    have hik' : certcheck_mach.is_known_term y.1 y.2.1 w' = ok true :=
      BeamcProofs.CertCheck.FinishBarrier.known_terms_is_known hkt' (w', tag', sz') hmem'
    have hlf' : (∃ a ep, y.1.nodes.val[w'.val]? = some (.Load a ep)) ∨
        (∃ k, y.1.nodes.val[w'.val]? = some (.Fresh k)) :=
      BeamcProofs.CertCheck.FinishBarrier.known_terms_is_load_or_fresh hkt' (w', tag', sz') hmem'
    by_cases hw_mem_T : w' ∈ y.2.1.terms.val
    · obtain ⟨x', hr', ho'⟩ := held0 w' hw_mem_T
      exact ⟨x', BeamcProofs.Sim.FullRepr.mono vle hr', ho'⟩
    · have ⟨hnt, hnz⟩ := hkm'.2.1.resolve_left hw_mem_T
      have hobj0 : ∀ x', BeamcProofs.CertCheck.FactDefs.ObjFacts y.2.1 w' x' := fun x' =>
        ⟨fun e he hEq => absurd hEq (hnt e he), fun e he hEq => absurd hEq (hnz e he)⟩
      have hfield : certcheck_mach.is_field y.1 y.2.1 w' = ok true := by
        rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik').2 with hwT | hf | hi | hl
        · exact absurd (by simpa [BeamcProofs.Ssa.deref_val] using hwT) hw_mem_T
        · exact hf
        · obtain ⟨_, hk, -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi
          rcases hlf' with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
        · unfold certcheck_mach.is_literal at hl
          obtain ⟨n, hn, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
          have hk := BeamcProofs.CertCheck.ArenaOk.get_ok hn
          cases n with
          | Literal _ =>
            rcases hlf' with ⟨_, _, hnd⟩ | ⟨_, hnd⟩ <;> rw [hk] at hnd <;> cases hnd
          | _ => simp at hb
      obtain ⟨m0, hm0, hw0⟩ := hP.2.view
      rw [hP.2.epoch] at hm0
      rw [← hep1] at hm0
      obtain ⟨a, b, k0, hload0, hbo0, hne0, htw0⟩ := BeamcProofs.CertCheck.NameField.isField_cases hfield
      obtain ⟨vb, hrb, hob⟩ := held0 b (by
        simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem htw0.1)
      have low0 : ∀ a y, E.view.stable a = some y → a < 2 ^ 64 := fun a y hy => by
        have h1 := hw0 a y hy
        unfold BeamcProofs.Sim.Memory.words at h1
        split at h1
        · rename_i al; exact al.2
        · cases h1
      obtain ⟨yw, x', hyw, hr'⟩ := BeamcProofs.CertCheck.FieldVal.field_word low0 hrb hob htw0 hne0
      have hw_m := hw0 _ _ hyw
      unfold BeamcProofs.Sim.Memory.words at hw_m
      split at hw_m
      swap
      · cases hw_m
      have hload1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? p01 hload0
      have wl1 : (wArena ar1)[w'.val]? = some (.Load a st1.epoch) := by
        simpa [ofExtracted, hep1] using BeamcProofs.CertCheck.Rebuild.w_plain hload1 (by simp [decodeLeaf])
      have el1 : ρ w'.val = m0.read64 (ρ a.val) := coh.pv.load _ _ _ m0 wl1 hm0
      have ea1 : ρ a.val = ρ b.val + k0.bv :=
        BeamcProofs.CertCheck.MemReadSem.base_off_sound (BeamcProofs.CertCheck.FieldVal.addrVal coh.pv)
          (BeamcProofs.CertCheck.YoungBelowHeap0.base_off_prefix p01 hbo0)
      have ey0 : yw.toNat = (m0.read64 (ρ a.val)).toNat := by
        rw [← Option.some.inj hw_m, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat,
          BitVec.setWidth_eq, ea1]
      have hr_w : FullRepr E.view (ρ w'.val) x' := by
        rw [el1, ← BitVec.setWidth_eq (m0.read64 (ρ a.val)), ← BitVec.ofNat_toNat, ← ey0]
        exact hr'
      exact ⟨x', BeamcProofs.Sim.FullRepr.mono vle hr_w, hobj0 x'⟩
  obtain ⟨x, hrep_x, hobj_w⟩ := rep_of_known hkt0 hmem0
  have mk_obj : ar1.nodes.val.length ≤ t.val → BeamcProofs.CertCheck.FactDefs.ObjFacts st t x := fun ht_ge => by
    obtain ⟨htg, hsz⟩ := hobj_w
    refine ⟨?_, ?_⟩
    · intro et htt hteq
      rw [hst_tags] at htt
      rcases hG et htt with ⟨ht_old, -⟩ | ⟨ep1, w1, sz1, hep1', hm1, ⟨kn1, hkt1, hmem1⟩, hne1⟩
      · have hlt := nf.tagsIn et (by rw [← hst1_tags]; exact ht_old)
        have := p01.length_le; rw [hteq] at hlt; omega
      · have ew : ρ w1.val = ρ w.val := hrec_uniq hep1' hep' (by rw [hst3, ← hteq]; exact hm1) hmem E ρ φ coh
        obtain ⟨x1, hr1, ho1⟩ := rep_of_known hkt1 hmem1
        have hx1 : x1 = x := BeamcProofs.Sim.FullRepr.functional hr1 (by rw [ew]; exact hrep_x)
        subst hx1
        have hkm1 := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt1 (w1, et.2, sz1) hmem1
        rcases BeamcProofs.CertCheck.HeapZoneOf.fact_of_entry hkm1.2.2.1 with hmax | ⟨e, he, h1, h2⟩
        · exact absurd hmax hne1
        · have := ho1.1 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
          rwa [h2] at this
    · intro ez hsz_t hzeq
      rw [hst_sizes] at hsz_t
      rcases hZ ez hsz_t with ⟨hz_old, -⟩ | ⟨ep1, w1, tag1, hep1', hm1, ⟨kn1, hkt1, hmem1⟩, hgt1⟩
      · have hlt := nf.sizesIn ez (by rw [← hst1_sizes]; exact hz_old)
        have := p01.length_le; rw [hzeq] at hlt; omega
      · have ew : ρ w1.val = ρ w.val := hrec_uniq hep1' hep' (by rw [hst3, ← hzeq]; exact hm1) hmem E ρ φ coh
        obtain ⟨x1, hr1, ho1⟩ := rep_of_known hkt1 hmem1
        have hx1 : x1 = x := BeamcProofs.Sim.FullRepr.functional hr1 (by rw [ew]; exact hrep_x)
        subst hx1
        have hkm1 := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt1 (w1, tag1, ez.2) hmem1
        rcases BeamcProofs.CertCheck.HeapZoneOf.size_of_entry hkm1.2.2.2 with h1 | ⟨e, he, h1, h2⟩
        · rw [h1] at hgt1; exact absurd hgt1 (by decide)
        · obtain ⟨es', hes', hlen'⟩ := ho1.2 e (by simpa [BeamcProofs.Ssa.deref_val] using he) h1
          exact ⟨es', hes', by rw [← h2]; exact hlen'⟩
  have hbars : ps'.bars = psT.bars := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hev
    exact h
  rcases hnw _ hmnw with ⟨_, hne, j, hj1, hj2, he1, he2, hroot⟩ | ⟨_, hne, htnone, hge_fn, u, hunc, hu1, hu2⟩
  · have hrk := hregOK j hj1 hj2
    rcases hrk.2 with ⟨heq, -⟩ | hf
    · exfalso; exact hne (by rw [← he1, ← he2]; exact heq.symm)
    obtain ⟨ht_ge, kf, hkf3⟩ := hf fa3.2.2.1
    rw [he2] at hkf3 ht_ge
    have hkf : ar.nodes.val[t.val]? = some (.Fresh kf) := BeamcProofs.CertCheck.AddSound.prefix_getElem? p23 hkf3
    have hreg1 : RegHolds st1 st1.regs.val[j].1.val w.val :=
      ⟨st1.regs.val[j], List.getElem_mem hj1, rfl, by rw [he1]⟩
    have hrep_g := regKeep st1.regs.val[j].1 hroot x (by rwa [coh.hm.regs _ _ hreg1])
    have hnp_t : ¬ BeamcProofs.CertCheck.PendPin.Pend ps' t.val := fun hp => by
      have hpT := BeamcProofs.CertCheck.PendPin.Pend.of_push
        (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hev) (fun b hb => by rw [hbars]; exact hb) hp
      have hlt := pendBelow t.val hpT
      have := p01.length_le; dsimp only at ht_ge; omega
    have hr1 : v.val[j].1 = st1.regs.val[j].1 := hrk.1
    have hreg_st : RegHolds st2 st1.regs.val[j].1.val t.val := by
      rw [est2]
      exact ⟨v.val[j], hst_regs _ (List.getElem_mem hj2), congrArg UScalar.val hr1, congrArg UScalar.val he2⟩
    refine ⟨.inl ⟨kf, hkf⟩, R'.reg st1.regs.val[j].1.val, x, ?_, hrep_g, mk_obj ht_ge⟩
    unfold gcPinH
    rw [ite_eq_right hnp_t]
    have hexR : ∃ r', RegHolds st2 r' t.val := ⟨_, hreg_st⟩
    rw [dif_pos hexR]
    congr 1
    obtain ⟨e', he', he1', he2'⟩ := Classical.choose_spec hexR
    rw [est2] at he'
    rcases hst_regs_back _ _ ⟨e', he', he1', he2'⟩ with ⟨e3, he3, he31, he32⟩ | hhr
    · rw [hst3] at he3
      change e3 ∈ v.val at he3
      obtain ⟨j2, hlj2, hje2⟩ := List.mem_iff_getElem.mp he3
      have he2_t : v.val[j2].2 = t := by rw [hje2]; exact UScalar.eq_of_val_eq he32
      obtain ⟨ar3', hl2_eq, fg4, -⟩ := hl2
      have ho3' : ar3'.overflow = false := by
        cases hh : ar3'.overflow
        · rfl
        · exact absurd (fa3.2.2.1.symm.trans (fg4.2.1 hh)) (by decide)
      have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh below1 hl2_eq ho3'
      have hre := fr _ (List.getElem_mem hlj2) v.val[j] (List.getElem_mem hj2) (by rw [he2_t]; exact ht_ge)
        (by rw [he2_t, he2])
      exact congrArg R'.reg (by rw [← he31, ← hje2, hre, hr1])
    · exfalso
      have hlt3 : t.val < ar3.nodes.val.length := (List.getElem?_eq_some_iff.mp hkf3).1
      omega
  · have hm_in : (u.1, 8#u8, t) ∈ st3.mem.val := by rw [hst3]; exact hu2
    obtain ⟨ht_ge, hlt3, hnot_reg, kf, hkf3⟩ := hslot_fresh u t hunc hm_in (hge_fn fa3.2.2.1) fa3.2.2.1
    have hkf : ar.nodes.val[t.val]? = some (.Fresh kf) := BeamcProofs.CertCheck.AddSound.prefix_getElem? p23 hkf3
    have hrm : R.mem.read64 (ρ u.1.val) = ρ w.val := by dsimp only at hu1; rw [← hu1]; exact hunc.2.2.1 E ρ φ coh
    obtain ⟨hmv_t, hrep_s⟩ := slotKeep u hunc t x hm_in ht_ge (by rwa [hrm])
    have hnp_t : ¬ BeamcProofs.CertCheck.PendPin.Pend ps' t.val := fun hp => by
      have hpT := BeamcProofs.CertCheck.PendPin.Pend.of_push
        (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hev) (fun b hb => by rw [hbars]; exact hb) hp
      have hlt := pendBelow t.val hpT
      have := p01.length_le; omega
    refine ⟨.inl ⟨kf, hkf⟩, R'.mem.read64 (ρ u.1.val), x, ?_, hrep_s, mk_obj ht_ge⟩
    unfold gcPinH
    rw [ite_eq_right hnp_t]
    by_cases hexR : ∃ r', RegHolds st2 r' t.val
    · rw [dif_pos hexR]
      exfalso
      obtain ⟨e', he', he1', he2'⟩ := Classical.choose_spec hexR
      rw [est2] at he'
      rcases hst_regs_back _ _ ⟨e', he', he1', he2'⟩ with ⟨e3, he3, -, he32⟩ | hhr
      · rw [hst3] at he3
        exact hnot_reg e3 (by rw [hst3]; exact he3) (UScalar.eq_of_val_eq he32)
      · omega
    · rw [dif_neg hexR]; exact hmv_t

omit H in
/-- **Moved term words lie in the new heap zone** (`gcMach_of_site`'s `movedZone`), derived from `movedTerm_of_gcOut`
and `HeapZoneOf.termWord_region`. -/
theorem movedZone_of_gcOut
    {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {npin : Nat → Option (BitVec 64)}
    {σt σt' : MachEv.State World} {y : WState} {psT ps' : certcheck_mach.path_check.P}
    {s : opt_verify.seg.Segment} {ar ar2 ar1 ar3 : Arena} {st st2 st1 st3 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    {en : Bool} {saved : Slice opt_verify.seg.Loc} {R R' : Reads} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (out : GcOut R lits y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm en saved ar1 st1 ar3 st3 ar st)
    (hev : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar) (below : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (cov : ∃ L, BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1)
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (pendBelow : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → x < y.1.nodes.val.length)
    (nf : NodeFacts y.1 y.2.1 vn)
    (termLane : ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term →
      ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (coh : Coh Zn R ar1 st1 E ρ φ)
    (hP : CutEnvV X eC pin ma Zn npin y psT E)
    (hpin : BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ)
    (evn : E.valNode = vn)
    (cvE : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (vle : E.view.Le (MachEv.heapView Arch.x86 X.prog σt))
    (zone : ∀ a x, (MachEv.heapView Arch.x86 X.prog σt').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (regKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
      ∀ x, FullRepr (MachEv.heapView Arch.x86 X.prog σt) (R.reg r.val) x →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt') (R'.reg r.val) x)
    (mv : Nat → Option (BitVec 64) := fun _ => none)
    (slotKeep : ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      ∀ t x, (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt) (R.mem.read64 (ρ u.1.val)) x →
        mv t.val = some (R'.mem.read64 (ρ u.1.val)) ∧
          FullRepr (MachEv.heapView Arch.x86 X.prog σt') (R'.mem.read64 (ρ u.1.val)) x)
    (hrec_uniq : ∀ {ep1 ep2 w1 w2 b : U32},
      ep1.val = st1.epoch.val + 1 → ep2.val = st1.epoch.val + 1 →
      (ep1, w1, b) ∈ st3.moved.val → (ep2, w2, b) ∈ st3.moved.val →
      ∀ {Zn} E ρ φ, Coh Zn R ar1 st1 E ρ φ → ρ w1.val = ρ w2.val)
    (hslot_fresh : ∀ u t, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
      ar3.overflow = false → ar1.nodes.val.length ≤ t.val ∧ t.val < ar3.nodes.val.length ∧
        (∀ e ∈ st3.regs.val, e.2 ≠ t) ∧
        ∃ kf, ar3.nodes.val[t.val]? = some (.Fresh kf)) :
    ∀ b (kf : I64) (wd : U8), 0 < wd.val → BeamcProofs.CertCheck.Region.TermWord b kf wd st3 →
      (∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, b) ∈ st3.moved.val ∧
        ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w, tag, sz) ∈ known.val) →
      ∀ reg ∈ st3.regs.val, reg.2 = b →
        (R'.reg reg.1.val + kf.bv).toNat + wd.val ≤ 2 ^ 64 ∧
        Zn'.heap (R'.reg reg.1.val + kf.bv).toNat wd.val := by
  intro b kf wd _ tw hmv reg hreg hrb
  have out0 := out
  obtain ⟨_, est2, -⟩ := gc_event_same R hev
  obtain ⟨p01, -, p23, ov, -, -⟩ := gcOut_mid out
  obtain ⟨_, _, _, _, _, _, _, _, Mv, _, _, ⟨-, hbel⟩, -, hst3, ⟨hl2, hrec⟩, ch, hep1, -, -, g12, hlen,
    hregOK, -, -, -, -, -, -, hfinal⟩ := out
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  have hMv1 : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := by
    intro m hm; rw [ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm; rw [hep1]; exact hMv m hm
  have hst_terms : st.terms = st3.terms := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl
  have hst_tags : st.tags = st3.tags := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl
  have hst_sizes : st.sizes = st3.sizes := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl
  have hsr3 : Sorted st3.regs.val := by
    obtain ⟨L, cv⟩ := cov
    have hsr1 : Sorted st1.regs.val := ((hbel L (fun _ => below) cv).1 fa1.2.2.1).1
    rw [hst3]
    refine List.pairwise_iff_getElem.mpr fun j1 j2 hj1 hj2 hlt => ?_
    have h1 := (hregOK j1 (hlen ▸ hj1) hj1).1
    have h2 := (hregOK j2 (hlen ▸ hj2) hj2).1
    show _ < _; dsimp only [BeamcProofs.CertCheck.ApplyGcSpec.gcState]; rw [h1, h2]
    exact List.pairwise_iff_getElem.mp hsr1 j1 j2 (hlen ▸ hj1) (hlen ▸ hj2) hlt
  have hst_regs : ∀ e ∈ st3.regs.val, e ∈ st.regs.val := by
    intro e he
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · exact he
    · obtain ⟨-, hspec⟩ := BeamcProofs.CertCheck.RegFile.reg_get_spec hsr3 hg
      rcases hspec with ⟨-, hst4, -⟩ | ⟨-, -, -, hiff⟩
      · rw [hst4]; exact he
      · obtain ⟨e', he', h1, h2⟩ := (hiff e.1.val e.2.val).mpr (.inr ⟨e, he, rfl, rfl⟩)
        have ee : e' = e := Prod.ext (UScalar.eq_of_val_eq h1) (UScalar.eq_of_val_eq h2)
        rw [← ee]; exact he'
  have hst_regs_back : ∀ r x, RegHolds st r x → RegHolds st3 r x ∨ x = ar3.nodes.val.length := by
    intro r x hr
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · exact .inl hr
    · obtain ⟨-, hspec⟩ := BeamcProofs.CertCheck.RegFile.reg_get_spec hsr3 hg
      rcases hspec with ⟨-, hst4, -⟩ | ⟨hfr, -, -, hiff⟩
      · rw [hst4] at hr; exact .inl hr
      · rcases (hiff r x).mp hr with ⟨-, hx⟩ | hr3
        · exact .inr (by rw [hx, (BeamcProofs.CertCheck.Rebuild.fresh_grow hfr).2.2 fa.2.2.1])
        · exact .inl hr3
  have hb_in : b ∈ st.terms.val := by
    rw [hst_terms]
    simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem tw.1
  obtain ⟨-, wp, x, hwp, hrep, hobj⟩ := movedTerm_of_gcOut out0 hev fa below cov hMv pendBelow nf termLane
    coh hP hpin evn cvE vle regKeep mv slotKeep hrec_uniq hslot_fresh b hb_in hmv
  obtain ⟨ep', w0, tag0, sz0, hep', hmem, -⟩ := hmv
  obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
  have hmnw : (ep', w0, b) ∈ nw := by
    rw [hst3] at hmem; change (ep', w0, b) ∈ Mv.val at hmem; rw [hMvEq] at hmem
    rcases List.mem_append.mp hmem with h0 | h1
    · have hle := hMv1 _ h0; dsimp only at hle; omega
    · exact h1
  rcases hnw _ hmnw with ⟨_, hne, j, hj1, hj2, he1, he2, -⟩ | ⟨_, -, -, hge_fn, u, hunc, _, hu2⟩
  · have hrk := hregOK j hj1 hj2
    rcases hrk.2 with ⟨heq, -⟩ | hf
    · exfalso; exact hne (by rw [← he1, ← he2]; exact heq.symm)
    obtain ⟨ht_ge, kf3, hkf3⟩ := hf fa3.2.2.1
    rw [he2] at hkf3 ht_ge; dsimp only at ht_ge
    have hbars : ps'.bars = psT.bars := by obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hev; exact h
    have hnp_b : ¬ BeamcProofs.CertCheck.PendPin.Pend ps' b.val := fun hp => by
      have hpT := BeamcProofs.CertCheck.PendPin.Pend.of_push
        (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hev) (fun c hc => by rw [hbars]; exact hc) hp
      have := pendBelow b.val hpT; have := p01.length_le; omega
    unfold gcPinH at hwp
    rw [ite_eq_right hnp_b] at hwp
    have hexR : ∃ r', RegHolds st2 r' b.val := ⟨reg.1.val, by rw [est2]; exact ⟨reg, hst_regs reg hreg, rfl, congrArg UScalar.val hrb⟩⟩
    rw [dif_pos hexR] at hwp
    obtain ⟨e', he', he1', he2'⟩ := Classical.choose_spec hexR
    rw [est2] at he'
    obtain ⟨L, cv⟩ := cov
    have below1 : ∀ e0 ∈ st1.regs.val, e0.2.val < ar1.nodes.val.length :=
      fun e0 he0 => (((hbel L (fun _ => below) cv).1 fa1.2.2.1).2.1 _ _ ⟨e0, he0, rfl, rfl⟩)
    have hreg_eq : reg.1 = e'.1 := by
      rcases hst_regs_back _ _ ⟨e', he', he1', he2'⟩ with ⟨e3, he3, he31, he32⟩ | hhr
      · rw [hst3] at he3; rw [hst3] at hreg
        obtain ⟨ar3', hl2_eq, fg4, -⟩ := hl2
        have ho3' : ar3'.overflow = false := by
          cases hh : ar3'.overflow
          · rfl
          · exact absurd (fa3.2.2.1.symm.trans (fg4.2.1 hh)) (by decide)
        have fr := BeamcProofs.CertCheck.ApplyGc.loop2_fresh below1 hl2_eq ho3'
        have hre := fr reg hreg e3 he3 (by rw [hrb]; exact ht_ge) (by rw [hrb]; exact UScalar.eq_of_val_eq he32.symm)
        rw [← hre] at he31; exact UScalar.eq_of_val_eq (he31.trans he1'.symm)
      · exfalso; have hlt3 : b.val < ar3.nodes.val.length := (List.getElem?_eq_some_iff.mp hkf3).1; omega
    have hwp' : wp = R'.reg reg.1.val := by
      rw [← Option.some.inj hwp, ← he1', hreg_eq]
    have tw_st : BeamcProofs.CertCheck.Region.TermWord b kf wd st := by
      obtain ⟨h1, h2, tg, h3, h4⟩ := tw
      refine ⟨by rw [hst_terms]; exact h1, h2, tg, by rw [hst_tags]; exact h3, ?_⟩
      rcases h4 with h | h
      · exact .inl (by unfold BeamcProofs.CertCheck.Region.boxedTest at h ⊢; rw [hst_sizes]; exact h)
      · exact .inr h
    rw [← hwp']
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone hrep hobj tw_st
  · have hm_in : (u.1, 8#u8, b) ∈ st3.mem.val := by rw [hst3]; exact hu2
    obtain ⟨-, -, hnot_reg, -⟩ := hslot_fresh u b hunc hm_in (hge_fn fa3.2.2.1) fa3.2.2.1
    exact absurd hrb (hnot_reg reg hreg)

omit H in
/-- **Moved term words held in uncarried root stack slots lie in the new heap zone** (`gcMach_of_site`'s
`movedSlotZone`), slot twin of `movedZone_of_gcOut`. -/
theorem movedSlotZone_of_gcOut
    {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {npin : Nat → Option (BitVec 64)}
    {σt σt' : MachEv.State World} {y : WState} {psT ps' : certcheck_mach.path_check.P}
    {s : opt_verify.seg.Segment} {ar ar2 ar1 ar3 : Arena} {st st2 st1 st3 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    {en : Bool} {saved : Slice opt_verify.seg.Loc} {R R' : Reads} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (out : GcOut R lits y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm en saved ar1 st1 ar3 st3 ar st)
    (hev : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts ar) (below : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (cov : ∃ L, BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1)
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (pendBelow : ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → x < y.1.nodes.val.length)
    (nf : NodeFacts y.1 y.2.1 vn)
    (termLane : ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term →
      ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (coh : Coh Zn R ar1 st1 E ρ φ)
    (hP : CutEnvV X eC pin ma Zn npin y psT E)
    (hpin : BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ)
    (evn : E.valNode = vn)
    (cvE : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (vle : E.view.Le (MachEv.heapView Arch.x86 X.prog σt))
    (zone : ∀ a x, (MachEv.heapView Arch.x86 X.prog σt').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8)
    (regKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
      ∀ x, FullRepr (MachEv.heapView Arch.x86 X.prog σt) (R.reg r.val) x →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt') (R'.reg r.val) x)
    (mv : Nat → Option (BitVec 64))
    (slotKeep : ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      ∀ t x, (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt) (R.mem.read64 (ρ u.1.val)) x →
        mv t.val = some (R'.mem.read64 (ρ u.1.val)) ∧
          FullRepr (MachEv.heapView Arch.x86 X.prog σt') (R'.mem.read64 (ρ u.1.val)) x)
    (hrec_uniq : ∀ {ep1 ep2 w1 w2 b : U32},
      ep1.val = st1.epoch.val + 1 → ep2.val = st1.epoch.val + 1 →
      (ep1, w1, b) ∈ st3.moved.val → (ep2, w2, b) ∈ st3.moved.val →
      ∀ {Zn} E ρ φ, Coh Zn R ar1 st1 E ρ φ → ρ w1.val = ρ w2.val)
    (hslot_fresh : ∀ u t, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
      ar3.overflow = false → ar1.nodes.val.length ≤ t.val ∧ t.val < ar3.nodes.val.length ∧
        (∀ e ∈ st3.regs.val, e.2 ≠ t) ∧
        ∃ kf, ar3.nodes.val[t.val]? = some (.Fresh kf))
    (hmv_slot : ∀ u t, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
        (ubS st1) (alloc.vec.Vec.deref ro) u →
      (u.1, 8#u8, t) ∈ st3.mem.val → ar1.nodes.val.length ≤ t.val →
      mv t.val = some (R'.mem.read64 (ρ u.1.val))) :
    ∀ b (kf : I64) (wd : U8), 0 < wd.val → BeamcProofs.CertCheck.Region.TermWord b kf wd st3 →
      (∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, b) ∈ st3.moved.val ∧
        ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w, tag, sz) ∈ known.val) →
      ∀ u, BeamcProofs.CertCheck.ApplyGcMem.UncarriedSlot R ar1 st1 st1.epoch.val
          (ubS st1) (alloc.vec.Vec.deref ro) u →
      (u.1, 8#u8, b) ∈ st3.mem.val → ar1.nodes.val.length ≤ b.val →
        (R'.mem.read64 (ρ u.1.val) + kf.bv).toNat + wd.val ≤ 2 ^ 64 ∧
        Zn'.heap (R'.mem.read64 (ρ u.1.val) + kf.bv).toNat wd.val := by
  intro b kf wd _ tw hmv u hunc hm_in hge
  have out0 := out
  obtain ⟨_, est2, -⟩ := gc_event_same R hev
  obtain ⟨p01, -, p23, ov, -, -⟩ := gcOut_mid out
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨-, hbel⟩, -, hst3, -, _, _, -, -, g12, hlen, hregOK, -, -, -, -, -, -, hfinal⟩ := out
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st3)) (b := (ar, st)) ⟨p23, ov⟩ fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar3, st3)) ⟨g12.1, g12.2.1⟩ fa3
  have hst_terms : st.terms = st3.terms := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl
  have hst_tags : st.tags = st3.tags := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl
  have hst_sizes : st.sizes = st3.sizes := by
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · rfl
    · obtain ⟨_, rfl⟩ := BeamcProofs.CertCheck.PendCollect.regGet_regs hg; rfl
  have hsr3 : Sorted st3.regs.val := by
    obtain ⟨L, cv⟩ := cov
    have hsr1 : Sorted st1.regs.val := ((hbel L (fun _ => below) cv).1 fa1.2.2.1).1
    rw [hst3]
    refine List.pairwise_iff_getElem.mpr fun j1 j2 hj1 hj2 hlt => ?_
    have h1 := (hregOK j1 (hlen ▸ hj1) hj1).1
    have h2 := (hregOK j2 (hlen ▸ hj2) hj2).1
    show _ < _; dsimp only [BeamcProofs.CertCheck.ApplyGcSpec.gcState]; rw [h1, h2]
    exact List.pairwise_iff_getElem.mp hsr1 j1 j2 (hlen ▸ hj1) (hlen ▸ hj2) hlt
  have hst_regs_back : ∀ r x, RegHolds st r x → RegHolds st3 r x ∨ x = ar3.nodes.val.length := by
    intro r x hr
    rcases hfinal with ⟨-, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · exact .inl hr
    · obtain ⟨-, hspec⟩ := BeamcProofs.CertCheck.RegFile.reg_get_spec hsr3 hg
      rcases hspec with ⟨-, hst4, -⟩ | ⟨hfr, -, -, hiff⟩
      · rw [hst4] at hr; exact .inl hr
      · rcases (hiff r x).mp hr with ⟨-, hx⟩ | hr3
        · exact .inr (by rw [hx, (BeamcProofs.CertCheck.Rebuild.fresh_grow hfr).2.2 fa.2.2.1])
        · exact .inl hr3
  have hb_in : b ∈ st.terms.val := by
    rw [hst_terms]
    simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem tw.1
  obtain ⟨-, wp, x, hwp, hrep, hobj⟩ := movedTerm_of_gcOut out0 hev fa below cov hMv pendBelow nf termLane
    coh hP hpin evn cvE vle regKeep mv slotKeep hrec_uniq hslot_fresh b hb_in hmv
  obtain ⟨ht_ge, hlt3, hnot_reg, -⟩ := hslot_fresh u b hunc hm_in hge fa3.2.2.1
  have hbars : ps'.bars = psT.bars := by obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hev; exact h
  have hnp_b : ¬ BeamcProofs.CertCheck.PendPin.Pend ps' b.val := fun hp => by
    have hpT := BeamcProofs.CertCheck.PendPin.Pend.of_push
      (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hev) (fun c hc => by rw [hbars]; exact hc) hp
    have := pendBelow b.val hpT; have := p01.length_le; omega
  unfold gcPinH at hwp
  rw [ite_eq_right hnp_b] at hwp
  have hnoR : ¬ ∃ r', RegHolds st2 r' b.val := fun hexR => by
    obtain ⟨r', hr'⟩ := hexR
    rw [est2] at hr'
    rcases hst_regs_back _ _ hr' with ⟨e3, he3, -, he32⟩ | hhr
    · exact hnot_reg e3 he3 (UScalar.eq_of_val_eq he32)
    · omega
  rw [dif_neg hnoR, hmv_slot u b hunc hm_in hge] at hwp
  have tw_st : BeamcProofs.CertCheck.Region.TermWord b kf wd st := by
    obtain ⟨h1, h2, tg, h3, h4⟩ := tw
    refine ⟨by rw [hst_terms]; exact h1, h2, tg, by rw [hst_tags]; exact h3, ?_⟩
    rcases h4 with h | h
    · exact .inl (by unfold BeamcProofs.CertCheck.Region.boxedTest at h ⊢; rw [hst_sizes]; exact h)
    · exact .inr h
  rw [Option.some.inj hwp]
  exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone hrep hobj tw_st

/-- **The walk's environment where the collection's epoch opens** (`GcSite`'s `frame`), its entry words `csrW`. -/
theorem GcAt.opens {eC csrW : Nat → BitVec 64} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones}
    {npin npin' : Nat → Option (BitVec 64)} {R : Reads} {lits : certcheck_word.Lits}
    {saved : Slice opt_verify.seg.Loc} {ar1 ar3 : Arena} {st1 st3 : certcheck_mach.MState} {en : Bool}
    (out : GcOut R lits y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm en saved ar1 st1 ar3 st3 ar st)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (nf : NodeFacts y.1 y.2.1 vn)
    (ub : ∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
      ∀ v, vn i ≠ some (.Term, v)) (s8 : Slots8 (alloc.vec.Vec.deref ro))
    (zone : ∀ q x, (MachEv.heapView Arch.x86 X.prog σt').stable q = some x → Zn'.heap q 8)
    (movedTerm : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → CutEnvV X eC pin ma Zn npin y psT E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (MachEv.heapView Arch.x86 X.prog σt) →
      ∀ t ∈ st.terms.val,
        (∃ ep' w tag sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, t) ∈ st3.moved.val ∧
          ∃ known, certcheck_mach.known_terms y.1 y.2.1 = ok known ∧ (w, tag, sz) ∈ known.val) →
        WordNode ar t.val ∧
          ∃ w x, npin' t.val = some w ∧ LaneRepr (MachEv.heapView Arch.x86 X.prog σt') .Term w x ∧
            BeamcProofs.CertCheck.FactDefs.ObjFacts st t x) :
    ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → CutEnvV X eC pin ma Zn npin y psT E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → E.view.Le (MachEv.heapView Arch.x86 X.prog σt) →
      CutEnvV X csrW pin ma Zn' npin'
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps'
        { E with view := MachEv.heapView Arch.x86 X.prog σt', epoch := st3.epoch.val,
                 csr := fun r => some (csrW r), live := GcLiveAt en R (alloc.vec.Vec.deref ro) ar1 E ρ } := by
  intro E ρ φ coh hP hpin evn cvE vle
  obtain ⟨p01, p12, p23, -⟩ := gcOut_mid out
  obtain ⟨-, -, -, -, -, -, tree⟩ := H.base out nf
  obtain ⟨e1, e2, -⟩ := gc_event_same R H.event
  have hk := (applyGc_at H.iter H.step.at_ H.kind).2
  have hep : y.2.1.epoch.val + 1 = st.epoch.val := by
    rw [← e2]
    exact (tgt_gc_epoch R (BeamcProofs.RouteB.Checker.Walk.iter_running H.iter)
      H.iter H.event).symm
  have nt : UnbLane ar1 st1 E := fun i w hw hu ⟨_, v, hv⟩ => ub i w hw hu v (by rw [← evn]; exact hv)
  have sep := H.sep
  rw [H.x86] at sep
  exact BeamcProofs.CertCheck.AliveOpen.cutEnvV_gc hP out H.event
    (notBif (by rw [hk]; exact H.step.at_) H.kind) H.facts.2.2.1 s8 tree coh nt hep (p01.trans (p12.trans p23))
    H.alive (by rw [H.x86]; exact viewLe_refl _) H.omem
    (by have h := H.memOpen; rw [H.x86] at h; exact h) (fun _ _ h => heapView_literal sep H.osep h)
    (by
      rw [e1, e2]
      exact BeamcProofs.CertCheck.AliveOpen.viewFacts_gc hP.2.known.1 out zone (movedTerm E ρ φ coh hP hpin evn cvE vle))

end At

/-- The entry SP over a call inside the frame. -/
theorem entry_sp {S w : BitVec 64} {d : I64} {n : Nat} (h : S = w + d.bv) (hd : d.val = -(n : Int)) :
    w = S + BitVec.ofNat 64 n := by
  have hdb : d.bv = -(BitVec.ofNat 64 n) := by
    have e : d.bv = BitVec.ofInt 64 d.val := (BitVec.ofInt_toInt).symm
    rw [e, hd, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [h, hdb, BitVec.add_assoc, BitVec.add_comm (-_), BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.add_zero]

theorem none_eq : ssa_sym.sym.NONE = opt_verify.seg.NONE := by
  simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]

/-- What `gcTgt_walk` asks of the machine (`mach`), with the entry words after the step at the homes. -/
def SiteAt (X : CutCtx World) (W : SegCalls) (ci : Usize) (eC : Nat → BitVec 64) (pin : EntryPin)
    (ma : BeamcProofs.SsaSym.W.Openings) (σt σt' : MachEv.State World) (y : WState) (psT ps' : certcheck_mach.path_check.P)
    (ar ar2 : Arena) (st st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) (sp rm : U32)
    (ro ke : alloc.vec.Vec opt_verify.seg.Loc) (Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) →
      (Nat → Option (BitVec 64)) → Prop) : Prop :=
  ∀ Zn vn npin, Vo vn npin → ZonesIn X.mabi σt Zn → ∃ Zn', ∃ mv : Nat → Option (BitVec 64), ZonesIn X.mabi σt' Zn' ∧
    (∀ x w, mv x = some w → (∃ e ∈ st2.mem.val, e.2.2.val = x) ∧
      ∀ E ρ φ, Coh Zn'
        (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        ar2 st2 E ρ φ → E.spEntry = pin.sp → ρ x = w) ∧
    (mv = gcSlotMv pin.sp
        (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        ar st ∨ ∀ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∉ (alloc.vec.Vec.deref ro).val) ∧
    (∀ a x, (MachEv.heapView X.arch X.prog σt').stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8) ∧
    ∀ saved ar1 st1 ar3 st3, GcOut (Reads.ofState (seen X W ci σt y).m) ps'.lits y.1 y.2.1 (alloc.vec.Vec.deref ro)
        (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1 ar3 st3 ar st →
      TermLane ar3 (alloc.vec.Vec.deref ro) st3.regs.val st3.mem.val vn →
      (∀ i w, (wArena ar1)[i]? = some w → BeamcProofs.CertCheck.Collect.unbVal (ubS st1) w = true →
        ∀ v, vn i ≠ some (.Term, v)) →
      (∃ csrW, GcSite Zn Zn' (Reads.ofState (seen X W ci σt y).m)
        (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (MachEv.heapView X.arch X.prog σt) (MachEv.heapView X.arch X.prog σt') (pin := npin) vn
        (alloc.vec.Vec.deref ro) saved ar1 st1 st3 csrW (sp != ssa_sym.sym.NONE)
        (CutEnvV X eC pin ma Zn npin y psT)
        (CutEnvV X (homeCsr X.arch X.prog σt') pin ma Zn'
          (gcPinH ps' npin st2
            (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')) ∧
      (∀ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val →
        MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false) ∧
      (∀ E ρ φ, Coh Zn (Reads.ofState (seen X W ci σt y).m) ar1 st1 E ρ φ →
        CutEnvV X eC pin ma Zn npin y psT E → E.valNode = vn →
        ∀ e ∈ st3.mem.val, e.2.1 = 8#u8 →
          (∃ ad, opt_verify.seg.Loc.Mem ad 8#u8 ∈ (alloc.vec.Vec.deref ro).val ∧
            BeamcProofs.CertCheck.Coh.Good (Reads.ofState (seen X W ci σt y).m) ar1 st1 ad e.1) →
          (ρ e.1.val).toNat + 8 ≤ 2 ^ 64 ∧ Zn.stack (ρ e.1.val).toNat 8) ∧
      ((st1.heap_reg != ssa_sym.sym.NONE) = true → rm > 0#u32 →
        ∀ i6 st4, certcheck_mach.reg_get ar3 st3 st1.heap_reg = ok (i6, ar, st4) → HeapPrem Zn'
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          ar st4 st)

section Site
variable {X : CutCtx World} {W : SegCalls} {ci : Usize} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
  {σt σt' : MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState}
  {psT ps' : certcheck_mach.path_check.P} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {k : U32} {a : SymStep} {cl : Call W.mf W.sigs W.atoms} {sp rm : U32}
  {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
  {runtime : Runtime World} {signals : Runtime World → World → EntityId → List (Bool × FullVal) →
    Option FullVal → World → Prop} {row : MachEv.AbiRow} {tr : Trace}
  {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}

/-- **An inline `CallRt Yield | GcAlloc` at its collection step**: its safepoint row is the step's, inside the frame,
and the roots are the row's. -/
theorem GcAt.callRt
    (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {sym : beamc_core.mach.RtSym} {q : U32} (hop : cl.op = .CallRt sym q) (hs : GcSym sym) :
    ((∃ ws, cl.r = .Ok (.Step (.Gc sp ro ke rm) ws)) ∧ LastOf cl y.2.2.1.step.val) ∧ sp = q ∧ rm = 0#u32 ∧
      sp ≠ opt_verify.seg.NONE ∧ (cl.sp.val ≠ 0 ∨ W.mf.frame_size = 0#u32) ∧ Slots8 (alloc.vec.Vec.deref ro) ∧
      ∃ hl : sp.val < W.mf.safepoints.val.length, ∀ l ∈ (alloc.vec.Vec.deref ro).val,
        BeamcProofs.CertCheck.SegprodGcInline.RootOf cl.sp (W.mf.safepoints.val[sp.val]).roots.val cl.arA l := by
  have nr : sym ≠ .Raise := by
    rintro rfl
    exact hs
  have hd := handed H.step H.inv H.noErr H.kind (.inl ⟨sym, q, hop, nr⟩)
  obtain ⟨⟨ws, hr⟩, last⟩ := id hd
  have e := cl.eq
  rw [hr, hop] at e
  have nn : q ≠ opt_verify.seg.NONE := callRt_row hs e
  obtain ⟨-, roots1, -, -, hg, hkG, -⟩ := BeamcProofs.CertCheck.SegprodGcInline.one_op_callRtGc hs e
  obtain ⟨roots2, hkE, -, -, -, -, hrow, href⟩ := BeamcProofs.CertCheck.SegprodGcInline.e2_gcCallRt hs e
  injection hkG with g1 g2 g3 g4
  injection hkE with _ g5 _ _
  subst q
  subst roots1
  subst roots2
  have noNone := H.noNone
  have refused : ¬ (ro.val = [.Reg opt_verify.seg.NONE]) := by
    intro h
    rw [h] at noNone
    exact noNone (List.mem_singleton_self _)
  have hf : BeamcProofs.CertCheck.SegprodGcInline.Framed W.mf sp cl.sp := by
    by_contra hf
    exact refused (href (.inl hf)).1
  have hl : sp.val < W.mf.safepoints.val.length := by
    by_contra hl
    exact refused (href (.inr ⟨nn, by omega⟩)).1
  have hall := hrow hl nn hf
  refine ⟨hd, rfl, g4, nn, ?_, fun ad w hm => BeamcProofs.CertCheck.SegprodSound.gc_roots_slots8 hg ad w
    (by rwa [BeamcProofs.Ssa.deref_val] at hm), hl, by rw [BeamcProofs.Ssa.deref_val]; exact hall⟩
  unfold BeamcProofs.CertCheck.SegprodGcInline.Framed at hf
  rw [if_neg nn] at hf
  exact hf.imp_left fun h h0 => h (IScalar.eq_of_val_eq (by simpa using h0))

/-- **An inline `GrowStack` at its collection step**: before the frame is entered, with no row; its roots are the
argument registers. -/
theorem GcAt.grow (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {n : U32} (hop : cl.op = .GrowStack n) :
    ((∃ ws, cl.r = .Ok (.Step (.Gc sp ro ke rm) ws)) ∧ LastOf cl y.2.2.1.step.val) ∧ sp = opt_verify.seg.NONE ∧
      rm = 0#u32 ∧ cl.sp.val = 0 ∧ Slots8 (alloc.vec.Vec.deref ro) ∧
      (alloc.vec.Vec.deref ro).val = BeamcProofs.CertCheck.SegprodGcInline.argLocs cl.pA ∧ cl.pA.ri = cl.pB.ri ∧
      ke.val = [] := by
  have hd := handed H.step H.inv H.noErr H.kind (.inr ⟨n, hop⟩)
  obtain ⟨⟨ws, hr⟩, last⟩ := id hd
  have e := cl.eq
  rw [hr, hop] at e
  obtain ⟨_, roots1, -, hpc, hg, hkG, -⟩ := BeamcProofs.CertCheck.SegprodGcInline.one_op_growStack e
  injection hkG with g1 g2 g3 g4
  subst roots1
  have noNone := H.noNone
  have h0 : cl.sp = 0#i64 := by
    by_contra h0
    have h := (BeamcProofs.CertCheck.SegprodGcInline.gc_roots_refused hg (.inl (by
      unfold BeamcProofs.CertCheck.SegprodGcInline.Framed
      rw [if_pos rfl]
      exact h0))).1
    rw [h] at noNone
    exact noNone (List.mem_singleton_self _)
  exact ⟨hd, g1, g4, by rw [h0]; rfl, fun ad w hm => BeamcProofs.CertCheck.SegprodSound.gc_roots_slots8 hg ad w
    (by rwa [BeamcProofs.Ssa.deref_val] at hm), by
      rw [BeamcProofs.Ssa.deref_val]
      exact (BeamcProofs.CertCheck.SegprodGcInline.gc_roots_args hg h0).1,
    (BeamcProofs.CertCheck.SegprodBifCmp.push_rt_clobbers_extB hpc).ext.rest.ri, by rw [g3]; rfl⟩

/-- **The CSRs' homes at a collection inside the frame** (`fr`: the call's offset is not 0, or there is no frame), at
any op; `at'` is `GcAt.sp_at`. -/
theorem GcAt.homes_framed
    (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    (at' : σt.func = X.func ∧ σt.m.regs Arch.x86.spReg = pin.sp + cl.sp.bv ∧
      BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt cl.sp.val ∧
      BeamcProofs.RouteB.E2.Unent (X.prog.saved Arch.x86 X.func) σt cl.sp.val)
    (h0 : cl.sp.val ≠ 0 ∨ W.mf.frame_size = 0#u32) (pc : Nat)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar1 : Arena} {st1 : certcheck_mach.MState}
    (fa : Facts ar1) (tab : HomesTab X.abi.csr_slots.val (ar1, st1)) (eC : Nat → BitVec 64)
    (npin : Nat → Option (BitVec 64)) :
    HomesAt Arch.x86 X.prog (movePc σt pc) true Zn ar1 st1 (CutEnvV X eC pin ma Zn npin y psT) := by
  obtain ⟨hfn, hsp, hen, -⟩ := at'
  have hfn' : (movePc σt pc).func = X.func := hfn
  -- the frame is up, or there is none
  have fr : pin.sp = σt.m.regs Arch.x86.spReg + BitVec.ofNat 64 (X.prog.frameSize X.func) ∧
      (X.prog.saved Arch.x86 X.func ≠ [] → σt.entered = true) := by
    rcases hen with h | ⟨hd, he⟩
    · have hz := h0.resolve_left (not_not.mpr h)
      refine ⟨?_, fun hne => absurd (H.noSave hz) hne⟩
      rw [H.frame, hz]
      exact entry_sp (n := (0#u32 : U32).val) hsp (by rw [h]; simp)
    · refine ⟨?_, fun _ => he⟩
      rw [H.frame]
      exact entry_sp hsp hd
  refine homesAt_of_tab tab (by rw [hfn']; exact H.slots) (by rw [hfn']; exact H.fit) fa.1 fa.2.2.1 fa.2.2.2.1
    (fun h => fr.2 (by rw [← hfn']; exact h)) fun E _ _ _ hP _ => ?_
  have e : E.spEntry = pin.sp := hP.1.1.2.1
  rw [e, hfn']
  exact fr.1

/-- **The CSRs' homes at a collection before the frame is entered**, at any op; `at'` is `GcAt.sp_at`. -/
theorem GcAt.homes_unentered
    (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    (at' : σt.func = X.func ∧ σt.m.regs Arch.x86.spReg = pin.sp + cl.sp.bv ∧
      BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt cl.sp.val ∧
      BeamcProofs.RouteB.E2.Unent (X.prog.saved Arch.x86 X.func) σt cl.sp.val)
    (h0 : cl.sp.val = 0) (pc : Nat)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar1 : Arena} {st1 : certcheck_mach.MState}
    (fa : Facts ar1) (tab : HomesTab X.abi.csr_slots.val (ar1, st1)) (eC : Nat → BitVec 64)
    (npin : Nat → Option (BitVec 64)) :
    HomesAt Arch.x86 X.prog (movePc σt pc) false Zn ar1 st1 (CutEnvV X eC pin ma Zn npin y psT) := by
  obtain ⟨hfn, -, -, hun⟩ := at'
  have hfn' : (movePc σt pc).func = X.func := hfn
  by_cases hs0 : X.prog.saved Arch.x86 X.func = []
  · refine homesAt_nosave false (by rw [hfn']; exact hs0) (List.eq_nil_of_length_eq_zero ?_)
    have h1 := congrArg List.length H.slots
    rw [List.length_map, BeamcProofs.RouteB.E2.CsrSlots.slotsSpec_length] at h1
    have h2 : (MachEv.savedCsrs Arch.x86.csrs (X.prog.savedCsrMask X.func)).length = 0 := congrArg List.length hs0
    exact tab.1.trans (h1.trans h2)
  · have ent : σt.entered = false := (hun h0).resolve_right hs0
    refine homesAt_of_tab tab (by rw [hfn']; exact H.slots) (by rw [hfn']; exact H.fit) fa.1 fa.2.2.1 fa.2.2.2.1
      (fun _ => ent) fun _ _ _ _ _ he => ?_
    have he' : σt.entered = true := he
    rw [ent] at he'
    cases he'

/-- **The CSRs' homes at an inline `CallRt Yield | GcAlloc`**, inside the frame, for any state whose table is the
function's. -/
theorem GcAt.homes_callRt
    (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {sym : beamc_core.mach.RtSym} {q : U32} (hop : cl.op = .CallRt sym q) (hs : GcSym sym)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar1 : Arena} {st1 : certcheck_mach.MState}
    (fa : Facts ar1) (tab : HomesTab X.abi.csr_slots.val (ar1, st1)) (eC : Nat → BitVec 64)
    (npin : Nat → Option (BitVec 64)) :
    HomesAt Arch.x86 X.prog (movePc σt cl.pos.val) true Zn ar1 st1 (CutEnvV X eC pin ma Zn npin y psT) := by
  obtain ⟨⟨⟨ws, hr⟩, -⟩, -, -, -, h0, -⟩ := H.callRt hop hs
  exact H.homes_framed (H.sp_at (fun t => by have h := t.1; rw [hr] at h; cases h)
    (fun _ _ h => by cases hop.symm.trans h) (by rw [hop]; exact id)) h0 _ fa tab eC npin

/-- **The CSRs' homes at an inline `GrowStack`**, before the frame is entered. -/
theorem GcAt.homes_grow (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {n : U32} (hop : cl.op = .GrowStack n)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar1 : Arena} {st1 : certcheck_mach.MState}
    (fa : Facts ar1) (tab : HomesTab X.abi.csr_slots.val (ar1, st1)) (eC : Nat → BitVec 64)
    (npin : Nat → Option (BitVec 64)) :
    HomesAt Arch.x86 X.prog (movePc σt cl.pos.val) false Zn ar1 st1 (CutEnvV X eC pin ma Zn npin y psT) := by
  obtain ⟨⟨⟨ws, hr⟩, -⟩, -, -, h0, -⟩ := H.grow hop
  exact H.homes_unentered (H.sp_at (fun t => by have h := t.1; rw [hr] at h; cases h)
    (fun _ _ h => by cases hop.symm.trans h) (by rw [hop]; exact id)) h0 _ fa tab eC npin

/-- No `RG_CURSOR` region exists when `MachEv.Separated` excludes `ctxAddrs` on `[youngLo, heapLimit)`. -/
theorem cursor_false_of_sep {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {σ : MachEv.State W}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st1 st3 : certcheck_mach.MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (coh : Coh Zn R ar1 st1 E ρ φ) (hz : ZonesIn abi σ Zn) (sep : MachEv.Separated arch abi σ)
    {b : U32} {k : I64} {w : U8} (hw : 0 < w.val)
    (hcr : certcheck_mach.cursor_region_of st3 b k w = ok certcheck_mach.RG_CURSOR)
    (hb : b ∈ st1.ctx_slots.val) : False := by
  have ⟨hw8, hk⟩ : w = 8#u8 ∧ certcheck_mach.cursor_offset_ok k = ok true := by
    unfold certcheck_mach.cursor_region_of at hcr
    split at hcr
    · rename_i hw8
      obtain ⟨b1, -, hcr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcr
      split at hcr
      · obtain ⟨b2, hb2, hcr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcr
        split at hcr
        · rename_i ht
          exact ⟨hw8, by simpa [ht] using hb2⟩
        · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
    · exact absurd (Result.ok_injective hcr) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
  have hcr1 : certcheck_mach.cursor_region_of st1 b k w = ok certcheck_mach.RG_CURSOR := by
    unfold certcheck_mach.cursor_region_of
    rw [if_pos hw8]
    have hc : certcheck_mach.contains (alloc.vec.Vec.deref st1.ctx_slots) b = ok true :=
      BeamcProofs.CertCheck.BarNcState.contains_of_mem (by simpa [BeamcProofs.Ssa.deref_val] using hb)
    simp [hc, hk]
  have hzc := (coh.region.cursor b k w hw hcr1).2
  obtain ⟨-, h1, h2, ht⟩ := hz.cursor _ _ hzc
  have hf := sep.2.2.2.2.2 _ h1 (by omega)
  have htr := ht _ (Nat.le_refl _) (by omega)
  rw [hf] at htr
  cases htr

set_option maxHeartbeats 1000000 in
/-- **The site of an inline `CallRt Yield | GcAlloc`**, from its row at the call's op. -/
theorem site_callRt (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {sym : beamc_core.mach.RtSym} {q : U32} (hop : cl.op = .CallRt sym q) (hs : GcSym sym)
    (mfIn : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog X.func W.mf)
    (sat : MachEv.RowSat X.arch X.mabi X.prog runtime signals row (movePc σt cl.pos.val) tr σt')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots (movePc σt cl.pos.val).m = [])
    (nb : ¬ row.TouchesBuf X.mabi (movePc σt cl.pos.val).m) (eC : Nat → BitVec 64)
    (nf : ∀ vn npin, Vo vn npin → NodeFacts y.1 y.2.1 vn)
    (tl_of : ∀ vn npin, Vo vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term)
    (frameIn : ((movePc σt cl.pos.val).m.regs Arch.x86.spReg).toNat + (W.mf.frame_size.val : Int) ≤
      (movePc σt cl.pos.val).stackTop.toNat)
    (low : (movePc σt cl.pos.val).stackLo.toNat ≤ ((movePc σt cl.pos.val).m.regs Arch.x86.spReg).toNat)
    (slotsIn : BeamcProofs.Sim.F0.RootsInFrame Arch.x86 X.prog X.func) :
    SiteAt X W ci eC pin ma σt σt' y psT ps' ar ar2 st st2 cur2 sp rm ro ke Vo := by
  obtain ⟨⟨⟨ws, hr⟩, last⟩, rfl, rfl, nn, -, s8, hl, hall⟩ := H.callRt hop hs
  obtain ⟨-, -, -, -, -, -, site⟩ :=
    BeamcProofs.CertCheck.SegprodGcSiteDispatch.segSound_gc_callRt (W := World) cl hr hop hs rfl
  have noNone := H.noNone
  have ek : (sp != ssa_sym.sym.NONE) = true := by
    rw [none_eq]
    exact bne_iff_ne.mpr nn
  -- the machine at the call
  obtain ⟨hfn, hsp, -, -⟩ := H.sp_at (fun t => by have h := t.1; rw [hr] at h; cases h)
    (fun _ _ h => by cases hop.symm.trans h) (by rw [hop]; exact id)
  obtain ⟨sn, sn'⟩ := H.seen_eq (.inl ⟨by rw [hop]; exact hs, _, _, hr⟩) last
  obtain ⟨gA, noA⟩ := H.grows
  have hat := cl.atOp
  rw [hop] at hat
  have sep := H.sep
  unfold SiteAt
  rw [sn, sn', ek]
  rw [H.x86] at sat sep ⊢
  have xg : row.TouchesBuf X.mabi (movePc σt cl.pos.val).m →
      MachEv.XExtraSep X.mabi X.prog (movePc σt cl.pos.val) := fun h => absurd h nb
  have mf' : BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog (movePc σt cl.pos.val).func W.mf := by
    show BeamcProofs.Sim.F0.CertBridge.MfIn Arch.x86.csrs X.prog σt.func W.mf
    rw [hfn]
    exact mfIn
  intro Zn vn npin vo hz
  obtain ⟨hz', zst, zct⟩ := zonesIn_collect_row (Zn := Zn) sat (hz.congr rfl rfl rfl rfl rfl rfl) sep H.osep
    sep.2.2.2.1 sep.1
  have zone := BeamcProofs.CertCheck.HeapZoneOf.zone_heapView sep H.osep sep.2.2.2.1 sep.1 (Nat.le_refl _)
  let mv : Nat → Option (BitVec 64) := gcSlotMv pin.sp (Reads.ofState σt'.m) ar st
  refine ⟨_, mv, hz', fun x w hmv => ?_, .inl rfl, zone, fun saved ar1 st1 ar3 st3 out tl ub =>
    ⟨⟨homeCsr Arch.x86 X.prog σt', ?_⟩,
      fun ad hm => (H.base out (nf vn npin vo)).2.2.2.2.2.2 ad 8#u8 hm,
      ?_,
      fun _ h => absurd h (lt_irrefl _)⟩⟩
  · obtain ⟨e1, e2, -⟩ := BeamcProofs.CertCheck.CutWalk.gc_event_same (Reads.ofState (movePc σt cl.pos.val).m) H.event
    have g := gcSlotMv_forced H.facts.1 hmv
    exact ⟨by rw [e2]; exact g.1, fun E ρ φ hc hsp => g.2 E ρ φ (by rw [← e1, ← e2]; exact hc) hsp⟩
  · obtain ⟨fa1, fa3, srt, tab, tagV, sizeV, tree⟩ := H.base out (nf vn npin vo)
    obtain ⟨p01, -⟩ := gcOut_mid out
    have hsv := out
    obtain ⟨sv, _, _, _, _, _, _, _, _, _, _, ⟨hsv, -⟩, esv, -⟩ := hsv
    subst esv
    have pinSp : ∀ E ρ φ, Coh Zn (Reads.ofState (movePc σt cl.pos.val).m) ar1 st1 E ρ φ →
        CutEnvV X eC pin ma Zn npin y psT E →
        (movePc σt cl.pos.val).m.regs Arch.x86.spReg = E.spEntry + cl.sp.bv := by
      intro E _ _ _ hP
      have e : E.spEntry = pin.sp := hP.1.1.2.1
      rw [e]
      exact hsp
    have noNone' : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ (alloc.vec.Vec.deref ro).val := by
      rw [BeamcProofs.Ssa.deref_val]
      exact noNone
    have hm := H.homes_callRt hop hs (Zn := Zn) fa1 tab eC npin
    obtain ⟨-, -, -, -, -, hcol⟩ := BeamcProofs.CertCheck.SegprodGcSite.rowSat_frame sat hres hws xg
    simp only [hc, ↓reduceIte] at hcol
    have hregKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
        ∀ x, FullRepr (MachEv.heapView Arch.x86 X.prog σt) ((Reads.ofState σt.m).reg r.val) x →
          FullRepr (MachEv.heapView Arch.x86 X.prog σt') ((Reads.ofState σt'.m).reg r.val) x := by
      intro r hr x hx
      have hloc := BeamcProofs.CertCheck.SegprodGcInline.rootOf_reg_loc_in
        (abi := X.mabi) (liveX := row.liveX (movePc σt cl.pos.val).m) (written := row.ctxWrites)
        mf' hat nn hl hall noNone' r hr
      exact hcol.1.1 _ hloc x hx
    refine site (pin' := npin) sat hc hres hws xg mf' rfl nn noNone hsv fa1.1 (gA.trans p01) noA pinSp ?_ hm
      (BeamcProofs.CertCheck.CsrHomesOk.csrHomesHeld_applyGc
        (by have h := (applyGc_at H.iter H.step.at_ H.kind).1; rw [ek] at h; exact h) out srt)
      (H.opens out (nf vn npin vo) ub s8 (fun q x h => (zone q x h).2)
        (fun E ρ φ coh hP hpin evn cvE vle => movedTerm_of_gcOut out H.event H.facts H.below H.cov H.hMv H.pendBelow
          (nf vn npin vo) (tl_of vn npin vo) coh hP hpin evn cvE vle hregKeep mv
          (fun u hunc t x hm_in hge hrep => by
            obtain ⟨ad, hm_ro, hg_ad⟩ := hunc.2.2.2.1
            have hmem_ro := BeamcProofs.CertCheck.SegprodGcInline.rootOf_slot_evalC
              (abi := X.mabi) (liveX := row.liveX (movePc σt cl.pos.val).m) (written := row.ctxWrites)
              mf' hat nn hl (hall _ hm_ro) fa1.1 (gA.trans p01) noA fa1.2.2.2.1 coh.pv
              (Reads.ofState (movePc σt cl.pos.val).m) (pinSp E ρ φ coh hP)
            have heq_ad : BeamcProofs.CertCheck.EvalStable.evalC (wArena ar1) E ρ
                (Reads.ofState (movePc σt cl.pos.val).m) ad.val = ρ u.1.val := by
              obtain ⟨hmt_ad, hnf_ad⟩ := tree ad 8#u8 hm_ro
              have hgv := hg_ad.2 hmt_ad E ρ φ coh
              unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
              rw [ite_eq_right (by simp [hnf_ad])] at hgv
              exact hgv.symm
            rw [heq_ad] at hmem_ro
            exact ⟨gcSlotMv_eq_of_gcOut out H.facts coh hP.1.1.2.1 u t hunc hm_in hge,
              hcol.1.1 _ hmem_ro x hrep⟩)
          (moved_word_eq_of_gcOut out H.below H.cov H.hMv H.facts)
          (slot_fresh_of_gcOut out H.below H.cov H.facts))) zst zct rfl
    exact fun E ρ φ coh hP evn cv le g hg hmove =>
      ⟨BeamcProofs.CertCheck.HeapZoneOf.heapZone_collect (R' := Reads.ofState σt'.m) sat hc hres hws xg out s8 tree
        fa3.2.2.1 fa3.2.2.2.1 fa3.1 tl
        (fun r h => ⟨_, BeamcProofs.CertCheck.SegprodGcInline.rootOf_reg_loc_in mf' hat nn hl hall noNone' r h, rfl,
          rfl⟩)
        (fun E ρ φ coh hP ad w hm => ⟨_, BeamcProofs.CertCheck.SegprodGcInline.rootOf_slot_evalC mf' hat nn hl
          (hall _ hm) fa1.1 (gA.trans p01) noA fa1.2.2.2.1 coh.pv (Reads.ofState (movePc σt cl.pos.val).m)
          (pinSp E ρ φ coh hP), rfl, rfl⟩)
        zone tagV sizeV rfl H.hMv E ρ φ coh hP evn cv le g hg hmove,
       fun b k w hw hcr hb _ => (cursor_false_of_sep coh hz H.sep0 hw hcr hb).elim⟩
  · intro E ρ φ coh hP _ e _ he8 ⟨ad, hm_ro, hg_ad⟩
    obtain ⟨fa1, -⟩ := H.base out (nf vn npin vo)
    obtain ⟨p01, -⟩ := gcOut_mid out
    have pinSp : (movePc σt cl.pos.val).m.regs Arch.x86.spReg = E.spEntry + cl.sp.bv := by
      have e' : E.spEntry = pin.sp := hP.1.1.2.1
      rw [e']; exact hsp
    obtain ⟨-, x0, hx0, hk0, h0x, off0, ar0', ar0'', hadd0, hsn0, g0⟩ := hall _ hm_ro
    have he_val : ρ e.1.val = (movePc σt cl.pos.val).m.regs Arch.x86.spReg + BitVec.ofNat 64 x0.reg_or_slot.val.toNat := by
      obtain ⟨hmt_ad, hnf_ad⟩ := (H.base out (nf vn npin vo)).2.2.2.2.2.2 ad 8#u8 hm_ro
      have hgv := hg_ad.2 hmt_ad E ρ φ coh
      unfold BeamcProofs.CertCheck.Coh.GoodV at hgv
      rw [ite_eq_right (by simp [hnf_ad])] at hgv
      have hspv := BeamcProofs.CertCheck.SegprodGcStubMach.spnode_evalC
        (sp := cl.sp) (xo := x0.reg_or_slot) h0x hadd0 hsn0 g0
        fa1.1 (gA.trans p01) noA fa1.2.2.2.1 coh.pv (Reads.ofState σt.m)
      rw [hgv, hspv, pinSp, BitVec.add_assoc]
    have hrow_eq := BeamcProofs.CertCheck.SegprodGcInline.stackRoots_callRt mf' hat nn hl
    have hslot_in : x0.reg_or_slot.val.toNat + 8 ≤ W.mf.frame_size.val := by
      have hmem_sr : BeamcProofs.Sim.MachEv.FLoc.slot x0.reg_or_slot.val.toNat ∈
          (W.mf.safepoints.val[sp.val]).roots.val.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs) := by
        rw [List.mem_filterMap]
        exact ⟨x0, hx0, by simp [BeamcProofs.Sim.F0.CertBridge.rootAbs, BeamcProofs.Sim.F0.CertBridge.rootRaw, ite_eq_left h0x, hk0]⟩
      have hle := slotsIn ((movePc σt cl.pos.val).m.pc + 1) _ (by rw [← hfn]; exact hrow_eq)
        _ hmem_sr _ rfl
      have hfr_sz : X.prog.frameSize (movePc σt cl.pos.val).func = W.mf.frame_size.val := mf'.frame
      have hfn' : (movePc σt cl.pos.val).func = X.func := hfn
      rw [hfn'] at hfr_sz
      omega
    have htop_lt : (movePc σt cl.pos.val).stackTop.toNat < 2 ^ 64 := BitVec.isLt _
    have hlt_addr : ((movePc σt cl.pos.val).m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat + 8 ≤
        (movePc σt cl.pos.val).stackTop.toNat := by omega
    have htoNat : (ρ e.1.val).toNat = ((movePc σt cl.pos.val).m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat := by
      rw [he_val, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt_off : x0.reg_or_slot.val.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt_off, Nat.mod_eq_of_lt (by omega)]
    have hzs : BeamcProofs.CertCheck.ZonesOf.stackZ (movePc σt cl.pos.val) (ρ e.1.val).toNat 8 := by
      refine ⟨by decide, ?_, ?_⟩
      · exact Nat.le_trans low (by omega)
      · exact htoNat ▸ hlt_addr
    exact ⟨by omega, by rw [hz.stack]; exact hzs⟩

set_option maxHeartbeats 1000000 in
/-- **The site of an inline `GrowStack`**: its row moves nothing, and keeps the argument registers, its roots. -/
theorem site_grow (H : GcAt X W ci pin ma σt σt' s choices y psT ps' ar ar2 st st2 cur cur2 k a cl sp rm ro ke)
    {n : U32} (hop : cl.op = .GrowStack n) (args : cl.pB.ri.args.val.map (·.val) = Arch.x86.cArgs)
    (keeps : row.regsKept = Arch.x86.growKeeps)
    (sat : MachEv.RowSat X.arch X.mabi X.prog runtime signals row (movePc σt cl.pos.val) tr σt')
    (hc : row.collects = false) (hres : row.resumes = .next) (hws : row.writtenSlots (movePc σt cl.pos.val).m = [])
    (nb : ¬ row.TouchesBuf X.mabi (movePc σt cl.pos.val).m) (eC : Nat → BitVec 64)
    (hctx : ∀ i, i < 16 → row.ctxWrites (.xReg i) = false)
    (habi : ∀ i, i < 16 → i < X.mabi.xRegs ∧ X.mabi.ctxOff (.xReg i) = 0x68 + 8 * i)
    (hctxAddr : pin.ctx = σt.proc.ctxAddr)
    (nf : ∀ vn npin, Vo vn npin → NodeFacts y.1 y.2.1 vn)
    (tl_of : ∀ vn npin, Vo vn npin → ∀ (t u : U32), y.1.nodes.val[t.val]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → ∀ ty x, vn t.val = some (ty, x) → ty = .Term) :
    SiteAt X W ci eC pin ma σt σt' y psT ps' ar ar2 st st2 cur2 sp rm ro ke Vo := by
  obtain ⟨⟨⟨ws, hr⟩, last⟩, rfl, rfl, -, s8, hroots, eri, hke⟩ := H.grow hop
  have hargs : ∀ r ∈ cl.pA.ri.args.val, r.val ∈ row.regsKept := by
    intro r hm
    rw [eri] at hm
    have h : r.val ∈ Arch.x86.cArgs := by
      rw [← args]
      exact List.mem_map_of_mem hm
    have sub : ∀ x ∈ Arch.x86.cArgs, x ∈ Arch.x86.growKeeps := by decide
    rw [keeps]
    exact sub _ h
  have ek : (opt_verify.seg.NONE != ssa_sym.sym.NONE) = false := by
    rw [none_eq]
    exact bne_self_eq_false _
  obtain ⟨sn, sn'⟩ := H.seen_eq (.inl ⟨by rw [hop]; exact trivial, _, _, hr⟩) last
  have sep := H.sep
  unfold SiteAt
  rw [sn, sn', ek]
  rw [H.x86] at sat sep ⊢
  have xg : row.TouchesBuf X.mabi (movePc σt cl.pos.val).m →
      MachEv.XExtraSep X.mabi X.prog (movePc σt cl.pos.val) := fun h => absurd h nb
  obtain ⟨hfn2, hent, hspS⟩ : σt'.func = (movePc σt cl.pos.val).func ∧
      σt'.entered = (movePc σt cl.pos.val).entered ∧
      σt'.m.regs Arch.x86.spReg = (movePc σt cl.pos.val).m.regs Arch.x86.spReg := by
    have h := sat
    unfold MachEv.RowSat at h
    simp only [hres] at h
    exact ⟨h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
  intro Zn vn npin vo hz
  obtain ⟨hz', zst, zct⟩ := zonesIn_collect_row (Zn := Zn) sat (hz.congr rfl rfl rfl rfl rfl rfl) sep H.osep
    sep.2.2.2.1 sep.1
  have zone := BeamcProofs.CertCheck.HeapZoneOf.zone_heapView sep H.osep sep.2.2.2.1 sep.1 (Nat.le_refl _)
  refine ⟨_, fun _ => none, hz', (fun _ _ h => by cases h),
    .inr (fun ad hm => by simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm),
    zone, fun saved ar1 st1 ar3 st3 out tl ub =>
    ⟨⟨homeCsr Arch.x86 X.prog σt', ?_⟩,
      fun ad hm => by simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm,
      fun _ _ _ _ _ _ _ _ _ ⟨_, hm, _⟩ => by simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm,
      fun _ h => absurd h (lt_irrefl _)⟩⟩
  obtain ⟨fa1, fa3, -, tab, tagV, sizeV, -⟩ := H.base out (nf vn npin vo)
  have hsv := out
  obtain ⟨sv, _, _, _, _, _, _, _, _, _, _, ⟨hsv, -⟩, esv, -⟩ := hsv
  subst esv
  have savedOk : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true →
      SavedOk Arch.x86 r.val := by
    intro r h
    rcases BeamcProofs.CertCheck.SegprodGcStubMach.with_csrs_mem hsv _
      (by simpa [alloc.vec.Vec.deref] using BeamcProofs.CertCheck.SegprodGcInline.loc_in_reg h) with h | ⟨r', e, h⟩
    · simp [alloc.vec.Vec.deref, hke] at h
    · cases e
      exact .inl h
  have hregKeep : ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref ro) (.Reg r) = ok true →
      ∀ x, FullRepr (MachEv.heapView Arch.x86 X.prog (movePc σt cl.pos.val)) ((Reads.ofState (movePc σt cl.pos.val).m).reg r.val) x →
        FullRepr (MachEv.heapView Arch.x86 X.prog σt') ((Reads.ofState σt'.m).reg r.val) x := by
    obtain ⟨-, -, hkr, -, -, hcol⟩ := BeamcProofs.CertCheck.SegprodGcSite.rowSat_frame sat hres hws xg
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcol
    have keep := BeamcProofs.CertCheck.SegprodGcInline.argLocs_kept hroots hargs hkr
    intro r hr x hx
    have e : σt'.m.regs r.val = (movePc σt cl.pos.val).m.regs r.val := keep r hr
    change FullRepr _ (σt'.m.regs r.val) x
    rw [e]; exact hcol.2.2.1.1 _ _ hx
  have hm := H.homes_grow hop (Zn := Zn) fa1 tab eC npin
  exact BeamcProofs.CertCheck.SegprodGcSite.gcSite_keep (pin' := npin) sat hc hres hws xg hroots hargs
    (fun E ρ φ coh hP evn cv le =>
      ⟨BeamcProofs.CertCheck.HeapZoneOf.heapZone_keep sat hc hres hws xg hroots hargs out fa3.2.2.1 fa3.2.2.2.1 fa3.1 tl
        zone tagV sizeV H.hMv E ρ φ coh hP evn cv le,
       fun b k w hw hcr hb _ => (cursor_false_of_sep coh hz H.sep0 hw hcr hb).elim⟩)
    (BeamcProofs.CertCheck.CsrSiteMach.savedKeep_of_keep sat hc hres hws xg savedOk)
    (BeamcProofs.CertCheck.CsrSiteMach.csrSite_homeCsr hm hfn2 hspS (fun h => hent.trans h)
      (fun h => .inl (hent.symm.trans h)) savedOk)
    (H.opens out (nf vn npin vo) ub s8 (fun q x h => (zone q x h).2)
      (fun E ρ φ coh hP hpin evn cvE vle => movedTerm_of_gcOut out H.event H.facts H.below H.cov H.hMv H.pendBelow
        (nf vn npin vo) (tl_of vn npin vo) coh hP hpin evn cvE vle hregKeep
        (fun _ => none)
        (fun u hunc _ _ _ _ => by
          obtain ⟨ad, hm, -⟩ := hunc.2.2.2.1
          simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm)
        (moved_word_eq_of_gcOut out H.below H.cov H.hMv H.facts)
        (fun u _ hunc _ _ _ => by
          obtain ⟨ad, hm, -⟩ := hunc.2.2.2.1
          simp [hroots, BeamcProofs.CertCheck.SegprodGcInline.argLocs] at hm))) zst zct
    (fun _ => hctx) habi (fun E _ _ _ hP => hP.1.1.2.2.trans hctxAddr)

end Site

end BeamcProofs.RouteB.Checker.GcTgtRun
